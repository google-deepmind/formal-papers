module

public import PaperLib.Statistics.SampleCovariance.ScaledFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Ledoit–Wolf Linear Shrinkage Covariance Estimation

Population oracle linear shrinkage toward the scaled identity and finite-sample Ledoit–Wolf
covariance estimator $S^*$ on square real matrices, together with exact orthogonal MSE
decomposition, oracle optimality, spectral compression, and concrete `Fin 2` witnesses
(Ledoit and Wolf 2004).

## Main declarations

* `ProbabilityTheory.ledoitWolfMu`, `ProbabilityTheory.ledoitWolfAlphaSq`,
  `ProbabilityTheory.ledoitWolfBetaSq`, `ProbabilityTheory.ledoitWolfDeltaSq`,
  `ProbabilityTheory.ledoitWolfOracle`: population mean eigenvalue $\mu$, dispersion $\alpha^2$,
  estimation error $\beta^2$, total variation $\delta^2 = \alpha^2 + \beta^2$, and linear
  shrinkage oracle $\rho_1 I + \rho_2 S$.
* `ProbabilityTheory.ledoitWolfDeltaSq_eq_alphaSq_add_betaSq`,
  `ProbabilityTheory.integral_scaledFrobeniusNormSq_ledoitWolfOracle_sub`,
  `ProbabilityTheory.ledoitWolfOracle_isMinOn`,
  `ProbabilityTheory.ledoitWolfOracle_min_mse`,
  `ProbabilityTheory.ledoitWolfOracle_eq_min_iff`: exact orthogonal MSE decomposition and
  unique optimality of $(\rho_1^*, \rho_2^*) = ((\beta^2 / \delta^2) \mu, \alpha^2 / \delta^2)$.
* `ProbabilityTheory.ledoitWolfSampleMeanEig`, `ProbabilityTheory.ledoitWolfSampleDSq`,
  `ProbabilityTheory.ledoitWolfSampleBBarSq`, `ProbabilityTheory.ledoitWolfSampleBSq`,
  `ProbabilityTheory.ledoitWolfSampleASq`, `ProbabilityTheory.ledoitWolfShrinkageWeight`,
  `ProbabilityTheory.ledoitWolfEstimate`: finite-sample shrinkage estimator $S^*$, convexity,
  symmetry, Hermitian structure, positive semidefiniteness, positive definiteness, and exact
  sorted eigenvalue compression.
* `ProbabilityTheory.exists_fin2_rademacher_ledoitWolf_witness`,
  `ProbabilityTheory.exists_fin2_rankOne_ledoitWolf_posDef_witness`: `[Nontrivial]` concrete
  `Fin 2` probabilistic Rademacher and rank-one singular-to-PD witnesses.

## References

* Javier Enrique Aguilar, Paul-Christian Bürkner, *Dependency-Aware Shrinkage Priors for High
  Dimensional Regression*, arXiv:2505.10715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace ProbabilityTheory

open Matrix MeasureTheory

/-! ### 1. Ledoit–Wolf Population Parameters and Oracle Optimality -/

section PopulationOracle

/-- Population mean eigenvalue `μ = Sig.trace / card ι` in the Ledoit–Wolf framework. -/
noncomputable def ledoitWolfMu {ι : Type*} [Fintype ι] (Sig : Matrix ι ι ℝ) : ℝ :=
  Sig.trace / (Fintype.card ι : ℝ)

theorem ledoitWolfMu_def {ι : Type*} [Fintype ι] (Sig : Matrix ι ι ℝ) :
    ledoitWolfMu Sig = Sig.trace / (Fintype.card ι : ℝ) :=
  rfl

/-- Population dispersion around the scaled identity:
`α² = ‖Sig - μ • 1‖_{F,p}^2`. -/
noncomputable def ledoitWolfAlphaSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sig : Matrix ι ι ℝ) : ℝ :=
  Matrix.scaledFrobeniusNormSq (Sig - ledoitWolfMu Sig • 1)

theorem ledoitWolfAlphaSq_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Sig : Matrix ι ι ℝ) :
    ledoitWolfAlphaSq Sig = Matrix.scaledFrobeniusNormSq (Sig - ledoitWolfMu Sig • 1) :=
  rfl

theorem ledoitWolfAlphaSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (Sig : Matrix ι ι ℝ) :
    0 ≤ ledoitWolfAlphaSq Sig :=
  Matrix.scaledFrobeniusNormSq_nonneg _

/-- Expected squared estimation error `β² = ∫ ‖S ω - Sig‖_{F,p}^2 ∂P`. -/
noncomputable def ledoitWolfBetaSq {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) : ℝ :=
  ∫ ω, Matrix.scaledFrobeniusNormSq (S ω - Sig) ∂P

theorem ledoitWolfBetaSq_def {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    ledoitWolfBetaSq P S Sig = ∫ ω, Matrix.scaledFrobeniusNormSq (S ω - Sig) ∂P :=
  rfl

theorem ledoitWolfBetaSq_nonneg {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    0 ≤ ledoitWolfBetaSq P S Sig :=
  MeasureTheory.integral_nonneg fun _ ↦ Matrix.scaledFrobeniusNormSq_nonneg _

/-- Total variation around the population target `μ • 1`:
`δ² = ∫ ‖S ω - μ • 1‖_{F,p}^2 ∂P`. -/
noncomputable def ledoitWolfDeltaSq {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) : ℝ :=
  ∫ ω, Matrix.scaledFrobeniusNormSq (S ω - ledoitWolfMu Sig • 1) ∂P

theorem ledoitWolfDeltaSq_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    ledoitWolfDeltaSq P S Sig =
      ∫ ω, Matrix.scaledFrobeniusNormSq (S ω - ledoitWolfMu Sig • 1) ∂P :=
  rfl

theorem ledoitWolfDeltaSq_nonneg {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (P : Measure Ω) (S : Ω → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    0 ≤ ledoitWolfDeltaSq P S Sig :=
  MeasureTheory.integral_nonneg fun _ ↦ Matrix.scaledFrobeniusNormSq_nonneg _

/-- Linear shrinkage oracle `ρ₁ • 1 + ρ₂ • S`. -/
noncomputable def ledoitWolfOracle {ι : Type*} [DecidableEq ι]
    (ρ₁ ρ₂ : ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ρ₁ • (1 : Matrix ι ι ℝ) + ρ₂ • S

theorem ledoitWolfOracle_def {ι : Type*} [DecidableEq ι]
    (ρ₁ ρ₂ : ℝ) (S : Matrix ι ι ℝ) :
    ledoitWolfOracle ρ₁ ρ₂ S = ρ₁ • (1 : Matrix ι ι ℝ) + ρ₂ • S :=
  rfl

@[simp, grind =]
theorem ledoitWolfOracle_apply {ι : Type*} [DecidableEq ι]
    (ρ₁ ρ₂ : ℝ) (S : Matrix ι ι ℝ) (i j : ι) :
    ledoitWolfOracle ρ₁ ρ₂ S i j = (if i = j then ρ₁ else 0) + ρ₂ * S i j := by
  simp [ledoitWolfOracle_def, Matrix.one_apply, mul_ite]

theorem isSymm_ledoitWolfOracle {ι : Type*} [DecidableEq ι]
    (ρ₁ ρ₂ : ℝ) {S : Matrix ι ι ℝ} (hS : S.IsSymm) :
    (ledoitWolfOracle ρ₁ ρ₂ S).IsSymm :=
  (Matrix.isSymm_one.smul ρ₁).add (hS.smul ρ₂)

theorem isHermitian_ledoitWolfOracle {ι : Type*} [DecidableEq ι]
    (ρ₁ ρ₂ : ℝ) {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    (ledoitWolfOracle ρ₁ ρ₂ S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_ledoitWolfOracle ρ₁ ρ₂ hS.isSymm)

theorem posSemidef_ledoitWolfOracle {ι : Type*} [DecidableEq ι]
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (ledoitWolfOracle ρ₁ ρ₂ S).PosSemidef :=
  (Matrix.PosSemidef.one.smul hρ₁).add (hS.smul hρ₂)

theorem posDef_ledoitWolfOracle {ι : Type*} [DecidableEq ι]
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 ≤ ρ₂)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (ledoitWolfOracle ρ₁ ρ₂ S).PosDef :=
  (Matrix.PosDef.one.smul hρ₁).add_posSemidef (hS.smul hρ₂)

section OracleMSE

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_scaledFrobeniusInner_det_sub [IsFiniteMeasure P]
    (D : Matrix ι ι ℝ) (S : Ω → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ)
    (hS_int : ∀ i j, Integrable (fun ω ↦ S ω i j) P) :
    Integrable (fun ω ↦ Matrix.scaledFrobeniusInner D (S ω - Sig)) P := by
  have heq : (fun ω ↦ Matrix.scaledFrobeniusInner D (S ω - Sig)) =
      fun ω ↦ (∑ i : ι, ∑ j : ι, D i j * (S ω i j - Sig i j)) / (Fintype.card ι : ℝ) := by
    ext ω
    simp [Matrix.scaledFrobeniusInner_apply]
  rw [heq]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_).div_const _
  exact ((hS_int i j).sub (integrable_const (Sig i j))).const_mul (D i j)

private lemma integral_scaledFrobeniusInner_det_sub [IsProbabilityMeasure P]
    (D : Matrix ι ι ℝ) (S : Ω → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ)
    (hS_int : ∀ i j, Integrable (fun ω ↦ S ω i j) P)
    (hmean : ∀ i j, (∫ ω, S ω i j ∂P) = Sig i j) :
    ∫ ω, Matrix.scaledFrobeniusInner D (S ω - Sig) ∂P = 0 := by
  have heq : (fun ω ↦ Matrix.scaledFrobeniusInner D (S ω - Sig)) =
      fun ω ↦ (∑ i : ι, ∑ j : ι, D i j * (S ω i j - Sig i j)) / (Fintype.card ι : ℝ) := by
    ext ω
    simp [Matrix.scaledFrobeniusInner_apply]
  rw [heq, integral_div, integral_finsetSum]
  · have hzero : (∑ i : ι, ∫ ω, ∑ j : ι, D i j * (S ω i j - Sig i j) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_const_mul, integral_sub (hS_int i j) (integrable_const _),
          integral_const, probReal_univ, one_smul, hmean i j, sub_self, mul_zero]
      · intro j _
        exact ((hS_int i j).sub (integrable_const _)).const_mul _
    rw [hzero, zero_div]
  · intro i _
    exact integrable_finsetSum Finset.univ fun j _ ↦
      ((hS_int i j).sub (integrable_const _)).const_mul _

private lemma integrable_scaledFrobeniusNormSq_sub_const [IsFiniteMeasure P]
    (S : Ω → Matrix ι ι ℝ) (A : Matrix ι ι ℝ)
    (hS_mem : ∀ i j, MemLp (fun ω ↦ S ω i j) 2 P) :
    Integrable (fun ω ↦ Matrix.scaledFrobeniusNormSq (S ω - A)) P := by
  have heq : (fun ω ↦ Matrix.scaledFrobeniusNormSq (S ω - A)) =
      fun ω ↦ (∑ i : ι, ∑ j : ι, (S ω i j - A i j) ^ 2) / (Fintype.card ι : ℝ) := by
    ext ω
    rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
    rfl
  rw [heq]
  refine (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_).div_const _
  exact ((hS_mem i j).sub (memLp_const (A i j))).integrable_sq

/-- Exact orthogonal identity `δ² = α² + β²` for any unbiased matrix estimator `S`. -/
theorem ledoitWolfDeltaSq_eq_alphaSq_add_betaSq [DecidableEq ι] [IsProbabilityMeasure P]
    {S : Ω → Matrix ι ι ℝ} {Sig : Matrix ι ι ℝ}
    (hS_mem : ∀ i j, MemLp (fun ω ↦ S ω i j) 2 P)
    (hmean : ∀ i j, (∫ ω, S ω i j ∂P) = Sig i j) :
    ledoitWolfDeltaSq P S Sig = ledoitWolfAlphaSq Sig + ledoitWolfBetaSq P S Sig := by
  have hS_int : ∀ i j, Integrable (fun ω ↦ S ω i j) P :=
    fun i j ↦ (hS_mem i j).integrable one_le_two
  let μ : ℝ := ledoitWolfMu Sig
  let D : Matrix ι ι ℝ := Sig - μ • (1 : Matrix ι ι ℝ)
  have hpt : ∀ ω, Matrix.scaledFrobeniusNormSq (S ω - ledoitWolfMu Sig • 1) =
      Matrix.scaledFrobeniusNormSq D +
        2 * Matrix.scaledFrobeniusInner D (S ω - Sig) +
        Matrix.scaledFrobeniusNormSq (S ω - Sig) := fun ω ↦ by
    have hsplit : S ω - ledoitWolfMu Sig • (1 : Matrix ι ι ℝ) = D + (S ω - Sig) := by
      dsimp only [D, μ]
      abel
    rw [hsplit, Matrix.scaledFrobeniusNormSq_add]
  rw [ledoitWolfDeltaSq_def, ledoitWolfAlphaSq_def, ledoitWolfBetaSq_def]
  simp_rw [hpt]
  have hi1 : Integrable (fun _ : Ω ↦ Matrix.scaledFrobeniusNormSq D) P := integrable_const _
  have hi2 : Integrable (fun ω ↦ 2 * Matrix.scaledFrobeniusInner D (S ω - Sig)) P :=
    (integrable_scaledFrobeniusInner_det_sub D S Sig hS_int).const_mul 2
  have hi3 : Integrable (fun ω ↦ Matrix.scaledFrobeniusNormSq (S ω - Sig)) P :=
    integrable_scaledFrobeniusNormSq_sub_const S Sig hS_mem
  have hadd1 := integral_add (hi1.add hi2) hi3
  have hadd2 := integral_add hi1 hi2
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_scaledFrobeniusInner_det_sub D S Sig hS_int hmean, mul_zero, add_zero]

/-- **Exact oracle MSE decomposition**:
for any unbiased square-integrable estimator `S` of `Sig` on a nonempty finite dimension,
`E[‖ρ₁ I + ρ₂ S - Sig‖_{F,p}^2] = (ρ₁ + (ρ₂ - 1)μ)^2 + (ρ₂ - 1)^2 α² + ρ₂^2 β²`. -/
theorem integral_scaledFrobeniusNormSq_ledoitWolfOracle_sub [DecidableEq ι]
    [IsProbabilityMeasure P] [Nonempty ι]
    {S : Ω → Matrix ι ι ℝ} {Sig : Matrix ι ι ℝ}
    (hS_mem : ∀ i j, MemLp (fun ω ↦ S ω i j) 2 P)
    (hmean : ∀ i j, (∫ ω, S ω i j ∂P) = Sig i j)
    (ρ₁ ρ₂ : ℝ) :
    ∫ ω, Matrix.scaledFrobeniusNormSq (ledoitWolfOracle ρ₁ ρ₂ (S ω) - Sig) ∂P =
      (ρ₁ + (ρ₂ - 1) * ledoitWolfMu Sig) ^ 2 +
        (ρ₂ - 1) ^ 2 * ledoitWolfAlphaSq Sig +
        ρ₂ ^ 2 * ledoitWolfBetaSq P S Sig := by
  have hS_int : ∀ i j, Integrable (fun ω ↦ S ω i j) P :=
    fun i j ↦ (hS_mem i j).integrable one_le_two
  let μ : ℝ := ledoitWolfMu Sig
  let D₀ : Matrix ι ι ℝ :=
    (ρ₁ + (ρ₂ - 1) * μ) • (1 : Matrix ι ι ℝ) + (ρ₂ - 1) • (Sig - μ • 1)
  have horth : Matrix.scaledFrobeniusInner (Sig - μ • (1 : Matrix ι ι ℝ))
      ((ρ₁ + (ρ₂ - 1) * μ) • (1 : Matrix ι ι ℝ)) = 0 := by
    simpa [μ, ledoitWolfMu_def] using
      Matrix.scaledFrobeniusInner_sub_scaled_trace_one Sig (ρ₁ + (ρ₂ - 1) * μ)
  have hD₀_norm : Matrix.scaledFrobeniusNormSq D₀ =
      (ρ₁ + (ρ₂ - 1) * μ) ^ 2 + (ρ₂ - 1) ^ 2 * ledoitWolfAlphaSq Sig := by
    dsimp only [D₀]
    rw [Matrix.scaledFrobeniusNormSq_add, Matrix.scaledFrobeniusNormSq_smul,
      Matrix.scaledFrobeniusNormSq_one, mul_one, Matrix.scaledFrobeniusNormSq_smul,
      ← ledoitWolfAlphaSq_def, Matrix.scaledFrobeniusInner_comm,
      Matrix.scaledFrobeniusInner_smul_left, horth]
    ring
  have hpt : ∀ ω, Matrix.scaledFrobeniusNormSq (ledoitWolfOracle ρ₁ ρ₂ (S ω) - Sig) =
      Matrix.scaledFrobeniusNormSq D₀ +
        (2 * ρ₂) * Matrix.scaledFrobeniusInner D₀ (S ω - Sig) +
        ρ₂ ^ 2 * Matrix.scaledFrobeniusNormSq (S ω - Sig) := fun ω ↦ by
    have hsplit : ledoitWolfOracle ρ₁ ρ₂ (S ω) - Sig = D₀ + ρ₂ • (S ω - Sig) := by
      ext i j
      simp only [D₀, ledoitWolfOracle_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      ring
    rw [hsplit, Matrix.scaledFrobeniusNormSq_add, Matrix.scaledFrobeniusInner_smul_right,
      Matrix.scaledFrobeniusNormSq_smul]
    ring
  simp_rw [hpt]
  have hi1 : Integrable (fun _ : Ω ↦ Matrix.scaledFrobeniusNormSq D₀) P := integrable_const _
  have hi2 : Integrable (fun ω ↦ (2 * ρ₂) * Matrix.scaledFrobeniusInner D₀ (S ω - Sig)) P :=
    (integrable_scaledFrobeniusInner_det_sub D₀ S Sig hS_int).const_mul _
  have hi3 : Integrable (fun ω ↦ ρ₂ ^ 2 * Matrix.scaledFrobeniusNormSq (S ω - Sig)) P :=
    (integrable_scaledFrobeniusNormSq_sub_const S Sig hS_mem).const_mul _
  have hadd1 := integral_add (hi1.add hi2) hi3
  have hadd2 := integral_add hi1 hi2
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_scaledFrobeniusInner_det_sub D₀ S Sig hS_int hmean,
    mul_zero, add_zero, integral_const_mul, hD₀_norm, ← ledoitWolfBetaSq_def]

/-- **Oracle shrinkage optimality**:
when `0 < δ²`, the pair `(ρ₁*, ρ₂*) = ((β² / δ²) * μ, α² / δ²)` minimizes the expected squared
scaled Frobenius error `E[‖ρ₁ I + ρ₂ S - Sig‖_{F,p}^2]` over all `(ρ₁, ρ₂) ∈ ℝ × ℝ`. -/
theorem ledoitWolfOracle_isMinOn [DecidableEq ι] [IsProbabilityMeasure P] [Nonempty ι]
    {S : Ω → Matrix ι ι ℝ} {Sig : Matrix ι ι ℝ}
    (hS_mem : ∀ i j, MemLp (fun ω ↦ S ω i j) 2 P)
    (hmean : ∀ i j, (∫ ω, S ω i j ∂P) = Sig i j)
    (hδ : 0 < ledoitWolfDeltaSq P S Sig) :
    IsMinOn
      (fun p : ℝ × ℝ ↦
        ∫ ω, Matrix.scaledFrobeniusNormSq (ledoitWolfOracle p.1 p.2 (S ω) - Sig) ∂P)
      Set.univ
      ((ledoitWolfBetaSq P S Sig / ledoitWolfDeltaSq P S Sig) * ledoitWolfMu Sig,
        ledoitWolfAlphaSq Sig / ledoitWolfDeltaSq P S Sig) := by
  have hsum : ledoitWolfDeltaSq P S Sig = ledoitWolfAlphaSq Sig + ledoitWolfBetaSq P S Sig :=
    ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem hmean
  set μ : ℝ := ledoitWolfMu Sig
  set α : ℝ := ledoitWolfAlphaSq Sig
  set β : ℝ := ledoitWolfBetaSq P S Sig
  set δ : ℝ := ledoitWolfDeltaSq P S Sig
  have hδ_ne : δ ≠ 0 := hδ.ne'
  intro ⟨ρ₁, ρ₂⟩ _
  change ∫ ω, Matrix.scaledFrobeniusNormSq (ledoitWolfOracle (β / δ * μ) (α / δ) (S ω) - Sig) ∂P ≤
    ∫ ω, Matrix.scaledFrobeniusNormSq (ledoitWolfOracle ρ₁ ρ₂ (S ω) - Sig) ∂P
  rw [integral_scaledFrobeniusNormSq_ledoitWolfOracle_sub hS_mem hmean,
    integral_scaledFrobeniusNormSq_ledoitWolfOracle_sub hS_mem hmean]
  have hdiff :
      ((ρ₁ + (ρ₂ - 1) * μ) ^ 2 + (ρ₂ - 1) ^ 2 * α + ρ₂ ^ 2 * β) -
        ((β / δ * μ + (α / δ - 1) * μ) ^ 2 + (α / δ - 1) ^ 2 * α + (α / δ) ^ 2 * β) =
      (ρ₁ + (ρ₂ - 1) * μ) ^ 2 + δ * (ρ₂ - α / δ) ^ 2 := by
    field_simp [hδ_ne]
    rw [hsum]
    ring
  have hnonneg : 0 ≤ (ρ₁ + (ρ₂ - 1) * μ) ^ 2 + δ * (ρ₂ - α / δ) ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hδ.le (sq_nonneg _))
  linarith

/-- Minimum MSE attained by the Ledoit–Wolf oracle equals `α² * β² / δ²`. -/
theorem ledoitWolfOracle_min_mse [DecidableEq ι] [IsProbabilityMeasure P] [Nonempty ι]
    {S : Ω → Matrix ι ι ℝ} {Sig : Matrix ι ι ℝ}
    (hS_mem : ∀ i j, MemLp (fun ω ↦ S ω i j) 2 P)
    (hmean : ∀ i j, (∫ ω, S ω i j ∂P) = Sig i j)
    (hδ : 0 < ledoitWolfDeltaSq P S Sig) :
    ∫ ω, Matrix.scaledFrobeniusNormSq
        (ledoitWolfOracle
          ((ledoitWolfBetaSq P S Sig / ledoitWolfDeltaSq P S Sig) * ledoitWolfMu Sig)
          (ledoitWolfAlphaSq Sig / ledoitWolfDeltaSq P S Sig) (S ω) - Sig) ∂P =
      (ledoitWolfAlphaSq Sig * ledoitWolfBetaSq P S Sig) / ledoitWolfDeltaSq P S Sig := by
  have hsum : ledoitWolfDeltaSq P S Sig = ledoitWolfAlphaSq Sig + ledoitWolfBetaSq P S Sig :=
    ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem hmean
  rw [integral_scaledFrobeniusNormSq_ledoitWolfOracle_sub hS_mem hmean]
  have hδ_ne : ledoitWolfDeltaSq P S Sig ≠ 0 := hδ.ne'
  field_simp [hδ_ne]
  rw [hsum]
  ring

/-- Uniqueness of the Ledoit–Wolf oracle coefficients when `0 < δ²`. -/
theorem ledoitWolfOracle_eq_min_iff [DecidableEq ι] [IsProbabilityMeasure P] [Nonempty ι]
    {S : Ω → Matrix ι ι ℝ} {Sig : Matrix ι ι ℝ}
    (hS_mem : ∀ i j, MemLp (fun ω ↦ S ω i j) 2 P)
    (hmean : ∀ i j, (∫ ω, S ω i j ∂P) = Sig i j)
    (hδ : 0 < ledoitWolfDeltaSq P S Sig) (ρ₁ ρ₂ : ℝ) :
    ∫ ω, Matrix.scaledFrobeniusNormSq (ledoitWolfOracle ρ₁ ρ₂ (S ω) - Sig) ∂P =
        (ledoitWolfAlphaSq Sig * ledoitWolfBetaSq P S Sig) / ledoitWolfDeltaSq P S Sig ↔
      ρ₁ = (ledoitWolfBetaSq P S Sig / ledoitWolfDeltaSq P S Sig) * ledoitWolfMu Sig ∧
        ρ₂ = ledoitWolfAlphaSq Sig / ledoitWolfDeltaSq P S Sig := by
  have hsum : ledoitWolfDeltaSq P S Sig = ledoitWolfAlphaSq Sig + ledoitWolfBetaSq P S Sig :=
    ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem hmean
  have hmin := ledoitWolfOracle_min_mse hS_mem hmean hδ
  rw [integral_scaledFrobeniusNormSq_ledoitWolfOracle_sub hS_mem hmean] at hmin ⊢
  set μ : ℝ := ledoitWolfMu Sig
  set α : ℝ := ledoitWolfAlphaSq Sig
  set β : ℝ := ledoitWolfBetaSq P S Sig
  set δ : ℝ := ledoitWolfDeltaSq P S Sig
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hid :
      (ρ₁ + (ρ₂ - 1) * μ) ^ 2 + (ρ₂ - 1) ^ 2 * α + ρ₂ ^ 2 * β - (α * β / δ) =
        (ρ₁ + (ρ₂ - 1) * μ) ^ 2 + δ * (ρ₂ - α / δ) ^ 2 := by
    field_simp [hδ_ne]
    rw [hsum]
    ring
  constructor
  · intro heq
    have h0 : (ρ₁ + (ρ₂ - 1) * μ) ^ 2 + δ * (ρ₂ - α / δ) ^ 2 = 0 := by linarith
    have hsq1 : (ρ₁ + (ρ₂ - 1) * μ) ^ 2 = 0 :=
      le_antisymm (by linarith [mul_nonneg hδ.le (sq_nonneg (ρ₂ - α / δ))]) (sq_nonneg _)
    have hsq2 : δ * (ρ₂ - α / δ) ^ 2 = 0 := by linarith [sq_nonneg (ρ₁ + (ρ₂ - 1) * μ)]
    have hρ₂ : ρ₂ = α / δ := by
      rcases mul_eq_zero.mp hsq2 with h | h
      · exact absurd h hδ_ne
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hρ₁ : ρ₁ = β / δ * μ := by
      have hz := sq_eq_zero_iff.mp hsq1
      rw [hρ₂] at hz
      have hβ : β = δ - α := by linarith
      field_simp [hδ_ne] at hz ⊢
      rw [hβ]
      linarith
    exact ⟨hρ₁, hρ₂⟩
  · rintro ⟨rfl, rfl⟩
    exact hmin

end OracleMSE

end PopulationOracle

/-! ### 2. Finite-Sample Ledoit–Wolf Shrinkage Estimator -/

section SampleEstimator

/-- Sample mean eigenvalue `m_n = S.trace / card ι`. -/
noncomputable def ledoitWolfSampleMeanEig {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) : ℝ :=
  S.trace / (Fintype.card ι : ℝ)

theorem ledoitWolfSampleMeanEig_def {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) :
    ledoitWolfSampleMeanEig S = S.trace / (Fintype.card ι : ℝ) :=
  rfl

/-- Unclipped finite-sample error estimator
`b̄_n^2 = (card κ)⁻² * ∑ k, ‖X_k X_kᵀ - S‖_{F,p}^2`. -/
noncomputable def ledoitWolfSampleBBarSq {κ ι : Type*} [Fintype κ] [Fintype ι]
    (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) : ℝ :=
  ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
    ∑ k : κ, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (X k).ofLp (X k).ofLp - S)

theorem ledoitWolfSampleBBarSq_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfSampleBBarSq S X = ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
      ∑ k : κ, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (X k).ofLp (X k).ofLp - S) :=
  rfl

theorem ledoitWolfSampleBBarSq_nonneg {κ ι : Type*} [Fintype κ] [Fintype ι]
    (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    0 ≤ ledoitWolfSampleBBarSq S X :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Matrix.scaledFrobeniusNormSq_nonneg _)

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-- Sample dispersion around the scaled identity:
`d_n^2 = ‖S - m_n • 1‖_{F,p}^2`. -/
noncomputable def ledoitWolfSampleDSq (S : Matrix ι ι ℝ) : ℝ :=
  Matrix.scaledFrobeniusNormSq (S - ledoitWolfSampleMeanEig S • 1)

theorem ledoitWolfSampleDSq_def (S : Matrix ι ι ℝ) :
    ledoitWolfSampleDSq S = Matrix.scaledFrobeniusNormSq (S - ledoitWolfSampleMeanEig S • 1) :=
  rfl

theorem ledoitWolfSampleDSq_nonneg (S : Matrix ι ι ℝ) : 0 ≤ ledoitWolfSampleDSq S :=
  Matrix.scaledFrobeniusNormSq_nonneg _

/-- Clipped sample error estimator `b_n^2 = min(b̄_n^2, d_n^2)`. -/
noncomputable def ledoitWolfSampleBSq (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) : ℝ :=
  min (ledoitWolfSampleBBarSq S X) (ledoitWolfSampleDSq S)

theorem ledoitWolfSampleBSq_def (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfSampleBSq S X = min (ledoitWolfSampleBBarSq S X) (ledoitWolfSampleDSq S) :=
  rfl

theorem ledoitWolfSampleBSq_nonneg (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    0 ≤ ledoitWolfSampleBSq S X :=
  le_min (ledoitWolfSampleBBarSq_nonneg S X) (ledoitWolfSampleDSq_nonneg S)

theorem ledoitWolfSampleBSq_le_dSq (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfSampleBSq S X ≤ ledoitWolfSampleDSq S :=
  min_le_right _ _

/-- Signal dispersion estimator `a_n^2 = d_n^2 - b_n^2`. -/
noncomputable def ledoitWolfSampleASq (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) : ℝ :=
  ledoitWolfSampleDSq S - ledoitWolfSampleBSq S X

theorem ledoitWolfSampleASq_def (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfSampleASq S X = ledoitWolfSampleDSq S - ledoitWolfSampleBSq S X :=
  rfl

theorem ledoitWolfSampleASq_nonneg (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    0 ≤ ledoitWolfSampleASq S X :=
  sub_nonneg.mpr (ledoitWolfSampleBSq_le_dSq S X)

theorem ledoitWolfSampleBSq_add_aSq (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfSampleBSq S X + ledoitWolfSampleASq S X = ledoitWolfSampleDSq S :=
  add_sub_cancel _ _

/-- Normalized shrinkage weight `w_n = b_n^2 / d_n^2` (`1` when `d_n^2 = 0`). -/
noncomputable def ledoitWolfShrinkageWeight (S : Matrix ι ι ℝ)
    (X : κ → EuclideanSpace ℝ ι) : ℝ :=
  if ledoitWolfSampleDSq S = 0 then 1
  else ledoitWolfSampleBSq S X / ledoitWolfSampleDSq S

theorem ledoitWolfShrinkageWeight_def (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfShrinkageWeight S X =
      if ledoitWolfSampleDSq S = 0 then 1
      else ledoitWolfSampleBSq S X / ledoitWolfSampleDSq S :=
  rfl

theorem ledoitWolfShrinkageWeight_nonneg (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    0 ≤ ledoitWolfShrinkageWeight S X := by
  rw [ledoitWolfShrinkageWeight_def]
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (ledoitWolfSampleBSq_nonneg S X) (ledoitWolfSampleDSq_nonneg S)

theorem ledoitWolfShrinkageWeight_le_one (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfShrinkageWeight S X ≤ 1 := by
  rw [ledoitWolfShrinkageWeight]
  split_ifs with h0
  · exact le_rfl
  · have hpos : 0 < ledoitWolfSampleDSq S :=
      lt_of_le_of_ne (ledoitWolfSampleDSq_nonneg S) (Ne.symm h0)
    exact (div_le_one hpos).mpr (ledoitWolfSampleBSq_le_dSq S X)

/-- Finite-sample Ledoit–Wolf covariance estimator:
`S* = (b_n^2 / d_n^2) m_n • 1 + (a_n^2 / d_n^2) • S` (`m_n • 1` when `d_n^2 = 0`). -/
noncomputable def ledoitWolfEstimate (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  let w := ledoitWolfShrinkageWeight S X
  (w * ledoitWolfSampleMeanEig S) • (1 : Matrix ι ι ℝ) + (1 - w) • S

theorem ledoitWolfEstimate_def (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfEstimate S X =
      (ledoitWolfShrinkageWeight S X * ledoitWolfSampleMeanEig S) • (1 : Matrix ι ι ℝ) +
        (1 - ledoitWolfShrinkageWeight S X) • S :=
  rfl

/-- Exact oracle-parameter form of `ledoitWolfEstimate` whenever `0 < ledoitWolfSampleDSq S`. -/
theorem ledoitWolfEstimate_eq_oracle (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι)
    (hd : 0 < ledoitWolfSampleDSq S) :
    ledoitWolfEstimate S X =
      ledoitWolfOracle
        ((ledoitWolfSampleBSq S X / ledoitWolfSampleDSq S) * ledoitWolfSampleMeanEig S)
        (ledoitWolfSampleASq S X / ledoitWolfSampleDSq S) S := by
  have hne : ledoitWolfSampleDSq S ≠ 0 := hd.ne'
  rw [ledoitWolfEstimate_def, ledoitWolfOracle_def]
  simp only [ledoitWolfShrinkageWeight, hne, ↓reduceIte, ledoitWolfSampleASq_def,
    sub_div, div_self hne]

/-- Convex-combination identity around `m_n • 1` and `S - m_n • 1`. -/
theorem ledoitWolfEstimate_eq_meanEig_add (S : Matrix ι ι ℝ) (X : κ → EuclideanSpace ℝ ι) :
    ledoitWolfEstimate S X =
      ledoitWolfSampleMeanEig S • (1 : Matrix ι ι ℝ) +
        (1 - ledoitWolfShrinkageWeight S X) • (S - ledoitWolfSampleMeanEig S • 1) := by
  ext i j
  simp only [ledoitWolfEstimate_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  ring

/-- When `d_n^2 = 0` on a nonempty finite dimension, `S = m_n • 1` and `S* = S`. -/
theorem ledoitWolfEstimate_of_dSq_eq_zero [Nonempty ι] (S : Matrix ι ι ℝ)
    (X : κ → EuclideanSpace ℝ ι) (hd : ledoitWolfSampleDSq S = 0) :
    ledoitWolfEstimate S X = S := by
  have hsub : S - ledoitWolfSampleMeanEig S • (1 : Matrix ι ι ℝ) = 0 :=
    (Matrix.scaledFrobeniusNormSq_eq_zero_iff _).mp hd
  rw [ledoitWolfEstimate_def]
  simp only [ledoitWolfShrinkageWeight, hd, ↓reduceIte, one_mul, sub_self, zero_smul, add_zero]
  exact (sub_eq_zero.mp hsub).symm

theorem isSymm_ledoitWolfEstimate {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (X : κ → EuclideanSpace ℝ ι) :
    (ledoitWolfEstimate S X).IsSymm :=
  (Matrix.isSymm_one.smul _).add (hS.smul _)

theorem isHermitian_ledoitWolfEstimate {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (X : κ → EuclideanSpace ℝ ι) :
    (ledoitWolfEstimate S X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_ledoitWolfEstimate hS.isSymm X)

/-- Positive semidefiniteness of `ledoitWolfEstimate S X` whenever `S.PosSemidef`. -/
theorem posSemidef_ledoitWolfEstimate {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (X : κ → EuclideanSpace ℝ ι) :
    (ledoitWolfEstimate S X).PosSemidef := by
  have hw0 := ledoitWolfShrinkageWeight_nonneg S X
  have hw1 := ledoitWolfShrinkageWeight_le_one S X
  have hm : 0 ≤ ledoitWolfSampleMeanEig S := by
    rw [ledoitWolfSampleMeanEig_def]
    exact div_nonneg hS.trace_nonneg (Nat.cast_nonneg _)
  rw [ledoitWolfEstimate_def]
  exact (Matrix.PosSemidef.one.smul (mul_nonneg hw0 hm)).add (hS.smul (sub_nonneg.mpr hw1))

/-- Strict positive definiteness of `ledoitWolfEstimate S X` whenever `S.PosSemidef`,
`0 < ledoitWolfSampleMeanEig S`, and `0 < ledoitWolfShrinkageWeight S X`. -/
theorem posDef_ledoitWolfEstimate {S : Matrix ι ι ℝ} {X : κ → EuclideanSpace ℝ ι}
    (hS : S.PosSemidef) (hm : 0 < ledoitWolfSampleMeanEig S)
    (hw : 0 < ledoitWolfShrinkageWeight S X) :
    (ledoitWolfEstimate S X).PosDef := by
  have hw1 := ledoitWolfShrinkageWeight_le_one S X
  rw [ledoitWolfEstimate_def]
  exact (Matrix.PosDef.one.smul (mul_pos hw hm)).add_posSemidef (hS.smul (sub_nonneg.mpr hw1))

/-- Exact sorted eigenvalue compression of `ledoitWolfEstimate`: each eigenvalue of `S*` is
the convex combination `w_n * m_n + (1 - w_n) * λ_k(S)` in the same order. -/
theorem eigenvalues₀_ledoitWolfEstimate_eq {S : Matrix ι ι ℝ} (hS : S.IsHermitian)
    (X : κ → EuclideanSpace ℝ ι) (k : Fin (Fintype.card ι)) :
    (isHermitian_ledoitWolfEstimate hS X).eigenvalues₀ k =
      ledoitWolfShrinkageWeight S X * ledoitWolfSampleMeanEig S +
        (1 - ledoitWolfShrinkageWeight S X) * hS.eigenvalues₀ k := by
  let w : ℝ := ledoitWolfShrinkageWeight S X
  let m : ℝ := ledoitWolfSampleMeanEig S
  have h1w : 0 ≤ 1 - w := sub_nonneg.mpr (ledoitWolfShrinkageWeight_le_one S X)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let v := hT.eigenvectorBasis finrank_euclideanSpace
  have hv : ∀ i,
      (ledoitWolfEstimate S X).toEuclideanLin (v i) =
        ((w * m + (1 - w) * hS.eigenvalues₀ i : ℝ)) • v i := fun i ↦ by
    have hSi : S.toEuclideanLin (v i) = (hS.eigenvalues₀ i : ℝ) • v i :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace i
    have h1i : (1 : Matrix ι ι ℝ).toEuclideanLin (v i) = v i := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]; rfl
    rw [ledoitWolfEstimate_def, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, h1i, hSi, smul_smul, add_smul]
  have hanti : Antitone (fun i ↦ w * m + (1 - w) * hS.eigenvalues₀ i) := fun i j hij ↦
    add_le_add_right (mul_le_mul_of_nonneg_left (hS.eigenvalues₀_antitone hij) h1w) _
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_ledoitWolfEstimate hS X))
    finrank_euclideanSpace v.toBasis hanti hv
  simpa only [Matrix.IsHermitian.eigenvalues₀] using congrFun heq k

end SampleEstimator

/-! ### 3. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

open TauCeti.Probability
open scoped ENNReal NNReal

private lemma integrable_prod_rademacherMeasure {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (rademacherMeasure.prod rademacherMeasure)) :
    Integrable f (rademacherMeasure.prod rademacherMeasure) :=
  (integrable_prod_iff hf).mpr
    ⟨ae_of_all _ fun _ ↦ integrable_rademacherMeasure _, integrable_rademacherMeasure _⟩

private lemma integral_prod_rademacherMeasure {f : ℝ × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (rademacherMeasure.prod rademacherMeasure)) :
    ∫ ω, f ω ∂(rademacherMeasure.prod rademacherMeasure) =
      (f (-1, -1) + f (-1, 1) + f (1, -1) + f (1, 1)) / 4 := by
  rw [integral_prod f (integrable_prod_rademacherMeasure hf)]
  simp_rw [integral_rademacherMeasure, smul_eq_mul]
  ring

/-- Concrete two-dimensional probabilistic Rademacher witness (`n = 2`, `p = 2`) with
anisotropic population covariance `Sig = diag(4, 1)` (`α² = 9/4`, `β² = 2`, `δ² = 17/4`),
showing strict MSE improvement of the oracle shrinkage `20/17 • 1 + 9/17 • S` (`18/17 < 2`)
over the unshrunk sample second-moment matrix `S`. -/
theorem exists_fin2_rademacher_ledoitWolf_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P)
        (S : (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (Sig : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ i j, MemLp (fun ω ↦ S ω i j) 2 P) ∧
        (∀ i j, (∫ ω, S ω i j ∂P) = Sig i j) ∧
        ledoitWolfMu Sig = 5 / 2 ∧
        ledoitWolfAlphaSq Sig = 9 / 4 ∧
        ledoitWolfBetaSq P S Sig = 2 ∧
        ledoitWolfDeltaSq P S Sig = 17 / 4 ∧
        IsMinOn
          (fun p : ℝ × ℝ ↦
            ∫ ω, Matrix.scaledFrobeniusNormSq (ledoitWolfOracle p.1 p.2 (S ω) - Sig) ∂P)
          Set.univ (20 / 17, 9 / 17) ∧
        ∫ ω, Matrix.scaledFrobeniusNormSq
            (ledoitWolfOracle (20 / 17 : ℝ) (9 / 17 : ℝ) (S ω) - Sig) ∂P = 18 / 17 ∧
        (18 / 17 : ℝ) < ledoitWolfBetaSq P S Sig := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, !₂[1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let P : Measure (ℝ × ℝ) := rademacherMeasure.prod rademacherMeasure
  let hP : IsProbabilityMeasure P := inferInstance
  let X : Fin 2 → (ℝ × ℝ) → Fin 2 → ℝ := fun k ω i ↦
    if k = 0 then (if i = 0 then 2 * ω.1 else 1) else (if i = 0 then 2 * ω.2 else 1)
  let S : (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ω ↦ TauCeti.sampleSecondMoment (fun k i ↦ X k ω i)
  let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have hS_meas : ∀ i j, Measurable (fun ω ↦ S ω i j) := fun i j ↦ by
    simp only [S, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
      Fin.sum_univ_two, star_trivial, X]
    fun_prop
  have hS_mem : ∀ i j, MemLp (fun ω ↦ S ω i j) 2 P := fun i j ↦
    (memLp_two_iff_integrable_sq_norm (hS_meas i j).aestronglyMeasurable).mpr
      (integrable_prod_rademacherMeasure
        (((hS_meas i j).norm.pow_const 2).aestronglyMeasurable))
  have hmean : ∀ i j, (∫ ω, S ω i j ∂P) = Sig i j := fun i j ↦ by
    rw [integral_prod_rademacherMeasure (hS_meas i j).aestronglyMeasurable]
    fin_cases i <;> fin_cases j <;>
      · simp only [S, Sig, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
          Fin.sum_univ_two, X, Matrix.diagonal_apply]
        norm_num
  have hμ : ledoitWolfMu Sig = 5 / 2 := by
    simp [ledoitWolfMu_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Sig]
    norm_num
  have hα : ledoitWolfAlphaSq Sig = 9 / 4 := by
    rw [ledoitWolfAlphaSq_def, Matrix.scaledFrobeniusNormSq_eq_sum_sq, Fin.sum_univ_two, hμ]
    simp [Sig]
    norm_num
  have hβ_meas : Measurable (fun ω ↦ Matrix.scaledFrobeniusNormSq (S ω - Sig)) := by
    simp only [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((hS_meas i j).sub measurable_const).pow_const 2).div_const _)
  have hβ : ledoitWolfBetaSq P S Sig = 2 := by
    rw [ledoitWolfBetaSq_def, integral_prod_rademacherMeasure hβ_meas.aestronglyMeasurable]
    simp [Matrix.scaledFrobeniusNormSq_eq_sum_sq, Fin.sum_univ_two, S, Sig,
      TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum, X]
    norm_num
  have hδ_eq : ledoitWolfDeltaSq P S Sig = 17 / 4 := by
    rw [ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem hmean, hα, hβ]
    norm_num
  have hδ_pos : 0 < ledoitWolfDeltaSq P S Sig := by linarith
  have hmin := ledoitWolfOracle_isMinOn hS_mem hmean hδ_pos
  have hmse := ledoitWolfOracle_min_mse hS_mem hmean hδ_pos
  rw [hα, hβ, hδ_eq, hμ] at hmin hmse
  have hcoef1 : (2 : ℝ) / (17 / 4) * (5 / 2) = 20 / 17 := by norm_num
  have hcoef2 : (9 / 4 : ℝ) / (17 / 4) = 9 / 17 := by norm_num
  have hval : (9 / 4 * 2 : ℝ) / (17 / 4) = 18 / 17 := by norm_num
  rw [hcoef1, hcoef2] at hmin hmse
  rw [hval] at hmse
  refine ⟨hnt, P, hP, S, Sig, hS_mem, hmean, hμ, hα, hβ, hδ_eq, hmin, hmse, ?_⟩
  linarith

/-- Concrete two-dimensional rank-one singular-to-PD witness (`n = 2`, `p = 2`):
starting from a singular sample second-moment matrix `S = diag(5/2, 0)`, Ledoit–Wolf shrinkage
produces interior weight `w = 9/25` and strictly positive-definite estimate
`S* = diag(41/20, 9/20)`. -/
theorem exists_fin2_rankOne_ledoitWolf_posDef_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
        S = TauCeti.sampleSecondMoment (fun k i ↦ X k i) ∧
        S.det = 0 ∧
        ¬ S.PosDef ∧
        ledoitWolfShrinkageWeight S X = 9 / 25 ∧
        (ledoitWolfEstimate S X).PosDef ∧
        0 < (ledoitWolfEstimate S X).det := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, !₂[1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then !₂[2, 0] else !₂[1, 0]
  let S : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.sampleSecondMoment fun k i ↦ X k i
  have hS_eq : S = Matrix.diagonal ![5 / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [S, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
        Fin.sum_univ_two, X]
      norm_num
    all_goals
      simp [S, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
        Fin.sum_univ_two, X]
  have hdet0 : S.det = 0 := by
    rw [hS_eq, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hnot_pd : ¬ S.PosDef := fun hpd ↦ hpd.det_pos.ne' hdet0
  have hm : ledoitWolfSampleMeanEig S = 5 / 4 := by
    simp [ledoitWolfSampleMeanEig_def, hS_eq, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have hd : ledoitWolfSampleDSq S = 25 / 16 := by
    rw [ledoitWolfSampleDSq_def, hm, Matrix.scaledFrobeniusNormSq_eq_sum_sq, Fin.sum_univ_two,
      hS_eq]
    simp
    norm_num
  have hbbar : ledoitWolfSampleBBarSq S X = 9 / 16 := by
    rw [ledoitWolfSampleBBarSq_def]
    simp_rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq, Fin.sum_univ_two, hS_eq]
    simp [X]
    norm_num
  have hb : ledoitWolfSampleBSq S X = 9 / 16 := by
    rw [ledoitWolfSampleBSq_def, hbbar, hd]
    norm_num
  have hw : ledoitWolfShrinkageWeight S X = 9 / 25 := by
    have hne : ledoitWolfSampleDSq S ≠ 0 := by rw [hd]; norm_num
    rw [ledoitWolfShrinkageWeight]
    split_ifs with h0
    · exact absurd h0 hne
    · rw [hb, hd]
      norm_num
  have hS_psd : S.PosSemidef := by
    rw [hS_eq]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hm_pos : 0 < ledoitWolfSampleMeanEig S := by linarith
  have hw_pos : 0 < ledoitWolfShrinkageWeight S X := by linarith
  have hpd := posDef_ledoitWolfEstimate hS_psd hm_pos hw_pos
  exact ⟨hnt, X, S, rfl, hdet0, hnot_pd, hw, hpd, hpd.det_pos⟩

end Witnesses

end ProbabilityTheory
