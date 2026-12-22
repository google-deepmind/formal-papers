module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Matrix Square-Root Continuity, Matrix Slutsky Perturbations, and Multivariate Hall–Heyde CLTs

This module develops three tools for multivariate asymptotic normality in stochastic regression and
adaptive estimation:

1. **Positive-definite square-root algebra and continuity** (`Matrix.PosDef.posDef_cfc_sqrt`,
   `Matrix.PosDef.inv_cfc_sqrt_mul_cfc_sqrt`, `Matrix.PosDef.cfc_sqrt_mul_inv_cfc_sqrt`,
   `Matrix.PosDef.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt`, `Matrix.PosDef.inv_mul_cfc_sqrt`,
   `Matrix.PosDef.inv_cfc_sqrt_transpose`, `Matrix.PosDef.inv_cfc_sqrt_mul_transpose`,
   `Matrix.PosSemidef.tendsto_cfc_sqrt`, `Matrix.PosDef.eventually_posDef_of_isHermitian`,
   `Matrix.PosDef.eventually_isUnit`, `Matrix.PosDef.tendsto_inv`,
   `Matrix.PosDef.tendsto_cfc_sqrt_of_isHermitian`,
   `Matrix.PosDef.tendsto_inv_cfc_sqrt_of_isHermitian`,
   `Matrix.PosDef.tendsto_inv_cfc_sqrt`): square-root inversion identities and filter-limit
   continuity of `CFC.sqrt`, `(CFC.sqrt ·)⁻¹`, and `Matrix.inv` on positive semidefinite and
   positive definite real matrices.
2. **Almost-sure and eventual-equality bridges, forward matrix Slutsky, and inverse matrix equation
   Slutsky theorems** (`MeasureTheory.tendsto_measureReal_dist_ge_of_tendsto_ae`,
   `MeasureTheory.tendsto_measureReal_ne_of_ae_eventually_eq`,
   `MeasureTheory.TendstoInDistribution.congr_ae_eventually_eq`,
   `MeasureTheory.TendstoInDistribution.matrix_toEuclideanLin_of_tendsto_measure_entrywise`,
   `MeasureTheory.TendstoInDistribution.matrix_toEuclideanLin_of_tendsto_ae`,
   `ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae`,
   `ProbabilityTheory.tendstoInDistribution_of_ae_eventually_mul_eq`,
   `ProbabilityTheory.tendstoInDistribution_inv_sigma_sqrt_of_ae_eventually_mul_eq`,
   `ProbabilityTheory.tendstoInDistribution_inv_sigma_sqrt_hat_of_ae_eventually_mul_eq`):
   forward random-matrix multiplication Slutsky theorems (in probability and almost surely) and
   asymptotic normality transfer across random matrix equations `C_n V_n = U_n` holding eventually
   almost surely with `C_n → M⋆` (`M⋆` positive definite).
3. **Deterministic Cesàro bound and multivariate Hall–Heyde martingale CLT via Cramér–Wold**
   (`Real.tendsto_inv_mul_sum_Icc_mul_zero_of_tendsto_zero_of_bdd`,
   `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian`,
   `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_whitened_sum_Icc_multivariateGaussian`):
   multivariate Hall–Heyde central limit theorems for adapted bounded predictors multiplied by
   scalar square-integrable martingale differences satisfying conditional Lindeberg, asymptotic
   homoscedasticity, and empirical Gram convergence, together with `[Nontrivial]` non-vacuity
   witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Matrix.PosDef.posDef_cfc_sqrt`, `Matrix.PosDef.inv_cfc_sqrt_mul_cfc_sqrt`,
  `Matrix.PosDef.cfc_sqrt_mul_inv_cfc_sqrt`, `Matrix.PosDef.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt`,
  `Matrix.PosDef.inv_mul_cfc_sqrt`, `Matrix.PosDef.inv_cfc_sqrt_transpose`,
  `Matrix.PosDef.inv_cfc_sqrt_mul_transpose`: positive-definite real square-root identities.
* `Matrix.PosSemidef.tendsto_cfc_sqrt`, `Matrix.PosDef.eventually_posDef_of_isHermitian`,
  `Matrix.PosDef.eventually_isUnit`, `Matrix.PosDef.tendsto_inv`,
  `Matrix.PosDef.tendsto_cfc_sqrt_of_isHermitian`,
  `Matrix.PosDef.tendsto_inv_cfc_sqrt_of_isHermitian`,
  `Matrix.PosDef.tendsto_inv_cfc_sqrt`: continuity of `CFC.sqrt`, `(CFC.sqrt ·)⁻¹`, and
  `Matrix.inv` along arbitrary filters.
* `MeasureTheory.tendsto_measureReal_dist_ge_of_tendsto_ae`,
  `MeasureTheory.tendsto_measureReal_ne_of_ae_eventually_eq`,
  `MeasureTheory.TendstoInDistribution.congr_ae_eventually_eq`,
  `MeasureTheory.TendstoInDistribution.matrix_toEuclideanLin_of_tendsto_measure_entrywise`,
  `MeasureTheory.TendstoInDistribution.matrix_toEuclideanLin_of_tendsto_ae`: almost-sure
  convergence bridges and forward matrix Slutsky theorems.
* `ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae`,
  `ProbabilityTheory.tendstoInDistribution_of_ae_eventually_mul_eq`,
  `ProbabilityTheory.tendstoInDistribution_inv_sigma_sqrt_of_ae_eventually_mul_eq`,
  `ProbabilityTheory.tendstoInDistribution_inv_sigma_sqrt_hat_of_ae_eventually_mul_eq`:
  Gaussian matrix Slutsky and inverse matrix equation Slutsky theorems.
* `Real.tendsto_inv_mul_sum_Icc_mul_zero_of_tendsto_zero_of_bdd`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_whitened_sum_Icc_multivariateGaussian`,
  `ProbabilityTheory.exists_matrixSlutsky_and_inverseEq_witness`: Cesàro lemma, multivariate
  Hall–Heyde martingale CLTs, and `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Positive-Definite Matrix Square-Root Algebra and Continuity -/

namespace Matrix

section SqrtPosDefFinite

/-- **Eventual positive definiteness of Hermitian limits**: if `M_seq → M` along a filter `l` with
`M.PosDef` and eventually `(M_seq n).IsHermitian`, then eventually `(M_seq n).PosDef`. -/
theorem PosDef.eventually_posDef_of_isHermitian {ι : Type*} [Finite ι] {α : Type*} {l : Filter α}
    {M_seq : α → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef) (hlim : Tendsto M_seq l (𝓝 M))
    (hherm : ∀ᶠ n in l, (M_seq n).IsHermitian) :
    ∀ᶠ n in l, (M_seq n).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hopen := TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)
  have hmem : M ∈ {N : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ N *ᵥ x)} :=
    fun x hx ↦ hM.re_dotProduct_pos hx
  have hev : ∀ᶠ n in l, ∀ x : ι → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ (M_seq n) *ᵥ x) :=
    hlim.eventually (hopen.mem_nhds hmem)
  filter_upwards [hherm, hev] with n hn_herm hn_pos
  exact PosDef.of_dotProduct_mulVec_pos hn_herm fun x hx ↦ by
    simpa only [RCLike.re_to_real] using hn_pos x hx

end SqrtPosDefFinite

section SqrtContinuity

local instance matrixSlutskyInstNonUnitalCFCMatrix {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

variable {ι : Type*} [Fintype ι]

/-- The continuous-functional-calculus square root of a positive-definite real matrix is positive
definite. -/
theorem PosDef.posDef_cfc_sqrt {M : Matrix ι ι ℝ} (hM : M.PosDef) : (CFC.sqrt M).PosDef := by
  classical
  have hpsd : (CFC.sqrt M).PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hdet : (CFC.sqrt M).det ≠ 0 := by
    intro h0
    have hpos := hM.det_pos
    rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet

/-- **Continuity of `CFC.sqrt` along a filter on positive semidefinite real matrices**: if
`M_seq → M` along a filter `l` with `M.PosSemidef` and eventually `(M_seq n).PosSemidef`, then
`CFC.sqrt (M_seq n) → CFC.sqrt M` along `l`. -/
theorem PosSemidef.tendsto_cfc_sqrt {α : Type*} {l : Filter α} {M_seq : α → Matrix ι ι ℝ}
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hlim : Tendsto M_seq l (𝓝 M))
    (hpsd : ∀ᶠ n in l, (M_seq n).PosSemidef) :
    Tendsto (fun n ↦ CFC.sqrt (M_seq n)) l (𝓝 (CFC.sqrt M)) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hcont : ContinuousWithinAt CFC.sqrt {A : Matrix ι ι ℝ | 0 ≤ A} M :=
    CFC.continuousOn_sqrt M hM.nonneg
  have hwithin : Tendsto M_seq l (𝓝[{A : Matrix ι ι ℝ | 0 ≤ A}] M) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within M_seq hlim
      (hpsd.mono fun _ h ↦ h.nonneg)
  exact hcont.tendsto.comp hwithin

/-- **Continuity of `CFC.sqrt` along a filter of Hermitian matrices converging to a
positive-definite limit**: if `M_seq → M` along `l` with `M.PosDef` and eventually
`(M_seq n).IsHermitian`, then `CFC.sqrt (M_seq n) → CFC.sqrt M` along `l`. -/
theorem PosDef.tendsto_cfc_sqrt_of_isHermitian {α : Type*} {l : Filter α}
    {M_seq : α → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hlim : Tendsto M_seq l (𝓝 M)) (hherm : ∀ᶠ n in l, (M_seq n).IsHermitian) :
    Tendsto (fun n ↦ CFC.sqrt (M_seq n)) l (𝓝 (CFC.sqrt M)) :=
  hM.posSemidef.tendsto_cfc_sqrt hlim
    ((hM.eventually_posDef_of_isHermitian hlim hherm).mono fun _ h ↦ h.posSemidef)

end SqrtContinuity

section SqrtAlgebraAndContinuity

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left inverse identity `(CFC.sqrt M)⁻¹ * CFC.sqrt M = 1` for positive-definite real `M`. -/
theorem PosDef.inv_cfc_sqrt_mul_cfc_sqrt {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.posDef_cfc_sqrt.det_pos.ne')

/-- Right inverse identity `CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1` for positive-definite real `M`. -/
theorem PosDef.cfc_sqrt_mul_inv_cfc_sqrt {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.posDef_cfc_sqrt.det_pos.ne')

/-- Whitening identity `(CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹ = 1` for positive-definite real `M`. -/
theorem PosDef.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹ = 1 := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  calc
    (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹
        = (CFC.sqrt M)⁻¹ * (CFC.sqrt M * CFC.sqrt M) * (CFC.sqrt M)⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * (CFC.sqrt M * (CFC.sqrt M)⁻¹) := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hM.inv_cfc_sqrt_mul_cfc_sqrt, hM.cfc_sqrt_mul_inv_cfc_sqrt, Matrix.mul_one]

/-- Product identity `M⁻¹ * CFC.sqrt M = (CFC.sqrt M)⁻¹` for positive-definite real `M`. -/
theorem PosDef.inv_mul_cfc_sqrt {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M⁻¹ * CFC.sqrt M = (CFC.sqrt M)⁻¹ := by
  have h1 : M⁻¹ * (CFC.sqrt M * CFC.sqrt M) = 1 := by
    rw [CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  calc
    M⁻¹ * CFC.sqrt M = (M⁻¹ * CFC.sqrt M) * (CFC.sqrt M * (CFC.sqrt M)⁻¹) := by
      rw [hM.cfc_sqrt_mul_inv_cfc_sqrt, Matrix.mul_one]
    _ = (M⁻¹ * (CFC.sqrt M * CFC.sqrt M)) * (CFC.sqrt M)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt M)⁻¹ := by rw [h1, Matrix.one_mul]

/-- Symmetry of `(CFC.sqrt M)⁻¹` for positive-definite real `M`. -/
theorem PosDef.inv_cfc_sqrt_transpose {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ᵀ = (CFC.sqrt M)⁻¹ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have htr : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.posDef_cfc_sqrt.isHermitian.eq]
  rw [htr]

/-- Factorization `(CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ᵀ = M⁻¹` for positive-definite real `M`. -/
theorem PosDef.inv_cfc_sqrt_mul_transpose {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ᵀ = M⁻¹ := by
  rw [hM.inv_cfc_sqrt_transpose, hM.posSemidef.inv_sqrt,
    CFC.sqrt_mul_sqrt_self M⁻¹ hM.inv.posSemidef.nonneg]

/-- **Eventual invertibility near a positive-definite real matrix**: if `M_seq → M` along `l` with
`M.PosDef`, then eventually `IsUnit (M_seq n)`. -/
theorem PosDef.eventually_isUnit {α : Type*} {l : Filter α} {M_seq : α → Matrix ι ι ℝ}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hlim : Tendsto M_seq l (𝓝 M)) :
    ∀ᶠ n in l, IsUnit (M_seq n) := by
  have hdet : Tendsto (fun n ↦ (M_seq n).det) l (𝓝 M.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hlim
  filter_upwards [hdet.eventually (isOpen_ne.mem_nhds hM.det_pos.ne')] with n hn
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)

/-- **Continuity of matrix inversion at a positive-definite real matrix**: if `M_seq → M` along `l`
with `M.PosDef`, then `(M_seq n)⁻¹ → M⁻¹` along `l`. -/
theorem PosDef.tendsto_inv {α : Type*} {l : Filter α} {M_seq : α → Matrix ι ι ℝ}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hlim : Tendsto M_seq l (𝓝 M)) :
    Tendsto (fun n ↦ (M_seq n)⁻¹) l (𝓝 M⁻¹) := by
  have hcont : ContinuousAt Inv.inv M := by
    apply continuousAt_matrix_inv M
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hM.det_pos.ne'
  exact hcont.tendsto.comp hlim

/-- **Continuity of `(CFC.sqrt ·)⁻¹` along a filter of Hermitian matrices converging to a
positive-definite limit**: if `M_seq → M` along `l` with `M.PosDef` and eventually
`(M_seq n).IsHermitian`, then `(CFC.sqrt (M_seq n))⁻¹ → (CFC.sqrt M)⁻¹` along `l`. -/
theorem PosDef.tendsto_inv_cfc_sqrt_of_isHermitian {α : Type*} {l : Filter α}
    {M_seq : α → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hlim : Tendsto M_seq l (𝓝 M)) (hherm : ∀ᶠ n in l, (M_seq n).IsHermitian) :
    Tendsto (fun n ↦ (CFC.sqrt (M_seq n))⁻¹) l (𝓝 ((CFC.sqrt M)⁻¹)) :=
  hM.posDef_cfc_sqrt.tendsto_inv (hM.tendsto_cfc_sqrt_of_isHermitian hlim hherm)

/-- **Continuity of `(CFC.sqrt ·)⁻¹` along a filter of positive semidefinite matrices converging
to a positive-definite limit**. -/
theorem PosDef.tendsto_inv_cfc_sqrt {α : Type*} {l : Filter α} {M_seq : α → Matrix ι ι ℝ}
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (hlim : Tendsto M_seq l (𝓝 M))
    (hpsd : ∀ᶠ n in l, (M_seq n).PosSemidef) :
    Tendsto (fun n ↦ (CFC.sqrt (M_seq n))⁻¹) l (𝓝 ((CFC.sqrt M)⁻¹)) :=
  hM.tendsto_inv_cfc_sqrt_of_isHermitian hlim (hpsd.mono fun _ h ↦ h.isHermitian)

end SqrtAlgebraAndContinuity

end Matrix

/-! ### 2. Almost-Sure Bridges and Forward Matrix Slutsky Theorems -/

namespace MeasureTheory

section AlmostSureBridges

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- **Almost-sure convergence implies `Measure.real` convergence in probability**: on a finite
measure space, if `X n : Ω → E` are `P`-a.e. measurable into a second-countable pseudometric Borel
space `E` and `X n ω → c` for `P`-a.e. `ω`, then `P.real {ω | ε ≤ dist (X n ω) c} → 0` for every
`ε > 0`. -/
theorem tendsto_measureReal_dist_ge_of_tendsto_ae [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {c : E}
    (hX : ∀ n, AEMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist (X n ω) c}) atTop (𝓝 0) := by
  have htm : TendstoInMeasure P X atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX n).aestronglyMeasurable) hae
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  have hlim_enn : Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ edist (X n ω) c}) atTop (𝓝 0) :=
    htm (ENNReal.ofReal ε) hε_pos
  have hlim_real :
      Tendsto (fun n ↦ P.real {ω | ENNReal.ofReal ε ≤ edist (X n ω) c}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
  refine hlim_real.congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, edist_dist]
  exact ENNReal.ofReal_le_ofReal_iff (dist_nonneg (x := X n ω) (y := c))

/-- **Eventual almost-sure equality implies vanishing disagreement probability**: on a finite
measure space, if `X n, Y n : Ω → E` are `P`-a.e. measurable into a second-countable `T2` Borel
space `E` and `∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Y n ω`, then `P.real {ω | X n ω ≠ Y n ω} → 0`. -/
theorem tendsto_measureReal_ne_of_ae_eventually_eq [TopologicalSpace E] [T2Space E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X Y : ℕ → Ω → E}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, X n ω = Y n ω) :
    Tendsto (fun n ↦ P.real {ω | X n ω ≠ Y n ω}) atTop (𝓝 0) := by
  have hmeas_ne : ∀ k, NullMeasurableSet {ω | X k ω ≠ Y k ω} P := fun k ↦ by
    have hdiag : MeasurableSet (Set.diagonal E) := isClosed_diagonal.measurableSet
    have heq_set : {ω | X k ω = Y k ω} = (fun ω ↦ (X k ω, Y k ω)) ⁻¹' Set.diagonal E := rfl
    have hmeas_eq : NullMeasurableSet {ω | X k ω = Y k ω} P :=
      heq_set ▸ ((hX k).prodMk (hY k)).nullMeasurable hdiag
    exact hmeas_eq.compl
  let C : ℕ → Set Ω := fun n ↦ ⋃ k ≥ n, {ω | X k ω ≠ Y k ω}
  have hC_meas : ∀ n, NullMeasurableSet (C n) P := fun n ↦
    NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦ hmeas_ne k
  have hC_anti : Antitone C := fun i j hij ω hω ↦ by
    obtain ⟨k, hk, hkne⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨k, hij.trans hk, hkne⟩
  have hInter_zero : P (⋂ n : ℕ, C n) = 0 := by
    have hsub : (⋂ n : ℕ, C n) ⊆ {ω | ¬ ∀ᶠ n : ℕ in atTop, X n ω = Y n ω} := by
      intro ω hω hev
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      obtain ⟨k, hkN, hkne⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
      exact hkne (hN k hkN)
    exact measure_mono_null hsub (ae_iff.mp heq)
  have hC_lim : Tendsto (fun n ↦ P (C n)) atTop (𝓝 0) := by
    rw [← hInter_zero]
    exact tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P (C 0)⟩
  have hC_real : Tendsto (fun n ↦ P.real (C n)) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hC_lim
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hC_real
  intro ω hω
  exact Set.mem_iUnion₂.mpr ⟨n, le_rfl, hω⟩

/-- **Invariance of convergence in distribution under eventual almost-sure equality**: on a single
probability space `(Ω, P)`, if `X n → Z` in distribution in a second-countable metric Borel space
`E`, each `Y n` is `P`-a.e. measurable, and `∀ᵐ ω ∂P, ∀ᶠ n in atTop, Y n ω = X n ω`, then
`Y n → Z` in distribution. -/
theorem TendstoInDistribution.congr_ae_eventually_eq {Ω' : Type*} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hY : ∀ n, AEMeasurable (Y n) P)
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Y n ω = X n ω) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
    (tendsto_measureReal_ne_of_ae_eventually_eq hY hXZ.forall_aemeasurable heq)
  intro ω hω hEq
  have hω' : ε ≤ dist (Y n ω) (X n ω) := Set.mem_ofPred.mp hω
  rw [hEq, dist_self] at hω'
  exact not_le_of_gt hε hω'

end AlmostSureBridges

section ForwardMatrixSlutsky

private lemma continuous_uncurry_euclideanMatrix_toEuclideanLin {κ ι : Type*}
    [Fintype ι] [DecidableEq ι] :
    Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (κ × ι) ↦
      (Matrix.of (fun r c ↦ q.2.ofLp (r, c))).toEuclideanLin q.1) := by
  have hpi : Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (κ × ι) ↦
      fun k : κ ↦ ∑ j : ι, q.2.ofLp (k, j) * q.1.ofLp j) := by
    refine continuous_pi fun k ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have hA : Continuous
        (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (κ × ι) ↦ q.2.ofLp (k, j)) :=
      (continuous_apply (k, j)).comp ((PiLp.continuous_ofLp 2 (fun _ : κ × ι ↦ ℝ)).comp
        continuous_snd)
    have hx : Continuous (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (κ × ι) ↦ q.1.ofLp j) :=
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).comp continuous_fst)
    exact hA.mul hx
  have heq : (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (κ × ι) ↦
      (Matrix.of (fun r c ↦ q.2.ofLp (r, c))).toEuclideanLin q.1) =
      fun q ↦ WithLp.toLp 2 (fun k : κ ↦ ∑ j : ι, q.2.ofLp (k, j) * q.1.ofLp j) := by
    ext ⟨x, A⟩ k
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : κ ↦ ℝ)).comp hpi

/-- **Forward rectangular matrix Slutsky theorem (entrywise convergence in probability across
varying probability spaces)**: if `W i → Z` in distribution in `EuclideanSpace ℝ ι` along a
countably generated filter `l`, each `A i : Ω i → Matrix κ ι ℝ` is `(P i)`-a.e. measurable, and
`A i → A₀` entrywise in `(P i).real`-probability, then `(A i ω).toEuclideanLin (W i ω)` converges
in distribution to `A₀.toEuclideanLin (Z ω')` along `l`. -/
theorem TendstoInDistribution.matrix_toEuclideanLin_of_tendsto_measure_entrywise
    {J κ ι Ω' : Type*} [Finite κ] [Fintype ι] [DecidableEq ι]
    {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter J} [l.IsCountablyGenerated]
    {W : (i : J) → Ω i → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {A : (i : J) → Ω i → Matrix κ ι ℝ} {A₀ : Matrix κ ι ℝ}
    (hWZ : TendstoInDistribution W l Z P P') (hA : ∀ i, AEMeasurable (A i) (P i))
    (hA_prob : ∀ r : κ, ∀ c : ι, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |A i ω r c - A₀ r c|}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ (A i ω).toEuclideanLin (W i ω)) l
      (fun ω' ↦ A₀.toEuclideanLin (Z ω')) P P' := by
  cases nonempty_fintype κ
  have hφ_meas : Measurable (fun M : Matrix κ ι ℝ ↦
      (WithLp.toLp 2 (fun p : κ × ι ↦ M p.1 p.2) : EuclideanSpace ℝ (κ × ι))) :=
    (PiLp.continuous_toLp 2 (fun _ : κ × ι ↦ ℝ)).measurable.comp
      (Measurable.of_eval fun p ↦ Matrix.measurable_apply)
  have hφA : ∀ i, AEMeasurable (fun ω ↦
      (WithLp.toLp 2 (fun p : κ × ι ↦ A i ω p.1 p.2) : EuclideanSpace ℝ (κ × ι))) (P i) :=
    fun i ↦ hφ_meas.comp_aemeasurable (hA i)
  have hφ_dist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist
        (WithLp.toLp 2 (fun p : κ × ι ↦ A i ω p.1 p.2) : EuclideanSpace ℝ (κ × ι))
        (WithLp.toLp 2 (fun p : κ × ι ↦ A₀ p.1 p.2))}) l (𝓝 0) := fun ε hε ↦ by
    have hN_pos : (0 : ℝ) < (Fintype.card (κ × ι) : ℝ) + 1 := by positivity
    have hδ : 0 < ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1) :=
      div_pos hε (Real.sqrt_pos.mpr hN_pos)
    have hsub (i : J) : {ω : Ω i | ε ≤ dist
        (WithLp.toLp 2 (fun p : κ × ι ↦ A i ω p.1 p.2) : EuclideanSpace ℝ (κ × ι))
        (WithLp.toLp 2 (fun p : κ × ι ↦ A₀ p.1 p.2))} ⊆
        ⋃ p : κ × ι, {ω : Ω i | ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1) ≤
          |A i ω p.1 p.2 - A₀ p.1 p.2|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      have hsq : dist
          (WithLp.toLp 2 (fun p : κ × ι ↦ A i ω p.1 p.2) : EuclideanSpace ℝ (κ × ι))
          (WithLp.toLp 2 (fun p : κ × ι ↦ A₀ p.1 p.2)) ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hsum : ∑ p : κ × ι, dist (A i ω p.1 p.2) (A₀ p.1 p.2) ^ 2 ≤
            (Fintype.card (κ × ι) : ℝ) * (ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1)) ^ 2 := by
          calc
            ∑ p : κ × ι, dist (A i ω p.1 p.2) (A₀ p.1 p.2) ^ 2
                ≤ ∑ _ : κ × ι, (ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1)) ^ 2 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have hp : dist (A i ω p.1 p.2) (A₀ p.1 p.2) <
                  ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1) := by
                simpa only [Real.dist_eq] using hlt p
              exact pow_le_pow_left₀ dist_nonneg hp.le 2
            _ = (Fintype.card (κ × ι) : ℝ) *
                (ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1)) ^ 2 := by
              simp [nsmul_eq_mul]
        have hstrict : (Fintype.card (κ × ι) : ℝ) *
            (ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1)) ^ 2 < ε ^ 2 := by
          rw [div_pow, Real.sq_sqrt hN_pos.le, mul_div_assoc', div_lt_iff₀ hN_pos]
          nlinarith [sq_pos_of_pos hε]
        exact hsum.trans_lt hstrict
      have hlt_dist : dist
          (WithLp.toLp 2 (fun p : κ × ι ↦ A i ω p.1 p.2) : EuclideanSpace ℝ (κ × ι))
          (WithLp.toLp 2 (fun p : κ × ι ↦ A₀ p.1 p.2)) < ε := by
        nlinarith [dist_nonneg (x := (WithLp.toLp 2 (fun p : κ × ι ↦ A i ω p.1 p.2) :
          EuclideanSpace ℝ (κ × ι))) (y := WithLp.toLp 2 (fun p : κ × ι ↦ A₀ p.1 p.2))]
      exact not_le_of_gt hlt_dist hω
    have hle (i : J) : (P i).real {ω | ε ≤ dist
        (WithLp.toLp 2 (fun p : κ × ι ↦ A i ω p.1 p.2) : EuclideanSpace ℝ (κ × ι))
        (WithLp.toLp 2 (fun p : κ × ι ↦ A₀ p.1 p.2))} ≤
        ∑ p : κ × ι, (P i).real {ω | ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1) ≤
          |A i ω p.1 p.2 - A₀ p.1 p.2|} :=
      (measureReal_mono (hsub i)).trans (measureReal_iUnion_fintype_le _)
    have hsum_lim : Tendsto (fun i ↦ ∑ p : κ × ι, (P i).real
        {ω | ε / Real.sqrt ((Fintype.card (κ × ι) : ℝ) + 1) ≤ |A i ω p.1 p.2 - A₀ p.1 p.2|})
        l (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using
        tendsto_finsetSum (Finset.univ : Finset (κ × ι)) fun p _ ↦ hA_prob p.1 p.2 _ hδ
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle hsum_lim
  have hres := hWZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (continuous_uncurry_euclideanMatrix_toEuclideanLin (κ := κ) (ι := ι)) hφA hφ_dist
  exact hres

/-- **Forward rectangular matrix Slutsky theorem (almost-sure matrix convergence on a single
probability space)**: if `W n → Z` in distribution in `EuclideanSpace ℝ ι`, each
`A n : Ω → Matrix κ ι ℝ` is `P`-a.e. measurable, and `A n ω → A₀` for `P`-a.e. `ω`, then
`(A n ω).toEuclideanLin (W n ω)` converges in distribution to `A₀.toEuclideanLin (Z ω')`. -/
theorem TendstoInDistribution.matrix_toEuclideanLin_of_tendsto_ae
    {Ω Ω' κ ι : Type*} [Finite κ] [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {A : ℕ → Ω → Matrix κ ι ℝ} {A₀ : Matrix κ ι ℝ}
    (hWZ : TendstoInDistribution W atTop Z (fun _ ↦ P) P') (hA : ∀ n, AEMeasurable (A n) P)
    (hA_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 A₀)) :
    TendstoInDistribution (fun n ω ↦ (A n ω).toEuclideanLin (W n ω)) atTop
      (fun ω' ↦ A₀.toEuclideanLin (Z ω')) (fun _ ↦ P) P' := by
  refine hWZ.matrix_toEuclideanLin_of_tendsto_measure_entrywise hA fun r c ε hε ↦ ?_
  have hrc : ∀ n, AEMeasurable (fun ω ↦ A n ω r c) P := fun n ↦
    Matrix.measurable_apply.comp_aemeasurable (hA n)
  have hrc_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω r c) atTop (𝓝 (A₀ r c)) :=
    hA_ae.mono fun ω hω ↦
      ((Continuous.matrix_elem continuous_id r c).continuousAt.tendsto.comp hω)
  simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_tendsto_ae hrc hrc_ae hε

end ForwardMatrixSlutsky

end MeasureTheory

/-! ### 3. Gaussian Matrix Slutsky and Inverse Matrix Equation Slutsky Theorems -/

namespace ProbabilityTheory

section MatrixGaussianSlutsky

private lemma tendstoInDistribution_congr_target {J E Ω₁ Ω₂ : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : J) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter J}
    (hX : TendstoInDistribution X l Z₁ P P₁) (hZ₂ : AEMeasurable Z₂ P₂)
    (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₂ P P₂ := by
  have hpm : (P₁.map Z₁).toProbabilityMeasure = (P₂.map Z₂).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr hmap
  exact ⟨hX.forall_aemeasurable, hZ₂, hpm ▸ hX.tendsto⟩

private lemma hasLaw_matrix_toEuclideanLin_multivariateGaussian {Ω' κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] [MeasurableSpace Ω']
    {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian 0 S) P') (A : Matrix κ ι ℝ) :
    HasLaw (fun ω' ↦ A.toEuclideanLin (Z ω')) (multivariateGaussian 0 (A * S * Aᵀ)) P' := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous
  refine ⟨hcont.measurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change P'.map ((fun x ↦ A.toEuclideanLin x) ∘ Z) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hZ.aemeasurable,
    hZ.map_eq]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS A 0
  simpa only [add_zero, map_zero] using haff

/-- **Gaussian forward matrix Slutsky theorem (almost-sure matrix convergence)**: if `W n → Z` in
distribution where `HasLaw Z (multivariateGaussian 0 S) P'` (`S.PosSemidef`),
`A n : Ω → Matrix κ ι ℝ` are `P`-a.e. measurable with `A n → A₀` `P`-almost everywhere, and `Y`
has law `multivariateGaussian 0 (A₀ * S * A₀ᵀ)`, then `(A n ω).toEuclideanLin (W n ω) → Y` in
distribution. -/
theorem tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    {Ω Ω' Ω'' κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    {Y : Ω'' → EuclideanSpace ℝ κ} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {A : ℕ → Ω → Matrix κ ι ℝ} {A₀ : Matrix κ ι ℝ}
    (hWZ : TendstoInDistribution W atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hA : ∀ n, AEMeasurable (A n) P)
    (hA_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 A₀))
    (hY : HasLaw Y (multivariateGaussian 0 (A₀ * S * A₀ᵀ)) P'') :
    TendstoInDistribution (fun n ω ↦ (A n ω).toEuclideanLin (W n ω)) atTop Y (fun _ ↦ P) P'' := by
  have hfwd := hWZ.matrix_toEuclideanLin_of_tendsto_ae hA hA_ae
  have hlaw := hasLaw_matrix_toEuclideanLin_multivariateGaussian hS hZ A₀
  exact tendstoInDistribution_congr_target hfwd hY.aemeasurable (hlaw.map_eq.trans hY.map_eq.symm)

/-- **Inverse matrix equation Slutsky theorem (unstandardized covariance `σ ^ 2 • M_star⁻¹` form)**:
on a probability space `(Ω, P)`, suppose `C n ω → M_star` a.s. (`M_star.PosDef`),
`(C n ω).toEuclideanLin (V n ω) = U n ω` eventually a.s., and
`(σ⁻¹ • (CFC.sqrt M_star)⁻¹).toEuclideanLin (U n ω)` converges in distribution to
`multivariateGaussian 0 1` (`0 < σ`). Then `V n` converges in distribution to
`multivariateGaussian 0 (σ ^ 2 • M_star⁻¹)`. -/
theorem tendstoInDistribution_of_ae_eventually_mul_eq
    {Ω Ω' Ω'' ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {σ : ℝ} (hσ : 0 < σ) {M_star : Matrix ι ι ℝ} (hM : M_star.PosDef)
    {V U : ℕ → Ω → EuclideanSpace ℝ ι} {C : ℕ → Ω → Matrix ι ι ℝ}
    {Z : Ω' → EuclideanSpace ℝ ι} {Y : Ω'' → EuclideanSpace ℝ ι}
    (hV : ∀ n, AEMeasurable (V n) P) (hC : ∀ n, AEMeasurable (C n) P)
    (hC_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ C n ω) atTop (𝓝 M_star))
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (C n ω).toEuclideanLin (V n ω) = U n ω)
    (hU_clt : TendstoInDistribution
      (fun n ω ↦ (σ⁻¹ • (CFC.sqrt M_star)⁻¹).toEuclideanLin (U n ω)) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 1) P')
    (hY : HasLaw Y (multivariateGaussian 0 (σ ^ 2 • M_star⁻¹)) P'') :
    TendstoInDistribution V atTop Y (fun _ ↦ P) P'' := by
  let W : ℕ → Ω → EuclideanSpace ℝ ι :=
    fun n ω ↦ (σ⁻¹ • (CFC.sqrt M_star)⁻¹).toEuclideanLin (U n ω)
  let A : ℕ → Ω → Matrix ι ι ℝ := fun n ω ↦ (C n ω)⁻¹ * (σ • CFC.sqrt M_star)
  let A₀ : Matrix ι ι ℝ := σ • (CFC.sqrt M_star)⁻¹
  have hA_meas : ∀ n, AEMeasurable (A n) P := fun n ↦
    (TauCeti.measurable_matrix_inv.comp_aemeasurable (hC n)).mul aemeasurable_const
  have hA_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 A₀) := by
    filter_upwards [hC_lim] with ω hω
    have hinv : Tendsto (fun n ↦ (C n ω)⁻¹) atTop (𝓝 M_star⁻¹) := hM.tendsto_inv hω
    have hmul : Tendsto (fun n ↦ (C n ω)⁻¹ * (σ • CFC.sqrt M_star)) atTop
        (𝓝 (M_star⁻¹ * (σ • CFC.sqrt M_star))) := hinv.mul tendsto_const_nhds
    have hEq0 : M_star⁻¹ * (σ • CFC.sqrt M_star) = A₀ := by
      rw [Matrix.mul_smul, hM.inv_mul_cfc_sqrt]
    rwa [hEq0] at hmul
  have hcov : A₀ * (1 : Matrix ι ι ℝ) * A₀ᵀ = σ ^ 2 • M_star⁻¹ := by
    dsimp only [A₀]
    rw [Matrix.mul_one, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      hM.inv_cfc_sqrt_mul_transpose]
  have hAW_clt : TendstoInDistribution (fun n ω ↦ (A n ω).toEuclideanLin (W n ω)) atTop Y
      (fun _ ↦ P) P'' :=
    tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
      Matrix.PosSemidef.one hU_clt hZ hA_meas hA_lim (hcov.symm ▸ hY)
  have hV_eq_AW : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, V n ω = (A n ω).toEuclideanLin (W n ω) := by
    filter_upwards [hC_lim, heq] with ω hω hω_eq
    filter_upwards [hM.eventually_isUnit hω, hω_eq] with n hn_unit hn_eq
    have hinv_C : (C n ω)⁻¹ * C n ω = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hn_unit)
    have hmul_id : (σ • CFC.sqrt M_star) * (σ⁻¹ • (CFC.sqrt M_star)⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul,
        hM.cfc_sqrt_mul_inv_cfc_sqrt]
    have h1 : (A n ω).toEuclideanLin (W n ω) =
        ((C n ω)⁻¹ * ((σ • CFC.sqrt M_star) * (σ⁻¹ • (CFC.sqrt M_star)⁻¹))).toEuclideanLin
          (U n ω) := by
      dsimp only [A, W]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    rw [h1, hmul_id, Matrix.mul_one, ← hn_eq]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hinv_C,
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  exact hAW_clt.congr_ae_eventually_eq hV hV_eq_AW

/-- **Inverse matrix equation Slutsky theorem (population whitening `σ⁻¹ • √M_star · V_n` form)**:
under the hypotheses of `ProbabilityTheory.tendstoInDistribution_of_ae_eventually_mul_eq`,
`σ⁻¹ • (CFC.sqrt M_star).toEuclideanLin (V n ω)` converges in distribution to
`multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_inv_sigma_sqrt_of_ae_eventually_mul_eq
    {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {σ : ℝ} (hσ : 0 < σ) {M_star : Matrix ι ι ℝ} (hM : M_star.PosDef)
    {V U : ℕ → Ω → EuclideanSpace ℝ ι} {C : ℕ → Ω → Matrix ι ι ℝ}
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hV : ∀ n, AEMeasurable (V n) P) (hC : ∀ n, AEMeasurable (C n) P)
    (hC_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ C n ω) atTop (𝓝 M_star))
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (C n ω).toEuclideanLin (V n ω) = U n ω)
    (hU_clt : TendstoInDistribution
      (fun n ω ↦ (σ⁻¹ • (CFC.sqrt M_star)⁻¹).toEuclideanLin (U n ω)) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution (fun n ω ↦ σ⁻¹ • (CFC.sqrt M_star).toEuclideanLin (V n ω))
      atTop Z (fun _ ↦ P) P' := by
  let μY : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (σ ^ 2 • M_star⁻¹)
  have hV_clt : TendstoInDistribution V atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) μY :=
    tendstoInDistribution_of_ae_eventually_mul_eq hσ hM hV hC hC_lim heq hU_clt hZ HasLaw.id
  let B : Matrix ι ι ℝ := σ⁻¹ • CFC.sqrt M_star
  have hS : (σ ^ 2 • M_star⁻¹).PosSemidef := hM.inv.posSemidef.smul (sq_nonneg σ)
  have hcov : B * (σ ^ 2 • M_star⁻¹) * Bᵀ = 1 := by
    dsimp only [B]
    have htr : (CFC.sqrt M_star)ᵀ = CFC.sqrt M_star := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.posDef_cfc_sqrt.isHermitian.eq]
    rw [Matrix.transpose_smul, htr, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
    have hsc : σ⁻¹ * σ⁻¹ * σ ^ 2 = 1 := by field_simp [hσ.ne']
    rw [hsc, one_smul, Matrix.mul_assoc, hM.inv_mul_cfc_sqrt, hM.cfc_sqrt_mul_inv_cfc_sqrt]
  have hB_clt := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    hS hV_clt HasLaw.id (A := fun _ _ ↦ B) (fun _ ↦ aemeasurable_const)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds) (hcov.symm ▸ hZ)
  have heq_fn : (fun n ω ↦ B.toEuclideanLin (V n ω)) =
      fun n ω ↦ σ⁻¹ • (CFC.sqrt M_star).toEuclideanLin (V n ω) := by
    ext n ω i
    simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact heq_fn ▸ hB_clt

/-- **Inverse matrix equation Slutsky theorem (empirical whitening `σ⁻¹ • √M_hat_n · V_n` form)**:
under the hypotheses of `ProbabilityTheory.tendstoInDistribution_of_ae_eventually_mul_eq`, for any
`P`-a.e. measurable random matrices `M_hat n` that are eventually Hermitian almost surely and
converge a.s. to `M_star`, `σ⁻¹ • (CFC.sqrt (M_hat n ω)).toEuclideanLin (V n ω)` converges in
distribution to `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_inv_sigma_sqrt_hat_of_ae_eventually_mul_eq
    {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {σ : ℝ} (hσ : 0 < σ) {M_star : Matrix ι ι ℝ} (hM : M_star.PosDef)
    {V U : ℕ → Ω → EuclideanSpace ℝ ι} {C M_hat : ℕ → Ω → Matrix ι ι ℝ}
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hV : ∀ n, AEMeasurable (V n) P) (hC : ∀ n, AEMeasurable (C n) P)
    (hC_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ C n ω) atTop (𝓝 M_star))
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (C n ω).toEuclideanLin (V n ω) = U n ω)
    (hU_clt : TendstoInDistribution
      (fun n ω ↦ (σ⁻¹ • (CFC.sqrt M_star)⁻¹).toEuclideanLin (U n ω)) atTop Z (fun _ ↦ P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 1) P')
    (hM_hat : ∀ n, AEMeasurable (M_hat n) P)
    (hM_hat_herm : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (M_hat n ω).IsHermitian)
    (hM_hat_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ M_hat n ω) atTop (𝓝 M_star)) :
    TendstoInDistribution (fun n ω ↦ σ⁻¹ • (CFC.sqrt (M_hat n ω)).toEuclideanLin (V n ω))
      atTop Z (fun _ ↦ P) P' := by
  let μY : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (σ ^ 2 • M_star⁻¹)
  have hV_clt : TendstoInDistribution V atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) μY :=
    tendstoInDistribution_of_ae_eventually_mul_eq hσ hM hV hC hC_lim heq hU_clt hZ HasLaw.id
  let B : ℕ → Ω → Matrix ι ι ℝ := fun n ω ↦ σ⁻¹ • CFC.sqrt (M_hat n ω)
  let B₀ : Matrix ι ι ℝ := σ⁻¹ • CFC.sqrt M_star
  have hB_meas : ∀ n, AEMeasurable (B n) P := fun n ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hsqrt_meas : Measurable (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) := CFC.measurable_sqrt
    have hsmul_cont : Continuous (fun M : Matrix ι ι ℝ ↦ σ⁻¹ • M) :=
      continuous_const_smul σ⁻¹
    exact (hsmul_cont.measurable.comp hsqrt_meas).comp_aemeasurable (hM_hat n)
  have hB_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ B n ω) atTop (𝓝 B₀) := by
    filter_upwards [hM_hat_herm, hM_hat_lim] with ω hherm hlim
    exact (hM.tendsto_cfc_sqrt_of_isHermitian hlim hherm).const_smul σ⁻¹
  have hS : (σ ^ 2 • M_star⁻¹).PosSemidef := hM.inv.posSemidef.smul (sq_nonneg σ)
  have hcov : B₀ * (σ ^ 2 • M_star⁻¹) * B₀ᵀ = 1 := by
    dsimp only [B₀]
    have htr : (CFC.sqrt M_star)ᵀ = CFC.sqrt M_star := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.posDef_cfc_sqrt.isHermitian.eq]
    rw [Matrix.transpose_smul, htr, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
    have hsc : σ⁻¹ * σ⁻¹ * σ ^ 2 = 1 := by field_simp [hσ.ne']
    rw [hsc, one_smul, Matrix.mul_assoc, hM.inv_mul_cfc_sqrt, hM.cfc_sqrt_mul_inv_cfc_sqrt]
  have hB_clt := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    hS hV_clt HasLaw.id hB_meas hB_lim (hcov.symm ▸ hZ)
  have heq_fn : (fun n ω ↦ (B n ω).toEuclideanLin (V n ω)) =
      fun n ω ↦ σ⁻¹ • (CFC.sqrt (M_hat n ω)).toEuclideanLin (V n ω) := by
    ext n ω i
    simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact heq_fn ▸ hB_clt

end MatrixGaussianSlutsky

end ProbabilityTheory

/-! ### 4. Deterministic Cesàro Lemma and Multivariate Hall–Heyde Martingale CLT -/

namespace Real

/-- **Deterministic Cesàro product lemma (`Finset.Icc 1 n` form)**: if `d : ℕ → ℝ` converges to
`0` and `z : ℕ → ℝ` is uniformly bounded (`∃ c, ∀ i, |z i| ≤ c`), then
`n⁻¹ * ∑ i ∈ Finset.Icc 1 n, d i * z i → 0` as `n → ∞`. -/
theorem tendsto_inv_mul_sum_Icc_mul_zero_of_tendsto_zero_of_bdd {d z : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hz : ∃ c : ℝ, ∀ i : ℕ, |z i| ≤ c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, d i * z i) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hz
  let C : ℝ := max c 0
  have hC_nn : 0 ≤ C := le_max_right c 0
  have hzC : ∀ i, |z i| ≤ C := fun i ↦ (hc i).trans (le_max_left c 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hd) _ hη)
  let M : ℝ := ∑ i ∈ Finset.Icc 1 N, |d i * z i|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M / ε)
  filter_upwards [eventually_ge_atTop (max (max N K) 1)] with n hn
  have hn_ge_N : N ≤ n := (le_max_left N K).trans (le_max_left _ 1) |>.trans hn
  have hn_ge_K : K ≤ n := (le_max_right N K).trans (le_max_left _ 1) |>.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hn))
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Icc (N + 1) n := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) n) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  have hsum_abs : |∑ i ∈ Finset.Icc 1 n, d i * z i| ≤
      M + ∑ i ∈ Finset.Icc (N + 1) n, |d i * z i| := by
    rw [hsplit, Finset.sum_union hdisj]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (Finset.abs_sum_le_sum_abs _ _))
  have htail_le : ∑ i ∈ Finset.Icc (N + 1) n, |d i * z i| ≤
      (n : ℝ) * (ε / (2 * (C + 1)) * C) := by
    have hcard : (Finset.Icc (N + 1) n).card ≤ n := by
      rw [Nat.card_Icc]
      omega
    calc
      ∑ i ∈ Finset.Icc (N + 1) n, |d i * z i|
          ≤ ∑ _ ∈ Finset.Icc (N + 1) n, (ε / (2 * (C + 1)) * C) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiN : N ≤ i := by
          have := (Finset.mem_Icc.mp hi).1
          omega
        have hdi : |d i| < ε / (2 * (C + 1)) := by
          simpa only [Real.dist_eq, sub_zero] using hN i hiN
        rw [abs_mul]
        exact mul_le_mul hdi.le (hzC i) (abs_nonneg _) hη.le
      _ = ((Finset.Icc (N + 1) n).card : ℝ) * (ε / (2 * (C + 1)) * C) := by
        simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (ε / (2 * (C + 1)) * C) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  have hpart1 : (n : ℝ)⁻¹ * M < ε / 2 := by
    rw [inv_mul_lt_iff₀ hn_pos]
    have hK_lt : 2 * M / ε < (n : ℝ) := hK.trans_le (Nat.cast_le.mpr hn_ge_K)
    have h2M : 2 * M < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hK_lt
    linarith
  have hpart2 : ε / (2 * (C + 1)) * C < ε / 2 := by
    have hC1 : 0 < C + 1 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (C + 1))]
    nlinarith
  calc
    (n : ℝ)⁻¹ * |∑ i ∈ Finset.Icc 1 n, d i * z i|
        ≤ (n : ℝ)⁻¹ * (M + (n : ℝ) * (ε / (2 * (C + 1)) * C)) :=
      mul_le_mul_of_nonneg_left (hsum_abs.trans (add_le_add le_rfl htail_le))
        (inv_nonneg.mpr hn_pos.le)
    _ = (n : ℝ)⁻¹ * M + ε / (2 * (C + 1)) * C := by
      field_simp [hn_pos.ne']
    _ < ε / 2 + ε / 2 := add_lt_add hpart1 hpart2
    _ = ε := add_halves ε

end Real

namespace ProbabilityTheory

section MultivariateHallHeyde

private lemma inner_sq_eq_dotProduct_vecMulVec {ι : Type*} [Fintype ι]
    (v u : EuclideanSpace ℝ ι) :
    ⟪v, u⟫ ^ 2 = u.ofLp ⬝ᵥ (Matrix.vecMulVec v.ofLp v.ofLp).mulVec u.ofLp := by
  have hinner : ⟪v, u⟫ = ∑ i : ι, u.ofLp i * v.ofLp i := by
    simp [PiLp.inner_apply]
  rw [hinner, sq]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_Icc_one_eq_sum_range_succ_clt {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- **Multivariate Hall–Heyde martingale central limit theorem (unwhitened covariance
`σ ^ 2 • M_star` form)**: on a probability space `(Ω, P)` with filtration `ℱ`, let
`g : ℕ → Ω → EuclideanSpace ℝ ι` be predictable and uniformly bounded, and let `e : ℕ → Ω → ℝ`
be a scalar $L^2$ martingale difference sequence satisfying:
1. the conditional Lindeberg condition at scale `ε * √n`,
2. asymptotic homoscedasticity `P[e_{k+1}^2 | ℱ k] → σ ^ 2` a.s., and
3. empirical Gram convergence `n⁻¹ • ∑_{i=1}^n g_i g_iᵀ → M_star` a.s. (`M_star.PosSemidef`).
Then `(√n)⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • g i ω` converges in distribution to
`multivariateGaussian 0 (σ ^ 2 • M_star)`. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian
    {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {g : ℕ → Ω → EuclideanSpace ℝ ι}
    (hg_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (g (k + 1)))
    (hg_bdd : ∃ B : ℝ, ∀ k : ℕ, ∀ ω : Ω, ‖g (k + 1) ω‖ ≤ B)
    {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    {σ : ℝ}
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω) atTop (𝓝 (σ ^ 2)))
    {M_star : Matrix ι ι ℝ} (hM : M_star.PosSemidef)
    (hGram : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (g i ω).ofLp (g i ω).ofLp) atTop (𝓝 M_star))
    {Y : Ω' → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (multivariateGaussian 0 (σ ^ 2 • M_star)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • g i ω)
      atTop Y (fun _ ↦ P) P' := by
  obtain ⟨B, hB⟩ := hg_bdd
  have hS : (σ ^ 2 • M_star).PosSemidef := hM.smul (sq_nonneg σ)
  have hX_meas : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • g i ω) P := fun n ↦ by
    have hsum_sm : StronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, e i ω • g i ω) := by
      have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, e i ω • g i ω) =
          ∑ k ∈ Finset.range n, fun ω ↦ e (k + 1) ω • g (k + 1) ω := by
        funext ω
        simp only [Finset.sum_apply]
        exact sum_Icc_one_eq_sum_range_succ_clt (fun i ↦ e i ω • g i ω) n
      rw [hsum_fn]
      exact Finset.stronglyMeasurable_sum _ fun k _ ↦
        ((he_meas k).mono (ℱ.le (k + 1))).smul ((hg_meas k).mono (ℱ.le k))
    exact (hsum_sm.const_smul (Real.sqrt (n : ℝ))⁻¹).aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hS hX_meas hY]
  intro u
  have h0u : ⟪(0 : EuclideanSpace ℝ ι), u⟫ = 0 := inner_zero_left u
  rw [h0u]
  let v : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ (σ ^ 2 • M_star).mulVec u.ofLp)
    (hS.dotProduct_mulVec_nonneg u.ofLp)
  -- Define the scalar martingale difference array
  let H : ℕ → ℕ → Ω → ℝ := fun n j ω ↦
    if n = 0 then 0 else (Real.sqrt (n : ℝ))⁻¹ * ⟪g (j + 1) ω, u⟫
  let eBase : ℕ → ℕ → Ω → ℝ := fun _ j ω ↦ e (j + 1) ω
  let ξ : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ H n j ω * eBase n j ω
  have hBase_mda : IsMartingaleDiffArray eBase (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun _ j _ ↦
      ⟨he_meas j, he_L2 j, (he_L2 j).integrable one_le_two, he_cond j⟩
  have hH_meas : ∀ n j, StronglyMeasurable[ℱ j] (H n j) := fun n j ↦ by
    dsimp only [H]
    split_ifs
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const.mul ((hg_meas j).inner stronglyMeasurable_const)
  have hH_bdd : ∀ n j ω, |H n j ω| ≤ max B 0 * ‖u‖ := fun n j ω ↦ by
    dsimp only [H]
    split_ifs with hn
    · rw [abs_zero]
      exact mul_nonneg (le_max_right B 0) (norm_nonneg u)
    · have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      have hinv_le : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 :=
        (inv_le_one_iff₀.mpr (Or.inr hsqrt_ge))
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hcs : |⟪g (j + 1) ω, u⟫| ≤ max B 0 * ‖u‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((hB j ω).trans (le_max_left B 0)) (norm_nonneg u))
      exact (mul_le_of_le_one_left (abs_nonneg _) hinv_le).trans hcs
  have hξ_mda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    hBase_mda.bdd_mul (fun n j _ ↦ hH_meas n j) (fun n j _ ↦ ⟨max B 0 * ‖u‖, hH_bdd n j⟩)
  -- Step 1: Row predictable quadratic variation converges to v a.s., hence in probability
  have hV_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) n ω)
        atTop (𝓝 (v : ℝ)) := by
    have hvar_step : ∀ n j, j < n → P[fun ω' ↦ ξ n j ω' ^ 2 | ℱ j] =ᵐ[P]
        fun ω' ↦ H n j ω' ^ 2 * P[fun ω'' ↦ (e (j + 1) ω'') ^ 2 | ℱ j] ω' := fun n j hj ↦
      hBase_mda.condExp_bdd_mul_sq_ae_eq hj (hH_meas n j) (hH_bdd n j)
    have hall_var : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ j < n,
        P[fun ω' ↦ ξ n j ω' ^ 2 | ℱ j] ω =
          H n j ω ^ 2 * P[fun ω'' ↦ (e (j + 1) ω'') ^ 2 | ℱ j] ω := by
      rw [ae_all_iff]
      intro n
      have hfin : ∀ᵐ ω ∂P, ∀ j : Fin n,
          P[fun ω' ↦ ξ n j.val ω' ^ 2 | ℱ j.val] ω =
            H n j.val ω ^ 2 * P[fun ω'' ↦ (e (j.val + 1) ω'') ^ 2 | ℱ j.val] ω :=
        ae_all_iff.mpr fun j ↦ hvar_step n j.val j.isLt
      exact hfin.mono fun ω hω j hj ↦ hω ⟨j, hj⟩
    filter_upwards [hall_var, hAH, hGram] with ω hω_var hω_AH hω_Gram
    have hquad_cont : Continuous (fun M : Matrix ι ι ℝ ↦ u.ofLp ⬝ᵥ M.mulVec u.ofLp) := by
      have heq : (fun M : Matrix ι ι ℝ ↦ u.ofLp ⬝ᵥ M.mulVec u.ofLp) =
          fun M ↦ ∑ i : ι, u.ofLp i * ∑ j : ι, M i j * u.ofLp j := by
        ext M
        simp [Matrix.mulVec, dotProduct]
      rw [heq]
      refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
      exact continuous_finsetSum Finset.univ fun j _ ↦
        (Continuous.matrix_elem continuous_id i j).mul continuous_const
    have hGram_u : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ⟪g i ω, u⟫ ^ 2)
        atTop (𝓝 (u.ofLp ⬝ᵥ M_star.mulVec u.ofLp)) := by
      have hlim := hquad_cont.continuousAt.tendsto.comp hω_Gram
      refine hlim.congr fun n ↦ ?_
      simp only [Function.comp_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.sum_mulVec, dotProduct_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (inner_sq_eq_dotProduct_vecMulVec (g i ω) u).symm
    have hdiff_lim : Tendsto (fun i : ℕ ↦
        (if i = 0 then 0 else P[fun ω' ↦ (e i ω') ^ 2 | ℱ (i - 1)] ω - σ ^ 2))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω - σ ^ 2)
          atTop (𝓝 0) := by
        have hsub0 := hω_AH.sub (tendsto_const_nhds (x := σ ^ 2))
        rwa [sub_self] at hsub0
      rw [← tendsto_add_atTop_iff_nat 1]
      exact hsub.congr fun k ↦ by simp
    have hz_bdd : ∃ c : ℝ, ∀ i : ℕ, |if i = 0 then 0 else ⟪g i ω, u⟫ ^ 2| ≤ c := by
      refine ⟨(max B 0 * ‖u‖) ^ 2, fun i ↦ ?_⟩
      split_ifs with hi
      · rw [abs_zero]
        positivity
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        rw [abs_of_nonneg (sq_nonneg _)]
        have hcs : |⟪g (k + 1) ω, u⟫| ≤ max B 0 * ‖u‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hB k ω).trans (le_max_left B 0)) (norm_nonneg u))
        have hsq : |⟪g (k + 1) ω, u⟫| ^ 2 ≤ (max B 0 * ‖u‖) ^ 2 :=
          sq_le_sq.mpr
            (by rw [abs_abs, abs_of_nonneg (mul_nonneg (le_max_right B 0) (norm_nonneg u))]
                exact hcs)
        simpa only [sq_abs] using hsq
    have hces := Real.tendsto_inv_mul_sum_Icc_mul_zero_of_tendsto_zero_of_bdd hdiff_lim hz_bdd
    have htot : Tendsto (fun n : ℕ ↦
        σ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, ⟪g i ω, u⟫ ^ 2) +
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
            (if i = 0 then 0 else P[fun ω' ↦ (e i ω') ^ 2 | ℱ (i - 1)] ω - σ ^ 2) *
              (if i = 0 then 0 else ⟪g i ω, u⟫ ^ 2))
        atTop (𝓝 (σ ^ 2 * (u.ofLp ⬝ᵥ M_star.mulVec u.ofLp) + 0)) :=
      (hGram_u.const_mul (σ ^ 2)).add hces
    have hv_eq : σ ^ 2 * (u.ofLp ⬝ᵥ M_star.mulVec u.ofLp) + 0 = (v : ℝ) := by
      have hv_coe : (v : ℝ) = u.ofLp ⬝ᵥ (σ ^ 2 • M_star).mulVec u.ofLp := rfl
      rw [hv_coe, add_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hv_eq] at htot
    refine htot.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : n ≠ 0 := by omega
    change _ = rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) n ω
    rw [rowPredictableQuadVar_def]
    simp only [id_eq]
    have hsum1 : ∑ j ∈ Finset.range n, P[fun ω' ↦ ξ n j ω' ^ 2 | ℱ j] ω =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
          ⟪g i ω, u⟫ ^ 2 * P[fun ω' ↦ (e i ω') ^ 2 | ℱ (i - 1)] ω := by
      rw [sum_Icc_one_eq_sum_range_succ_clt
        (fun i ↦ ⟪g i ω, u⟫ ^ 2 * P[fun ω' ↦ (e i ω') ^ 2 | ℱ (i - 1)] ω) n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hω_var n j (Finset.mem_range.mp hj)]
      dsimp only [H]
      rw [ite_eq_right hn0, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Nat.add_sub_cancel]
      ring
    rw [hsum1, ← mul_assoc, mul_comm (σ ^ 2) (n : ℝ)⁻¹, mul_assoc, ← mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by
      have := (Finset.mem_Icc.mp hi).1
      omega
    rw [ite_eq_right hi0, ite_eq_right hi0]
    ring
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) n ω -
        (v : ℝ)|}) atTop (𝓝 0) := fun ε hε ↦ by
    have hV_meas : ∀ n, AEMeasurable (rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) n) P :=
      fun n ↦ (integrable_rowPredictableQuadVar ξ (fun _ ↦ ℱ) id (fun _ ↦ P) n).aemeasurable
    simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_tendsto_ae hV_meas hV_ae hε
  -- Step 2: Conditional Lindeberg condition for ξ from hL
  have hξ_condL : IsCondLindebergArray ξ (fun _ ↦ ℱ) id (fun _ ↦ P) :=
    isCondLindebergArray_iff.mpr fun ε hε δ hδ ↦ by
      let Cu : ℝ := max B 0 * ‖u‖ + 1
      have hCu_pos : 0 < Cu := add_pos_of_nonneg_of_pos
        (mul_nonneg (le_max_right B 0) (norm_nonneg u)) zero_lt_one
      have hH_le_Cu : ∀ n j ω, |H n j ω| ≤ (if n = 0 then 0 else (Real.sqrt (n : ℝ))⁻¹ * Cu) := by
        intro n j ω
        dsimp only [H]
        split_ifs with hn
        · simp
        · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
          have hcs : |⟪g (j + 1) ω, u⟫| ≤ max B 0 * ‖u‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right ((hB j ω).trans (le_max_left B 0)) (norm_nonneg u))
          dsimp only [Cu]
          linarith
      have hdom_step : ∀ n : ℕ, 1 ≤ n → ∀ j < n,
          P[fun ω' ↦ (ξ n j ω') ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | ℱ j] ≤ᵐ[P]
            fun ω' ↦ (n : ℝ)⁻¹ * Cu ^ 2 *
              P[fun ω'' ↦ (e (j + 1) ω'') ^ 2 *
                Set.indicator {ω''' | (ε / Cu) * Real.sqrt (n : ℝ) < |e (j + 1) ω'''|} 1 ω'' |
                ℱ j] ω' := fun n hn j hj ↦ by
        have hn0 : n ≠ 0 := by omega
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        have hpt : ∀ ω' : Ω,
            (ξ n j ω') ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' ≤
              (n : ℝ)⁻¹ * Cu ^ 2 * ((e (j + 1) ω') ^ 2 *
                Set.indicator {ω''' | (ε / Cu) * Real.sqrt (n : ℝ) < |e (j + 1) ω'''|} 1 ω') := by
          intro ω'
          have hH_le : |H n j ω'| ≤ (Real.sqrt (n : ℝ))⁻¹ * Cu := by
            simpa only [ite_eq_right hn0] using hH_le_Cu n j ω'
          have hH_sq : H n j ω' ^ 2 ≤ (n : ℝ)⁻¹ * Cu ^ 2 := by
            have hrhs_nn : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ * Cu :=
              mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) hCu_pos.le
            have h1 : |H n j ω'| ^ 2 ≤ ((Real.sqrt (n : ℝ))⁻¹ * Cu) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hH_le 2
            rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
            exact h1
          rw [Set.indicator_apply, Set.indicator_apply]
          split_ifs with h1 h2
          · simp only [Pi.one_apply, mul_one]
            dsimp only [ξ, eBase]
            rw [mul_pow]
            calc
              H n j ω' ^ 2 * e (j + 1) ω' ^ 2 ≤ ((n : ℝ)⁻¹ * Cu ^ 2) * e (j + 1) ω' ^ 2 :=
                mul_le_mul_of_nonneg_right hH_sq (sq_nonneg _)
              _ = (n : ℝ)⁻¹ * Cu ^ 2 * e (j + 1) ω' ^ 2 := by ring
          · exfalso
            apply h2
            simp only [Set.mem_ofPred_eq] at h1 ⊢
            have h1' : ε < (Real.sqrt (n : ℝ))⁻¹ * Cu * |e (j + 1) ω'| := by
              have hξ_abs : |ξ n j ω'| = |H n j ω'| * |e (j + 1) ω'| := abs_mul _ _
              rw [hξ_abs] at h1
              exact h1.trans_le (mul_le_mul_of_nonneg_right hH_le (abs_nonneg _))
            rw [div_mul_eq_mul_div, div_lt_iff₀ hCu_pos]
            have hmul := mul_lt_mul_of_pos_right h1' hsqrt_pos
            have hlhs : (Real.sqrt (n : ℝ))⁻¹ * Cu * |e (j + 1) ω'| * Real.sqrt (n : ℝ) =
                |e (j + 1) ω'| * Cu := by
              field_simp [hsqrt_pos.ne']
            linarith
          · rw [mul_zero]
            exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sq_nonneg Cu))
              (mul_nonneg (sq_nonneg _) ( zero_le_one))
          · rw [mul_zero, mul_zero, mul_zero]
        have hlhs_int : Integrable
            (fun ω' ↦ (ξ n j ω') ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω') P := by
          have hξ_sm : StronglyMeasurable (ξ n j) := hξ_mda.stronglyMeasurable_ambient n hj
          have hset : MeasurableSet {ω'' | ε < |ξ n j ω''|} :=
            stronglyMeasurable_const.measurableSet_lt hξ_sm.norm
          refine Integrable.mono' (hξ_mda.integrable_sq n hj)
            ((hξ_sm.pow 2).mul (stronglyMeasurable_const.indicator hset)).aestronglyMeasurable
            (ae_of_all _ fun ω' ↦ ?_)
          rw [Real.norm_eq_abs, Set.indicator_apply]
          split_ifs
          · simp only [Pi.one_apply, mul_one, abs_of_nonneg (sq_nonneg (ξ n j ω')), le_rfl]
          · simp only [mul_zero, abs_zero, sq_nonneg]
        have hrhs_base_int : Integrable (fun ω'' ↦ (e (j + 1) ω'') ^ 2 *
            Set.indicator {ω''' | (ε / Cu) * Real.sqrt (n : ℝ) < |e (j + 1) ω'''|} 1 ω'') P := by
          have he_sm : StronglyMeasurable (e (j + 1)) := (he_meas j).mono (ℱ.le (j + 1))
          have hset : MeasurableSet {ω''' | (ε / Cu) * Real.sqrt (n : ℝ) < |e (j + 1) ω'''|} :=
            stronglyMeasurable_const.measurableSet_lt he_sm.norm
          refine Integrable.mono' (he_L2 j).integrable_sq
            ((he_sm.pow 2).mul (stronglyMeasurable_const.indicator hset)).aestronglyMeasurable
            (ae_of_all _ fun ω'' ↦ ?_)
          rw [Real.norm_eq_abs, Set.indicator_apply]
          split_ifs
          · simp only [Pi.one_apply, mul_one, abs_of_nonneg (sq_nonneg (e (j + 1) ω'')), le_rfl]
          · simp only [mul_zero, abs_zero, sq_nonneg]
        have hmono := condExp_mono (m := ℱ j) hlhs_int
          (hrhs_base_int.const_mul ((n : ℝ)⁻¹ * Cu ^ 2)) (ae_of_all _ hpt)
        filter_upwards [hmono, condExp_smul (μ := P) ((n : ℝ)⁻¹ * Cu ^ 2)
          (fun ω'' ↦ (e (j + 1) ω'') ^ 2 *
            Set.indicator {ω''' | (ε / Cu) * Real.sqrt (n : ℝ) < |e (j + 1) ω'''|} 1 ω'')
          (ℱ j)] with ω' hm hsm
        simpa only [Pi.smul_apply, smul_eq_mul] using hm.trans_eq hsm
      let Lsum : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (id n),
        P[fun ω' ↦ (ξ n j ω') ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | ℱ j] ω
      have hLsum_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Lsum n ω) atTop (𝓝 0) := by
        have hall_dom : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → ∀ j < n,
            P[fun ω' ↦ (ξ n j ω') ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | ℱ j] ω ≤
              (n : ℝ)⁻¹ * Cu ^ 2 *
                P[fun ω'' ↦ (e (j + 1) ω'') ^ 2 *
                  Set.indicator {ω''' | (ε / Cu) * Real.sqrt (n : ℝ) < |e (j + 1) ω'''|} 1 ω'' |
                  ℱ j] ω := by
          rw [ae_all_iff]
          intro n
          by_cases hn : 1 ≤ n
          · have hfin : ∀ᵐ ω ∂P, ∀ j : Fin n,
                P[fun ω' ↦ (ξ n j.val ω') ^ 2 * Set.indicator {ω'' | ε < |ξ n j.val ω''|} 1 ω' |
                    ℱ j.val] ω ≤
                  (n : ℝ)⁻¹ * Cu ^ 2 *
                    P[fun ω'' ↦ (e (j.val + 1) ω'') ^ 2 *
                      Set.indicator {ω''' | (ε / Cu) * Real.sqrt (n : ℝ) < |e (j.val + 1) ω'''|}
                        1 ω'' | ℱ j.val] ω := ae_all_iff.mpr fun j ↦ hdom_step n hn j.val j.isLt
            exact hfin.mono fun ω hω _ j hj ↦ hω ⟨j, hj⟩
          · exact ae_of_all _ fun _ h ↦ absurd h hn
        have hall_nn : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ j < n,
            0 ≤ P[fun ω' ↦ (ξ n j ω') ^ 2 *
              Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | ℱ j] ω := by
          rw [ae_all_iff]
          intro n
          have hfin : ∀ᵐ ω ∂P, ∀ j : Fin n,
              0 ≤ P[fun ω' ↦ (ξ n j.val ω') ^ 2 * Set.indicator {ω'' | ε < |ξ n j.val ω''|} 1 ω' |
                ℱ j.val] ω := ae_all_iff.mpr fun j ↦
            condExp_nonneg (ae_of_all _ fun ω' ↦
              mul_nonneg (sq_nonneg _) (Set.indicator_apply_nonneg fun _ ↦ zero_le_one))
          exact hfin.mono fun ω hω j hj ↦ hω ⟨j, hj⟩
        filter_upwards [hall_dom, hall_nn, hL (ε / Cu) (div_pos hε hCu_pos)]
          with ω hω_dom hω_nn hω_L
        have hrhs_lim : Tendsto (fun n : ℕ ↦ Cu ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
            P[fun ω' ↦ (e i ω') ^ 2 *
              Set.indicator {ω'' | (ε / Cu) * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
              ℱ (i - 1)] ω)) atTop (𝓝 0) := by
          simpa only [mul_zero] using hω_L.const_mul (Cu ^ 2)
        refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
          (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hrhs_lim
        · exact Finset.sum_nonneg fun j hj ↦ hω_nn n j (Finset.mem_range.mp hj)
        · dsimp only [Lsum]
          simp only [id_eq]
          calc
            ∑ j ∈ Finset.range n,
                P[fun ω' ↦ (ξ n j ω') ^ 2 * Set.indicator {ω'' | ε < |ξ n j ω''|} 1 ω' | ℱ j] ω
                ≤ ∑ j ∈ Finset.range n, (n : ℝ)⁻¹ * Cu ^ 2 *
                  P[fun ω'' ↦ (e (j + 1) ω'') ^ 2 *
                    Set.indicator {ω''' | (ε / Cu) * Real.sqrt (n : ℝ) < |e (j + 1) ω'''|} 1 ω'' |
                    ℱ j] ω := Finset.sum_le_sum fun j hj ↦ hω_dom n hn j (Finset.mem_range.mp hj)
            _ = Cu ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
                  P[fun ω' ↦ (e i ω') ^ 2 *
                    Set.indicator {ω'' | (ε / Cu) * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
                    ℱ (i - 1)] ω) := by
              rw [← Finset.mul_sum, sum_Icc_one_eq_sum_range_succ_clt _ n]
              simp only [Nat.add_sub_cancel]
              ring
      have hLsum_meas : ∀ n, AEMeasurable (Lsum n) P := fun n ↦
        Finset.aemeasurable_fun_sum _ fun j _ ↦ integrable_condExp.aemeasurable
      have hprob := tendsto_measureReal_dist_ge_of_tendsto_ae hLsum_meas hLsum_ae hδ
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) hprob
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      exact hω.trans (le_abs_self _)
  -- Step 3: Apply the univariate conditional Lindeberg martingale CLT
  have hclt := hξ_mda.tendstoInDistribution_sum_of_condLindeberg hV_prob hξ_condL
    (HasLaw.id (μ := gaussianReal 0 v))
  have hsum_eq : (fun (n : ℕ) ω ↦ ∑ j ∈ Finset.range (id n), ξ n j ω) =
      fun (n : ℕ) ω ↦ ⟪(Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • g i ω, u⟫ := by
    ext n ω
    by_cases hn : n = 0
    · subst hn
      simp [ξ]
    · simp only [id_eq, inner_smul_left, RCLike.conj_to_real, sum_inner, inner_smul_left]
      rw [sum_Icc_one_eq_sum_range_succ_clt (fun i ↦ e i ω * ⟪g i ω, u⟫) n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [ξ, H, eBase]
      rw [ite_eq_right hn]
      ring
  exact hsum_eq ▸ hclt

/-- **Multivariate Hall–Heyde martingale central limit theorem (whitened standard normal
`multivariateGaussian 0 1` form)**: under the hypotheses of
`ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian` with `0 < σ`
and `M_star.PosDef`,
`(√n)⁻¹ • σ⁻¹ • (CFC.sqrt M_star)⁻¹.toEuclideanLin (∑ i ∈ Finset.Icc 1 n, e i ω • g i ω)`
converges in distribution to `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_inv_sqrt_smul_whitened_sum_Icc_multivariateGaussian
    {Ω Ω' ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {g : ℕ → Ω → EuclideanSpace ℝ ι}
    (hg_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (g (k + 1)))
    (hg_bdd : ∃ B : ℝ, ∀ k : ℕ, ∀ ω : Ω, ‖g (k + 1) ω‖ ≤ B)
    {e : ℕ → Ω → ℝ}
    (he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e (k + 1)))
    (he_L2 : ∀ k : ℕ, MemLp (e (k + 1)) 2 P)
    (he_cond : ∀ k : ℕ, P[e (k + 1) | ℱ k] =ᵐ[P] 0)
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
      P[fun ω' ↦ (e i ω') ^ 2 * Set.indicator {ω'' | ε * Real.sqrt (n : ℝ) < |e i ω''|} 1 ω' |
        ℱ (i - 1)] ω) atTop (𝓝 0))
    {σ : ℝ} (hσ : 0 < σ)
    (hAH : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ P[fun ω' ↦ (e (k + 1) ω') ^ 2 | ℱ k] ω) atTop (𝓝 (σ ^ 2)))
    {M_star : Matrix ι ι ℝ} (hM : M_star.PosDef)
    (hGram : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (g i ω).ofLp (g i ω).ofLp) atTop (𝓝 M_star))
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ •
        σ⁻¹ • (CFC.sqrt M_star)⁻¹.toEuclideanLin (∑ i ∈ Finset.Icc 1 n, e i ω • g i ω))
      atTop Z (fun _ ↦ P) P' := by
  let μY : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 (σ ^ 2 • M_star)
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_Icc_multivariateGaussian
    hg_meas hg_bdd he_meas he_L2 he_cond hL hAH hM.posSemidef hGram (HasLaw.id (μ := μY))
  let A : Matrix ι ι ℝ := σ⁻¹ • (CFC.sqrt M_star)⁻¹
  have hS : (σ ^ 2 • M_star).PosSemidef := hM.posSemidef.smul (sq_nonneg σ)
  have hcov : A * (σ ^ 2 • M_star) * Aᵀ = 1 := by
    dsimp only [A]
    rw [Matrix.transpose_smul, hM.inv_cfc_sqrt_transpose, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
    have hsc : σ⁻¹ * σ⁻¹ * σ ^ 2 = 1 := by field_simp [hσ.ne']
    rw [hsc, one_smul, hM.inv_cfc_sqrt_mul_mul_inv_cfc_sqrt]
  have hA_clt := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    hS hclt HasLaw.id (A := fun _ _ ↦ A) (fun _ ↦ aemeasurable_const)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds) (hcov.symm ▸ hZ)
  have heq_fn : (fun (n : ℕ) ω ↦ A.toEuclideanLin
      ((Real.sqrt (n : ℝ))⁻¹ • ∑ i ∈ Finset.Icc 1 n, e i ω • g i ω)) =
      fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ))⁻¹ •
        σ⁻¹ • (CFC.sqrt M_star)⁻¹.toEuclideanLin (∑ i ∈ Finset.Icc 1 n, e i ω • g i ω) := by
    ext n ω i
    simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_left_comm]
  exact heq_fn ▸ hA_clt

end MultivariateHallHeyde

/-! ### 5. `[Nontrivial]` Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: under the bivariate standard
Gaussian law `multivariateGaussian 0 1`, there exist a genuinely positive-definite matrix
`M_star = 2 • 1`, a strictly positive scale `σ = 2`, genuinely varying random matrices
`C n = M_hat n = (2 + (n + 1)⁻¹) • 1 ≠ M_star`, and random vectors `V n, U n` satisfying every
hypothesis of `tendstoInDistribution_of_ae_eventually_mul_eq`,
`tendstoInDistribution_inv_sigma_sqrt_of_ae_eventually_mul_eq`, and
`tendstoInDistribution_inv_sigma_sqrt_hat_of_ae_eventually_mul_eq` simultaneously. -/
theorem exists_matrixSlutsky_and_inverseEq_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) (σ : ℝ)
        (M_star : Matrix (Fin 2) (Fin 2) ℝ)
        (V U : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (C M_hat : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
        0 < σ ∧ M_star.PosDef ∧
        (∀ n ω, C n ω ≠ M_star) ∧
        (∀ n, AEMeasurable (V n) (P : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ n, AEMeasurable (C n) (P : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ᵐ ω ∂(P : Measure (EuclideanSpace ℝ (Fin 2))), Tendsto (fun n ↦ C n ω) atTop (𝓝 M_star)) ∧
        (∀ᵐ ω ∂(P : Measure (EuclideanSpace ℝ (Fin 2))),
          ∀ᶠ n : ℕ in atTop, (C n ω).toEuclideanLin (V n ω) = U n ω) ∧
        TendstoInDistribution (fun n ω ↦ σ⁻¹ • (CFC.sqrt (M_hat n ω)).toEuclideanLin (V n ω))
          atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (fun _ ↦ (P : Measure (EuclideanSpace ℝ (Fin 2))))
          (P : Measure (EuclideanSpace ℝ (Fin 2))) := by
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := ⟨P₀, inferInstance⟩
  let σ : ℝ := 2
  let M_star : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hM : M_star.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hσ : 0 < σ := by norm_num [σ]
  let c : ℕ → ℝ := fun n ↦ 2 + ((n : ℝ) + 1)⁻¹
  let C : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n _ ↦ c n • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let U : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ ω ↦ (σ • CFC.sqrt M_star).toEuclideanLin ω
  let V : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ (c n)⁻¹ • U n ω
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp only [c]; positivity
  have hc_lim : Tendsto c atTop (𝓝 2) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hC_ne : ∀ n ω, C n ω ≠ M_star := fun n _ hEq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hEq
    simp only [C, M_star, c, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
  have hC_lim : ∀ᵐ ω ∂(P : Measure (EuclideanSpace ℝ (Fin 2))),
      Tendsto (fun n ↦ C n ω) atTop (𝓝 M_star) :=
    ae_of_all _ fun _ ↦ hc_lim.smul tendsto_const_nhds
  have hC_herm : ∀ᵐ ω ∂(P : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ᶠ n : ℕ in atTop, (C n ω).IsHermitian :=
    ae_of_all _ fun _ ↦ Eventually.of_forall fun n ↦ by
      change (c n • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᴴ = c n • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      simp
  have heq : ∀ᵐ ω ∂(P : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ᶠ n : ℕ in atTop, (C n ω).toEuclideanLin (V n ω) = U n ω :=
    ae_of_all _ fun ω ↦ Eventually.of_forall fun n ↦ by
      ext i
      dsimp only [C, V]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
        Matrix.one_mulVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        mul_inv_cancel_left₀ (hc_pos n).ne']
  have hU_clt : TendstoInDistribution
      (fun n ω ↦ (σ⁻¹ • (CFC.sqrt M_star)⁻¹).toEuclideanLin (U n ω)) atTop
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ (P : Measure (EuclideanSpace ℝ (Fin 2))))
      (P : Measure (EuclideanSpace ℝ (Fin 2))) := by
    have hEq_id : (fun n ω ↦ (σ⁻¹ • (CFC.sqrt M_star)⁻¹).toEuclideanLin (U n ω)) =
        fun _ ω ↦ ω := by
      ext n ω i
      have hmul : (σ⁻¹ • (CFC.sqrt M_star)⁻¹) * (σ • CFC.sqrt M_star) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul,
          hM.inv_cfc_sqrt_mul_cfc_sqrt]
      have hvec : (σ⁻¹ • (CFC.sqrt M_star)⁻¹).toEuclideanLin (U n ω) = ω := by
        dsimp only [U]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul,
          Matrix.one_mulVec, WithLp.toLp_ofLp]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) hvec
    rw [hEq_id]
    exact ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, tendsto_const_nhds⟩
  have hV_meas : ∀ n, AEMeasurable (V n) (P : Measure (EuclideanSpace ℝ (Fin 2))) := fun n ↦ by
    have hcont : Continuous (V n) :=
      ((σ • CFC.sqrt M_star).toEuclideanLin.toContinuousLinearMap.continuous).const_smul (c n)⁻¹
    exact hcont.measurable.aemeasurable
  exact ⟨inferInstance, P, σ, M_star, V, U, C, C, hσ, hM, hC_ne,
    hV_meas, fun _ ↦ aemeasurable_const, hC_lim, heq,
    tendstoInDistribution_inv_sigma_sqrt_hat_of_ae_eventually_mul_eq hσ hM hV_meas
      (fun _ ↦ aemeasurable_const) hC_lim heq hU_clt HasLaw.id
      (fun _ ↦ aemeasurable_const) hC_herm hC_lim⟩

end Witnesses

end ProbabilityTheory
