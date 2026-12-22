module

public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Probability.RandomMatrixUniversality.BrezinHikamiLimit
import PaperLib.Probability.RandomMatrixUniversality.BulkGreenComparison
import PaperLib.Probability.RandomMatrixUniversality.BulkPoissonLimit
import PaperLib.Probability.RandomMatrixUniversality.DivisibleWigner
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Bulk Sine-Kernel Determinantal Correlation Universality

Microscopic `k`-point eigenvalue correlations of complex Hermitian generalized Wigner matrices at
bulk energies `E ∈ (-2, 2)` converge to Dyson's sine-kernel determinantal point process
`K_sin(x, y) = sinc (π (x - y))`.

## Main declarations

* standard Lean axioms Dyson sine kernel & observables (publicly re-exported from
  `BulkCorrelation`):
  `sineKernel`, `sineKernel_eq_intervalIntegral`, `sineKernelMatrix`,
  `posSemidef_sineKernelMatrix`, `sineKernelCorrelation`,
  `sineKernelCorrelation_two_isBigO_pow_four`, `sineKernelCorrelation_nonneg`,
  `sineKernelCorrelation_le_one`, `sineKernelCorrelation_eq_zero_of_eq`, `empiricalCorrelationSum`,
  `empiricalCorrelationSum_one`, `empiricalCorrelationSum_two`,
  `integrable_empiricalCorrelationSum`.
* Bulk sine-kernel universality theorem & consequences:
  `bulk_sine_kernel_universality`, `gue_bulk_sine_kernel_universality`,
  `bulk_one_point_density_universality`, `bulk_two_point_pair_correlation_universality`,
  `bulk_correlation_asymptotic_translation_invariance`.
* Witnesses (under standard Lean axioms) & sharpness counterexamples:
  `goe_two_gap_hasLaw_chiMeasure`,
  `goe_two_gap_rayleigh_cdf`, `goe_two_gap_le_sq_div_four`, `gue_two_gap_hasLaw_chiMeasure`,
  `gue_two_gap_maxwell_boltzmann_cdf`, `gue_two_gap_cubic_repulsion`, `uniformDiagonalMeasure`,
  `uniformDiagonalMatrix`, `uniformDiagonalMatrix_surviving_hypotheses`,
  `uniformDiagonalMatrix_one_point_tendsto`, `uniformDiagonalMatrix_two_point_tendsto`,
  `uniform_diagonal_bulk_universality_failure`, `stdSemicircleDensity_eq_zero_of_notMem_Ioo`,
  `boundary_energy_bulk_scaling_failure`.
-/

public section
noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Bulk sine-kernel universality theorem and corollaries -/

/-- **Bulk sine-kernel correlation universality** (Bourgade--Erdős--Yau--Yin 2016;
Landon--Sosoe--Yau 2019). For any sequence of complex Hermitian (`β = 2`) asymptotically
generalized Wigner matrices with uniform variance flatness `(c₁, c₂)`, row-sum defect bound `c₃`,
and uniform subexponential entry tails `(ϑ, B)`, the expected empirical rescaled `k`-point
correlation observable at every bulk energy `E ∈ (-2, 2)` converges to the Dyson sine-kernel
determinantal integral for every `k ≥ 1` and every continuous compactly supported test function. -/
theorem bulk_sine_kernel_universality
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hC : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
    (hT : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
        ((hW (n + 1) (Nat.succ_pos n)).isHermitian ω)
        k E (stdSemicircleDensity E) O ∂(P (n + 1)))
      atTop (nhds (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x)) :=
  bulk_sine_kernel_universality_of_comparison
    (H' := fun N ↦ divisibleWigner (H N) (P N))
    (P' := fun N ↦ (P N).prod (gaussianMatrixMeasure N))
    (fun N hN ↦ (hW N hN).isHermitian)
    (fun N hN ↦ ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1)
    (fun N hN ↦ isHermitian_divisibleWigner (hW N hN).isHermitian (P N))
    (fun N hN ↦ measurable_divisibleWigner_apply hN
      ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN)).2.2.2.2.1 (P N))
    hE
    (fun k hk {_ _} hR hη _ hε ↦
      bulk_green_comparison_divisibleWigner hW hC hT hE k hk hR hη hε)
    (fun k hk ↦ divisibleWigner_bulk_resolvent_moment_bound hW hT hE k hk)
    (fun k hk φ hφ_cont hφ_supp ↦
      divisibleWigner_bulk_tensor_universality hW hT hE k hk φ hφ_cont hφ_supp)
    hk hO_cont hO_supp

/-- **GUE bulk universality.** Specialization of `bulk_sine_kernel_universality` to `GUE(N)`. -/
theorem gue_bulk_sine_kernel_universality {E : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Tendsto
      (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 2 (n + 1) g)
        (isHermitian_gaussianEnsemble 2 (n + 1) g)
        k E (stdSemicircleDensity E) O ∂(gaussianMatrixMeasure (n + 1)))
      atTop (nhds (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x)) :=
  bulk_sine_kernel_universality
    (fun N hN ↦ (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN).isAsymptoticWignerMatrix)
    (fun N _ ↦ isComplexHermitianEnsemble_gaussianEnsemble_two N)
    (fun N hN i j ↦ hasSubexpTail_gaussianEnsemble_two N hN i j) hE hk hO_cont hO_supp

section BulkCorollaries
variable {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B E : ℝ}
  (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
  (hC : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
  (hT : ∀ N, 0 < N → ∀ i j : Fin N,
    HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
  (hE : E ∈ Ioo (-2 : ℝ) 2)
include hC hT hE

/-- **One-point microscopic bulk density universality** (`k = 1`). -/
theorem bulk_one_point_density_universality {O : (Fin 1 → ℝ) → ℝ}
    (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, ∑ j : Fin (n + 1), O fun _ ↦
        ((n + 1 : ℕ) : ℝ) * stdSemicircleDensity E *
          (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀
            (j.cast (Fintype.card_fin (n + 1)).symm) - E) ∂(P (n + 1)))
      atTop (nhds (∫ x : Fin 1 → ℝ, O x)) := by
  simpa only [empiricalCorrelationSum_one, sineKernelCorrelation_one, mul_one] using
    bulk_sine_kernel_universality hW hC hT hE le_rfl hO_cont hO_supp

/-- **Two-point bulk pair-correlation universality** (`k = 2`). -/
theorem bulk_two_point_pair_correlation_universality {O : (Fin 2 → ℝ) → ℝ}
    (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, ∑ p : Fin (n + 1), ∑ q ∈ Finset.univ.erase p,
        O ![((n + 1 : ℕ) : ℝ) * stdSemicircleDensity E *
              (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀
                (p.cast (Fintype.card_fin (n + 1)).symm) - E),
            ((n + 1 : ℕ) : ℝ) * stdSemicircleDensity E *
              (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀
                (q.cast (Fintype.card_fin (n + 1)).symm) - E)] ∂(P (n + 1)))
      atTop (nhds (∫ x : Fin 2 → ℝ, O x * (1 - sineKernel (x 0) (x 1) ^ 2))) := by
  simpa only [empiricalCorrelationSum_two, sineKernelCorrelation_two] using
    bulk_sine_kernel_universality hW hC hT hE one_le_two hO_cont hO_supp

/-- **Microscopic translation invariance** of bulk `k`-point correlations under `x ↦ x + h`. -/
theorem bulk_correlation_asymptotic_translation_invariance {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) (h : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
        ((hW (n + 1) (Nat.succ_pos n)).isHermitian ω)
        k E (stdSemicircleDensity E) (fun x ↦ O fun r ↦ x r + h) ∂(P (n + 1)))
      atTop (nhds (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x)) := by
  let v : Fin k → ℝ := fun _ ↦ h
  have hcont : Continuous (fun x : Fin k → ℝ ↦ O fun r ↦ x r + h) :=
    hO_cont.comp (continuous_pi fun r ↦ (continuous_apply r).add continuous_const)
  have hsupp : HasCompactSupport (fun x : Fin k → ℝ ↦ O fun r ↦ x r + h) :=
    hO_supp.comp_homeomorph (Homeomorph.addRight v)
  have htend := bulk_sine_kernel_universality hW hC hT hE hk hcont hsupp
  rwa [show (∫ x : Fin k → ℝ, O (fun r ↦ x r + h) * sineKernelCorrelation k x) =
      ∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x from
    (integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [← sineKernelCorrelation_translate k x h]; rfl)).trans
      (integral_add_right_eq_self (fun y : Fin k → ℝ ↦ O y * sineKernelCorrelation k y) v)] at htend

end BulkCorollaries

/-! ### Base-case (under standard Lean axioms) witnesses: exact `2 × 2` GOE and GUE gap laws -/

section TwoByTwoWitnesses

private lemma norm_inv_sqrt_two_sq : ‖((Real.sqrt ((2 : ℕ) : ℝ))⁻¹ : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
  rw [Nat.cast_ofNat, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt zero_le_two]

private lemma hasLaw_diag_diff_gaussianMatrixMeasure :
    HasLaw (fun g : Fin 2 × Fin 2 → ℝ ↦ g (0, 0) - g (1, 1))
      (gaussianReal 0 2) (gaussianMatrixMeasure 2) := by
  have hneg : HasLaw (fun g : Fin 2 × Fin 2 → ℝ ↦ -g (1, 1))
      (gaussianReal 0 1) (gaussianMatrixMeasure 2) := by
    convert gaussianReal_const_mul (hasLaw_eval_gaussianMatrixMeasure 2 (1, 1)) (-1) using 1
      <;> [ext g; skip] <;> simp
  have hind : IndepFun (fun g : Fin 2 × Fin 2 → ℝ ↦ g (0, 0))
      (fun g : Fin 2 × Fin 2 → ℝ ↦ -g (1, 1)) (gaussianMatrixMeasure 2) := by
    simpa [Function.comp_def] using
      ((iIndepFun_eval_gaussianMatrixMeasure 2).indepFun
        (show ((0, 0) : Fin 2 × Fin 2) ≠ (1, 1) by decide)).comp measurable_id measurable_neg
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun g : Fin 2 × Fin 2 → ℝ ↦ g (0, 0) - g (1, 1)) =
      (fun g ↦ g (0, 0)) + fun g ↦ -g (1, 1) from funext fun _ ↦ sub_eq_add_neg _ _,
    gaussianReal_add_gaussianReal_of_indepFun hind
      (hasLaw_eval_gaussianMatrixMeasure 2 (0, 0)) hneg]; norm_num

/-- Exact chi-law identification for the spectral gap of `2 × 2` GOE: `Δ_GOE ~ χ_2(√2)`. -/
theorem goe_two_gap_hasLaw_chiMeasure :
    HasLaw
      (fun g ↦ (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1)
      (chiMeasure 2 (Real.sqrt 2)) (gaussianMatrixMeasure 2) := by
  let S : Fin 2 → Finset (Fin 2 × Fin 2) := ![{(0, 0), (1, 1)}, {(0, 1)}]
  let Y : Fin 2 → (Fin 2 × Fin 2 → ℝ) → ℝ :=
    ![fun g ↦ g (0, 0) - g (1, 1), fun g ↦ Real.sqrt 2 * g (0, 1)]
  let φ : (i : Fin 2) → (S i → ℝ) → ℝ
    | ⟨0, _⟩ => fun u ↦ u ⟨(0, 0), by simp [S]⟩ - u ⟨(1, 1), by simp [S]⟩
    | ⟨1, _⟩ => fun u ↦ Real.sqrt 2 * u ⟨(0, 1), by simp [S]⟩
  have hind : iIndepFun Y (gaussianMatrixMeasure 2) :=
    (((iIndepFun_eval_gaussianMatrixMeasure 2).finsets_comp
      (fun p ↦ (measurable_pi_apply p).aemeasurable) S (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [S, Function.onFun])).comp φ
      (fun i ↦ by fin_cases i <;> dsimp only [φ] <;> fun_prop)).congr fun i ↦
        .of_forall fun _ ↦ by fin_cases i <;> rfl
  have hlaw : ∀ i : Fin 2, HasLaw (Y i) (gaussianReal 0 2) (gaussianMatrixMeasure 2) := fun i ↦ by
    fin_cases i
    · exact hasLaw_diag_diff_gaussianMatrixMeasure
    · have h1 := gaussianReal_const_mul (hasLaw_eval_gaussianMatrixMeasure 2 (0, 1)) (Real.sqrt 2)
      rwa [show gaussianReal (Real.sqrt 2 * 0) (NNReal.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) * 1) =
          gaussianReal 0 2 by
        congr 1 <;> [simp; exact NNReal.eq (by simp [Real.sq_sqrt zero_le_two])]] at h1
  have hnorm := hind.hasLaw_norm_gaussianReal (v := 2) two_ne_zero hlaw
  simp only [Fintype.card_fin, Nat.cast_ofNat, NNReal.coe_ofNat] at hnorm
  refine hnorm.congr (.of_forall fun g ↦ ?_)
  dsimp only
  rw [Matrix.IsHermitian.eigenvalues₀_fin_two_gap, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, Y]
  have hre (i : Fin 2) : (gaussianEnsemble 1 2 g i i).re = g (i, i) := by
    rw [gaussianEnsemble_apply_self_of_eq_one g rfl i]; simp [Nat.cast_ofNat]
  have h01 : ‖gaussianEnsemble 1 2 g 0 1‖ ^ 2 = g (0, 1) ^ 2 / 2 := by
    rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl (by decide : (0 : Fin 2) < 1), norm_mul,
      mul_pow, norm_inv_sqrt_two_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  rw [hre 0, hre 1, h01, mul_pow, Real.sq_sqrt zero_le_two]; congr 1; ring

/-- **Exact Rayleigh CDF for `2 × 2` GOE:** `P(λ₀ - λ₁ ≤ r) = 1 - exp (-r² / 4)`. -/
theorem goe_two_gap_rayleigh_cdf {r : ℝ} (hr : 0 ≤ r) :
    (gaussianMatrixMeasure 2).real
      {g | (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1 ≤ r} =
      1 - Real.exp (-(r ^ 2 / 4)) := by
  have hlaw := goe_two_gap_hasLaw_chiMeasure
  have := isProbabilityMeasure_chiMeasure (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_pos.mpr two_pos)
  have := isProbabilityMeasure_expMeasure (by positivity : (0 : ℝ) < 1 / 2)
  rw [show (gaussianMatrixMeasure 2).real
      {g | (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1 ≤ r} =
      cdf (chiMeasure 2 (Real.sqrt 2)) r by
      rw [cdf_eq_real, Measure.real, Measure.real, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]; rfl,
    chiMeasure_of_scale_pos (Real.sqrt_pos.mpr two_pos), chiSquaredMeasure_two,
    Measure.cdf_map_const_mul_sqrt _ (Real.sqrt_pos.mpr two_pos),
    cdf_expMeasure_eq (by positivity), ite_eq_right (not_lt.mpr hr), div_pow,
    Real.sq_sqrt zero_le_two, ite_eq_left (by positivity)]
  congr 1; congr 1; ring

/-- **Quadratic CDF / linear level-repulsion upper bound** for `2 × 2` GOE. -/
theorem goe_two_gap_le_sq_div_four {r : ℝ} (hr : 0 ≤ r) :
    (gaussianMatrixMeasure 2).real
      {g | (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1 ≤ r} ≤ r ^ 2 / 4 := by
  rw [goe_two_gap_rayleigh_cdf hr]; linarith [Real.add_one_le_exp (-(r ^ 2 / 4))]

/-- Exact chi-law identification for the spectral gap of `2 × 2` GUE: `Δ_GUE ~ χ_3(1)`. -/
theorem gue_two_gap_hasLaw_chiMeasure :
    HasLaw
      (fun g ↦ (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1)
      (chiMeasure 3 1) (gaussianMatrixMeasure 2) := by
  let S : Fin 3 → Finset (Fin 2 × Fin 2) := ![{(0, 0), (1, 1)}, {(0, 1)}, {(1, 0)}]
  let Y : Fin 3 → (Fin 2 × Fin 2 → ℝ) → ℝ :=
    ![fun g ↦ (Real.sqrt 2)⁻¹ * (g (0, 0) - g (1, 1)), fun g ↦ g (0, 1), fun g ↦ g (1, 0)]
  let φ : (i : Fin 3) → (S i → ℝ) → ℝ
    | ⟨0, _⟩ => fun u ↦ (Real.sqrt 2)⁻¹ * (u ⟨(0, 0), by simp [S]⟩ - u ⟨(1, 1), by simp [S]⟩)
    | ⟨1, _⟩ => fun u ↦ u ⟨(0, 1), by simp [S]⟩
    | ⟨2, _⟩ => fun u ↦ u ⟨(1, 0), by simp [S]⟩
  have hind : iIndepFun Y (gaussianMatrixMeasure 2) :=
    (((iIndepFun_eval_gaussianMatrixMeasure 2).finsets_comp
      (fun p ↦ (measurable_pi_apply p).aemeasurable) S (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [S, Function.onFun])).comp φ
      (fun i ↦ by fin_cases i <;> dsimp only [φ] <;> fun_prop)).congr fun i ↦
        .of_forall fun _ ↦ by fin_cases i <;> rfl
  have hlaw : ∀ i : Fin 3, HasLaw (Y i) (gaussianReal 0 1) (gaussianMatrixMeasure 2) := fun i ↦ by
    fin_cases i
    · have h0 := gaussianReal_const_mul hasLaw_diag_diff_gaussianMatrixMeasure (Real.sqrt 2)⁻¹
      rwa [show gaussianReal ((Real.sqrt 2)⁻¹ * 0)
          (NNReal.mk ((Real.sqrt 2)⁻¹ ^ 2) (sq_nonneg _) * 2) = gaussianReal 0 1 by
        congr 1 <;> [simp; exact NNReal.eq (by simp [Real.sq_sqrt zero_le_two])]] at h0
    · exact hasLaw_eval_gaussianMatrixMeasure 2 (0, 1)
    · exact hasLaw_eval_gaussianMatrixMeasure 2 (1, 0)
  have hnorm := hind.hasLaw_norm_gaussianReal (v := 1) one_ne_zero hlaw
  simp only [Fintype.card_fin, Nat.cast_ofNat, NNReal.coe_one, Real.sqrt_one] at hnorm
  refine hnorm.congr (.of_forall fun g ↦ ?_)
  dsimp only
  rw [Matrix.IsHermitian.eigenvalues₀_fin_two_gap, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs, Y]
  have h2 : (2 : ℕ) ≠ 1 := by decide
  have hre (i : Fin 2) : (gaussianEnsemble 2 2 g i i).re = (Real.sqrt 2)⁻¹ * g (i, i) := by
    rw [gaussianEnsemble_apply_self_of_ne_one g h2 i, Nat.cast_ofNat, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have h01 : ‖gaussianEnsemble 2 2 g 0 1‖ ^ 2 = (g (0, 1) ^ 2 + g (1, 0) ^ 2) / 4 := by
    rw [gaussianEnsemble_apply_of_lt_of_ne_one g h2 (by decide : (0 : Fin 2) < 1), norm_mul,
      mul_pow, norm_inv_sqrt_two_sq, Complex.norm_sq_add_I_mul_div_sqrt_two]; ring
  rw [hre 0, hre 1, h01]; congr 1; ring

/-- **Exact Maxwell--Boltzmann gap CDF for `2 × 2` GUE:** for all `r ≥ 0`,
`P(λ₀ - λ₁ ≤ r) = √(2 / π) ∫₀ʳ ρ² exp(-ρ² / 2) dρ`. -/
theorem gue_two_gap_maxwell_boltzmann_cdf {r : ℝ} (hr : 0 ≤ r) :
    (gaussianMatrixMeasure 2).real
      {g | (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1 ≤ r} =
      Real.sqrt (2 / Real.pi) * ∫ ρ in (0 : ℝ)..r, ρ ^ 2 * Real.exp (-(ρ ^ 2 / 2)) := by
  have hlaw := gue_two_gap_hasLaw_chiMeasure
  have hpdf_eq (ρ : ℝ) (hρ : 0 < ρ) :
      chiPDFReal 3 1 ρ = Real.sqrt (2 / Real.pi) * (ρ ^ 2 * Real.exp (-(ρ ^ 2 / 2))) := by
    rw [chiPDFReal_of_pos (by norm_num) zero_lt_one hρ, div_one, div_one,
      show Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq],
      show (2 : ℝ) ^ (1 - (3 : ℝ) / 2) = (Real.sqrt 2)⁻¹ by
        rw [show (1 - (3 : ℝ) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          ← Real.sqrt_eq_rpow],
      show ρ ^ ((3 : ℝ) - 1) = ρ ^ 2 by
        rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast],
      Real.sqrt_div zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    nlinarith [Real.sq_sqrt zero_le_two]
  rw [show (gaussianMatrixMeasure 2).real
      {g | (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1 ≤ r} =
      (chiMeasure 3 1).real (Iic r) by
      rw [Measure.real, Measure.real, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic]; rfl,
    Measure.real, chiMeasure_eq_withDensity (by norm_num : (0 : ℝ) < 3),
    withDensity_apply _ measurableSet_Iic,
    show ∫⁻ ρ in Iic r, chiPDF 3 1 ρ = ∫⁻ ρ in Ioc 0 r, ENNReal.ofReal
        (Real.sqrt (2 / Real.pi) * (ρ ^ 2 * Real.exp (-(ρ ^ 2 / 2)))) by
      rw [show Iic r = Iic 0 ∪ Ioc 0 r from by
          ext x; simp only [mem_Iic, mem_union, mem_Ioc]
          exact ⟨fun hx ↦ (le_or_gt x 0).imp id fun h ↦ ⟨h, hx⟩, fun h ↦ h.elim (·.trans hr) (·.2)⟩,
        lintegral_union measurableSet_Ioc (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1),
        (setLIntegral_eq_zero_iff' measurableSet_Iic (measurable_chiPDF 3 1).aemeasurable).mpr
          (ae_of_all _ fun _ hρ ↦ chiPDF_of_nonpos hρ), zero_add]
      exact setLIntegral_congr_fun measurableSet_Ioc fun ρ hρ ↦ by
        rw [chiPDF_eq_ofReal, hpdf_eq ρ hρ.1],
    ← ofReal_integral_eq_lintegral_ofReal (by fun_prop : Continuous _).integrableOn_Ioc
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ _ ↦ by positivity),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity),
    ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_const_mul]

/-- **Sharp cubic level-repulsion bounds** for `2 × 2` GUE: for all `r ≥ 0`,
`√(2/π) exp(-r²/2) (r³/3) ≤ P(λ₀ - λ₁ ≤ r) ≤ √(2/π) (r³/3)`. -/
theorem gue_two_gap_cubic_repulsion {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (2 / Real.pi) * Real.exp (-(r ^ 2 / 2)) * (r ^ 3 / 3) ≤
      (gaussianMatrixMeasure 2).real
        {g | (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
          (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1 ≤ r} ∧
    (gaussianMatrixMeasure 2).real
      {g | (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
        (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1 ≤ r} ≤
      Real.sqrt (2 / Real.pi) * (r ^ 3 / 3) := by
  rw [gue_two_gap_maxwell_boltzmann_cdf hr]
  have hint_sq : IntervalIntegrable (fun ρ : ℝ ↦ ρ ^ 2) volume 0 r :=
    (continuous_pow 2).intervalIntegrable 0 r
  have hint_main : IntervalIntegrable (fun ρ : ℝ ↦ ρ ^ 2 * Real.exp (-(ρ ^ 2 / 2))) volume 0 r :=
    (by fun_prop : Continuous _).intervalIntegrable 0 r
  have hpow : ∫ ρ in (0 : ℝ)..r, ρ ^ 2 = r ^ 3 / 3 := by rw [integral_pow]; norm_num
  have hc : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  refine ⟨?_, mul_le_mul_of_nonneg_left (by
    rw [← hpow]
    exact intervalIntegral.integral_mono_on hr hint_main hint_sq fun ρ _ ↦ by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (sq_nonneg ρ)) hc⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (by
    rw [← hpow, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr (hint_sq.const_mul _) hint_main fun ρ hρ ↦ ?_
    rw [mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (sq_nonneg ρ)
    gcongr <;> [exact hρ.1; exact hρ.2]) hc

end TwoByTwoWitnesses

/-! ### Sharpness counterexamples (under standard Lean axioms): flatness failure and non-bulk
energies -/

section SharpnessCounterexamples

/-- Product probability measure of `N` independent `Uniform[-√3, √3]` coordinates. -/
def uniformDiagonalMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)

/-- Definitional expansion of `ProbabilityTheory.uniformDiagonalMeasure`. -/
theorem uniformDiagonalMeasure_def (N : ℕ) : uniformDiagonalMeasure N =
    Measure.pi fun _ : Fin N ↦ uniformMeasure (-Real.sqrt 3) (Real.sqrt 3) := (rfl)

private lemma neg_sqrt_three_lt_sqrt_three : -Real.sqrt 3 < Real.sqrt 3 := by
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- `uniformDiagonalMeasure N` is a probability measure. -/
instance isProbabilityMeasure_uniformDiagonalMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformDiagonalMeasure N) := by
  have := isProbabilityMeasure_uniformMeasure neg_sqrt_three_lt_sqrt_three
  rw [uniformDiagonalMeasure_def]; infer_instance

/-- Diagonal Hermitian matrix `diag(x_0, …, x_{N-1})` with real entries `x : Fin N → ℝ`. -/
def uniformDiagonalMatrix (N : ℕ) (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ (x i : ℂ)

/-- Definitional expansion of `ProbabilityTheory.uniformDiagonalMatrix`. -/
theorem uniformDiagonalMatrix_def (N : ℕ) (x : Fin N → ℝ) :
    uniformDiagonalMatrix N x = Matrix.diagonal fun i ↦ (x i : ℂ) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.uniformDiagonalMatrix`. -/
@[simp, grind =] theorem uniformDiagonalMatrix_apply (N : ℕ) (x : Fin N → ℝ) (i j : Fin N) :
    uniformDiagonalMatrix N x i j = if i = j then (x i : ℂ) else 0 := by
  simp [uniformDiagonalMatrix_def, Matrix.diagonal_apply]

/-- Every `uniformDiagonalMatrix N x` is Hermitian. -/
theorem isHermitian_uniformDiagonalMatrix (N : ℕ) (x : Fin N → ℝ) :
    (uniformDiagonalMatrix N x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, uniformDiagonalMatrix_def, Matrix.diagonal_apply]
  split_ifs <;> simp_all

/-- **Surviving Wigner hypotheses for `uniformDiagonalMatrix`:** for every `N : ℕ`, the i.i.d.
`Uniform[-√3, √3]` diagonal matrix is Hermitian, measurable, has independent upper-triangular
entries, satisfies `IsComplexHermitianEnsemble`, lies in `L²`, is centered, has doubly stochastic
variance profile `S = I_N`, is a.s. bounded by `√3` (hence satisfies `HasSubexpTail`), and violates
`IsAsymptoticWignerMatrix` for every `N ≥ 2` solely through failure of off-diagonal variance
flatness. -/
theorem uniformDiagonalMatrix_surviving_hypotheses (N : ℕ) :
    let P : Measure (Fin N → ℝ) := uniformDiagonalMeasure N
    (∀ x, (uniformDiagonalMatrix N x).IsHermitian) ∧
    (∀ i j : Fin N, Measurable fun x ↦ uniformDiagonalMatrix N x i j) ∧
    iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      fun x ↦ uniformDiagonalMatrix N x p.val.1 p.val.2) P ∧
    IsComplexHermitianEnsemble (uniformDiagonalMatrix N) P ∧
    (∀ i j : Fin N, MemLp (fun x ↦ uniformDiagonalMatrix N x i j) 2 P) ∧
    (∀ i j : Fin N, ∫ x, uniformDiagonalMatrix N x i j ∂P = 0) ∧
    (∀ i j : Fin N, ∫ x, ‖uniformDiagonalMatrix N x i j‖ ^ 2 ∂P = if i = j then 1 else 0) ∧
    (∀ i : Fin N, ∑ j : Fin N, ∫ x, ‖uniformDiagonalMatrix N x i j‖ ^ 2 ∂P = 1) ∧
    (∀ i j : Fin N, ∀ᵐ x ∂P, ‖uniformDiagonalMatrix N x i j‖ ≤ Real.sqrt 3) ∧
    (∀ i j : Fin N, HasSubexpTail (fun x ↦ uniformDiagonalMatrix N x i j) P
      1 (Real.exp (Real.sqrt 3))) ∧
    (2 ≤ N → ∀ c₁ c₂ c₃ : ℝ,
      ¬ IsAsymptoticWignerMatrix (uniformDiagonalMatrix N) P c₁ c₂ c₃) := by
  intro P
  let μ : Measure ℝ := uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformMeasure neg_sqrt_three_lt_sqrt_three
  have hmean : ∫ t : ℝ, t ∂μ = 0 := by
    rw [integral_id_uniformMeasure neg_sqrt_three_lt_sqrt_three]; ring
  have hsq : ∫ t : ℝ, t ^ 2 ∂μ = 1 := by
    have hv := variance_id_uniformMeasure neg_sqrt_three_lt_sqrt_three.le
    rw [variance_eq_integral measurable_id.aemeasurable,
      show ∫ t : ℝ, id t ∂μ = 0 from hmean] at hv
    simp only [id_eq, sub_zero] at hv
    rw [hv, show Real.sqrt 3 - -Real.sqrt 3 = 2 * Real.sqrt 3 by ring, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hmp (i : Fin N) : MeasurePreserving (fun x : Fin N → ℝ ↦ x i) P μ :=
    measurePreserving_eval (fun _ : Fin N ↦ μ) i
  have hmeas (i j : Fin N) : Measurable fun x : Fin N → ℝ ↦ uniformDiagonalMatrix N x i j := by
    simp_rw [uniformDiagonalMatrix_apply]; split_ifs <;> fun_prop
  have hbound (i j : Fin N) : ∀ᵐ x ∂P, ‖uniformDiagonalMatrix N x i j‖ ≤ Real.sqrt 3 := by
    by_cases hij : i = j
    · subst hij
      have hcoord : ∀ᵐ x ∂P, |x i| ≤ Real.sqrt 3 :=
        (hmp i).quasiMeasurePreserving.ae
          (ae_mem_Ioc_uniformMeasure.mono fun t ht ↦ abs_le.mpr ⟨ht.1.le, ht.2⟩)
      exact hcoord.mono fun x hx ↦ by simpa [uniformDiagonalMatrix_apply] using hx
    · exact ae_of_all P fun _ ↦ by simp [uniformDiagonalMatrix_apply, hij]
  have hvar (i j : Fin N) :
      ∫ x, ‖uniformDiagonalMatrix N x i j‖ ^ 2 ∂P = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [uniformDiagonalMatrix_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        sq_abs]
      exact ((hmp i).hasLaw.integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)).trans hsq
    · simp [uniformDiagonalMatrix_apply, hij]
  refine ⟨isHermitian_uniformDiagonalMatrix N, hmeas, ?_, ?_,
    fun i j ↦ MemLp.of_bound (hmeas i j).aestronglyMeasurable (Real.sqrt 3) (hbound i j),
    fun i j ↦ ?_, hvar, fun i ↦ by simp_rw [hvar i]; simp, hbound,
    fun i j ↦ by simpa [Real.rpow_one] using hasSubexpTail_of_ae_norm_le (hbound i j) zero_lt_one,
    fun hN2 c₁ c₂ c₃ hW ↦ ?_⟩
  · have hpi : iIndepFun (fun i : Fin N ↦ fun x : Fin N → ℝ ↦ x i) P :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    let S : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Finset (Fin N) :=
      fun p ↦ if p.val.1 = p.val.2 then {p.val.1} else ∅
    have hdisj : Pairwise (Disjoint on S) := by
      rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨a, b⟩, hab⟩ hpq
      change Disjoint (S ⟨(i, j), hij⟩) (S ⟨(a, b), hab⟩); simp only [S]
      split_ifs with h1 h2
      · subst h1; subst h2; rw [Finset.disjoint_singleton]; intro hia; subst hia; exact hpq rfl
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    let φ : (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) → (S p → ℝ) → ℂ := fun p u ↦
      if h : p.val.1 = p.val.2 then (u ⟨p.val.1, by simp [S, h]⟩ : ℂ) else 0
    refine ((hpi.finsets_comp (fun i ↦ (measurable_pi_apply i).aemeasurable) S hdisj).comp
      φ (fun p ↦ by dsimp only [φ]; split_ifs <;> fun_prop)).congr fun p ↦ .of_forall fun x ↦ ?_
    rcases p with ⟨⟨i, j⟩, hij⟩; dsimp only [Function.comp_def, φ]
    simp only [uniformDiagonalMatrix_apply]; split_ifs <;> rfl
  · rw [isComplexHermitianEnsemble_def]
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    simp only [uniformDiagonalMatrix_apply, ite_eq_right hne, Complex.zero_re, Complex.zero_im]
    exact ⟨indepFun_const_left 0 (fun _ ↦ (0 : ℝ)), trivial⟩
  · by_cases hij : i = j
    · subst hij
      simp only [uniformDiagonalMatrix_apply, ↓reduceIte]
      rw [integral_complex_ofReal, (hmp i).hasLaw.integral_eq, hmean, Complex.ofReal_zero]
    · simp [uniformDiagonalMatrix_apply, hij]
  · have hW' := (isAsymptoticWignerMatrix_def (uniformDiagonalMatrix N) P c₁ c₂ c₃).mp hW
    let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hlow := hW'.2.2.2.2.2.2.2.2.2.1 i0 i1 hne
    rw [hvar i0 i1, ite_eq_right hne] at hlow
    linarith [div_pos hW'.1 (Nat.cast_pos.mpr (by omega : 0 < N))]

private lemma multiset_eigenvalues₀_uniformDiagonalMatrix (N : ℕ) (x : Fin N → ℝ) :
    Multiset.map (fun j : Fin N ↦ (isHermitian_uniformDiagonalMatrix N x).eigenvalues₀
        (j.cast (Fintype.card_fin N).symm)) Finset.univ.val =
      Multiset.map x Finset.univ.val := by
  have hroots : (uniformDiagonalMatrix N x).charpoly.roots =
      Multiset.map (fun i : Fin N ↦ (x i : ℂ)) Finset.univ.val := by
    rw [uniformDiagonalMatrix_def, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  have hperm : Multiset.ofList (List.ofFn (isHermitian_uniformDiagonalMatrix N x).eigenvalues₀) =
      Multiset.map x Finset.univ.val := by
    rw [← (isHermitian_uniformDiagonalMatrix N x).sort_roots_charpoly_eq_eigenvalues₀,
      Multiset.sort_eq, hroots, Multiset.map_map]; rfl
  rw [← hperm, show Multiset.ofList (List.ofFn
      (isHermitian_uniformDiagonalMatrix N x).eigenvalues₀) =
      Multiset.map (isHermitian_uniformDiagonalMatrix N x).eigenvalues₀ Finset.univ.val by
      rw [Fin.univ_val_map],
    ← congr_arg Finset.val (Finset.map_univ_equiv
      (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv), Finset.map_val, Multiset.map_map]; rfl

private lemma sum_eigenvalues₀_uniformDiagonalMatrix (N : ℕ) (x : Fin N → ℝ) (f : ℝ → ℝ) :
    ∑ j : Fin N, f ((isHermitian_uniformDiagonalMatrix N x).eigenvalues₀
        (j.cast (Fintype.card_fin N).symm)) = ∑ j : Fin N, f (x j) := by
  change (Multiset.map (f ∘ _) Finset.univ.val).sum = (Multiset.map (f ∘ x) Finset.univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, multiset_eigenvalues₀_uniformDiagonalMatrix]

private lemma empiricalCorrelationSum_two_uniformDiagonalMatrix (N : ℕ) (x : Fin N → ℝ)
    (E ρ : ℝ) (P : (Fin 2 → ℝ) → ℝ) :
    empiricalCorrelationSum (uniformDiagonalMatrix N x) (isHermitian_uniformDiagonalMatrix N x)
      2 E ρ P =
      ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        P ![(N : ℝ) * ρ * (x p - E), (N : ℝ) * ρ * (x q - E)] := by
  rw [empiricalCorrelationSum_two]
  have hsplit (u : Fin N → ℝ) :
      (∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        P ![(N : ℝ) * ρ * (u p - E), (N : ℝ) * ρ * (u q - E)]) =
      (∑ p : Fin N, ∑ q : Fin N, P ![(N : ℝ) * ρ * (u p - E), (N : ℝ) * ρ * (u q - E)]) -
      ∑ p : Fin N, P ![(N : ℝ) * ρ * (u p - E), (N : ℝ) * ρ * (u p - E)] := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_erase_eq_sub (Finset.mem_univ p)
  rw [hsplit, hsplit]
  refine congrArg₂ (· - ·) ?_ (sum_eigenvalues₀_uniformDiagonalMatrix N x fun a ↦
    P ![(N : ℝ) * ρ * (a - E), (N : ℝ) * ρ * (a - E)])
  exact (Finset.sum_congr rfl fun p _ ↦ sum_eigenvalues₀_uniformDiagonalMatrix N x fun a ↦
    P ![(N : ℝ) * ρ * ((isHermitian_uniformDiagonalMatrix N x).eigenvalues₀
      (p.cast (Fintype.card_fin N).symm) - E), (N : ℝ) * ρ * (a - E)]).trans
    (sum_eigenvalues₀_uniformDiagonalMatrix N x fun a ↦
      ∑ q : Fin N, P ![(N : ℝ) * ρ * (a - E), (N : ℝ) * ρ * (x q - E)])

private lemma integral_uniform_scale_eq {f : ℝ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hL : L < c * Real.sqrt 3) (hsupp : ∀ u : ℝ, L < |u| → f u = 0) :
    ∫ t, f (c * t) ∂(uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) =
      (2 * Real.sqrt 3)⁻¹ * (c⁻¹ * ∫ u : ℝ, f u) := by
  rw [integral_uniformMeasure neg_sqrt_three_lt_sqrt_three.le, smul_eq_mul,
    show Real.sqrt 3 - -Real.sqrt 3 = 2 * Real.sqrt 3 by ring,
    intervalIntegral.integral_of_le neg_sqrt_three_lt_sqrt_three.le]
  have hfull : ∫ t in Ioc (-Real.sqrt 3) (Real.sqrt 3), f (c * t) = ∫ t : ℝ, f (c * t) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hsupp _ ?_
    rw [abs_mul, abs_of_pos hc]
    have habs : Real.sqrt 3 ≤ |t| := by
      by_contra hlt; push Not at hlt; exact ht ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
    nlinarith
  rw [hfull, Measure.integral_comp_mul_left f c, abs_of_pos (inv_pos.mpr hc), smul_eq_mul]

private lemma lt_mul_pi_inv_sqrt_three {L : ℝ} {N₀ n : ℕ}
    (hN₀ : L * Real.pi / Real.sqrt 3 < (N₀ : ℝ)) (hn : N₀ ≤ n) :
    L < (((n + 1 : ℕ) : ℝ) * Real.pi⁻¹) * Real.sqrt 3 := by
  have hsq3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : L * Real.pi < ((n + 1 : ℕ) : ℝ) * Real.sqrt 3 :=
    (div_lt_iff₀ hsq3).mp (hN₀.trans_le (Nat.cast_le.mpr (hn.trans (Nat.le_succ n))))
  have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.mpr Real.pi_pos)
  rw [mul_inv_cancel_right₀ Real.pi_ne_zero] at h2; linarith

/-- **Flatness sharpness (1-point limit):** for i.i.d. `Uniform[-√3, √3]` diagonal matrices at
`E = 0`, the expected rescaled 1-point observable converges to `(π / (2 √3)) ∫ O`. -/
theorem uniformDiagonalMatrix_one_point_tendsto {O : (Fin 1 → ℝ) → ℝ}
    (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Tendsto
      (fun n : ℕ ↦ ∫ x, empiricalCorrelationSum (uniformDiagonalMatrix (n + 1) x)
        (isHermitian_uniformDiagonalMatrix (n + 1) x)
        1 0 (stdSemicircleDensity 0) O ∂(uniformDiagonalMeasure (n + 1)))
      atTop (nhds ((Real.pi / (2 * Real.sqrt 3)) * ∫ u : Fin 1 → ℝ, O u)) := by
  let f : ℝ → ℝ := fun t ↦ O fun _ ↦ t
  have hf_cont : Continuous f := hO_cont.comp (continuous_pi fun _ ↦ continuous_id)
  have hf_supp : HasCompactSupport f :=
    hO_supp.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ).symm
  obtain ⟨L, hL⟩ := hf_supp.isBounded.subset_closedBall (0 : ℝ)
  have hsupp : ∀ u : ℝ, L < |u| → f u = 0 := fun u hu ↦ by
    by_contra hne
    linarith [show |u| ≤ L by simpa [Real.norm_eq_abs] using hL (subset_tsupport f hne)]
  have hI_eq : ∫ u : Fin 1 → ℝ, O u = ∫ t : ℝ, f t :=
    ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' (g := O)).symm
  have hsq3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have := isProbabilityMeasure_uniformMeasure neg_sqrt_three_lt_sqrt_three
  obtain ⟨M, hM⟩ := hf_cont.bounded_above_of_compact_support hf_supp
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L * Real.pi / Real.sqrt 3)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  symm; set c : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi⁻¹
  have hsum_eq : (fun x : Fin (n + 1) → ℝ ↦
      empiricalCorrelationSum (uniformDiagonalMatrix (n + 1) x)
        (isHermitian_uniformDiagonalMatrix (n + 1) x)
        1 0 (stdSemicircleDensity 0) O) =
      fun x ↦ ∑ j : Fin (n + 1), f (c * x j) := funext fun x ↦ by
    rw [empiricalCorrelationSum_one, stdSemicircleDensity_zero]; simp_rw [sub_zero]
    exact sum_eigenvalues₀_uniformDiagonalMatrix (n + 1) x (fun t ↦ f (c * t))
  have hint (j : Fin (n + 1)) :
      Integrable (fun x : Fin (n + 1) → ℝ ↦ f (c * x j)) (uniformDiagonalMeasure (n + 1)) :=
    Integrable.of_bound
      ((hf_cont.comp (continuous_const.mul (continuous_apply j))).measurable.aestronglyMeasurable) M
      (ae_of_all _ fun x ↦ hM (c * x j))
  rw [hsum_eq, integral_finsetSum Finset.univ fun j _ ↦ hint j]
  have hterm (j : Fin (n + 1)) :
      ∫ x : Fin (n + 1) → ℝ, f (c * x j) ∂(uniformDiagonalMeasure (n + 1)) =
        (2 * Real.sqrt 3)⁻¹ * (c⁻¹ * ∫ t : ℝ, f t) :=
    ((measurePreserving_eval (fun _ : Fin (n + 1) ↦
        uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) j).hasLaw.integral_comp
      (f := fun t ↦ f (c * t))
      (hf_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).trans
      (integral_uniform_scale_eq (by positivity) (lt_mul_pi_inv_sqrt_three hN₀ hn) hsupp)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hI_eq, c]
  field_simp [Real.pi_ne_zero, hsq3.ne']

/-- **Flatness sharpness (2-point limit):** for i.i.d. `Uniform[-√3, √3]` diagonal matrices at
`E = 0`, the expected rescaled 2-point observable converges to `(π² / 12) ∫ P`. -/
theorem uniformDiagonalMatrix_two_point_tendsto {P : (Fin 2 → ℝ) → ℝ}
    (hP_cont : Continuous P) (hP_supp : HasCompactSupport P) :
    Tendsto
      (fun n : ℕ ↦ ∫ x, empiricalCorrelationSum (uniformDiagonalMatrix (n + 1) x)
        (isHermitian_uniformDiagonalMatrix (n + 1) x)
        2 0 (stdSemicircleDensity 0) P ∂(uniformDiagonalMeasure (n + 1)))
      atTop (nhds ((Real.pi ^ 2 / 12) * ∫ u : Fin 2 → ℝ, P u)) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ P ![p.1, p.2]
  have hg_cont : Continuous g := hP_cont.comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  have hg_supp : HasCompactSupport g := by
    let e : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ := Homeomorph.finTwoArrow
    rw [show g = P ∘ e.symm by ext ⟨a, b⟩; dsimp [g, e]; congr 1]
    exact hP_supp.comp_homeomorph e.symm
  obtain ⟨L, hL⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hsupp_g : ∀ a b : ℝ, L < |a| ∨ L < |b| → g (a, b) = 0 := fun a b hab ↦ by
    by_contra hne
    have hmem := hL (subset_tsupport g hne)
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      at hmem
    rcases hab with ha | hb <;> linarith
  have hI_eq : ∫ u : Fin 2 → ℝ, P u = ∫ p : ℝ × ℝ, g p := by
    rw [← show (fun p : ℝ × ℝ ↦ P ((MeasurableEquiv.finTwoArrow).symm p)) = g by
      ext ⟨a, b⟩; dsimp [g]; congr 1]
    exact ((volume_preserving_finTwoArrow ℝ).symm.integral_comp' (g := P)).symm
  have hsq3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have := isProbabilityMeasure_uniformMeasure neg_sqrt_three_lt_sqrt_three
  have hlim_ratio : Tendsto (fun n : ℕ ↦
      ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((Real.pi ^ 2 / 12) * ∫ u : Fin 2 → ℝ, P u))
      atTop (nhds ((Real.pi ^ 2 / 12) * ∫ u : Fin 2 → ℝ, P u)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))).congr
        fun n : ℕ ↦ by push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
    simpa only [one_mul] using h1.mul_const _
  refine hlim_ratio.congr' ?_
  obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L * Real.pi / Real.sqrt 3)
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  symm; set c : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi⁻¹
  have hL_le : L < c * Real.sqrt 3 := lt_mul_pi_inv_sqrt_three hN₀ hn
  have hsum_eq : (fun x : Fin (n + 1) → ℝ ↦
      empiricalCorrelationSum (uniformDiagonalMatrix (n + 1) x)
        (isHermitian_uniformDiagonalMatrix (n + 1) x)
        2 0 (stdSemicircleDensity 0) P) =
      fun x ↦ ∑ p : Fin (n + 1), ∑ q ∈ Finset.univ.erase p, g (c * x p, c * x q) :=
    funext fun x ↦ by
      rw [empiricalCorrelationSum_two_uniformDiagonalMatrix, stdSemicircleDensity_zero]
      simp_rw [sub_zero]; rfl
  have hint_pair (p q : Fin (n + 1)) :
      Integrable (fun x : Fin (n + 1) → ℝ ↦ g (c * x p, c * x q))
        (uniformDiagonalMeasure (n + 1)) :=
    Integrable.of_bound
      ((hg_cont.comp ((continuous_const.mul (continuous_apply p)).prodMk
        (continuous_const.mul (continuous_apply q)))).measurable.aestronglyMeasurable)
      M (ae_of_all _ fun x ↦ hM (c * x p, c * x q))
  rw [hsum_eq, integral_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦ hint_pair p q]
  have hpair (p q : Fin (n + 1)) (hpq : p ≠ q) :
      ∫ x : Fin (n + 1) → ℝ, g (c * x p, c * x q) ∂(uniformDiagonalMeasure (n + 1)) =
        (12 : ℝ)⁻¹ * (c⁻¹ * c⁻¹ * ∫ z : ℝ × ℝ, g z) := by
    let μ := uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)
    have hlaw_pq : HasLaw (fun x : Fin (n + 1) → ℝ ↦ (x p, x q)) (μ.prod μ)
        (uniformDiagonalMeasure (n + 1)) :=
      ⟨by fun_prop, by
        rw [uniformDiagonalMeasure_def,
          (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply p).aemeasurable
            (measurable_pi_apply q).aemeasurable).mp
            ((iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).indepFun hpq),
          (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) p).map_eq,
          (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) q).map_eq]⟩
    have hcont_c : Continuous (fun z : ℝ × ℝ ↦ g (c * z.1, c * z.2)) :=
      hg_cont.comp ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd))
    rw [show ∫ x : Fin (n + 1) → ℝ, g (c * x p, c * x q) ∂(uniformDiagonalMeasure (n + 1)) =
          ∫ z : ℝ × ℝ, g (c * z.1, c * z.2) ∂(μ.prod μ) from
        hlaw_pq.integral_comp (f := fun z : ℝ × ℝ ↦ g (c * z.1, c * z.2))
          hcont_c.aestronglyMeasurable,
      MeasureTheory.integral_prod (fun z : ℝ × ℝ ↦ g (c * z.1, c * z.2))
        (Integrable.of_bound hcont_c.measurable.aestronglyMeasurable M
          (ae_of_all _ fun z ↦ hM (c * z.1, c * z.2)))]
    simp_rw [show ∀ a : ℝ, ∫ b, g (c * a, c * b) ∂μ =
        (2 * Real.sqrt 3)⁻¹ * (c⁻¹ * ∫ y : ℝ, g (c * a, y)) from fun a ↦
        integral_uniform_scale_eq (by positivity) hL_le fun y hy ↦ hsupp_g (c * a) y (Or.inr hy),
      integral_const_mul]
    rw [integral_uniform_scale_eq (f := fun x ↦ ∫ y : ℝ, g (x, y)) (by positivity) hL_le
        (fun x hx ↦ integral_eq_zero_of_ae (ae_of_all _ fun y ↦ hsupp_g x y (Or.inl hx))),
      ← MeasureTheory.integral_prod g (hg_cont.integrable_of_hasCompactSupport hg_supp),
      ← Measure.volume_eq_prod]
    field_simp [hsq3.ne']; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  rw [Finset.sum_congr rfl fun p _ ↦ (integral_finsetSum _ fun q _ ↦ hint_pair p q).trans
        (Finset.sum_congr rfl fun q hq ↦ hpair p q (Finset.ne_of_mem_erase hq).symm)]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, hI_eq, c]
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n), Real.pi_ne_zero]

/-- **Refutation of bulk sine-kernel universality without variance flatness.** -/
theorem uniform_diagonal_bulk_universality_failure :
    ∃ O : (Fin 1 → ℝ) → ℝ, Continuous O ∧ HasCompactSupport O ∧
      ¬ Tendsto
        (fun n : ℕ ↦ ∫ x, empiricalCorrelationSum (uniformDiagonalMatrix (n + 1) x)
          (isHermitian_uniformDiagonalMatrix (n + 1) x)
          1 0 (stdSemicircleDensity 0) O ∂(uniformDiagonalMeasure (n + 1)))
        atTop (nhds (∫ u : Fin 1 → ℝ, O u * sineKernelCorrelation 1 u)) := by
  let f : ℝ → ℝ := fun t ↦ max 0 (1 - |t|)
  have hf_cont : Continuous f := continuous_const.max (continuous_const.sub continuous_abs)
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun t ht ↦ by
        have hlt : |t| < 1 := by
          by_contra hle; push Not at hle; exact ht (max_eq_left (by linarith))
        exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
  let O : (Fin 1 → ℝ) → ℝ := f ∘ Homeomorph.funUnique (Fin 1) ℝ
  have hO_cont : Continuous O := hf_cont.comp (Homeomorph.funUnique (Fin 1) ℝ).continuous
  have hO_supp : HasCompactSupport O := hf_supp.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  refine ⟨O, hO_cont, hO_supp, fun htend ↦ ?_⟩
  simp only [sineKernelCorrelation_one, mul_one] at htend
  have heq := tendsto_nhds_unique (uniformDiagonalMatrix_one_point_tendsto hO_cont hO_supp) htend
  have hint : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hI_pos : 0 < ∫ u : Fin 1 → ℝ, O u := by
    rw [show ∫ u : Fin 1 → ℝ, O u = ∫ t : ℝ, f t from
      ((volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' (g := O)).symm]
    refine lt_of_lt_of_le (by simp; norm_num : (0 : ℝ) < ∫ _ in Ioo (-1 / 2 : ℝ) (1 / 2), (1 / 2))
      ((setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Ioo
        fun t ht ↦ le_trans (by linarith [abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩])
          (le_max_right 0 (1 - |t|))).trans
        (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ le_max_left _ _)))
  have hratio_lt : Real.pi / (2 * Real.sqrt 3) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  nlinarith

/-- Outside the open semicircle bulk `(-2, 2)`, the standard semicircle density vanishes. -/
theorem stdSemicircleDensity_eq_zero_of_notMem_Ioo {E : ℝ} (hE : E ∉ Ioo (-2 : ℝ) 2) :
    stdSemicircleDensity E = 0 := by
  rw [stdSemicircleDensity_def, Real.sqrt_eq_zero_of_nonpos (by
    by_contra hgt; push Not at hgt; exact hE ⟨by nlinarith, by nlinarith⟩), mul_zero]

/-- **Sharpness of the bulk-interior condition `E ∈ (-2, 2)`:** at any `E ∉ (-2, 2)`, for any
sequence of Hermitian random matrices, any `k ≥ 1`, and any `O` with `O 0 > 0`, the expected
empirical correlation sum diverges to `+∞` and fails to converge to the sine-kernel integral. -/
theorem boundary_energy_bulk_scaling_failure
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ N ω, (H N ω).IsHermitian)
    {E : ℝ} (hE : E ∉ Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k)
    {O : (Fin k → ℝ) → ℝ} (hO0 : 0 < O 0) :
    Tendsto
      (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) ω)
        k E (stdSemicircleDensity E) O ∂(P (n + 1)))
      atTop atTop ∧
    ¬ Tendsto
      (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) ω)
        k E (stdSemicircleDensity E) O ∂(P (n + 1)))
      atTop (nhds (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x)) := by
  have hdiv : Tendsto
      (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) ω)
        k E (stdSemicircleDensity E) O ∂(P (n + 1)))
      atTop atTop := by
    refine (Filter.Tendsto.atTop_mul_const hO0 <|
      tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ (n : ℝ))
        (f₂ := fun n : ℕ ↦ ((Nat.descFactorial (n + 1) k : ℕ) : ℝ)) ?_
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
          simp only [stdSemicircleDensity_eq_zero_of_notMem_Ioo hE,
            empiricalCorrelationSum_zero_scale, integral_const, probReal_univ, one_smul,
            Fintype.card_embedding_eq, Fintype.card_fin]
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact_mod_cast (by
      rw [Nat.succ_descFactorial_succ]
      exact (Nat.le_succ n).trans
        (Nat.le_mul_of_pos_right _ (Nat.descFactorial_pos.mpr (by omega))) :
      n ≤ Nat.descFactorial (n + 1) (m + 1))
  exact ⟨hdiv, fun hconv ↦ not_tendsto_nhds_of_tendsto_atTop hdiv _ hconv⟩

end SharpnessCounterexamples

end ProbabilityTheory
