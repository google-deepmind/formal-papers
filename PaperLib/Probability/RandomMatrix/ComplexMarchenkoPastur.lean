module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Probability.RandomMatrix.SpectralPerturbation
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Sequences
import PaperLib.Probability.Distributions.MonotonePushforward
import PaperLib.Probability.RandomMatrix.ComplexGaussianConcentration
import PaperLib.Probability.RandomMatrix.ComplexGaussianSeries
import PaperLib.Probability.RandomMatrix.QuadraticForm
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.RankBound
import TauCeti.Analysis.Matrix.Resolvent.RankOne
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Complex Marchenko–Pastur Law, Scaled Laws, and Complex Gaussian Operator Bounds

Standardized complex fourth-moment ensembles (`IsStandardizedComplexFourthMomentMatrix`),
variance-scaled Marchenko–Pastur densities and measures (`scaledMarchenkoPasturDensity`,
`scaledMarchenkoPasturMeasure`), weak convergence in probability of the empirical spectral
distribution of complex sample covariance matrices `n⁻¹ Z Zᴴ` to the Marchenko–Pastur law
without Borel–Cantelli summability (`tendstoSpectralDistributionInProb_complexSampleCovariance`,
`tendstoSpectralDistributionInProb_complexSampleCovariance_of_var`), and non-asymptotic
expectation, sub-Gaussian tail, and normalized vanishing bounds for the `ℓ₂` operator norm of
complex Ginibre matrices (`TauCeti.Probability.ginibreComplex`).

## References

* Ruge Lin, *Entanglement Trajectory and its Boundary*, arXiv:2303.13587 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti
open TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Standardized Complex Sample Matrix Predicate -/

section StandardizedComplexMatrix

/-- A random `p × n` complex matrix `Z` is a standardized complex fourth-moment matrix with
bound `M₄` under `P` if its entries are mutually independent, belong to `L⁴(P)`, have mean `0`,
second moment `𝔼[‖Z i j‖²] = 1`, and fourth moment `𝔼[‖Z i j‖⁴] ≤ M₄`. -/
def IsStandardizedComplexFourthMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (Z : Ω → Matrix (Fin p) (Fin n) ℂ) (P : Measure Ω) (M₄ : ℝ) : Prop :=
  iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P ∧
    (∀ i j, MemLp (fun ω ↦ Z ω i j) 4 P) ∧ (∀ i j, ∫ ω, Z ω i j ∂P = 0) ∧
    (∀ i j, ∫ ω, ‖Z ω i j‖ ^ 2 ∂P = 1) ∧ (∀ i j, ∫ ω, ‖Z ω i j‖ ^ 4 ∂P ≤ M₄)

/-- Definitional unfolding of `IsStandardizedComplexFourthMomentMatrix`. -/
theorem isStandardizedComplexFourthMomentMatrix_def {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (Z : Ω → Matrix (Fin p) (Fin n) ℂ) (P : Measure Ω) (M₄ : ℝ) :
    IsStandardizedComplexFourthMomentMatrix Z P M₄ =
      (iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P ∧
        (∀ i j, MemLp (fun ω ↦ Z ω i j) 4 P) ∧ (∀ i j, ∫ ω, Z ω i j ∂P = 0) ∧
        (∀ i j, ∫ ω, ‖Z ω i j‖ ^ 2 ∂P = 1) ∧ (∀ i j, ∫ ω, ‖Z ω i j‖ ^ 4 ∂P ≤ M₄)) := by rfl

/-- Characterization of `IsStandardizedComplexFourthMomentMatrix`. -/
@[simp, grind =]
theorem isStandardizedComplexFourthMomentMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
    (Z : Ω → Matrix (Fin p) (Fin n) ℂ) (P : Measure Ω) (M₄ : ℝ) :
    IsStandardizedComplexFourthMomentMatrix Z P M₄ ↔
      iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P ∧
        (∀ i j, MemLp (fun ω ↦ Z ω i j) 4 P) ∧ (∀ i j, ∫ ω, Z ω i j ∂P = 0) ∧
        (∀ i j, ∫ ω, ‖Z ω i j‖ ^ 2 ∂P = 1) ∧ (∀ i j, ∫ ω, ‖Z ω i j‖ ^ 4 ∂P ≤ M₄) := by rfl

section Projections

variable {Ω : Type*} [MeasurableSpace Ω] {p n : ℕ}
  {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {P : Measure Ω} {M₄ : ℝ}

/-- The entries of a standardized complex fourth-moment matrix are mutually independent. -/
theorem IsStandardizedComplexFourthMomentMatrix.iIndepFun
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) :
    iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ Z ω ij.1 ij.2) P := hZ.1

/-- Each entry of a standardized complex fourth-moment matrix belongs to `L⁴(P)`. -/
theorem IsStandardizedComplexFourthMomentMatrix.memLp_four_entry
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    MemLp (fun ω ↦ Z ω i j) 4 P := hZ.2.1 i j

/-- Each entry of a standardized complex fourth-moment matrix has mean zero. -/
theorem IsStandardizedComplexFourthMomentMatrix.integral_entry
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    ∫ ω, Z ω i j ∂P = 0 := hZ.2.2.1 i j

/-- Each entry of a standardized complex fourth-moment matrix has second moment `1`. -/
theorem IsStandardizedComplexFourthMomentMatrix.integral_norm_sq_entry
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    ∫ ω, ‖Z ω i j‖ ^ 2 ∂P = 1 := hZ.2.2.2.1 i j

/-- Each entry of a standardized complex fourth-moment matrix has fourth moment at most `M₄`. -/
theorem IsStandardizedComplexFourthMomentMatrix.integral_norm_pow_four_entry_le
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    ∫ ω, ‖Z ω i j‖ ^ 4 ∂P ≤ M₄ := hZ.2.2.2.2 i j

/-- Monotonicity of `IsStandardizedComplexFourthMomentMatrix` in the fourth-moment bound `M₄`. -/
theorem IsStandardizedComplexFourthMomentMatrix.mono {M₄' : ℝ}
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (hle : M₄ ≤ M₄') :
    IsStandardizedComplexFourthMomentMatrix Z P M₄' :=
  ⟨hZ.iIndepFun, hZ.memLp_four_entry, hZ.integral_entry, hZ.integral_norm_sq_entry,
    fun i j ↦ (hZ.integral_norm_pow_four_entry_le i j).trans hle⟩

/-- Each entry of a standardized complex fourth-moment matrix is a.e.-measurable. -/
theorem IsStandardizedComplexFourthMomentMatrix.aemeasurable_entry
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (i : Fin p) (j : Fin n) :
    AEMeasurable (fun ω ↦ Z ω i j) P :=
  (hZ.memLp_four_entry i j).aestronglyMeasurable.aemeasurable

/-- A standardized complex fourth-moment matrix is a.e.-measurable. -/
theorem IsStandardizedComplexFourthMomentMatrix.aemeasurable
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) : AEMeasurable Z P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hZ.aemeasurable_entry i j

end Projections

private lemma integral_norm_sq_comp_ginibreComplex (p n : ℕ) (i : Fin p) (j : Fin n)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ X : Matrix (Fin p) (Fin n) ℂ, f (‖X i j‖ ^ 2) ∂(ginibreComplex p n) =
      ∫ x : ℝ, f x ∂(expMeasure 1) := by
  have hm : Measurable (fun X : Matrix (Fin p) (Fin n) ℂ ↦ ‖X i j‖ ^ 2) :=
    (continuous_norm.measurable.comp Matrix.measurable_apply).pow_const 2
  have hmap : (ginibreComplex p n).map
      (fun X : Matrix (Fin p) (Fin n) ℂ ↦ ‖X i j‖ ^ 2) = expMeasure 1 := by
    rw [show (fun X : Matrix (Fin p) (Fin n) ℂ ↦ ‖X i j‖ ^ 2) =
        (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ fun X : Matrix (Fin p) (Fin n) ℂ ↦ X i j from rfl,
      ← Measure.map_map (continuous_norm.measurable.pow_const 2) Matrix.measurable_apply,
      map_apply_ginibreComplex p n i j, map_norm_sq_properComplexGaussianScalar]
  rw [← hmap, integral_map hm.aemeasurable hf.aestronglyMeasurable]

private lemma integral_norm_pow_four_entry_ginibreComplex (p n : ℕ) (i : Fin p) (j : Fin n) :
    ∫ X : Matrix (Fin p) (Fin n) ℂ, ‖X i j‖ ^ 4 ∂(ginibreComplex p n) = 2 := by
  rw [show (fun X : Matrix (Fin p) (Fin n) ℂ ↦ ‖X i j‖ ^ 4) =
      fun X ↦ (‖X i j‖ ^ 2) ^ 2 by funext; ring,
    integral_norm_sq_comp_ginibreComplex p n i j (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2), TauCeti.Probability.integral_sq_expMeasure one_pos]; norm_num

/-- The complex Ginibre law `ginibreComplex p n` satisfies
`IsStandardizedComplexFourthMomentMatrix` with fourth-moment bound `M₄ = 2`. -/
theorem ginibreComplex_isStandardizedComplexFourthMomentMatrix (p n : ℕ) :
    IsStandardizedComplexFourthMomentMatrix
      (fun X : Matrix (Fin p) (Fin n) ℂ ↦ X) (ginibreComplex p n) 2 := by
  refine ⟨iIndepFun_apply_ginibreComplex p n, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i j ↦ (integral_norm_pow_four_entry_ginibreComplex p n i j).le⟩
  · have h := memLp_id_properComplexGaussianScalar 4 (by simp)
    rw [← map_apply_ginibreComplex p n i j] at h
    exact (memLp_map_measure_iff h.aestronglyMeasurable
      Matrix.measurable_apply.aemeasurable).mp h
  · simpa using (integral_map Matrix.measurable_apply.aemeasurable
      (f := id) aestronglyMeasurable_id).symm.trans
      (by rw [map_apply_ginibreComplex p n i j]; exact integral_id_properComplexGaussianScalar)
  · exact (integral_norm_sq_comp_ginibreComplex p n i j (f := fun x : ℝ ↦ x)
      measurable_id).trans (by rw [TauCeti.Probability.integral_id_expMeasure one_pos, inv_one])

end StandardizedComplexMatrix

/-! ### 2. Scaled Marchenko–Pastur Measure (`σSq * ·`) -/

section ScaledMarchenkoPastur

/-- Density of the `σSq`-scaled Marchenko–Pastur bulk component on
`(σSq * a_-(c), σSq * a_+(c))`, vanishing outside. Automatically vanishes unless `0 < c` and
`0 < σSq`. -/
noncomputable def scaledMarchenkoPasturDensity (c σSq x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (σSq * marchenkoPasturLowerEdge c) (σSq * marchenkoPasturUpperEdge c) then
    Real.sqrt ((σSq * marchenkoPasturUpperEdge c - x) * (x - σSq * marchenkoPasturLowerEdge c)) /
      (2 * Real.pi * σSq * c * x)
  else 0

/-- Definitional formula for `scaledMarchenkoPasturDensity`. -/
theorem scaledMarchenkoPasturDensity_def (c σSq x : ℝ) :
    scaledMarchenkoPasturDensity c σSq x =
      if x ∈ Set.Ioo (σSq * marchenkoPasturLowerEdge c) (σSq * marchenkoPasturUpperEdge c) then
        Real.sqrt
            ((σSq * marchenkoPasturUpperEdge c - x) * (x - σSq * marchenkoPasturLowerEdge c)) /
          (2 * Real.pi * σSq * c * x)
      else 0 := by rfl

/-- Outside `(σSq * a_-(c), σSq * a_+(c))`, `scaledMarchenkoPasturDensity` vanishes. -/
theorem scaledMarchenkoPasturDensity_of_notMem_Ioo {c σSq x : ℝ}
    (hx : x ∉ Set.Ioo (σSq * marchenkoPasturLowerEdge c) (σSq * marchenkoPasturUpperEdge c)) :
    scaledMarchenkoPasturDensity c σSq x = 0 := by
  rw [scaledMarchenkoPasturDensity_def, ite_eq_right_iff]; exact fun h ↦ absurd h hx

/-- On `(σSq * a_-(c), σSq * a_+(c))`, `scaledMarchenkoPasturDensity` equals the radical
quotient. -/
theorem scaledMarchenkoPasturDensity_of_mem_Ioo {c σSq x : ℝ}
    (hx : x ∈ Set.Ioo (σSq * marchenkoPasturLowerEdge c) (σSq * marchenkoPasturUpperEdge c)) :
    scaledMarchenkoPasturDensity c σSq x =
      Real.sqrt
          ((σSq * marchenkoPasturUpperEdge c - x) * (x - σSq * marchenkoPasturLowerEdge c)) /
        (2 * Real.pi * σSq * c * x) := by
  rw [scaledMarchenkoPasturDensity_def, ite_eq_left_iff]; exact fun h ↦ absurd hx h

private lemma pos_of_mem_scaled_Ioo {c σSq x : ℝ}
    (hx : x ∈ Set.Ioo (σSq * marchenkoPasturLowerEdge c) (σSq * marchenkoPasturUpperEdge c)) :
    0 < c ∧ 0 < σSq ∧ 0 < x := by
  have hsub : marchenkoPasturUpperEdge c - marchenkoPasturLowerEdge c = 4 * Real.sqrt c := by
    rw [marchenkoPasturUpperEdge_def, marchenkoPasturLowerEdge_def]; ring
  have hdiff : 0 < σSq * (4 * Real.sqrt c) := by rw [← hsub]; linarith [hx.1.trans hx.2]
  have hσ : 0 < σSq := not_le.mp fun hle ↦
    not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hle (by positivity)) hdiff
  exact ⟨Real.sqrt_pos.mp (by nlinarith), hσ,
    (mul_nonneg hσ.le (marchenkoPasturLowerEdge_nonneg c)).trans_lt hx.1⟩

/-- The scaled Marchenko–Pastur bulk density is nonnegative everywhere. -/
theorem scaledMarchenkoPasturDensity_nonneg (c σSq x : ℝ) :
    0 ≤ scaledMarchenkoPasturDensity c σSq x := by
  rw [scaledMarchenkoPasturDensity_def]; split_ifs with h
  · obtain ⟨hc, hσ, hx⟩ := pos_of_mem_scaled_Ioo h; positivity
  · exact le_rfl

private lemma scaledMarchenkoPasturDensity_eq_inv_mul {c σSq : ℝ} (hc : 0 < c) (hσ : 0 < σSq)
    (x : ℝ) :
    scaledMarchenkoPasturDensity c σSq x = σSq⁻¹ * marchenkoPasturDensity c (x / σSq) := by
  by_cases hx : x ∈ Set.Ioo (σSq * marchenkoPasturLowerEdge c) (σSq * marchenkoPasturUpperEdge c)
  · have hx_div : x / σSq ∈ Set.Ioo (marchenkoPasturLowerEdge c) (marchenkoPasturUpperEdge c) :=
      ⟨(lt_div_iff₀ hσ).mpr (by linarith [hx.1]), (div_lt_iff₀ hσ).mpr (by linarith [hx.2])⟩
    rw [scaledMarchenkoPasturDensity_of_mem_Ioo hx, marchenkoPasturDensity_of_mem_Ioo hc hx_div,
      show (σSq * marchenkoPasturUpperEdge c - x) * (x - σSq * marchenkoPasturLowerEdge c) =
        σSq ^ 2 * ((x / σSq - marchenkoPasturLowerEdge c) *
          (marchenkoPasturUpperEdge c - x / σSq)) by field_simp [hσ.ne'],
      Real.sqrt_mul (sq_nonneg σSq), Real.sqrt_sq hσ.le]
    field_simp [hσ.ne', hc.ne', Real.pi_ne_zero, (pos_of_mem_scaled_Ioo hx).2.2.ne']
  · have hx_div : x / σSq ∉ Set.Ioo (marchenkoPasturLowerEdge c) (marchenkoPasturUpperEdge c) :=
      fun hm ↦ hx ⟨by linarith [(lt_div_iff₀ hσ).mp hm.1], by linarith [(div_lt_iff₀ hσ).mp hm.2]⟩
    rw [scaledMarchenkoPasturDensity_of_notMem_Ioo hx,
      marchenkoPasturDensity_of_notMem_Ioo hx_div, mul_zero]

/-- `scaledMarchenkoPasturDensity c σSq` is Borel-measurable for all `c, σSq : ℝ`. -/
@[fun_prop]
theorem measurable_scaledMarchenkoPasturDensity (c σSq : ℝ) :
    Measurable (scaledMarchenkoPasturDensity c σSq) := by
  by_cases h : 0 < c ∧ 0 < σSq
  · rw [funext (scaledMarchenkoPasturDensity_eq_inv_mul h.1 h.2)]
    exact measurable_const.mul
      ((measurable_marchenkoPasturDensity c).comp (measurable_id.div_const σSq))
  · rw [show scaledMarchenkoPasturDensity c σSq = fun _ ↦ 0 from funext fun x ↦ by
      rw [scaledMarchenkoPasturDensity_def, ite_eq_right_iff]
      exact fun hx ↦ absurd ⟨(pos_of_mem_scaled_Ioo hx).1, (pos_of_mem_scaled_Ioo hx).2.1⟩ h]
    exact measurable_const

/-- The `σSq`-scaled Marchenko–Pastur measure `(marchenkoPasturMeasure c).map (σSq * ·)`. -/
noncomputable def scaledMarchenkoPasturMeasure (c σSq : ℝ) : Measure ℝ :=
  (marchenkoPasturMeasure c).map (fun x : ℝ ↦ σSq * x)

/-- Definitional unfolding of `scaledMarchenkoPasturMeasure`. -/
theorem scaledMarchenkoPasturMeasure_def (c σSq : ℝ) :
    scaledMarchenkoPasturMeasure c σSq =
      (marchenkoPasturMeasure c).map (fun x : ℝ ↦ σSq * x) := by rfl

/-- At `σSq = 1`, `scaledMarchenkoPasturMeasure c 1` equals `marchenkoPasturMeasure c`. -/
@[simp]
theorem scaledMarchenkoPasturMeasure_one_right (c : ℝ) :
    scaledMarchenkoPasturMeasure c 1 = marchenkoPasturMeasure c := by
  rw [scaledMarchenkoPasturMeasure_def, show (fun x : ℝ ↦ (1 : ℝ) * x) = id by funext x; simp,
    Measure.map_id]

/-- At `σSq = 0` with `0 ≤ c`, `scaledMarchenkoPasturMeasure c 0` is `Measure.dirac 0`. -/
theorem scaledMarchenkoPasturMeasure_zero_right {c : ℝ} (hc : 0 ≤ c) :
    scaledMarchenkoPasturMeasure c 0 = Measure.dirac 0 := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hc
  rw [scaledMarchenkoPasturMeasure_def]; simp [zero_mul]

/-- For `0 ≤ c` and any `σSq : ℝ`, `scaledMarchenkoPasturMeasure c σSq` is a probability
measure. -/
theorem isProbabilityMeasure_scaledMarchenkoPasturMeasure {c : ℝ} (hc : 0 ≤ c) (σSq : ℝ) :
    IsProbabilityMeasure (scaledMarchenkoPasturMeasure c σSq) := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hc
  rw [scaledMarchenkoPasturMeasure_def]
  exact ⟨by rw [Measure.map_apply (measurable_const_mul σSq) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Integration against `scaledMarchenkoPasturMeasure c σSq` reduces to `marchenkoPasturMeasure c`
via scaling `x ↦ σSq * x`. -/
theorem integral_scaledMarchenkoPasturMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c σSq : ℝ) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (scaledMarchenkoPasturMeasure c σSq)) :
    ∫ x, f x ∂scaledMarchenkoPasturMeasure c σSq =
      ∫ x, f (σSq * x) ∂marchenkoPasturMeasure c :=
  integral_map (measurable_const_mul σSq).aemeasurable hf

/-- For `0 < c` and `0 < σSq`, `scaledMarchenkoPasturMeasure c σSq` decomposes into an origin
point mass `max 0 (1 - c⁻¹)` and the Lebesgue density `scaledMarchenkoPasturDensity c σSq`. -/
theorem scaledMarchenkoPasturMeasure_eq_add_withDensity {c σSq : ℝ} (hc : 0 < c) (hσ : 0 < σSq) :
    scaledMarchenkoPasturMeasure c σSq =
      ENNReal.ofReal (max 0 (1 - c⁻¹)) • Measure.dirac 0 +
        volume.withDensity (fun x ↦ ENNReal.ofReal (scaledMarchenkoPasturDensity c σSq x)) := by
  have hm : Measurable (fun x : ℝ ↦ σSq * x) := measurable_const_mul σSq
  rw [scaledMarchenkoPasturMeasure_def, marchenkoPasturMeasure_of_pos hc,
    Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, mul_zero]
  congr 1
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ σSq hσ.ne').toMeasurableEquiv
  rw [show (fun x : ℝ ↦ σSq * x) = e from rfl, MeasurableEquiv.map_withDensity,
    Homeomorph.toMeasurableEquiv_coe,
    show (⇑(Homeomorph.mulLeft₀ σSq hσ.ne') : ℝ → ℝ) = (σSq * ·) from rfl,
    Real.map_volume_mul_left hσ.ne', abs_of_pos (inv_pos.mpr hσ), withDensity_smul_measure,
    ← withDensity_smul _ (by fun_prop)]
  congr 1; funext y
  have he_symm : e.symm y = y / σSq := by
    simp [e, Homeomorph.mulLeft₀_symm_apply, div_eq_inv_mul]
  simp only [Pi.smul_apply, smul_eq_mul, he_symm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le),
    ← scaledMarchenkoPasturDensity_eq_inv_mul hc hσ]

/-- For `0 < c` and `0 ≤ σSq`, `scaledMarchenkoPasturMeasure c σSq` agrees with the generalized
Marchenko–Pastur measure at the point mass `Measure.dirac σSq`. -/
theorem scaledMarchenkoPasturMeasure_eq_generalizedMarchenkoPasturMeasure {c σSq : ℝ}
    (hc : 0 < c) (hσ : 0 ≤ σSq) :
    scaledMarchenkoPasturMeasure c σSq =
      generalizedMarchenkoPasturMeasure c (Measure.dirac σSq) :=
  (generalizedMarchenkoPasturMeasure_dirac hc hσ).symm

end ScaledMarchenkoPastur

/-! ### 3. Isotropic Complex Marchenko–Pastur Law (Convergence in Probability) -/

section ComplexMarchenkoPasturLaw

private def sampleCovCols {p n : ℕ} (cols : Fin n → Fin p → ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  ∑ j : Fin n, ((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols j) (star (cols j))

private def sampleCovColsErase {p n : ℕ} (cols : Fin n → Fin p → ℂ) (j : Fin n) :
    Matrix (Fin p) (Fin p) ℂ :=
  ∑ l ∈ Finset.univ.erase j, ((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols l) (star (cols l))

private lemma sampleCovariance_eq_sampleCovCols {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℂ) :
    Matrix.sampleCovariance Z = sampleCovCols (fun j i ↦ Z i j) := by
  ext a b
  rw [Matrix.sampleCovariance_apply, Fintype.card_fin, one_div, sampleCovCols, Matrix.sum_apply,
    Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.vecMulVec_apply, Pi.star_apply]

private lemma posSemidef_sum_inv_vecMulVec {p n : ℕ} (s : Finset (Fin n))
    (cols : Fin n → Fin p → ℂ) :
    (∑ j ∈ s, ((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols j) (star (cols j))).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine Matrix.PosSemidef.add ?_ ih
    rw [show ((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols a) (star (cols a)) =
        (n : ℝ)⁻¹ • vecMulVec (cols a) (star (cols a)) by ext i j; simp [Complex.real_smul]]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma posSemidef_sampleCovCols {p n : ℕ} (cols : Fin n → Fin p → ℂ) :
    (sampleCovCols cols).PosSemidef := posSemidef_sum_inv_vecMulVec Finset.univ cols

private lemma posSemidef_sampleCovColsErase {p n : ℕ} (cols : Fin n → Fin p → ℂ) (j : Fin n) :
    (sampleCovColsErase cols j).PosSemidef :=
  posSemidef_sum_inv_vecMulVec (Finset.univ.erase j) cols

private lemma sampleCovCols_eq_erase_add {p n : ℕ} (cols : Fin n → Fin p → ℂ) (j : Fin n) :
    sampleCovCols cols =
      sampleCovColsErase cols j + ((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols j) (star (cols j)) := by
  rw [sampleCovCols, sampleCovColsErase, add_comm]
  exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm

private lemma rank_sampleCovCols_sub_le_two {p n : ℕ} {cols cols' : Fin n → Fin p → ℂ} {j : Fin n}
    (hagree : ∀ l, l ≠ j → cols l = cols' l) :
    (sampleCovCols cols - sampleCovCols cols').rank ≤ 2 := by
  have herase : sampleCovColsErase cols j = sampleCovColsErase cols' j :=
    Finset.sum_congr rfl fun l hl ↦ by rw [hagree l (Finset.ne_of_mem_erase hl)]
  rw [show sampleCovCols cols - sampleCovCols cols' =
      ((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols j) (star (cols j)) +
        -(((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols' j) (star (cols' j))) by
    rw [sampleCovCols_eq_erase_add cols j, sampleCovCols_eq_erase_add cols' j, herase,
      add_sub_add_left_eq_sub, sub_eq_add_neg]]
  have hsmul_rank (c : ℂ) (u v : Fin p → ℂ) : (c • vecMulVec u v).rank ≤ 1 := by
    rw [show c • vecMulVec u v = vecMulVec (c • u) v by ext i j; simp [vecMulVec_apply, mul_assoc]]
    exact Matrix.rank_vecMulVec_le _ _
  exact (Matrix.rank_add_le _ _).trans (by
    rw [Matrix.rank_neg]
    exact Nat.add_le_add (hsmul_rank _ _ _) (hsmul_rank _ _ _))

private lemma measurable_sum_inv_vecMulVec (p n : ℕ) (s : Finset (Fin n)) :
    Measurable (fun cols : Fin n → Fin p → ℂ ↦
      ∑ j ∈ s, ((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols j) (star (cols j))) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.star_apply]
  refine Finset.measurable_sum s fun j _ ↦ Measurable.const_mul ?_ _
  have ha : Measurable (fun cols : Fin n → Fin p → ℂ ↦ cols j a) :=
    (measurable_pi_apply a).comp (measurable_pi_apply j)
  have hb : Measurable (fun cols : Fin n → Fin p → ℂ ↦ star (cols j b)) :=
    continuous_star.measurable.comp ((measurable_pi_apply b).comp (measurable_pi_apply j))
  exact ha.mul hb

private lemma measurable_sampleCovCols (p n : ℕ) : Measurable (sampleCovCols (p := p) (n := n)) :=
  measurable_sum_inv_vecMulVec p n Finset.univ

private lemma measurable_sampleCovColsErase (p n : ℕ) (j : Fin n) :
    Measurable (fun cols : Fin n → Fin p → ℂ ↦ sampleCovColsErase cols j) :=
  measurable_sum_inv_vecMulVec p n (Finset.univ.erase j)

private lemma measurable_resolvent_shift_fin {p : ℕ} (z : ℂ) :
    Measurable (fun B : Matrix (Fin p) (Fin p) ℂ ↦ (B - z • 1)⁻¹) :=
  TauCeti.measurable_matrix_inv.comp <| Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.sub_apply]; exact Matrix.measurable_apply.sub measurable_const

private lemma measurable_resolventTrace {p n : ℕ} (z : ℂ) :
    Measurable (fun cols : Fin n → Fin p → ℂ ↦
      ((p : ℂ)⁻¹) * ((sampleCovCols cols - z • 1)⁻¹).trace) :=
  measurable_const.mul ((Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply).comp
    ((measurable_resolvent_shift_fin z).comp (measurable_sampleCovCols p n)))

private lemma measurable_quadForm_col (p n : ℕ) (j : Fin n) (z : ℂ) :
    Measurable (fun cols : Fin n → Fin p → ℂ ↦ ((n : ℝ)⁻¹ : ℂ) *
      (star (cols j) ⬝ᵥ ((sampleCovColsErase cols j - z • 1)⁻¹ *ᵥ cols j))) := by
  have hRj : Measurable (fun cols : Fin n → Fin p → ℂ ↦ (sampleCovColsErase cols j - z • 1)⁻¹) :=
    (measurable_resolvent_shift_fin z).comp (measurable_sampleCovColsErase p n j)
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
  have hi : Measurable (fun cols : Fin n → Fin p → ℂ ↦ star (cols j i)) :=
    continuous_star.measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply j))
  refine hi.mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
  have hRil : Measurable (fun cols : Fin n → Fin p → ℂ ↦
      (sampleCovColsErase cols j - z • 1)⁻¹ i l) := Matrix.measurable_apply.comp hRj
  have hl : Measurable (fun cols : Fin n → Fin p → ℂ ↦ cols j l) :=
    (measurable_pi_apply l).comp (measurable_pi_apply j)
  exact hRil.mul hl

private lemma indepFun_erase_col {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {M₄ : ℝ}
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (j : Fin n) :
    IndepFun (fun ω ↦ sampleCovColsErase (fun l i ↦ Z ω i l) j) (fun ω i ↦ Z ω i j) P := by
  let S_rest : Finset (Fin p × Fin n) := Finset.univ.filter fun q : Fin p × Fin n ↦ q.2 ≠ j
  let S_j : Finset (Fin p × Fin n) := Finset.univ.image fun i : Fin p ↦ (i, j)
  have hdisj : Disjoint S_rest S_j := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩; exact (Finset.mem_filter.mp h1).2 rfl
  have hind := hZ.iIndepFun.indepFun_finset₀ S_rest S_j hdisj
    (fun q ↦ hZ.aemeasurable_entry q.1 q.2)
  let φ_rest : (S_rest → ℂ) → (Fin n → Fin p → ℂ) := fun u l i ↦
    if hl : l = j then 0 else u ⟨(i, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  let φ_col : (S_j → ℂ) → (Fin p → ℂ) := fun v i ↦
    v ⟨(i, j), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hφ_rest : Measurable φ_rest := measurable_pi_iff.mpr fun l ↦
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hl : l = j
      · simp [φ_rest, hl]
      · simpa [φ_rest, hl] using measurable_pi_apply _
  have hφ_col : Measurable φ_col := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hcomp := hind.comp ((measurable_sampleCovColsErase p n j).comp hφ_rest) hφ_col
  have hleft : (((fun cols ↦ sampleCovColsErase cols j) ∘ φ_rest) ∘
      fun ω (q : S_rest) ↦ Z ω q.val.1 q.val.2) =
        fun ω ↦ sampleCovColsErase (fun l i ↦ Z ω i l) j := by
    funext ω; dsimp only [Function.comp_apply, sampleCovColsErase]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [show φ_rest (fun q : S_rest ↦ Z ω q.val.1 q.val.2) l = fun i ↦ Z ω i l from
      funext fun i ↦ by simp [φ_rest, Finset.ne_of_mem_erase hl]]
  exact hleft ▸ hcomp

private lemma iIndepFun_col {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {M₄ : ℝ}
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) (j : Fin n) :
    iIndepFun (fun (i : Fin p) ω ↦ Z ω i j) P :=
  hZ.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)

private lemma iIndepFun_cols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {M₄ : ℝ}
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) :
    iIndepFun (fun (j : Fin n) ω (i : Fin p) ↦ Z ω i j) P := by
  let colBlock (j : Fin n) : Finset (Fin p × Fin n) := Finset.univ.image fun i : Fin p ↦ (i, j)
  have hdisj : Pairwise (Disjoint on colBlock) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hq⟩; exact hne (Prod.mk.inj hq).2.symm
  exact (hZ.iIndepFun.finsets_comp (fun q ↦ hZ.aemeasurable_entry q.1 q.2) colBlock hdisj).comp
    (fun j v i ↦ v ⟨(i, j), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

private lemma integral_norm_sub_mean_sq_le_of_col_diff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ}
    {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {M₄ : ℝ}
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) {F : (Fin n → Fin p → ℂ) → ℂ}
    (hF : Measurable F) {C D : ℝ} (hF_bd : ∀ cols, ‖F cols‖ ≤ C)
    (hdiff : ∀ (j : Fin n) (cols cols' : Fin n → Fin p → ℂ),
      (∀ l, l ≠ j → cols l = cols' l) → ‖F cols - F cols'‖ ≤ D) :
    ∫ ω, ‖F (fun l i ↦ Z ω i l) - ∫ ω', F (fun l i ↦ Z ω' i l) ∂P‖ ^ 2 ∂P ≤
      2 * (n : ℝ) * (D / 2) ^ 2 := by
  let X : Fin n → Ω → Fin p → ℂ := fun j ω i ↦ Z ω i j
  have hX_meas : ∀ j, AEMeasurable (X j) P :=
    fun j ↦ aemeasurable_pi_iff.mpr fun i ↦ hZ.aemeasurable_entry i j
  have hX_ind : iIndepFun X P := iIndepFun_cols hZ
  let Y : Ω → ℂ := fun ω ↦ F (fun l i ↦ X l ω i)
  have hY_mem : MemLp Y 2 P := MemLp.of_bound
    (hF.comp_aemeasurable (aemeasurable_pi_iff.mpr hX_meas)).aestronglyMeasurable
    C (ae_of_all _ fun _ ↦ hF_bd _)
  have hY_int : Integrable Y P := hY_mem.integrable (by norm_num)
  have hsq_int (L : ℂ →L[ℝ] ℝ) : Integrable (fun ω ↦ (L (Y ω) - ∫ ω', L (Y ω') ∂P) ^ 2) P := by
    have hsub := (L.comp_memLp' hY_mem).sub (memLp_const (∫ ω', L (Y ω') ∂P))
    simpa [sq_abs] using (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub
  have hsplit : (fun ω ↦ ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2) = fun ω ↦
      (Complex.reCLM (Y ω) - ∫ ω', Complex.reCLM (Y ω') ∂P) ^ 2 +
        (Complex.imCLM (Y ω) - ∫ ω', Complex.imCLM (Y ω') ∂P) ^ 2 := by
    funext ω
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    simp only [← sq, ← Complex.reCLM_apply, ← Complex.imCLM_apply]
    rw [Complex.reCLM.integral_comp_comm hY_int, Complex.imCLM.integral_comp_comm hY_int]
  have hvar (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) :
      Var[fun ω ↦ L (Y ω); P] ≤ (n : ℝ) * (D / 2) ^ 2 :=
    (hX_ind.variance_le_of_bounded_differences hX_meas (L.continuous.measurable.comp hF)
      (fun _ ↦ D) fun j c c' h ↦ by
        dsimp only [Function.comp_apply]; rw [← map_sub]; exact (hL _).trans (hdiff j c c' h))
      |>.trans_eq (by simp)
  rw [hsplit, integral_add (hsq_int Complex.reCLM) (hsq_int Complex.imCLM),
    show ∫ ω, (Complex.reCLM (Y ω) - ∫ ω', Complex.reCLM (Y ω') ∂P) ^ 2 ∂P =
      Var[fun ω ↦ Complex.reCLM (Y ω); P] from
      (variance_eq_integral (X := fun ω ↦ Complex.reCLM (Y ω))
        (Complex.reCLM.comp_memLp' hY_mem).aemeasurable).symm,
    show ∫ ω, (Complex.imCLM (Y ω) - ∫ ω', Complex.imCLM (Y ω') ∂P) ^ 2 ∂P =
      Var[fun ω ↦ Complex.imCLM (Y ω); P] from
      (variance_eq_integral (X := fun ω ↦ Complex.imCLM (Y ω))
        (Complex.imCLM.comp_memLp' hY_mem).aemeasurable).symm]
  linarith [hvar Complex.reCLM Complex.abs_re_le_norm, hvar Complex.imCLM Complex.abs_im_le_norm]

private lemma resolventTransform_sampleCovariance_eq {p n : ℕ} [Nonempty (Fin p)]
    (Z : Matrix (Fin p) (Fin n) ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((Matrix.sampleCovariance Z).spectralMeasure
        (Matrix.isHermitian_sampleCovariance Z) : Measure ℝ) z =
      ((p : ℂ)⁻¹) * ((sampleCovCols (fun j i ↦ Z i j) - z • 1)⁻¹).trace := by
  have hS := Matrix.isHermitian_sampleCovariance Z
  rw [Matrix.resolventTransform_spectralMeasure _ hS (hS.notMem_spectrum_of_im_ne_zero hz),
    Matrix.normalizedResolventTrace_def, Fintype.card_fin, sampleCovariance_eq_sampleCovCols]

private lemma resolvent_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)]
    {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {M₄ : ℝ}
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform ((Matrix.sampleCovariance (Z ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (Z ω)) : Measure ℝ) z
    ∫ ω, ‖m ω - ∫ ω', m ω' ∂P‖ ^ 2 ∂P ≤ 2 * (n : ℝ) / ((p : ℝ) ^ 2 * z.im ^ 2) := by
  intro m
  let F (cols : Fin n → Fin p → ℂ) : ℂ := ((p : ℂ)⁻¹) * ((sampleCovCols cols - z • 1)⁻¹).trace
  have hF_eq (cols : Fin n → Fin p → ℂ) :
      F cols = resolventTransform ((sampleCovCols cols).spectralMeasure
        (posSemidef_sampleCovCols cols).isHermitian : Measure ℝ) z := by
    have hS := (posSemidef_sampleCovCols cols).isHermitian
    rw [Matrix.resolventTransform_spectralMeasure _ hS (hS.notMem_spectrum_of_im_ne_zero hz.ne'),
      Matrix.normalizedResolventTrace_def, Fintype.card_fin]
  have hF_bd (cols : Fin n → Fin p → ℂ) : ‖F cols‖ ≤ z.im⁻¹ := by
    rw [hF_eq]
    simpa [abs_of_pos hz, probReal_univ] using MeasureTheory.norm_resolventTransform_le
      (μ := ((sampleCovCols cols).spectralMeasure
        (posSemidef_sampleCovCols cols).isHermitian : Measure ℝ)) hz.ne'
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Classical.arbitrary (Fin p)).pos
  have hdiff (j : Fin n) (cols cols' : Fin n → Fin p → ℂ)
      (hagree : ∀ l, l ≠ j → cols l = cols' l) : ‖F cols - F cols'‖ ≤ 2 / ((p : ℝ) * z.im) := by
    rw [hF_eq, hF_eq]
    have hrank := Matrix.IsHermitian.norm_resolventTransform_spectralMeasure_sub_le_rank
      (posSemidef_sampleCovCols cols).isHermitian
      (posSemidef_sampleCovCols cols').isHermitian hz.ne'
    simp only [Fintype.card_fin, abs_of_pos hz] at hrank
    exact hrank.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast rank_sampleCovCols_sub_le_two hagree) (by positivity))
  simp_rw [show ∀ ω, m ω = F (fun l i ↦ Z ω i l) from
    fun ω ↦ resolventTransform_sampleCovariance_eq (Z ω) hz.ne']
  refine (integral_norm_sub_mean_sq_le_of_col_diff hZ (measurable_resolventTrace z) hF_bd
    hdiff).trans_eq ?_
  field_simp [hp_pos.ne', hz.ne']

private lemma integral_norm_le_sqrt_integral_norm_sq_c {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hint_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
    simpa [sq_abs] using (memLp_two_iff_integrable_sq_norm hf.norm.aestronglyMeasurable).1 hf.norm
  have hint_norm : Integrable (fun ω ↦ ‖f ω‖) P := hf.norm.integrable (by norm_num)
  have hsub_int : Integrable (fun ω ↦ ‖f ω‖ ^ 2 - (2 * ∫ ω', ‖f ω'‖ ∂P) * ‖f ω‖) P :=
    hint_sq.sub (hint_norm.const_mul _)
  have h0 : 0 ≤ ∫ ω, (‖f ω‖ - ∫ ω', ‖f ω'‖ ∂P) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun ω ↦ (‖f ω‖ - ∫ ω', ‖f ω'‖ ∂P) ^ 2) = fun ω ↦
      (‖f ω‖ ^ 2 - (2 * ∫ ω', ‖f ω'‖ ∂P) * ‖f ω‖) + (∫ ω', ‖f ω'‖ ∂P) ^ 2 by funext ω; ring,
    integral_add hsub_int (integrable_const _), integral_sub hint_sq (hint_norm.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma im_mul_resolvent_nonneg {p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℂ) (hS : S.PosSemidef) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (z * ((p : ℂ)⁻¹ * (S - z • 1)⁻¹.trace)).im := by
  have hSh := hS.isHermitian
  rw [hSh.trace_inv_sub_smul_one (hSh.notMem_spectrum_of_im_ne_zero hz.ne'),
    Finset.mul_sum, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [mul_left_comm z ((p : ℂ)⁻¹), ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.im_ofReal_mul]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) ?_
  rw [Complex.inv_def, ← mul_assoc, Complex.im_mul_ofReal]
  refine mul_nonneg ?_ (inv_nonneg.mpr (Complex.normSq_nonneg _))
  refine (mul_nonneg (hS.eigenvalues_nonneg i) hz.le).trans_eq ?_
  simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring

private lemma resolvent_mean_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)]
    {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {M₄ : ℝ}
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) (c₀ : ℝ)
    (hc₀ : 0 ≤ c₀) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform ((Matrix.sampleCovariance (Z ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (Z ω)) : Measure ℝ) z
    let mhat : ℂ := ∫ ω, m ω ∂P
    MemLp m 2 P ∧ (∀ ω, ‖m ω‖ ≤ z.im⁻¹) ∧ 0 ≤ mhat.im ∧ ‖mhat‖ ≤ z.im⁻¹ ∧
      1 + (c₀ : ℂ) * mhat ≠ 0 ∧ ‖(1 + (c₀ : ℂ) * mhat)⁻¹‖ ≤ ‖z‖ / z.im := by
  intro m mhat
  have hm_meas : AEMeasurable m P := by
    rw [show m = fun ω ↦ ((p : ℂ)⁻¹) * ((sampleCovCols (fun l i ↦ Z ω i l) - z • 1)⁻¹).trace from
      funext fun ω ↦ resolventTransform_sampleCovariance_eq (Z ω) hz.ne']
    exact (measurable_resolventTrace z).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun l ↦ aemeasurable_pi_iff.mpr fun i ↦ hZ.aemeasurable_entry i l)
  have hm_bd (ω : Ω) : ‖m ω‖ ≤ z.im⁻¹ := by
    simpa [abs_of_pos hz, probReal_univ] using MeasureTheory.norm_resolventTransform_le
      (μ := ((Matrix.sampleCovariance (Z ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (Z ω)) : Measure ℝ)) hz.ne'
  have hm_mem2 : MemLp m 2 P :=
    MemLp.of_bound hm_meas.aestronglyMeasurable z.im⁻¹ (ae_of_all _ hm_bd)
  have hm_int : Integrable m P := hm_mem2.integrable (by norm_num)
  have hmhat_norm : ‖mhat‖ ≤ z.im⁻¹ := (norm_integral_le_integral_norm m).trans <| by
    simpa [probReal_univ] using integral_mono_of_nonneg (μ := P)
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const z.im⁻¹) (ae_of_all _ hm_bd)
  have hmhat_im : 0 ≤ mhat.im := by
    rw [show mhat.im = ∫ ω, (m ω).im ∂P by
      simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hm_int).symm]
    exact integral_nonneg fun ω ↦
      (MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have hzmhat_im : 0 ≤ (z * mhat).im := by
    rw [show z * mhat = ∫ ω, z * m ω ∂P from (integral_const_mul z m).symm,
      show (∫ ω, z * m ω ∂P).im = ∫ ω, (z * m ω).im ∂P by
        simpa [Complex.imCLM_apply] using
          (Complex.imCLM.integral_comp_comm (hm_int.const_mul z)).symm]
    refine integral_nonneg fun ω ↦ ?_
    dsimp only [m]; rw [resolventTransform_sampleCovariance_eq (Z ω) hz.ne']
    exact im_mul_resolvent_nonneg _ (posSemidef_sampleCovCols _) hz
  have hz_1cm : z.im ≤ (z * (1 + (c₀ : ℂ) * mhat)).im := by
    rw [show z * (1 + (c₀ : ℂ) * mhat) = z + (c₀ : ℂ) * (z * mhat) by ring,
      Complex.add_im, Complex.im_ofReal_mul]; nlinarith
  have h1cm_ne : 1 + (c₀ : ℂ) * mhat ≠ 0 := fun h ↦ by
    rw [h, mul_zero, Complex.zero_im] at hz_1cm; linarith
  have h1cm_inv : ‖(1 + (c₀ : ℂ) * mhat)⁻¹‖ ≤ ‖z‖ / z.im := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr h1cm_ne), div_mul_eq_mul_div,
      one_le_div hz, mul_comm]
    exact (le_trans hz_1cm (le_abs_self _)).trans
      ((Complex.abs_im_le_norm _).trans_eq ((norm_mul _ _).trans (mul_comm _ _)))
  exact ⟨hm_mem2, hm_bd, hmhat_im, hmhat_norm, h1cm_ne, h1cm_inv⟩

private lemma sampleCov_resolvent_col_id {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    (Z : Matrix (Fin p) (Fin n) ℂ) {z : ℂ} (hz : 0 < z.im) :
    let cols : Fin n → Fin p → ℂ := fun j i ↦ Z i j
    let m : ℂ := ((p : ℂ)⁻¹) * ((sampleCovCols cols - z • 1)⁻¹).trace
    let d : Fin n → ℂ := fun j ↦ (1 + ((n : ℝ)⁻¹ : ℂ) *
      (star (cols j) ⬝ᵥ ((sampleCovColsErase cols j - z • 1)⁻¹ *ᵥ cols j)))⁻¹
    ((p : ℝ) / (n : ℝ) : ℂ) * z * m + ((p : ℝ) / (n : ℝ) : ℂ) - 1 =
      -((n : ℂ)⁻¹) * ∑ j : Fin n, d j := by
  intro cols m d
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Classical.arbitrary (Fin p)).pos.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let S := sampleCovCols cols
  let R := (S - z • 1)⁻¹
  have hU : IsUnit (S - z • 1) :=
    (posSemidef_sampleCovCols cols).isHermitian.isUnit_sub_smul_one_of_im_ne_zero hz.ne'
  have hSR : (S * R).trace = (p : ℂ) + z * R.trace := by
    rw [show S * R = 1 + z • R by
        rw [← sub_add_cancel S (z • 1), add_mul, smul_mul_assoc, one_mul,
          show R = (S - z • 1)⁻¹ from rfl,
          Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hU)],
      Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]
  have hSR_sum : (S * R).trace = (n : ℂ) - ∑ j : Fin n, d j := by
    have h1 : (S * R).trace =
        ∑ j : Fin n, ((n : ℝ)⁻¹ : ℂ) * (star (cols j) ⬝ᵥ (R *ᵥ cols j)) := by
      rw [show S = ∑ j : Fin n, ((n : ℝ)⁻¹ : ℂ) • vecMulVec (cols j) (star (cols j)) from rfl,
        Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Matrix.vecMulVec_mul,
        Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
    have hterm (j : Fin n) : ((n : ℝ)⁻¹ : ℂ) * (star (cols j) ⬝ᵥ (R *ᵥ cols j)) = 1 - d j := by
      have hSj := (posSemidef_sampleCovColsErase cols j).isHermitian
      have hquad : star (cols j) ⬝ᵥ (R *ᵥ cols j) =
          (star (cols j) ⬝ᵥ ((sampleCovColsErase cols j - z • 1)⁻¹ *ᵥ cols j)) /
            (1 + ((n : ℝ)⁻¹ : ℂ) *
              (star (cols j) ⬝ᵥ ((sampleCovColsErase cols j - z • 1)⁻¹ *ᵥ cols j))) := by
        dsimp only [R, S]; rw [sampleCovCols_eq_erase_add cols j]
        simpa using hSj.dotProduct_inv_add_smul_vecMulVec_sub_smul_one_mulVec (n : ℝ)⁻¹
          (cols j) hz.ne'
      set w : ℂ := ((n : ℝ)⁻¹ : ℂ) *
        (star (cols j) ⬝ᵥ ((sampleCovColsErase cols j - z • 1)⁻¹ *ᵥ cols j))
      have hden : 1 + w ≠ 0 := by simpa [w] using
        hSj.one_add_mul_dotProduct_inv_sub_smul_one_ne_zero (n : ℝ)⁻¹ (cols j) hz.ne'
      rw [hquad, show ((n : ℝ)⁻¹ : ℂ) *
          ((star (cols j) ⬝ᵥ ((sampleCovColsErase cols j - z • 1)⁻¹ *ᵥ cols j)) / (1 + w)) =
          w / (1 + w) by simp only [w]; ring, show d j = (1 + w)⁻¹ from rfl]
      field_simp [hden]; ring
    rw [h1]; simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one]
  apply mul_left_cancel₀ hn0
  rw [show (n : ℂ) * (((p : ℝ) / (n : ℝ) : ℂ) * z * m + ((p : ℝ) / (n : ℝ) : ℂ) - 1) =
      (p : ℂ) + z * R.trace - (n : ℂ) by
    simp only [m, R, S, Complex.ofReal_natCast]; field_simp [hp0, hn0]; ring,
    show (n : ℂ) * (-((n : ℂ)⁻¹) * ∑ j : Fin n, d j) = -∑ j : Fin n, d j by field_simp [hn0],
    hSR.symm.trans hSR_sum]; ring

private lemma term_error_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {M₄ : ℝ} (hM₄ : 0 ≤ M₄)
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) (j : Fin n) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform ((Matrix.sampleCovariance (Z ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (Z ω)) : Measure ℝ) z
    let mhat : ℂ := ∫ ω, m ω ∂P
    let c₀ : ℝ := (p : ℝ) / (n : ℝ)
    let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦
      (sampleCovColsErase (fun l i ↦ Z ω i l) j - z • 1)⁻¹
    let q : Ω → ℂ := fun ω ↦
      ((n : ℝ)⁻¹ : ℂ) * (star (fun i ↦ Z ω i j) ⬝ᵥ (Rj ω *ᵥ fun i ↦ Z ω i j))
    let d : Ω → ℂ := fun ω ↦ (1 + q ω)⁻¹
    Integrable d P ∧ ∫ ω, ‖d ω - (1 + (c₀ : ℂ) * mhat)⁻¹‖ ∂P ≤ (‖z‖ / z.im) ^ 2 *
      ((n : ℝ)⁻¹ * Real.sqrt (2 * M₄ * (p : ℝ) / z.im ^ 2) + (n : ℝ)⁻¹ * z.im⁻¹ +
        c₀ * Real.sqrt (2 * (n : ℝ) / ((p : ℝ) ^ 2 * z.im ^ 2))) := by
  intro m mhat c₀ Rj q d
  have hc₀_pos : 0 < c₀ := div_pos (Nat.cast_pos.mpr (Classical.arbitrary (Fin p)).pos)
    (Nat.cast_pos.mpr hn)
  obtain ⟨hm_mem2, _, _, _, h1cm_ne, h1cm_inv_norm⟩ := resolvent_mean_bounds hZ hz c₀ hc₀_pos.le
  let S (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := sampleCovCols (fun l i ↦ Z ω i l)
  let R (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := (S ω - z • 1)⁻¹
  let Sj (ω : Ω) : Matrix (Fin p) (Fin p) ℂ := sampleCovColsErase (fun l i ↦ Z ω i l) j
  let u (ω : Ω) : Fin p → ℂ := fun i ↦ Z ω i j
  have hSj_herm (ω : Ω) : (Sj ω).IsHermitian := (posSemidef_sampleCovColsErase _ j).isHermitian
  have hd_norm (ω : Ω) : ‖d ω‖ ≤ ‖z‖ / z.im := by
    simpa [d, q, u, Rj, Sj, abs_of_pos hz] using
      Matrix.PosSemidef.norm_inv_one_add_mul_dotProduct_inv_sub_smul_one_mulVec_le
        (posSemidef_sampleCovColsErase _ j) (inv_nonneg.mpr (Nat.cast_nonneg n)) (u ω) hz.ne'
  have hcols_meas : AEMeasurable (fun ω (l : Fin n) (i : Fin p) ↦ Z ω i l) P :=
    aemeasurable_pi_iff.mpr fun l ↦ aemeasurable_pi_iff.mpr fun i ↦ hZ.aemeasurable_entry i l
  have hSj_meas : AEMeasurable Sj P :=
    (measurable_sampleCovColsErase p n j).comp_aemeasurable hcols_meas
  have hd_int : Integrable d P := Integrable.of_bound
    ((measurable_const.add measurable_id).inv.comp_aemeasurable
      ((measurable_quadForm_col p n j z).comp_aemeasurable hcols_meas)).aestronglyMeasurable
    (‖z‖ / z.im) (ae_of_all _ hd_norm)
  refine ⟨hd_int, ?_⟩
  let f1 : Ω → ℂ := fun ω ↦ q ω - ((n : ℝ)⁻¹ : ℂ) * (Rj ω).trace
  let f2 : Ω → ℂ := fun ω ↦ ((n : ℝ)⁻¹ : ℂ) * ((Rj ω).trace - (R ω).trace)
  let f3 : Ω → ℂ := fun ω ↦ (c₀ : ℂ) * (m ω - mhat)
  have hnorm_n : ‖((n : ℝ)⁻¹ : ℂ)‖ = (n : ℝ)⁻¹ := by simp
  have hind := indepFun_erase_col hZ j
  have hcol := iIndepFun_col hZ j
  have hf1_mem2 : MemLp f1 2 P := by
    simpa [f1, q, Rj, Sj, mul_sub] using
      (memLp_two_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace (A := Sj) (P := P)
        (X := fun i ω ↦ Z ω i j) (z := z) (s := 1) (M4 := M₄) hSj_meas hSj_herm hind hz.ne'
        hcol (fun i ↦ hZ.memLp_four_entry i j) (fun i ↦ hZ.integral_entry i j)
        (fun i ↦ hZ.integral_norm_sq_entry i j)
        (fun i ↦ hZ.integral_norm_pow_four_entry_le i j) hM₄).const_mul ((n : ℝ)⁻¹ : ℂ)
  have hf1_int_norm : ∫ ω, ‖f1 ω‖ ∂P ≤ (n : ℝ)⁻¹ * Real.sqrt (2 * M₄ * (p : ℝ) / z.im ^ 2) := by
    have hcs := integral_norm_le_sqrt_integral_norm_sq_c hf1_mem2
    have hsq := integral_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace_sq_le (A := Sj)
      (P := P) (X := fun i ω ↦ Z ω i j) (z := z) (s := 1) (M4 := M₄) hSj_meas hSj_herm hind
      hz.ne' hcol (fun i ↦ hZ.memLp_four_entry i j) (fun i ↦ hZ.integral_entry i j)
      (fun i ↦ hZ.integral_norm_sq_entry i j) (fun i ↦ hZ.integral_norm_pow_four_entry_le i j) hM₄
    simp only [show ∀ ω, ‖f1 ω‖ ^ 2 = (n : ℝ)⁻¹ ^ 2 *
        ‖star (u ω) ⬝ᵥ (Rj ω *ᵥ u ω) - (1 : ℂ) * (Rj ω).trace‖ ^ 2 from fun ω ↦ by
      simp only [f1, q, u, ← mul_sub, norm_mul, hnorm_n, mul_pow, one_mul],
      integral_const_mul] at hcs
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg n))] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by simpa [Fintype.card_fin] using hsq))
      (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have hf2_bd (ω : Ω) : ‖f2 ω‖ ≤ (n : ℝ)⁻¹ * z.im⁻¹ := by
    have hrank := Matrix.IsHermitian.norm_trace_inv_sub_smul_one_sub_le_rank (hSj_herm ω)
      (posSemidef_sampleCovCols (fun l i ↦ Z ω i l)).isHermitian hz.ne'
    have hr1 : ((Sj ω - S ω).rank : ℝ) ≤ 1 := by
      rw [show Sj ω - S ω = vecMulVec ((-((n : ℝ)⁻¹ : ℂ)) • u ω) (star (u ω)) by
        rw [show S ω = Sj ω + ((n : ℝ)⁻¹ : ℂ) • vecMulVec (u ω) (star (u ω)) from
          sampleCovCols_eq_erase_add _ j]
        ext i l; simp [sub_eq_add_neg, vecMulVec_apply, mul_assoc]]
      exact_mod_cast Matrix.rank_vecMulVec_le _ _
    rw [show ‖f2 ω‖ = (n : ℝ)⁻¹ * ‖(Rj ω).trace - (R ω).trace‖ by
        simp only [f2, norm_mul, hnorm_n],
      abs_of_pos hz] at *
    exact mul_le_mul_of_nonneg_left
      (hrank.trans (by simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hr1 hz.le))
      (inv_nonneg.mpr (Nat.cast_nonneg n))
  have htr : Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
    Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply
  have hf2 : Integrable (fun ω ↦ ‖f2 ω‖) P := Integrable.of_bound
    ((((htr.comp (measurable_resolvent_shift_fin z)).comp_aemeasurable hSj_meas |>.sub
      ((htr.comp (measurable_resolvent_shift_fin z)).comp_aemeasurable
        ((measurable_sampleCovCols p n).comp_aemeasurable hcols_meas))).const_mul _).norm
      ).aestronglyMeasurable ((n : ℝ)⁻¹ * z.im⁻¹)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hf2_bd ω)
  have hf2_int_norm : ∫ ω, ‖f2 ω‖ ∂P ≤ (n : ℝ)⁻¹ * z.im⁻¹ := by
    simpa [probReal_univ] using integral_mono_of_nonneg (μ := P)
      (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _) (ae_of_all _ hf2_bd)
  have hf3_mem2 : MemLp f3 2 P := (hm_mem2.sub (memLp_const _)).const_mul _
  have hf3_int_norm :
      ∫ ω, ‖f3 ω‖ ∂P ≤ c₀ * Real.sqrt (2 * (n : ℝ) / ((p : ℝ) ^ 2 * z.im ^ 2)) := by
    have hcs := integral_norm_le_sqrt_integral_norm_sq_c hf3_mem2
    simp only [show ∀ ω, ‖f3 ω‖ ^ 2 = c₀ ^ 2 * ‖m ω - mhat‖ ^ 2 from
      fun ω ↦ by simp [f3, abs_of_nonneg hc₀_pos.le, mul_pow], integral_const_mul] at hcs
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc₀_pos.le] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (resolvent_sub_mean_sq_le hZ hz)) hc₀_pos.le)
  have hpt (ω : Ω) :
      ‖d ω - (1 + (c₀ : ℂ) * mhat)⁻¹‖ ≤ (‖z‖ / z.im) ^ 2 * (‖f1 ω‖ + ‖f2 ω‖ + ‖f3 ω‖) := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Classical.arbitrary (Fin p)).pos.ne'
    have hcm : (c₀ : ℂ) * m ω = ((n : ℝ)⁻¹ : ℂ) * (R ω).trace := by
      dsimp only [m, R, S]; rw [resolventTransform_sampleCovariance_eq (Z ω) hz.ne']
      simp only [c₀, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hp0]
    have hsplit : q ω - (c₀ : ℂ) * mhat = f1 ω + f2 ω + f3 ω := by
      dsimp only [f1, f2, f3]; rw [mul_sub, ← hcm]; ring
    have hid : d ω - (1 + (c₀ : ℂ) * mhat)⁻¹ =
        d ω * (1 + (c₀ : ℂ) * mhat)⁻¹ * ((c₀ : ℂ) * mhat - q ω) := by
      have h1 : (1 + q ω) * d ω = 1 := mul_inv_cancel₀ (by simpa [q, u, Rj, Sj] using
        (hSj_herm ω).one_add_mul_dotProduct_inv_sub_smul_one_ne_zero (n : ℝ)⁻¹ (u ω) hz.ne')
      linear_combination (1 + (c₀ : ℂ) * mhat)⁻¹ * h1 - d ω * mul_inv_cancel₀ h1cm_ne
    rw [hid, norm_mul, norm_mul, norm_sub_rev, hsplit]
    exact mul_le_mul ((mul_le_mul (hd_norm ω) h1cm_inv_norm (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
      (by linarith [norm_add_le (f1 ω) (f2 ω), norm_add_le (f1 ω + f2 ω) (f3 ω)])
      (norm_nonneg _) (by positivity)
  have hf1 : Integrable (fun ω ↦ ‖f1 ω‖) P := (hf1_mem2.integrable (by norm_num)).norm
  have hf3 : Integrable (fun ω ↦ ‖f3 ω‖) P := (hf3_mem2.integrable (by norm_num)).norm
  have hf12 : Integrable (fun ω ↦ ‖f1 ω‖ + ‖f2 ω‖) P := hf1.add hf2
  have hf123 : Integrable (fun ω ↦ ‖f1 ω‖ + ‖f2 ω‖ + ‖f3 ω‖) P := hf12.add hf3
  refine (integral_mono (hd_int.sub (integrable_const _)).norm (hf123.const_mul _) hpt).trans ?_
  rw [integral_const_mul, integral_add hf12 hf3, integral_add hf1 hf2]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hf1_int_norm hf2_int_norm) hf3_int_norm) (sq_nonneg _)

private lemma quad_mean_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ} [Nonempty (Fin p)] (hn : 0 < n)
    {Z : Ω → Matrix (Fin p) (Fin n) ℂ} {M₄ : ℝ} (hM₄ : 0 ≤ M₄)
    (hZ : IsStandardizedComplexFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform ((Matrix.sampleCovariance (Z ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (Z ω)) : Measure ℝ) z
    let mhat : ℂ := ∫ ω, m ω ∂P
    let c₀ : ℝ := (p : ℝ) / (n : ℝ)
    0 ≤ mhat.im ∧ ‖mhat‖ ≤ z.im⁻¹ ∧
      ‖(c₀ : ℂ) * z * mhat ^ 2 + (z + (c₀ : ℂ) - 1) * mhat + 1‖ ≤
        (n : ℝ) / (p : ℝ) * (1 + c₀ * z.im⁻¹) * (‖z‖ / z.im) ^ 2 *
          ((n : ℝ)⁻¹ * Real.sqrt (2 * M₄ * (p : ℝ) / z.im ^ 2) + (n : ℝ)⁻¹ * z.im⁻¹ +
            c₀ * Real.sqrt (2 * (n : ℝ) / ((p : ℝ) ^ 2 * z.im ^ 2))) := by
  intro m mhat c₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Classical.arbitrary (Fin p)).pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc₀_pos : 0 < c₀ := div_pos hp_pos hn_pos
  have hc₀0 : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀_pos.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨hm_mem2, _, hmhat_im, hmhat_norm, h1cm_ne, _⟩ :=
    resolvent_mean_bounds hZ hz c₀ hc₀_pos.le
  refine ⟨hmhat_im, hmhat_norm, ?_⟩
  let d (j : Fin n) (ω : Ω) : ℂ := (1 + ((n : ℝ)⁻¹ : ℂ) * (star (fun i ↦ Z ω i j) ⬝ᵥ
    ((sampleCovColsErase (fun l i ↦ Z ω i l) j - z • 1)⁻¹ *ᵥ fun i ↦ Z ω i j)))⁻¹
  have hterm (j : Fin n) := term_error_integral_le hn hM₄ hZ hz j
  have hmean_id :
      (c₀ : ℂ) * z * mhat + (c₀ : ℂ) - 1 + (1 + (c₀ : ℂ) * mhat)⁻¹ =
        -((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, (d j ω - (1 + (c₀ : ℂ) * mhat)⁻¹) ∂P := by
    have hm1 : Integrable (fun ω ↦ (c₀ : ℂ) * z * m ω) P :=
      (hm_mem2.integrable (by norm_num)).const_mul _
    have hm1c : Integrable (fun ω ↦ (c₀ : ℂ) * z * m ω + (c₀ : ℂ)) P :=
      hm1.add (integrable_const _)
    have hint_lhs1 : (c₀ : ℂ) * z * mhat + (c₀ : ℂ) - 1 =
        ∫ ω, ((c₀ : ℂ) * z * m ω + (c₀ : ℂ) - 1) ∂P := by
      rw [integral_sub hm1c (integrable_const _), integral_add hm1 (integrable_const _),
        integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]; rfl
    have hint_lhs :
        (c₀ : ℂ) * z * mhat + (c₀ : ℂ) - 1 = -((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, d j ω ∂P := by
      rw [hint_lhs1, show -((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, d j ω ∂P =
          ∫ ω, (-((n : ℂ)⁻¹) * ∑ j : Fin n, d j ω) ∂P by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hterm j).1]]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        simpa [m, resolventTransform_sampleCovariance_eq (Z ω) hz.ne', c₀, d] using
          sampleCov_resolvent_col_id hn (Z ω) hz)
    have hint_sub (j : Fin n) : ∫ ω, (d j ω - (1 + (c₀ : ℂ) * mhat)⁻¹) ∂P =
        (∫ ω, d j ω ∂P) - (1 + (c₀ : ℂ) * mhat)⁻¹ := by
      rw [integral_sub (hterm j).1 (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hint_lhs]; simp_rw [hint_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    field_simp [hn0]; ring
  have herr_mean :
      ‖(c₀ : ℂ) * z * mhat + (c₀ : ℂ) - 1 + (1 + (c₀ : ℂ) * mhat)⁻¹‖ ≤
        (‖z‖ / z.im) ^ 2 * ((n : ℝ)⁻¹ * Real.sqrt (2 * M₄ * (p : ℝ) / z.im ^ 2) +
          (n : ℝ)⁻¹ * z.im⁻¹ + c₀ * Real.sqrt (2 * (n : ℝ) / ((p : ℝ) ^ 2 * z.im ^ 2))) := by
    rw [hmean_id, norm_mul, norm_neg, norm_inv, Complex.norm_natCast]
    have hsum := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      (norm_integral_le_integral_norm _).trans (hterm j).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans hsum)
      (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    dsimp only [c₀]; field_simp [hn_pos.ne']
  have hfac : (c₀ : ℂ) * z * mhat ^ 2 + (z + (c₀ : ℂ) - 1) * mhat + 1 =
      (c₀ : ℂ)⁻¹ * ((1 + (c₀ : ℂ) * mhat) *
        ((c₀ : ℂ) * z * mhat + (c₀ : ℂ) - 1 + (1 + (c₀ : ℂ) * mhat)⁻¹)) := by
    rw [mul_add, mul_inv_cancel₀ h1cm_ne]; field_simp [hc₀0]; ring
  have h1cm_bd : ‖1 + (c₀ : ℂ) * mhat‖ ≤ 1 + c₀ * z.im⁻¹ :=
    (norm_add_le _ _).trans <| by
      simp only [norm_one, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hc₀_pos]
      gcongr
  rw [hfac, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc₀_pos, show c₀⁻¹ = (n : ℝ) / (p : ℝ) by simp [c₀], ← mul_assoc]
  exact (mul_le_mul (by gcongr : _ ≤ (n : ℝ) / (p : ℝ) * (1 + c₀ * z.im⁻¹))
    herr_mean (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma tendsto_mean_resolvent_complexSampleCovariance
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 ≤ M₄)
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (n k)) ℂ}
    (hZ : ∀ k, IsStandardizedComplexFourthMomentMatrix (Z k) (P k) M₄) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ ∫ ω, resolventTransform
        ((Matrix.sampleCovariance (Z k ω)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance (Z k ω)) : Measure ℝ) z ∂(P k))
      atTop (𝓝 (resolventTransform (marchenkoPasturMeasure c) z)) := by
  let mhat (k : ℕ) : ℂ := ∫ ω, resolventTransform
    ((Matrix.sampleCovariance (Z k ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (Z k ω)) : Measure ℝ) z ∂(P k)
  let c₀ (k : ℕ) : ℝ := (p k : ℝ) / (n k : ℝ)
  have hc_pos : 0 < c := hS.aspectRatio_pos
  have hc₀_lim : Tendsto c₀ atTop (𝓝 c) := hS.tendsto_aspectRatio
  have hinv_n : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
  have hp0 (k : ℕ) : (p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
  have hn0 (k : ℕ) : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
  have hn_div_p2_base : Tendsto (fun k ↦ (c₀ k)⁻¹ ^ 2 * (n k : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((hc₀_lim.inv₀ hc_pos.ne').pow 2).mul hinv_n
  have hn_div_p2 : Tendsto (fun k ↦ (n k : ℝ) / (p k : ℝ) ^ 2) atTop (𝓝 0) :=
    hn_div_p2_base.congr' (Eventually.of_forall fun k ↦ by
      simp only [c₀]; field_simp [hn0 k, hp0 k])
  have hquad_zero :
      Tendsto (fun k ↦ (c₀ k : ℂ) * z * mhat k ^ 2 + (z + (c₀ k : ℂ) - 1) * mhat k + 1)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (quad_mean_error_le (hS.sampleSize_pos k) hM₄ (hZ k) hz).2.2) ?_
    have h1 : Tendsto (fun k ↦ (n k : ℝ) / (p k : ℝ)) atTop (𝓝 c⁻¹) :=
      (hc₀_lim.inv₀ hc_pos.ne').congr' (Eventually.of_forall fun k ↦ by simp [c₀])
    have h3_base : Tendsto (fun k ↦ Real.sqrt (2 * M₄ * c₀ k / z.im ^ 2 * (n k : ℝ)⁻¹))
        atTop (𝓝 0) := by
      simpa using
        ((((tendsto_const_nhds (x := 2 * M₄)).mul hc₀_lim).div_const (z.im ^ 2)).mul hinv_n).sqrt
    have h3 : Tendsto (fun k ↦ (n k : ℝ)⁻¹ * Real.sqrt (2 * M₄ * (p k : ℝ) / z.im ^ 2))
        atTop (𝓝 0) :=
      h3_base.congr' (Eventually.of_forall fun k ↦ by
        calc Real.sqrt (2 * M₄ * c₀ k / z.im ^ 2 * (n k : ℝ)⁻¹)
            = Real.sqrt ((n k : ℝ)⁻¹ ^ 2 * (2 * M₄ * (p k : ℝ) / z.im ^ 2)) := by
              congr 1; simp only [c₀]; field_simp [hn0 k, hz.ne']
          _ = (n k : ℝ)⁻¹ * Real.sqrt (2 * M₄ * (p k : ℝ) / z.im ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (Nat.cast_nonneg _))])
    have h4 : Tendsto (fun k ↦ (n k : ℝ)⁻¹ * z.im⁻¹) atTop (𝓝 0) := by
      simpa using hinv_n.mul_const z.im⁻¹
    have h5_sub : Tendsto (fun k ↦ (2 / z.im ^ 2) * ((n k : ℝ) / (p k : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa using hn_div_p2.const_mul (2 / z.im ^ 2)
    have h5 : Tendsto (fun k ↦ c₀ k * Real.sqrt (2 * (n k : ℝ) / ((p k : ℝ) ^ 2 * z.im ^ 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using
        hc₀_lim.mul ((h5_sub.congr' (Eventually.of_forall fun k ↦ by ring)).sqrt)
    simpa only [mul_zero, add_zero] using
      (((h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hc₀_lim.mul_const z.im⁻¹))).mul_const
        ((‖z‖ / z.im) ^ 2)).mul ((h3.add h4).add h5))
  let w₀ : ℂ := resolventTransform (marchenkoPasturMeasure c) z
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq_diff :
      ∃ᶠ k in atTop, mhat k ∈ Metric.closedBall (0 : ℂ) z.im⁻¹ \ Metric.ball w₀ ε :=
    Filter.frequently_atTop.mpr fun N ↦ by
      obtain ⟨k, hkN, hkd⟩ := hfreq N
      exact ⟨k, hkN, Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le
        (quad_mean_error_le (hS.sampleSize_pos k) hM₄ (hZ k) hz).2.1),
        fun hm ↦ not_lt.mpr hkd (Metric.mem_ball.mp hm)⟩
  obtain ⟨w, hw_mem, φ, hφ_mono, hφ_lim⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_closedBall.subset Set.sdiff_subset) hfreq_diff
  have hw_ne : w ≠ w₀ := fun h ↦
    ((Metric.isClosed_closedBall.sdiff Metric.isOpen_ball).closure_subset hw_mem).2
      (h ▸ Metric.mem_ball_self hε)
  have hw_im_nonneg : 0 ≤ w.im := ge_of_tendsto
    (Complex.continuous_im.continuousAt.tendsto.comp hφ_lim) (Eventually.of_forall fun k ↦
      (quad_mean_error_le (hS.sampleSize_pos (φ k)) hM₄ (hZ (φ k)) hz).1)
  have hquad_w : (c : ℂ) * z * (w * w) + (z + (c : ℂ) - 1) * w + 1 = 0 := by
    have hc₀_C : Tendsto (fun k ↦ (c₀ (φ k) : ℂ)) atTop (𝓝 (c : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hc₀_lim.comp hφ_mono.tendsto_atTop)
    have hlim_sub : Tendsto (fun k ↦ (c₀ (φ k) : ℂ) * z * mhat (φ k) ^ 2 +
        (z + (c₀ (φ k) : ℂ) - 1) * mhat (φ k) + 1) atTop
        (𝓝 ((c : ℂ) * z * (w * w) + (z + (c : ℂ) - 1) * w + 1)) := by
      simpa [sq] using (((hc₀_C.mul_const z).mul (hφ_lim.pow 2)).add
        (((tendsto_const_nhds.add hc₀_C).sub_const 1).mul hφ_lim)).add_const 1
    exact tendsto_nhds_unique hlim_sub (hquad_zero.comp hφ_mono.tendsto_atTop)
  have hw_im_pos : 0 < w.im := hw_im_nonneg.lt_of_ne' fun hw0 ↦ by
    have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw0)
    have him := congrArg Complex.im hquad_w
    rw [hw_real, ← Complex.ofReal_mul] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.zero_im, mul_zero, add_zero, sub_zero, zero_mul]
      at him
    rcases mul_eq_zero.mp (show z.im * w.re * (c * w.re + 1) = 0 by linarith) with hzw | hcw
    · rw [hw_real, (mul_eq_zero.mp hzw).resolve_left hz.ne', Complex.ofReal_zero] at hquad_w
      simp at hquad_w
    · have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hw_eq : w = -(c : ℂ)⁻¹ := mul_left_cancel₀ hc_ne <| by
        rw [hw_real, ← Complex.ofReal_mul, mul_neg, mul_inv_cancel₀ hc_ne]
        exact_mod_cast eq_neg_of_add_eq_zero_left hcw
      rw [hw_eq] at hquad_w; field_simp [hc_ne] at hquad_w; ring_nf at hquad_w
      exact one_ne_zero (by linear_combination hquad_w)
  exact hw_ne <| by
    simpa [w₀, marchenkoPasturMeasure_eq_marchenkoPastur hc_pos.le] using
      (TauCeti.Probability.eq_resolventTransform_marchenkoPastur_iff
        (y := (⟨c, hc_pos.le⟩ : ℝ≥0)) hz).mpr ⟨hw_im_pos, hquad_w⟩

/-- **Isotropic Complex Marchenko–Pastur Law (unit variance).** If `(p, n)` obeys a
Marchenko–Pastur asymptotic schedule with aspect ratio `c > 0` and each `Z k` is a standardized
complex fourth-moment matrix with fourth-moment bound `M₄`, then the empirical spectral measure of
`Matrix.sampleCovariance (Z k ω)` converges weakly in probability to `marchenkoPasturMeasure c`,
without requiring Borel–Cantelli summability along `k`. -/
theorem tendstoSpectralDistributionInProb_complexSampleCovariance
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 ≤ M₄)
    {Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (n k)) ℂ}
    (hZ : ∀ k, IsStandardizedComplexFourthMomentMatrix (Z k) (P k) M₄) :
    TendstoSpectralDistributionInProb P
      (fun k ω ↦ Matrix.sampleCovariance (Z k ω))
      (fun _ _ ↦ Matrix.isHermitian_sampleCovariance _) (marchenkoPasturMeasure c) := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le
  refine tendstoSpectralDistributionInProb_of_tendsto_resolventTransform_inProb _
    fun z hz {ε} hε ↦ ?_
  let m (k : ℕ) (ω : Ω k) : ℂ := resolventTransform
    ((Matrix.sampleCovariance (Z k ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (Z k ω)) : Measure ℝ) z
  let mhat (k : ℕ) : ℂ := ∫ ω, m k ω ∂(P k)
  let w₀ : ℂ := resolventTransform (marchenkoPasturMeasure c) z
  have hmhat_lim : Tendsto mhat atTop (𝓝 w₀) :=
    tendsto_mean_resolvent_complexSampleCovariance hS hM₄ hZ hz
  have hconc : Tendsto (fun k ↦ (P k).real {ω : Ω k | ε / 2 ≤ ‖m k ω - mhat k‖}) atTop (𝓝 0) := by
    have hbd_k (k : ℕ) : (P k).real {ω : Ω k | ε / 2 ≤ ‖m k ω - mhat k‖} ≤
        (ε / 2)⁻¹ ^ 2 * (2 * (n k : ℝ) / ((p k : ℝ) ^ 2 * z.im ^ 2)) := by
      obtain ⟨hm_mem2, hm_bd, _, hmhat_norm, _, _⟩ :=
        resolvent_mean_bounds (hZ k) hz ((p k : ℝ) / (n k : ℝ)) (by positivity)
      have hint : Integrable (fun ω ↦ ‖m k ω - mhat k‖ ^ 2) (P k) := Integrable.of_bound
        ((hm_mem2.aemeasurable.sub aemeasurable_const).norm.pow_const 2).aestronglyMeasurable
        ((2 * z.im⁻¹) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hm_bd ω, hmhat_norm])) 2)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω ↦ sq_nonneg ‖m k ω - mhat k‖) hint ((ε / 2) ^ 2)
      have h1 : (P k).real {ω : Ω k | ε / 2 ≤ ‖m k ω - mhat k‖} ≤
          (P k).real {ω : Ω k | (ε / 2) ^ 2 ≤ ‖m k ω - mhat k‖ ^ 2} :=
        measureReal_mono (fun ω hω ↦ pow_le_pow_left₀ (half_pos hε).le hω 2)
          (measure_ne_top (P k) _)
      refine (h1.trans ((le_inv_mul_iff₀ (by positivity : 0 < (ε / 2) ^ 2)).mpr hmarkov)).trans ?_
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (resolvent_sub_mean_sq_le (hZ k) hz) (by positivity)
    have hn_lim : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
    have hlim0 : Tendsto (fun k ↦ (ε / 2)⁻¹ ^ 2 *
        (2 * (((p k : ℝ) / (n k : ℝ))⁻¹ ^ 2 * (n k : ℝ)⁻¹) / z.im ^ 2)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul (((hS.tendsto_aspectRatio.inv₀
          hS.aspectRatio_pos.ne').pow 2).mul hn_lim)).div_const _)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) hbd_k <|
      hlim0.congr' (Eventually.of_forall fun k ↦ ?_)
    have hn0 : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
    have hp0 : (p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
    field_simp [hn0, hp0, hz.ne']
  have hev_le : ∀ᶠ k in atTop, (P k).real {ω : Ω k | ε ≤ ‖m k ω - w₀‖} ≤
      (P k).real {ω : Ω k | ε / 2 ≤ ‖m k ω - mhat k‖} := by
    filter_upwards [hmhat_lim.eventually (Metric.ball_mem_nhds w₀ (half_pos hε))] with k hk
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P k) _)
    simp only [Set.mem_ofPred_eq] at hω ⊢; rw [dist_eq_norm] at hk
    by_contra! hlt
    exact absurd ((hω.trans (norm_sub_le_norm_sub_add_norm_sub (m k ω) (mhat k) w₀)).trans_lt
      (add_lt_add hlt hk)) ((add_halves ε).symm ▸ lt_irrefl ε)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le hconc

/-- **Isotropic Complex Marchenko–Pastur Law with entry variance `σSq ≥ 0`.** For centered
independent entries with `𝔼[‖X k ω i j‖²] = σSq` and `𝔼[‖X k ω i j‖⁴] ≤ M₄`, the empirical
spectral measure of `Matrix.sampleCovariance (X k ω)` converges weakly in probability to
`scaledMarchenkoPasturMeasure c σSq`. -/
theorem tendstoSpectralDistributionInProb_complexSampleCovariance_of_var
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c σSq M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hσ : 0 ≤ σSq) (hM₄ : 0 ≤ M₄)
    {X : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (n k)) ℂ}
    (hindep : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (n k) ↦ fun ω ↦ X k ω ij.1 ij.2) (P k))
    (hmem : ∀ k i j, MemLp (fun ω ↦ X k ω i j) 4 (P k))
    (hmean : ∀ k i j, ∫ ω, X k ω i j ∂(P k) = 0)
    (hvar : ∀ k i j, ∫ ω, ‖X k ω i j‖ ^ 2 ∂(P k) = σSq)
    (hm₄ : ∀ k i j, ∫ ω, ‖X k ω i j‖ ^ 4 ∂(P k) ≤ M₄) :
    TendstoSpectralDistributionInProb P
      (fun k ω ↦ Matrix.sampleCovariance (X k ω))
      (fun _ _ ↦ Matrix.isHermitian_sampleCovariance _) (scaledMarchenkoPasturMeasure c σSq) := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · rw [scaledMarchenkoPasturMeasure_zero_right hS.aspectRatio_pos.le]
    refine tendstoSpectralDistributionInProb_of_congr_inProb _ _
      (tendstoSpectralDistributionInProb_zero_dirac_zero P) ?_
    have heq0 (k : ℕ) : (P k).real {ω : Ω k | (0 : Matrix (Fin (p k)) (Fin (p k)) ℂ) ≠
        Matrix.sampleCovariance (X k ω)} = 0 := by
      have hae_entry (i : Fin (p k)) (j : Fin (n k)) : ∀ᵐ ω ∂(P k), X k ω i j = 0 := by
        have hmem2 := ((hmem k i j).mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num)).norm
        have hint : Integrable (fun ω ↦ ‖X k ω i j‖ ^ 2) (P k) := by
          simpa [sq_abs] using
            (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).1 hmem2
        exact ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          hint).mp (hvar k i j)).mono fun ω hω ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
      have hae_mat : ∀ᵐ ω ∂(P k), Matrix.sampleCovariance (X k ω) = 0 :=
        (Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
          hae_entry i j).mono fun ω hω ↦ by
          rw [show X k ω = 0 by ext i j; exact hω i j]
          ext a b; simp [Matrix.sampleCovariance_apply]
      simp [measureReal_def, ae_iff.mp (hae_mat.mono fun _ h ↦ h.symm)]
    simp_rw [heq0]; exact tendsto_const_nhds
  · let α : ℝ := Real.sqrt σSq
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hσ_pos
    have hα_sq : α ^ 2 = σSq := Real.sq_sqrt hσ_pos.le
    have hnorm_α : ‖(α⁻¹ : ℂ)‖ = α⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]
    let Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (n k)) ℂ := fun k ω ↦ (α⁻¹ : ℂ) • X k ω
    have hZ (k : ℕ) : IsStandardizedComplexFourthMomentMatrix (Z k) (P k) (M₄ / σSq ^ 2) := by
      refine ⟨(hindep k).comp (fun _ ↦ ((α⁻¹ : ℂ) * ·)) fun _ ↦ measurable_const_mul _,
        fun i j ↦ (hmem k i j).const_smul (α⁻¹ : ℂ),
        fun i j ↦ by simp [Z, integral_const_mul, hmean k i j],
        fun i j ↦ by
          rw [show (fun ω ↦ ‖Z k ω i j‖ ^ 2) = fun ω ↦ σSq⁻¹ * ‖X k ω i j‖ ^ 2 from funext fun ω ↦
            by simp [Z, hnorm_α, mul_pow, inv_pow, hα_sq],
            integral_const_mul, hvar k i j, inv_mul_cancel₀ hσ_pos.ne'],
        fun i j ↦ by
          rw [show (fun ω ↦ ‖Z k ω i j‖ ^ 4) = fun ω ↦ (σSq ^ 2)⁻¹ * ‖X k ω i j‖ ^ 4 from
            funext fun ω ↦ by simp [Z, hnorm_α, mul_pow, inv_pow,
              show α ^ 4 = (α ^ 2) ^ 2 by ring, hα_sq], integral_const_mul, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (hm₄ k i j) (by positivity)⟩
    have haff := tendstoSpectralDistributionInProb_of_affine
      (fun _ _ ↦ Matrix.isHermitian_sampleCovariance _)
      (tendstoSpectralDistributionInProb_complexSampleCovariance hS
        (div_nonneg hM₄ (sq_nonneg σSq)) hZ) σSq 0
    rw [show (marchenkoPasturMeasure c).map (fun x : ℝ ↦ σSq * x + 0) =
        scaledMarchenkoPasturMeasure c σSq by simp [scaledMarchenkoPasturMeasure_def]] at haff
    refine tendstoSpectralDistributionInProb_of_congr_inProb _ _ haff ?_
    have heq (k : ℕ) (ω : Ω k) :
        σSq • Matrix.sampleCovariance (Z k ω) + (0 : ℝ) • (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) =
          Matrix.sampleCovariance (X k ω) := by
      rw [zero_smul, add_zero]; ext a b
      simp only [Z, Matrix.smul_apply, Matrix.sampleCovariance_apply, Fintype.card_fin, one_div,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, star_mul', RCLike.star_def, map_inv₀,
        Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (σSq : ℂ) * (α⁻¹ : ℂ) ^ 2 = 1 := by
        exact_mod_cast (by rw [inv_pow, hα_sq, mul_inv_cancel₀ hσ_pos.ne'] : σSq * α⁻¹ ^ 2 = 1)
      linear_combination (((n k : ℝ)⁻¹ : ℂ) * (X k ω a j * starRingEnd ℂ (X k ω b j))) * h1
    simp_rw [heq, ne_self_iff_false, Set.ofPred_false, measureReal_empty]
    exact tendsto_const_nhds

end ComplexMarchenkoPasturLaw

/-! ### 4. Complex Gaussian Operator Norm Expectation & Tail Bound -/

section GaussianOperatorNorm

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_frobenius_complex {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℂ) :
    ‖M‖ ≤ Real.sqrt (∑ i : Fin p, ∑ j : Fin n, ‖M i j‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
    le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M x).ofLp i‖ ≤
      ∑ j : Fin n, ‖M i j‖ * ‖x.ofLp j‖ := by
    rw [show ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M x).ofLp i =
      ∑ j : Fin n, M i j * x.ofLp j from rfl]
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖x.ofLp j‖))

private def stdMatrixBasis (p n : ℕ) : Fin p × Fin n → Matrix (Fin p) (Fin n) ℂ :=
  fun ij ↦ Matrix.single ij.1 ij.2 (1 : ℂ)

private lemma complexGaussianMatrixSeries_stdMatrixBasis (p n : ℕ) (g : Fin p × Fin n → ℂ) :
    complexGaussianMatrixSeries (stdMatrixBasis p n) g = Matrix.of fun i j ↦ g (i, j) := by
  ext i j; rw [complexGaussianMatrixSeries_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [stdMatrixBasis, Matrix.single_apply]
  rw [Fintype.sum_eq_single i (fun r hri ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hri]),
    Fintype.sum_eq_single j (fun l hlj ↦ by simp [hlj])]
  simp

private lemma single_mul_conjTranspose_single {p n : ℕ} (i : Fin p) (j : Fin n) :
    Matrix.single i j (1 : ℂ) * (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single i i (1 : ℂ) := by
  ext a b; rw [Matrix.mul_apply, Fintype.sum_eq_single j (fun c hcj ↦ by simp [hcj.symm])]
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply, Complex.star_def]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb, eq_comm]

private lemma conjTranspose_single_mul_single {p n : ℕ} (i : Fin p) (j : Fin n) :
    (Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j (1 : ℂ) = Matrix.single j j (1 : ℂ) := by
  ext a b; rw [Matrix.mul_apply, Fintype.sum_eq_single i (fun r hri ↦ by simp [hri.symm])]
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply, Complex.star_def]
  by_cases ha : j = a <;> by_cases hb : j = b <;> simp [ha, hb, eq_comm]

private lemma complexMatrixVarianceStat_stdMatrixBasis_le (p n : ℕ) :
    complexMatrixVarianceStat (stdMatrixBasis p n) ≤ max (p : ℝ) (n : ℝ) := by
  rw [complexMatrixVarianceStat_def]
  have hleft : (∑ k : Fin p × Fin n, stdMatrixBasis p n k * (stdMatrixBasis p n k)ᴴ) =
      (n : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
    ext a b; rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
    simp_rw [stdMatrixBasis, single_mul_conjTranspose_single, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    rw [Fintype.sum_eq_single a (fun r hra ↦ by simp [hra])]
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  have hright : (∑ k : Fin p × Fin n, (stdMatrixBasis p n k)ᴴ * stdMatrixBasis p n k) =
      (p : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext a b; rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_comm]
    simp_rw [stdMatrixBasis, conjTranspose_single_mul_single, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    rw [Fintype.sum_eq_single a (fun c hca ↦ by simp [hca])]
    by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  have hsmul (k m : ℕ) : ‖(k : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ (k : ℝ) := by
    rw [norm_smul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (Nat.cast_nonneg k)).trans_eq
      (mul_one _)
  rw [hleft, hright]
  exact max_le ((hsmul n p).trans (le_max_right _ _)) ((hsmul p n).trans (le_max_left _ _))

/-- **Expected `ℓ₂` operator norm bound for complex Ginibre matrices.**
For `2 ≤ p + n`, `𝔼[‖X‖] ≤ √(2 · max(p, n) · log(p + n))` under `ginibreComplex p n`. -/
theorem integral_opNorm_ginibreComplex_le {p n : ℕ} (hpn : 2 ≤ p + n) :
    ∫ X : Matrix (Fin p) (Fin n) ℂ, ‖X‖ ∂(ginibreComplex p n) ≤
      Real.sqrt (2 * (max (p : ℝ) n) * Real.log (p + n)) := by
  have hm_of : Measurable (fun g : Fin p × Fin n → ℂ ↦ Matrix.of fun i j ↦ g (i, j)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  rw [ginibreComplex_eq_map_properComplexGaussianMeasure p n, integral_map hm_of.aemeasurable
    (continuous_norm (E := Matrix (Fin p) (Fin n) ℂ)).aestronglyMeasurable]
  simp_rw [← complexGaussianMatrixSeries_stdMatrixBasis p n]
  refine (integral_opNorm_complexGaussianMatrixSeries_le (m := Fin p) (n := Fin n)
    (ι := Fin p × Fin n) (by simpa using hpn) (stdMatrixBasis p n)).trans (Real.sqrt_le_sqrt ?_)
  simp only [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (complexMatrixVarianceStat_stdMatrixBasis_le p n) zero_le_two)
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p + n)))

/-- **Sub-Gaussian upper tail for the `ℓ₂` operator norm of `ginibreComplex p n`.**
For `2 ≤ p + n` and `0 ≤ t`,
`ℙ(‖X‖ ≥ √(2 · max(p, n) · log(p + n)) + t) ≤ exp(-4 t² / π²)`. -/
theorem measureReal_opNorm_ginibreComplex_ge_le {p n : ℕ} (hpn : 2 ≤ p + n)
    {t : ℝ} (ht : 0 ≤ t) :
    (ginibreComplex p n).real
        {X : Matrix (Fin p) (Fin n) ℂ |
          Real.sqrt (2 * (max (p : ℝ) n) * Real.log (p + n)) + t ≤ ‖X‖} ≤
      Real.exp (-(4 * t ^ 2) / Real.pi ^ 2) := by
  let μ := properComplexGaussianMeasure (0 : Fin p × Fin n → ℂ) 1
  let φ : (Fin p × Fin n → ℂ) → Matrix (Fin p) (Fin n) ℂ := fun g ↦ Matrix.of fun i j ↦ g (i, j)
  have hφ_meas : Measurable φ := Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  let f : (Fin p × Fin n → ℂ) → ℝ := fun g ↦ ‖φ g‖
  have hlip : LipschitzWith 1 (fun z : EuclideanSpace ℂ (Fin p × Fin n) ↦ f z.ofLp) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have hsub : φ z₁.ofLp - φ z₂.ofLp = φ (z₁ - z₂).ofLp := by ext i j; simp [φ]
    refine (abs_norm_sub_norm_le _ _).trans <| hsub ▸
      (l2_opNorm_le_frobenius_complex (φ (z₁ - z₂).ofLp)).trans ?_
    rw [← Real.sqrt_sq (norm_nonneg (z₁ - z₂))]; refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp [φ, PiLp.sub_apply]
  have htail := measureReal_setOf_le_sub_integral_properComplexGaussianMeasure_le
    (ι := Fin p × Fin n) (σsq := 1) zero_le_one (L := 1) (f := f) hlip ht
  have hmean_le : ∫ z, f z ∂μ ≤ Real.sqrt (2 * (max (p : ℝ) n) * Real.log (p + n)) := by
    have h := integral_opNorm_ginibreComplex_le hpn
    rw [ginibreComplex_eq_map_properComplexGaussianMeasure p n, integral_map hφ_meas.aemeasurable
      (continuous_norm (E := Matrix (Fin p) (Fin n) ℂ)).aestronglyMeasurable] at h
    exact h
  rw [show (ginibreComplex p n).real {X : Matrix (Fin p) (Fin n) ℂ |
        Real.sqrt (2 * (max (p : ℝ) n) * Real.log (p + n)) + t ≤ ‖X‖} =
      μ.real {g : Fin p × Fin n → ℂ |
        Real.sqrt (2 * (max (p : ℝ) n) * Real.log (p + n)) + t ≤ f g} by
    rw [ginibreComplex_eq_map_properComplexGaussianMeasure p n, measureReal_def,
      Measure.map_apply hφ_meas (measurableSet_le measurable_const
        (continuous_norm (E := Matrix (Fin p) (Fin n) ℂ)).measurable), measureReal_def]; rfl]
  refine (measureReal_mono (fun g hg ↦ ?_) (measure_ne_top μ _)).trans (by simpa [μ] using htail)
  simp only [Set.mem_ofPred_eq] at hg ⊢; linarith

/-- **Normalized vanishing of the complex Ginibre operator norm.** Under a Marchenko–Pastur
schedule `IsMarchenkoPasturSchedule p n c`, `‖X‖ / √(p k · n k) → 0` in probability under
`ginibreComplex (p k) (n k)`. -/
theorem tendsto_opNorm_div_sqrt_ginibreComplex
    {p n : ℕ → ℕ} {c : ℝ} (hS : IsMarchenkoPasturSchedule p n c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (ginibreComplex (p k) (n k)).real
        {X : Matrix (Fin (p k)) (Fin (n k)) ℂ |
          ε ≤ ‖X‖ / Real.sqrt ((p k : ℝ) * (n k : ℝ))})
      atTop (𝓝 0) := by
  let s (k : ℕ) : ℝ := Real.sqrt ((p k : ℝ) * (n k : ℝ))
  let b (k : ℕ) : ℝ := Real.sqrt (2 * max (p k : ℝ) (n k : ℝ) * Real.log (p k + n k))
  have hp0 (k : ℕ) : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hS.featureDim_pos k)
  have hn0 (k : ℕ) : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
  have hn_lim : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop
  have hlog_div : Tendsto (fun k ↦ Real.log ((p k : ℝ) + n k) / ((p k : ℝ) + n k)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_left (Nat.cast_nonneg _)) hn_lim)
  have hratio_sum : Tendsto (fun k ↦ ((p k : ℝ) + n k) / (p k : ℝ)) atTop (𝓝 (1 + c⁻¹)) :=
    (tendsto_const_nhds.add (hS.tendsto_aspectRatio.inv₀ hS.aspectRatio_pos.ne')).congr'
      (Eventually.of_forall fun k ↦ by field_simp [(hp0 k).ne', (hn0 k).ne'])
  have hb_base : Tendsto (fun k ↦ Real.sqrt (2 * max ((p k : ℝ) / (n k : ℝ)) 1 *
      ((Real.log ((p k : ℝ) + n k) / ((p k : ℝ) + n k)) * (((p k : ℝ) + n k) / (p k : ℝ)))))
      atTop (𝓝 0) := by
    simpa using (((hS.tendsto_aspectRatio.max (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
      2).mul (hlog_div.mul hratio_sum)).sqrt
  have hb_div_s : Tendsto (fun k ↦ b k / s k) atTop (𝓝 0) :=
    hb_base.congr' (Eventually.of_forall fun k ↦ by
      dsimp only
      have hmax : max (p k : ℝ) (n k : ℝ) = (n k : ℝ) * max ((p k : ℝ) / (n k : ℝ)) 1 := by
        rw [mul_max_of_nonneg _ _ (hn0 k).le, mul_div_cancel₀ _ (hn0 k).ne', mul_one]
      have hp1 : (1 : ℝ) ≤ (p k : ℝ) := by exact_mod_cast hS.featureDim_pos k
      have hnn : 0 ≤ 2 * max (p k : ℝ) (n k : ℝ) * Real.log (p k + n k) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hn0 k]))
      rw [show b k / s k = Real.sqrt ((2 * max (p k : ℝ) (n k : ℝ) * Real.log (p k + n k)) /
          ((p k : ℝ) * (n k : ℝ))) from (Real.sqrt_div hnn _).symm]
      congr 1; rw [hmax]
      field_simp [(hp0 k).ne', (hn0 k).ne', (by positivity : (p k : ℝ) + (n k : ℝ) ≠ 0)])
  have hev_b : ∀ᶠ k in atTop, b k ≤ (ε / 2) * s k :=
    (hb_div_s.eventually (gt_mem_nhds (half_pos hε))).mono fun k hk ↦
      ((div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos (hp0 k) (hn0 k)))).mp hk).le
  have hev_bound : ∀ᶠ k in atTop, (ginibreComplex (p k) (n k)).real
        {X : Matrix (Fin (p k)) (Fin (n k)) ℂ | ε ≤ ‖X‖ / s k} ≤
      Real.exp (-(ε ^ 2 * ((p k : ℝ) * (n k : ℝ))) / Real.pi ^ 2) := by
    filter_upwards [hev_b,
      hS.tendsto_sampleSize_atTop.eventually (eventually_ge_atTop 2)] with k hbk hnk
    have hs_pos : 0 < s k := Real.sqrt_pos.mpr (mul_pos (hp0 k) (hn0 k))
    have hsub : {X : Matrix (Fin (p k)) (Fin (n k)) ℂ | ε ≤ ‖X‖ / s k} ⊆
        {X : Matrix (Fin (p k)) (Fin (n k)) ℂ | b k + (ε / 2) * s k ≤ ‖X‖} := fun X hX ↦ by
      simp only [Set.mem_ofPred_eq] at hX ⊢; linarith [(le_div_iff₀ hs_pos).mp hX]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_opNorm_ginibreComplex_ge_le (by omega : 2 ≤ p k + n k)
        (t := (ε / 2) * s k) (mul_nonneg (half_pos hε).le hs_pos.le)).trans_eq ?_)
    congr 1; rw [mul_pow, Real.sq_sqrt (mul_pos (hp0 k) (hn0 k)).le]; ring
  have hprod_lim : Tendsto (fun k ↦ (p k : ℝ) * (n k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by
      have : (1 : ℝ) ≤ p k := by exact_mod_cast hS.featureDim_pos k
      nlinarith [show (0 : ℝ) ≤ n k from Nat.cast_nonneg _]) hn_lim
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_bound <|
    Real.tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp
      (hprod_lim.const_mul_atTop (by positivity : 0 < ε ^ 2 / Real.pi ^ 2))).congr'
      (Eventually.of_forall fun k ↦ by dsimp; ring)

end GaussianOperatorNorm

/-! ### 5. Non-Vacuity Witnesses (under standard Lean axioms) -/

section Witnesses

/-- Concrete `Fin 2 × Fin 2` non-vacuity witness showing `ginibreComplex 2 2` is a
standardized complex fourth-moment matrix with entry second moment `1` and fourth moment `2`. -/
theorem exists_ginibreComplex_isStandardized_fin_two :
    ∃ (P : Measure (Matrix (Fin 2) (Fin 2) ℂ)) (_ : IsProbabilityMeasure P),
      IsStandardizedComplexFourthMomentMatrix (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X) P 2 ∧
      (∫ X : Matrix (Fin 2) (Fin 2) ℂ, ‖X 0 0‖ ^ 2 ∂P = 1) ∧
      (∫ X : Matrix (Fin 2) (Fin 2) ℂ, ‖X 0 0‖ ^ 4 ∂P = 2) :=
  let hst := ginibreComplex_isStandardizedComplexFourthMomentMatrix 2 2
  ⟨ginibreComplex 2 2, inferInstance, hst, hst.integral_norm_sq_entry 0 0,
    integral_norm_pow_four_entry_ginibreComplex 2 2 0 0⟩

/-- Concrete non-vacuity witness for `scaledMarchenkoPasturDensity` and
`scaledMarchenkoPasturMeasure` at `c = 4`, `σSq = 3`, `x = 12`, exhibiting both strictly positive
bulk density and a strictly positive origin atom. -/
theorem exists_scaledMarchenkoPasturDensity_pos :
    ∃ c σSq x : ℝ, 0 < c ∧ 0 < σSq ∧
      0 < scaledMarchenkoPasturDensity c σSq x ∧
      0 < (scaledMarchenkoPasturMeasure c σSq).real {0} := by
  refine ⟨4, 3, 12, by norm_num, by norm_num, ?_, ?_⟩
  · have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlo : 3 * marchenkoPasturLowerEdge 4 = 3 := by
      rw [marchenkoPasturLowerEdge_def, hsqrt4]; norm_num
    have hhi : 3 * marchenkoPasturUpperEdge 4 = 27 := by
      rw [marchenkoPasturUpperEdge_def, hsqrt4]; norm_num
    rw [scaledMarchenkoPasturDensity_of_mem_Ioo (by rw [hlo, hhi]; norm_num), hlo, hhi]
    positivity
  · rw [scaledMarchenkoPasturMeasure_eq_add_withDensity (by norm_num) (by norm_num),
      measureReal_def, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton 0),
      smul_eq_mul, mul_one, withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure,
      add_zero, ENNReal.toReal_ofReal (le_max_left 0 _)]
    norm_num

end Witnesses

end ProbabilityTheory
