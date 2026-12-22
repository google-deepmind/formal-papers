module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic

import PaperLib.Probability.RandomMatrix.PasturRate
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Wigner's Semicircle Law and Gaussian Orthogonal and Unitary Ensembles

Expected, $L^2$, almost-sure, bounded-continuous test-function, and triangular-array in-probability
convergence of empirical spectral distributions and Stieltjes transforms of normalized Wigner random
matrices to the semicircle law, together with almost-sure semicircle convergence for the Gaussian
Orthogonal Ensemble ($\beta = 1$) and Gaussian Unitary Ensemble ($\beta = 2$) and an unconditional
infinite-product Gaussian witness.

## Main declarations

* `TauCeti.Probability.tendsto_integral_resolventTransform_wignerMatrix`,
  `TauCeti.Probability.tendsto_integral_norm_resolventTransform_wignerMatrix_sub_sq`: expected and
  $L^2(P)$ Stieltjes-transform convergence off the real axis.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_wignerMatrix`,
  `TauCeti.Probability.ae_tendsto_sum_eigenvalues_wignerMatrix_bcf`: almost-sure weak convergence of
  empirical spectral probability measures and bounded-continuous eigenvalue averages.
* `TauCeti.Probability.tendsto_measureReal_resolventTransform_wignerMatrix_sub_ge`,
  `TauCeti.Probability.tendsto_measure_resolventTransform_wignerMatrix_sub_ge`: Stieltjes-transform
  convergence in probability for triangular Wigner arrays on varying probability spaces.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_gaussianEnsemble_one`,
  `TauCeti.Probability.ae_tendsto_spectralMeasure_gaussianEnsemble_two`,
  `TauCeti.Probability.exists_gaussianEnsemble_semicircle_limit`: almost-sure semicircle limits for
  GOE ($\beta = 1$) and GUE ($\beta = 2$) and an infinite-product Gaussian witness.

## References

* Simona Diaconu, *More Limiting Distributions for Eigenvalues of Wigner Matrices*,
  arXiv:2203.08712 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix TauCeti
open scoped ComplexConjugate ENNReal NNReal Topology

namespace TauCeti.Probability

/-! ### Wigner's semicircle law: expectation, `L²`, almost-sure, and triangular-array limits -/

section WignerSemicircleLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v : ℝ≥0} {M2 M4 : ℝ} {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}

private lemma tendsto_inv_sqrt_nat_add_one :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp <|
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

/-- **Expected Stieltjes-transform convergence in Wigner's semicircle law.** Under independent
centered `L⁴(P)` off-diagonal entries of variance `v` and fourth moment `≤ M4`, and independent
`L²(P)` diagonal entries of second moment `≤ M2`, for every `z : ℂ` with `z.im ≠ 0`, the expected
empirical Stieltjes transform of `wignerMatrix ξ η (n + 1)` tends to
`resolventTransform (semicircleReal 0 v) z` as `n → ∞`. -/
theorem tendsto_integral_resolventTransform_wignerMatrix
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
        (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P)
      atTop (𝓝 (resolventTransform (semicircleReal 0 v) z)) := by
  have hM2 : 0 ≤ M2 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hη_m2 0)
  have hM4 : 0 ≤ M4 :=
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4).trans (hξ_m4 ⟨(0, 1), Nat.zero_lt_one⟩)
  have hpos {w : ℂ} (hw : 0 < w.im) :
      Tendsto (fun n ↦ ∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) w ∂P)
        atTop (𝓝 (resolventTransform (semicircleReal 0 v) w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let C : ℝ := (‖w‖ + (v : ℝ) / w.im) / w.im ^ 3 *
      (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / w.im)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using tendsto_inv_sqrt_nat_add_one.const_mul C)
    exact (PaperLib.Probability.norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le
      hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hw).trans_eq
      (show _ = C * (Real.sqrt (n + 1 : ℝ))⁻¹ by dsimp only [C]; field_simp)
  rcases hz.lt_or_gt with hlt | hgt
  · have hlim := (Complex.continuous_conj.tendsto _).comp (hpos (by simp [hlt] : 0 < (conj z).im))
    simpa only [Function.comp_def, ← integral_conj, Measure.resolventTransform_conj,
      RingHomCompTriple.comp_apply, RingHom.id_apply] using hlim
  · exact hpos hgt

/-- **`L²` Stieltjes-transform convergence in Wigner's semicircle law.** Under independent centered
`L⁴(P)` off-diagonal entries of variance `v` and fourth moment `≤ M4`, and independent `L²(P)`
diagonal entries of second moment `≤ M2`, for every `z : ℂ` with `z.im ≠ 0`, the mean-square
deviation of the empirical Stieltjes transform around `resolventTransform (semicircleReal 0 v) z`
tends to `0` as `n → ∞`. -/
theorem tendsto_integral_norm_resolventTransform_wignerMatrix_sub_sq
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2)
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ∫ ω, ‖resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
        (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z -
        resolventTransform (semicircleReal 0 v) z‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have hM2 : 0 ≤ M2 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hη_m2 0)
  have hM4 : 0 ≤ M4 :=
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4).trans (hξ_m4 ⟨(0, 1), Nat.zero_lt_one⟩)
  have hpos {w : ℂ} (hw : 0 < w.im) :
      Tendsto (fun n ↦ ∫ ω, ‖resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) w -
          resolventTransform (semicircleReal 0 v) w‖ ^ 2 ∂P) atTop (𝓝 0) := by
    let C : ℝ := (Real.sqrt 2 / w.im + (‖w‖ + (v : ℝ) / w.im) / w.im ^ 3 *
      (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / w.im)) ^ 2
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦
        PaperLib.Probability.integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le
          hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hw)
      (by simpa only [zero_mul] using tendsto_inv_nat_add_one.mul_const C)
  rcases hz.lt_or_gt with hlt | hgt
  · refine (hpos (by simp [hlt] : 0 < (conj z).im)).congr fun n ↦
      integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [Measure.resolventTransform_conj, Measure.resolventTransform_conj, ← map_sub,
      Complex.norm_conj]
  · exact hpos hgt

/-- **Almost-sure Wigner semicircle law.** Under independent centered `L⁴(P)` off-diagonal entries
of variance `v` and fourth moment `≤ M4`, and independent `L²(P)` diagonal entries of second moment
`≤ M2`, for `P`-a.e. `ω`, the empirical spectral probability measures of `wignerMatrix ξ η (n + 1)`
converge weakly on `ℝ` to `semicircleReal 0 v` as `n → ∞`. -/
theorem ae_tendsto_spectralMeasure_wignerMatrix
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (wignerMatrix ξ η (n + 1) ω).spectralMeasure
        (wignerMatrix_isHermitian ξ η ω (n + 1)))
      atTop (𝓝 ⟨semicircleReal 0 v, inferInstance⟩) := by
  refine ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform fun z hz ↦ ?_
  have hmean := tendsto_integral_resolventTransform_wignerMatrix
    hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 hz.ne'
  filter_upwards [ae_tendsto_resolventTransform_spectralMeasure_wignerMatrix_sub_mean
    (fun ij ↦ (hξ_mem ij).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hη_mem i).aestronglyMeasurable.aemeasurable) hindep hz.ne'] with ω hω
  simpa only [sub_add_cancel, zero_add, ProbabilityMeasure.coe_mk] using hω.add hmean

/-- **Bounded continuous test-function form of the almost-sure Wigner semicircle law.** Under
independent centered `L⁴(P)` off-diagonal entries of variance `v` and fourth moment `≤ M4`, and
independent `L²(P)` diagonal entries of second moment `≤ M2`, for every `f : ℝ →ᵇ ℝ`,
`(n + 1)⁻¹ * ∑ k, f (λ_k(H_{n+1}(ω))) → ∫ x, f x ∂semicircleReal 0 v` `P`-a.s. as `n → ∞`. -/
theorem ae_tendsto_sum_eigenvalues_wignerMatrix_bcf
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2)
    (f : BoundedContinuousFunction ℝ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ *
        ∑ k : Fin (n + 1), f ((wignerMatrix_isHermitian ξ η ω (n + 1)).eigenvalues k))
      atTop (𝓝 (∫ x, f x ∂semicircleReal 0 v)) := by
  filter_upwards [ae_tendsto_spectralMeasure_wignerMatrix
    hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2] with ω hω
  have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hω) f
  simp only [ProbabilityMeasure.coe_mk] at hint
  exact hint.congr fun n ↦ by
    rw [Matrix.integral_spectralMeasure, Fintype.card_fin, Nat.cast_add, Nat.cast_one, smul_eq_mul]

end WignerSemicircleLaw

section TriangularArraySemicircle

/-- **Triangular-array Wigner semicircle convergence in probability (real-valued measure form).**
For probability spaces `(Ω n, P n)` and independent Wigner entry arrays `(ξ n, η n)` with uniform
parameters `(v, M2, M4)` independent of `n`, for every `z : ℂ` with `z.im ≠ 0` and `ε > 0`,
`(P n).real {ω | ε ≤ ‖m_{L_{H_{n+1}^{(n)}(ω)}}(z) - m_{sc(0, v)}(z)‖} → 0` as `n → ∞`. -/
theorem tendsto_measureReal_resolventTransform_wignerMatrix_sub_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0} {M2 M4 : ℝ}
    {ξ : (n : ℕ) → StrictUpper → Ω n → ℂ} {η : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (fun k : StrictUpper ⊕ ℕ ↦
      Sum.elim (ξ n) (fun i ω ↦ (η n i ω : ℂ)) k) (P n))
    (hξ_mem : ∀ n ij, MemLp (ξ n ij) 4 (P n)) (hξ_mean : ∀ n ij, ∫ ω, ξ n ij ω ∂P n = 0)
    (hξ_var : ∀ n ij, ∫ ω, ‖ξ n ij ω‖ ^ 2 ∂P n = v)
    (hξ_m4 : ∀ n ij, ∫ ω, ‖ξ n ij ω‖ ^ 4 ∂P n ≤ M4)
    (hη_mem : ∀ n i, MemLp (η n i) 2 (P n)) (hη_m2 : ∀ n i, ∫ ω, η n i ω ^ 2 ∂P n ≤ M2)
    {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤
        ‖resolventTransform ((wignerMatrix (ξ n) (η n) (n + 1) ω).spectralMeasure
            (wignerMatrix_isHermitian (ξ n) (η n) ω (n + 1)) : Measure ℝ) z -
          resolventTransform (semicircleReal 0 v) z‖}) atTop (𝓝 0) := by
  have hM2 : 0 ≤ M2 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hη_m2 0 0)
  have hM4 : 0 ≤ M4 :=
    (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4).trans (hξ_m4 0 ⟨(0, 1), Nat.zero_lt_one⟩)
  have hpos {w : ℂ} (hw : 0 < w.im) :
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
          ‖resolventTransform ((wignerMatrix (ξ n) (η n) (n + 1) ω).spectralMeasure
              (wignerMatrix_isHermitian (ξ n) (η n) ω (n + 1)) : Measure ℝ) w -
            resolventTransform (semicircleReal 0 v) w‖}) atTop (𝓝 0) := by
    let C : ℝ := (Real.sqrt 2 / w.im + (‖w‖ + (v : ℝ) / w.im) / w.im ^ 3 *
      (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / w.im)) ^ 2
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [zero_mul] using tendsto_inv_nat_add_one.mul_const (C / ε ^ 2))
    let Δ (ω : Ω n) : ℝ := ‖resolventTransform
      ((wignerMatrix (ξ n) (η n) (n + 1) ω).spectralMeasure
        (wignerMatrix_isHermitian (ξ n) (η n) ω (n + 1)) : Measure ℝ) w -
      resolventTransform (semicircleReal 0 v) w‖
    have hm_lp2 := (memLp_resolventTransform_spectralMeasure_wignerMatrix
      (fun ij ↦ (hξ_mem n ij).aestronglyMeasurable.aemeasurable)
      (fun i ↦ (hη_mem n i).aestronglyMeasurable.aemeasurable) n hw.ne' (z := w) 2).sub
      (memLp_const (resolventTransform (semicircleReal 0 v) w))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (Δ ω))
      ((memLp_two_iff_integrable_sq_norm hm_lp2.aestronglyMeasurable).1 hm_lp2) (ε ^ 2)
    have hincl : {ω | ε ≤ Δ ω} ⊆ {ω | ε ^ 2 ≤ Δ ω ^ 2} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢; exact pow_le_pow_left₀ hε.le hω 2
    have hmono := measureReal_mono (μ := P n) hincl (measure_ne_top (P n) _)
    have hle1 : ε ^ 2 * (P n).real {ω | ε ≤ Δ ω} ≤ (n + 1 : ℝ)⁻¹ * C :=
      ((mul_le_mul_of_nonneg_left hmono (sq_nonneg ε)).trans hmarkov).trans
        (PaperLib.Probability.integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le
          hM2 hM4 (hindep n) (hξ_mem n) (hξ_mean n) (hξ_var n) (hξ_m4 n) (hη_mem n) (hη_m2 n) n
          hw)
    exact ((le_div_iff₀' (sq_pos_of_pos hε)).2 hle1).trans_eq (by ring)
  rcases hz.lt_or_gt with hlt | hgt
  · refine (hpos (by simp [hlt] : 0 < (conj z).im)).congr fun n ↦ ?_
    congr 2; ext ω; simp only [Measure.resolventTransform_conj, ← map_sub, Complex.norm_conj]
  · exact hpos hgt

/-- **Triangular-array Wigner semicircle convergence in probability (`ℝ≥0∞` measure form).**
Under the hypotheses of `tendsto_measureReal_resolventTransform_wignerMatrix_sub_ge`, for every
`z : ℂ` with `z.im ≠ 0` and `ε > 0`, the tail probability in `ℝ≥0∞` converges to `0`. -/
theorem tendsto_measure_resolventTransform_wignerMatrix_sub_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0} {M2 M4 : ℝ}
    {ξ : (n : ℕ) → StrictUpper → Ω n → ℂ} {η : (n : ℕ) → ℕ → Ω n → ℝ}
    (hindep : ∀ n, iIndepFun (fun k : StrictUpper ⊕ ℕ ↦
      Sum.elim (ξ n) (fun i ω ↦ (η n i ω : ℂ)) k) (P n))
    (hξ_mem : ∀ n ij, MemLp (ξ n ij) 4 (P n)) (hξ_mean : ∀ n ij, ∫ ω, ξ n ij ω ∂P n = 0)
    (hξ_var : ∀ n ij, ∫ ω, ‖ξ n ij ω‖ ^ 2 ∂P n = v)
    (hξ_m4 : ∀ n ij, ∫ ω, ‖ξ n ij ω‖ ^ 4 ∂P n ≤ M4)
    (hη_mem : ∀ n i, MemLp (η n i) 2 (P n)) (hη_m2 : ∀ n i, ∫ ω, η n i ω ^ 2 ∂P n ≤ M2)
    {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ε ≤
        ‖resolventTransform ((wignerMatrix (ξ n) (η n) (n + 1) ω).spectralMeasure
            (wignerMatrix_isHermitian (ξ n) (η n) ω (n + 1)) : Measure ℝ) z -
          resolventTransform (semicircleReal 0 v) z‖}) atTop (𝓝 0) := by
  have hreal := ENNReal.tendsto_ofReal
    (tendsto_measureReal_resolventTransform_wignerMatrix_sub_ge
      hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 hz hε)
  rw [ENNReal.ofReal_zero] at hreal; exact hreal.congr fun _ ↦ ofReal_measureReal

end TriangularArraySemicircle

/-! ### Global semicircle limit for Gaussian Orthogonal and Unitary Ensembles -/

section GaussianEnsembles

private def gaussianEnsembleBlock (β : ℕ) : StrictUpper ⊕ ℕ → Finset (ℕ × ℕ)
  | .inl ij => if β = 1 then {ij.val} else {ij.val, (ij.val.2, ij.val.1)}
  | .inr i => {(i, i)}

private lemma pairwise_disjoint_gaussianEnsembleBlock_one :
    Pairwise (Disjoint on gaussianEnsembleBlock 1) := by
  rintro (ij₁ | i₁) (ij₂ | i₂) hne <;>
    rw [Function.onFun, gaussianEnsembleBlock, gaussianEnsembleBlock]
  · rw [ite_eq_left rfl, ite_eq_left rfl, Finset.disjoint_singleton]
    exact fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
  · rw [ite_eq_left rfl, Finset.disjoint_singleton]; exact fun h ↦ ij₁.property.ne (by rw [h])
  · rw [ite_eq_left rfl, Finset.disjoint_singleton]; exact fun h ↦ ij₂.property.ne (by rw [← h])
  · rw [Finset.disjoint_singleton]; exact fun h ↦ hne (congrArg Sum.inr (Prod.mk.inj h).1)

private lemma pairwise_disjoint_gaussianEnsembleBlock_two :
    Pairwise (Disjoint on gaussianEnsembleBlock 2) := by
  rintro (⟨⟨a₁, b₁⟩, h₁⟩ | i₁) (⟨⟨a₂, b₂⟩, h₂⟩ | i₂) hne <;>
    rw [Function.onFun, gaussianEnsembleBlock, gaussianEnsembleBlock]
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.disjoint_left, Finset.mem_insert,
      Finset.mem_singleton]
    rintro ⟨x, y⟩ (hxy | hxy) (hxy' | hxy') <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy'
    · exact hne rfl
    · dsimp at h₁ h₂; omega
    · dsimp at h₁ h₂; omega
    · exact hne rfl
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.disjoint_singleton_right, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; dsimp at h₁; omega
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]; dsimp at h₂; omega
  · rw [Finset.disjoint_singleton]; exact fun h ↦ hne (congrArg Sum.inr (Prod.mk.inj h).1)

private lemma standard_gaussian_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    MemLp X 4 P ∧ MemLp X 2 P ∧ (∫ ω, X ω ∂P = 0) ∧
      (∫ ω, X ω ^ 2 ∂P = 1) ∧ (∫ ω, X ω ^ 4 ∂P = 3) :=
  ⟨hX.memLp (memLp_id_gaussianReal' 4 (by norm_num)),
    hX.memLp (memLp_id_gaussianReal' 2 (by norm_num)),
    by rw [hX.integral_eq, integral_id_gaussianReal],
    by simpa [Function.comp_def] using (hX.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (by fun_prop)).trans (by simpa using integral_sq_gaussianReal 0 1),
    by simpa [Function.comp_def] using (hX.integral_comp (f := fun x : ℝ ↦ x ^ 4)
      (by fun_prop)).trans (by simpa using integral_sub_pow_four_gaussianReal 0 1)⟩

private lemma complex_gaussian_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hind : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    MemLp (fun ω ↦ ((X ω : ℂ) + Complex.I * Y ω) / (Real.sqrt 2 : ℝ)) 4 P ∧
      (∫ ω, ((X ω : ℂ) + Complex.I * Y ω) / (Real.sqrt 2 : ℝ) ∂P = 0) ∧
      (∫ ω, ‖((X ω : ℂ) + Complex.I * Y ω) / (Real.sqrt 2 : ℝ)‖ ^ 2 ∂P = 1) ∧
      (∫ ω, ‖((X ω : ℂ) + Complex.I * Y ω) / (Real.sqrt 2 : ℝ)‖ ^ 4 ∂P ≤ 2) := by
  let Z : Ω → ℂ := fun ω ↦ ((X ω : ℂ) + Complex.I * Y ω) / (Real.sqrt 2 : ℝ)
  change MemLp Z 4 P ∧ (∫ ω, Z ω ∂P = 0) ∧ (∫ ω, ‖Z ω‖ ^ 2 ∂P = 1) ∧ (∫ ω, ‖Z ω‖ ^ 4 ∂P ≤ 2)
  obtain ⟨hXm4, hXm2, hXmean, hXsq, hX4⟩ := standard_gaussian_moments hX
  obtain ⟨hYm4, hYm2, hYmean, hYsq, hY4⟩ := standard_gaussian_moments hY
  have hZm4 : MemLp Z 4 P :=
    ((hXm4.ofReal.add (hYm4.ofReal.const_mul Complex.I)).mul_const
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹).ae_eq (.of_forall fun ω ↦ by
        change ((X ω : ℂ) + Complex.I * Y ω) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = Z ω
        rw [← div_eq_mul_inv])
  have hZmean : ∫ ω, Z ω ∂P = 0 := by
    dsimp only [Z]
    rw [integral_div, integral_add (f := fun ω ↦ (X ω : ℂ)) (g := fun ω ↦ Complex.I * (Y ω : ℂ))
      (hXm2.integrable one_le_two).ofReal ((hYm2.integrable one_le_two).ofReal.const_mul Complex.I),
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hXmean, hYmean]; simp
  have hnorm_sq (ω : Ω) : ‖Z ω‖ ^ 2 = (X ω ^ 2 + Y ω ^ 2) / 2 := by
    simpa [Z] using Complex.norm_sq_add_I_mul_div_sqrt_two (X ω) (Y ω)
  have hiX2 : Integrable (fun ω ↦ X ω ^ 2) P := hXm2.integrable_sq
  have hiY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hYm2.integrable_sq
  have hZsq : ∫ ω, ‖Z ω‖ ^ 2 ∂P = 1 := by
    simp_rw [hnorm_sq]; rw [integral_div, integral_add hiX2 hiY2, hXsq, hYsq]; norm_num
  refine ⟨hZm4, hZmean, hZsq, ?_⟩
  let _ : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hmX2 : MemLp (fun ω ↦ X ω ^ 2) 2 P :=
    (hXm4.fun_mul hXm4).ae_eq (.of_forall fun _ ↦ (sq _).symm)
  have hmY2 : MemLp (fun ω ↦ Y ω ^ 2) 2 P :=
    (hYm4.fun_mul hYm4).ae_eq (.of_forall fun _ ↦ (sq _).symm)
  have hiX4 : Integrable (fun ω ↦ X ω ^ 4) P :=
    hmX2.integrable_sq.congr (.of_forall fun _ ↦ by dsimp only; ring)
  have hiY4 : Integrable (fun ω ↦ Y ω ^ 4) P :=
    hmY2.integrable_sq.congr (.of_forall fun _ ↦ by dsimp only; ring)
  have hiXY2 : Integrable (fun ω ↦ X ω ^ 2 * Y ω ^ 2) P := hmX2.integrable_mul hmY2
  have hind_sq := hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  change IndepFun (fun ω ↦ X ω ^ 2) (fun ω ↦ Y ω ^ 2) P at hind_sq
  have hnorm4 (ω : Ω) : ‖Z ω‖ ^ 4 = ((X ω ^ 4 + 2 * (X ω ^ 2 * Y ω ^ 2)) + Y ω ^ 4) / 4 := by
    calc ‖Z ω‖ ^ 4 = (‖Z ω‖ ^ 2) ^ 2 := by ring
      _ = ((X ω ^ 4 + 2 * (X ω ^ 2 * Y ω ^ 2)) + Y ω ^ 4) / 4 := by rw [hnorm_sq]; ring
  simp_rw [hnorm4]
  rw [integral_div, integral_add (f := fun ω ↦ X ω ^ 4 + 2 * (X ω ^ 2 * Y ω ^ 2))
      (hiX4.add (hiXY2.const_mul 2)) hiY4,
    integral_add (f := fun ω ↦ X ω ^ 4) hiX4 (hiXY2.const_mul 2), integral_const_mul,
    hind_sq.integral_fun_mul_eq_mul_integral hiX2.aestronglyMeasurable hiY2.aestronglyMeasurable,
    hX4, hY4, hXsq, hYsq]; norm_num

private lemma gaussianEnsemble_one_eq_wigner {Ω : Type*} (g : ℕ × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gaussianEnsemble 1 n (fun p ↦ g (p.1.val, p.2.val) ω) =
      wignerMatrix (fun ij ω' ↦ (g ij.val ω' : ℂ))
        (fun i ω' ↦ Real.sqrt 2 * g (i, i) ω') n ω := by
  ext i j; rcases lt_trichotomy i.val j.val with h | h | h
  · rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl h, wignerMatrix_apply_of_lt _ _ _ h]
  · obtain rfl := Fin.ext h
    rw [gaussianEnsemble_apply_self_of_eq_one _ rfl, wignerMatrix_apply_self]
  · rw [gaussianEnsemble_apply_of_gt_of_eq_one _ rfl h, wignerMatrix_apply_of_gt _ _ _ h]
    simp [Complex.conj_ofReal]

private lemma gaussianEnsemble_two_eq_wigner {Ω : Type*} (g : ℕ × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gaussianEnsemble 2 n (fun p ↦ g (p.1.val, p.2.val) ω) =
      wignerMatrix (fun ij ω' ↦ ((g ij.val ω' : ℂ) + Complex.I * g (ij.val.2, ij.val.1) ω') /
        (Real.sqrt 2 : ℝ)) (fun i ω' ↦ g (i, i) ω') n ω := by
  ext i j; have h2 : (2 : ℕ) ≠ 1 := by decide
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [gaussianEnsemble_apply_of_lt_of_ne_one _ h2 h, wignerMatrix_apply_of_lt _ _ _ h]
  · obtain rfl := Fin.ext h
    rw [gaussianEnsemble_apply_self_of_ne_one _ h2, wignerMatrix_apply_self]
  · rw [gaussianEnsemble_apply_of_gt_of_ne_one _ h2 h, wignerMatrix_apply_of_gt _ _ _ h]
    simp [RCLike.star_def, Complex.conj_ofReal, sub_eq_add_neg]

/-- **Almost-sure semicircle limit for the Gaussian Orthogonal Ensemble (`β = 1`).** For an array
`g : ℕ × ℕ → Ω → ℝ` of mutually independent `N(0, 1)` random variables, the empirical spectral
measures of `gaussianEnsemble 1 (n + 1)` converge weakly `P`-a.s. to `semicircleReal 0 1`. -/
theorem ae_tendsto_spectralMeasure_gaussianEnsemble_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ × ℕ → Ω → ℝ} (hindep : iIndepFun g P)
    (hg : ∀ p, HasLaw (g p) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
        (gaussianEnsemble 1 (n + 1) (fun p ↦ g (p.1.val, p.2.val) ω)).spectralMeasure
          (isHermitian_gaussianEnsemble 1 (n + 1) _))
      atTop (𝓝 ⟨semicircleReal 0 1, inferInstance⟩) := by
  let ξ : StrictUpper → Ω → ℂ := fun ij ω ↦ (g ij.val ω : ℂ)
  let η : ℕ → Ω → ℝ := fun i ω ↦ Real.sqrt 2 * g (i, i) ω
  have hblk := hindep.finsets_comp (fun p ↦ (hg p).aemeasurable) (gaussianEnsembleBlock 1)
    pairwise_disjoint_gaussianEnsembleBlock_one
  let φ : (k : StrictUpper ⊕ ℕ) → (gaussianEnsembleBlock 1 k → ℝ) → ℂ
    | .inl ij => fun u ↦ (u ⟨ij.val, by simp [gaussianEnsembleBlock]⟩ : ℂ)
    | .inr i => fun u ↦ ((Real.sqrt 2 * u ⟨(i, i), by simp [gaussianEnsembleBlock]⟩ : ℝ) : ℂ)
  have hφ : ∀ k, Measurable (φ k) := by
    rintro (ij | i)
    · exact Complex.measurable_ofReal.comp (measurable_pi_apply _)
    · exact Complex.measurable_ofReal.comp (measurable_const.mul (measurable_pi_apply _))
  have hindep_w : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P :=
    (hblk.comp φ hφ).congr fun k ↦ .of_forall fun _ ↦ by cases k <;> rfl
  have hgm := fun p ↦ standard_gaussian_moments (hg p)
  have hξ_mean (ij : StrictUpper) : ∫ ω, ξ ij ω ∂P = 0 := by
    dsimp only [ξ]; rw [integral_complex_ofReal, (hgm ij.val).2.2.1, Complex.ofReal_zero]
  have hξ_var (ij : StrictUpper) : ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = ((1 : ℝ≥0) : ℝ) := by
    dsimp only [ξ]; simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, NNReal.coe_one]
    exact (hgm ij.val).2.2.2.1
  have hξ_m4 (ij : StrictUpper) : ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ 3 := by
    dsimp only [ξ]
    have h4 (ω : Ω) : ‖(g ij.val ω : ℂ)‖ ^ 4 = g ij.val ω ^ 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |g ij.val ω| ^ 4 = (|g ij.val ω| ^ 2) ^ 2 := by ring
        _ = g ij.val ω ^ 4 := by rw [sq_abs]; ring
    simp_rw [h4]; exact (hgm ij.val).2.2.2.2.le
  have hη_m2 (i : ℕ) : ∫ ω, η i ω ^ 2 ∂P ≤ 2 := by
    dsimp only [η]
    simp_rw [mul_pow, Real.sq_sqrt zero_le_two, integral_const_mul, (hgm (i, i)).2.2.2.1]; norm_num
  filter_upwards [ae_tendsto_spectralMeasure_wignerMatrix
    hindep_w (fun ij ↦ (hgm ij.val).1.ofReal) hξ_mean hξ_var hξ_m4
    (fun i ↦ (hgm (i, i)).2.1.const_mul (Real.sqrt 2)) hη_m2] with ω hω
  exact hω.congr fun n ↦ spectralMeasure_eq_of_charpoly_eq _ _
    (congrArg Matrix.charpoly (gaussianEnsemble_one_eq_wigner g (n + 1) ω).symm)

/-- **Almost-sure semicircle limit for the Gaussian Unitary Ensemble (`β = 2`).** For an array
`g : ℕ × ℕ → Ω → ℝ` of mutually independent `N(0, 1)` random variables, the empirical spectral
measures of `gaussianEnsemble 2 (n + 1)` converge weakly `P`-a.s. to `semicircleReal 0 1`. -/
theorem ae_tendsto_spectralMeasure_gaussianEnsemble_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ × ℕ → Ω → ℝ} (hindep : iIndepFun g P)
    (hg : ∀ p, HasLaw (g p) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
        (gaussianEnsemble 2 (n + 1) (fun p ↦ g (p.1.val, p.2.val) ω)).spectralMeasure
          (isHermitian_gaussianEnsemble 2 (n + 1) _))
      atTop (𝓝 ⟨semicircleReal 0 1, inferInstance⟩) := by
  let ξ : StrictUpper → Ω → ℂ := fun ij ω ↦
    ((g ij.val ω : ℂ) + Complex.I * g (ij.val.2, ij.val.1) ω) / (Real.sqrt 2 : ℝ)
  let η : ℕ → Ω → ℝ := fun i ω ↦ g (i, i) ω
  have hblk := hindep.finsets_comp (fun p ↦ (hg p).aemeasurable) (gaussianEnsembleBlock 2)
    pairwise_disjoint_gaussianEnsembleBlock_two
  let φ : (k : StrictUpper ⊕ ℕ) → (gaussianEnsembleBlock 2 k → ℝ) → ℂ
    | .inl ij => fun u ↦ ((u ⟨ij.val, by simp [gaussianEnsembleBlock]⟩ : ℂ) +
        Complex.I * u ⟨(ij.val.2, ij.val.1), by simp [gaussianEnsembleBlock]⟩) / (Real.sqrt 2 : ℝ)
    | .inr i => fun u ↦ (u ⟨(i, i), by simp [gaussianEnsembleBlock]⟩ : ℂ)
  have hφ : ∀ k, Measurable (φ k) := by
    rintro (ij | i)
    · exact ((Complex.measurable_ofReal.comp (measurable_pi_apply _)).add
        (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_pi_apply _)))).div_const _
    · exact Complex.measurable_ofReal.comp (measurable_pi_apply _)
  have hindep_w : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P :=
    (hblk.comp φ hφ).congr fun k ↦ .of_forall fun _ ↦ by cases k <;> rfl
  have hcm (ij : StrictUpper) := complex_gaussian_moments
    (hindep.indepFun fun h : ij.val = (ij.val.2, ij.val.1) ↦ ij.property.ne (Prod.mk.inj h).1)
    (hg ij.val) (hg (ij.val.2, ij.val.1))
  have hgm := fun i ↦ standard_gaussian_moments (hg (i, i))
  have hξ_var (ij : StrictUpper) : ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = ((1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_one]; exact (hcm ij).2.2.1
  filter_upwards [ae_tendsto_spectralMeasure_wignerMatrix
    hindep_w (fun ij ↦ (hcm ij).1) (fun ij ↦ (hcm ij).2.1) hξ_var (fun ij ↦ (hcm ij).2.2.2)
    (fun i ↦ (hgm i).2.1) (fun i ↦ (hgm i).2.2.2.1.le)] with ω hω
  exact hω.congr fun n ↦ spectralMeasure_eq_of_charpoly_eq _ _
    (congrArg Matrix.charpoly (gaussianEnsemble_two_eq_wigner g (n + 1) ω).symm)

/-- **Unconditional non-vacuity witness for GOE and GUE semicircle convergence.** On `ℕ × ℕ → ℝ`
with `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)`, coordinate projections form mutually
independent `N(0, 1)` variables whose GOE (`β = 1`) and GUE (`β = 2`) empirical spectral measures
both converge weakly almost surely to `semicircleReal 0 1`. -/
theorem exists_gaussianEnsemble_semicircle_limit :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (g : ℕ × ℕ → Ω → ℝ),
      iIndepFun g P ∧ (∀ p, HasLaw (g p) (gaussianReal 0 1) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦
          (gaussianEnsemble 1 (n + 1) (fun p ↦ g (p.1.val, p.2.val) ω)).spectralMeasure
            (isHermitian_gaussianEnsemble 1 (n + 1) _))
        atTop (𝓝 ⟨semicircleReal 0 1, inferInstance⟩)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦
          (gaussianEnsemble 2 (n + 1) (fun p ↦ g (p.1.val, p.2.val) ω)).spectralMeasure
            (isHermitian_gaussianEnsemble 2 (n + 1) _))
        atTop (𝓝 ⟨semicircleReal 0 1, inferInstance⟩)) := by
  let P : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1
  let g : ℕ × ℕ → (ℕ × ℕ → ℝ) → ℝ := fun p ω ↦ ω p
  have hindep : iIndepFun g P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hg (p : ℕ × ℕ) : HasLaw (g p) (gaussianReal 0 1) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1) p).hasLaw
  exact ⟨ℕ × ℕ → ℝ, inferInstance, inferInstance, P, inferInstance, g, hindep, hg,
    ae_tendsto_spectralMeasure_gaussianEnsemble_one hindep hg,
    ae_tendsto_spectralMeasure_gaussianEnsemble_two hindep hg⟩

end GaussianEnsembles

end TauCeti.Probability

end
