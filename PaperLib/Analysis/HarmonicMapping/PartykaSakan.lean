module

public import PaperLib.Analysis.HarmonicMapping.Colonna
public import PaperLib.Analysis.HarmonicMapping.Elliptic
public import Mathlib.Analysis.Complex.Poisson
public import TauCeti.Analysis.Fourier.AbsolutelyContinuous

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.Quasiconformal.PartykaSakan.BiLipschitzBounds
import TauCeti.Analysis.Complex.Poisson.Series
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Partyka--Sakan Boundary Bi-Lipschitz Theorem and Fourier--Poisson Coefficient Infrastructure

This module develops analytic power-series and Fourier--Poisson coefficient infrastructure on the
unit disk, positive and hypothesis-sharpness witnesses, and the boundary bi-Lipschitz theorem for
$K$-quasiconformal harmonic self-mappings of the unit disk due to Partyka and Sakan (2007) and
Kalaj (2008), proved directly under standard Lean axioms.

## Main declarations

* `Complex.partykaSakanLowerBound`, `Complex.partykaSakanUpperBound`: quantitative boundary
  derivative lower bound $2^{5(1 - K^2)/2} / (K^2 + K - 1)^K$ and upper bound
  $K^{3K} 2^{5(K - K^{-1})/2}$ for $K \ge 1$, together with normalization at $K = 1$ and
  order estimates.
* `Complex.hasFPowerSeriesOnBall_ofScalars_of_forall_mem_ball_hasSum`,
  `Complex.analyticOnNhd_of_forall_mem_ball_hasSum`,
  `Complex.iteratedDeriv_eq_factorial_mul_of_hasSum`,
  `Complex.eq_coeff_of_hasSum_ball`: scalar power-series analyticity and coefficient uniqueness on
  open disks `Metric.ball 0 R`.
* `Complex.fourierCoeffOn_eq_of_circleAverage_poissonKernel_eq_add_conj`,
  `Complex.nat_abs_mul_norm_fourierCoeffOn_le`: exact Fourier--Poisson identification for harmonic
  decompositions $h + \overline{g}$ represented by the Poisson integral of a continuous boundary
  map, and integration-by-parts bounds for absolutely continuous periodic boundary data.
* `Complex.exists_partykaSakan_boundary_id`,
  `Complex.not_exists_partykaSakan_boundary_two_mul_id`,
  `Complex.not_exists_partykaSakan_boundary_scaledDiskAut_neg_half`: base-case and
  hypothesis-sharpness witnesses verifying the role of both the unit-disk self-map condition and
  the origin normalization $f(0) = 0$.
* `Complex.partykaSakan_quasiconformalHarmonic_boundary_biLipschitz`: boundary homeomorphism
  extension, Poisson representation, absolute continuity, and almost-everywhere bi-Lipschitz
  boundary derivative estimates for $K$-quasiconformal harmonic self-mappings of `Metric.ball 0 1`
  fixing `0`.
* `Complex.norm_add_conj_series_coeffs_le_of_isQuasiconformalHarmonicOn_ball`: coefficient bound
  $|a_n|, |b_n| \le \mathrm{upperBound}(K) / n$ for $K$-quasiconformal harmonic self-mappings
  $f = h + \overline{g}$ of the unit disk with $h(0) = g(0) = 0$.

## References

* Vasudevarao Allu, Rohit Kumar, *Landau-Bloch type theorem for elliptic and $K$-quasiregular
  harmonic mappings*, arXiv:2212.09021 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal Topology

/-! ### Partyka--Sakan quantitative distortion bounds (standard Lean axioms only) -/

section PartykaSakanConstants

/-- Quantitative lower boundary-derivative distortion constant of Partyka and Sakan (2007) for a
$K$-quasiconformal harmonic self-mapping of the unit disk fixing the origin:
$2^{5(1 - K^2)/2} / (K^2 + K - 1)^K$. -/
@[expose] noncomputable def partykaSakanLowerBound (K : ℝ) : ℝ :=
  (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) / (K ^ 2 + K - 1) ^ K

/-- Explicit formula for `Complex.partykaSakanLowerBound`. -/
lemma partykaSakanLowerBound_def (K : ℝ) :
    partykaSakanLowerBound K = (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) / (K ^ 2 + K - 1) ^ K := rfl

/-- Quantitative upper boundary-derivative distortion constant of Partyka--Sakan (2007) and
Kalaj (2008) for a $K$-quasiconformal harmonic self-mapping of the unit disk fixing the origin:
$K^{3K} 2^{5(K - K^{-1})/2}$. -/
@[expose] noncomputable def partykaSakanUpperBound (K : ℝ) : ℝ :=
  K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - K⁻¹) / 2)

/-- Explicit formula for `Complex.partykaSakanUpperBound`. -/
lemma partykaSakanUpperBound_def (K : ℝ) :
    partykaSakanUpperBound K = K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - K⁻¹) / 2) := rfl

/-- Normalization of `partykaSakanLowerBound` at the conformal case `K = 1`. -/
@[simp]
theorem partykaSakanLowerBound_one : partykaSakanLowerBound 1 = 1 := by
  rw [partykaSakanLowerBound_def]
  norm_num

/-- Normalization of `partykaSakanUpperBound` at the conformal case `K = 1`. -/
@[simp]
theorem partykaSakanUpperBound_one : partykaSakanUpperBound 1 = 1 := by
  rw [partykaSakanUpperBound_def]
  norm_num

/-- For `1 ≤ K`, `partykaSakanLowerBound K` is strictly positive. -/
theorem partykaSakanLowerBound_pos {K : ℝ} (hK : 1 ≤ K) : 0 < partykaSakanLowerBound K := by
  rw [partykaSakanLowerBound_def]
  have hbase : 0 < K ^ 2 + K - 1 := by nlinarith
  exact div_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos hbase K)

/-- For `1 ≤ K`, `partykaSakanLowerBound K ≤ 1`. -/
theorem partykaSakanLowerBound_le_one {K : ℝ} (hK : 1 ≤ K) : partykaSakanLowerBound K ≤ 1 := by
  rw [partykaSakanLowerBound_def]
  have hbase : 1 ≤ K ^ 2 + K - 1 := by nlinarith
  have hden : 1 ≤ (K ^ 2 + K - 1) ^ K := Real.one_le_rpow hbase (by linarith)
  have hexp : 5 * (1 - K ^ 2) / 2 ≤ 0 := by nlinarith
  have hnum : (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) ≤ 1 := by
    calc
      (2 : ℝ) ^ (5 * (1 - K ^ 2) / 2) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 := Real.rpow_zero 2
  exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)

/-- For `1 ≤ K`, `1 ≤ partykaSakanUpperBound K`. -/
theorem one_le_partykaSakanUpperBound {K : ℝ} (hK : 1 ≤ K) : 1 ≤ partykaSakanUpperBound K := by
  rw [partykaSakanUpperBound_def]
  have hKpos : 0 < K := by linarith
  have h1 : 1 ≤ K ^ (3 * K) := Real.one_le_rpow hK (by linarith)
  have hinv : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hexp : 0 ≤ 5 * (K - K⁻¹) / 2 := by linarith
  have h2 : 1 ≤ (2 : ℝ) ^ (5 * (K - K⁻¹) / 2) :=
    Real.one_le_rpow (by norm_num) hexp
  calc
    (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ K ^ (3 * K) * (2 : ℝ) ^ (5 * (K - K⁻¹) / 2) := mul_le_mul h1 h2 zero_le_one (by positivity)

end PartykaSakanConstants

/-! ### Scalar power series analyticity and coefficient uniqueness on open disks (standard Lean
  axioms only) -/

section ScalarPowerSeries

/-- Any function represented pointwise on `Metric.ball 0 R` (`0 < R`) by a complex scalar power
series `∑' n, c n * z ^ n` admits `FormalMultilinearSeries.ofScalars ℂ c` as its formal power
series on `Metric.eball 0 (ENNReal.ofReal R)`. -/
theorem hasFPowerSeriesOnBall_ofScalars_of_forall_mem_ball_hasSum {h : ℂ → ℂ} {c : ℕ → ℂ}
    {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z)) :
    HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr_le : ENNReal.ofReal R ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr_lt ↦ ?_
    induction r with
    | top => exact absurd hr_lt (not_lt_of_ge le_top)
    | coe r =>
      have hrR : (r : ℝ) < R := by
        simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal hR.le] using
          ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr_lt
      have hz_mem : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
        exact hrR
      have hsum := hh ((r : ℝ) : ℂ) hz_mem
      have htend : Tendsto (fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ c n * ((r : ℝ) : ℂ) ^ n) atTop (𝓝 0) :=
          hsum.summable.tendsto_atTop_zero
        have hnorm0 : Tendsto (fun n : ℕ ↦ ‖c n * ((r : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
          simpa using h0.norm
        refine hnorm0.congr fun n ↦ ?_
        rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg r.coe_nonneg]
      exact p.le_radius_of_tendsto htend
  refine ⟨hr_le, ENNReal.ofReal_pos.mpr hR, ?_⟩
  intro y hy
  have hy_ball : y ∈ ball (0 : ℂ) R := by
    simpa [Metric.mem_eball, mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hR] using hy
  rw [zero_add]
  have hsum := hh y hy_ball
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Any function represented pointwise on `Metric.ball 0 R` (`0 < R`) by `∑' n, c n * z ^ n` is
complex-analytic on `Metric.ball 0 R`. -/
theorem analyticOnNhd_of_forall_mem_ball_hasSum {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z)) :
    AnalyticOnNhd ℂ h (ball (0 : ℂ) R) := by
  have hp := hasFPowerSeriesOnBall_ofScalars_of_forall_mem_ball_hasSum hR hh
  intro z hz
  have he : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    simpa [Metric.mem_eball, mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hR] using hz
  exact hp.analyticAt_of_mem he

/-- A function represented on `Metric.ball 0 R` (`0 < R`) by `∑' n, a (n + 1) * z ^ (n + 1)` is
complex-analytic on `Metric.ball 0 R` and vanishes at `0`. -/
theorem analyticOnNhd_of_forall_mem_ball_hasSum_succ {h : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (hR : 0 < R)
    (hh : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z)) :
    AnalyticOnNhd ℂ h (ball (0 : ℂ) R) ∧ h 0 = 0 := by
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else a n
  have hhc : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z) := by
    intro z hz
    rw [← hasSum_nat_add_iff' 1]
    have hshift : (fun n : ℕ ↦ c (n + 1) * z ^ (n + 1)) = fun n : ℕ ↦ a (n + 1) * z ^ (n + 1) := by
      ext n
      simp [c]
    have h0 : Finset.sum (Finset.range 1) (fun n : ℕ ↦ c n * z ^ n) = 0 := by
      simp [c]
    rw [hshift, h0, sub_zero]
    exact hh z hz
  have hzero : h 0 = 0 := by
    have h0 := hh 0 (mem_ball_self hR)
    have hconst0 : (fun n : ℕ ↦ a (n + 1) * (0 : ℂ) ^ (n + 1)) = 0 := by
      ext n
      simp
    rw [hconst0] at h0
    exact HasSum.unique h0 hasSum_zero
  exact ⟨analyticOnNhd_of_forall_mem_ball_hasSum hR hhc, hzero⟩

/-- If `h` is represented pointwise on `Metric.ball 0 R` (`0 < R`) by `∑' n, c n * z ^ n`, then
its `n`-th complex iterated derivative at the origin equals `n! * c n`. -/
theorem iteratedDeriv_eq_factorial_mul_of_hasSum {h : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z)) (n : ℕ) :
    iteratedDeriv n h 0 = (n.factorial : ℂ) * c n := by
  have hp := hasFPowerSeriesOnBall_ofScalars_of_forall_mem_ball_hasSum hR hh
  have hfac := hp.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  exact hfac.symm

/-- Uniqueness of scalar power-series coefficients on `Metric.ball 0 R` (`0 < R`). -/
theorem eq_coeff_of_hasSum_ball {h : ℂ → ℂ} {c d : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ c n * z ^ n) (h z))
    (hd : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ d n * z ^ n) (h z)) (n : ℕ) :
    c n = d n := by
  have hc1 := iteratedDeriv_eq_factorial_mul_of_hasSum hR hc n
  have hd1 := iteratedDeriv_eq_factorial_mul_of_hasSum hR hd n
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfac_ne (hc1.symm.trans hd1)

end ScalarPowerSeries

/-! ### Fourier--Poisson coefficient identification and integration by parts (standard Lean axioms
  only) -/

section FourierPoissonBridge

private lemma continuousOn_comp_circleMap_of_continuousOn_sphere {E : Type*} [TopologicalSpace E]
    {F : ℂ → E} (hF : ContinuousOn F (sphere (0 : ℂ) 1)) :
    Continuous (fun θ : ℝ ↦ F (circleMap 0 1 θ)) :=
  continuousOn_univ.mp
    (hF.comp (continuous_circleMap 0 1).continuousOn fun θ _ ↦ circleMap_mem_sphere 0 zero_le_one θ)

private lemma norm_fourierCoeffOn_le_of_continuousOn {F : ℂ → ℂ}
    (hF_cont : Continuous (fun θ : ℝ ↦ F (circleMap 0 1 θ))) :
    ∃ M ≥ 0, ∀ k : ℤ,
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ F (circleMap 0 1 θ)) k‖ ≤ M := by
  obtain ⟨θ₀, _, hθ₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hF_cont.norm.continuousOn
  exact ⟨‖F (circleMap 0 1 θ₀)‖, norm_nonneg _, fun k ↦
    TauCeti.norm_fourierCoeffOn_le Real.two_pi_pos
      (fun θ hθ ↦ hθ₀ (Ioc_subset_Icc_self hθ)) k⟩

private lemma fourier_circleMap_div_pow (z : ℂ) (n : ℕ) (θ : ℝ) :
    (z / circleMap 0 1 θ) ^ (n + 1) =
      z ^ (n + 1) * AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) := by
  have h2pi : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hcircle : circleMap (0 : ℂ) 1 θ = Complex.exp ((θ : ℂ) * I) := by
    simp [circleMap]
  have hfour : AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) =
      Complex.exp (-(((n + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    field_simp [h2pi]
  rw [hcircle, hfour, div_eq_mul_inv, ← Complex.exp_neg, mul_pow, ← exp_natCast_mul]
  congr 2
  ring

private lemma poissonKernel_circleMap_sub_one_eq_hasSum
    {F : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hF_cont : Continuous (fun θ : ℝ ↦ F (circleMap 0 1 θ))) :
    HasSum
      (fun n : ℕ ↦
        Real.circleAverage (fun ζ ↦
          (((z / ζ) ^ (n + 1) + conj ((z / ζ) ^ (n + 1))) * F ζ)) 0 1)
      (Real.circleAverage (fun ζ ↦ (poissonKernel 0 z ζ - 1 : ℝ) • F ζ) 0 1) := by
  obtain ⟨θ₀, _, hθ₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) hF_cont.norm.continuousOn
  set M : ℝ := ‖F (circleMap 0 1 θ₀)‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hnorm_z : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let u : ℕ → ℝ → ℂ := fun n θ ↦
    ((z / circleMap 0 1 θ) ^ (n + 1) + conj ((z / circleMap 0 1 θ) ^ (n + 1))) *
      F (circleMap 0 1 θ)
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ 2 * ‖z‖ ^ (n + 1) * M
  have h_meas : ∀ n : ℕ, AEStronglyMeasurable (u n)
      (volume.restrict (Set.uIoc 0 (2 * π))) := by
    intro n
    have hcont_n : Continuous (u n) := by
      have hne : ∀ θ : ℝ, circleMap (0 : ℂ) 1 θ ≠ 0 := fun θ ↦ circleMap_ne_center one_ne_zero
      refine (Continuous.add ?_ (Complex.conjCLE.continuous.comp ?_)).mul hF_cont
      · exact ((continuous_const.div (continuous_circleMap 0 1) hne).pow (n + 1))
      · exact ((continuous_const.div (continuous_circleMap 0 1) hne).pow (n + 1))
    exact hcont_n.aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.uIoc 0 (2 * π) →
      ‖u n θ‖ ≤ bound n θ := by
    intro n
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
    have hmem : θ ∈ Icc (0 : ℝ) (2 * π) := Ioc_subset_Icc_self hθ
    have hF_le : ‖F (circleMap 0 1 θ)‖ ≤ M := hθ₀ hmem
    have hdiv_norm : ‖z / circleMap 0 1 θ‖ = ‖z‖ := by
      rw [norm_div, norm_circleMap_zero, abs_one, div_one]
    have hpow_norm : ‖(z / circleMap 0 1 θ) ^ (n + 1)‖ = ‖z‖ ^ (n + 1) := by
      rw [norm_pow, hdiv_norm]
    calc
      ‖u n θ‖ = ‖(z / circleMap 0 1 θ) ^ (n + 1) + conj ((z / circleMap 0 1 θ) ^ (n + 1))‖ *
          ‖F (circleMap 0 1 θ)‖ := norm_mul _ _
      _ ≤ (‖(z / circleMap 0 1 θ) ^ (n + 1)‖ + ‖conj ((z / circleMap 0 1 θ) ^ (n + 1))‖) *
          M := mul_le_mul (norm_add_le _ _) hF_le (norm_nonneg _) (by positivity)
      _ = 2 * ‖z‖ ^ (n + 1) * M := by
            rw [Complex.norm_conj, hpow_norm]
            ring
  have h_summable : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.uIoc 0 (2 * π) →
      Summable fun n : ℕ ↦ bound n θ := by
    filter_upwards with θ _
    have hgeom : Summable fun n : ℕ ↦ ‖z‖ ^ n :=
      summable_geometric_of_lt_one (norm_nonneg z) hnorm_z
    have hshift : Summable fun n : ℕ ↦ ‖z‖ ^ (n + 1) := by
      simpa only [pow_succ] using hgeom.mul_right ‖z‖
    simpa [bound, mul_assoc] using (hshift.mul_left 2).mul_right M
  have h_int : IntervalIntegrable (fun θ : ℝ ↦ ∑' n : ℕ, bound n θ) volume 0 (2 * π) := by
    dsimp only [bound]
    exact intervalIntegrable_const
  have h_lim : ∀ᵐ θ : ℝ ∂volume, θ ∈ Set.uIoc 0 (2 * π) →
      HasSum (fun n : ℕ ↦ u n θ) ((poissonKernel 0 z (circleMap 0 1 θ) - 1 : ℝ) •
        F (circleMap 0 1 θ)) := by
    filter_upwards with θ _
    have hlt : ‖z - 0‖ < ‖circleMap (0 : ℂ) 1 θ - 0‖ := by
      simpa [norm_circleMap_zero] using hnorm_z
    have hpk := TauCeti.hasSum_poissonKernel hlt
    let L : ℝ →L[ℝ] ℂ :=
      ((ContinuousLinearMap.mul ℝ ℂ).flip (F (circleMap 0 1 θ))).comp Complex.ofRealCLM
    have hL := L.hasSum hpk
    refine (hL.congr_fun fun n ↦ ?_).trans_eq ?_
    · dsimp [L, u]
      simp only [sub_zero, ofReal_mul, ofReal_ofNat, Complex.add_conj]
    · dsimp [L]
  have hsum_int := intervalIntegral.hasSum_integral_of_dominated_convergence bound h_meas h_bound
    h_summable h_int h_lim
  let Sclm : ℂ →L[ℝ] ℂ := ((2 * π)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hsum_scaled := Sclm.hasSum hsum_int
  refine hsum_scaled.congr_fun (fun n ↦ ?_) |>.trans_eq ?_
  · rw [Real.circleAverage_def]
    rfl
  · rw [Real.circleAverage_def]
    rfl

private lemma fourierCoeffOn_two_pi_eq (Φ : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos Φ k =
      (((2 * π)⁻¹ : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..2 * π, AddCircle.fourier (-k) (θ : AddCircle (2 * π)) * Φ θ := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul]
  refine congrArg ((((2 * π)⁻¹ : ℝ) : ℂ) * ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  simp only [AddCircle.fourier_coe_apply, smul_eq_mul]

private lemma circleAverage_fourier_term_eq {F : ℂ → ℂ}
    (hF_cont : Continuous (fun θ : ℝ ↦ F (circleMap 0 1 θ))) (z : ℂ) (n : ℕ) :
    Real.circleAverage (fun ζ ↦
        (((z / ζ) ^ (n + 1) + conj ((z / ζ) ^ (n + 1))) * F ζ)) 0 1 =
      AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ F (circleMap 0 1 θ)) (n +
          1 : ℤ) * z ^ (n + 1) +
      conj (conj (AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ F (circleMap 0 1 θ)) (-(n + 1 : ℤ))) * z ^ (n + 1)) := by
  let Φ : ℝ → ℂ := fun θ ↦ F (circleMap 0 1 θ)
  let c : ℤ → ℂ := AddCircle.fourierCoeffOn Real.two_pi_pos Φ
  have hc_int : ∀ k : ℤ, IntervalIntegrable
      (fun θ : ℝ ↦ AddCircle.fourier (-k) (θ : AddCircle (2 * π)) * Φ θ) volume 0 (2 * π) :=
          fun k ↦ by
    have hcont_k : Continuous (fun θ : ℝ ↦
        AddCircle.fourier (-k) (θ : AddCircle (2 * π)) * Φ θ) :=
      ((AddCircle.fourier (-k)).continuous.comp (AddCircle.continuous_mk' (2 * π))).mul hF_cont
    exact hcont_k.intervalIntegrable 0 (2 * π)
  have h_integrand : ∀ θ : ℝ,
      (((z / circleMap 0 1 θ) ^ (n + 1) + conj ((z / circleMap 0 1 θ) ^ (n + 1))) * Φ θ) =
        z ^ (n + 1) * (AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) * Φ θ) +
        (conj z) ^ (n + 1) *
          (AddCircle.fourier (-(-((n + 1 : ℕ) : ℤ))) (θ : AddCircle (2 * π)) * Φ θ) := by
    intro θ
    rw [fourier_circleMap_div_pow z n θ, map_mul, map_pow, ← AddCircle.fourier_neg]
    ring
  rw [Real.circleAverage_def]
  have hint_eq :
      (∫ θ in (0 : ℝ)..2 * π,
        ((z / circleMap 0 1 θ) ^ (n + 1) + conj ((z / circleMap 0 1 θ) ^ (n + 1))) * Φ θ) =
        z ^ (n + 1) * (∫ θ in (0 : ℝ)..2 * π,
          AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) * Φ θ) +
        (conj z) ^ (n + 1) * (∫ θ in (0 : ℝ)..2 * π,
          AddCircle.fourier (-(-((n + 1 : ℕ) : ℤ))) (θ : AddCircle (2 * π)) * Φ θ) := by
    calc
      (∫ θ in (0 : ℝ)..2 * π,
          ((z / circleMap 0 1 θ) ^ (n + 1) + conj ((z / circleMap 0 1 θ) ^ (n + 1))) * Φ θ)
          = ∫ θ in (0 : ℝ)..2 * π,
              (z ^ (n + 1) * (AddCircle.fourier (-((n +
                  1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) * Φ θ) +
               (conj z) ^ (n + 1) *
                 (AddCircle.fourier (-(-((n + 1 : ℕ) : ℤ))) (θ : AddCircle (2 * π)) * Φ θ)) :=
              intervalIntegral.integral_congr fun θ _ ↦ h_integrand θ
      _ = (∫ θ in (0 : ℝ)..2 * π,
              z ^ (n + 1) * (AddCircle.fourier (-((n +
                  1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) * Φ θ)) +
            (∫ θ in (0 : ℝ)..2 * π,
              (conj z) ^ (n + 1) *
                (AddCircle.fourier (-(-((n + 1 : ℕ) : ℤ))) (θ : AddCircle (2 * π)) * Φ θ)) :=
              intervalIntegral.integral_add
                ((hc_int ((n + 1 : ℕ) : ℤ)).const_mul (z ^ (n + 1)))
                ((hc_int (-((n + 1 : ℕ) : ℤ))).const_mul ((conj z) ^ (n + 1)))
      _ = z ^ (n + 1) * (∫ θ in (0 : ℝ)..2 * π,
              AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) * Φ θ) +
            (conj z) ^ (n + 1) * (∫ θ in (0 : ℝ)..2 * π,
              AddCircle.fourier (-(-((n + 1 : ℕ) : ℤ))) (θ : AddCircle (2 * π)) * Φ θ) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hfc_pos : c ((n + 1 : ℕ) : ℤ) =
      (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) * Φ θ :=
    fourierCoeffOn_two_pi_eq Φ ((n + 1 : ℕ) : ℤ)
  have hfc_neg : c (-((n + 1 : ℕ) : ℤ)) =
      (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..2 * π,
        AddCircle.fourier (-(-((n + 1 : ℕ) : ℤ))) (θ : AddCircle (2 * π)) * Φ θ :=
    fourierCoeffOn_two_pi_eq Φ (-((n + 1 : ℕ) : ℤ))
  change ((2 * π)⁻¹ : ℝ) • (∫ θ in (0 : ℝ)..2 * π,
      ((z / circleMap 0 1 θ) ^ (n + 1) + conj ((z / circleMap 0 1 θ) ^ (n + 1))) * Φ θ) =
    c ((n + 1 : ℤ)) * z ^ (n + 1) + conj (conj (c (-(n + 1 : ℤ))) * z ^ (n + 1))
  rw [hint_eq, smul_add, Complex.real_smul, Complex.real_smul]
  have h1 : (((2 * π)⁻¹ : ℝ) : ℂ) * (z ^ (n + 1) * ∫ θ in (0 : ℝ)..2 * π,
      AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * π)) * Φ θ) =
      c ((n + 1 : ℕ) : ℤ) * z ^ (n + 1) := by
    rw [hfc_pos]
    ring
  have h2 : (((2 * π)⁻¹ : ℝ) : ℂ) * ((conj z) ^ (n + 1) * ∫ θ in (0 : ℝ)..2 * π,
      AddCircle.fourier (-(-((n + 1 : ℕ) : ℤ))) (θ : AddCircle (2 * π)) * Φ θ) =
      c (-((n + 1 : ℕ) : ℤ)) * (conj z) ^ (n + 1) := by
    rw [hfc_neg]
    ring
  rw [h1, h2, map_mul, conj_conj, map_pow]
  push_cast
  rfl

/-- **Fourier--Poisson coefficient identification**: if `h` and `g` are represented on
`Metric.ball 0 1` by power series `∑' n, a (n + 1) * z ^ (n + 1)` and
`∑' n, b (n + 1) * z ^ (n + 1)` and `h z + conj (g z)` equals the Poisson integral of a
continuous boundary map `F` on `Metric.sphere 0 1`, then for every `n ≥ 1`, `a n` equals the `n`-th
Fourier coefficient of `θ ↦ F (circleMap 0 1 θ)` on `[0, 2π]` and `b n` equals the conjugate of
the `(-n)`-th Fourier coefficient. -/
theorem fourierCoeffOn_eq_of_circleAverage_poissonKernel_eq_add_conj
    {F h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hF : ContinuousOn F (sphere (0 : ℂ) 1))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    (hP : ∀ z ∈ ball (0 : ℂ) 1,
      h z + conj (g z) = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1) :
    ∀ {n : ℕ}, 1 ≤ n →
      a n = AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ F (circleMap 0 1 θ)) (n : ℤ) ∧
      b n = conj (AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ F (circleMap 0 1 θ))
          (-(n : ℤ))) := by
  have hF_cont : Continuous (fun θ : ℝ ↦ F (circleMap 0 1 θ)) :=
    continuousOn_comp_circleMap_of_continuousOn_sphere hF
  obtain ⟨M, -, hM_bound⟩ := norm_fourierCoeffOn_le_of_continuousOn hF_cont
  let Φ : ℝ → ℂ := fun θ ↦ F (circleMap 0 1 θ)
  let c : ℤ → ℂ := AddCircle.fourierCoeffOn Real.two_pi_pos Φ
  let ca : ℕ → ℂ := fun n ↦ if n = 0 then 0 else c (n : ℤ)
  let cb : ℕ → ℂ := fun n ↦ if n = 0 then 0 else conj (c (-(n : ℤ)))
  let H : ℂ → ℂ := fun z ↦ ∑' n : ℕ, ca n * z ^ n
  let G : ℂ → ℂ := fun z ↦ ∑' n : ℕ, cb n * z ^ n
  have ha_an := analyticOnNhd_of_forall_mem_ball_hasSum_succ zero_lt_one hha
  have hb_an := analyticOnNhd_of_forall_mem_ball_hasSum_succ zero_lt_one hgb
  have hH_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ ca n * z ^ n) (H z) := by
    intro z hz
    have hnz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    refine (Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hnz).mul_left M)
      fun n ↦ ?_).hasSum
    rw [norm_mul, norm_pow]
    by_cases hn : n = 0
    · simp only [hn, ca, ↓reduceIte, norm_zero, pow_zero, mul_one]
      exact (norm_nonneg (c 0)).trans (hM_bound 0)
    · simpa [ca, hn] using
        mul_le_mul_of_nonneg_right (hM_bound (n : ℤ)) (pow_nonneg (norm_nonneg z) n)
  have hG_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ cb n * z ^ n) (G z) := by
    intro z hz
    have hnz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    refine (Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hnz).mul_left M)
      fun n ↦ ?_).hasSum
    rw [norm_mul, norm_pow]
    by_cases hn : n = 0
    · simp only [hn, cb, ↓reduceIte, norm_zero, pow_zero, mul_one]
      exact (norm_nonneg (c 0)).trans (hM_bound 0)
    · simpa [cb, hn, Complex.norm_conj] using
        mul_le_mul_of_nonneg_right (hM_bound (-(n : ℤ))) (pow_nonneg (norm_nonneg z) n)
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) :=
    analyticOnNhd_of_forall_mem_ball_hasSum zero_lt_one hH_sum
  have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) :=
    analyticOnNhd_of_forall_mem_ball_hasSum zero_lt_one hG_sum
  have hG0 : G 0 = 0 := by
    have h0 := hG_sum 0 (mem_ball_self zero_lt_one)
    have hzero_fun : (fun n : ℕ ↦ cb n * (0 : ℂ) ^ n) = 0 := by
      ext n
      cases n <;> simp [cb]
    rw [hzero_fun] at h0
    exact HasSum.unique h0 hasSum_zero
  have havg_zero : Real.circleAverage F 0 1 = 0 := by
    have h0 := hP 0 (mem_ball_self zero_lt_one)
    rw [ha_an.2, hb_an.2, map_zero, add_zero] at h0
    have hsph : Real.circleAverage (fun ζ ↦ poissonKernel 0 0 ζ • F ζ) 0 1 =
        Real.circleAverage F 0 1 := by
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      have hζ1 : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
      have hpk0 : poissonKernel 0 0 ζ = 1 := by
        rw [poissonKernel_def]
        simp [hζ1]
      rw [hpk0, one_smul]
    rw [hsph] at h0
    exact h0.symm
  have h_decomp_eq : ∀ z ∈ ball (0 : ℂ) 1, h z + conj (g z) = H z + conj (G z) := by
    intro z hz
    have hsum1 := poissonKernel_circleMap_sub_one_eq_hasSum hz hF_cont
    have hsum1' : HasSum (fun n : ℕ ↦
        c (n + 1 : ℤ) * z ^ (n + 1) + conj (conj (c (-(n + 1 : ℤ))) * z ^ (n + 1)))
        (Real.circleAverage (fun ζ ↦ (poissonKernel 0 z ζ - 1 : ℝ) • F ζ) 0 1) :=
      hsum1.congr_fun fun n ↦ (circleAverage_fourier_term_eq hF_cont z n).symm
    have hH_shift : HasSum (fun n : ℕ ↦ c (n + 1 : ℤ) * z ^ (n + 1)) (H z) := by
      have hz_sum := hH_sum z hz
      rw [← hasSum_nat_add_iff' 1] at hz_sum
      simpa [ca] using hz_sum
    have hG_shift : HasSum (fun n : ℕ ↦ conj (c (-(n + 1 : ℤ))) * z ^ (n + 1)) (G z) := by
      have hz_sum := hG_sum z hz
      rw [← hasSum_nat_add_iff' 1] at hz_sum
      simpa [cb] using hz_sum
    have hHG_sum : HasSum (fun n : ℕ ↦
        c (n + 1 : ℤ) * z ^ (n + 1) + conj (conj (c (-(n + 1 : ℤ))) * z ^ (n + 1)))
        (H z + conj (G z)) :=
      hH_shift.add ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum hG_shift)
    have h_diff_eq : Real.circleAverage (fun ζ ↦ (poissonKernel 0 z ζ - 1 : ℝ) • F ζ) 0 1 =
        H z + conj (G z) :=
      HasSum.unique hsum1' hHG_sum
    have hsplit : Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1 =
        Real.circleAverage (fun ζ ↦ (poissonKernel 0 z ζ - 1 : ℝ) • F ζ) 0 1 +
          Real.circleAverage F 0 1 := by
      rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def]
      have hci1 : IntervalIntegrable
          (fun θ : ℝ ↦ (poissonKernel 0 z (circleMap 0 1 θ) - 1 : ℝ) • Φ θ) volume 0 (2 * π) := by
        have hnz : z ∉ sphere (0 : ℂ) |(1 : ℝ)| := by
          rw [abs_one, mem_sphere_zero_iff_norm]
          exact ne_of_lt (mem_ball_zero_iff.mp hz)
        have hpk_cont : ContinuousOn (herglotzRieszKernel 0 z) (sphere (0 : ℂ) 1) := by
          simpa only [abs_one] using continuousOn_herglotzRieszKernel_sphere hnz
        have hpk_sub : Continuous (fun θ : ℝ ↦
            (poissonKernel 0 z (circleMap 0 1 θ) - 1 : ℝ) • Φ θ) := by
          have h1 : Continuous (fun θ : ℝ ↦ (poissonKernel 0 z (circleMap 0 1 θ) : ℝ)) := by
            rw [poissonKernel_eq_re_herglotzRieszKernel]
            exact continuousOn_comp_circleMap_of_continuousOn_sphere
              (Complex.continuous_re.comp_continuousOn hpk_cont)
          exact ((h1.sub continuous_const).smul hF_cont)
        exact hpk_sub.intervalIntegrable 0 (2 * π)
      have hci2 : IntervalIntegrable Φ volume 0 (2 * π) := hF_cont.intervalIntegrable 0 (2 * π)
      have hfun : (fun θ : ℝ ↦ poissonKernel 0 z (circleMap 0 1 θ) • Φ θ) =
          fun θ : ℝ ↦ ((poissonKernel 0 z (circleMap 0 1 θ) - 1 : ℝ) • Φ θ) + Φ θ := by
        ext θ
        rw [sub_smul, one_smul, sub_add_cancel]
      change (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, poissonKernel 0 z (circleMap 0 1 θ) • Φ θ =
        (2 * π)⁻¹ • (∫ θ in (0 : ℝ)..2 * π,
            (poissonKernel 0 z (circleMap 0 1 θ) - 1 : ℝ) • Φ θ) +
          (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, Φ θ
      rw [hfun, intervalIntegral.integral_add hci1 hci2, smul_add]
    rw [hP z hz, hsplit, havg_zero, add_zero, h_diff_eq]
  obtain ⟨hH_eq, hG_eq⟩ := eqOn_of_add_conj_eqOn_ball zero_lt_one ha_an.1 hb_an.1 hH_an hG_an
    (hb_an.2.trans hG0.symm) h_decomp_eq
  let da : ℕ → ℂ := fun n ↦ if n = 0 then 0 else a n
  let db : ℕ → ℂ := fun n ↦ if n = 0 then 0 else b n
  have hda_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ da n * z ^ n) (H z) := by
    intro z hz
    rw [← hH_eq hz, ← hasSum_nat_add_iff' 1]
    have h0 : Finset.sum (Finset.range 1) (fun n : ℕ ↦ da n * z ^ n) = 0 := by simp [da]
    have hshift : (fun n : ℕ ↦ da (n + 1) * z ^ (n + 1)) = fun n : ℕ ↦ a (n + 1) * z ^ (n + 1) := by
      ext n
      simp [da]
    rw [hshift, h0, sub_zero]
    exact hha z hz
  have hdb_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ db n * z ^ n) (G z) := by
    intro z hz
    rw [← hG_eq hz, ← hasSum_nat_add_iff' 1]
    have h0 : Finset.sum (Finset.range 1) (fun n : ℕ ↦ db n * z ^ n) = 0 := by simp [db]
    have hshift : (fun n : ℕ ↦ db (n + 1) * z ^ (n + 1)) = fun n : ℕ ↦ b (n + 1) * z ^ (n + 1) := by
      ext n
      simp [db]
    rw [hshift, h0, sub_zero]
    exact hgb z hz
  intro n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hca_eq := eq_coeff_of_hasSum_ball zero_lt_one hda_sum hH_sum n
  have hcb_eq := eq_coeff_of_hasSum_ball zero_lt_one hdb_sum hG_sum n
  exact ⟨by simpa only [da, ca, hn0, ↓reduceIte] using hca_eq,
    by simpa only [db, cb, hn0, ↓reduceIte] using hcb_eq⟩

/-- **Integration-by-parts Fourier coefficient bound**: if `Φ` is absolutely continuous on
`[0, 2π]` with equal endpoints `Φ 0 = Φ (2 * π)` and almost-everywhere derivative `Φ'` satisfying
`‖Φ' t‖ ≤ C` a.e. on `(0, 2π]`, then for every integer frequency `k : ℤ`,
`k.natAbs * ‖fourierCoeffOn Real.two_pi_pos Φ k‖ ≤ C`. -/
theorem nat_abs_mul_norm_fourierCoeffOn_le {Φ Φ' : ℝ → ℂ} {C : ℝ}
    (hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 (2 * π))
    (hΦ' : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)), HasDerivAt Φ (Φ' t) t)
    (hΦ_per : Φ 0 = Φ (2 * π))
    (hC : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)), ‖Φ' t‖ ≤ C) (k : ℤ) :
    (k.natAbs : ℝ) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos Φ k‖ ≤ C := by
  have hΦ'_uIoc : ∀ᵐ t : ℝ, t ∈ Set.uIoc 0 (2 * π) → HasDerivAt Φ (Φ' t) t := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le, ← ae_restrict_iff' measurableSet_Ioc]
    exact hΦ'
  have hibp := TauCeti.fourierCoeffOn_ae_derivative_of_eq_endpoints Real.two_pi_pos hΦ_ac
    hΦ'_uIoc hΦ_per k
  have hnorm_deriv : ‖AddCircle.fourierCoeffOn Real.two_pi_pos Φ' k‖ =
      (k.natAbs : ℝ) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos Φ k‖ := by
    have h2pi_ne : (2 : ℂ) * π ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hcoeff : (2 * π * I * (k : ℂ) / ((2 * π : ℝ) - (0 : ℝ))) = (k : ℂ) * I := by
      simp only [ofReal_mul, ofReal_ofNat, ofReal_zero, sub_zero]
      field_simp [h2pi_ne]
    rw [hibp, hcoeff, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have h_int_Φ' : IntervalIntegrable Φ' volume 0 (2 * π) :=
    hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hΦ'_uIoc
  have h_int_norm : IntervalIntegrable (fun t : ℝ ↦ ‖Φ' t‖) volume 0 (2 * π) := h_int_Φ'.norm
  have h_norm_coeff : ‖AddCircle.fourierCoeffOn Real.two_pi_pos Φ' k‖ ≤ C := by
    rw [fourierCoeffOn_two_pi_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    have hnorm_le_int : ‖∫ t in (0 : ℝ)..2 * π,
        AddCircle.fourier (-k) (t : AddCircle (2 * π)) * Φ' t‖ ≤ ∫ t in (0 : ℝ)..2 * π, ‖Φ' t‖ := by
      have hle :
          ‖∫ t in (0 : ℝ)..2 * π, AddCircle.fourier (-k) (t : AddCircle (2 * π)) * Φ' t‖ ≤
            ∫ t in (0 : ℝ)..2 * π, ‖AddCircle.fourier (-k) (t : AddCircle (2 * π)) * Φ' t‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      refine hle.trans_eq (intervalIntegral.integral_congr fun t _ ↦ ?_)
      rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    have hint_le_const : ∫ t in (0 : ℝ)..2 * π, ‖Φ' t‖ ≤ (2 * π) * C := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hC_int : IntegrableOn (fun _ : ℝ ↦ C) (Ioc 0 (2 * π)) volume :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have h_mono := setIntegral_mono_ae_restrict h_int_norm.1 hC_int hC
      simpa [Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero, smul_eq_mul] using h_mono
    have h2pi_pos : 0 < 2 * π := Real.two_pi_pos
    calc
      (2 * π)⁻¹ * ‖∫ t in (0 : ℝ)..2 * π, AddCircle.fourier (-k) (t : AddCircle (2 * π)) * Φ' t‖
          ≤ (2 * π)⁻¹ * ((2 * π) * C) :=
            mul_le_mul_of_nonneg_left (hnorm_le_int.trans hint_le_const)
              (inv_nonneg.mpr h2pi_pos.le)
      _ = C := inv_mul_cancel_left₀ h2pi_pos.ne' C
  rw [← hnorm_deriv]
  exact h_norm_coeff

end FourierPoissonBridge

/-! ### Positive base-case and hypothesis-sharpness witnesses (standard Lean axioms only) -/

section BoundaryWitnesses

private lemma hasDerivAt_circleMap_zero_one (t : ℝ) :
    HasDerivAt (circleMap (0 : ℂ) 1) (I * circleMap 0 1 t) t := by
  have hcm_eq : circleMap (0 : ℂ) 1 = fun s : ℝ ↦ Complex.exp ((s : ℂ) * I) :=
    funext fun s ↦ by simp [circleMap]
  rw [hcm_eq]
  exact (((hasDerivAt_id t).ofReal_comp.mul_const I).cexp).congr_deriv (by
    dsimp only [id_eq]
    push_cast
    ring)

private lemma scaledDiskAut_one_inv {z₀ ζ : ℂ}
    (hden : (1 : ℂ) + conj z₀ * ζ ≠ 0) (hnorm : (1 : ℂ) - conj z₀ * z₀ ≠ 0) :
    scaledDiskAut 1 (-z₀) (scaledDiskAut 1 z₀ ζ) = ζ := by
  rw [scaledDiskAut_apply, scaledDiskAut_apply]
  simp only [Complex.ofReal_one, one_mul, map_neg]
  have hnum : -z₀ + (z₀ + ζ) / (1 + conj z₀ * ζ) =
      ((1 - conj z₀ * z₀) * ζ) / (1 + conj z₀ * ζ) := by
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    ring
  have hden2 : 1 + -(conj z₀) * ((z₀ + ζ) / (1 + conj z₀ * ζ)) =
      (1 - conj z₀ * z₀) / (1 + conj z₀ * ζ) := by
    rw [eq_div_iff hden, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  rw [hnum, hden2, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ ζ hnorm]

/-- Unconditional standard Lean axioms positive witness: for `K = 1` and `f = id`, every conclusion
  of the
Partyka--Sakan boundary theorem holds without any megatheorem axiom, with `F = id` and
`Φ' t = I * circleMap 0 1 t`. -/
theorem exists_partykaSakan_boundary_id :
    IsQuasiconformalHarmonicOn 1 id (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    id (0 : ℂ) = 0 ∧
    ∃ (F : ℂ → ℂ) (Φ' : ℝ → ℂ),
      ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      Set.EqOn F id (ball (0 : ℂ) 1) ∧
      (∃ e : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1,
        ∀ ζ : sphere (0 : ℂ) 1, (e ζ : ℂ) = F ζ.val) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        id z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1) ∧
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (circleMap 0 1 t)) 0 (2 * π) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        HasDerivAt (fun s : ℝ ↦ F (circleMap 0 1 s)) (Φ' t) t) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        partykaSakanLowerBound 1 ≤ ‖Φ' t‖ ∧ ‖Φ' t‖ ≤ partykaSakanUpperBound 1) := by
  refine ⟨isQuasiconformalHarmonicOn_id le_rfl (ball (0 : ℂ) 1), rfl,
    id, fun t : ℝ ↦ I * circleMap 0 1 t,
    continuous_id.continuousOn, eqOn_refl id _, ⟨Homeomorph.refl _, fun _ ↦ rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hdiff : DiffContOnCl ℂ (id : ℂ → ℂ) (ball (0 : ℂ) 1) :=
      differentiableOn_id.diffContOnCl
    exact (hdiff.circleAverage_poissonKernel_smul hz).symm
  · have hcont_diff : ContDiff ℝ 1 (fun t : ℝ ↦ circleMap (0 : ℂ) 1 t) := by
      have hcoe : ContDiff ℝ 1 (fun t : ℝ ↦ (t : ℂ)) := ofRealCLM.contDiff
      have hexp : ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) :=
        (hcoe.mul contDiff_const).cexp
      simpa [circleMap] using hexp
    exact (hcont_diff.contDiffOn).absolutelyContinuousOnInterval
  · refine ae_of_all _ fun t ↦ ?_
    simpa only [id_eq] using hasDerivAt_circleMap_zero_one t
  · refine ae_of_all _ fun t ↦ ?_
    have hnorm : ‖I * circleMap (0 : ℂ) 1 t‖ = 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_circleMap_zero, abs_one]
    rw [partykaSakanLowerBound_one, partykaSakanUpperBound_one, hnorm]
    exact ⟨le_rfl, le_rfl⟩

/-- Hypothesis-sharpness witness (dropping the unit-disk self-map condition): `z ↦ 2 * z` is a
`1`-quasiconformal harmonic homeomorphism from `Metric.ball 0 1` onto `Metric.ball 0 2` fixing `0`,
yet cannot admit any continuous boundary extension mapping `Metric.sphere 0 1` onto
`Metric.sphere 0 1`. -/
theorem not_exists_partykaSakan_boundary_two_mul_id :
    IsQuasiconformalHarmonicOn 1 (fun z : ℂ ↦ 2 * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 2) ∧
    (2 : ℂ) * 0 = 0 ∧
    ¬ ∃ (F : ℂ → ℂ) (Φ' : ℝ → ℂ),
      ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      Set.EqOn F (fun z : ℂ ↦ 2 * z) (ball (0 : ℂ) 1) ∧
      (∃ e : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1,
        ∀ ζ : sphere (0 : ℂ) 1, (e ζ : ℂ) = F ζ.val) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        2 * z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1) ∧
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (circleMap 0 1 t)) 0 (2 * π) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        HasDerivAt (fun s : ℝ ↦ F (circleMap 0 1 s)) (Φ' t) t) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        partykaSakanLowerBound 1 ≤ ‖Φ' t‖ ∧ ‖Φ' t‖ ≤ partykaSakanUpperBound 1) := by
  let f : ℂ → ℂ := fun z ↦ 2 * z
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := fun z _ ↦ analyticAt_const.mul analyticAt_id
  have hf_deriv : ∀ z : ℂ, deriv f z = 2 := fun z ↦ by
    have hd : HasDerivAt f (2 * 1) z := (hasDerivAt_id z).const_mul 2
    simpa [mul_one] using hd.deriv
  have hf_sense : IsSensePreservingOn f (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [planarWirtingerDeriv_of_differentiableAt (hf_an z hz).differentiableAt,
      planarWirtingerDerivBar_of_differentiableAt (hf_an z hz).differentiableAt,
      hf_deriv z]
    norm_num
  have hf_qr : IsQuasiregularHarmonicOn 1 f (ball (0 : ℂ) 1) := by
    refine ⟨le_rfl, hf_sense, fun z hz ↦ (hf_an z hz).harmonicAt, fun z hz ↦ ?_⟩
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
      planarWirtingerDeriv_of_differentiableAt (hf_an z hz).differentiableAt,
      planarWirtingerDerivBar_of_differentiableAt (hf_an z hz).differentiableAt,
      hf_deriv z]
    norm_num
  let homeo : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 2 :=
    { toFun := fun z ↦ ⟨f z.val, by
        rw [mem_ball_zero_iff, Complex.norm_mul, Complex.norm_ofNat]
        have hz1 : ‖z.val‖ < 1 := mem_ball_zero_iff.mp z.property
        linarith⟩
      invFun := fun w ↦ ⟨(2 : ℂ)⁻¹ * w.val, by
        rw [mem_ball_zero_iff, Complex.norm_mul, norm_inv, Complex.norm_ofNat]
        have hw2 : ‖w.val‖ < 2 := mem_ball_zero_iff.mp w.property
        linarith⟩
      left_inv := fun z ↦ Subtype.ext (by simp [f])
      right_inv := fun w ↦ Subtype.ext (by simp [f])
      continuous_toFun := continuous_induced_rng.mpr (by
        change Continuous fun z : ball (0 : ℂ) 1 ↦ 2 * z.val
        exact continuous_const.mul continuous_subtypeVal)
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_const.mul continuous_subtypeVal) }
  refine ⟨⟨hf_qr, ⟨homeo, fun _ ↦ rfl⟩⟩, mul_zero 2, ?_⟩
  rintro ⟨F, _, hF_cont, hF_eq, ⟨e, he⟩, -, -, -, -⟩
  let seq : ℕ → ℂ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hseq_mem : ∀ n : ℕ, seq n ∈ ball (0 : ℂ) 1 := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hnonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
      linarith
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    linarith [one_div_pos.mpr hn_pos]
  have hseq_tend : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    simpa only [seq, Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have h1_mem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hF_tend1 : Tendsto (fun n : ℕ ↦ F (seq n)) atTop (𝓝 (F 1)) :=
    (hF_cont 1 h1_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hseq_tend (Eventually.of_forall fun n ↦ ball_subset_closedBall (hseq_mem n)))
  have hF_tend2 : Tendsto (fun n : ℕ ↦ F (seq n)) atTop (𝓝 (2 : ℂ)) := by
    have hf_tend : Tendsto (fun n : ℕ ↦ f (seq n)) atTop (𝓝 (2 : ℂ)) := by
      simpa [f] using (tendsto_const_nhds.mul hseq_tend)
    exact hf_tend.congr fun n ↦ (hF_eq (hseq_mem n)).symm
  have hF1 : F 1 = 2 := tendsto_nhds_unique hF_tend1 hF_tend2
  have h1_sph : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have he1 := congrArg norm (he ⟨1, h1_sph⟩)
  have he_norm : ‖(e ⟨1, h1_sph⟩ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp (e ⟨1, h1_sph⟩).property
  rw [he_norm, hF1, Complex.norm_ofNat] at he1
  norm_num at he1

/-- Hypothesis-sharpness witness (dropping the origin normalization `f 0 = 0`): the disk
automorphism `scaledDiskAut 1 (-1 / 2)` is a `1`-quasiconformal harmonic self-map of
`Metric.ball 0 1` onto `Metric.ball 0 1`, yet its boundary derivative at `t = 0` has modulus
`3 > 1`, refuting the conclusion of the Partyka--Sakan theorem at `K = 1`. -/
theorem not_exists_partykaSakan_boundary_scaledDiskAut_neg_half :
    IsQuasiconformalHarmonicOn 1 (scaledDiskAut 1 (-1 / 2)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    scaledDiskAut 1 (-1 / 2) 0 ≠ 0 ∧
    ¬ ∃ (F : ℂ → ℂ) (Φ' : ℝ → ℂ),
      ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      Set.EqOn F (scaledDiskAut 1 (-1 / 2)) (ball (0 : ℂ) 1) ∧
      (∃ e : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1,
        ∀ ζ : sphere (0 : ℂ) 1, (e ζ : ℂ) = F ζ.val) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        scaledDiskAut 1 (-1 / 2) z =
          Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1) ∧
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (circleMap 0 1 t)) 0 (2 * π) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        HasDerivAt (fun s : ℝ ↦ F (circleMap 0 1 s)) (Φ' t) t) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        partykaSakanLowerBound 1 ≤ ‖Φ' t‖ ∧ ‖Φ' t‖ ≤ partykaSakanUpperBound 1) := by
  let z₀ : ℂ := -1 / 2
  let φ : ℂ → ℂ := scaledDiskAut 1 z₀
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num [z₀]
  have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := analyticOnNhd_scaledDiskAut_ball hz₀
  have hφ_bij := bijOn_scaledDiskAut_ball hz₀
  have hφ_den_cl : ∀ ζ ∈ closedBall (0 : ℂ) 1, (1 : ℂ) + conj z₀ * ζ ≠ 0 := by
    intro ζ hζ
    simpa only [Complex.ofReal_one] using add_conj_mul_ne_zero_of_mem_closedBall hz₀ hζ
  have hφ_sense : IsSensePreservingOn φ (ball (0 : ℂ) 1) := by
    intro z hz
    have hd_at := (hφ_an z hz).differentiableAt
    rw [planarWirtingerDeriv_of_differentiableAt hd_at,
      planarWirtingerDerivBar_of_differentiableAt hd_at, norm_zero,
      deriv_scaledDiskAut (hφ_den_cl z (ball_subset_closedBall hz))]
    refine norm_pos_iff.mpr (div_ne_zero ?_ (pow_ne_zero 2
      (hφ_den_cl z (ball_subset_closedBall hz))))
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
    have hpos_real : (0 : ℝ) < 1 * (1 ^ 2 - ‖z₀‖ ^ 2) := by nlinarith [norm_nonneg z₀]
    exact ofReal_ne_zero.mpr hpos_real.ne'
  have hφ_qr : IsQuasiregularHarmonicOn 1 φ (ball (0 : ℂ) 1) := by
    refine ⟨le_rfl, hφ_sense, fun z hz ↦ (hφ_an z hz).harmonicAt, fun z hz ↦ ?_⟩
    have hd_at := (hφ_an z hz).differentiableAt
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
      planarWirtingerDeriv_of_differentiableAt hd_at,
      planarWirtingerDerivBar_of_differentiableAt hd_at,
      norm_zero, add_zero, sub_zero, abs_of_nonneg (norm_nonneg _), one_mul]
  let ψ : ℂ → ℂ := scaledDiskAut 1 (-z₀)
  have hnegz₀ : -z₀ ∈ ball (0 : ℂ) 1 := by simpa using hz₀
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := mapsTo_scaledDiskAut_ball hnegz₀
  have hψ_an : AnalyticOnNhd ℂ ψ (ball (0 : ℂ) 1) := analyticOnNhd_scaledDiskAut_ball hnegz₀
  have hconj_z₀ : conj z₀ = z₀ := by
    have hz : z₀ = ((-1 / 2 : ℝ) : ℂ) := by
      dsimp only [z₀]
      push_cast
      ring
    rw [hz, Complex.conj_ofReal, ← hz]
  have hnorm_ne : (1 : ℂ) - conj z₀ * z₀ ≠ 0 := by
    rw [hconj_z₀]
    norm_num [z₀]
  have hleft : LeftInvOn ψ φ (ball (0 : ℂ) 1) := fun ζ hζ ↦
    scaledDiskAut_one_inv (hφ_den_cl ζ (ball_subset_closedBall hζ)) hnorm_ne
  have hright : RightInvOn ψ φ (ball (0 : ℂ) 1) := by
    intro w hw
    have hden1 : (1 : ℂ) + conj (-z₀) * w ≠ 0 := by
      simpa only [Complex.ofReal_one] using
        add_conj_mul_ne_zero_of_mem_closedBall hnegz₀ (ball_subset_closedBall hw)
    have hnorm1 : (1 : ℂ) - conj (-z₀) * (-z₀) ≠ 0 := by
      simpa [map_neg, mul_neg, neg_mul, neg_neg] using hnorm_ne
    simpa [φ, ψ, neg_neg] using scaledDiskAut_one_inv hden1 hnorm1
  let homeo : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := fun z ↦ ⟨φ z.val, hφ_bij.mapsTo z.property⟩
      invFun := fun w ↦ ⟨ψ w.val, hψ_maps w.property⟩
      left_inv := fun z ↦ Subtype.ext (hleft z.property)
      right_inv := fun w ↦ Subtype.ext (hright w.property)
      continuous_toFun := continuous_induced_rng.mpr
        (continuousOn_iff_continuous_domRestrict.mp hφ_an.continuousOn)
      continuous_invFun := continuous_induced_rng.mpr
        (continuousOn_iff_continuous_domRestrict.mp hψ_an.continuousOn) }
  have hφ_homeo : ∃ e : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1, ∀ z : ball (0 : ℂ) 1, (e z : ℂ) =
      φ z.val :=
    ⟨homeo, fun _ ↦ rfl⟩
  have hφ0_ne : φ 0 ≠ 0 := by
    dsimp only [φ]
    rw [scaledDiskAut_zero one_ne_zero z₀]
    norm_num [z₀]
  refine ⟨⟨hφ_qr, hφ_homeo⟩, hφ0_ne, ?_⟩
  rintro ⟨F, Φ', hF_cont, hF_eq, -, -, -, hΦ', hbounds⟩
  have hφ_eq : φ = fun ζ : ℂ ↦ (1 : ℂ) * (z₀ + (1 : ℂ) * ζ) / ((1 : ℂ) + conj z₀ * ζ) := by
    ext ζ
    simp only [φ, scaledDiskAut_apply, Complex.ofReal_one]
  have hφ_cont_cl : ContinuousOn φ (closedBall (0 : ℂ) 1) := by
    rw [hφ_eq]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hφ_den_cl
  have hF_eq_cl : Set.EqOn F φ (closedBall (0 : ℂ) 1) := by
    intro w hw
    have hlt_seq : ∀ n : ℕ, ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * w ∈ ball (0 : ℂ) 1 := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hnonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) hn_pos.le]
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hn_pos]
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
      nlinarith
    have htend_seq : Tendsto (fun n : ℕ ↦ ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * w) atTop (𝓝 w) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
          using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul (tendsto_const_nhds (x := w))
    have h_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_seq
      (Eventually.of_forall fun n ↦ ball_subset_closedBall (hlt_seq n))
    have ht1 : Tendsto (fun n : ℕ ↦ F (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * w)) atTop (𝓝 (F w)) :=
      (hF_cont w hw).tendsto.comp h_within
    have ht2 : Tendsto (fun n : ℕ ↦ F (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * w)) atTop (𝓝 (φ w)) :=
      ((hφ_cont_cl w hw).tendsto.comp h_within).congr fun n ↦ (hF_eq (hlt_seq n)).symm
    exact tendsto_nhds_unique ht1 ht2
  let Ψ : ℝ → ℂ := fun t ↦ F (circleMap 0 1 t)
  let Φ₀ : ℝ → ℂ := fun t ↦ φ (circleMap 0 1 t)
  have hΨ_eq : Ψ = Φ₀ :=
    funext fun t ↦ hF_eq_cl (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t))
  let D : ℝ → ℂ := fun t ↦
    ((1 * (1 ^ 2 - ‖z₀‖ ^ 2) : ℝ) : ℂ) / ((1 : ℂ) + conj z₀ * circleMap 0 1 t) ^ 2 *
      (I * circleMap 0 1 t)
  have hΦ₀_deriv : ∀ t : ℝ, HasDerivAt Φ₀ (D t) t := fun t ↦ by
    have hmem : circleMap (0 : ℂ) 1 t ∈ closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t)
    have hden : (1 : ℝ) + conj z₀ * circleMap 0 1 t ≠ 0 := by
      simpa only [Complex.ofReal_one] using hφ_den_cl _ hmem
    exact (hasDerivAt_scaledDiskAut 1 z₀ (circleMap 0 1 t) hden).comp t
      (hasDerivAt_circleMap_zero_one t)
  have hD_cont : Continuous D := by
    have hden : ∀ t : ℝ, (1 : ℂ) + conj z₀ * circleMap 0 1 t ≠ 0 := fun t ↦ by
      simpa only [Complex.ofReal_one] using
        hφ_den_cl _ (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t))
    exact (continuous_const.div
      (((continuous_const.add (continuous_const.mul (continuous_circleMap 0 1))).pow 2))
      fun t ↦ pow_ne_zero 2 (hden t)).mul (continuous_const.mul (continuous_circleMap 0 1))
  have hD0 : ‖D 0‖ = 3 := by
    have hcm0 : circleMap (0 : ℂ) 1 0 = 1 := by simp [circleMap]
    have hden0 : (1 : ℂ) + conj z₀ * 1 = 1 / 2 := by
      rw [hconj_z₀]
      norm_num [z₀]
    have hnum0 : ((1 * (1 ^ 2 - ‖z₀‖ ^ 2) : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) := by
      have hnz₀ : ‖z₀‖ = 1 / 2 := by norm_num [z₀]
      rw [hnz₀]
      norm_num
    dsimp [D]
    rw [hcm0, hden0, hnum0, mul_one, norm_mul, Complex.norm_I, mul_one, norm_div, norm_pow]
    norm_num
  have hlt_near : ∀ᶠ t : ℝ in 𝓝 0, 1 < ‖D t‖ :=
    continuousAt_const.eventually_lt hD_cont.norm.continuousAt (by rw [hD0]; norm_num)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hlt_near
  set ε : ℝ := min δ (2 * π)
  have hε_pos : 0 < ε := lt_min hδ_pos Real.two_pi_pos
  have hvol_pos : 0 < volume (Ioo 0 ε) := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
    exact hε_pos
  have hsub_Ioc : Ioo 0 ε ⊆ Ioc 0 (2 * π) := fun t ht ↦ ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
  have hae_deriv_Ioo : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 ε), HasDerivAt Φ₀ (Φ' t) t := by
    refine ae_restrict_of_ae_restrict_of_subset hsub_Ioc ?_
    simpa only [← hΨ_eq] using hΦ'
  have hae_ub_Ioo : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 ε), ‖Φ' t‖ ≤ 1 := by
    refine ae_restrict_of_ae_restrict_of_subset hsub_Ioc ?_
    filter_upwards [hbounds] with t ht
    simpa only [partykaSakanUpperBound_one] using ht.2
  have hcontra : ∀ᵐ t : ℝ ∂volume.restrict (Ioo 0 ε), False := by
    filter_upwards [hae_deriv_Ioo, hae_ub_Ioo, ae_restrict_mem measurableSet_Ioo]
      with t hdt hle ht_mem
    have hΦ'_eq : Φ' t = D t := hdt.unique (hΦ₀_deriv t)
    have ht_ball : t ∈ ball (0 : ℝ) δ := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ⟨by linarith [ht_mem.1], ht_mem.2.trans_le (min_le_left _ _)⟩
    have hgt1 : 1 < ‖D t‖ := hδ_ball t ht_ball
    rw [← hΦ'_eq] at hgt1
    exact not_lt_of_ge hle hgt1
  have hvol0 : volume (Ioo 0 ε) = 0 := by simpa using ae_iff.mp hcontra
  exact hvol_pos.ne' hvol0

end BoundaryWitnesses

/-! ### Partyka--Sakan boundary bi-Lipschitz theorem and Fourier--Poisson corollary -/

section PartykaSakanTheorem

/-- **Partyka--Sakan (2007) and Kalaj (2008) boundary bi-Lipschitz theorem** for
$K$-quasiconformal harmonic self-mappings of the unit disk: if `f` is a $K$-quasiconformal
harmonic homeomorphism from `Metric.ball 0 1` onto `Metric.ball 0 1` fixing `0`, then `f` extends
continuously to `Metric.closedBall 0 1` as a map `F` restricting to a homeomorphism
`Metric.sphere 0 1 ≃ₜ Metric.sphere 0 1` and recovering `f` on `Metric.ball 0 1` via the Poisson
integral, such that `t ↦ F (circleMap 0 1 t)` is absolutely continuous on `[0, 2π]` with
almost-everywhere derivative `Φ'` satisfying
$\frac{2^{5(1 - K^2)/2}}{(K^2 + K - 1)^K} \le \|\Phi'(t)\| \le K^{3K} 2^{5(K - K^{-1})/2}$
for almost every $t \in (0, 2\pi]$. -/
theorem partykaSakan_quasiconformalHarmonic_boundary_biLipschitz
    {K : ℝ} {f : ℂ → ℂ}
    (hf : IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) :
    ∃ (F : ℂ → ℂ) (Φ' : ℝ → ℂ),
      ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      Set.EqOn F f (ball (0 : ℂ) 1) ∧
      (∃ e : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1,
        ∀ ζ : sphere (0 : ℂ) 1, (e ζ : ℂ) = F ζ.val) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        f z = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1) ∧
      AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (circleMap 0 1 t)) 0 (2 * π) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        HasDerivAt (fun s : ℝ ↦ F (circleMap 0 1 s)) (Φ' t) t) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)),
        partykaSakanLowerBound K ≤ ‖Φ' t‖ ∧ ‖Φ' t‖ ≤ partykaSakanUpperBound K) := by
  simpa only [partykaSakanLowerBound_def, partykaSakanUpperBound_def] using
    PaperLib.exists_partykaSakan_boundary_biLipschitz hf hf0

/-- **Coefficient bound for $K$-quasiconformal harmonic self-mappings of the unit disk**:
if `f = h + conj g` is a $K$-quasiconformal harmonic homeomorphism from `Metric.ball 0 1` onto
`Metric.ball 0 1` with $h(z) = \sum_{n=1}^\infty a_n z^n$ and $g(z) = \sum_{n=1}^\infty b_n z^n$,
then $\|a_n\| \le \mathrm{partykaSakanUpperBound}\ K / n$ and
$\|b_n\| \le \mathrm{partykaSakanUpperBound}\ K / n$ for every $n \ge 1$. -/
theorem norm_add_conj_series_coeffs_le_of_isQuasiconformalHarmonicOn_ball
    {K : ℝ} {f h g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hha : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a (n + 1) * z ^ (n + 1)) (h z))
    (hgb : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b (n + 1) * z ^ (n + 1)) (g z))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ partykaSakanUpperBound K / n ∧ ‖b n‖ ≤ partykaSakanUpperBound K / n := by
  have hh0 : h 0 = 0 := (analyticOnNhd_of_forall_mem_ball_hasSum_succ zero_lt_one hha).2
  have hg0 : g 0 = 0 := (analyticOnNhd_of_forall_mem_ball_hasSum_succ zero_lt_one hgb).2
  have hf0 : f 0 = 0 := by
    rw [hfg 0 (mem_ball_self zero_lt_one), hh0, hg0, map_zero, add_zero]
  obtain ⟨F, Φ', hF_cont, -, -, hP, hΦ_ac, hΦ', hbounds⟩ :=
    partykaSakan_quasiconformalHarmonic_boundary_biLipschitz hf hf0
  have hF_sph_cont : ContinuousOn F (sphere (0 : ℂ) 1) := hF_cont.mono sphere_subset_closedBall
  have hP' : ∀ z ∈ ball (0 : ℂ) 1,
      h z + conj (g z) = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ • F ζ) 0 1 :=
    fun z hz ↦ (hfg z hz).symm.trans (hP z hz)
  obtain ⟨ha_eq, hb_eq⟩ :=
    fourierCoeffOn_eq_of_circleAverage_poissonKernel_eq_add_conj hF_sph_cont hha hgb hP' hn
  have hΦ_per : F (circleMap 0 1 0) = F (circleMap 0 1 (2 * π)) := by
    have hcm : circleMap (0 : ℂ) 1 (2 * π) = circleMap 0 1 0 := by
      simpa using periodic_circleMap (0 : ℂ) 1 0
    rw [hcm]
  have hC : ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 (2 * π)), ‖Φ' t‖ ≤ partykaSakanUpperBound K := by
    filter_upwards [hbounds] with t ht using ht.2
  have hba := nat_abs_mul_norm_fourierCoeffOn_le hΦ_ac hΦ' hΦ_per hC (n : ℤ)
  have hbb := nat_abs_mul_norm_fourierCoeffOn_le hΦ_ac hΦ' hΦ_per hC (-(n : ℤ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rw [ha_eq]
    rw [Int.natAbs_natCast] at hba
    exact (le_div_iff₀ hn_pos).mpr (by rwa [mul_comm])
  · rw [hb_eq, Complex.norm_conj]
    have hnat : ((-(n : ℤ)).natAbs : ℝ) = n := by
      simp
    rw [hnat] at hbb
    exact (le_div_iff₀ hn_pos).mpr (by rwa [mul_comm])

end PartykaSakanTheorem

end Complex
