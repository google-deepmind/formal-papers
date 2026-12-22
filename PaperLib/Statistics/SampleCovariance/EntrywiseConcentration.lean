module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Probability.Concentration.BoundedMomentsMGF
import PaperLib.Probability.Concentration.HansonWright.Basic
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Entrywise Concentration of Empirical Second-Moment Matrices

Finite-sample entrywise and elementwise-maximum concentration inequalities for the empirical
second-moment matrix `TauCeti.sampleSecondMoment` of independent random vectors under
coordinatewise sub-Gaussian tails and under bounded standardized $4m$-th moments, proved under
standard Lean axioms:

1. **Sub-Gaussian coordinate entrywise concentration**:
   when `X : Fin n → Ω → ι → ℝ` consists of independent observations with population second
   moment `S i j = ∫ ω, X k ω i * X k ω j ∂μ`, positive diagonal entries bounded by `M`, and
   standardized coordinates `X k · i / √(S i i)` satisfying `HasSubgaussianMGF` with parameter
   `(σ ^ 2).toNNReal`, polarization reduces every entry error to two centered squares of
   `(σ ^ 2).toNNReal`-sub-Gaussian linear combinations of second moment at most `1`. Moment
   power-series control of the centered-square moment-generating function yields both the
   wide-deviation exponential bound with denominator `128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2` for
   `0 ≤ t ≤ 8 * (1 + 4 * σ ^ 2) * M` and the sharpened moderate/small-deviation bound with
   denominator `128 * (1 + σ ^ 2) ^ 2 * M ^ 2` for `0 ≤ t ≤ 8 * M`, together with finite-index
   union bounds scaling as `4 * (Fintype.card ι : ℝ) ^ 2`.
2. **Bounded-$4m$-th-moment coordinate entrywise concentration**:
   when each coordinate belongs to $L^{4m}(\mu)$ (`1 ≤ m`) with standardized $4m$-th moment at
   most `K_m`, expanding the $2m$-th power of the centered empirical sum annihilates all words
   with a singleton fiber by independence and bounds surviving words via weighted AM-GM and image
   subset counting (`m ^ (2 * m + 1) * n ^ m`), yielding the $L^{2m}$ moment bound and polynomial
   Markov tail bounds scaling as `m ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) /
   (n ^ m * δ ^ (2 * m))`.
3. **Joint non-vacuity witness**:
   exhibits a nontrivial product Rademacher space on `Fin n → Fin 2 → ℝ` simultaneously
   satisfying all sub-Gaussian and $4m$-th-moment hypotheses with non-constant off-diagonal
   empirical correlations.

## Main declarations

* `ProbabilityTheory.measureReal_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.measureReal_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF`,
  `ProbabilityTheory.measureReal_exists_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF`.
* `ProbabilityTheory.measureReal_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF_small`,
  `ProbabilityTheory.measureReal_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF_small`,
`ProbabilityTheory.measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF_small`
  and
`ProbabilityTheory.measureReal_exists_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF_small`
  for moderate/small-deviation sub-Gaussian entrywise concentration.
* `ProbabilityTheory.integral_sampleSecondMoment_sub_pow_two_mul_le`,
  `ProbabilityTheory.measureReal_abs_sampleSecondMoment_sub_ge_le_of_moment_bound`,
  `ProbabilityTheory.measureReal_abs_sampleSecondMoment_sub_gt_le_of_moment_bound`,
  `ProbabilityTheory.measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_moment_bound`,
  `ProbabilityTheory.measureReal_exists_abs_sampleSecondMoment_sub_gt_le_of_moment_bound`.
* `ProbabilityTheory.exists_nontrivial_sampleSecondMoment_concentration_witness`.

## References

* P. Ravikumar, M. J. Wainwright, G. Raskutti, and B. Yu, "High-dimensional covariance
  estimation by minimizing $\ell_1$-penalized log-determinant divergence", *Electronic Journal
  of Statistics* 5 (2011), 935–980.
* Sungdong Lee, Joshua Bang, Youngrae Kim, Hyungwon Choi, Sang-Yun Oh, et al., *Learning
  Massive-scale Partial Correlation Networks in Clinical Multi-omics Studies with HP-ACCORD*,
  arXiv:2412.11554 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Internal algebraic, measure-theoretic, and MGF helpers -/

section Helpers

private lemma sampleSecondMoment_sub_eq_scale_mul {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    (X : Fin n → ι → ℝ) (S : Matrix ι ι ℝ) (i j : ι) (hii : 0 < S i i) (hjj : 0 < S j j) :
    TauCeti.sampleSecondMoment X i j - S i j =
      (Real.sqrt (S i i) * Real.sqrt (S j j)) *
        ((n : ℝ)⁻¹ * ∑ k : Fin n,
          ((X k i / Real.sqrt (S i i)) * (X k j / Real.sqrt (S j j)) -
            S i j / (Real.sqrt (S i i) * Real.sqrt (S j j)))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsi : Real.sqrt (S i i) ≠ 0 := (Real.sqrt_pos.mpr hii).ne'
  have hsj : Real.sqrt (S j j) ≠ 0 := (Real.sqrt_pos.mpr hjj).ne'
  rw [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]
  simp only [Fintype.card_fin, star_trivial, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : ∑ k : Fin n, (X k i / Real.sqrt (S i i)) * (X k j / Real.sqrt (S j j)) =
      (∑ k : Fin n, X k i * X k j) / (Real.sqrt (S i i) * Real.sqrt (S j j)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp
  rw [hsum]
  field_simp

private lemma sqrt_mul_sqrt_le_of_le {a b M : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ M) (hb : b ≤ M) :
    Real.sqrt a * Real.sqrt b ≤ M := by
  have hM : 0 ≤ M := ha0.trans ha
  calc Real.sqrt a * Real.sqrt b
      ≤ Real.sqrt M * Real.sqrt M :=
        mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg b)
          (Real.sqrt_nonneg M)
    _ = M := Real.mul_self_sqrt hM

private lemma measureReal_exists_pair_le_card_sq_mul {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {P : ι → ι → Ω → Prop} {B : ℝ}
    (h : ∀ i j : ι, μ.real {ω | P i j ω} ≤ B) :
    μ.real {ω | ∃ i j : ι, P i j ω} ≤ (Fintype.card ι : ℝ) ^ 2 * B := by
  have hset : {ω | ∃ i j : ι, P i j ω} =
      ⋃ q ∈ (Finset.univ : Finset (ι × ι)), {ω | P q.1 q.2 ω} := by
    ext ω; simp [Prod.exists]
  rw [hset]
  calc μ.real (⋃ q ∈ (Finset.univ : Finset (ι × ι)), {ω | P q.1 q.2 ω})
      ≤ ∑ q ∈ (Finset.univ : Finset (ι × ι)), μ.real {ω | P q.1 q.2 ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ (Finset.univ : Finset (ι × ι)), B := Finset.sum_le_sum fun q _ ↦ h q.1 q.2
    _ = (Fintype.card ι : ℝ) ^ 2 * B := by
        simp [Finset.sum_const, Fintype.card_prod, sq, mul_assoc]

private lemma abs_sq_sub_pow_le {w μ₂ : ℝ} (hμ0 : 0 ≤ μ₂) (hμ1 : μ₂ ≤ 1) (k : ℕ) :
    |w ^ 2 - μ₂| ^ k ≤ w ^ (2 * k) + 1 := by
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  have hw2k : 0 ≤ w ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg hw2 k
  rcases le_total (w ^ 2) 1 with hle | hge
  · have habs : |w ^ 2 - μ₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |w ^ 2 - μ₂| ^ k ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg _) habs k
      _ = 1 := one_pow k
      _ ≤ w ^ (2 * k) + 1 := by linarith
  · have habs : |w ^ 2 - μ₂| ≤ w ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |w ^ 2 - μ₂| ^ k ≤ (w ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) habs k
      _ = w ^ (2 * k) := (pow_mul w 2 k).symm
      _ ≤ w ^ (2 * k) + 1 := by linarith

private lemma hasSubgaussianMGF_half_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {c : ℝ≥0} (hU : HasSubgaussianMGF U c μ) (hV : HasSubgaussianMGF V c μ) :
    HasSubgaussianMGF (fun ω ↦ (U ω + V ω) / 2) c μ := by
  have hS := hU.add hV
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine (hS.integrable_exp_mul (t / 2)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp; congr 1; ring
  · have hmgf : mgf (fun ω ↦ (U ω + V ω) / 2) μ t = mgf (fun ω ↦ U ω + V ω) μ (t / 2) := by
      simp only [mgf]; congr 1; ext ω; congr 1; ring
    rw [hmgf]
    refine (hS.mgf_le (t / 2)).trans_eq ?_
    congr 1
    push_cast
    calc (√(c : ℝ) + √(c : ℝ)) ^ 2 * (t / 2) ^ 2 / 2
        = (√(c : ℝ)) ^ 2 * t ^ 2 / 2 := by ring
      _ = (c : ℝ) * t ^ 2 / 2 := by rw [Real.sq_sqrt c.coe_nonneg]

private lemma hasSubgaussianMGF_half_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℝ} {c : ℝ≥0} (hU : HasSubgaussianMGF U c μ) (hV : HasSubgaussianMGF V c μ) :
    HasSubgaussianMGF (fun ω ↦ (U ω - V ω) / 2) c μ := by
  simpa [sub_eq_add_neg] using hasSubgaussianMGF_half_add hU hV.neg

private lemma integral_pow_two_mul_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} {σ : ℝ}
    (hW : HasSubgaussianMGF W (σ ^ 2).toNNReal μ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, W ω ^ (2 * k) ∂μ ≤ 2 * (k.factorial : ℝ) * (2 * σ ^ 2) ^ k := by
  have hc_eq : ((2 * |σ|) ^ 2 / 4).toNNReal = (σ ^ 2).toNNReal := by
    congr 1; rw [mul_pow, sq_abs]; ring
  have hW' : HasSubgaussianMGF W ((2 * |σ|) ^ 2 / 4).toNNReal μ := hc_eq ▸ hW
  have hk_pos : (0 : ℝ) < (2 * k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hbound := hW'.integral_abs_rpow_le (by positivity : 0 ≤ 2 * |σ|) hk_pos
  have heq : (fun ω ↦ |W ω| ^ ((2 * k : ℕ) : ℝ)) = fun ω ↦ W ω ^ (2 * k) := by
    ext ω; rw [Real.rpow_natCast, pow_mul, pow_mul, sq_abs]
  rw [heq] at hbound
  refine hbound.trans_eq ?_
  have hdiv : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
  have hndiv : -((2 * k : ℕ) : ℝ) / 2 = -(k : ℝ) := by push_cast; ring
  have hgam : (k : ℝ) * Real.Gamma (k : ℝ) = (k.factorial : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.Gamma_add_one hk_ne, Real.Gamma_nat_eq_factorial]
  rw [hndiv, hdiv, Real.rpow_neg zero_le_two, Real.rpow_natCast, Real.rpow_natCast]
  have hpow2σ : (2 * |σ|) ^ (2 * k) = 2 ^ k * (2 * σ ^ 2) ^ k := by
    have h4 : (2 : ℝ) ^ 2 = 2 * 2 := by norm_num
    rw [mul_pow, mul_pow, pow_mul 2 2 k, h4, mul_pow, pow_mul |σ| 2 k, sq_abs]; ring
  push_cast
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  calc (2 ^ k)⁻¹ * (2 * (k : ℝ)) * Real.Gamma (k : ℝ) * (2 * |σ|) ^ (2 * k)
      = (2 ^ k)⁻¹ * 2 * ((k : ℝ) * Real.Gamma (k : ℝ)) * (2 ^ k * (2 * σ ^ 2) ^ k) := by
        rw [hpow2σ]; ring
    _ = 2 * (k.factorial : ℝ) * (2 * σ ^ 2) ^ k := by rw [hgam]; field_simp

private lemma integrable_pow_two_mul_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} {c : ℝ≥0}
    (hW : HasSubgaussianMGF W c μ) (k : ℕ) :
    Integrable (fun ω ↦ W ω ^ (2 * k)) μ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hlp : MemLp W ((2 * k : ℕ) : ℝ≥0∞) μ := by
      exact_mod_cast hW.memLp (2 * k : ℝ≥0)
    simpa [Real.norm_eq_abs, pow_mul, sq_abs] using hlp.integrable_norm_pow (by omega)

private lemma mgf_sq_sub_integral_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} {σ : ℝ}
    (hW : HasSubgaussianMGF W (σ ^ 2).toNNReal μ) (hW2 : ∫ ω, W ω ^ 2 ∂μ ≤ 1)
    {l : ℝ} (hl1 : |l| ≤ 1 / 2) (hl2 : 2 * σ ^ 2 * |l| ≤ 1 / 8) :
    Integrable (fun ω ↦ Real.exp (l * (W ω ^ 2 - ∫ ω', W ω' ^ 2 ∂μ))) μ ∧
      mgf (fun ω ↦ W ω ^ 2 - ∫ ω', W ω' ^ 2 ∂μ) μ l ≤
        Real.exp ((8 * σ ^ 4 / (1 - 2 * σ ^ 2 * |l|) + 1 / (2 * (1 - |l|))) * l ^ 2) := by
  set μ₂ : ℝ := ∫ ω', W ω' ^ 2 ∂μ
  set Y : Ω → ℝ := fun ω ↦ W ω ^ 2 - μ₂
  have hμ0 : 0 ≤ μ₂ := integral_nonneg fun ω ↦ sq_nonneg (W ω)
  have hsq_int : Integrable (fun ω ↦ W ω ^ 2) μ := (hW.memLp 2).integrable_sq
  have hY_int : Integrable Y μ := hsq_int.sub (integrable_const μ₂)
  have hY_zero : ∫ ω, Y ω ∂μ = 0 := by
    dsimp [Y]
    rw [integral_sub hsq_int (integrable_const μ₂), integral_const, probReal_univ, one_smul,
      sub_self]
  have h4σl : ((4 * (σ ^ 2).toNNReal : ℝ≥0) : ℝ) * |l| < 1 := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (sq_nonneg σ)]
    linarith
  have hint_exp : Integrable (fun ω ↦ Real.exp (l * Y ω)) μ :=
    (hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF hW).integrable_exp_mul h4σl
  refine ⟨hint_exp, ?_⟩
  let F : ℕ → Ω → ℝ := fun k ω ↦ (l * Y ω) ^ k / (k.factorial : ℝ)
  have hY_meas : AEStronglyMeasurable Y μ := hY_int.aestronglyMeasurable
  have hW2k_int (k : ℕ) : Integrable (fun ω ↦ W ω ^ (2 * k)) μ :=
    integrable_pow_two_mul_of_hasSubgaussianMGF hW k
  have hF_pt (k : ℕ) (ω : Ω) :
      ‖F k ω‖ ≤ (|l| ^ k / (k.factorial : ℝ)) * W ω ^ (2 * k) + |l| ^ k / (k.factorial : ℝ) := by
    change |(l * Y ω) ^ k / (k.factorial : ℝ)| ≤ _
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [abs_div, abs_pow, abs_mul, abs_of_pos hfac_pos]
    calc (|l| * |Y ω|) ^ k / (k.factorial : ℝ)
        = (|l| ^ k / (k.factorial : ℝ)) * |Y ω| ^ k := by rw [mul_pow]; ring
      _ ≤ (|l| ^ k / (k.factorial : ℝ)) * (W ω ^ (2 * k) + 1) :=
          mul_le_mul_of_nonneg_left (abs_sq_sub_pow_le hμ0 hW2 k) (by positivity)
      _ = (|l| ^ k / (k.factorial : ℝ)) * W ω ^ (2 * k) + |l| ^ k / (k.factorial : ℝ) := by ring
  have hF_int (k : ℕ) : Integrable (F k) μ := by
    have hmeas_k : AEStronglyMeasurable (F k) μ := by
      simpa [F, div_eq_mul_inv] using ((hY_meas.const_mul l).pow k).mul_const (k.factorial : ℝ)⁻¹
    exact (((hW2k_int k).const_mul (|l| ^ k / (k.factorial : ℝ))).add
      (integrable_const (|l| ^ k / (k.factorial : ℝ)))).mono' hmeas_k
      (Filter.Eventually.of_forall (hF_pt k))
  have hF_norm_bound (k : ℕ) (hk : 1 ≤ k) :
      ∫ ω, ‖F k ω‖ ∂μ ≤ 2 * (2 * σ ^ 2 * |l|) ^ k + |l| ^ k / (k.factorial : ℝ) := by
    set c_k : ℝ := |l| ^ k / (k.factorial : ℝ)
    have hrhs_int : Integrable (fun ω ↦ c_k * W ω ^ (2 * k) + c_k) μ :=
      ((hW2k_int k).const_mul c_k).add (integrable_const c_k)
    calc ∫ ω, ‖F k ω‖ ∂μ
        ≤ ∫ ω, (c_k * W ω ^ (2 * k) + c_k) ∂μ := integral_mono (hF_int k).norm hrhs_int (hF_pt k)
      _ = c_k * (∫ ω, W ω ^ (2 * k) ∂μ) + c_k := by
          rw [integral_add ((hW2k_int k).const_mul c_k) (integrable_const c_k),
            integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ c_k * (2 * (k.factorial : ℝ) * (2 * σ ^ 2) ^ k) + c_k := by
          gcongr; exact integral_pow_two_mul_le_of_hasSubgaussianMGF hW hk
      _ = 2 * (2 * σ ^ 2 * |l|) ^ k + c_k := by
          dsimp [c_k]
          have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          rw [mul_pow (2 * σ ^ 2) |l| k]
          field_simp
  have hgeom1 : Summable (fun k : ℕ ↦ 2 * (2 * σ ^ 2 * |l|) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 2
  have hexp_abs : Summable (fun k : ℕ ↦ |l| ^ k / (k.factorial : ℝ)) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) |l|).summable
  have hF_sum : Summable (fun k : ℕ ↦ ∫ ω, ‖F k ω‖ ∂μ) := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ hF_norm_bound (k + 1) (by omega))
      ((summable_nat_add_iff 1).mpr (hgeom1.add hexp_abs))
  have htsum_pt (ω : Ω) : ∑' k : ℕ, F k ω = Real.exp (l * Y ω) := by
    simpa [F, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (l * Y ω)).tsum_eq
  have hmgf_eq : mgf Y μ l = ∑' k : ℕ, ∫ ω, F k ω ∂μ := by
    rw [mgf, ← funext htsum_pt, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have h0 : ∫ ω, F 0 ω ∂μ = 1 := by simp [F]
  have h1 : ∫ ω, F 1 ω ∂μ = 0 := by
    simp only [F, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [integral_const_mul, hY_zero, mul_zero]
  have hint_sum : Summable (fun k : ℕ ↦ ∫ ω, F k ω ∂μ) :=
    hF_sum.of_norm_bounded fun k ↦ norm_integral_le_integral_norm (F k)
  rw [hmgf_eq, hint_sum.tsum_eq_zero_add, h0]
  have hint_sum1 : Summable (fun k : ℕ ↦ ∫ ω, F (k + 1) ω ∂μ) :=
    (summable_nat_add_iff 1).mpr hint_sum
  rw [hint_sum1.tsum_eq_zero_add, h1, zero_add]
  have hterm_le (k : ℕ) :
      ∫ ω, F (k + 2) ω ∂μ ≤ 2 * (2 * σ ^ 2 * |l|) ^ (k + 2) + (1 / 2 : ℝ) * |l| ^ (k + 2) := by
    have hfac2 : (2 : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast (show 2 ≤ (k + 2).factorial by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        have h1 : 1 ≤ (k + 1) * k.factorial := Nat.mul_pos (Nat.succ_pos k) (Nat.factorial_pos k)
        exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) h1))
    calc ∫ ω, F (k + 2) ω ∂μ
        ≤ ‖∫ ω, F (k + 2) ω ∂μ‖ := le_norm_self _
      _ ≤ ∫ ω, ‖F (k + 2) ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ 2 * (2 * σ ^ 2 * |l|) ^ (k + 2) + |l| ^ (k + 2) / ((k + 2).factorial : ℝ) :=
          hF_norm_bound (k + 2) (by omega)
      _ ≤ 2 * (2 * σ ^ 2 * |l|) ^ (k + 2) + (1 / 2 : ℝ) * |l| ^ (k + 2) := by
          gcongr
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg l) _) zero_lt_two hfac2
  have hmaj1 : HasSum (fun k : ℕ ↦ 2 * (2 * σ ^ 2 * |l|) ^ (k + 2))
      (8 * σ ^ 4 * l ^ 2 / (1 - 2 * σ ^ 2 * |l|)) := by
    have hg := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 2 * σ ^ 2 * |l|)
      (by linarith)).mul_left (2 * (2 * σ ^ 2 * |l|) ^ 2)
    convert hg using 1
    · ext k; rw [pow_add]; ring
    · rw [mul_pow, mul_pow, sq_abs]; ring
  have hmaj2 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * |l| ^ (k + 2))
      (l ^ 2 / (2 * (1 - |l|))) := by
    have hg := (hasSum_geometric_of_lt_one (abs_nonneg l) (by linarith)).mul_left
      ((1 / 2 : ℝ) * |l| ^ 2)
    convert hg using 1
    · ext k; rw [pow_add]; ring
    · have h1l : 1 - |l| ≠ 0 := by linarith
      rw [sq_abs]; field_simp
  have htail_le : (∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ) ≤
      8 * σ ^ 4 * l ^ 2 / (1 - 2 * σ ^ 2 * |l|) + l ^ 2 / (2 * (1 - |l|)) := by
    rw [← (hmaj1.add hmaj2).tsum_eq]
    exact ((summable_nat_add_iff 2).mpr hint_sum).tsum_le_tsum hterm_le (hmaj1.add hmaj2).summable
  calc 1 + ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ
      ≤ 1 + (8 * σ ^ 4 * l ^ 2 / (1 - 2 * σ ^ 2 * |l|) + l ^ 2 / (2 * (1 - |l|))) := by
        linarith
    _ = 1 + (8 * σ ^ 4 / (1 - 2 * σ ^ 2 * |l|) + 1 / (2 * (1 - |l|))) * l ^ 2 := by ring
    _ ≤ Real.exp ((8 * σ ^ 4 / (1 - 2 * σ ^ 2 * |l|) + 1 / (2 * (1 - |l|))) * l ^ 2) := by
        linarith [Real.add_one_le_exp
          ((8 * σ ^ 4 / (1 - 2 * σ ^ 2 * |l|) + 1 / (2 * (1 - |l|))) * l ^ 2)]

private lemma measureReal_abs_avg_sq_sub_ge_le_of_tilt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {W : Fin n → Ω → ℝ} {σ C s : ℝ} (hC : 0 < C)
    (hindep : iIndepFun (fun k ω ↦ W k ω ^ 2 - ∫ ω', W k ω' ^ 2 ∂μ) μ)
    (hW : ∀ k, HasSubgaussianMGF (W k) (σ ^ 2).toNNReal μ)
    (hW2 : ∀ k, ∫ ω', W k ω' ^ 2 ∂μ ≤ 1)
    (hs_nonneg : 0 ≤ s)
    (hl1 : s / (2 * C) ≤ 1 / 2)
    (hl2 : 2 * σ ^ 2 * (s / (2 * C)) ≤ 1 / 8)
    (hc_le : 8 * σ ^ 4 / (1 - 2 * σ ^ 2 * (s / (2 * C))) + 1 / (2 * (1 - s / (2 * C))) ≤ C) :
    μ.real {ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (W k ω ^ 2 - ∫ ω', W k ω' ^ 2 ∂μ)|} ≤
      2 * Real.exp (-(n : ℝ) * s ^ 2 / (4 * C)) := by
  rcases eq_or_lt_of_le hs_nonneg with rfl | hs_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  set Y : Fin n → Ω → ℝ := fun k ω ↦ W k ω ^ 2 - ∫ ω', W k ω' ^ 2 ∂μ
  set l : ℝ := s / (2 * C)
  have hl_pos : 0 < l := div_pos hs_pos (by positivity)
  have hl_abs : |l| = l := abs_of_pos hl_pos
  have hY_meas (k : Fin n) : AEMeasurable (Y k) μ :=
    ((hW k).aemeasurable.pow_const 2).sub_const _
  have htail_one_side (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      μ.real {ω | (n : ℝ) * s ≤ ∑ k : Fin n, ε * Y k ω} ≤
        Real.exp (-(n : ℝ) * s ^ 2 / (4 * C)) := by
    have hε_abs : |ε * l| = l := by rcases hε with rfl | rfl <;> simp [hl_abs]
    have hmgf_k (k : Fin n) :
        Integrable (fun ω ↦ Real.exp ((ε * l) * Y k ω)) μ ∧
          mgf (Y k) μ (ε * l) ≤ Real.exp (C * l ^ 2) := by
      have hm := mgf_sq_sub_integral_le_of_hasSubgaussianMGF (hW k) (hW2 k)
        (l := ε * l) (by rwa [hε_abs]) (by rwa [hε_abs])
      refine ⟨hm.1, hm.2.trans (Real.exp_le_exp.mpr ?_)⟩
      have hsq : (ε * l) ^ 2 = l ^ 2 := by rcases hε with rfl | rfl <;> ring
      rw [hε_abs, hsq]
      exact mul_le_mul_of_nonneg_right hc_le (sq_nonneg l)
    have hεY_indep : iIndepFun (fun k ω ↦ ε * Y k ω) μ :=
      Kernel.iIndepFun.comp hindep (fun _ x ↦ ε * x) (fun _ ↦ measurable_const.mul measurable_id)
    have hεY_meas (k : Fin n) : AEMeasurable (fun ω ↦ ε * Y k ω) μ := (hY_meas k).const_mul ε
    have hint_sum : Integrable (fun ω ↦ Real.exp (l * ∑ k : Fin n, (ε * Y k ω))) μ := by
      refine hεY_indep.integrable_exp_mul_fun_sum (s := Finset.univ) fun k _ ↦ ?_
      simpa [mul_assoc, mul_left_comm l ε] using (hmgf_k k).1
    calc μ.real {ω | (n : ℝ) * s ≤ ∑ k : Fin n, ε * Y k ω}
        ≤ Real.exp (-l * ((n : ℝ) * s)) * mgf (fun ω ↦ ∑ k : Fin n, ε * Y k ω) μ l :=
          measure_ge_le_exp_mul_mgf ((n : ℝ) * s) hl_pos.le hint_sum
      _ = Real.exp (-l * ((n : ℝ) * s)) * ∏ k : Fin n, mgf (fun ω ↦ ε * Y k ω) μ l := by
          rw [hεY_indep.mgf_sum_of_aemeasurable (s := Finset.univ) fun k _ ↦ hεY_meas k]
      _ ≤ Real.exp (-l * ((n : ℝ) * s)) * ∏ _k : Fin n, Real.exp (C * l ^ 2) := by
          gcongr with k _
          · intro _ _; exact mgf_nonneg
          · rw [mgf_const_mul]; exact (hmgf_k k).2
      _ = Real.exp (-(n : ℝ) * s ^ 2 / (4 * C)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_natCast_mul,
            ← Real.exp_add]
          congr 1; dsimp [l]; have hC0 : C ≠ 0 := hC.ne'; field_simp; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hset : {ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, Y k ω|} ⊆
      {ω | (n : ℝ) * s ≤ ∑ k : Fin n, (1 : ℝ) * Y k ω} ∪
        {ω | (n : ℝ) * s ≤ ∑ k : Fin n, (-1 : ℝ) * Y k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hn_pos] at hω
    have hns : (n : ℝ) * s ≤ |∑ k : Fin n, Y k ω| := by
      have := mul_le_mul_of_nonneg_left hω hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
    rcases le_abs.mp hns with h1 | h2
    · left; simpa using h1
    · right; simp only [Set.mem_ofPred_eq, neg_one_mul, Finset.sum_neg_distrib]; exact h2
  calc μ.real {ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, Y k ω|}
      ≤ μ.real ({ω | (n : ℝ) * s ≤ ∑ k : Fin n, (1 : ℝ) * Y k ω} ∪
          {ω | (n : ℝ) * s ≤ ∑ k : Fin n, (-1 : ℝ) * Y k ω}) := measureReal_mono hset
    _ ≤ μ.real {ω | (n : ℝ) * s ≤ ∑ k : Fin n, (1 : ℝ) * Y k ω} +
          μ.real {ω | (n : ℝ) * s ≤ ∑ k : Fin n, (-1 : ℝ) * Y k ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-(n : ℝ) * s ^ 2 / (4 * C)) + Real.exp (-(n : ℝ) * s ^ 2 / (4 * C)) :=
        add_le_add (htail_one_side 1 (Or.inl rfl)) (htail_one_side (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-(n : ℝ) * s ^ 2 / (4 * C)) := by ring

private lemma measureReal_abs_sampleSecondMoment_sub_ge_le_core {Ω ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M C t : ℝ}
    (hC : 0 < C) (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i) (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i, HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t)
    (hl1 : (t / (2 * M)) / (2 * C) ≤ 1 / 2)
    (hl2 : 2 * σ ^ 2 * ((t / (2 * M)) / (2 * C)) ≤ 1 / 8)
    (hc_le : 8 * σ ^ 4 / (1 - 2 * σ ^ 2 * ((t / (2 * M)) / (2 * C))) +
      1 / (2 * (1 - (t / (2 * M)) / (2 * C))) ≤ C)
    (i j : ι) :
    μ.real {ω | t ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * Real.exp (-(n : ℝ) * t ^ 2 / (16 * C * M ^ 2)) := by
  have hM_pos : 0 < M := (hdiag_pos i).trans_le (hdiag_le i)
  set si : ℝ := Real.sqrt (S i i)
  set sj : ℝ := Real.sqrt (S j j)
  have hsi_pos : 0 < si := Real.sqrt_pos.mpr (hdiag_pos i)
  have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (hdiag_pos j)
  set Wp : Fin n → Ω → ℝ := fun k ω ↦ (X k ω i / si + X k ω j / sj) / 2
  set Wm : Fin n → Ω → ℝ := fun k ω ↦ (X k ω i / si - X k ω j / sj) / 2
  have hWp_subG (k : Fin n) : HasSubgaussianMGF (Wp k) (σ ^ 2).toNNReal μ :=
    hasSubgaussianMGF_half_add (hsubG k i) (hsubG k j)
  have hWm_subG (k : Fin n) : HasSubgaussianMGF (Wm k) (σ ^ 2).toNNReal μ :=
    hasSubgaussianMGF_half_sub (hsubG k i) (hsubG k j)
  have hU_sq (k : Fin n) (a : ι) : ∫ ω, (X k ω a / Real.sqrt (S a a)) ^ 2 ∂μ = 1 := by
    have hsa : Real.sqrt (S a a) ^ 2 = S a a := Real.sq_sqrt (hdiag_pos a).le
    have heq : (fun ω ↦ (X k ω a / Real.sqrt (S a a)) ^ 2) =
        fun ω ↦ (S a a)⁻¹ * (X k ω a * X k ω a) := by
      ext ω; rw [div_pow, hsa]; ring
    rw [heq, integral_const_mul, hmean k a a, inv_mul_cancel₀ (hdiag_pos a).ne']
  have hW_sq_le (k : Fin n) :
      (∫ ω, Wp k ω ^ 2 ∂μ ≤ 1) ∧ (∫ ω, Wm k ω ^ 2 ∂μ ≤ 1) := by
    have hUi_int : Integrable (fun ω ↦ (X k ω i / si) ^ 2) μ :=
      ((hsubG k i).memLp 2).integrable_sq
    have hUj_int : Integrable (fun ω ↦ (X k ω j / sj) ^ 2) μ :=
      ((hsubG k j).memLp 2).integrable_sq
    have hmaj_int : Integrable (fun ω ↦ ((X k ω i / si) ^ 2 + (X k ω j / sj) ^ 2) / 2) μ :=
      (hUi_int.add hUj_int).div_const 2
    have hmaj_eq : ∫ ω, ((X k ω i / si) ^ 2 + (X k ω j / sj) ^ 2) / 2 ∂μ = 1 := by
      rw [integral_div, integral_add hUi_int hUj_int, hU_sq k i, hU_sq k j]; norm_num
    refine ⟨(integral_mono ((hWp_subG k).memLp 2).integrable_sq hmaj_int fun ω ↦ ?_).trans_eq
        hmaj_eq,
      (integral_mono ((hWm_subG k).memLp 2).integrable_sq hmaj_int fun ω ↦ ?_).trans_eq hmaj_eq⟩
    · dsimp [Wp]; nlinarith [sq_nonneg (X k ω i / si - X k ω j / sj)]
    · dsimp [Wm]; nlinarith [sq_nonneg (X k ω i / si + X k ω j / sj)]
  have hWp_indep : iIndepFun (fun k ω ↦ Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ) μ := by
    refine Kernel.iIndepFun.comp hindep
      (fun k (v : ι → ℝ) ↦ ((v i / si + v j / sj) / 2) ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ) fun k ↦ ?_
    have hvi : Measurable (fun v : ι → ℝ ↦ v i) := measurable_pi_apply i
    have hvj : Measurable (fun v : ι → ℝ ↦ v j) := measurable_pi_apply j
    fun_prop
  have hWm_indep : iIndepFun (fun k ω ↦ Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ) μ := by
    refine Kernel.iIndepFun.comp hindep
      (fun k (v : ι → ℝ) ↦ ((v i / si - v j / sj) / 2) ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ) fun k ↦ ?_
    have hvi : Measurable (fun v : ι → ℝ ↦ v i) := measurable_pi_apply i
    have hvj : Measurable (fun v : ι → ℝ ↦ v j) := measurable_pi_apply j
    fun_prop
  have hpol_mean (k : Fin n) :
      ∫ ω', Wp k ω' ^ 2 ∂μ - ∫ ω', Wm k ω' ^ 2 ∂μ = S i j / (si * sj) := by
    rw [← integral_sub ((hWp_subG k).memLp 2).integrable_sq ((hWm_subG k).memLp 2).integrable_sq]
    have hpt : (fun ω' ↦ Wp k ω' ^ 2 - Wm k ω' ^ 2) =
        fun ω' ↦ (si * sj)⁻¹ * (X k ω' i * X k ω' j) := by
      ext ω'; dsimp [Wp, Wm]; field_simp; ring
    rw [hpt, integral_const_mul, hmean k i j, div_eq_inv_mul]
  have herr_le (ω : Ω) :
      |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j| ≤
        M * |(n : ℝ)⁻¹ * ∑ k : Fin n, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ)| +
          M * |(n : ℝ)⁻¹ * ∑ k : Fin n, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ)| := by
    rw [sampleSecondMoment_sub_eq_scale_mul hn (fun k l ↦ X k ω l) S i j
      (hdiag_pos i) (hdiag_pos j)]
    have hsum_eq :
        (∑ k : Fin n, ((X k ω i / si) * (X k ω j / sj) - S i j / (si * sj))) =
          (∑ k : Fin n, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ)) -
            ∑ k : Fin n, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hpol_mean k]; dsimp [Wp, Wm]; ring
    rw [hsum_eq, mul_sub, abs_mul, abs_of_pos (mul_pos hsi_pos hsj_pos)]
    have hscale : si * sj ≤ M := sqrt_mul_sqrt_le_of_le (hdiag_pos i).le (hdiag_le i) (hdiag_le j)
    calc (si * sj) * |(n : ℝ)⁻¹ * ∑ k, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ) -
            (n : ℝ)⁻¹ * ∑ k, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ)|
        ≤ M * |(n : ℝ)⁻¹ * ∑ k, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ) -
            (n : ℝ)⁻¹ * ∑ k, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ)| :=
          mul_le_mul_of_nonneg_right hscale (abs_nonneg _)
      _ ≤ M * (|(n : ℝ)⁻¹ * ∑ k, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ)| +
            |(n : ℝ)⁻¹ * ∑ k, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) hM_pos.le
      _ = M * |(n : ℝ)⁻¹ * ∑ k, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ)| +
            M * |(n : ℝ)⁻¹ * ∑ k, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ)| := mul_add _ _ _
  set s : ℝ := t / (2 * M)
  have hs_nonneg : 0 ≤ s := div_nonneg ht_nonneg (by positivity)
  have hsub_union :
      {ω | t ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ⊆
        {ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ)|} ∪
          {ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have htot := hω.trans (herr_le ω)
    by_contra! hlt
    have h1 := mul_lt_mul_of_pos_left hlt.1 hM_pos
    have h2 := mul_lt_mul_of_pos_left hlt.2 hM_pos
    have hMs : M * s + M * s = t := by dsimp [s]; field_simp; ring
    linarith
  have hbp := measureReal_abs_avg_sq_sub_ge_le_of_tilt hn hC hWp_indep hWp_subG
    (fun k ↦ (hW_sq_le k).1) hs_nonneg hl1 hl2 hc_le
  have hbm := measureReal_abs_avg_sq_sub_ge_le_of_tilt hn hC hWm_indep hWm_subG
    (fun k ↦ (hW_sq_le k).2) hs_nonneg hl1 hl2 hc_le
  have hexp_eq : -(n : ℝ) * s ^ 2 / (4 * C) = -(n : ℝ) * t ^ 2 / (16 * C * M ^ 2) := by
    dsimp [s]; have hM0 : M ≠ 0 := hM_pos.ne'; have hC0 : C ≠ 0 := hC.ne'; field_simp; ring
  calc μ.real {ω | t ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|}
      ≤ μ.real ({ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ)|} ∪
          {ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ)|}) :=
        measureReal_mono hsub_union
    _ ≤ μ.real {ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (Wp k ω ^ 2 - ∫ ω', Wp k ω' ^ 2 ∂μ)|} +
          μ.real {ω | s ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, (Wm k ω ^ 2 - ∫ ω', Wm k ω' ^ 2 ∂μ)|} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(n : ℝ) * s ^ 2 / (4 * C)) +
          2 * Real.exp (-(n : ℝ) * s ^ 2 / (4 * C)) := add_le_add hbp hbm
    _ = 4 * Real.exp (-(n : ℝ) * t ^ 2 / (16 * C * M ^ 2)) := by rw [hexp_eq]; ring

end Helpers

/-! ### 2. Sub-Gaussian sample second-moment entrywise concentration -/

section SubGaussian

/-- **Sub-Gaussian single-entry concentration of the empirical second-moment matrix** (wide
deviation regime): for `n ≥ 1` independent observations `X : Fin n → Ω → ι → ℝ` with population
second moment `S`, positive diagonal bounded above by `M`, and standardized coordinates
`X k · i / √(S i i)` having `(σ ^ 2).toNNReal`-sub-Gaussian MGF, every entry `(i, j)` satisfies
`μ.real {ω | t ≤ |sampleSecondMoment X_ω i j - S i j|} ≤
4 * exp (-n * t ^ 2 / (128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2))` for all
`0 ≤ t ≤ 8 * (1 + 4 * σ ^ 2) * M`. -/
theorem measureReal_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M t : ℝ}
    (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i,
      HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 8 * (1 + 4 * σ ^ 2) * M) (i j : ι) :
    μ.real {ω | t ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * Real.exp (-(n : ℝ) * t ^ 2 / (128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2)) := by
  have hM_pos : 0 < M := (hdiag_pos i).trans_le (hdiag_le i)
  set q : ℝ := 1 + 4 * σ ^ 2
  have hq : 1 ≤ q := by dsimp [q]; nlinarith [sq_nonneg σ]
  set C : ℝ := 8 * q ^ 2
  have hC : 0 < C := by positivity
  set l : ℝ := (t / (2 * M)) / (2 * C)
  have hs_le : t / (2 * M) ≤ 4 * q := by rw [div_le_iff₀ (by positivity)]; linarith
  have hl_nonneg : 0 ≤ l := div_nonneg (div_nonneg ht_nonneg (by positivity)) (by positivity)
  have hl_le : l ≤ 1 / (4 * q) := by
    dsimp [l, C]
    have hq0 : q ≠ 0 := by linarith
    calc (t / (2 * M)) / (2 * (8 * q ^ 2))
        = (t / (2 * M)) / (16 * q ^ 2) := by ring
      _ ≤ (4 * q) / (16 * q ^ 2) := div_le_div_of_nonneg_right hs_le (by positivity)
      _ = 1 / (4 * q) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
  have hl1 : l ≤ 1 / 4 := hl_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hl2 : 2 * σ ^ 2 * l ≤ 1 / 8 := by
    calc 2 * σ ^ 2 * l ≤ 2 * σ ^ 2 * (1 / (4 * q)) :=
          mul_le_mul_of_nonneg_left hl_le (by positivity)
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          dsimp [q]; nlinarith [sq_nonneg σ]
  have hc_le : 8 * σ ^ 4 / (1 - 2 * σ ^ 2 * l) + 1 / (2 * (1 - l)) ≤ C := by
    have h1 : 8 * σ ^ 4 / (1 - 2 * σ ^ 2 * l) ≤ 16 * σ ^ 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (σ ^ 2)]
    have h2 : 1 / (2 * (1 - l)) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    dsimp [C, q]; nlinarith [sq_nonneg σ]
  have hcore := measureReal_abs_sampleSecondMoment_sub_ge_le_core hn hC hindep hmean hdiag_pos
    hdiag_le hsubG ht_nonneg (hl1.trans (by norm_num)) hl2 hc_le i j
  refine hcore.trans_eq ?_
  congr 2; dsimp [C, q]; ring

/-- Strict-inequality single-entry sub-Gaussian concentration of `TauCeti.sampleSecondMoment`
in the wide deviation regime `0 ≤ t ≤ 8 * (1 + 4 * σ ^ 2) * M`. -/
theorem measureReal_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M t : ℝ}
    (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i,
      HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 8 * (1 + 4 * σ ^ 2) * M) (i j : ι) :
    μ.real {ω | t < |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * Real.exp (-(n : ℝ) * t ^ 2 / (128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2)) := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF hn hindep hmean
      hdiag_pos hdiag_le hsubG ht_nonneg ht_le i j)
  intro _ h; exact Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp h))

/-- **Sub-Gaussian entrywise-maximum concentration of the empirical second-moment matrix** (wide
deviation regime): for finite index type `ι`, the probability that some entry `(i, j)` of
`TauCeti.sampleSecondMoment` deviates from `S i j` by at least `t`
(`0 ≤ t ≤ 8 * (1 + 4 * σ ^ 2) * M`) is at most
`4 * (Fintype.card ι : ℝ) ^ 2 * exp (-n * t ^ 2 / (128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2))`. -/
theorem measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M t : ℝ}
    (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i,
      HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 8 * (1 + 4 * σ ^ 2) * M) :
    μ.real {ω | ∃ i j : ι,
        t ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (-(n : ℝ) * t ^ 2 / (128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2)) :=
  (measureReal_exists_pair_le_card_sq_mul fun i j ↦
    measureReal_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF hn hindep hmean
      hdiag_pos hdiag_le hsubG ht_nonneg ht_le i j).trans_eq (by ring)

/-- Strict-inequality entrywise-maximum sub-Gaussian concentration of `TauCeti.sampleSecondMoment`
in the wide deviation regime `0 ≤ t ≤ 8 * (1 + 4 * σ ^ 2) * M`. -/
theorem measureReal_exists_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M t : ℝ}
    (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i,
      HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 8 * (1 + 4 * σ ^ 2) * M) :
    μ.real {ω | ∃ i j : ι,
        t < |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (-(n : ℝ) * t ^ 2 / (128 * (1 + 4 * σ ^ 2) ^ 2 * M ^ 2)) := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF hn hindep hmean
      hdiag_pos hdiag_le hsubG ht_nonneg ht_le)
  rintro _ ⟨i, j, h⟩; exact ⟨i, j, le_of_lt h⟩

/-- **Sharpened small-deviation sub-Gaussian single-entry concentration** of
`TauCeti.sampleSecondMoment`: for `0 ≤ t ≤ 8 * M` (in particular for `0 < t ≤ (1 / 10) * M`),
choosing tilt proportional to `(1 + σ ^ 2) ^ (-2)` improves the variance factor from
`128 * (1 + 4 * σ ^ 2) ^ 2` to `128 * (1 + σ ^ 2) ^ 2`. -/
theorem measureReal_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF_small
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M t : ℝ}
    (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i,
      HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 8 * M) (i j : ι) :
    μ.real {ω | t ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * Real.exp (-(n : ℝ) * t ^ 2 / (128 * (1 + σ ^ 2) ^ 2 * M ^ 2)) := by
  have hM_pos : 0 < M := (hdiag_pos i).trans_le (hdiag_le i)
  set q : ℝ := 1 + σ ^ 2
  have hq : 1 ≤ q := by dsimp [q]; nlinarith [sq_nonneg σ]
  set C : ℝ := 8 * q ^ 2
  have hC : 0 < C := by positivity
  set l : ℝ := (t / (2 * M)) / (2 * C)
  have hs_le : t / (2 * M) ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hl_nonneg : 0 ≤ l := div_nonneg (div_nonneg ht_nonneg (by positivity)) (by positivity)
  have hl_le : l ≤ 1 / (4 * q ^ 2) := by
    dsimp [l, C]
    calc (t / (2 * M)) / (2 * (8 * q ^ 2))
        = (t / (2 * M)) / (16 * q ^ 2) := by ring
      _ ≤ 4 / (16 * q ^ 2) := div_le_div_of_nonneg_right hs_le (by positivity)
      _ = 1 / (4 * q ^ 2) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
  have hl1 : l ≤ 1 / 4 := hl_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have h2σl_le : 2 * σ ^ 2 * l ≤ σ ^ 2 / (2 * q ^ 2) := by
    calc 2 * σ ^ 2 * l ≤ 2 * σ ^ 2 * (1 / (4 * q ^ 2)) :=
          mul_le_mul_of_nonneg_left hl_le (by positivity)
      _ = σ ^ 2 / (2 * q ^ 2) := by
        rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
        ring
  have hl2 : 2 * σ ^ 2 * l ≤ 1 / 8 := h2σl_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp [q]; nlinarith [sq_nonneg (1 - σ ^ 2)])
  have hc_le : 8 * σ ^ 4 / (1 - 2 * σ ^ 2 * l) + 1 / (2 * (1 - l)) ≤ C := by
    have h2 : 1 / (2 * (1 - l)) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : 8 * σ ^ 4 / (1 - 2 * σ ^ 2 * l) ≤ C - 1 := by
      rw [div_le_iff₀ (by linarith)]
      have hprod : (C - 1) * (2 * σ ^ 2 * l) ≤ 4 * σ ^ 2 := by
        calc (C - 1) * (2 * σ ^ 2 * l)
            ≤ C * (σ ^ 2 / (2 * q ^ 2)) :=
              mul_le_mul (by linarith) h2σl_le (by positivity) (by positivity)
          _ = 4 * σ ^ 2 := by
            dsimp [C]
            rw [mul_div_assoc', div_eq_iff (by positivity)]
            ring
      have hC_expand : C - 1 - 4 * σ ^ 2 = 7 + 12 * σ ^ 2 + 8 * σ ^ 4 := by
        dsimp [C, q]; ring
      linarith [sq_nonneg σ]
    linarith
  have hcore := measureReal_abs_sampleSecondMoment_sub_ge_le_core hn hC hindep hmean hdiag_pos
    hdiag_le hsubG ht_nonneg (hl1.trans (by norm_num)) hl2 hc_le i j
  refine hcore.trans_eq ?_
  congr 2; dsimp [C, q]; ring

/-- Strict-inequality sharpened small-deviation single-entry sub-Gaussian concentration of
`TauCeti.sampleSecondMoment` for `0 ≤ t ≤ 8 * M`. -/
theorem measureReal_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF_small
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M t : ℝ}
    (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i,
      HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 8 * M) (i j : ι) :
    μ.real {ω | t < |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * Real.exp (-(n : ℝ) * t ^ 2 / (128 * (1 + σ ^ 2) ^ 2 * M ^ 2)) := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF_small hn hindep hmean
      hdiag_pos hdiag_le hsubG ht_nonneg ht_le i j)
  intro _ h; exact Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp h))

/-- **Sharpened small-deviation sub-Gaussian entrywise-maximum concentration** of
`TauCeti.sampleSecondMoment` for finite index type `ι` and `0 ≤ t ≤ 8 * M` (in particular for
`0 < t ≤ (1 / 10) * M`), with denominator `128 * (1 + σ ^ 2) ^ 2 * M ^ 2`. -/
theorem measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF_small
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M t : ℝ}
    (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i,
      HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 8 * M) :
    μ.real {ω | ∃ i j : ι,
        t ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (-(n : ℝ) * t ^ 2 / (128 * (1 + σ ^ 2) ^ 2 * M ^ 2)) :=
  (measureReal_exists_pair_le_card_sq_mul fun i j ↦
    measureReal_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF_small hn hindep hmean
      hdiag_pos hdiag_le hsubG ht_nonneg ht_le i j).trans_eq (by ring)

/-- Strict-inequality sharpened small-deviation entrywise-maximum sub-Gaussian concentration of
`TauCeti.sampleSecondMoment` for `0 ≤ t ≤ 8 * M`. -/
theorem measureReal_exists_abs_sampleSecondMoment_sub_gt_le_of_hasSubgaussianMGF_small
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ} {σ M t : ℝ}
    (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hsubG : ∀ k i,
      HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) (σ ^ 2).toNNReal μ)
    (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 8 * M) :
    μ.real {ω | ∃ i j : ι,
        t < |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      4 * (Fintype.card ι : ℝ) ^ 2 *
        Real.exp (-(n : ℝ) * t ^ 2 / (128 * (1 + σ ^ 2) ^ 2 * M ^ 2)) := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_hasSubgaussianMGF_small hn hindep
      hmean hdiag_pos hdiag_le hsubG ht_nonneg ht_le)
  rintro _ ⟨i, j, h⟩; exact ⟨i, j, le_of_lt h⟩

end SubGaussian

/-! ### 3. Bounded-$4m$-th-moment sample second-moment entrywise concentration -/

section BoundedMoments

private lemma prod_abs_le_avg_pow_two_mul {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 * m) → ℝ) :
    ∏ u : Fin (2 * m), |a u| ≤ ((2 * m : ℕ) : ℝ)⁻¹ * ∑ u : Fin (2 * m), a u ^ (2 * m) := by
  have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.mpr (by omega)
  have hw_nn : ∀ u ∈ (Finset.univ : Finset (Fin (2 * m))), 0 ≤ ((2 * m : ℕ) : ℝ)⁻¹ :=
    fun _ _ ↦ by positivity
  have hw_sum : ∑ _u ∈ (Finset.univ : Finset (Fin (2 * m))), ((2 * m : ℕ) : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ h2m_pos.ne']
  have hz_nn : ∀ u ∈ (Finset.univ : Finset (Fin (2 * m))), 0 ≤ a u ^ (2 * m) :=
    fun u _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg (a u)) m
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ ↦ ((2 * m : ℕ) : ℝ)⁻¹) (fun u ↦ a u ^ (2 * m)) hw_nn hw_sum hz_nn
  have hlhs : ∏ u : Fin (2 * m), (a u ^ (2 * m)) ^ (((2 * m : ℕ) : ℝ)⁻¹) =
      ∏ u : Fin (2 * m), |a u| := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have heven : a u ^ (2 * m) = |a u| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
    rw [heven, ← Real.rpow_natCast |a u| (2 * m), ← Real.rpow_mul (abs_nonneg _),
      mul_inv_cancel₀ h2m_pos.ne', Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum] at hamgm
  exact hamgm

private lemma card_words_without_singleton_fiber_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((Finset.univ : Finset (Fin (2 * m) → Fin n)).filter fun w ↦
        ∀ k ∈ Finset.univ.image w,
          2 ≤ (Finset.univ.filter fun u : Fin (2 * m) ↦ w u = k).card).card ≤
      m ^ (2 * m + 1) * n ^ m := by
  classical
  let W := (Finset.univ : Finset (Fin (2 * m) → Fin n)).filter fun w ↦
    ∀ k ∈ Finset.univ.image w, 2 ≤ (Finset.univ.filter fun u : Fin (2 * m) ↦ w u = k).card
  have himg_card (w : Fin (2 * m) → Fin n) (hw : w ∈ W) :
      1 ≤ (Finset.univ.image w).card ∧ (Finset.univ.image w).card ≤ m := by
    have hw' := (Finset.mem_filter.mp hw).2
    have hne : (Finset.univ.image w).Nonempty :=
      Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ w
    have hpart : ∑ k ∈ Finset.univ.image w,
        (Finset.univ.filter fun u : Fin (2 * m) ↦ w u = k).card = 2 * m := by
      simpa using (Finset.card_eq_sum_card_image w Finset.univ).symm
    have h2card : 2 * (Finset.univ.image w).card ≤ 2 * m := by
      calc 2 * (Finset.univ.image w).card
          = ∑ _k ∈ Finset.univ.image w, 2 := by simp [mul_comm]
        _ ≤ ∑ k ∈ Finset.univ.image w,
              (Finset.univ.filter fun u : Fin (2 * m) ↦ w u = k).card :=
            Finset.sum_le_sum hw'
        _ = 2 * m := hpart
    exact ⟨Finset.one_le_card.mpr hne, by omega⟩
  have hsub : W ⊆ (Finset.Icc 1 m).biUnion fun r ↦
      ((Finset.univ : Finset (Fin n)).powersetCard r).biUnion fun S ↦
        Finset.univ.filter fun w : Fin (2 * m) → Fin n ↦ ∀ u, w u ∈ S := by
    intro w hw
    obtain ⟨hr1, hrm⟩ := himg_card w hw
    rw [Finset.mem_biUnion]
    refine ⟨(Finset.univ.image w).card, Finset.mem_Icc.mpr ⟨hr1, hrm⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨Finset.univ.image w,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun u ↦ Finset.mem_image_of_mem w (Finset.mem_univ u)⟩
  have hcard_into (S : Finset (Fin n)) :
      (Finset.univ.filter fun w : Fin (2 * m) → Fin n ↦ ∀ u, w u ∈ S).card ≤
        S.card ^ (2 * m) := by
    let T := Finset.univ.filter fun w : Fin (2 * m) → Fin n ↦ ∀ u, w u ∈ S
    let f : T → (Fin (2 * m) → S) := fun w u ↦ ⟨w.val u, (Finset.mem_filter.mp w.property).2 u⟩
    have hf : Function.Injective f := by
      intro w₁ w₂ h
      apply Subtype.ext; funext u
      exact congr_arg Subtype.val (congr_fun h u)
    have hle := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_coe] using hle
  calc W.card
      ≤ ((Finset.Icc 1 m).biUnion fun r ↦
          ((Finset.univ : Finset (Fin n)).powersetCard r).biUnion fun S ↦
            Finset.univ.filter fun w : Fin (2 * m) → Fin n ↦ ∀ u, w u ∈ S).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.Icc 1 m,
          (((Finset.univ : Finset (Fin n)).powersetCard r).biUnion fun S ↦
            Finset.univ.filter fun w : Fin (2 * m) → Fin n ↦ ∀ u, w u ∈ S).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.Icc 1 m, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (Finset.univ.filter fun w : Fin (2 * m) → Fin n ↦ ∀ u, w u ∈ S).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.Icc 1 m, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          r ^ (2 * m) := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun S hS ↦ ?_
        have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
        exact (hcard_into S).trans_eq (by rw [hScard])
    _ = ∑ r ∈ Finset.Icc 1 m, Nat.choose n r * r ^ (2 * m) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Finset.card_powersetCard]
    _ ≤ ∑ _r ∈ Finset.Icc 1 m, n ^ m * m ^ (2 * m) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
        exact Nat.mul_le_mul ((Nat.choose_le_pow n r).trans (Nat.pow_le_pow_right hn hrm))
          (Nat.pow_le_pow_left hrm (2 * m))
    _ = m ^ (2 * m + 1) * n ^ m := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, pow_succ]
        ring

private lemma integral_sum_pow_two_mul_le_of_uniform_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Z : Fin n → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hindep : iIndepFun Z μ)
    (hint1 : ∀ k, Integrable (Z k) μ)
    (hzero : ∀ k, ∫ ω, Z k ω ∂μ = 0)
    (hint2m : ∀ k, Integrable (fun ω ↦ (Z k ω) ^ (2 * m)) μ)
    (hmom : ∀ k, ∫ ω, (Z k ω) ^ (2 * m) ∂μ ≤ B) :
    Integrable (fun ω ↦ (∑ k : Fin n, Z k ω) ^ (2 * m)) μ ∧
      ∫ ω, (∑ k : Fin n, Z k ω) ^ (2 * m) ∂μ ≤
        (m : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ m * B := by
  classical
  let s : Finset (Fin n) := Finset.univ
  have hexpand (ω : Ω) :
      (∑ k : Fin n, Z k ω) ^ (2 * m) =
        ∑ w : Fin (2 * m) → Fin n, ∏ u : Fin (2 * m), Z (w u) ω := by
    simpa [Fintype.piFinset_univ] using
      (Finset.sum_pow' (s := Finset.univ) (f := fun k ↦ Z k ω) (n := 2 * m))
  have hword_int (w : Fin (2 * m) → Fin n) :
      Integrable (fun ω ↦ ∏ u : Fin (2 * m), Z (w u) ω) μ := by
    simpa using integrable_word_prod hm (s := s) (fun k _ ↦ hint1 k) (fun k _ ↦ hint2m k)
      (fun u ↦ ⟨w u, Finset.mem_univ _⟩)
  have hsum_int : Integrable (fun ω ↦ (∑ k : Fin n, Z k ω) ^ (2 * m)) μ := by
    simp_rw [hexpand]
    exact integrable_finsetSum Finset.univ fun w _ ↦ hword_int w
  refine ⟨hsum_int, ?_⟩
  let W := (Finset.univ : Finset (Fin (2 * m) → Fin n)).filter fun w ↦
    ∀ k ∈ Finset.univ.image w, 2 ≤ (Finset.univ.filter fun u : Fin (2 * m) ↦ w u = k).card
  have hvanish (w : Fin (2 * m) → Fin n) (hw : w ∉ W) :
      ∫ ω, (∏ u : Fin (2 * m), Z (w u) ω) ∂μ = 0 := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hw
    obtain ⟨k₀, hk₀_img, hk₀_lt⟩ := hw
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hk₀_img
    have hpos : 1 ≤ (Finset.univ.filter fun u : Fin (2 * m) ↦ w u = w u₀).card :=
      Finset.one_le_card.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, rfl⟩⟩
    have hcard1 : (Finset.univ.filter fun u : Fin (2 * m) ↦ w u = w u₀).card = 1 := by omega
    let w' : Fin (2 * m) → s := fun u ↦ ⟨w u, Finset.mem_univ _⟩
    let i₀ : s := ⟨w u₀, Finset.mem_univ _⟩
    have hncard : {u : Fin (2 * m) | w' u = i₀}.ncard = 1 := by
      have hset : {u : Fin (2 * m) | w' u = i₀} =
          ((Finset.univ.filter fun u : Fin (2 * m) ↦ w u = w u₀) : Set (Fin (2 * m))) := by
        ext u; simp [w', i₀]
      rw [hset, Set.ncard_coe_finset, hcard1]
    simpa [w'] using integral_word_prod_eq_zero_of_ncard_fiber_eq_one hindep
      (fun k _ ↦ hint1 k) (fun k _ ↦ hint2m k) w' hncard (hzero (w u₀))
  have hword_le (w : Fin (2 * m) → Fin n) :
      ∫ ω, (∏ u : Fin (2 * m), Z (w u) ω) ∂μ ≤ B := by
    have hpt (ω : Ω) :
        ∏ u : Fin (2 * m), Z (w u) ω ≤
          ((2 * m : ℕ) : ℝ)⁻¹ * ∑ u : Fin (2 * m), (Z (w u) ω) ^ (2 * m) := by
      calc ∏ u : Fin (2 * m), Z (w u) ω
          ≤ |∏ u : Fin (2 * m), Z (w u) ω| := le_abs_self _
        _ = ∏ u : Fin (2 * m), |Z (w u) ω| := by rw [← Real.norm_eq_abs, norm_prod]; rfl
        _ ≤ ((2 * m : ℕ) : ℝ)⁻¹ * ∑ u : Fin (2 * m), (Z (w u) ω) ^ (2 * m) :=
            prod_abs_le_avg_pow_two_mul hm fun u ↦ Z (w u) ω
    have hrhs_int : Integrable (fun ω ↦
        ((2 * m : ℕ) : ℝ)⁻¹ * ∑ u : Fin (2 * m), (Z (w u) ω) ^ (2 * m)) μ :=
      (integrable_finsetSum Finset.univ fun u _ ↦ hint2m (w u)).const_mul _
    calc ∫ ω, (∏ u : Fin (2 * m), Z (w u) ω) ∂μ
        ≤ ∫ ω, (((2 * m : ℕ) : ℝ)⁻¹ * ∑ u : Fin (2 * m), (Z (w u) ω) ^ (2 * m)) ∂μ :=
          integral_mono (hword_int w) hrhs_int hpt
      _ = ((2 * m : ℕ) : ℝ)⁻¹ * ∑ u : Fin (2 * m), ∫ ω, (Z (w u) ω) ^ (2 * m) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun u _ ↦ hint2m (w u)]
      _ ≤ ((2 * m : ℕ) : ℝ)⁻¹ * ∑ _u : Fin (2 * m), B := by
          gcongr with u _; exact hmom (w u)
      _ = B := by
          have h2m0 : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ h2m0]
  calc ∫ ω, (∑ k : Fin n, Z k ω) ^ (2 * m) ∂μ
      = ∑ w : Fin (2 * m) → Fin n, ∫ ω, (∏ u : Fin (2 * m), Z (w u) ω) ∂μ := by
        simp_rw [hexpand]
        exact integral_finsetSum Finset.univ fun w _ ↦ hword_int w
    _ = ∑ w ∈ W, ∫ ω, (∏ u : Fin (2 * m), Z (w u) ω) ∂μ := by
        symm
        exact Finset.sum_subset (Finset.subset_univ W) fun w _ hw ↦ hvanish w hw
    _ ≤ ∑ _w ∈ W, B := Finset.sum_le_sum fun w _ ↦ hword_le w
    _ = (W.card : ℝ) * B := by simp [Finset.sum_const]
    _ ≤ ((m ^ (2 * m + 1) * n ^ m : ℕ) : ℝ) * B := by
        gcongr; exact_mod_cast card_words_without_singleton_fiber_le hn hm
    _ = (m : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ m * B := by push_cast; ring

private lemma integrable_and_integral_sampleSecondMoment_sub_pow_two_mul_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ}
    {M K_m : ℝ} (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hmemLp : ∀ k i, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k i, ∫ ω, (X k ω i / Real.sqrt (S i i)) ^ (4 * m) ∂μ ≤ K_m)
    (i j : ι) :
    Integrable
        (fun ω ↦ (TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j) ^ (2 * m)) μ ∧
      ∫ ω, (TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j) ^ (2 * m) ∂μ ≤
        (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) / (n : ℝ) ^ m := by
  have hM_pos : 0 < M := (hdiag_pos i).trans_le (hdiag_le i)
  have hk₀ : Fin n := ⟨0, by omega⟩
  have hK_nn : 0 ≤ K_m :=
    (integral_nonneg fun ω ↦ Even.pow_nonneg ⟨2 * m, by ring⟩ _).trans (hmom hk₀ i)
  set si : ℝ := Real.sqrt (S i i)
  set sj : ℝ := Real.sqrt (S j j)
  have hsi_pos : 0 < si := Real.sqrt_pos.mpr (hdiag_pos i)
  have hsj_pos : 0 < sj := Real.sqrt_pos.mpr (hdiag_pos j)
  set U : Fin n → Ω → ℝ := fun k ω ↦ X k ω i / si
  set V : Fin n → Ω → ℝ := fun k ω ↦ X k ω j / sj
  set ρ : ℝ := S i j / (si * sj)
  set Z : Fin n → Ω → ℝ := fun k ω ↦ U k ω * V k ω - ρ
  have hU_lp (k : Fin n) : MemLp (U k) (4 * m : ℕ) μ := by
    simpa [U, div_eq_inv_mul] using (hmemLp k i).const_mul si⁻¹
  have hV_lp (k : Fin n) : MemLp (V k) (4 * m : ℕ) μ := by
    simpa [V, div_eq_inv_mul] using (hmemLp k j).const_mul sj⁻¹
  have hU4m_int (k : Fin n) : Integrable (fun ω ↦ U k ω ^ (4 * m)) μ := by
    simpa [Real.norm_eq_abs, show 4 * m = 2 * (2 * m) by ring, pow_mul, sq_abs] using
      (hU_lp k).integrable_norm_pow (by omega)
  have hV4m_int (k : Fin n) : Integrable (fun ω ↦ V k ω ^ (4 * m)) μ := by
    simpa [Real.norm_eq_abs, show 4 * m = 2 * (2 * m) by ring, pow_mul, sq_abs] using
      (hV_lp k).integrable_norm_pow (by omega)
  have hU2_lp (k : Fin n) : MemLp (U k) 2 μ :=
    (hU_lp k).mono_exponent (by exact_mod_cast (show 2 ≤ 4 * m by omega))
  have hV2_lp (k : Fin n) : MemLp (V k) 2 μ :=
    (hV_lp k).mono_exponent (by exact_mod_cast (show 2 ≤ 4 * m by omega))
  have hUV_int (k : Fin n) : Integrable (fun ω ↦ U k ω * V k ω) μ :=
    (hU2_lp k).integrable_mul (hV2_lp k)
  have hZ_int1 (k : Fin n) : Integrable (Z k) μ := (hUV_int k).sub (integrable_const ρ)
  have hZ_zero (k : Fin n) : ∫ ω, Z k ω ∂μ = 0 := by
    dsimp [Z]
    rw [integral_sub (hUV_int k) (integrable_const ρ), integral_const, probReal_univ, one_smul]
    have hpt : (fun ω ↦ U k ω * V k ω) = fun ω ↦ (si * sj)⁻¹ * (X k ω i * X k ω j) := by
      ext ω; dsimp [U, V]; field_simp
    rw [hpt, integral_const_mul, hmean k i j, ← div_eq_inv_mul, sub_self]
  have hρ_abs : |ρ| ≤ 1 := by
    have hU_sq : ∫ ω, U hk₀ ω ^ 2 ∂μ = 1 := by
      have hsi2 : si ^ 2 = S i i := Real.sq_sqrt (hdiag_pos i).le
      have heq : (fun ω ↦ U hk₀ ω ^ 2) = fun ω ↦ (S i i)⁻¹ * (X hk₀ ω i * X hk₀ ω i) := by
        ext ω; dsimp [U]; rw [div_pow, hsi2]; ring
      rw [heq, integral_const_mul, hmean hk₀ i i, inv_mul_cancel₀ (hdiag_pos i).ne']
    have hV_sq : ∫ ω, V hk₀ ω ^ 2 ∂μ = 1 := by
      have hsj2 : sj ^ 2 = S j j := Real.sq_sqrt (hdiag_pos j).le
      have heq : (fun ω ↦ V hk₀ ω ^ 2) = fun ω ↦ (S j j)⁻¹ * (X hk₀ ω j * X hk₀ ω j) := by
        ext ω; dsimp [V]; rw [div_pow, hsj2]; ring
      rw [heq, integral_const_mul, hmean hk₀ j j, inv_mul_cancel₀ (hdiag_pos j).ne']
    have hρ_eq : ρ = ∫ ω, U hk₀ ω * V hk₀ ω ∂μ := by
      linarith [hZ_zero hk₀, integral_sub (hUV_int hk₀) (integrable_const ρ),
        show ∫ _ω : Ω, ρ ∂μ = ρ by simp]
    rw [hρ_eq]
    calc |∫ ω, U hk₀ ω * V hk₀ ω ∂μ|
        ≤ ∫ ω, |U hk₀ ω * V hk₀ ω| ∂μ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ U hk₀ ω * V hk₀ ω)
      _ ≤ ∫ ω, ((U hk₀ ω ^ 2 + V hk₀ ω ^ 2) / 2) ∂μ := by
          refine integral_mono (hUV_int hk₀).abs
            (((hU2_lp hk₀).integrable_sq.add (hV2_lp hk₀).integrable_sq).div_const 2) fun ω ↦ ?_
          rw [abs_le]
          exact ⟨by nlinarith [sq_nonneg (U hk₀ ω + V hk₀ ω)],
            by nlinarith [sq_nonneg (U hk₀ ω - V hk₀ ω)]⟩
      _ = 1 := by
          rw [integral_div, integral_add (hU2_lp hk₀).integrable_sq (hV2_lp hk₀).integrable_sq,
            hU_sq, hV_sq]
          norm_num
  have hρ_pow : ρ ^ (2 * m) ≤ 1 := by
    calc ρ ^ (2 * m) = |ρ| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      _ ≤ 1 ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg ρ) hρ_abs (2 * m)
      _ = 1 := one_pow _
  have hZ2m_pt (k : Fin n) (ω : Ω) :
      (Z k ω) ^ (2 * m) ≤
        2 ^ (2 * m) * ((U k ω ^ (4 * m) + V k ω ^ (4 * m)) / 2 + ρ ^ (2 * m)) := by
    have huv : (U k ω * V k ω) ^ (2 * m) ≤ (U k ω ^ (4 * m) + V k ω ^ (4 * m)) / 2 := by
      have hsq := sq_nonneg (U k ω ^ (2 * m) - V k ω ^ (2 * m))
      have hp1 : (U k ω ^ (2 * m)) ^ 2 = U k ω ^ (4 * m) := by rw [← pow_mul]; ring_nf
      have hp2 : (V k ω ^ (2 * m)) ^ 2 = V k ω ^ (4 * m) := by rw [← pow_mul]; ring_nf
      rw [mul_pow]; nlinarith
    have hdiff : (U k ω * V k ω - ρ) ^ (2 * m) ≤
        2 ^ (2 * m) * ((U k ω * V k ω) ^ (2 * m) + ρ ^ (2 * m)) := by
      set a := U k ω * V k ω
      have ha2m : 0 ≤ a ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg a) m
      have hb2m : 0 ≤ ρ ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg ρ) m
      have htri : |a - ρ| ≤ |a| + |ρ| := by
        simpa [Real.norm_eq_abs] using norm_sub_le a ρ
      rcases le_total |a| |ρ| with hab | hba
      · have hle : |a - ρ| ≤ 2 * |ρ| := by linarith
        calc (a - ρ) ^ (2 * m) = |a - ρ| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
          _ ≤ (2 * |ρ|) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) hle (2 * m)
          _ = 2 ^ (2 * m) * ρ ^ (2 * m) := by rw [mul_pow, pow_mul |ρ| 2 m, sq_abs, ← pow_mul]
          _ ≤ 2 ^ (2 * m) * (a ^ (2 * m) + ρ ^ (2 * m)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · have hle : |a - ρ| ≤ 2 * |a| := by linarith
        calc (a - ρ) ^ (2 * m) = |a - ρ| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
          _ ≤ (2 * |a|) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) hle (2 * m)
          _ = 2 ^ (2 * m) * a ^ (2 * m) := by rw [mul_pow, pow_mul |a| 2 m, sq_abs, ← pow_mul]
          _ ≤ 2 ^ (2 * m) * (a ^ (2 * m) + ρ ^ (2 * m)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hdiff.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hUV_avg_int (k : Fin n) :
      Integrable (fun ω ↦ (U k ω ^ (4 * m) + V k ω ^ (4 * m)) / 2) μ :=
    ((hU4m_int k).add (hV4m_int k)).div_const 2
  have hZ_int2m (k : Fin n) : Integrable (fun ω ↦ (Z k ω) ^ (2 * m)) μ := by
    refine ((hUV_avg_int k).add
      (integrable_const (ρ ^ (2 * m)))).const_mul (2 ^ (2 * m)) |>.mono'
      ((hZ_int1 k).aestronglyMeasurable.pow (2 * m)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)]
    exact hZ2m_pt k ω
  have hZ_mom (k : Fin n) : ∫ ω, (Z k ω) ^ (2 * m) ∂μ ≤ 2 ^ (2 * m) * (K_m + 1) := by
    have hmaj_int : Integrable (fun ω ↦
        2 ^ (2 * m) * ((U k ω ^ (4 * m) + V k ω ^ (4 * m)) / 2 + ρ ^ (2 * m))) μ :=
      ((hUV_avg_int k).add (integrable_const (ρ ^ (2 * m)))).const_mul (2 ^ (2 * m))
    calc ∫ ω, (Z k ω) ^ (2 * m) ∂μ
        ≤ ∫ ω, (2 ^ (2 * m) * ((U k ω ^ (4 * m) + V k ω ^ (4 * m)) / 2 + ρ ^ (2 * m))) ∂μ :=
          integral_mono (hZ_int2m k) hmaj_int (hZ2m_pt k)
      _ = 2 ^ (2 * m) * ((∫ ω, U k ω ^ (4 * m) ∂μ + ∫ ω, V k ω ^ (4 * m) ∂μ) / 2 +
            ρ ^ (2 * m)) := by
          rw [integral_const_mul, integral_add (hUV_avg_int k) (integrable_const _),
            integral_div, integral_add (hU4m_int k) (hV4m_int k), integral_const, probReal_univ,
            one_smul]
      _ ≤ 2 ^ (2 * m) * ((K_m + K_m) / 2 + 1) := by
          gcongr
          · exact hmom k i
          · exact hmom k j
      _ = 2 ^ (2 * m) * (K_m + 1) := by ring
  have hZ_indep : iIndepFun Z μ := by
    refine Kernel.iIndepFun.comp hindep (fun _ (v : ι → ℝ) ↦ (v i / si) * (v j / sj) - ρ)
      fun _ ↦ ?_
    have hvi : Measurable (fun v : ι → ℝ ↦ v i) := measurable_pi_apply i
    have hvj : Measurable (fun v : ι → ℝ ↦ v j) := measurable_pi_apply j
    fun_prop
  have hsum := integral_sum_pow_two_mul_le_of_uniform_bound hn hm
    (by positivity : 0 ≤ 2 ^ (2 * m) * (K_m + 1)) hZ_indep hZ_int1 hZ_zero hZ_int2m hZ_mom
  have hscale_le : (si * sj) ^ (2 * m) ≤ M ^ (2 * m) :=
    pow_le_pow_left₀ (by positivity)
      (sqrt_mul_sqrt_le_of_le (hdiag_pos i).le (hdiag_le i) (hdiag_le j)) (2 * m)
  have hpt_eq :
      (fun ω ↦ (TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j) ^ (2 * m)) =
        fun ω ↦ ((si * sj) ^ (2 * m) * ((n : ℝ) ^ (2 * m))⁻¹) *
          (∑ k : Fin n, Z k ω) ^ (2 * m) := by
    ext ω
    rw [sampleSecondMoment_sub_eq_scale_mul hn (fun k l ↦ X k ω l) S i j
      (hdiag_pos i) (hdiag_pos j)]
    change ((si * sj) * ((n : ℝ)⁻¹ * ∑ k : Fin n, Z k ω)) ^ (2 * m) =
      ((si * sj) ^ (2 * m) * ((n : ℝ) ^ (2 * m))⁻¹) * (∑ k : Fin n, Z k ω) ^ (2 * m)
    rw [mul_pow (si * sj), mul_pow (n : ℝ)⁻¹, inv_pow, mul_assoc]
  rw [hpt_eq]
  refine ⟨hsum.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hsum_nn : 0 ≤ ∫ ω, (∑ k : Fin n, Z k ω) ^ (2 * m) ∂μ :=
    integral_nonneg fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  calc ((si * sj) ^ (2 * m) * ((n : ℝ) ^ (2 * m))⁻¹) * ∫ ω, (∑ k : Fin n, Z k ω) ^ (2 * m) ∂μ
      ≤ (M ^ (2 * m) * ((n : ℝ) ^ (2 * m))⁻¹) *
          ((m : ℝ) ^ (2 * m + 1) * (n : ℝ) ^ m * (2 ^ (2 * m) * (K_m + 1))) := by
        gcongr
        exact hsum.2
    _ = (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) / (n : ℝ) ^ m := by
        have hn0 : (n : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
        rw [show (n : ℝ) ^ (2 * m) = (n : ℝ) ^ m * (n : ℝ) ^ m by rw [← pow_add, two_mul]]
        field_simp

/-- **Even-order $L^{2m}$ moment bound for entries of the empirical second-moment matrix** under
bounded standardized $4m$-th moments: for `n ≥ 1` independent observations `X : Fin n → Ω → ι → ℝ`
and `m ≥ 1` with `X k · i ∈ L^{4m}(μ)`, `S i j = ∫ X k · i * X k · j`, `0 < S i i ≤ M`, and
`∫ (X k · i / √(S i i)) ^ (4 * m) ≤ K_m`, every entry `(i, j)` satisfies
`∫ (sampleSecondMoment X_ω i j - S i j) ^ (2 * m) ∂μ ≤
m ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) / n ^ m`. -/
theorem integral_sampleSecondMoment_sub_pow_two_mul_le
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ}
    {M K_m : ℝ} (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hmemLp : ∀ k i, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k i, ∫ ω, (X k ω i / Real.sqrt (S i i)) ^ (4 * m) ∂μ ≤ K_m)
    (i j : ι) :
    ∫ ω, (TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j) ^ (2 * m) ∂μ ≤
      (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) / (n : ℝ) ^ m :=
  (integrable_and_integral_sampleSecondMoment_sub_pow_two_mul_le hn hm hindep hmean hdiag_pos
    hdiag_le hmemLp hmom i j).2

/-- **Bounded-$4m$-th-moment single-entry polynomial tail concentration** of
`TauCeti.sampleSecondMoment`: for `n ≥ 1`, `m ≥ 1`, and `0 < δ`, Markov's inequality on the
$2m$-th moment yields
`μ.real {ω | δ ≤ |sampleSecondMoment X_ω i j - S i j|} ≤
m ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) / (n ^ m * δ ^ (2 * m))`. -/
theorem measureReal_abs_sampleSecondMoment_sub_ge_le_of_moment_bound
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ}
    {M K_m δ : ℝ} (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hmemLp : ∀ k i, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k i, ∫ ω, (X k ω i / Real.sqrt (S i i)) ^ (4 * m) ∂μ ≤ K_m)
    (hδ : 0 < δ) (i j : ι) :
    μ.real {ω | δ ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) /
        ((n : ℝ) ^ m * δ ^ (2 * m)) := by
  set D : Ω → ℝ := fun ω ↦ TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j
  have hD := integrable_and_integral_sampleSecondMoment_sub_pow_two_mul_le hn hm hindep hmean
    hdiag_pos hdiag_le hmemLp hmom i j
  have hsub : {ω | δ ≤ |D ω|} ⊆ {ω | δ ^ (2 * m) ≤ D ω ^ (2 * m)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    calc δ ^ (2 * m) ≤ |D ω| ^ (2 * m) := pow_le_pow_left₀ hδ.le hω (2 * m)
      _ = D ω ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg (D ω)) m)
    hD.1 (δ ^ (2 * m))
  have hδ2m_pos : 0 < δ ^ (2 * m) := pow_pos hδ (2 * m)
  calc μ.real {ω | δ ≤ |D ω|}
      ≤ μ.real {ω | δ ^ (2 * m) ≤ D ω ^ (2 * m)} := measureReal_mono hsub
    _ ≤ (∫ ω, D ω ^ (2 * m) ∂μ) / δ ^ (2 * m) := by rwa [le_div_iff₀ hδ2m_pos, mul_comm]
    _ ≤ ((m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) / (n : ℝ) ^ m) /
          δ ^ (2 * m) := div_le_div_of_nonneg_right hD.2 hδ2m_pos.le
    _ = (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) /
          ((n : ℝ) ^ m * δ ^ (2 * m)) := div_div _ _ _

/-- Strict-inequality single-entry polynomial tail concentration of `TauCeti.sampleSecondMoment`
under bounded standardized $4m$-th moments. -/
theorem measureReal_abs_sampleSecondMoment_sub_gt_le_of_moment_bound
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ}
    {M K_m δ : ℝ} (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hmemLp : ∀ k i, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k i, ∫ ω, (X k ω i / Real.sqrt (S i i)) ^ (4 * m) ∂μ ≤ K_m)
    (hδ : 0 < δ) (i j : ι) :
    μ.real {ω | δ < |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      (m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) /
        ((n : ℝ) ^ m * δ ^ (2 * m)) := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_abs_sampleSecondMoment_sub_ge_le_of_moment_bound hn hm hindep hmean hdiag_pos
      hdiag_le hmemLp hmom hδ i j)
  intro _ h; exact Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp h))

/-- **Bounded-$4m$-th-moment entrywise-maximum polynomial tail concentration** of
`TauCeti.sampleSecondMoment` for finite index type `ι`: for `n ≥ 1`, `m ≥ 1`, and `0 < δ`,
`μ.real {ω | ∃ i j : ι, δ ≤ |sampleSecondMoment X_ω i j - S i j|} ≤
(Fintype.card ι : ℝ) ^ 2 * (m ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) /
(n ^ m * δ ^ (2 * m)))`. -/
theorem measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_moment_bound
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ}
    {M K_m δ : ℝ} (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hmemLp : ∀ k i, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k i, ∫ ω, (X k ω i / Real.sqrt (S i i)) ^ (4 * m) ∂μ ≤ K_m)
    (hδ : 0 < δ) :
    μ.real {ω | ∃ i j : ι,
        δ ≤ |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      (Fintype.card ι : ℝ) ^ 2 *
        ((m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) /
          ((n : ℝ) ^ m * δ ^ (2 * m))) :=
  measureReal_exists_pair_le_card_sq_mul fun i j ↦
    measureReal_abs_sampleSecondMoment_sub_ge_le_of_moment_bound hn hm hindep hmean hdiag_pos
      hdiag_le hmemLp hmom hδ i j

/-- Strict-inequality entrywise-maximum polynomial tail concentration of
`TauCeti.sampleSecondMoment` under bounded standardized $4m$-th moments. -/
theorem measureReal_exists_abs_sampleSecondMoment_sub_gt_le_of_moment_bound
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {X : Fin n → Ω → ι → ℝ} {S : Matrix ι ι ℝ}
    {M K_m δ : ℝ} (hindep : iIndepFun X μ)
    (hmean : ∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j)
    (hdiag_pos : ∀ i, 0 < S i i)
    (hdiag_le : ∀ i, S i i ≤ M)
    (hmemLp : ∀ k i, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ)
    (hmom : ∀ k i, ∫ ω, (X k ω i / Real.sqrt (S i i)) ^ (4 * m) ∂μ ≤ K_m)
    (hδ : 0 < δ) :
    μ.real {ω | ∃ i j : ι,
        δ < |TauCeti.sampleSecondMoment (fun k l ↦ X k ω l) i j - S i j|} ≤
      (Fintype.card ι : ℝ) ^ 2 *
        ((m : ℝ) ^ (2 * m + 1) * 2 ^ (2 * m) * M ^ (2 * m) * (K_m + 1) /
          ((n : ℝ) ^ m * δ ^ (2 * m))) := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_exists_abs_sampleSecondMoment_sub_ge_le_of_moment_bound hn hm hindep hmean
      hdiag_pos hdiag_le hmemLp hmom hδ)
  rintro _ ⟨i, j, h⟩; exact ⟨i, j, le_of_lt h⟩

end BoundedMoments

/-! ### 4. Joint non-vacuity Rademacher witness -/

section Witness

/-- **Joint Rademacher witness** confirming that for every sample size `n ≥ 1` and moment order
`m` (`m : ℕ`), all standing hypotheses of both the sub-Gaussian and bounded-$4m$-th-moment
empirical second-moment concentration theorems hold simultaneously on a nontrivial two-coordinate
product probability space with identity population second moment and non-constant empirical
off-diagonal correlations. -/
theorem exists_nontrivial_sampleSecondMoment_concentration_witness
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin n → Ω → Fin 2 → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial Ω ∧
      iIndepFun X μ ∧
      (∀ k i j, ∫ ω, X k ω i * X k ω j ∂μ = S i j) ∧
      (∀ i, 0 < S i i) ∧
      (∀ i, S i i ≤ (1 : ℝ)) ∧
      (∀ k i,
        HasSubgaussianMGF (fun ω ↦ X k ω i / Real.sqrt (S i i)) ((1 : ℝ) ^ 2).toNNReal μ) ∧
      (∀ k i, MemLp (fun ω ↦ X k ω i) (4 * m : ℕ) μ) ∧
      (∀ k i, ∫ ω, (X k ω i / Real.sqrt (S i i)) ^ (4 * m) ∂μ ≤ (1 : ℝ)) ∧
      (∃ ω₁ ω₂ : Ω,
        TauCeti.sampleSecondMoment (fun k l ↦ X k ω₁ l) 0 1 ≠
          TauCeti.sampleSecondMoment (fun k l ↦ X k ω₂ l) 0 1) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ν : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ρ
  let μ : Measure (Fin n → Fin 2 → ℝ) := Measure.pi fun _ : Fin n ↦ ν
  have hlaw_row (k : Fin n) : HasLaw (fun ω : Fin n → Fin 2 → ℝ ↦ ω k) ν μ :=
    (measurePreserving_eval (fun _ : Fin n ↦ ν) k).hasLaw
  have hlaw_coord (a : Fin 2) : HasLaw (fun v : Fin 2 → ℝ ↦ v a) ρ ν :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ ρ) a).hasLaw
  have hlaw_entry (k : Fin n) (i : Fin 2) : HasLaw (fun ω : Fin n → Fin 2 → ℝ ↦ ω k i) ρ μ :=
    (hlaw_coord i).fun_comp (hlaw_row k)
  refine ⟨Fin n → Fin 2 → ℝ, inferInstance, μ, inferInstance, fun k ω ↦ ω k, 1, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ ?_⟩
    have := congr_fun (congr_fun h ⟨0, by omega⟩) 0
    norm_num at this
  · simpa using iIndepFun_pi (μ := fun _ : Fin n ↦ ν) fun _ ↦ measurable_id.aemeasurable
  · intro k i j
    have hcorr : ∫ ω, ω k i * ω k j ∂μ = ∫ v : Fin 2 → ℝ, v i * v j ∂ν := by
      have hf : AEStronglyMeasurable (fun v : Fin 2 → ℝ ↦ v i * v j) ν :=
        ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable
      simpa [Function.comp_def] using (hlaw_row k).integral_comp hf
    rw [hcorr]
    by_cases hij : i = j
    · subst hij
      have hsq : ∫ v : Fin 2 → ℝ, v i * v i ∂ν = ∫ x : ℝ, x ^ 2 ∂ρ := by
        simp_rw [← sq]
        simpa [Function.comp_def] using
          (hlaw_coord i).integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
      rw [hsq, TauCeti.Probability.integral_pow_rademacherMeasure 2]
      simp
    · have hind_ν : iIndepFun (fun a (v : Fin 2 → ℝ) ↦ v a) ν := by
        simpa using iIndepFun_pi (μ := fun _ : Fin 2 ↦ ρ) fun _ ↦ measurable_id.aemeasurable
      have hind_ij : IndepFun (fun v : Fin 2 → ℝ ↦ v i) (fun v : Fin 2 → ℝ ↦ v j) ν :=
        hind_ν.indepFun hij
      have hint_coord (a : Fin 2) : Integrable (fun v : Fin 2 → ℝ ↦ v a) ν :=
        (hlaw_coord a).integrable (TauCeti.Probability.integrable_rademacherMeasure id)
      have hmean0 (a : Fin 2) : ∫ v : Fin 2 → ℝ, v a ∂ν = 0 :=
        (hlaw_coord a).integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
      have hprod := hind_ij.integral_bilin (hint_coord i) (hint_coord j)
        (ContinuousLinearMap.mul ℝ ℝ)
      simp only [ContinuousLinearMap.mul_apply', hmean0 i, zero_mul] at hprod
      rw [hprod, Matrix.one_apply_ne hij]
  · intro i; simp
  · intro i; simp
  · intro k i
    have hsg := hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hlaw_entry k i)
    have h1 : ((1 : ℝ) ^ 2).toNNReal = 1 := by ext; simp
    simpa [h1] using hsg
  · intro k i
    exact_mod_cast
      (hasSubgaussianMGF_of_hasLaw_rademacherMeasure (hlaw_entry k i)).memLp (4 * m : ℝ≥0)
  · intro k i
    have hpow : ∫ ω : Fin n → Fin 2 → ℝ, (ω k i) ^ (4 * m) ∂μ = ∫ x : ℝ, x ^ (4 * m) ∂ρ := by
      simpa [Function.comp_def] using
        (hlaw_entry k i).integral_comp (measurable_id.pow_const (4 * m)).aestronglyMeasurable
    simp only [Matrix.one_apply_eq, Real.sqrt_one, div_one]
    rw [hpow, TauCeti.Probability.integral_pow_rademacherMeasure (4 * m),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨2 * m, by ring⟩ h]
  · refine ⟨fun _ _ ↦ 1, fun _ l ↦ if l = 0 then 1 else -1, ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum, hn0]
    norm_num

end Witness

end ProbabilityTheory
