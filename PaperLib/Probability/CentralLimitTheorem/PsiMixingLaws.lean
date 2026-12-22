module

public import PaperLib.Probability.CentralLimitTheorem.PsiMixingBlocking
public import Mathlib.Data.Nat.Dist
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Variance

/-!
# `L²` Covariance, Zero-One Laws, Maximal Inequalities, and Series under `ψ`-Mixing

This module develops fundamental limit laws and inequalities for a multiplicatively `ψ`-mixing
sequence `X : ℕ → Ω → E` on a probability space `(Ω, P)` (defined in
`PaperLib.Probability.CentralLimitTheorem.PsiMixingBlocking`):

* nonnegativity `0 ≤ ψ d` for `d ≥ 1` (`ProbabilityTheory.IsPsiMixing.psi_nonneg_of_pos`);
* `L²` covariance inequality for block-measurable observables and single-coordinate variables
  (`ProbabilityTheory.IsPsiMixing.abs_covariance_le_of_measurable_blockSigma`,
  `ProbabilityTheory.IsPsiMixing.abs_covariance_le_of_ne`,
  `ProbabilityTheory.IsPsiMixing.abs_covariance_le`);
* extension of multiplicative `ψ`-mixing to right-infinite tail blocks `Set.Ici c`
  (`ProbabilityTheory.IsPsiMixing.measureReal_inter_sub_le_Ici`);
* Kolmogorov zero-one law for `ψ`-mixing sequences with `ψ d → 0`
  (`ProbabilityTheory.IsPsiMixing.kolmogorov_zero_or_one`) and divergent second
  Borel–Cantelli theorem (`ProbabilityTheory.IsPsiMixing.measure_limsup_eq_one_of_not_summable`,
  `ProbabilityTheory.IsPsiMixing.measureReal_limsup_eq_one_of_not_summable`);
* stability under arithmetic-progression subsampling `j ↦ X (r + j * d₀)`
  (`ProbabilityTheory.IsPsiMixing.comp_stride`);
* variance bound for finite sums of single-coordinate observables under summable `ψ`
  (`ProbabilityTheory.IsPsiMixing.variance_sum_le`);
* Ottaviani-type maximal inequality under `ψ 1 < 1`
  (`ProbabilityTheory.IsPsiMixing.ottaviani_max_ineq`);
* Kolmogorov two-series almost-sure convergence of mean-zero single-coordinate series with
  summable variances (`ProbabilityTheory.IsPsiMixing.ae_tendsto_sum_of_summable_variance`).

## Main declarations

* `ProbabilityTheory.IsPsiMixing.psi_nonneg_of_pos`
* `ProbabilityTheory.IsPsiMixing.abs_covariance_le_of_measurable_blockSigma`
* `ProbabilityTheory.IsPsiMixing.abs_covariance_le_of_ne`
* `ProbabilityTheory.IsPsiMixing.abs_covariance_le`
* `ProbabilityTheory.IsPsiMixing.measureReal_inter_sub_le_Ici`
* `ProbabilityTheory.IsPsiMixing.kolmogorov_zero_or_one`
* `ProbabilityTheory.IsPsiMixing.measure_limsup_eq_one_of_not_summable`
* `ProbabilityTheory.IsPsiMixing.measureReal_limsup_eq_one_of_not_summable`
* `ProbabilityTheory.IsPsiMixing.comp_stride`
* `ProbabilityTheory.IsPsiMixing.variance_sum_le`
* `ProbabilityTheory.IsPsiMixing.ottaviani_max_ineq`
* `ProbabilityTheory.IsPsiMixing.ae_tendsto_sum_of_summable_variance`

## References

* Andreas Rusu, Gabriela Ileana Sebe, Dan Lascu, *Limit Theorems for $θ$-expansions and the
  Failure of the Strong Law*, arXiv:2601.13296 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped ENNReal ProbabilityTheory Topology symmDiff

namespace ProbabilityTheory

/-! ### `L²` Covariance Inequality under Multiplicative `ψ`-Mixing -/

/-- For a probability measure, the mixing coefficients of a `ψ`-mixing sequence are nonnegative
at every positive lag `d ≥ 1`. -/
theorem IsPsiMixing.psi_nonneg_of_pos {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) {d : ℕ} (hd : 1 ≤ d) : 0 ≤ ψ d := by
  have h := (isPsiMixing_iff.mp hmix) (a := 0) (b := 0) (c := d) (d := d) (le_refl 0) hd
    (le_refl d) MeasurableSet.univ MeasurableSet.univ
  simpa [Set.inter_univ, probReal_univ, Nat.sub_zero] using h

private lemma abs_trunc_le_abs (M : ℕ) (x : ℝ) :
    |max (-(M : ℝ)) (min (M : ℝ) x)| ≤ |x| := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · exact le_max_of_le_right (le_min (by linarith [abs_nonneg x]) (neg_abs_le x))
  · exact max_le (by linarith [abs_nonneg x]) (min_le_of_right_le (le_abs_self x))

private lemma abs_trunc_le_nat (M : ℕ) (x : ℝ) :
    |max (-(M : ℝ)) (min (M : ℝ) x)| ≤ (M : ℝ) := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩

private lemma tendsto_trunc_self (x : ℝ) :
    Tendsto (fun M : ℕ ↦ max (-(M : ℝ)) (min (M : ℝ) x)) atTop (𝓝 x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM ↦ ?_
  have hMN : |x| ≤ (M : ℝ) := hN.trans (by exact_mod_cast hM)
  have hx_le : x ≤ (M : ℝ) := (le_abs_self x).trans hMN
  have hneg_le : -(M : ℝ) ≤ x := by linarith [neg_abs_le x]
  rw [min_eq_right hx_le, max_eq_right hneg_le]

/-- **`L²` covariance inequality under multiplicative `ψ`-mixing**: for real `L²` observables
`U` and `V` measurable with respect to disjoint block `σ`-algebras `Set.Icc a b` and
`Set.Icc c d` (`a ≤ b < c ≤ d`),
`|cov[U, V; P]| ≤ ψ (c - b) * √(Var[U; P] * Var[V; P])`. -/
theorem IsPsiMixing.abs_covariance_le_of_measurable_blockSigma
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    {a b c d : ℕ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    {U V : Ω → ℝ}
    (hU_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc a b)] U)
    (hV_meas : Measurable[TauCeti.Probability.blockSigma X (Set.Icc c d)] V)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    |cov[U, V; P]| ≤ ψ (c - b) * √(Var[U; P] * Var[V; P]) := by
  let U₀ : Ω → ℝ := fun ω ↦ U ω - P[U]
  let V₀ : Ω → ℝ := fun ω ↦ V ω - P[V]
  let U_M : ℕ → Ω → ℝ := fun M ω ↦ max (-(M : ℝ)) (min (M : ℝ) (U₀ ω))
  let V_M : ℕ → Ω → ℝ := fun M ω ↦ max (-(M : ℝ)) (min (M : ℝ) (V₀ ω))
  have hm₁ : TauCeti.Probability.blockSigma X (Set.Icc a b) ≤ mΩ :=
    TauCeti.Probability.blockSigma_le _ fun j _ ↦ hX j
  have hm₂ : TauCeti.Probability.blockSigma X (Set.Icc c d) ≤ mΩ :=
    TauCeti.Probability.blockSigma_le _ fun j _ ↦ hX j
  have hU₀_blk : Measurable[TauCeti.Probability.blockSigma X (Set.Icc a b)] U₀ :=
    (continuous_sub_right (P[U] : ℝ)).measurable.comp hU_meas
  have hV₀_blk : Measurable[TauCeti.Probability.blockSigma X (Set.Icc c d)] V₀ :=
    (continuous_sub_right (P[V] : ℝ)).measurable.comp hV_meas
  have hU_mΩ : Measurable U := hU_meas.mono hm₁ le_rfl
  have hV_mΩ : Measurable V := hV_meas.mono hm₂ le_rfl
  have hU₀_mΩ : Measurable U₀ := (continuous_sub_right (P[U] : ℝ)).measurable.comp hU_mΩ
  have hV₀_mΩ : Measurable V₀ := (continuous_sub_right (P[V] : ℝ)).measurable.comp hV_mΩ
  have hclip_meas (M : ℕ) : Continuous fun x : ℝ ↦ max (-(M : ℝ)) (min (M : ℝ) x) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hU_M_mΩ (M : ℕ) : Measurable (U_M M) := (hclip_meas M).measurable.comp hU₀_mΩ
  have hV_M_mΩ (M : ℕ) : Measurable (V_M M) := (hclip_meas M).measurable.comp hV₀_mΩ
  have h_step (M : ℕ) :
      |(∫ ω, U_M M ω * V_M M ω ∂P) - (∫ ω, U_M M ω ∂P) * (∫ ω, V_M M ω ∂P)| ≤
        ψ (c - b) * (∫ ω, |U_M M ω| ∂P) * (∫ ω, |V_M M ω| ∂P) := by
    have hmix_c := hmix.norm_integral_mul_sub_mul_integral_le hX hab hbc hcd
      (U := fun ω ↦ (U_M M ω : ℂ)) (V := fun ω ↦ (V_M M ω : ℂ)) (M₁ := M) (M₂ := M)
      (Complex.continuous_ofReal.measurable.comp ((hclip_meas M).measurable.comp hU₀_blk))
      (Complex.continuous_ofReal.measurable.comp ((hclip_meas M).measurable.comp hV₀_blk))
      (fun ω ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_trunc_le_nat M _)
      (fun ω ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_trunc_le_nat M _)
    have h1 : ∫ ω, (U_M M ω : ℂ) * (V_M M ω : ℂ) ∂P =
        ((∫ ω, U_M M ω * V_M M ω ∂P : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]; exact integral_complex_ofReal
    have h2 : ∫ ω, (U_M M ω : ℂ) ∂P = ((∫ ω, U_M M ω ∂P : ℝ) : ℂ) := integral_complex_ofReal
    have h3 : ∫ ω, (V_M M ω : ℂ) ∂P = ((∫ ω, V_M M ω ∂P : ℝ) : ℂ) := integral_complex_ofReal
    rw [h1, h2, h3, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hmix_c
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hmix_c
  have hU₀_lp : MemLp U₀ 2 P := hU.sub (memLp_const _)
  have hV₀_lp : MemLp V₀ 2 P := hV.sub (memLp_const _)
  have hU₀_int : Integrable U₀ P := hU₀_lp.integrable one_le_two
  have hV₀_int : Integrable V₀ P := hV₀_lp.integrable one_le_two
  have hUV_int : Integrable (fun ω ↦ |U₀ ω| * |V₀ ω|) P :=
    hU₀_lp.abs.integrable_mul hV₀_lp.abs
  have hI_UV : Tendsto (fun M ↦ ∫ ω, U_M M ω * V_M M ω ∂P) atTop
      (𝓝 (∫ ω, U₀ ω * V₀ ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |U₀ ω| * |V₀ ω|)
      (fun M ↦ ((hU_M_mΩ M).mul (hV_M_mΩ M)).aestronglyMeasurable) hUV_int
      (fun M ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_trunc_le_abs M _) (abs_trunc_le_abs M _) (abs_nonneg _)
          (abs_nonneg _))
      (.of_forall fun ω ↦ (tendsto_trunc_self _).mul (tendsto_trunc_self _))
  have hI_U : Tendsto (fun M ↦ ∫ ω, U_M M ω ∂P) atTop (𝓝 (∫ ω, U₀ ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |U₀ ω|)
      (fun M ↦ (hU_M_mΩ M).aestronglyMeasurable) hU₀_int.abs
      (fun M ↦ .of_forall fun ω ↦ abs_trunc_le_abs M _)
      (.of_forall fun ω ↦ tendsto_trunc_self _)
  have hI_V : Tendsto (fun M ↦ ∫ ω, V_M M ω ∂P) atTop (𝓝 (∫ ω, V₀ ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |V₀ ω|)
      (fun M ↦ (hV_M_mΩ M).aestronglyMeasurable) hV₀_int.abs
      (fun M ↦ .of_forall fun ω ↦ abs_trunc_le_abs M _)
      (.of_forall fun ω ↦ tendsto_trunc_self _)
  have hI_Uabs : Tendsto (fun M ↦ ∫ ω, |U_M M ω| ∂P) atTop (𝓝 (∫ ω, |U₀ ω| ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |U₀ ω|)
      (fun M ↦ (continuous_abs.measurable.comp (hU_M_mΩ M)).aestronglyMeasurable) hU₀_int.abs
      (fun M ↦ .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_trunc_le_abs M _)
      (.of_forall fun ω ↦ (tendsto_trunc_self _).abs)
  have hI_Vabs : Tendsto (fun M ↦ ∫ ω, |V_M M ω| ∂P) atTop (𝓝 (∫ ω, |V₀ ω| ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |V₀ ω|)
      (fun M ↦ (continuous_abs.measurable.comp (hV_M_mΩ M)).aestronglyMeasurable) hV₀_int.abs
      (fun M ↦ .of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_trunc_le_abs M _)
      (.of_forall fun ω ↦ (tendsto_trunc_self _).abs)
  have hU₀_mean : ∫ ω, U₀ ω ∂P = 0 := by
    simp only [U₀, integral_sub (hU.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hV₀_mean : ∫ ω, V₀ ω ∂P = 0 := by
    simp only [V₀, integral_sub (hV.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have h_abs_cov : |cov[U, V; P]| ≤ ψ (c - b) * (∫ ω, |U₀ ω| ∂P) * (∫ ω, |V₀ ω| ∂P) := by
    have hlim := le_of_tendsto_of_tendsto (hI_UV.sub (hI_U.mul hI_V)).abs
      ((tendsto_const_nhds.mul hI_Uabs).mul hI_Vabs) (.of_forall h_step)
    simpa only [hU₀_mean, hV₀_mean, mul_zero, sub_zero, covariance] using hlim
  have hU_l1_l2 : ∫ ω, |U₀ ω| ∂P ≤ √(Var[U; P]) := by
    have hle := (le_abs_self _).trans <|
      hU₀_lp.abs.integrable_sq.abs_integral_le_sqrt_integral_sq (by simp)
    simpa only [Pi.abs_apply, sq_abs, U₀, ← variance_eq_integral hU_mΩ.aemeasurable] using hle
  have hV_l1_l2 : ∫ ω, |V₀ ω| ∂P ≤ √(Var[V; P]) := by
    have hle := (le_abs_self _).trans <|
      hV₀_lp.abs.integrable_sq.abs_integral_le_sqrt_integral_sq (by simp)
    simpa only [Pi.abs_apply, sq_abs, V₀, ← variance_eq_integral hV_mΩ.aemeasurable] using hle
  have hψ_nn : 0 ≤ ψ (c - b) := hmix.psi_nonneg_of_pos (by omega)
  refine h_abs_cov.trans ?_
  rw [Real.sqrt_mul (variance_nonneg U P), ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hU_l1_l2 hψ_nn) hV_l1_l2
    (integral_nonneg fun _ ↦ abs_nonneg _) (mul_nonneg hψ_nn (Real.sqrt_nonneg _))

/-- **`L²` covariance inequality for distinct single-coordinate observables** under
multiplicative `ψ`-mixing: if `Y j` is `blockSigma X {j}`-measurable and `p ≠ q`, then
`|cov[Y p, Y q; P]| ≤ ψ (Nat.dist p q) * √(Var[Y p; P] * Var[Y q; P])`. -/
theorem IsPsiMixing.abs_covariance_le_of_ne
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    {p q : ℕ} (hpq : p ≠ q) (hp : MemLp (Y p) 2 P) (hq : MemLp (Y q) 2 P) :
    |cov[Y p, Y q; P]| ≤ ψ (Nat.dist p q) * √(Var[Y p; P] * Var[Y q; P]) := by
  rcases lt_or_gt_of_ne hpq with hpq_lt | hqp_lt
  · rw [Nat.dist_eq_sub_of_le hpq_lt.le]
    exact hmix.abs_covariance_le_of_measurable_blockSigma hX (le_refl p) hpq_lt (le_refl q)
      (by rw [Set.Icc_self]; exact hY_meas p) (by rw [Set.Icc_self]; exact hY_meas q) hp hq
  · rw [covariance_comm, mul_comm (Var[Y p; P]), Nat.dist_comm,
      Nat.dist_eq_sub_of_le hqp_lt.le]
    exact hmix.abs_covariance_le_of_measurable_blockSigma hX (le_refl q) hqp_lt (le_refl p)
      (by rw [Set.Icc_self]; exact hY_meas q) (by rw [Set.Icc_self]; exact hY_meas p) hq hp

/-- **`L²` covariance inequality for all index pairs** `(p, q)` under multiplicative `ψ`-mixing
with `1 ≤ ψ 0`: `|cov[Y p, Y q; P]| ≤ ψ (Nat.dist p q) * √(Var[Y p; P] * Var[Y q; P])`. -/
theorem IsPsiMixing.abs_covariance_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j)) (hψ0 : 1 ≤ ψ 0)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    {p q : ℕ} (hp : MemLp (Y p) 2 P) (hq : MemLp (Y q) 2 P) :
    |cov[Y p, Y q; P]| ≤ ψ (Nat.dist p q) * √(Var[Y p; P] * Var[Y q; P]) := by
  rcases eq_or_ne p q with rfl | hpq
  · have hYp_mΩ : Measurable (Y p) :=
      (hY_meas p).mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl
    rw [Nat.dist_self, covariance_self hYp_mΩ.aemeasurable,
      abs_of_nonneg (variance_nonneg (Y p) P), Real.sqrt_mul_self (variance_nonneg (Y p) P)]
    exact le_mul_of_one_le_left (variance_nonneg (Y p) P) hψ0
  · exact hmix.abs_covariance_le_of_ne hX hY_meas hpq hp hq

/-! ### Tail-Block Extension, Kolmogorov Zero-One Law, and Borel–Cantelli -/

private lemma abs_measureReal_sub_le_symmDiff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (S T : Set Ω) :
    |P.real S - P.real T| ≤ P.real (S ∆ T) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · exact (le_measureReal_sdiff (measure_ne_top P T)).trans
      (measureReal_mono Set.subset_union_left (measure_ne_top P _))
  · rw [symmDiff_comm]
    exact (le_measureReal_sdiff (measure_ne_top P S)).trans
      (measureReal_mono Set.subset_union_left (measure_ne_top P _))

private lemma exists_seq_blockSigma_Icc_tendsto_symmDiff
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} (P : Measure Ω) [IsFiniteMeasure P] (hX : ∀ j, Measurable (X j))
    (c : ℕ) {B : Set Ω} (hB : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Ici c)] B) :
    ∃ (d : ℕ → ℕ) (Bₙ : ℕ → Set Ω),
      (∀ n, c ≤ d n) ∧
      (∀ n, MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c (d n))] (Bₙ n)) ∧
      Tendsto (fun n ↦ P.real (Bₙ n ∆ B)) atTop (𝓝 0) := by
  have hm_le : TauCeti.Probability.blockSigma X (Set.Ici c) ≤ mΩ :=
    TauCeti.Probability.blockSigma_le _ fun j _ ↦ hX j
  let C : Set (Set Ω) :=
    ⋃ d ≥ c, {s : Set Ω | MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] s}
  have hmem_C : ∀ s : Set Ω, s ∈ C ↔
      ∃ d ≥ c, MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] s := by
    intro s; simp [C]
  have hC_ring : IsSetRing C :=
    { empty_mem := (hmem_C ∅).mpr
        ⟨c, le_rfl, @MeasurableSet.empty _ (TauCeti.Probability.blockSigma X (Set.Icc c c))⟩
      union_mem := fun {s t} hs ht ↦ by
        obtain ⟨d₁, hd₁, hs₁⟩ := (hmem_C s).mp hs
        obtain ⟨d₂, hd₂, ht₂⟩ := (hmem_C t).mp ht
        refine (hmem_C _).mpr ⟨max d₁ d₂, le_trans hd₁ (le_max_left _ _), ?_⟩
        exact @MeasurableSet.union _ (TauCeti.Probability.blockSigma X (Set.Icc c (max d₁ d₂))) _ _
          (TauCeti.Probability.blockSigma_mono (Set.Icc_subset_Icc_right (le_max_left _ _)) _ hs₁)
          (TauCeti.Probability.blockSigma_mono (Set.Icc_subset_Icc_right (le_max_right _ _)) _ ht₂)
      sdiff_mem := fun {s t} hs ht ↦ by
        obtain ⟨d₁, hd₁, hs₁⟩ := (hmem_C s).mp hs
        obtain ⟨d₂, hd₂, ht₂⟩ := (hmem_C t).mp ht
        refine (hmem_C _).mpr ⟨max d₁ d₂, le_trans hd₁ (le_max_left _ _), ?_⟩
        exact @MeasurableSet.diff _ (TauCeti.Probability.blockSigma X (Set.Icc c (max d₁ d₂))) _ _
          (TauCeti.Probability.blockSigma_mono (Set.Icc_subset_Icc_right (le_max_left _ _)) _ hs₁)
          (TauCeti.Probability.blockSigma_mono
            (Set.Icc_subset_Icc_right (le_max_right _ _)) _ ht₂) }
  have hC_cover : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ (P.trim hm_le) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
    · intro s hs; rw [Set.mem_singleton_iff.mp hs]
      exact (hmem_C Set.univ).mpr
        ⟨c, le_rfl, @MeasurableSet.univ _ (TauCeti.Probability.blockSigma X (Set.Icc c c))⟩
    · simp
  have hm_gen : TauCeti.Probability.blockSigma X (Set.Ici c) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun s hs ↦ ?_)
    · rw [TauCeti.Probability.blockSigma_le_iff]
      intro j hj u hu
      apply MeasurableSpace.measurableSet_generateFrom
      exact (hmem_C _).mpr
        ⟨j, hj, TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Icc.mpr ⟨hj, le_rfl⟩) hu⟩
    · obtain ⟨d, _, hs_d⟩ := (hmem_C s).mp hs
      exact TauCeti.Probability.blockSigma_mono Set.Icc_subset_Ici_self _ hs_d
  have h_approx : ∀ n : ℕ, ∃ d ≥ c, ∃ Bₙ : Set Ω,
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc c d)] Bₙ ∧
        P (Bₙ ∆ B) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦ by
    obtain ⟨Bₙ, hBₙ_C, hBₙ_lt⟩ := @exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      Ω (TauCeti.Probability.blockSigma X (Set.Ici c)) (P.trim hm_le)
      (isFiniteMeasure_trim hm_le) C hC_ring hC_cover hm_gen B hB
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1)))
    obtain ⟨d, hd, hBₙ_meas⟩ := (hmem_C Bₙ).mp hBₙ_C
    have hBₙ_m : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Ici c)] Bₙ :=
      TauCeti.Probability.blockSigma_mono Set.Icc_subset_Ici_self _ hBₙ_meas
    have hdiff_m : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Ici c)] (Bₙ ∆ B) :=
      @MeasurableSet.symmDiff _ (TauCeti.Probability.blockSigma X (Set.Ici c)) _ _ hBₙ_m hB
    rw [trim_measurableSet_eq hm_le hdiff_m] at hBₙ_lt
    exact ⟨d, hd, Bₙ, hBₙ_meas, hBₙ_lt⟩
  choose d hd Bₙ hBₙ_meas hBₙ_lt using h_approx
  refine ⟨d, Bₙ, hd, hBₙ_meas, ?_⟩
  have h_real_le (n : ℕ) : P.real (Bₙ n ∆ B) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hle : P (Bₙ n ∆ B) ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine (hBₙ_lt n).le.trans_eq ?_
      rw [ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_cast
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    (fun _ ↦ measureReal_nonneg) h_real_le

/-- **Tail-block extension of multiplicative `ψ`-mixing**: the mixing bound extends from
finite intervals `Set.Icc c d` to right-infinite tail `σ`-algebras
`TauCeti.Probability.blockSigma X (Set.Ici c)`. -/
theorem IsPsiMixing.measureReal_inter_sub_le_Ici
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b < c) {A B : Set Ω}
    (hA : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc a b)] A)
    (hB : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Ici c)] B) :
    |P.real (A ∩ B) - P.real A * P.real B| ≤ ψ (c - b) * P.real A * P.real B := by
  obtain ⟨d, Bₙ, hd, hBₙ_meas, hBₙ_tendsto⟩ :=
    exists_seq_blockSigma_Icc_tendsto_symmDiff P hX c hB
  have hB_lim : Tendsto (fun n ↦ P.real (Bₙ n)) atTop (𝓝 (P.real B)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Real.norm_eq_abs] using abs_measureReal_sub_le_symmDiff P (Bₙ n) B)
      hBₙ_tendsto
  have hAB_lim : Tendsto (fun n ↦ P.real (A ∩ Bₙ n)) atTop (𝓝 (P.real (A ∩ B))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hBₙ_tendsto
    have hsub : (A ∩ Bₙ n) ∆ (A ∩ B) ⊆ Bₙ n ∆ B := by
      intro ω hω
      rcases hω with ⟨⟨_, h1⟩, h2⟩ | ⟨⟨_, h1⟩, h2⟩
      · exact Or.inl ⟨h1, fun hBω ↦ h2 ⟨‹_›, hBω⟩⟩
      · exact Or.inr ⟨h1, fun hBω ↦ h2 ⟨‹_›, hBω⟩⟩
    exact (abs_measureReal_sub_le_symmDiff P (A ∩ Bₙ n) (A ∩ B)).trans
      (measureReal_mono hsub (measure_ne_top P _))
  have hstep (n : ℕ) :
      |P.real (A ∩ Bₙ n) - P.real A * P.real (Bₙ n)| ≤ ψ (c - b) * P.real A * P.real (Bₙ n) :=
    (isPsiMixing_iff.mp hmix) hab hbc (hd n) hA (hBₙ_meas n)
  exact le_of_tendsto_of_tendsto (hAB_lim.sub (tendsto_const_nhds.mul hB_lim)).abs
    ((tendsto_const_nhds.mul tendsto_const_nhds).mul hB_lim) (.of_forall hstep)

/-- **Kolmogorov zero-one law under multiplicative `ψ`-mixing**: if `ψ n → 0` as `n → ∞`,
then every event `S` in the tail `σ`-algebra `⋂ n, blockSigma X (Set.Ici n)` has probability
`0` or `1`. -/
theorem IsPsiMixing.kolmogorov_zero_or_one
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_lim : Tendsto ψ atTop (𝓝 0)) {S : Set Ω}
    (hS : ∀ n : ℕ, MeasurableSet[TauCeti.Probability.blockSigma X (Set.Ici n)] S) :
    P S = 0 ∨ P S = 1 := by
  have h_cyl_indep : ∀ (b : ℕ) (A : Set Ω),
      MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc 0 b)] A →
        P.real (A ∩ S) = P.real A * P.real S := by
    intro b A hA
    have hstep (c : ℕ) (hbc : b < c) :
        |P.real (A ∩ S) - P.real A * P.real S| ≤ ψ (c - b) * P.real A * P.real S :=
      hmix.measureReal_inter_sub_le_Ici hX (Nat.zero_le b) hbc hA (hS c)
    have hψ_shift : Tendsto (fun c : ℕ ↦ ψ (c - b)) atTop (𝓝 0) :=
      hψ_lim.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N + b, fun c hc ↦ by omega⟩)
    have h_lim : Tendsto (fun c : ℕ ↦ ψ (c - b) * P.real A * P.real S) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hψ_shift.mul tendsto_const_nhds).mul tendsto_const_nhds
    have h_abs_le : |P.real (A ∩ S) - P.real A * P.real S| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds h_lim
        (eventually_atTop.mpr ⟨b + 1, fun c hc ↦ hstep c (by omega)⟩)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h_abs_le)
  obtain ⟨b, Aₙ, _, hAₙ_meas, hAₙ_tendsto⟩ :=
    exists_seq_blockSigma_Icc_tendsto_symmDiff P hX 0 (hS 0)
  have hA_lim : Tendsto (fun n ↦ P.real (Aₙ n)) atTop (𝓝 (P.real S)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Real.norm_eq_abs] using abs_measureReal_sub_le_symmDiff P (Aₙ n) S)
      hAₙ_tendsto
  have hAS_lim : Tendsto (fun n ↦ P.real (Aₙ n ∩ S)) atTop (𝓝 (P.real S)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hAₙ_tendsto
    have hsub : (Aₙ n ∩ S) ∆ S ⊆ Aₙ n ∆ S := by
      intro ω hω
      rcases hω with ⟨⟨h1, hSω⟩, h2⟩ | ⟨h1, h2⟩
      · exact absurd hSω h2
      · exact Or.inr ⟨h1, fun hAω ↦ h2 ⟨hAω, h1⟩⟩
    exact (abs_measureReal_sub_le_symmDiff P (Aₙ n ∩ S) S).trans
      (measureReal_mono hsub (measure_ne_top P _))
  have hAS_prod : Tendsto (fun n ↦ P.real (Aₙ n ∩ S)) atTop (𝓝 (P.real S * P.real S)) := by
    have heq : (fun n ↦ P.real (Aₙ n ∩ S)) = fun n ↦ P.real (Aₙ n) * P.real S :=
      funext fun n ↦ h_cyl_indep (b n) (Aₙ n) (hAₙ_meas n)
    rw [heq]
    exact hA_lim.mul tendsto_const_nhds
  have hidem : P.real S = P.real S * P.real S := tendsto_nhds_unique hAS_lim hAS_prod
  have h01 : P.real S = 0 ∨ P.real S = 1 := by
    rcases mul_eq_zero.mp (by linarith : P.real S * (P.real S - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rw [← ofReal_measureReal (h := measure_ne_top P S)]
  rcases h01 with h0 | h1
  · exact Or.inl (by simp [h0])
  · exact Or.inr (by simp [h1])

/-- **Divergent second Borel–Cantelli theorem under multiplicative `ψ`-mixing**:
if `ψ n → 0` as `n → ∞`, `A n` is `blockSigma X {n}`-measurable for each `n`, and
`∑ n, P.real (A n)` diverges, then `P (limsup A atTop) = 1`. -/
theorem IsPsiMixing.measure_limsup_eq_one_of_not_summable
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_lim : Tendsto ψ atTop (𝓝 0)) {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet[TauCeti.Probability.blockSigma X {n}] (A n))
    (hdiv : ¬ Summable (fun n ↦ P.real (A n))) :
    P (limsup A atTop) = 1 := by
  have hA_mΩ (n : ℕ) : MeasurableSet (A n) :=
    TauCeti.Probability.blockSigma_le _ (fun j _ ↦ hX j) _ (hA n)
  have h_tail (m : ℕ) : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Ici m)]
      (limsup A atTop) := by
    have htail_eq : limsup A atTop = ⋂ n : ℕ, ⋃ i : ℕ, A (i + n + m) := by
      ext ω
      simp only [limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
        Set.mem_iInter, Set.mem_iUnion]
      exact ⟨fun h n ↦ let ⟨k, hk, hAk⟩ := h (n + m); ⟨k - (n + m), by
        rwa [add_assoc, Nat.sub_add_cancel hk]⟩,
        fun h n ↦ let ⟨i, hi⟩ := h n; ⟨i + n + m, by omega, hi⟩⟩
    rw [htail_eq]
    refine @MeasurableSet.iInter _ _ (TauCeti.Probability.blockSigma X (Set.Ici m)) _ _ fun n ↦
      @MeasurableSet.iUnion _ _ (TauCeti.Probability.blockSigma X (Set.Ici m)) _ _ fun i ↦ ?_
    exact TauCeti.Probability.blockSigma_mono
      (Set.singleton_subset_iff.mpr (Set.mem_Ici.mpr (by omega))) _ (hA (i + n + m))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hψ_lim.eventually (gt_mem_nhds zero_lt_one))
  let K : ℝ := 1 + ∑ d ∈ Finset.range N, |ψ d|
  have hψ_bdd : ∀ d : ℕ, ψ d ≤ K := fun d ↦ by
    by_cases hdN : d < N
    · have hle : ψ d ≤ ∑ k ∈ Finset.range N, |ψ k| :=
        (le_abs_self (ψ d)).trans (Finset.single_le_sum (f := fun k ↦ |ψ k|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hdN))
      linarith
    · have hge : N ≤ d := Nat.le_of_not_lt hdN
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |ψ k| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [(hN d hge).le]
  let C : ℝ := 1 + K
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.range N, |ψ d| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [C, K]; linarith
  have hQI : IsPairwiseQuasiIndepSet P C A := by
    rw [isPairwiseQuasiIndepSet_iff]
    intro p q hpq
    have h_ordered {u v : ℕ} (huv : u < v) :
        P.real (A u ∩ A v) ≤ C * P.real (A u) * P.real (A v) := by
      have hAu : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc u u)] (A u) := by
        rw [Set.Icc_self]; exact hA u
      have hAv : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc v v)] (A v) := by
        rw [Set.Icc_self]; exact hA v
      have hmix_uv := (isPsiMixing_iff.mp hmix) (le_refl u) huv (le_refl v) hAu hAv
      have hsub := (le_abs_self _).trans hmix_uv
      have h1 : P.real (A u ∩ A v) ≤ (1 + ψ (v - u)) * P.real (A u) * P.real (A v) := by
        linarith
      refine h1.trans ?_
      have hC_le : 1 + ψ (v - u) ≤ C := by dsimp only [C]; linarith [hψ_bdd (v - u)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le measureReal_nonneg) measureReal_nonneg
    rcases lt_or_gt_of_ne hpq with hpq_lt | hqp_lt
    · exact h_ordered hpq_lt
    · rw [Set.inter_comm, mul_assoc, mul_comm (P.real (A p)), ← mul_assoc]
      exact h_ordered hqp_lt
  have hpos : 0 < P (limsup A atTop) :=
    measure_limsup_pos_of_isPairwiseQuasiIndepSet hA_mΩ hdiv hQI hC_pos
  rcases hmix.kolmogorov_zero_or_one hX hψ_lim h_tail with h0 | h1
  · exact absurd h0 hpos.ne'
  · exact h1

/-- Real-measure form of the divergent second Borel–Cantelli theorem under multiplicative
`ψ`-mixing (`P.real (limsup A atTop) = 1`). -/
theorem IsPsiMixing.measureReal_limsup_eq_one_of_not_summable
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_lim : Tendsto ψ atTop (𝓝 0)) {A : ℕ → Set Ω}
    (hA : ∀ n : ℕ, MeasurableSet[TauCeti.Probability.blockSigma X {n}] (A n))
    (hdiv : ¬ Summable (fun n ↦ P.real (A n))) :
    P.real (limsup A atTop) = 1 := by
  simp [Measure.real, hmix.measure_limsup_eq_one_of_not_summable hX hψ_lim hA hdiv]

/-! ### Stride Subsampling, Variance Bounds, Ottaviani Inequality, and Series Convergence -/

/-- **Arithmetic-progression subsampling stability of `ψ`-mixing**: for any stride `d₀ ≥ 1`
and offset `r : ℕ`, if `X` is `ψ`-mixing with rate `ψ`, then the subsampled sequence
`j ↦ X (r + j * d₀)` is `ψ`-mixing with rate `d ↦ ψ (d * d₀)`. -/
theorem IsPsiMixing.comp_stride {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} {ψ : ℕ → ℝ} (hmix : IsPsiMixing X P ψ)
    (r : ℕ) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) :
    IsPsiMixing (fun j ↦ X (r + j * d₀)) P (fun d ↦ ψ (d * d₀)) := by
  rw [isPsiMixing_iff]
  intro a b c d hab hbc hcd A B hA hB
  have hle_left : TauCeti.Probability.blockSigma (fun j ↦ X (r + j * d₀)) (Set.Icc a b) ≤
      TauCeti.Probability.blockSigma X (Set.Icc (r + a * d₀) (r + b * d₀)) := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro j hj
    exact TauCeti.Probability.measurable_blockSigma_of_mem
      (Set.mem_Icc.mpr ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d₀ hj.1) r,
        Nat.add_le_add_left (Nat.mul_le_mul_right d₀ hj.2) r⟩)
  have hle_right : TauCeti.Probability.blockSigma (fun j ↦ X (r + j * d₀)) (Set.Icc c d) ≤
      TauCeti.Probability.blockSigma X (Set.Icc (r + c * d₀) (r + d * d₀)) := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro j hj
    exact TauCeti.Probability.measurable_blockSigma_of_mem
      (Set.mem_Icc.mpr ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d₀ hj.1) r,
        Nat.add_le_add_left (Nat.mul_le_mul_right d₀ hj.2) r⟩)
  have hab' : r + a * d₀ ≤ r + b * d₀ := Nat.add_le_add_left (Nat.mul_le_mul_right d₀ hab) r
  have hbc' : r + b * d₀ < r + c * d₀ :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hbc (by omega)) r
  have hcd' : r + c * d₀ ≤ r + d * d₀ := Nat.add_le_add_left (Nat.mul_le_mul_right d₀ hcd) r
  have hgap : (r + c * d₀) - (r + b * d₀) = (c - b) * d₀ := by
    rw [Nat.add_sub_add_left, ← Nat.sub_mul]
  simpa only [hgap] using (isPsiMixing_iff.mp hmix) hab' hbc' hcd' (hle_left _ hA) (hle_right _ hB)

private lemma sum_psi_dist_erase_le {ψ : ℕ → ℝ} (hψ_nn : ∀ k : ℕ, 0 ≤ ψ (k + 1))
    (hψ_sum : Summable (fun k : ℕ ↦ ψ (k + 1))) (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s.erase i, ψ (Nat.dist i j) ≤ 2 * ∑' k : ℕ, ψ (k + 1) := by
  have hsplit : s.erase i = (s.filter (· < i)) ∪ (s.filter (i < ·)) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hjs⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hjs, hlt⟩
      · exact Or.inr ⟨hjs, hgt⟩
    · rintro (⟨hjs, hlt⟩ | ⟨hjs, hgt⟩)
      · exact ⟨hlt.ne, hjs⟩
      · exact ⟨hgt.ne', hjs⟩
  have hdisj : Disjoint (s.filter (· < i)) (s.filter (i < ·)) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦
      not_lt_of_gt (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ j ∈ s.filter (· < i), ψ (Nat.dist i j) ≤ ∑' k : ℕ, ψ (k + 1) := by
    have hrew : ∑ j ∈ s.filter (· < i), ψ (Nat.dist i j) =
        ∑ j ∈ s.filter (· < i), ψ ((i - j - 1) + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < i := (Finset.mem_filter.mp hj).2
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hlt.le, show i - j - 1 + 1 = i - j by omega]
    rw [hrew]
    have hinj : Set.InjOn (fun j : ℕ ↦ i - j - 1) (s.filter (· < i) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < i := (Finset.mem_filter.mp hj₁).2
      have h2 : j₂ < i := (Finset.mem_filter.mp hj₂).2
      dsimp only at heq; omega
    have himg : ∑ j ∈ s.filter (· < i), ψ ((i - j - 1) + 1) =
        ∑ k ∈ (s.filter (· < i)).image (fun j ↦ i - j - 1), ψ (k + 1) :=
      (Finset.sum_image (f := fun k ↦ ψ (k + 1)) hinj).symm
    rw [himg]
    exact hψ_sum.sum_le_tsum _ fun k _ ↦ hψ_nn k
  have hright : ∑ j ∈ s.filter (i < ·), ψ (Nat.dist i j) ≤ ∑' k : ℕ, ψ (k + 1) := by
    have hrew : ∑ j ∈ s.filter (i < ·), ψ (Nat.dist i j) =
        ∑ j ∈ s.filter (i < ·), ψ ((j - i - 1) + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hgt : i < j := (Finset.mem_filter.mp hj).2
      rw [Nat.dist_eq_sub_of_le hgt.le, show j - i - 1 + 1 = j - i by omega]
    rw [hrew]
    have hinj : Set.InjOn (fun j : ℕ ↦ j - i - 1) (s.filter (i < ·) : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : i < j₁ := (Finset.mem_filter.mp hj₁).2
      have h2 : i < j₂ := (Finset.mem_filter.mp hj₂).2
      dsimp only at heq; omega
    have himg : ∑ j ∈ s.filter (i < ·), ψ ((j - i - 1) + 1) =
        ∑ k ∈ (s.filter (i < ·)).image (fun j ↦ j - i - 1), ψ (k + 1) :=
      (Finset.sum_image (f := fun k ↦ ψ (k + 1)) hinj).symm
    rw [himg]
    exact hψ_sum.sum_le_tsum _ fun k _ ↦ hψ_nn k
  linarith

/-- **Variance bound for finite sums under summable `ψ`-mixing**: for a `ψ`-mixing sequence
with `∑' k, ψ (k + 1) < ∞` and single-coordinate `L²` observables `Y j`,
`Var[∑ j ∈ s, Y j; P] ≤ (1 + 2 * ∑' k, ψ (k + 1)) * ∑ j ∈ s, Var[Y j; P]`. -/
theorem IsPsiMixing.variance_sum_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_sum : Summable (fun k : ℕ ↦ ψ (k + 1)))
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    (s : Finset ℕ) (hY2 : ∀ j ∈ s, MemLp (Y j) 2 P) :
    Var[fun ω ↦ ∑ j ∈ s, Y j ω; P] ≤
      (1 + 2 * ∑' k : ℕ, ψ (k + 1)) * ∑ j ∈ s, Var[Y j; P] := by
  have hψ_nn (k : ℕ) : 0 ≤ ψ (k + 1) := hmix.psi_nonneg_of_pos (by omega)
  have hψ_dist_nn {i j : ℕ} (hij : i ≠ j) : 0 ≤ ψ (Nat.dist i j) := by
    have hpos : 1 ≤ Nat.dist i j := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [Nat.dist_eq_sub_of_le hlt.le]; omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hgt.le]; omega
    exact hmix.psi_nonneg_of_pos hpos
  rw [variance_fun_sum' hY2]
  have hsplit_inner (i : ℕ) (hi : i ∈ s) :
      ∑ j ∈ s, cov[Y i, Y j; P] = Var[Y i; P] + ∑ j ∈ s.erase i, cov[Y i, Y j; P] := by
    have hYi_mΩ : Measurable (Y i) :=
      (hY_meas i).mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl
    rw [← Finset.add_sum_erase s (fun j ↦ cov[Y i, Y j; P]) hi,
      covariance_self hYi_mΩ.aemeasurable]
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
  have hoff_le :
      ∑ i ∈ s, ∑ j ∈ s.erase i, cov[Y i, Y j; P] ≤
        (2 * ∑' k : ℕ, ψ (k + 1)) * ∑ i ∈ s, Var[Y i; P] := by
    have hpair (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s.erase i) :
        cov[Y i, Y j; P] ≤
          ψ (Nat.dist i j) * ((Var[Y i; P] + Var[Y j; P]) / 2) := by
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hjs : j ∈ s := Finset.mem_of_mem_erase hj
      have hcov := (le_abs_self _).trans
        (hmix.abs_covariance_le_of_ne hX hY_meas hne (hY2 i hi) (hY2 j hjs))
      have hamgm : √(Var[Y i; P] * Var[Y j; P]) ≤ (Var[Y i; P] + Var[Y j; P]) / 2 := by
        have hsq : 0 ≤ (√(Var[Y i; P]) - √(Var[Y j; P])) ^ 2 := sq_nonneg _
        rw [Real.sqrt_mul (variance_nonneg (Y i) P)]
        nlinarith [Real.sq_sqrt (variance_nonneg (Y i) P),
          Real.sq_sqrt (variance_nonneg (Y j) P)]
      exact hcov.trans (mul_le_mul_of_nonneg_left hamgm (hψ_dist_nn hne))
    have hsum1 :
        ∑ i ∈ s, ∑ j ∈ s.erase i, cov[Y i, Y j; P] ≤
          ∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * ((Var[Y i; P] + Var[Y j; P]) / 2) :=
      Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hpair i hi j hj
    have hsym :
        ∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * (Var[Y j; P] / 2) =
          ∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * (Var[Y i; P] / 2) := by
      have hl : ∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * (Var[Y j; P] / 2) =
          ∑ i ∈ s, ∑ j ∈ s, if j ≠ i then ψ (Nat.dist i j) * (Var[Y j; P] / 2) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter, Finset.filter_ne']
      have hr : ∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * (Var[Y i; P] / 2) =
          ∑ i ∈ s, ∑ j ∈ s, if j ≠ i then ψ (Nat.dist i j) * (Var[Y i; P] / 2) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter, Finset.filter_ne']
      rw [hl, hr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h, Nat.dist_comm]
    have hsum_eq :
        ∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * ((Var[Y i; P] + Var[Y j; P]) / 2) =
          ∑ i ∈ s, (∑ j ∈ s.erase i, ψ (Nat.dist i j)) * Var[Y i; P] := by
      have hadd :
          ∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * ((Var[Y i; P] + Var[Y j; P]) / 2) =
            (∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * (Var[Y i; P] / 2)) +
            (∑ i ∈ s, ∑ j ∈ s.erase i, ψ (Nat.dist i j) * (Var[Y j; P] / 2)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hadd, hsym, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    refine hsum1.trans (hsum_eq.le.trans ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (sum_psi_dist_erase_le hψ_nn hψ_sum s i) (variance_nonneg (Y i) P)
  linarith

private lemma measurable_sum_range_blockSigma
    {Ω E : Type*} [MeasurableSpace E]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    {b k : ℕ} (hk : k ≤ b + 1) :
    Measurable[TauCeti.Probability.blockSigma X (Set.Icc 0 b)]
      (fun ω ↦ ∑ j ∈ Finset.range k, Y j ω) := by
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  exact (hY_meas j).mono (TauCeti.Probability.blockSigma_mono
    (Set.singleton_subset_iff.mpr (Set.mem_Icc.mpr ⟨Nat.zero_le j, by omega⟩))) le_rfl

private lemma measurable_sum_Ico_blockSigma
    {Ω E : Type*} [MeasurableSpace E]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    {k M : ℕ} :
    Measurable[TauCeti.Probability.blockSigma X (Set.Icc k (M - 1))]
      (fun ω ↦ ∑ j ∈ Finset.Ico k M, Y j ω) := by
  refine Finset.measurable_sum _ fun j hj ↦ ?_
  have hmem := Finset.mem_Ico.mp hj
  exact (hY_meas j).mono (TauCeti.Probability.blockSigma_mono
    (Set.singleton_subset_iff.mpr (Set.mem_Icc.mpr ⟨hmem.1, by omega⟩))) le_rfl

private lemma measurableSet_firstPassage_blockSigma
    {Ω E : Type*} [MeasurableSpace E]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    {k : ℕ} (hk : 1 ≤ k) (thr : ℝ) :
    MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc 0 (k - 1))]
      {ω | thr < |∑ j ∈ Finset.range k, Y j ω| ∧
        ∀ j < k, |∑ i ∈ Finset.range j, Y i ω| ≤ thr} := by
  have heq :
      {ω | thr < |∑ j ∈ Finset.range k, Y j ω| ∧
          ∀ j < k, |∑ i ∈ Finset.range j, Y i ω| ≤ thr} =
        {ω | thr < |∑ j ∈ Finset.range k, Y j ω|} ∩
          ⋂ j ∈ Finset.range k, {ω | |∑ i ∈ Finset.range j, Y i ω| ≤ thr} := by
    ext ω; simp
  rw [heq]
  have hTk : Measurable[TauCeti.Probability.blockSigma X (Set.Icc 0 (k - 1))]
      (fun ω ↦ |∑ j ∈ Finset.range k, Y j ω|) :=
    continuous_abs.measurable.comp (measurable_sum_range_blockSigma hY_meas (by omega))
  refine (measurableSet_lt measurable_const hTk).inter
    (Finset.measurableSet_biInter _ fun j hj ↦ ?_)
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hTj : Measurable[TauCeti.Probability.blockSigma X (Set.Icc 0 (k - 1))]
      (fun ω ↦ |∑ i ∈ Finset.range j, Y i ω|) :=
    continuous_abs.measurable.comp (measurable_sum_range_blockSigma hY_meas (by omega))
  exact measurableSet_le hTj measurable_const

private lemma measurableSet_tailDiff_blockSigma
    {Ω E : Type*} [MeasurableSpace E]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    {k M : ℕ} (hkM : k < M) (lam : ℝ) :
    MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc k (M - 1))]
      {ω | |(∑ j ∈ Finset.range M, Y j ω) - (∑ j ∈ Finset.range k, Y j ω)| ≤ lam} := by
  have heq :
      {ω | |(∑ j ∈ Finset.range M, Y j ω) - (∑ j ∈ Finset.range k, Y j ω)| ≤ lam} =
        {ω | |∑ j ∈ Finset.Ico k M, Y j ω| ≤ lam} := by
    ext ω
    have hdiff : (∑ j ∈ Finset.range M, Y j ω) - (∑ j ∈ Finset.range k, Y j ω) =
        ∑ j ∈ Finset.Ico k M, Y j ω := by
      rw [← Finset.sum_range_add_sum_Ico (fun j ↦ Y j ω) hkM.le, add_sub_cancel_left]
    simp [hdiff]
  rw [heq]
  exact measurableSet_le
    (continuous_abs.measurable.comp (measurable_sum_Ico_blockSigma hY_meas)) measurable_const

/-- **Ottaviani-type maximal inequality under multiplicative `ψ`-mixing**: if `ψ 1 < 1` and
every tail increment `(∑_{j < M} Y_j) - (∑_{j < k} Y_j)` (`k ≤ M`) lies in `[-lam, lam]`
with probability at least `c`, then
`(1 - ψ 1) * c * P.real {ω | ∃ k ≤ M, 3 * lam < |∑_{j < k} Y_j ω|}` is at most
`P.real {ω | 2 * lam < |∑_{j < M} Y_j ω|}`. -/
theorem IsPsiMixing.ottaviani_max_ineq
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j)) (hψ1 : ψ 1 < 1)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    (M : ℕ) {lam c : ℝ} (hlam : 0 ≤ lam)
    (htail : ∀ k ≤ M,
      c ≤ P.real {ω | |(∑ j ∈ Finset.range M, Y j ω) - (∑ j ∈ Finset.range k, Y j ω)| ≤ lam}) :
    (1 - ψ 1) * c * P.real {ω | ∃ k ≤ M, 3 * lam < |∑ j ∈ Finset.range k, Y j ω|} ≤
      P.real {ω | 2 * lam < |∑ j ∈ Finset.range M, Y j ω|} := by
  let T : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, Y j ω
  let E : ℕ → Set Ω := fun k ↦
    {ω | 3 * lam < |T k ω| ∧ ∀ j < k, |T j ω| ≤ 3 * lam}
  let F : ℕ → Set Ω := fun k ↦ {ω | |T M ω - T k ω| ≤ lam}
  have hY_mΩ (j : ℕ) : Measurable (Y j) :=
    (hY_meas j).mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl
  have hT_mΩ (k : ℕ) : Measurable (T k) :=
    Finset.measurable_sum _ fun j _ ↦ hY_mΩ j
  have hE_mΩ (k : ℕ) : MeasurableSet (E k) := by
    have heq : E k = {ω | 3 * lam < |T k ω|} ∩ ⋂ j ∈ Finset.range k, {ω | |T j ω| ≤ 3 * lam} := by
      ext ω; simp [E]
    rw [heq]
    exact (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hT_mΩ k))).inter
      (Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_le (continuous_abs.measurable.comp (hT_mΩ j)) measurable_const)
  have hF_mΩ (k : ℕ) : MeasurableSet (F k) :=
    measurableSet_le (continuous_abs.measurable.comp ((hT_mΩ M).sub (hT_mΩ k))) measurable_const
  have hE_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 M) : Set ℕ) E := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_le_of_gt h1.1 (h2.2 k₁ hlt)
    · exact not_le_of_gt h2.1 (h1.2 k₂ hgt)
  have hEF_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 M) : Set ℕ) (fun k ↦ E k ∩ F k) := by
    intro k₁ hk₁ k₂ hk₂ hne
    exact ((hE_disj hk₁ hk₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
  have hmax_eq : {ω | ∃ k ≤ M, 3 * lam < |T k ω|} = ⋃ k ∈ Finset.Icc 1 M, E k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hkM, hTk⟩
      classical
      let Ppred : ℕ → Prop := fun j ↦ 3 * lam < |T j ω|
      have hex : ∃ j, Ppred j := ⟨k, hTk⟩
      let k₀ := Nat.find hex
      have hk₀_spec : 3 * lam < |T k₀ ω| := Nat.find_spec hex
      have hk₀_le : k₀ ≤ M := (Nat.find_min' hex hTk).trans hkM
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        rw [hk0] at hk₀_spec
        simp only [T, Finset.range_zero, Finset.sum_empty, abs_zero] at hk₀_spec
        linarith
      refine ⟨k₀, ⟨hk₀_pos, hk₀_le⟩, hk₀_spec, fun j hj ↦ ?_⟩
      exact le_of_not_gt (Nat.find_min hex hj)
    · rintro ⟨k, ⟨_, hkM⟩, hEk, _⟩
      exact ⟨k, hkM, hEk⟩
  have hEF_sub : (⋃ k ∈ Finset.Icc 1 M, E k ∩ F k) ⊆ {ω | 2 * lam < |T M ω|} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
    rcases hω with ⟨k, _, ⟨hTk, _⟩, hFk⟩
    have hFk' : |T M ω - T k ω| ≤ lam := hFk
    have htri : |T k ω| ≤ |T M ω| + |T M ω - T k ω| := by
      have h1 : T k ω = T M ω - (T M ω - T k ω) := by ring
      calc |T k ω| = |T M ω - (T M ω - T k ω)| := congrArg abs h1
        _ ≤ |T M ω| + |T M ω - T k ω| := abs_sub _ _
    change 2 * lam < |T M ω|
    linarith
  have hψ1_nn : 0 ≤ ψ 1 := hmix.psi_nonneg_of_pos le_rfl
  have hc_le_one : c ≤ 1 := by
    have hM := htail M le_rfl
    exact hM.trans (by
      have hle : P.real {ω | |T M ω - T M ω| ≤ lam} ≤ P.real Set.univ :=
        measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
      simpa only [probReal_univ] using hle)
  have hstep (k : ℕ) (hk : k ∈ Finset.Icc 1 M) :
      (1 - ψ 1) * c * P.real (E k) ≤ P.real (E k ∩ F k) := by
    have hk_mem := Finset.mem_Icc.mp hk
    rcases eq_or_lt_of_le hk_mem.2 with rfl | hkM
    · have hFM : F k = Set.univ := by
        ext ω; simp [F, hlam]
      rw [hFM, Set.inter_univ]
      have hfac : (1 - ψ 1) * c ≤ 1 := by nlinarith
      nlinarith [measureReal_nonneg (μ := P) (s := E k)]
    · have hE_blk : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc 0 (k - 1))] (E k) :=
        measurableSet_firstPassage_blockSigma hY_meas hk_mem.1 (3 * lam)
      have hF_blk : MeasurableSet[TauCeti.Probability.blockSigma X (Set.Icc k (M - 1))] (F k) :=
        measurableSet_tailDiff_blockSigma hY_meas hkM lam
      have hmix_k := (isPsiMixing_iff.mp hmix) (a := 0) (b := k - 1) (c := k) (d := M - 1)
        (Nat.zero_le _) (by omega) (by omega) hE_blk hF_blk
      rw [show k - (k - 1) = 1 by omega] at hmix_k
      have hlow : (1 - ψ 1) * P.real (E k) * P.real (F k) ≤ P.real (E k ∩ F k) := by
        have habs := (neg_le_abs _).trans hmix_k
        linarith
      have hFk_ge : c ≤ P.real (F k) := htail k hk_mem.2
      have h1 : (1 - ψ 1) * c * P.real (E k) ≤ (1 - ψ 1) * P.real (E k) * P.real (F k) := by
        have hfac : 0 ≤ (1 - ψ 1) * P.real (E k) :=
          mul_nonneg (by linarith) measureReal_nonneg
        calc (1 - ψ 1) * c * P.real (E k)
            = (1 - ψ 1) * P.real (E k) * c := by ring
          _ ≤ (1 - ψ 1) * P.real (E k) * P.real (F k) :=
              mul_le_mul_of_nonneg_left hFk_ge hfac
      exact h1.trans hlow
  calc (1 - ψ 1) * c * P.real {ω | ∃ k ≤ M, 3 * lam < |T k ω|}
      = (1 - ψ 1) * c * P.real (⋃ k ∈ Finset.Icc 1 M, E k) := by rw [hmax_eq]
    _ = (1 - ψ 1) * c * ∑ k ∈ Finset.Icc 1 M, P.real (E k) := by
        rw [measureReal_biUnion_finset hE_disj (fun k _ ↦ hE_mΩ k)]
    _ = ∑ k ∈ Finset.Icc 1 M, (1 - ψ 1) * c * P.real (E k) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.Icc 1 M, P.real (E k ∩ F k) :=
        Finset.sum_le_sum hstep
    _ = P.real (⋃ k ∈ Finset.Icc 1 M, E k ∩ F k) :=
        (measureReal_biUnion_finset hEF_disj (fun k _ ↦ (hE_mΩ k).inter (hF_mΩ k))).symm
    _ ≤ P.real {ω | 2 * lam < |T M ω|} :=
        measureReal_mono hEF_sub (measure_ne_top P _)

private lemma blockSigma_singleton_comp {Ω E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (f : ℕ → ℕ) (j : ℕ) :
    TauCeti.Probability.blockSigma X {f j} =
      TauCeti.Probability.blockSigma (fun k ↦ X (f k)) {j} := by
  rw [TauCeti.Probability.blockSigma_def, TauCeti.Probability.blockSigma_def]
  simp

private lemma sum_Ico_shift (g : ℕ → ℝ) (N k M : ℕ) :
    ∑ j ∈ Finset.Ico (N + k) (N + M), g j = ∑ j ∈ Finset.Ico k M, g (N + j) := by
  rw [add_comm N k, add_comm N M, ← Finset.sum_Ico_add' g k M N]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]

private lemma ae_tendsto_sum_of_psi_one_lt_one
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ1 : ψ 1 < 1) (hψ_sum : Summable (fun k : ℕ ↦ ψ (k + 1)))
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    (hY2 : ∀ j, MemLp (Y j) 2 P) (hY0 : ∀ j, ∫ ω, Y j ω ∂P = 0)
    (hvar : Summable (fun j ↦ Var[Y j; P])) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, Y j ω) atTop (𝓝 L) := by
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ j ∈ Finset.range N, Y j ω
  let Cψ : ℝ := 1 + 2 * ∑' k : ℕ, ψ (k + 1)
  have hψ_nn (k : ℕ) : 0 ≤ ψ (k + 1) := hmix.psi_nonneg_of_pos (by omega)
  have hCψ_pos : 0 < Cψ := by
    have htsum_nn : 0 ≤ ∑' k : ℕ, ψ (k + 1) := tsum_nonneg hψ_nn
    dsimp only [Cψ]; linarith
  have hY_mΩ (j : ℕ) : Measurable (Y j) :=
    (hY_meas j).mono (TauCeti.Probability.blockSigma_le _ fun _ _ ↦ hX _) le_rfl
  have hS_mΩ (N : ℕ) : Measurable (S N) :=
    Finset.measurable_sum _ fun j _ ↦ hY_mΩ j
  have htail_cheb (N : ℕ) {lam : ℝ} (hlam : 0 < lam) (k M : ℕ) (hkM : k ≤ M) :
      P.real {ω | lam ≤ |∑ j ∈ Finset.Ico (N + k) (N + M), Y j ω|} ≤
        Cψ * (∑' j : ℕ, Var[Y (N + j); P]) / lam ^ 2 := by
    let Z : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico (N + k) (N + M), Y j ω
    have hZ_eq : Z = ∑ j ∈ Finset.Ico (N + k) (N + M), Y j := by
      ext ω; simp [Z]
    have hZ2 : MemLp Z 2 P := by
      rw [hZ_eq]
      exact memLp_finsetSum' (Finset.Ico (N + k) (N + M)) fun j _ ↦ hY2 j
    have hZ0 : ∫ ω, Z ω ∂P = 0 := by
      dsimp only [Z]
      rw [integral_finsetSum _ fun j _ ↦ (hY2 j).integrable one_le_two]
      exact Finset.sum_eq_zero fun j _ ↦ hY0 j
    have hcheb := meas_ge_le_variance_div_sq hZ2 hlam
    simp only [hZ0, sub_zero] at hcheb
    have hcheb_real : P.real {ω | lam ≤ |Z ω|} ≤ Var[Z; P] / lam ^ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Z P) (sq_nonneg lam))] at h1
      exact h1
    have hvarZ : Var[Z; P] ≤ Cψ * ∑ j ∈ Finset.Ico (N + k) (N + M), Var[Y j; P] :=
      hmix.variance_sum_le hX hψ_sum hY_meas (Finset.Ico (N + k) (N + M)) fun j _ ↦ hY2 j
    have hsum_le : ∑ j ∈ Finset.Ico (N + k) (N + M), Var[Y j; P] ≤
        ∑' j : ℕ, Var[Y (N + j); P] := by
      have hshift_sum : Summable (fun j : ℕ ↦ Var[Y (N + j); P]) :=
        hvar.comp_injective (add_right_injective N)
      rw [sum_Ico_shift (fun j ↦ Var[Y j; P]) N k M]
      exact hshift_sum.sum_le_tsum _ fun j _ ↦ variance_nonneg _ P
    refine hcheb_real.trans ?_
    exact div_le_div_of_nonneg_right
      (hvarZ.trans (mul_le_mul_of_nonneg_left hsum_le hCψ_pos.le)) (sq_nonneg lam)
  have hosc_zero (ε : ℝ) (hε : 0 < ε) :
      P (⋂ N : ℕ, ⋃ k : ℕ, {ω | 3 * ε < |S (N + k) ω - S N ω|}) = 0 := by
    let tailV : ℕ → ℝ := fun N ↦ ∑' j : ℕ, Var[Y (N + j); P]
    have htailV_tendsto : Tendsto tailV atTop (𝓝 0) := by
      have h := tendsto_sum_nat_add (fun j ↦ Var[Y j; P])
      simpa only [tailV, add_comm] using h
    have h_event_le :
        ∀ᶠ N : ℕ in atTop,
          P.real (⋃ k : ℕ, {ω | 3 * ε < |S (N + k) ω - S N ω|}) ≤
            (2 / (1 - ψ 1)) * (Cψ * tailV N / ε ^ 2) := by
      have hthresh : 0 < ε ^ 2 / (2 * Cψ) := by positivity
      filter_upwards [htailV_tendsto.eventually (gt_mem_nhds hthresh)] with N hN
      have hsmall : Cψ * tailV N / ε ^ 2 ≤ 1 / 2 := by
        have h1 : Cψ * tailV N < ε ^ 2 / 2 := by
          have := mul_lt_mul_of_pos_left hN hCψ_pos
          have heq : Cψ * (ε ^ 2 / (2 * Cψ)) = ε ^ 2 / 2 := by field_simp
          linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hε) (by norm_num : (0 : ℝ) < 2)]
        linarith
      let X' : ℕ → Ω → E := fun j ↦ X (N + j)
      let Y' : ℕ → Ω → ℝ := fun j ↦ Y (N + j)
      have hmix' : IsPsiMixing X' P ψ := by
        simpa only [mul_one] using hmix.comp_stride N le_rfl
      have hX' : ∀ j, Measurable (X' j) := fun j ↦ hX (N + j)
      have hY'_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X' {j}] (Y' j) := fun j ↦ by
        rw [← blockSigma_singleton_comp X (fun k ↦ N + k) j]
        exact hY_meas (N + j)
      have hsum_shift (k : ℕ) (ω : Ω) :
          ∑ j ∈ Finset.range k, Y' j ω = S (N + k) ω - S N ω := by
        dsimp only [S, Y']
        rw [Finset.sum_range_add, add_sub_cancel_left]
      have hM_bound (M : ℕ) :
          P.real {ω | ∃ k ≤ M, 3 * ε < |S (N + k) ω - S N ω|} ≤
            (2 / (1 - ψ 1)) * (Cψ * tailV N / ε ^ 2) := by
        have htail_half : ∀ k ≤ M,
            (1 / 2 : ℝ) ≤ P.real
              {ω | |(∑ j ∈ Finset.range M, Y' j ω) - (∑ j ∈ Finset.range k, Y' j ω)| ≤ ε} := by
          intro k hkM
          have hdiff_eq (ω : Ω) :
              (∑ j ∈ Finset.range M, Y' j ω) - (∑ j ∈ Finset.range k, Y' j ω) =
                ∑ j ∈ Finset.Ico (N + k) (N + M), Y j ω := by
            rw [← Finset.sum_range_add_sum_Ico (fun j ↦ Y' j ω) hkM, add_sub_cancel_left]
            exact (sum_Ico_shift (fun j ↦ Y j ω) N k M).symm
          have hcomp :
              {ω | |(∑ j ∈ Finset.range M, Y' j ω) - (∑ j ∈ Finset.range k, Y' j ω)| ≤ ε} =
                {ω | ε < |∑ j ∈ Finset.Ico (N + k) (N + M), Y j ω|}ᶜ := by
            ext ω; simp [hdiff_eq ω]
          have hm_gt : MeasurableSet {ω | ε < |∑ j ∈ Finset.Ico (N + k) (N + M), Y j ω|} :=
            measurableSet_lt measurable_const
              (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦ hY_mΩ j))
          have hgt_sub : {ω | ε < |∑ j ∈ Finset.Ico (N + k) (N + M), Y j ω|} ⊆
              {ω | ε ≤ |∑ j ∈ Finset.Ico (N + k) (N + M), Y j ω|} := by
            intro ω hω
            simp only [Set.mem_ofPred_eq] at hω ⊢
            exact le_of_lt hω
          have hgt_le : P.real {ω | ε < |∑ j ∈ Finset.Ico (N + k) (N + M), Y j ω|} ≤ 1 / 2 :=
            (measureReal_mono hgt_sub (measure_ne_top P _)).trans
              ((htail_cheb N hε k M hkM).trans hsmall)
          rw [hcomp, probReal_compl_eq_one_sub hm_gt]
          linarith
        have hott := hmix'.ottaviani_max_ineq hX' hψ1 hY'_meas M hε.le htail_half
        have h2lam :
            P.real {ω | 2 * ε < |∑ j ∈ Finset.range M, Y' j ω|} ≤ Cψ * tailV N / ε ^ 2 := by
          have heq : (fun ω ↦ ∑ j ∈ Finset.range M, Y' j ω) =
              fun ω ↦ ∑ j ∈ Finset.Ico (N + 0) (N + M), Y j ω := by
            ext ω
            rw [sum_Ico_shift (fun j ↦ Y j ω) N 0 M, Nat.Ico_zero_eq_range]
          have hsub : {ω | 2 * ε < |∑ j ∈ Finset.range M, Y' j ω|} ⊆
              {ω | ε ≤ |∑ j ∈ Finset.Ico (N + 0) (N + M), Y j ω|} := by
            intro ω hω
            simp only [Set.mem_ofPred_eq] at hω ⊢
            rw [← congrFun heq ω]; linarith
          exact (measureReal_mono hsub (measure_ne_top P _)).trans
            (htail_cheb N hε 0 M (Nat.zero_le M))
        have hott' : (1 - ψ 1) * (1 / 2) *
            P.real {ω | ∃ k ≤ M, 3 * ε < |S (N + k) ω - S N ω|} ≤
              Cψ * tailV N / ε ^ 2 := by
          have hset_eq : {ω | ∃ k ≤ M, 3 * ε < |∑ j ∈ Finset.range k, Y' j ω|} =
              {ω | ∃ k ≤ M, 3 * ε < |S (N + k) ω - S N ω|} := by
            ext ω; simp_rw [hsum_shift]
          rw [← hset_eq]
          exact hott.trans h2lam
        have hpos : 0 < 1 - ψ 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hott' (show 0 ≤ 2 / (1 - ψ 1) by positivity)
        have hcancel : 2 / (1 - ψ 1) * ((1 - ψ 1) * (1 / 2) *
            P.real {ω | ∃ k ≤ M, 3 * ε < |S (N + k) ω - S N ω|}) =
            P.real {ω | ∃ k ≤ M, 3 * ε < |S (N + k) ω - S N ω|} := by
          field_simp
        linarith
      let A : ℕ → Set Ω := fun M ↦ {ω | ∃ k ≤ M, 3 * ε < |S (N + k) ω - S N ω|}
      have hA_mono : Monotone A := fun M₁ M₂ hM ω ⟨k, hk, hlt⟩ ↦ ⟨k, hk.trans hM, hlt⟩
      have hA_union : (⋃ M : ℕ, A M) = ⋃ k : ℕ, {ω | 3 * ε < |S (N + k) ω - S N ω|} := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
        exact ⟨fun ⟨_, k, _, hlt⟩ ↦ ⟨k, hlt⟩, fun ⟨k, hlt⟩ ↦ ⟨k, k, le_rfl, hlt⟩⟩
      have hlim_enn : Tendsto (fun M ↦ P (A M)) atTop
          (𝓝 (P (⋃ k : ℕ, {ω | 3 * ε < |S (N + k) ω - S N ω|}))) := by
        rw [← hA_union]; exact tendsto_measure_iUnion_atTop hA_mono
      have hlim_real : Tendsto (fun M ↦ P.real (A M)) atTop
          (𝓝 (P.real (⋃ k : ℕ, {ω | 3 * ε < |S (N + k) ω - S N ω|}))) :=
        (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp hlim_enn
      exact le_of_tendsto hlim_real (.of_forall hM_bound)
    have hrhs_tendsto :
        Tendsto (fun N ↦ (2 / (1 - ψ 1)) * (Cψ * tailV N / ε ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ Cψ * tailV N / ε ^ 2) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_div] using
          (tendsto_const_nhds.mul htailV_tendsto).div_const (ε ^ 2)
      simpa only [mul_zero] using tendsto_const_nhds.mul h1
    have h_inter_real_le :
        P.real (⋂ N : ℕ, ⋃ k : ℕ, {ω | 3 * ε < |S (N + k) ω - S N ω|}) ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tendsto ?_
      filter_upwards [h_event_le] with N hN
      exact (measureReal_mono (Set.iInter_subset _ N) (measure_ne_top P _)).trans hN
    have h_real_zero : P.real (⋂ N : ℕ, ⋃ k : ℕ, {ω | 3 * ε < |S (N + k) ω - S N ω|}) = 0 :=
      le_antisymm h_inter_real_le measureReal_nonneg
    rw [← ofReal_measureReal (h := measure_ne_top P _), h_real_zero, ENNReal.ofReal_zero]
  have hbad_zero :
      P (⋃ m : ℕ, ⋂ N : ℕ, ⋃ k : ℕ,
        {ω | 3 * (1 / (6 * ((m : ℝ) + 1))) < |S (N + k) ω - S N ω|}) = 0 :=
    measure_iUnion_null fun m ↦ hosc_zero (1 / (6 * ((m : ℝ) + 1))) (by positivity)
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hbad_zero
  by_contra hnot
  apply hω
  have hcauchy : CauchySeq (fun N ↦ S N ω) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    have hnot_m : ω ∉ ⋂ N : ℕ, ⋃ k : ℕ,
        {ω | 3 * (1 / (6 * ((m : ℝ) + 1))) < |S (N + k) ω - S N ω|} := fun h ↦
      hnot (Set.mem_iUnion.mpr ⟨m, h⟩)
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, not_forall, not_exists,
      not_lt] at hnot_m
    obtain ⟨N, hN⟩ := hnot_m
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hp' : |S p ω - S N ω| ≤ 3 * (1 / (6 * ((m : ℝ) + 1))) := by
      have := hN (p - N)
      rwa [Nat.add_sub_cancel' hp] at this
    have hq' : |S q ω - S N ω| ≤ 3 * (1 / (6 * ((m : ℝ) + 1))) := by
      have := hN (q - N)
      rwa [Nat.add_sub_cancel' hq] at this
    rw [Real.dist_eq]
    have htri : |S p ω - S q ω| ≤ |S p ω - S N ω| + |S q ω - S N ω| := by
      have h1 : S p ω - S q ω = (S p ω - S N ω) - (S q ω - S N ω) := by ring
      rw [h1]; exact abs_sub _ _
    have h6 : 3 * (1 / (6 * ((m : ℝ) + 1))) + 3 * (1 / (6 * ((m : ℝ) + 1))) =
        1 / ((m : ℝ) + 1) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp; ring
    linarith
  exact cauchySeq_tendsto_of_complete hcauchy

private lemma sum_range_split_stride {d₀ : ℕ} (hd₀ : 0 < d₀) (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n =
      ∑ r ∈ Finset.range d₀, ∑ q ∈ Finset.range ((N + d₀ - 1 - r) / d₀), f (r + q * d₀) := by
  let S_r : ℕ → Finset ℕ := fun r ↦
    (Finset.range ((N + d₀ - 1 - r) / d₀)).image (fun q ↦ r + q * d₀)
  have hS_eq : Finset.range N = (Finset.range d₀).biUnion S_r := by
    ext n
    simp only [Finset.mem_range, Finset.mem_biUnion, S_r, Finset.mem_image]
    constructor
    · intro hn
      refine ⟨n % d₀, Nat.mod_lt n hd₀, n / d₀, ?_, ?_⟩
      · have hdiv_eq : n = n % d₀ + n / d₀ * d₀ := by
          have := Nat.div_add_mod n d₀
          linarith [mul_comm d₀ (n / d₀)]
        have hlt_num : (n / d₀) * d₀ + d₀ ≤ N + d₀ - 1 - n % d₀ := by
          have : n + 1 ≤ N := hn
          have : n % d₀ < d₀ := Nat.mod_lt n hd₀
          omega
        exact (Nat.lt_div_iff_mul_lt hd₀).mpr (by omega)
      · have := Nat.div_add_mod n d₀
        linarith [mul_comm d₀ (n / d₀)]
    · rintro ⟨r, hr, q, hq, rfl⟩
      have hq_mul : q * d₀ + d₀ ≤ N + d₀ - 1 - r := by
        have h2 : (q + 1) * d₀ ≤ N + d₀ - 1 - r := by
          have hle : q + 1 ≤ (N + d₀ - 1 - r) / d₀ := hq
          exact (Nat.mul_le_mul_right d₀ hle).trans (Nat.div_mul_le_self _ _)
        linarith
      omega
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.range d₀) : Set ℕ) S_r := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_image.mp hn₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨q₂, _, heq⟩
    have hr₁_lt : r₁ < d₀ := Finset.mem_range.mp hr₁
    have hr₂_lt : r₂ < d₀ := Finset.mem_range.mp hr₂
    have hmod1 : (r₁ + q₁ * d₀) % d₀ = r₁ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁_lt]
    have hmod2 : (r₂ + q₂ * d₀) % d₀ = r₂ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₂_lt]
    exact hne (by rw [← hmod1, ← heq, hmod2])
  rw [hS_eq, Finset.sum_biUnion hS_disj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_image]
  intro q₁ _ q₂ _ heq
  have hmul : q₁ * d₀ = q₂ * d₀ := Nat.add_left_cancel heq
  exact Nat.eq_of_mul_eq_mul_right hd₀ hmul

/-- **Kolmogorov two-series theorem under summable `ψ`-mixing**: if `X` is `ψ`-mixing with
`∑' k, ψ (k + 1) < ∞`, and `(Y j)` are mean-zero `blockSigma X {j}`-measurable `L²` random
variables with `∑' j, Var[Y j; P] < ∞`, then `∑_{j < N} Y j` converges almost surely as
`N → ∞`. -/
theorem IsPsiMixing.ae_tendsto_sum_of_summable_variance
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℕ → ℝ}
    (hmix : IsPsiMixing X P ψ) (hX : ∀ j, Measurable (X j))
    (hψ_sum : Summable (fun k : ℕ ↦ ψ (k + 1)))
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j, Measurable[TauCeti.Probability.blockSigma X {j}] (Y j))
    (hY2 : ∀ j, MemLp (Y j) 2 P) (hY0 : ∀ j, ∫ ω, Y j ω ∂P = 0)
    (hvar : Summable (fun j ↦ Var[Y j; P])) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, Y j ω) atTop (𝓝 L) := by
  have hψ_tendsto : Tendsto (fun k : ℕ ↦ ψ (k + 1)) atTop (𝓝 0) :=
    hψ_sum.tendsto_atTop_zero
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (hψ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let d₀ : ℕ := k₀ + 1
  have hd₀_pos : 0 < d₀ := Nat.succ_pos k₀
  have hψ_d₀_lt : ψ d₀ < 1 := (hk₀ k₀ le_rfl).trans (by norm_num)
  have hstride_conv (r : ℕ) :
      ∀ᵐ ω ∂P, ∃ L : ℝ,
        Tendsto (fun Q ↦ ∑ q ∈ Finset.range Q, Y (r + q * d₀) ω) atTop (𝓝 L) := by
    let Xr : ℕ → Ω → E := fun q ↦ X (r + q * d₀)
    let Yr : ℕ → Ω → ℝ := fun q ↦ Y (r + q * d₀)
    let ψr : ℕ → ℝ := fun d ↦ ψ (d * d₀)
    have hmix_r : IsPsiMixing Xr P ψr := hmix.comp_stride r hd₀_pos
    have hXr : ∀ q, Measurable (Xr q) := fun q ↦ hX (r + q * d₀)
    have hψr1 : ψr 1 < 1 := by simpa only [ψr, one_mul] using hψ_d₀_lt
    have hψr_sum : Summable (fun k : ℕ ↦ ψr (k + 1)) := by
      have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) * d₀ - 1) := by
        intro k₁ k₂ heq
        dsimp only at heq
        have h1 : 1 ≤ (k₁ + 1) * d₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have h2 : 1 ≤ (k₂ + 1) * d₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have hmul : (k₁ + 1) * d₀ = (k₂ + 1) * d₀ := by
          have := congrArg (· + 1) heq
          rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
        have := Nat.eq_of_mul_eq_mul_right hd₀_pos hmul
        omega
      have hcomp := hψ_sum.comp_injective hinj
      refine hcomp.congr fun k ↦ ?_
      have h1 : 1 ≤ (k + 1) * d₀ := Nat.one_le_iff_ne_zero.mpr (by positivity)
      dsimp only [Function.comp_apply, ψr]
      rw [Nat.sub_add_cancel h1]
    have hYr_meas : ∀ q, Measurable[TauCeti.Probability.blockSigma Xr {q}] (Yr q) := fun q ↦ by
      rw [← blockSigma_singleton_comp X (fun k ↦ r + k * d₀) q]
      exact hY_meas (r + q * d₀)
    have hYr2 : ∀ q, MemLp (Yr q) 2 P := fun q ↦ hY2 (r + q * d₀)
    have hYr0 : ∀ q, ∫ ω, Yr q ω ∂P = 0 := fun q ↦ hY0 (r + q * d₀)
    have hvar_r : Summable (fun q ↦ Var[Yr q; P]) := by
      have hinj : Function.Injective (fun q : ℕ ↦ r + q * d₀) := fun q₁ q₂ heq ↦
        Nat.eq_of_mul_eq_mul_right hd₀_pos (Nat.add_left_cancel heq)
      exact hvar.comp_injective hinj
    exact ae_tendsto_sum_of_psi_one_lt_one hmix_r hXr hψr1 hψr_sum hYr_meas hYr2 hYr0 hvar_r
  have hall : ∀ᵐ ω ∂P, ∀ r ∈ Finset.range d₀,
      ∃ L : ℝ, Tendsto (fun Q ↦ ∑ q ∈ Finset.range Q, Y (r + q * d₀) ω) atTop (𝓝 L) :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range d₀))).mpr fun r _ ↦ hstride_conv r
  filter_upwards [hall] with ω hω
  choose L hL using fun r : Fin d₀ ↦ hω r.val (Finset.mem_range.mpr r.isLt)
  refine ⟨∑ r : Fin d₀, L r, ?_⟩
  have hsplit_eq : (fun N ↦ ∑ n ∈ Finset.range N, Y n ω) =
      fun N ↦ ∑ r : Fin d₀, ∑ q ∈ Finset.range ((N + d₀ - 1 - r.val) / d₀), Y (r.val +
        q * d₀) ω := by
    ext N
    rw [sum_range_split_stride hd₀_pos (fun n ↦ Y n ω) N, Finset.sum_range]
  rw [hsplit_eq]
  refine tendsto_finsetSum Finset.univ fun r _ ↦ ?_
  have hQ_tendsto : Tendsto (fun N : ℕ ↦ (N + d₀ - 1 - r.val) / d₀) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨B * d₀ + d₀, fun N hN ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hd₀_pos).mpr (by have := r.isLt; omega)
  exact (hL r).comp hQ_tendsto

/-- Concrete `[Nontrivial]` non-vacuity witness for
`ProbabilityTheory.IsPsiMixing.variance_sum_le` and
`ProbabilityTheory.IsPsiMixing.ae_tendsto_sum_of_summable_variance`: scaled i.i.d. standard
Gaussian coordinates `Y j ω = ω j / (j + 1)` on `ℕ → ℝ` satisfy all hypotheses with `ψ ≡ 0`
and converge almost surely. -/
theorem exists_isPsiMixing_ae_tendsto_sum_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (X : ℕ → Ω → ℝ) (Y : ℕ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧ (∀ j, @Measurable Ω ℝ mΩ _ (X j)) ∧
      @IsPsiMixing Ω ℝ mΩ _ X P (fun _ ↦ 0) ∧
      (∀ j, ∃ ω₁ ω₂, Y j ω₁ ≠ Y j ω₂) ∧
      (∀ s : Finset ℕ, @variance Ω mΩ (fun ω ↦ ∑ j ∈ s, Y j ω) P ≤
        ∑ j ∈ s, @variance Ω mΩ (Y j) P) ∧
      (∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, Y j ω) atTop (𝓝 L)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ gaussianReal 0 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j / ((j : ℝ) + 1)
  have hX : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hmix : IsPsiMixing X P (fun _ ↦ 0) :=
    IsPsiMixing.of_iIndepFun
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ gaussianReal 0 1)) hX
  have hYeq (j : ℕ) : Y j = fun ω ↦ ((j : ℝ) + 1)⁻¹ * X j ω := by
    ext ω; simp [Y, X, div_eq_inv_mul]
  have hY_meas (j : ℕ) : Measurable[TauCeti.Probability.blockSigma X {j}] (Y j) :=
    (continuous_id.div_const ((j : ℝ) + 1)).measurable.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (Set.mem_singleton j))
  have hmp (j : ℕ) : MeasurePreserving (X j) P (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ ↦ gaussianReal 0 1) j
  have hX2 (j : ℕ) : MemLp (X j) 2 P :=
    (memLp_id_gaussianReal 2).comp_measurePreserving (hmp j)
  have hY2 (j : ℕ) : MemLp (Y j) 2 P := by
    rw [hYeq j]; exact (hX2 j).const_mul _
  have hX0 (j : ℕ) : ∫ ω, X j ω ∂P = 0 := by
    have h := integral_map (μ := P) (hX j).aemeasurable (f := id) aestronglyMeasurable_id
    rw [(hmp j).map_eq] at h
    simpa only [id_eq, integral_id_gaussianReal] using h.symm
  have hY0 (j : ℕ) : ∫ ω, Y j ω ∂P = 0 := by
    rw [hYeq j, integral_const_mul, hX0 j, mul_zero]
  have hvar_eq (j : ℕ) : Var[Y j; P] = (((j : ℝ) + 1) ^ 2)⁻¹ := by
    have hXvar : Var[X j; P] = 1 := by
      have h1 := (hmp j).variance_fun_comp (f := id) measurable_id.aemeasurable
      simpa [variance_id_gaussianReal] using h1
    rw [hYeq j, variance_const_mul, hXvar, mul_one, inv_pow]
  have hvar_sum : Summable (fun j : ℕ ↦ Var[Y j; P]) := by
    simp_rw [hvar_eq]
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    exact (h2.comp_injective Nat.succ_injective).congr fun j ↦ by simp [Nat.cast_succ]
  have hψ_sum : Summable (fun _ : ℕ ↦ (0 : ℝ)) := summable_zero
  refine ⟨ℕ → ℝ, inferInstance, P, X, Y, inferInstance, inferInstance, hX, hmix, ?_, ?_, ?_⟩
  · intro j
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩
    simp only [Y, zero_div, ne_eq]
    exact (div_pos one_pos (by positivity)).ne
  · intro s
    have h := hmix.variance_sum_le hX hψ_sum hY_meas s fun j _ ↦ hY2 j
    simpa only [tsum_zero, mul_zero, add_zero, one_mul] using h
  · exact hmix.ae_tendsto_sum_of_summable_variance hX hψ_sum hY_meas hY2 hY0 hvar_sum

end ProbabilityTheory
