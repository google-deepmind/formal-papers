module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# One-Dimensional Kac–Rice Foundations

Reusable Layer 3 foundations under standard Lean axioms for one-dimensional Kac–Rice formulas on
compact intervals:
1. **Joint Gaussianity of `(Y, Y')`**: difference quotients of a centered sample-path differentiable
   Gaussian process converge in `L²(P)` to `deriv (Y · ω) s`, giving joint Gaussianity and exact
   covariance formulas in terms of partial derivatives `r₁₀`, `r₀₁`, `r₁₁` of `r`.
2. **Bulinskaya's Lemma in 1D & zero-set finiteness**: uniform nondegeneracy of `(Y t, deriv Y t)`
   and `C²` sample paths yield almost surely no double zeros on `[a, b]` and finite zero sets.
3. **Dyadic sign-change monotonicity**: `dyadicSignChanges a b p f` is monotone in `p` when dyadic
   grid points avoid zeros, bounded above by zero-set cardinality, and eventually equal to
   `Set.ncard {t ∈ [a, b] | f t = 0}` under no double zeros, with positive/negative witnesses.

## Main declarations

- `ProbabilityTheory.IsGaussianProcess`: `aemeasurable_deriv`, `hasGaussianLaw_deriv`,
  `integral_deriv_eq_zero`, `hasGaussianLaw_eval_deriv_euclidean`, `hasGaussianLaw_eval_deriv`,
  `integral_deriv_mul_eq`, `integral_mul_deriv_eq`, `integral_deriv_mul_deriv_eq`,
  `hasGaussianLaw_pair_deriv`, `hasGaussianLaw_quad_deriv`
- `ProbabilityTheory`: `hasLaw_multivariateGaussian_of_hasGaussianLaw`, `ae_no_double_zero_Icc`,
  `ae_ne_zero_countable`, `exists_isGaussianProcess_no_double_zero_witness`
- `Real`: `finite_zeroSet_of_no_double_zero`, `dyadicGridPoint`, `dyadicSignChanges`,
  `dyadicSignChanges_mono`, `dyadicSignChanges_le_encard`, `dyadicSignChanges_le_ncard`,
  `eventually_dyadicSignChanges_eq_ncard`, `exists_dyadicSignChanges_eq_ncard_linear_witness`,
  `not_dyadicSignChanges_eq_ncard_sq_witness`,
  `not_dyadicSignChanges_le_ncard_infinite_zeros_witness`

## References

* Louis Gass, *Variance of the number of zeros of dependent Gaussian trigonometric polynomials*,
  arXiv:2103.08002 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Joint Gaussianity and Covariance Derivatives for Differentiable Gaussian Processes -/

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : ℝ → Ω → ℝ}

private noncomputable def invSuccSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹

private lemma invSuccSeq_ne (n : ℕ) : invSuccSeq n ≠ 0 := by dsimp [invSuccSeq]; positivity

private lemma tendsto_invSuccSeq : Tendsto invSuccSeq atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_add_nhdsNE {s : ℝ} {h : ℕ → ℝ} (hh_ne : ∀ n, h n ≠ 0)
    (hh_lim : Tendsto h atTop (𝓝 0)) : Tendsto (fun n ↦ s + h n) atTop (𝓝[≠] s) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using tendsto_const_nhds.add hh_lim) (Eventually.of_forall fun n ↦ by simp [hh_ne n])

private lemma tendsto_slope_add {f : ℝ → ℝ} {s d : ℝ}
    (hd : HasDerivAt f d s) {h : ℕ → ℝ} (hh_ne : ∀ n, h n ≠ 0) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ (h n)⁻¹ * (f (s + h n) - f s)) atTop (𝓝 d) :=
  ((hasDerivAt_iff_tendsto_slope.1 hd).comp (tendsto_add_nhdsNE hh_ne hh_lim)).congr fun n ↦ by
    simp [slope_def_field, add_sub_cancel_left, div_eq_inv_mul]

/-- Pathwise differentiability of a Gaussian process implies almost-everywhere measurability of
its sample-path derivative `ω ↦ deriv (Y · ω) s`. -/
lemma aemeasurable_deriv (hY : IsGaussianProcess Y P) {s : ℝ}
    (hdiff : ∀ ω, DifferentiableAt ℝ (Y · ω) s) : AEMeasurable (fun ω ↦ deriv (Y · ω) s) P :=
  aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n ↦ ((hY.aemeasurable (s + invSuccSeq n)).sub
      (hY.aemeasurable s)).const_mul (invSuccSeq n)⁻¹)
    (Eventually.of_forall fun ω ↦
      tendsto_slope_add (hdiff ω).hasDerivAt invSuccSeq_ne tendsto_invSuccSeq)

private lemma hasGaussianLaw_slope (hY : IsGaussianProcess Y P) (s h : ℝ) :
    HasGaussianLaw (fun ω ↦ h⁻¹ * (Y (s + h) ω - Y s ω)) P :=
  (hY.hasGaussianLaw_fun_sub (s := s + h) (t := s)).fun_smul h⁻¹

private lemma integral_slope_eq_zero (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (s h : ℝ) : ∫ ω, h⁻¹ * (Y (s + h) ω - Y s ω) ∂P = 0 := by
  rw [integral_const_mul, integral_sub (hY.hasGaussianLaw_eval (s + h)).integrable
    (hY.hasGaussianLaw_eval s).integrable, hmean, hmean, sub_self, mul_zero]

private lemma exists_bound_variance_slope (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) {s : ℝ} (hdiff : ∀ ω, DifferentiableAt ℝ (Y · ω) s) :
    ∃ C : ℝ, ∀ n, Var[fun ω ↦ (invSuccSeq n)⁻¹ * (Y (s + invSuccSeq n) ω - Y s ω); P] ≤ C := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let h := invSuccSeq
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (h n)⁻¹ * (Y (s + h n) ω - Y s ω)
  let W : Ω → ℝ := fun ω ↦ deriv (Y · ω) s
  have hW_meas : AEMeasurable W P := hY.aemeasurable_deriv hdiff
  have hZW : ∀ ω, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (W ω)) := fun ω ↦
    tendsto_slope_add (hdiff ω).hasDerivAt invSuccSeq_ne tendsto_invSuccSeq
  have hchar_tendsto : ∀ u : ℝ,
      Tendsto (fun n ↦ charFun (P.map (Z n)) u) atTop (𝓝 (charFun (P.map W) u)) := fun u ↦ by
    have hZ_char : ∀ n, charFun (P.map (Z n)) u =
        ∫ ω, Complex.exp ((u * Z n ω : ℝ) * Complex.I) ∂P := fun n ↦ by
      rw [charFun_apply_real, integral_map (hY.hasGaussianLaw_slope s (h n)).aemeasurable
        (by fun_prop)]; congr 1 with ω; simp [Z, mul_comm]
    have hW_char : charFun (P.map W) u = ∫ ω, Complex.exp ((u * W ω : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hW_meas (by fun_prop)]; congr 1 with ω; simp [mul_comm]
    simp_rw [hZ_char, hW_char]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable.comp_aemeasurable
        ((hY.hasGaussianLaw_slope s (h n)).aemeasurable.const_mul u))
      (integrable_const 1)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun ω ↦
        ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).comp
          (continuous_const.mul continuous_id)).continuousAt.tendsto.comp (hZW ω))
  have hnhds : ∀ᶠ u : ℝ in 𝓝 0, (1 / 2 : ℝ) < ‖charFun (P.map W) u‖ := by
    have htend : Tendsto (fun u ↦ ‖charFun (P.map W) u‖) (𝓝 0) (𝓝 1) := by
      simpa [charFun_zero] using
        ((continuous_charFun (μ := P.map W)).norm.continuousAt (x := (0 : ℝ))).tendsto
    exact htend (Ioi_mem_nhds (by norm_num))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hnhds
  let u₀ : ℝ := δ / 2
  have hu₀_pos : 0 < u₀ := half_pos hδ_pos
  have hu₀_norm : 1 / 2 < ‖charFun (P.map W) u₀‖ :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hu₀_pos]; exact half_lt_self hδ_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((hchar_tendsto u₀).norm.eventually (Ioi_mem_nhds hu₀_norm)).mono fun _ hn ↦ hn.le)
  have hbound_tail : ∀ n ≥ N, Var[Z n; P] ≤ 2 * Real.log 2 / u₀ ^ 2 := fun n hn ↦ by
    have hmap : P.map (Z n) = gaussianReal 0 Var[Z n; P].toNNReal := by
      simpa [Z, hY.integral_slope_eq_zero hmean s (h n)] using
        (hY.hasGaussianLaw_slope s (h n)).map_eq_gaussianReal
    have hcf : charFun (P.map (Z n)) u₀ = Complex.exp (-(Var[Z n; P] : ℂ) * (u₀ : ℂ) ^ 2 / 2) := by
      rw [hmap, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, Real.coe_toNNReal _ (variance_nonneg _ _)]; ring_nf
    have hnorm : ‖charFun (P.map (Z n)) u₀‖ = Real.exp (-Var[Z n; P] * u₀ ^ 2 / 2) := by
      rw [hcf, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_exp_ofReal]
    have hlog := Real.log_le_log (by norm_num) (hnorm ▸ hN n hn)
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    rw [le_div_iff₀ (sq_pos_of_ne_zero hu₀_pos.ne')]; linarith
  refine ⟨max (2 * Real.log 2 / u₀ ^ 2) ((Finset.range N).fold max 0 fun n ↦ Var[Z n; P]),
    fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact le_trans ((Finset.le_fold_max (b := 0) (f := fun n ↦ Var[Z n; P])
      (s := Finset.range N) (c := Var[Z n; P])).2
      (Or.inr ⟨n, Finset.mem_range.2 hn, le_rfl⟩)) (le_max_right _ _)
  · exact le_trans (hbound_tail n (le_of_not_gt hn)) (le_max_left _ _)

private lemma memLp_four_and_tendsto_L2_slope (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) {s : ℝ} (hdiff : ∀ ω, DifferentiableAt ℝ (Y · ω) s) :
    MemLp (fun ω ↦ deriv (Y · ω) s) 4 P ∧
      Tendsto (fun n ↦ ∫ ω, ((invSuccSeq n)⁻¹ *
        (Y (s + invSuccSeq n) ω - Y s ω) - deriv (Y · ω) s) ^ 2 ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let h := invSuccSeq
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (h n)⁻¹ * (Y (s + h n) ω - Y s ω)
  let W : Ω → ℝ := fun ω ↦ deriv (Y · ω) s
  have hW_meas : AEMeasurable W P := hY.aemeasurable_deriv hdiff
  obtain ⟨C, hC⟩ := hY.exists_bound_variance_slope hmean hdiff
  have hC_nonneg : 0 ≤ C := le_trans (variance_nonneg _ _) (hC 0)
  have hZ_int4 : ∀ n, Integrable (fun ω ↦ Z n ω ^ 4) P := fun n ↦ by
    have h4 := ((hY.hasGaussianLaw_slope s (h n)).memLp (p := 4) (by simp)).integrable_norm_pow
      (by norm_num)
    have hpt : (fun ω ↦ Z n ω ^ 4) = fun ω ↦ ‖Z n ω‖ ^ 4 := by
      ext ω; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    exact hpt ▸ h4
  have hZ_pow4 : ∀ n, ∫ ω, Z n ω ^ 4 ∂P ≤ 3 * C ^ 2 := fun n ↦ by
    have hg := hY.hasGaussianLaw_slope s (h n)
    have hmap : P.map (Z n) = gaussianReal 0 Var[Z n; P].toNNReal := by
      simpa [Z, hY.integral_slope_eq_zero hmean s (h n)] using hg.map_eq_gaussianReal
    have h4 : ∫ ω, Z n ω ^ 4 ∂P = 3 * Var[Z n; P] ^ 2 := by
      rw [show ∫ ω, Z n ω ^ 4 ∂P = ∫ x, (x - 0) ^ 4 ∂(P.map (Z n)) by
          rw [integral_map hg.aemeasurable (by fun_prop)]; simp [Z],
        hmap, TauCeti.Probability.integral_sub_pow_four_gaussianReal,
        Real.coe_toNNReal _ (variance_nonneg _ _)]
    rw [h4]; have hvar_nn := variance_nonneg (Z n) P; nlinarith [hC n]
  have hZ_lint4 : ∀ n,
      ∫⁻ ω, ENNReal.ofReal (Z n ω ^ 4) ∂P ≤ ENNReal.ofReal (3 * C ^ 2) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ_int4 n)
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hZ_pow4 n)
  have hZW : ∀ ω, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (W ω)) := fun ω ↦
    tendsto_slope_add (hdiff ω).hasDerivAt invSuccSeq_ne tendsto_invSuccSeq
  have hW_lint4 : ∫⁻ ω, ENNReal.ofReal (W ω ^ 4) ∂P ≤ ENNReal.ofReal (3 * C ^ 2) := by
    have hliminf : ∀ ω, ENNReal.ofReal (W ω ^ 4) ≤
        liminf (fun n ↦ ENNReal.ofReal (Z n ω ^ 4)) atTop := fun ω ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_pow 4).continuousAt.tendsto.comp (hZW ω))).liminf_eq.ge
    calc ∫⁻ ω, ENNReal.ofReal (W ω ^ 4) ∂P
        ≤ ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (Z n ω ^ 4)) atTop ∂P := lintegral_mono hliminf
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Z n ω ^ 4) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦
            ((hY.hasGaussianLaw_slope s (h n)).aemeasurable.pow_const 4).ennreal_ofReal
      _ ≤ ENNReal.ofReal (3 * C ^ 2) :=
          liminf_le_of_frequently_le ((Eventually.of_forall hZ_lint4).frequently)
  have heq_enorm : (fun ω ↦ ‖W ω‖ₑ ^ (4 : ℝ≥0∞).toReal) = fun ω ↦ ENNReal.ofReal (W ω ^ 4) := by
    ext ω
    rw [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  have hW_memLp4 : MemLp W 4 P := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hW_meas.aestronglyMeasurable, heq_enorm]
    exact lt_of_le_of_lt hW_lint4 ENNReal.ofReal_lt_top
  refine ⟨hW_memLp4, ?_⟩
  have hW_int4 : Integrable (fun ω ↦ W ω ^ 4) P := by
    refine ⟨(hW_meas.pow_const 4).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm,
      lintegral_congr fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]]
    exact lt_of_le_of_lt hW_lint4 ENNReal.ofReal_lt_top
  let D : ℕ → Ω → ℝ := fun n ω ↦ (Z n ω - W ω) ^ 2
  let K : ℝ := 8 * (3 * C ^ 2 + ∫ ω, W ω ^ 4 ∂P)
  have hK_nonneg : 0 ≤ K := by
    have : 0 ≤ ∫ ω, W ω ^ 4 ∂P := integral_nonneg fun _ ↦ by positivity
    positivity
  have hD_le : ∀ n ω, D n ω ^ 2 ≤ 8 * (Z n ω ^ 4 + W ω ^ 4) := fun n ω ↦ by
    have h1 : (Z n ω - W ω) ^ 2 ≤ 2 * (Z n ω ^ 2 + W ω ^ 2) := by
      nlinarith [sq_nonneg (Z n ω + W ω)]
    have h2 : (2 * (Z n ω ^ 2 + W ω ^ 2)) ^ 2 ≤ 8 * (Z n ω ^ 4 + W ω ^ 4) := by
      nlinarith [sq_nonneg (Z n ω ^ 2 - W ω ^ 2)]
    exact le_trans (pow_le_pow_left₀ (sq_nonneg _) h1 2) h2
  have hD2_int : ∀ n, Integrable (fun ω ↦ D n ω ^ 2) P := fun n ↦
    Integrable.mono' ((hZ_int4 n |>.add hW_int4).const_mul 8)
      ((((hY.hasGaussianLaw_slope s (h n)).aemeasurable.sub hW_meas).pow_const 2).pow_const
        2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD_le n ω)
  have hD_sq_bound : ∀ n, ∫ ω, D n ω ^ 2 ∂P ≤ K := fun n ↦ calc
    ∫ ω, D n ω ^ 2 ∂P ≤ ∫ ω, 8 * (Z n ω ^ 4 + W ω ^ 4) ∂P :=
      integral_mono (hD2_int n) ((hZ_int4 n |>.add hW_int4).const_mul 8) (hD_le n)
    _ = 8 * (∫ ω, Z n ω ^ 4 ∂P + ∫ ω, W ω ^ 4 ∂P) := by
      rw [integral_const_mul, integral_add (hZ_int4 n) hW_int4]
    _ ≤ K := by dsimp [K]; gcongr; exact hZ_pow4 n
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := 2 * max K 1 / ε
  have hR_pos : 0 < R := by positivity
  have htrunc_tendsto : Tendsto (fun n ↦ ∫ ω, min (D n ω) R ∂P) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ R)
      (fun n ↦ (((hY.hasGaussianLaw_slope s (h n)).aemeasurable.sub hW_meas).pow_const 2 |>.min
        aemeasurable_const).aestronglyMeasurable)
      (integrable_const R)
      (fun _ ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) hR_pos.le)]; exact min_le_right _ _)
      (Eventually.of_forall fun ω ↦ by
        have hD0 : Tendsto (fun n ↦ D n ω) atTop (𝓝 0) := by
          simpa [D] using ((hZW ω).sub_const (W ω)).pow 2
        simpa [min_eq_left hR_pos.le] using hD0.min (tendsto_const_nhds (x := R)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htrunc_tendsto (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hD_int : Integrable (D n) P := by
    have hsub := ((hY.hasGaussianLaw_slope s (h n)).memLp_two).sub
      (hW_memLp4.mono_exponent (by norm_num))
    simpa [D] using (memLp_two_iff_integrable_sq hsub.aestronglyMeasurable).1 hsub
  have htrunc_int : Integrable (fun ω ↦ min (D n ω) R) P :=
    Integrable.mono' (integrable_const R)
      (((hY.hasGaussianLaw_slope s (h n)).aemeasurable.sub hW_meas).pow_const 2 |>.min
        aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) hR_pos.le)]; exact min_le_right _ _)
  have hpt : ∀ ω, D n ω ≤ min (D n ω) R + D n ω ^ 2 / R := fun ω ↦ by
    by_cases hle : D n ω ≤ R
    · rw [min_eq_left hle]; linarith [div_nonneg (sq_nonneg (D n ω)) hR_pos.le]
    · have hgt : R < D n ω := lt_of_not_ge hle
      have hdiv : D n ω ≤ D n ω ^ 2 / R := by rw [le_div_iff₀ hR_pos]; nlinarith [sq_nonneg (D n ω)]
      linarith [min_eq_right hgt.le]
  have hle_int : ∫ ω, D n ω ∂P ≤ ∫ ω, min (D n ω) R ∂P + (∫ ω, D n ω ^ 2 ∂P) / R := calc
    ∫ ω, D n ω ∂P ≤ ∫ ω, (min (D n ω) R + D n ω ^ 2 / R) ∂P :=
      integral_mono hD_int (htrunc_int.add ((hD2_int n).div_const R)) hpt
    _ = ∫ ω, min (D n ω) R ∂P + (∫ ω, D n ω ^ 2 ∂P) / R := by
      rw [integral_add (f := fun ω ↦ min (D n ω) R) (g := fun ω ↦ D n ω ^ 2 / R) htrunc_int
        ((hD2_int n).div_const R), integral_div]
  have htrunc_lt : ∫ ω, min (D n ω) R ∂P < ε / 2 := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ le_min (sq_nonneg _) hR_pos.le)] at this
  have htail_le : (∫ ω, D n ω ^ 2 ∂P) / R ≤ ε / 2 := by
    have hm_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    calc (∫ ω, D n ω ^ 2 ∂P) / R ≤ max K 1 / R :=
          div_le_div_of_nonneg_right ((hD_sq_bound n).trans (le_max_left K 1)) hR_pos.le
      _ = ε / 2 := by simp only [R]; field_simp [hm_pos.ne', hε.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; linarith

private lemma tendsto_integral_mul_of_tendsto_L2 {Z : ℕ → Ω → ℝ} {W G : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P) (hG : MemLp G 2 P)
    (hL2 : Tendsto (fun n ↦ ∫ ω, (Z n ω - W ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, Z n ω * G ω ∂P) atTop (𝓝 (∫ ω, W ω * G ω ∂P)) := by
  have hWG : Integrable (fun ω ↦ W ω * G ω) P := hW.integrable_mul hG
  have hZG : ∀ n, Integrable (fun ω ↦ Z n ω * G ω) P := fun n ↦ (hZ n).integrable_mul hG
  have hG2 : Integrable (fun ω ↦ G ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).1 hG
  let MG := ∫ ω, G ω ^ 2 ∂P
  have hMG_nonneg : 0 ≤ MG := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (MG + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL2 (δ * ε) (mul_pos hδ_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub_int : Integrable (fun ω ↦ (Z n ω - W ω) ^ 2) P :=
    (memLp_two_iff_integrable_sq ((hZ n).sub hW).aestronglyMeasurable).1 ((hZ n).sub hW)
  have hdiff_int : Integrable (fun ω ↦ (Z n ω - W ω) * G ω) P := ((hZ n).sub hW).integrable_mul hG
  have hpt : ∀ ω, |(Z n ω - W ω) * G ω| ≤
      (2 * δ)⁻¹ * (Z n ω - W ω) ^ 2 + (δ / 2) * G ω ^ 2 := fun ω ↦ by
    have hsq : 0 ≤ (|Z n ω - W ω| / Real.sqrt δ - Real.sqrt δ * |G ω|) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
    have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.2 hδ_pos).ne'
    rw [abs_mul, show |Z n ω - W ω| * |G ω| =
      (|Z n ω - W ω| / Real.sqrt δ) * (Real.sqrt δ * |G ω|) by field_simp]
    have hle : (|Z n ω - W ω| / Real.sqrt δ) * (Real.sqrt δ * |G ω|) ≤
        ((|Z n ω - W ω| / Real.sqrt δ) ^ 2 + (Real.sqrt δ * |G ω|) ^ 2) / 2 := by nlinarith [hsq]
    refine hle.trans_eq ?_
    rw [div_pow, mul_pow, hsqrt, sq_abs, sq_abs]; field_simp
  have hbound : |∫ ω, Z n ω * G ω ∂P - ∫ ω, W ω * G ω ∂P| ≤
      (2 * δ)⁻¹ * ∫ ω, (Z n ω - W ω) ^ 2 ∂P + (δ / 2) * MG := by
    calc |∫ ω, Z n ω * G ω ∂P - ∫ ω, W ω * G ω ∂P|
        = |∫ ω, (Z n ω - W ω) * G ω ∂P| := by
          rw [← integral_sub (hZG n) hWG]; simp_rw [sub_mul]
      _ ≤ ∫ ω, |(Z n ω - W ω) * G ω| ∂P := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ (Z n ω - W ω) * G ω)
      _ ≤ ∫ ω, ((2 * δ)⁻¹ * (Z n ω - W ω) ^ 2 + (δ / 2) * G ω ^ 2) ∂P :=
          integral_mono hdiff_int.abs ((hsub_int.const_mul _).add (hG2.const_mul _)) hpt
      _ = (2 * δ)⁻¹ * ∫ ω, (Z n ω - W ω) ^ 2 ∂P + (δ / 2) * MG := by
          rw [integral_add (hsub_int.const_mul _) (hG2.const_mul _),
            integral_const_mul, integral_const_mul]
  have h1 : ∫ ω, (Z n ω - W ω) ^ 2 ∂P < δ * ε := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at this
  have hterm1 : (2 * δ)⁻¹ * ∫ ω, (Z n ω - W ω) ^ 2 ∂P < ε / 2 :=
    (mul_lt_mul_of_pos_left h1 (by positivity)).trans_eq (by field_simp [hδ_pos.ne'])
  have hterm2 : (δ / 2) * MG < ε / 2 := by
    have hMG1 : MG + 1 ≠ 0 := by positivity
    have : (δ / 2) * MG < (δ / 2) * (MG + 1) := by gcongr; linarith
    have heq : (δ / 2) * (MG + 1) = ε / 4 := by simp only [δ]; field_simp [hMG1]; ring
    linarith
  rw [Real.dist_eq]; linarith

private lemma tendsto_integral_sq_of_tendsto_L2 {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P)
    (hL2 : Tendsto (fun n ↦ ∫ ω, (Z n ω - W ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, Z n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, W ω ^ 2 ∂P)) := by
  have hsub_add : Tendsto (fun n ↦ ∫ ω, (Z n ω - W ω) * W ω ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ∫ ω, Z n ω * W ω ∂P - ∫ ω, W ω * W ω ∂P) atTop (𝓝 0) := by
      simpa using (tendsto_integral_mul_of_tendsto_L2 hZ hW hW hL2).sub_const (∫ ω, W ω * W ω ∂P)
    refine h1.congr fun n ↦ ?_
    rw [← integral_sub (f := fun ω ↦ Z n ω * W ω) (g := fun ω ↦ W ω * W ω)
      ((hZ n).integrable_mul hW) (hW.integrable_mul hW)]
    congr 1 with ω; ring
  have hW_sq : Integrable (fun ω ↦ W ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).1 hW
  have hsub_sq : ∀ n, Integrable (fun ω ↦ (Z n ω - W ω) ^ 2) P := fun n ↦
    (memLp_two_iff_integrable_sq ((hZ n).sub hW).aestronglyMeasurable).1 ((hZ n).sub hW)
  have hZW : ∀ n, Integrable (fun ω ↦ 2 * ((Z n ω - W ω) * W ω)) P := fun n ↦
    (((hZ n).sub hW).integrable_mul hW).const_mul 2
  have heq : ∀ n, ∫ ω, Z n ω ^ 2 ∂P =
      ∫ ω, (Z n ω - W ω) ^ 2 ∂P + 2 * ∫ ω, (Z n ω - W ω) * W ω ∂P + ∫ ω, W ω ^ 2 ∂P := fun n ↦ by
    have hpt : (fun ω ↦ Z n ω ^ 2) =
        fun ω ↦ ((Z n ω - W ω) ^ 2 + 2 * ((Z n ω - W ω) * W ω)) + W ω ^ 2 := by
      funext ω; ring
    rw [hpt, integral_add (f := fun ω ↦ (Z n ω - W ω) ^ 2 + 2 * ((Z n ω - W ω) * W ω))
      (g := fun ω ↦ W ω ^ 2) ((hsub_sq n).add (hZW n)) hW_sq,
      integral_add (f := fun ω ↦ (Z n ω - W ω) ^ 2) (g := fun ω ↦ 2 * ((Z n ω - W ω) * W ω))
        (hsub_sq n) (hZW n), integral_const_mul]
  simp_rw [heq]
  simpa using (hL2.add (hsub_add.const_mul 2)).add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ∫ ω, W ω ^ 2 ∂P) atTop (𝓝 _))

/-- The sample-path derivative `ω ↦ deriv (Y · ω) s` of a centered sample-path differentiable
Gaussian process has zero expectation. -/
theorem integral_deriv_eq_zero (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) {s : ℝ} (hdiff : ∀ ω, DifferentiableAt ℝ (Y · ω) s) :
    ∫ ω, deriv (Y · ω) s ∂P = 0 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  obtain ⟨hW4, hL2⟩ := hY.memLp_four_and_tendsto_L2_slope hmean hdiff
  have hZ2 : ∀ n, MemLp (fun ω ↦ (invSuccSeq n)⁻¹ * (Y (s + invSuccSeq n) ω - Y s ω)) 2 P :=
    fun n ↦ (hY.hasGaussianLaw_slope s (invSuccSeq n)).memLp_two
  have htend := tendsto_integral_mul_of_tendsto_L2 hZ2 (hW4.mono_exponent (by norm_num))
    (memLp_const (1 : ℝ)) hL2
  have hconst : ∀ n, ∫ ω, ((invSuccSeq n)⁻¹ *
      (Y (s + invSuccSeq n) ω - Y s ω)) * 1 ∂P = 0 := fun n ↦ by
    simpa using hY.integral_slope_eq_zero hmean s (invSuccSeq n)
  have htend0 : Tendsto (fun n ↦ ∫ ω, ((invSuccSeq n)⁻¹ *
      (Y (s + invSuccSeq n) ω - Y s ω)) * 1 ∂P) atTop (𝓝 0) := by
    simp only [hconst]; exact tendsto_const_nhds
  simpa using tendsto_nhds_unique htend htend0

/-- For a centered sample-path differentiable Gaussian process `Y`, any finite collection of
values `(Y (t i))` and derivatives `(deriv (Y ·) (s j))` is jointly Gaussian as an element of
`EuclideanSpace ℝ (Fin k ⊕ Fin m)`. -/
theorem hasGaussianLaw_eval_deriv_euclidean (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω))
    {k m : ℕ} (t : Fin k → ℝ) (s : Fin m → ℝ) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2
      (Sum.elim (fun i ↦ Y (t i) ω) (fun j ↦ deriv (Y · ω) (s j)))) P := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let h := invSuccSeq
  let Z : ℕ → Fin m → Ω → ℝ := fun n j ω ↦ (h n)⁻¹ * (Y (s j + h n) ω - Y (s j) ω)
  let W : Fin m → Ω → ℝ := fun j ω ↦ deriv (Y · ω) (s j)
  have hL2 : ∀ j, MemLp (W j) 2 P ∧
      Tendsto (fun n ↦ ∫ ω, (Z n j ω - W j ω) ^ 2 ∂P) atTop (𝓝 0) := fun j ↦ by
    have ⟨hW4, hl2⟩ := hY.memLp_four_and_tendsto_L2_slope hmean (fun ω ↦ hdiff ω (s j))
    exact ⟨hW4.mono_exponent (by norm_num), hl2⟩
  let X : Ω → EuclideanSpace ℝ (Fin k ⊕ Fin m) := fun ω ↦
    WithLp.toLp 2 (Sum.elim (fun i ↦ Y (t i) ω) (fun j ↦ W j ω))
  let Xn : ℕ → Ω → EuclideanSpace ℝ (Fin k ⊕ Fin m) := fun n ω ↦
    WithLp.toLp 2 (Sum.elim (fun i ↦ Y (t i) ω) (fun j ↦ Z n j ω))
  have hX_meas : AEMeasurable X P := by
    refine AEMeasurable.comp_aemeasurable (by fun_prop) ?_
    rw [aemeasurable_pi_iff]
    rintro (i | j)
    · exact hY.aemeasurable (t i)
    · exact hY.aemeasurable_deriv (fun ω ↦ hdiff ω (s j))
  have hXn_gauss : ∀ n, HasGaussianLaw (Xn n) P := fun n ↦ by
    let I : Finset ℝ :=
      Finset.univ.image t ∪ Finset.univ.image (fun j ↦ s j + h n) ∪ Finset.univ.image s
    let L0 : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k ⊕ Fin m) :=
      { toFun x := WithLp.toLp 2 (Sum.elim
          (fun i ↦ x ⟨t i, by simp [I]⟩)
          (fun j ↦ (h n)⁻¹ * (x ⟨s j + h n, by simp [I]⟩ - x ⟨s j, by simp [I]⟩)))
        map_add' x y := by ext (i | j) <;> simp [PiLp.add_apply]; ring
        map_smul' c x := by ext (i | j) <;> simp [PiLp.smul_apply]; ring }
    have hcomp : Xn n = L0.toContinuousLinearMap ∘ (fun ω ↦ I.restrict (Y · ω)) := by
      ext ω (i | j) <;> simp [Xn, L0, Z]
    rw [hcomp]; exact (hY.hasGaussianLaw I).map L0.toContinuousLinearMap
  rw [hasGaussianLaw_iff_charFun_map_eq hX_meas]
  intro u
  have h_pt : ∀ ω, Tendsto (fun n ↦ ⟪u, Xn n ω⟫) atTop (𝓝 ⟪u, X ω⟫) := fun ω ↦ by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial,
      Sum.elim_inl, Sum.elim_inr, Xn, X]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ ↦ ?_)
    exact (tendsto_slope_add (hdiff ω (s j)).hasDerivAt invSuccSeq_ne
      tendsto_invSuccSeq).mul_const _
  have hchar_tendsto :
      Tendsto (fun n ↦ charFun (P.map (Xn n)) u) atTop (𝓝 (charFun (P.map X) u)) := by
    have hXn_char : ∀ n, charFun (P.map (Xn n)) u =
        ∫ ω, Complex.exp ((⟪u, Xn n ω⟫ : ℝ) * Complex.I) ∂P := fun n ↦ by
      rw [charFun_apply, integral_map (hXn_gauss n).aemeasurable (by fun_prop)]
      simp [real_inner_comm]
    have hX_char : charFun (P.map X) u =
        ∫ ω, Complex.exp ((⟪u, X ω⟫ : ℝ) * Complex.I) ∂P := by
      rw [charFun_apply, integral_map hX_meas (by fun_prop)]; simp [real_inner_comm]
    simp_rw [hXn_char, hX_char]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable.comp_aemeasurable
        ((innerSL ℝ u).measurable.comp_aemeasurable (hXn_gauss n).aemeasurable))
      (integrable_const 1)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun ω ↦
        (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto.comp (h_pt ω))
  have h1 : ∀ n, MemLp (fun ω ↦ ⟪u, Xn n ω⟫) 2 P := fun n ↦
    (hXn_gauss n).memLp_two.continuousLinearMap_comp (innerSL ℝ u)
  have h2 : MemLp (fun ω ↦ ⟪u, X ω⟫) 2 P := by
    have hsum : (fun ω ↦ ⟪u, X ω⟫) = fun ω ↦
        ∑ i : Fin k, u (Sum.inl i) * Y (t i) ω + ∑ j : Fin m, u (Sum.inr j) * W j ω := by
      ext ω; simp [PiLp.inner_apply, Fintype.sum_sum_type, X, mul_comm]
    rw [hsum]
    exact (memLp_finsetSum _ fun i _ ↦ (hY.hasGaussianLaw_eval (t i)).memLp_two.const_mul _).add
      (memLp_finsetSum _ fun j _ ↦ (hL2 j).1.const_mul _)
  have hL2_inner : Tendsto (fun n ↦ ∫ ω, (⟪u, Xn n ω⟫ - ⟪u, X ω⟫) ^ 2 ∂P) atTop (𝓝 0) := by
    have hbound : ∀ n ω, (⟪u, Xn n ω⟫ - ⟪u, X ω⟫) ^ 2 ≤
        ‖u‖ ^ 2 * ∑ j : Fin m, (Z n j ω - W j ω) ^ 2 := fun n ω ↦ by
      rw [← inner_sub_right]
      have hsq : ⟪u, Xn n ω - X ω⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖Xn n ω - X ω‖ ^ 2 := by
        simpa [mul_pow, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u (Xn n ω - X ω)) 2
      have hnorm : ‖Xn n ω - X ω‖ ^ 2 = ∑ j : Fin m, (Z n j ω - W j ω) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Xn, X, Fintype.sum_sum_type, Real.norm_eq_abs]
      rwa [hnorm] at hsq
    have hterm_int : ∀ n j, Integrable (fun ω ↦ (Z n j ω - W j ω) ^ 2) P := fun n j ↦
      (memLp_two_iff_integrable_sq
        (((hY.hasGaussianLaw_slope (s j) (h n)).memLp_two).sub (hL2 j).1).aestronglyMeasurable).1
        (((hY.hasGaussianLaw_slope (s j) (h n)).memLp_two).sub (hL2 j).1)
    have hdiff_int : ∀ n, Integrable (fun ω ↦ (⟪u, Xn n ω⟫ - ⟪u, X ω⟫) ^ 2) P := fun n ↦
      (memLp_two_iff_integrable_sq ((h1 n).sub h2).aestronglyMeasurable).1 ((h1 n).sub h2)
    have hrhs_tendsto : Tendsto (fun n ↦ ‖u‖ ^ 2 * ∑ j : Fin m,
        ∫ ω, (Z n j ω - W j ω) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ (hL2 j).2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    calc ∫ ω, (⟪u, Xn n ω⟫ - ⟪u, X ω⟫) ^ 2 ∂P
        ≤ ∫ ω, ‖u‖ ^ 2 * ∑ j : Fin m, (Z n j ω - W j ω) ^ 2 ∂P :=
          integral_mono (hdiff_int n) ((integrable_finsetSum _ fun j _ ↦ hterm_int n j).const_mul _)
            (hbound n)
      _ = ‖u‖ ^ 2 * ∑ j : Fin m, ∫ ω, (Z n j ω - W j ω) ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hterm_int n j]
  have hmean_tendsto : Tendsto (fun n ↦ ∫ ω, ⟪u, Xn n ω⟫ ∂P) atTop (𝓝 (∫ ω, ⟪u, X ω⟫ ∂P)) := by
    simpa using tendsto_integral_mul_of_tendsto_L2 h1 h2 (memLp_const (1 : ℝ)) hL2_inner
  have hvar_tendsto : Tendsto (fun n ↦ Var[fun ω ↦ ⟪u, Xn n ω⟫; P]) atTop
      (𝓝 Var[fun ω ↦ ⟪u, X ω⟫; P]) := by
    simp_rw [fun n ↦ variance_eq_sub (h1 n), variance_eq_sub h2]
    exact (tendsto_integral_sq_of_tendsto_L2 h1 h2 hL2_inner).sub (hmean_tendsto.pow 2)
  have hrhs_tendsto : Tendsto (fun n ↦ Complex.exp ((P[fun ω ↦ ⟪u, Xn n ω⟫] : ℝ) * Complex.I -
      Var[fun ω ↦ ⟪u, Xn n ω⟫; P] / 2)) atTop
      (𝓝 (Complex.exp ((P[fun ω ↦ ⟪u, X ω⟫] : ℝ) * Complex.I -
        Var[fun ω ↦ ⟪u, X ω⟫; P] / 2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hmean_tendsto).mul_const _).sub
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar_tendsto).div_const _))
  exact tendsto_nhds_unique hchar_tendsto
    (hrhs_tendsto.congr fun n ↦ ((hXn_gauss n).charFun_map_eq u).symm)

/-- For a centered sample-path differentiable Gaussian process `Y`, any finite collection of
values `(Y (t i))` and derivatives `(deriv (Y ·) (s j))` is jointly Gaussian. -/
theorem hasGaussianLaw_eval_deriv (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω))
    {k m : ℕ} (t : Fin k → ℝ) (s : Fin m → ℝ) :
    HasGaussianLaw (fun ω ↦ (fun i ↦ Y (t i) ω, fun j ↦ deriv (Y · ω) (s j))) P := by
  let L : EuclideanSpace ℝ (Fin k ⊕ Fin m) →L[ℝ] (Fin k → ℝ) × (Fin m → ℝ) :=
    { toFun x := (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j))
      map_add' x y := by ext <;> simp [PiLp.add_apply]
      map_smul' c x := by ext <;> simp [PiLp.smul_apply] }
  exact (hY.hasGaussianLaw_eval_deriv_euclidean hmean hdiff t s).map_fun L

/-- Any single sample-path derivative `ω ↦ deriv (Y · ω) s` of a centered sample-path
differentiable Gaussian process is Gaussian. -/
theorem hasGaussianLaw_deriv (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω)) (s : ℝ) :
    HasGaussianLaw (fun ω ↦ deriv (Y · ω) s) P := by
  let L : ((Fin 0 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    { toFun x := x.2 0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (hY.hasGaussianLaw_eval_deriv hmean hdiff Fin.elim0 (fun _ ↦ s)).map_fun L

/-- Exact derivative-value covariance: `∫ ω, deriv (Y · ω) s * Y t ω ∂P = r₁₀ s t`. -/
theorem integral_deriv_mul_eq (hY : IsGaussianProcess Y P)
    (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0) {s t : ℝ}
    (hdiff : ∀ ω, DifferentiableAt ℝ (Y · ω) s)
    {r : ℝ → ℝ → ℝ} (hr : ∀ u, r u t = ∫ ω, Y u ω * Y t ω ∂P)
    {r10 : ℝ} (hr10 : HasDerivAt (fun u ↦ r u t) r10 s) :
    ∫ ω, deriv (Y · ω) s * Y t ω ∂P = r10 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let h := invSuccSeq
  obtain ⟨hW4, hL2⟩ := hY.memLp_four_and_tendsto_L2_slope hmean hdiff
  have hZ2 : ∀ n, MemLp (fun ω ↦ (h n)⁻¹ * (Y (s + h n) ω - Y s ω)) 2 P :=
    fun n ↦ (hY.hasGaussianLaw_slope s (h n)).memLp_two
  have hYt2 : MemLp (Y t) 2 P := (hY.hasGaussianLaw_eval t).memLp_two
  have htend1 := tendsto_integral_mul_of_tendsto_L2 hZ2 (hW4.mono_exponent (by norm_num)) hYt2 hL2
  have heq : ∀ n, ∫ ω, ((h n)⁻¹ * (Y (s + h n) ω - Y s ω)) * Y t ω ∂P =
      (h n)⁻¹ * (r (s + h n) t - r s t) := fun n ↦ by
    have hint1 := (hY.hasGaussianLaw_eval (s + h n)).memLp_two.integrable_mul hYt2
    have hint2 := (hY.hasGaussianLaw_eval s).memLp_two.integrable_mul hYt2
    have hpt : (fun ω ↦ ((h n)⁻¹ * (Y (s + h n) ω - Y s ω)) * Y t ω) =
        fun ω ↦ (h n)⁻¹ * (Y (s + h n) ω * Y t ω - Y s ω * Y t ω) := by ext ω; ring
    rw [hpt, integral_const_mul, integral_sub (f := fun ω ↦ Y (s + h n) ω * Y t ω)
      (g := fun ω ↦ Y s ω * Y t ω) hint1 hint2, hr (s + h n), hr s]
  exact tendsto_nhds_unique htend1
    ((tendsto_slope_add hr10 invSuccSeq_ne tendsto_invSuccSeq).congr fun n ↦ (heq n).symm)

/-- Exact value-derivative covariance: `∫ ω, Y s ω * deriv (Y · ω) t ∂P = r₀₁ s t`. -/
theorem integral_mul_deriv_eq (hY : IsGaussianProcess Y P)
    (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0) {s t : ℝ}
    (hdiff : ∀ ω, DifferentiableAt ℝ (Y · ω) t)
    {r : ℝ → ℝ → ℝ} (hr : ∀ v, r s v = ∫ ω, Y s ω * Y v ω ∂P)
    {r01 : ℝ} (hr01 : HasDerivAt (fun v ↦ r s v) r01 t) :
    ∫ ω, Y s ω * deriv (Y · ω) t ∂P = r01 := by
  have hr' : ∀ v, r s v = ∫ ω, Y v ω * Y s ω ∂P := fun v ↦ by rw [hr v]; congr 1 with ω; ring
  simpa [mul_comm] using hY.integral_deriv_mul_eq (r := fun v _ ↦ r s v) hmean hdiff hr' hr01

/-- Exact derivative-derivative covariance:
`∫ ω, deriv (Y · ω) s * deriv (Y · ω) t ∂P = r₁₁ s t`. -/
theorem integral_deriv_mul_deriv_eq (hY : IsGaussianProcess Y P)
    (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0) {s t : ℝ}
    (hdiff_s : ∀ ω, DifferentiableAt ℝ (Y · ω) s)
    (hdiff_t : ∀ ω, DifferentiableAt ℝ (Y · ω) t)
    {r r01 : ℝ → ℝ → ℝ} (hr : ∀ u v, r u v = ∫ ω, Y u ω * Y v ω ∂P)
    (hr01 : ∀ u, HasDerivAt (fun v ↦ r u v) (r01 u t) t)
    {r11 : ℝ} (hr11 : HasDerivAt (fun u ↦ r01 u t) r11 s) :
    ∫ ω, deriv (Y · ω) s * deriv (Y · ω) t ∂P = r11 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let h := invSuccSeq
  obtain ⟨hs4, hL2s⟩ := hY.memLp_four_and_tendsto_L2_slope hmean hdiff_s
  obtain ⟨ht4, _⟩ := hY.memLp_four_and_tendsto_L2_slope hmean hdiff_t
  have hZ2 : ∀ n, MemLp (fun ω ↦ (h n)⁻¹ * (Y (s + h n) ω - Y s ω)) 2 P :=
    fun n ↦ (hY.hasGaussianLaw_slope s (h n)).memLp_two
  have hWt2 : MemLp (fun ω ↦ deriv (Y · ω) t) 2 P := ht4.mono_exponent (by norm_num)
  have htend1 := tendsto_integral_mul_of_tendsto_L2 hZ2 (hs4.mono_exponent (by norm_num)) hWt2 hL2s
  have heq : ∀ n, ∫ ω, ((h n)⁻¹ * (Y (s + h n) ω - Y s ω)) * deriv (Y · ω) t ∂P =
      (h n)⁻¹ * (r01 (s + h n) t - r01 s t) := fun n ↦ by
    have hint1 := (hY.hasGaussianLaw_eval (s + h n)).memLp_two.integrable_mul hWt2
    have hint2 := (hY.hasGaussianLaw_eval s).memLp_two.integrable_mul hWt2
    have hpt : (fun ω ↦ ((h n)⁻¹ * (Y (s + h n) ω - Y s ω)) * deriv (Y · ω) t) =
        fun ω ↦ (h n)⁻¹ * (Y (s + h n) ω * deriv (Y · ω) t - Y s ω * deriv (Y · ω) t) := by
      ext ω; ring
    rw [hpt, integral_const_mul, integral_sub (f := fun ω ↦ Y (s + h n) ω * deriv (Y · ω) t)
      (g := fun ω ↦ Y s ω * deriv (Y · ω) t) hint1 hint2,
      hY.integral_mul_deriv_eq hmean hdiff_t (hr (s + h n)) (hr01 (s + h n)),
      hY.integral_mul_deriv_eq hmean hdiff_t (hr s) (hr01 s)]
  exact tendsto_nhds_unique htend1
    ((tendsto_slope_add hr11 invSuccSeq_ne tendsto_invSuccSeq).congr fun n ↦ (heq n).symm)

/-- Specialization of joint Gaussianity to `(Y s, deriv (Y ·) s)` in `ℝ × ℝ`. -/
theorem hasGaussianLaw_pair_deriv (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω)) (s : ℝ) :
    HasGaussianLaw (fun ω ↦ (Y s ω, deriv (Y · ω) s)) P := by
  let L : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ × ℝ :=
    { toFun x := (x.1 0, x.2 0)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact (hY.hasGaussianLaw_eval_deriv hmean hdiff (fun _ ↦ s) (fun _ ↦ s)).map_fun L

/-- Specialization of joint Gaussianity to `![Y s, deriv (Y ·) s]` in `Fin 2 → ℝ`. -/
theorem hasGaussianLaw_pair_deriv_pi (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω)) (s : ℝ) :
    HasGaussianLaw (fun ω ↦ ![Y s ω, deriv (Y · ω) s]) P := by
  let L : ℝ × ℝ →L[ℝ] Fin 2 → ℝ :=
    { toFun x := ![x.1, x.2]
      map_add' _ _ := by ext i; fin_cases i <;> rfl
      map_smul' _ _ := by ext i; fin_cases i <;> rfl }
  exact (hY.hasGaussianLaw_pair_deriv hmean hdiff s).map_fun L

/-- Specialization of joint Gaussianity to `(Y s, deriv (Y ·) s)` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGaussianLaw_pair_deriv_euclidean (hY : IsGaussianProcess Y P)
    (hmean : ∀ t, ∫ ω, Y t ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω)) (s : ℝ) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2 ![Y s ω, deriv (Y · ω) s]) P :=
  (hY.hasGaussianLaw_pair_deriv_pi hmean hdiff s).toLp_pi 2

/-- Specialization of joint Gaussianity to `(Y s, Y t, deriv (Y ·) s, deriv (Y ·) t)` in
`EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)`. -/
theorem hasGaussianLaw_quad_deriv_euclidean (hY : IsGaussianProcess Y P)
    (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω)) (s t : ℝ) :
    HasGaussianLaw (fun ω ↦ WithLp.toLp 2
      (Sum.elim ![Y s ω, Y t ω] ![deriv (Y · ω) s, deriv (Y · ω) t])) P := by
  refine (hY.hasGaussianLaw_eval_deriv_euclidean hmean hdiff ![s, t] ![s, t]).congr
    (Eventually.of_forall fun ω ↦ ?_)
  ext x; rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl

/-- Specialization of joint Gaussianity to `(Y s, Y t, deriv (Y ·) s, deriv (Y ·) t)` in
`(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
theorem hasGaussianLaw_quad_deriv (hY : IsGaussianProcess Y P)
    (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω)) (s t : ℝ) :
    HasGaussianLaw (fun ω ↦ (![Y s ω, Y t ω], ![deriv (Y · ω) s, deriv (Y · ω) t])) P := by
  refine (hY.hasGaussianLaw_eval_deriv hmean hdiff ![s, t] ![s, t]).congr
    (Eventually.of_forall fun ω ↦ Prod.ext ?_ ?_) <;>
  · ext i; fin_cases i <;> rfl

/-- Specialization of joint Gaussianity to `![Y s, Y t, deriv (Y ·) s, deriv (Y ·) t]` in
`Fin 4 → ℝ`. -/
theorem hasGaussianLaw_quad_deriv_pi (hY : IsGaussianProcess Y P)
    (hmean : ∀ u, ∫ ω, Y u ω ∂P = 0) (hdiff : ∀ ω, Differentiable ℝ (Y · ω)) (s t : ℝ) :
    HasGaussianLaw (fun ω ↦ ![Y s ω, Y t ω, deriv (Y · ω) s, deriv (Y · ω) t]) P := by
  let L : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] Fin 4 → ℝ :=
    { toFun x := ![x.1 0, x.1 1, x.2 0, x.2 1]
      map_add' _ _ := by ext i; fin_cases i <;> rfl
      map_smul' _ _ := by ext i; fin_cases i <;> rfl }
  exact (hY.hasGaussianLaw_quad_deriv hmean hdiff s t).map_fun L

end ProbabilityTheory.IsGaussianProcess

/-! ### Bulinskaya's Lemma in 1D -/

namespace ProbabilityTheory

/-- Any `EuclideanSpace ℝ ι`-valued random vector with `HasGaussianLaw X P` has law
`multivariateGaussian (∫ ω, X ω ∂P) (TauCeti.covMatrix (P.map X))`. -/
theorem hasLaw_multivariateGaussian_of_hasGaussianLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasGaussianLaw X P) :
    HasLaw X (multivariateGaussian (∫ ω, X ω ∂P) (TauCeti.covMatrix (P.map X))) P := by
  refine ⟨hX.aemeasurable, ?_⟩
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hS := TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    exact integral_map hX.aemeasurable aestronglyMeasurable_id
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix (P.map X) IsGaussian.memLp_two_id x y,
      covarianceBilin_multivariateGaussian hS]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, dotProduct_comm]

private lemma multivariateGaussianPDFReal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m S x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hquad : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    have hpos := hS.inv.posSemidef
    rw [← Matrix.isPositive_toEuclideanLin_iff] at hpos
    simpa [real_inner_comm] using hpos.inner_nonneg_right (x - m)
  have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hc : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have hdet : 0 < S.det := hS.det_pos; positivity
  simpa using mul_le_mul_of_nonneg_left hexp hc

private lemma measurableSet_fin2_box (r₀ r₁ : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ r₀ ∧ |x 1| ≤ r₁} :=
  (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs.measurable
    measurable_const).inter
    (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs.measurable
      measurable_const)

private lemma volume_fin2_box (r₀ r₁ : ℝ) (hr₀ : 0 ≤ r₀) :
    volume {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ r₀ ∧ |x 1| ≤ r₁} =
      ENNReal.ofReal (4 * r₀ * r₁) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ r₀ ∧ |x 1| ≤ r₁}
  have hpre_pi : (WithLp.toLp 2) ⁻¹' B = Set.pi Set.univ fun i : Fin 2 ↦
      if i = 0 then Set.Icc (-r₀) r₀ else Set.Icc (-r₁) r₁ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
      Fin.forall_fin_two, Fin.isValue, ↓reduceIte, abs_le, B, Set.mem_Icc]; simp
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).map_eq,
    Measure.map_apply (by fun_prop) (measurableSet_fin2_box r₀ r₁), hpre_pi,
    volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte, h01, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring

/-- Box probability bound for a nondegenerate bivariate Gaussian random vector in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem measure_abs_le_of_hasGaussianLaw_fin2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 2)} (hX : HasGaussianLaw X P)
    (hdet : 0 < (TauCeti.covMatrix (P.map X)).det) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (r₁ : ℝ) :
    P {ω | |X ω 0| ≤ r₀ ∧ |X ω 1| ≤ r₁} ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (TauCeti.covMatrix (P.map X)).det ^ (-(1 : ℝ) / 2) *
        (4 * r₀ * r₁)) := by
  let S := TauCeti.covMatrix (P.map X)
  let m := ∫ ω, X ω ∂P
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hS_pd : S.PosDef :=
    (TauCeti.posSemidef_covMatrix (P.map X) IsGaussian.memLp_two_id).posDef_iff_det_ne_zero.mpr
      hdet.ne'
  have hlaw := hasLaw_multivariateGaussian_of_hasGaussianLaw hX
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ r₀ ∧ |x 1| ≤ r₁}
  have hB_meas := measurableSet_fin2_box r₀ r₁
  let M : ℝ := (2 * Real.pi)⁻¹ * S.det ^ (-(1 : ℝ) / 2)
  have hM_nonneg : 0 ≤ M := by positivity
  have hpdf_le :
      ∀ x, TauCeti.Probability.multivariateGaussianPDF m S x ≤ ENNReal.ofReal M := fun x ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [M, Fintype.card_fin, Real.rpow_neg_one] using multivariateGaussianPDFReal_le m hS_pd x)
  calc P {ω | |X ω 0| ≤ r₀ ∧ |X ω 1| ≤ r₁} ≤ P.map X B := Measure.le_map_apply hX.aemeasurable B
    _ = (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF m S)) B := by
        rw [hlaw.map_eq, TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd m]
    _ = ∫⁻ x in B, TauCeti.Probability.multivariateGaussianPDF m S x := withDensity_apply _ hB_meas
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal M := setLIntegral_mono' hB_meas fun x _ ↦ hpdf_le x
    _ = ENNReal.ofReal M * volume B := setLIntegral_const B (ENNReal.ofReal M)
    _ = ENNReal.ofReal (M * (4 * r₀ * r₁)) := by
        rw [volume_fin2_box r₀ r₁ hr₀, ← ENNReal.ofReal_mul hM_nonneg]

/-- **Countable-grid non-vanishing**: if `D : Set ℝ` is countable and each `Y t` (`t ∈ D`) is a
nondegenerate Gaussian (`0 < Var[Y t; P]`), then almost surely `Y t ω ≠ 0` for all `t ∈ D`. -/
theorem ae_ne_zero_countable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {D : Set ℝ} (hD : D.Countable)
    (hgauss : ∀ t ∈ D, HasGaussianLaw (Y t) P) (hvar : ∀ t ∈ D, 0 < Var[Y t; P]) :
    ∀ᵐ ω ∂P, ∀ t ∈ D, Y t ω ≠ 0 := by
  rw [ae_ball_iff hD]; intro t ht
  have hv : Var[Y t; P].toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le_of_gt (hvar t ht)
  have hmap0 : (P.map (Y t)) {0} = 0 := by
    rw [(hgauss t ht).map_eq_gaussianReal, gaussianReal_of_var_ne_zero _ hv,
      withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_eq_zero.2 (by simp),
      lintegral_zero_measure]
  have hnull : P {ω | Y t ω = 0} = 0 :=
    le_antisymm ((Measure.le_map_apply (hgauss t ht).aemeasurable {0}).trans_eq hmap0) bot_le
  exact ae_iff.2 (by simpa [ne_eq, not_not] using hnull)

/-- **Bulinskaya's Lemma in 1D**: if `Y` has `C²` sample paths on `[a, b]` (`a ≤ b`) and
`(Y t, deriv (Y ·) t)` is jointly Gaussian along `[a, b]` with determinant uniformly bounded below
by `c > 0`, then almost surely `Y` has no double zeros on `[a, b]`. -/
theorem ae_no_double_zero_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a b : ℝ} (hab : a ≤ b) {Y : ℝ → Ω → ℝ}
    (hdiff : ∀ ω, ContDiffOn ℝ 2 (Y · ω) (Set.Icc a b))
    (hgauss : ∀ t ∈ Set.Icc a b, HasGaussianLaw (fun ω ↦ ![Y t ω, deriv (Y · ω) t]) P)
    (hdet : ∃ c > 0, ∀ t ∈ Set.Icc a b,
      c ≤ (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 ![Y t ω, deriv (Y · ω) t])).det) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc a b, Y t ω = 0 → deriv (Y · ω) t ≠ 0 := by
  obtain ⟨c, hc_pos, hc⟩ := hdet
  have hpoint : ∀ t ∈ Set.Icc a b, P {ω | Y t ω = 0 ∧ deriv (Y · ω) t = 0} = 0 := fun t ht ↦ by
    have hbox := measure_abs_le_of_hasGaussianLaw_fin2 ((hgauss t ht).toLp_pi 2)
      (lt_of_lt_of_le hc_pos (hc t ht)) le_rfl 0
    simp only [mul_zero, ENNReal.ofReal_zero] at hbox
    exact le_antisymm ((measure_mono fun ω hω ↦ by simpa [Set.mem_ofPred_eq] using hω).trans hbox)
      bot_le
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ae_iff.2 (measure_mono_null (fun ω hω ↦ ?_) (hpoint a (Set.left_mem_Icc.2 le_rfl)))
    push Not at hω; obtain ⟨t, ht, h0, h1⟩ := hω
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht; exact ht ▸ ⟨h0, h1⟩
  have ha_null := hpoint a (Set.left_mem_Icc.2 hab)
  have hb_null := hpoint b (Set.right_mem_Icc.2 hab)
  let E_ioo : Set Ω := {ω | ∃ t ∈ Set.Ioo a b, Y t ω = 0 ∧ deriv (Y · ω) t = 0}
  have hE_ioo_null : P E_ioo = 0 := by
    have hunique : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab_lt
    let E_K : ℕ → Set Ω := fun K ↦
      {ω | (∀ u ∈ Set.Icc a b, |iteratedDerivWithin 2 (Y · ω) (Set.Icc a b) u| ≤ K) ∧
        ∃ t ∈ Set.Ioo a b, Y t ω = 0 ∧ deriv (Y · ω) t = 0}
    have hcover : E_ioo ⊆ ⋃ K : ℕ, E_K K := fun ω hω ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hdiff ω).continuousOn_iteratedDerivWithin (m := 2) le_rfl hunique)
      obtain ⟨K, hK⟩ := exists_nat_ge M
      exact Set.mem_iUnion.2 ⟨K, fun u hu ↦ by
        simpa [Real.norm_eq_abs] using (hM u hu).trans hK, hω⟩
    refine measure_mono_null hcover (measure_iUnion_null fun K ↦ ?_)
    have hEK_n : ∀ n : ℕ, 1 ≤ n →
        P (E_K K) ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * c ^ (-(1 : ℝ) / 2) *
          (4 * (K : ℝ) ^ 2 * (b - a) ^ 3 / (n : ℝ) ^ 2)) := fun n hn ↦ by
      let δ : ℝ := (b - a) / n
      have hδ_pos : 0 < δ := div_pos (sub_pos.2 hab_lt) (by positivity)
      let t_mid : Fin n → ℝ := fun j ↦ a + ((j : ℝ) + 1 / 2) * δ
      have hnδ : (n : ℝ) * δ = b - a := by
        simp only [δ]; field_simp [(by positivity : (n : ℝ) ≠ 0)]
      have ht_mid_ioo : ∀ j : Fin n, t_mid j ∈ Set.Ioo a b := fun j ↦ by
        have hj_le : (j : ℝ) + 1 / 2 < n := by
          have : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
          linarith
        have hmul := mul_lt_mul_of_pos_right hj_le hδ_pos
        exact ⟨by dsimp [t_mid]; nlinarith, by dsimp [t_mid]; linarith⟩
      let B : Fin n → Set Ω := fun j ↦
        {ω | |Y (t_mid j) ω| ≤ (K : ℝ) * δ ^ 2 ∧ |deriv (Y · ω) (t_mid j)| ≤ (K : ℝ) * δ}
      have hEK_sub : E_K K ⊆ ⋃ j : Fin n, B j := by
        intro ω ⟨hK_bound, t, ht_ioo, ht0, ht1⟩
        let j_nat := min (n - 1) (Nat.floor ((t - a) / δ))
        let j : Fin n := ⟨j_nat, by omega⟩
        have hdist : |t_mid j - t| ≤ δ := by
          have hnonneg : 0 ≤ (t - a) / δ := div_nonneg (sub_nonneg.2 ht_ioo.1.le) hδ_pos.le
          have hlt_n : (t - a) / δ < n := by rw [div_lt_iff₀ hδ_pos]; linarith [ht_ioo.2, hnδ]
          have hj_eq : j_nat = Nat.floor ((t - a) / δ) :=
            min_eq_right (by have := (Nat.floor_lt hnonneg).2 hlt_n; omega)
          have h1 : (j_nat : ℝ) * δ ≤ t - a :=
            (le_div_iff₀ hδ_pos).1 (by rw [hj_eq]; exact Nat.floor_le hnonneg)
          have h2 : t - a < ((j_nat : ℝ) + 1) * δ :=
            (div_lt_iff₀ hδ_pos).1 (by rw [hj_eq]; exact Nat.lt_floor_add_one _)
          rw [abs_le]; dsimp [t_mid, j]; constructor <;> nlinarith
        have hIcc_mem : Set.Icc (min t (t_mid j)) (max t (t_mid j)) ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (le_min ht_ioo.1.le (ht_mid_ioo j).1.le)
            (max_le ht_ioo.2.le (ht_mid_ioo j).2.le)
        have hd_within : ∀ u ∈ Set.Icc a b,
            HasDerivWithinAt (Y · ω) (derivWithin (Y · ω) (Set.Icc a b) u) (Set.Icc a b) u :=
          fun u hu ↦ ((hdiff ω).differentiableOn (by norm_num) u hu).hasDerivWithinAt
        have hd2_within : ∀ u ∈ Set.Icc a b,
            HasDerivWithinAt (derivWithin (Y · ω) (Set.Icc a b))
              (iteratedDerivWithin 2 (Y · ω) (Set.Icc a b) u) (Set.Icc a b) u := fun u hu ↦ by
          have hcd1 : ContDiffOn ℝ 1 (iteratedDerivWithin 1 (Y · ω) (Set.Icc a b))
              (Set.Icc a b) := by
            simpa [iteratedDerivWithin_one] using (hdiff ω).derivWithin hunique (by norm_num)
          rw [iteratedDerivWithin_succ]
          simpa [iteratedDerivWithin_one] using
            (hcd1.differentiableOn (by norm_num) u hu).hasDerivWithinAt
        have hconv : Convex ℝ (Set.Icc (min t (t_mid j)) (max t (t_mid j))) := convex_Icc _ _
        have hmvt_d : ∀ u ∈ Set.Icc (min t (t_mid j)) (max t (t_mid j)),
            |derivWithin (Y · ω) (Set.Icc a b) u| ≤ (K : ℝ) * δ := fun u hu ↦ by
          have h_le := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun x hx ↦ (hd2_within x (hIcc_mem hx)).mono hIcc_mem)
            (fun x hx ↦ by simpa [Real.norm_eq_abs] using hK_bound x (hIcc_mem hx))
            ⟨min_le_left _ _, le_max_left _ _⟩ hu
          have hdt : derivWithin (Y · ω) (Set.Icc a b) t = 0 := by
            rw [derivWithin_of_mem_nhds
              (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_ioo) Set.Ioo_subset_Icc_self), ht1]
          have hut : |u - t| ≤ δ := by
            rw [abs_le] at hdist ⊢
            rcases le_total t (t_mid j) with hle | hle
            · rw [min_eq_left hle] at hu; rw [max_eq_right hle] at hu
              constructor <;> linarith [hu.1, hu.2]
            · rw [min_eq_right hle] at hu; rw [max_eq_left hle] at hu
              constructor <;> linarith [hu.1, hu.2]
          have hnorm_u : |derivWithin (Y · ω) (Set.Icc a b) u| ≤ (K : ℝ) * |u - t| := by
            simpa [hdt, Real.norm_eq_abs] using h_le
          exact le_trans hnorm_u (mul_le_mul_of_nonneg_left hut (Nat.cast_nonneg K))
        have hd_tj : |deriv (Y · ω) (t_mid j)| ≤ (K : ℝ) * δ := by
          rw [← derivWithin_of_mem_nhds
            (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (ht_mid_ioo j)) Set.Ioo_subset_Icc_self)]
          exact hmvt_d (t_mid j) ⟨min_le_right _ _, le_max_right _ _⟩
        have hmvt_f : |Y (t_mid j) ω| ≤ (K : ℝ) * δ ^ 2 := by
          have h_le := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun x hx ↦ (hd_within x (hIcc_mem hx)).mono hIcc_mem)
            (fun x hx ↦ by simpa [Real.norm_eq_abs] using hmvt_d x hx)
            ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
          have hle1 : |Y (t_mid j) ω| ≤ (K : ℝ) * δ * |t_mid j - t| := by
            simpa [ht0, Real.norm_eq_abs] using h_le
          exact hle1.trans ((mul_le_mul_of_nonneg_left hdist
            (mul_nonneg (Nat.cast_nonneg K) hδ_pos.le)).trans_eq (by ring))
        exact Set.mem_iUnion.2 ⟨j, hmvt_f, hd_tj⟩
      have hB_le : ∀ j : Fin n, P (B j) ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ *
          c ^ (-(1 : ℝ) / 2) * (4 * ((K : ℝ) * δ ^ 2) * ((K : ℝ) * δ))) := fun j ↦ by
        let X : Ω → EuclideanSpace ℝ (Fin 2) :=
          fun ω ↦ WithLp.toLp 2 ![Y (t_mid j) ω, deriv (Y · ω) (t_mid j)]
        have hc_j : c ≤ (TauCeti.covMatrix (P.map X)).det :=
          hc (t_mid j) (Set.Ioo_subset_Icc_self (ht_mid_ioo j))
        have hbox := measure_abs_le_of_hasGaussianLaw_fin2
          ((hgauss (t_mid j) (Set.Ioo_subset_Icc_self (ht_mid_ioo j))).toLp_pi 2)
          (lt_of_lt_of_le hc_pos hc_j) (mul_nonneg (Nat.cast_nonneg K) (sq_nonneg δ))
          ((K : ℝ) * δ)
        have hdet_rpow : (TauCeti.covMatrix (P.map X)).det ^ (-(1 : ℝ) / 2) ≤
            c ^ (-(1 : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos hc_pos hc_j (by norm_num)
        refine hbox.trans (ENNReal.ofReal_le_ofReal ?_)
        have h4_nonneg : 0 ≤ 4 * ((K : ℝ) * δ ^ 2) * ((K : ℝ) * δ) := by positivity
        gcongr
      calc P (E_K K) ≤ P (⋃ j : Fin n, B j) := measure_mono hEK_sub
        _ ≤ ∑ j : Fin n, P (B j) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _j : Fin n, ENNReal.ofReal ((2 * Real.pi)⁻¹ * c ^ (-(1 : ℝ) / 2) *
            (4 * ((K : ℝ) * δ ^ 2) * ((K : ℝ) * δ))) := Finset.sum_le_sum fun j _ ↦ hB_le j
        _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * c ^ (-(1 : ℝ) / 2) *
            (4 * (K : ℝ) ^ 2 * (b - a) ^ 3 / (n : ℝ) ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1; simp only [δ]; field_simp [(by positivity : (n : ℝ) ≠ 0)]
    have htend0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * c ^ (-(1 : ℝ) / 2) *
        (4 * (K : ℝ) ^ 2 * (b - a) ^ 3 / (n : ℝ) ^ 2))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ (2 * Real.pi)⁻¹ * c ^ (-(1 : ℝ) / 2) *
          (4 * (K : ℝ) ^ 2 * (b - a) ^ 3 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
        simpa using ((tendsto_const_nhds (x := 4 * (K : ℝ) ^ 2 * (b - a) ^ 3)).div_atTop
          hinv).const_mul ((2 * Real.pi)⁻¹ * c ^ (-(1 : ℝ) / 2))
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend0
      (eventually_atTop.2 ⟨1, hEK_n⟩)) bot_le
  rw [ae_iff]
  have hsub : {ω | ¬ ∀ t ∈ Set.Icc a b, Y t ω = 0 → deriv (Y · ω) t ≠ 0} ⊆
      {ω | Y a ω = 0 ∧ deriv (Y · ω) a = 0} ∪
        {ω | Y b ω = 0 ∧ deriv (Y · ω) b = 0} ∪ E_ioo := by
    intro ω hω; push Not at hω; obtain ⟨t, ht_icc, h0, h1⟩ := hω
    rcases ht_icc.1.eq_or_lt with rfl | hlt1
    · exact Or.inl (Or.inl ⟨h0, h1⟩)
    rcases ht_icc.2.eq_or_lt with rfl | hlt2
    · exact Or.inl (Or.inr ⟨h0, h1⟩)
    exact Or.inr ⟨t, ⟨hlt1, hlt2⟩, h0, h1⟩
  exact measure_mono_null hsub (by simp [measure_union_null, ha_null, hb_null, hE_ioo_null])

end ProbabilityTheory

/-! ### Zero-Set Finiteness and Dyadic Sign Changes -/

namespace Real

/-- The `k`-th dyadic grid point at level `p` on `[a, b]`: `a + (b - a) * k / 2 ^ p`. -/
noncomputable def dyadicGridPoint (a b : ℝ) (p k : ℕ) : ℝ := a + (b - a) * (k : ℝ) / (2 ^ p : ℝ)

/-- Unfolding equation for `dyadicGridPoint`. -/
theorem dyadicGridPoint_def (a b : ℝ) (p k : ℕ) :
    dyadicGridPoint a b p k = a + (b - a) * (k : ℝ) / (2 ^ p : ℝ) := rfl

/-- Left endpoint of the dyadic grid at level `p` is `a`. -/
@[simp, grind =]
theorem dyadicGridPoint_zero (a b : ℝ) (p : ℕ) : dyadicGridPoint a b p 0 = a := by
  simp [dyadicGridPoint]

/-- Right endpoint of the dyadic grid at level `p` (`k = 2 ^ p`) is `b`. -/
@[simp, grind =]
theorem dyadicGridPoint_pow_two (a b : ℝ) (p : ℕ) : dyadicGridPoint a b p (2 ^ p) = b := by
  have h2 : (2 ^ p : ℝ) ≠ 0 := by positivity
  simp [dyadicGridPoint, h2]

/-- Even-indexed grid points at level `p + 1` coincide with level-`p` grid points. -/
theorem dyadicGridPoint_succ_two_mul (a b : ℝ) (p k : ℕ) :
    dyadicGridPoint a b (p + 1) (2 * k) = dyadicGridPoint a b p k := by
  simp only [dyadicGridPoint, Nat.cast_mul, Nat.cast_ofNat, pow_succ]; ring

/-- Mesh spacing between adjacent dyadic grid points at level `p` is `(b - a) / 2 ^ p`. -/
theorem dyadicGridPoint_sub (a b : ℝ) (p k : ℕ) :
    dyadicGridPoint a b p (k + 1) - dyadicGridPoint a b p k = (b - a) / (2 ^ p : ℝ) := by
  simp only [dyadicGridPoint, Nat.cast_add, Nat.cast_one]; ring

/-- Every dyadic grid point with `k ≤ 2 ^ p` on `a ≤ b` belongs to `[a, b]`. -/
theorem dyadicGridPoint_mem_Icc {a b : ℝ} (hab : a ≤ b) (p : ℕ) {k : ℕ} (hk : k ≤ 2 ^ p) :
    dyadicGridPoint a b p k ∈ Set.Icc a b := by
  have hk_real : (k : ℝ) ≤ (2 ^ p : ℝ) := by exact_mod_cast hk
  have h2 : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  exact ⟨by rw [dyadicGridPoint]; linarith [div_nonneg (mul_nonneg hba (Nat.cast_nonneg k)) h2.le],
    by rw [dyadicGridPoint]; linarith [(div_le_iff₀ h2).2 (mul_le_mul_of_nonneg_left hk_real hba)]⟩

/-- For `a < b`, `k ↦ dyadicGridPoint a b p k` is strictly increasing. -/
theorem dyadicGridPoint_strictMono {a b : ℝ} (hab : a < b) (p : ℕ) :
    StrictMono (dyadicGridPoint a b p) := fun j k hjk ↦ by
  simp only [dyadicGridPoint]; have := sub_pos.2 hab; have : (0 : ℝ) < 2 ^ p := by positivity
  gcongr

private lemma sum_range_two_mul (n : ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range (2 * n), g k = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

/-- Number of strict sign changes of `f` across adjacent dyadic grid intervals at level `p` on
`[a, b]`. -/
noncomputable def dyadicSignChanges (a b : ℝ) (p : ℕ) (f : ℝ → ℝ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ p),
    if f (dyadicGridPoint a b p k) * f (dyadicGridPoint a b p (k + 1)) < 0 then 1 else 0

/-- Unfolding equation for `dyadicSignChanges`. -/
theorem dyadicSignChanges_def (a b : ℝ) (p : ℕ) (f : ℝ → ℝ) :
    dyadicSignChanges a b p f = ∑ k ∈ Finset.range (2 ^ p),
      if f (dyadicGridPoint a b p k) * f (dyadicGridPoint a b p (k + 1)) < 0 then 1 else 0 := rfl

/-- At level `0`, `dyadicSignChanges` tests whether `f a * f b < 0`. -/
@[simp, grind =]
theorem dyadicSignChanges_zero (a b : ℝ) (f : ℝ → ℝ) :
    dyadicSignChanges a b 0 f = if f a * f b < 0 then 1 else 0 := by
  simp only [dyadicSignChanges, pow_zero, Finset.range_one, Finset.sum_singleton,
    dyadicGridPoint_zero]
  rw [show (0 : ℕ) + 1 = 2 ^ 0 from rfl, dyadicGridPoint_pow_two]

/-- If `f` has no zeros at level-`(p + 1)` dyadic grid points, then `dyadicSignChanges` does not
decrease from level `p` to level `p + 1`. -/
theorem dyadicSignChanges_mono_step (a b : ℝ) (p : ℕ) (f : ℝ → ℝ)
    (hgrid : ∀ k, k ≤ 2 ^ (p + 1) → f (dyadicGridPoint a b (p + 1) k) ≠ 0) :
    dyadicSignChanges a b p f ≤ dyadicSignChanges a b (p + 1) f := by
  rw [dyadicSignChanges, dyadicSignChanges, pow_succ', sum_range_two_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_lt : k < 2 ^ p := Finset.mem_range.1 hk
  have hmid : f (dyadicGridPoint a b (p + 1) (2 * k + 1)) ≠ 0 := hgrid _ (by omega)
  rw [← dyadicGridPoint_succ_two_mul a b p k, show 2 * k + 1 + 1 = 2 * (k + 1) from by omega,
    dyadicGridPoint_succ_two_mul a b p (k + 1)]
  set x₀ := f (dyadicGridPoint a b (p + 1) (2 * k))
  set x₁ := f (dyadicGridPoint a b (p + 1) (2 * k + 1))
  set x₂ := f (dyadicGridPoint a b p (k + 1))
  by_cases h02 : x₀ * x₂ < 0
  · simp only [h02, ↓reduceIte]
    by_cases h01 : x₀ * x₁ < 0
    · simp only [h01, ↓reduceIte]; omega
    · have h12 : x₁ * x₂ < 0 := by
        have hprod : (x₀ * x₁) * (x₁ * x₂) < 0 := by
          rw [show (x₀ * x₁) * (x₁ * x₂) = x₁ ^ 2 * (x₀ * x₂) by ring]
          exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hmid) h02
        by_contra h12'
        exact not_le_of_gt hprod (mul_nonneg (le_of_not_gt h01) (le_of_not_gt h12'))
      simp only [h12, ↓reduceIte]; omega
  · simp only [h02, ↓reduceIte, Nat.zero_le]

/-- Monotonicity of `dyadicSignChanges` along `p ↦ p + 1` when no dyadic grid point is a zero. -/
theorem dyadicSignChanges_mono (a b : ℝ) (p : ℕ) (f : ℝ → ℝ)
    (hgrid : ∀ q k, k ≤ 2 ^ q → f (dyadicGridPoint a b q k) ≠ 0) :
    dyadicSignChanges a b p f ≤ dyadicSignChanges a b (p + 1) f :=
  dyadicSignChanges_mono_step a b p f fun k hk ↦ hgrid (p + 1) k hk

/-- Every sign-change subinterval of a continuous function on `[a, b]` (`a < b`) contains a
distinct zero in `(a, b)`, so `dyadicSignChanges` is bounded above by the `ℕ∞`-valued
cardinality `encard` of the zero set without requiring finiteness. -/
theorem dyadicSignChanges_le_encard {a b : ℝ} (hab : a < b) (p : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (dyadicSignChanges a b p f : ℕ∞) ≤ {t ∈ Set.Icc a b | f t = 0}.encard := by
  classical
  let S : Finset ℕ := (Finset.range (2 ^ p)).filter fun k ↦
    f (dyadicGridPoint a b p k) * f (dyadicGridPoint a b p (k + 1)) < 0
  have hcard : dyadicSignChanges a b p f = S.card := by rw [dyadicSignChanges, Finset.card_filter]
  rw [hcard]
  have hsub_icc : ∀ k ∈ S,
      Set.Icc (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1)) ⊆ Set.Icc a b := fun k hk ↦
    have hk_lt := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    Set.Icc_subset_Icc (dyadicGridPoint_mem_Icc hab.le p (by omega)).1
      (dyadicGridPoint_mem_Icc hab.le p (by omega)).2
  have hex : ∀ k ∈ S, ∃ z ∈ Set.Ioo (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1)),
      f z = 0 := fun k hk ↦ by
    have hsign := (Finset.mem_filter.1 hk).2
    have hlt := dyadicGridPoint_strictMono hab p (Nat.lt_succ_self k)
    have hcont := hf.mono (hsub_icc k hk)
    rcases mul_neg_iff.1 hsign with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Icc' hlt.le hcont ⟨hneg.le, hpos.le⟩
      exact ⟨z, ⟨lt_of_le_of_ne hz_mem.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hz_mem.2 (by rintro rfl; linarith)⟩, hz⟩
    · obtain ⟨z, hz_mem, hz⟩ := intermediate_value_Icc hlt.le hcont ⟨hneg.le, hpos.le⟩
      exact ⟨z, ⟨lt_of_le_of_ne hz_mem.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hz_mem.2 (by rintro rfl; linarith)⟩, hz⟩
  choose z hz_mem hz_zero using fun k (hk : k ∈ S) ↦ hex k hk
  have hinj : ∀ k₁ (hk₁ : k₁ ∈ S) k₂ (hk₂ : k₂ ∈ S), z k₁ hk₁ = z k₂ hk₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq; by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle := (dyadicGridPoint_strictMono hab p).monotone h12
      linarith [(hz_mem k₁ hk₁).2, (hz_mem k₂ hk₂).1, heq]
    · have hle := (dyadicGridPoint_strictMono hab p).monotone h21
      linarith [(hz_mem k₂ hk₂).2, (hz_mem k₁ hk₁).1, heq]
  calc (S.card : ℕ∞) = (S.attach.image fun k ↦ z k.val k.property).card := by
        rw [Finset.card_image_of_injective _ (fun a b hab ↦
          Subtype.ext (hinj a.val a.property b.val b.property hab)), Finset.card_attach]
    _ = ((S.attach.image fun k ↦ z k.val k.property : Finset ℝ) : Set ℝ).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard]
    _ ≤ {t ∈ Set.Icc a b | f t = 0}.encard := by
        refine Set.encard_le_encard fun x hx ↦ ?_
        rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
        exact ⟨hsub_icc k.val k.property (Set.Ioo_subset_Icc_self (hz_mem k.val k.property)),
          hz_zero k.val k.property⟩

/-- When the zero set on `[a, b]` is finite, `dyadicSignChanges` is bounded above by `Set.ncard`
of the zero set. -/
theorem dyadicSignChanges_le_ncard {a b : ℝ} (hab : a < b) (p : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hfin : {t ∈ Set.Icc a b | f t = 0}.Finite) :
    dyadicSignChanges a b p f ≤ Set.ncard {t ∈ Set.Icc a b | f t = 0} := by
  have hle := dyadicSignChanges_le_encard hab p hf
  rwa [hfin.encard_eq_coe, Nat.cast_le] at hle

/-- A continuous function on a compact interval `[a, b]` with no double zeros
(`f t = 0 → deriv f t ≠ 0`) has only finitely many zeros in `[a, b]`. -/
theorem finite_zeroSet_of_no_double_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = 0 → deriv f t ≠ 0) :
    {t ∈ Set.Icc a b | f t = 0}.Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {t ∈ Set.Icc a b | f t = 0} := hinf
  let u : ℕ ↪ {t ∈ Set.Icc a b | f t = 0} := hinf'.natEmbedding
  obtain ⟨t₀, ht₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq fun n ↦ (u n).property.1
  let v : ℕ → ℝ := fun n ↦ (u (φ n)).val
  have hv_inj : Function.Injective v :=
    Subtype.val_injective.comp (u.injective.comp hφ_mono.injective)
  have hf_zero : f t₀ = 0 := tendsto_nhds_unique
    ((hf_cont t₀ ht₀_mem).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hφ_lim (Eventually.of_forall fun n ↦ (u (φ n)).property.1)))
    (tendsto_const_nhds.congr fun n ↦ ((u (φ n)).property.2).symm)
  have hderiv_ne : deriv f t₀ ≠ 0 := hf_ndz t₀ ht₀_mem hf_zero
  have hdiff_t₀ : DifferentiableAt ℝ f t₀ := by
    by_contra hnot; exact hderiv_ne (deriv_zero_of_not_differentiableAt hnot)
  have hslope : Tendsto (fun t ↦ (f t - f t₀) / (t - t₀)) (𝓝[≠] t₀) (𝓝 (deriv f t₀)) :=
    (hasDerivAt_iff_tendsto_slope.1 hdiff_t₀.hasDerivAt).congr fun t ↦ by simp [slope_def_field]
  have hv_ne : ∀ᶠ n in atTop, v n ≠ t₀ := by
    rcases em (∃ n₀, v n₀ = t₀) with ⟨n₀, hn₀⟩ | hnone
    · exact eventually_atTop.2 ⟨n₀ + 1, fun n hn h ↦ by have := hv_inj (h.trans hn₀.symm); omega⟩
    · exact Eventually.of_forall fun n h ↦ hnone ⟨n, h⟩
  have hslope_zero : Tendsto (fun n ↦ (f (v n) - f t₀) / (v n - t₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
      simp [v, (u (φ n)).property.2, hf_zero])
  exact hderiv_ne (tendsto_nhds_unique (hslope.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim hv_ne)) hslope_zero)

/-- For a continuous function on `[a, b]` (`a < b`) with no double zeros and no zeros at dyadic
grid points, `dyadicSignChanges a b p f` equals `Set.ncard {t ∈ Set.Icc a b | f t = 0}` for all
sufficiently large `p`. -/
theorem eventually_dyadicSignChanges_eq_ncard {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_ndz : ∀ t ∈ Set.Icc a b, f t = 0 → deriv f t ≠ 0)
    (hf_grid : ∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint a b p k) ≠ 0) :
    ∃ p₀, ∀ p ≥ p₀, dyadicSignChanges a b p f = Set.ncard {t ∈ Set.Icc a b | f t = 0} := by
  classical
  have hfin : {t ∈ Set.Icc a b | f t = 0}.Finite := finite_zeroSet_of_no_double_zero hf_cont hf_ndz
  let Z : Finset ℝ := hfin.toFinset
  have hZ_ncard : Set.ncard {t ∈ Set.Icc a b | f t = 0} = Z.card :=
    Set.ncard_eq_toFinset_card _ hfin
  rw [hZ_ncard]
  by_cases hZ_empty : Z = ∅
  · refine ⟨0, fun p _ ↦ ?_⟩
    have hle := dyadicSignChanges_le_ncard hab p hf_cont hfin
    rw [hZ_ncard, hZ_empty, Finset.card_empty] at hle
    rw [hZ_empty, Finset.card_empty]; exact Nat.eq_zero_of_le_zero hle
  have hZ_ne : Z.Nonempty := Finset.ne_empty_iff_nonempty.1 hZ_empty
  have hδz : ∀ z ∈ Z, ∃ δ > 0, ∀ u v, z - δ < u → u < z → z < v → v < z + δ → f u * f v < 0 := by
    intro z hz
    have hd_ne := hf_ndz z (hfin.mem_toFinset.1 hz).1 (hfin.mem_toFinset.1 hz).2
    have hdiff_z : DifferentiableAt ℝ f z := by
      by_contra hnot; exact hd_ne (deriv_zero_of_not_differentiableAt hnot)
    have hlim : Tendsto (fun t ↦ (f t / (t - z)) * deriv f z) (𝓝[≠] z)
        (𝓝 (deriv f z * deriv f z)) := by
      have hslope : Tendsto (fun t ↦ (f t - f z) / (t - z)) (𝓝[≠] z) (𝓝 (deriv f z)) :=
        (hasDerivAt_iff_tendsto_slope.1 hdiff_z.hasDerivAt).congr fun t ↦ by simp [slope_def_field]
      simpa [(hfin.mem_toFinset.1 hz).2] using hslope.mul_const (deriv f z)
    have hev := hlim.eventually (Ioi_mem_nhds (mul_self_pos.2 hd_ne))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨δ, hδ_pos, fun u v hu1 hu2 hv1 hv2 ↦ ?_⟩
    have hu_sgn := hδ (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith) hu2.ne
    have hv_sgn := hδ (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith) hv1.ne'
    have hprod_pos : 0 < ((f u * f v) / ((u - z) * (v - z))) * (deriv f z) ^ 2 := by
      have heq : ((f u * f v) / ((u - z) * (v - z))) * (deriv f z) ^ 2 =
          ((f u / (u - z)) * deriv f z) * ((f v / (v - z)) * deriv f z) := by field_simp
      exact heq ▸ mul_pos hu_sgn hv_sgn
    have huv_neg : (u - z) * (v - z) < 0 := mul_neg_of_neg_of_pos (sub_neg.2 hu2) (sub_pos.2 hv1)
    have hquot := pos_of_mul_pos_left hprod_pos (sq_pos_of_ne_zero hd_ne).le
    have hmul := mul_neg_of_pos_of_neg hquot huv_neg
    rwa [div_mul_cancel₀ _ huv_neg.ne] at hmul
  choose δ hδ_pos hδ_prop using fun z (hz : z ∈ Z) ↦ hδz z hz
  let δ_min : ℝ := (Z.attach.image fun z ↦ δ z.val z.property).min' (by simpa using hZ_ne)
  have hδ_min_pos : 0 < δ_min := by
    rw [Finset.lt_min'_iff]; rintro x hx; rcases Finset.mem_image.1 hx with ⟨z, _, rfl⟩
    exact hδ_pos z.val z.property
  let sep_set : Finset ℝ := insert (b - a) (Z.offDiag.image fun p ↦ |p.1 - p.2|)
  let δ_sep : ℝ := sep_set.min' (Finset.insert_nonempty _ _)
  have hδ_sep_pos : 0 < δ_sep := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact sub_pos.2 hab
    · rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2)
  let δ₀ : ℝ := min δ_min δ_sep
  obtain ⟨p₀, hp₀⟩ := exists_pow_lt_of_lt_one
    (div_pos (lt_min hδ_min_pos hδ_sep_pos) (sub_pos.2 hab)) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨p₀, fun p hp ↦ ?_⟩
  have hp_step : (b - a) / (2 ^ p : ℝ) < δ₀ := by
    have hpow_le : (2 ^ p₀ : ℝ) ≤ (2 ^ p : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp
    have h1 := div_le_div_of_nonneg_left (sub_pos.2 hab).le
      (by positivity : (0 : ℝ) < 2 ^ p₀) hpow_le
    have hmul := mul_lt_mul_of_pos_left hp₀ (sub_pos.2 hab)
    simp only [one_div, inv_pow, mul_div_cancel₀ _ (sub_pos.2 hab).ne'] at hmul
    exact h1.trans_lt (by rwa [div_eq_mul_inv])
  let S : Finset ℕ := (Finset.range (2 ^ p)).filter fun k ↦
    f (dyadicGridPoint a b p k) * f (dyadicGridPoint a b p (k + 1)) < 0
  have hcard_S : dyadicSignChanges a b p f = S.card := by rw [dyadicSignChanges, Finset.card_filter]
  rw [hcard_S]
  have hle : S.card ≤ Z.card := by
    rw [← hcard_S, ← hZ_ncard]; exact dyadicSignChanges_le_ncard hab p hf_cont hfin
  have ha0 : f a ≠ 0 := by simpa using hf_grid 0 0 (by simp)
  have hb0 : f b ≠ 0 := dyadicGridPoint_pow_two a b 0 ▸ hf_grid 0 (2 ^ 0) le_rfl
  have hloc : ∀ z : Z, ∃ k ∈ S,
      z.val ∈ Set.Ioo (dyadicGridPoint a b p k) (dyadicGridPoint a b p (k + 1)) := fun ⟨z, hz⟩ ↦ by
    have hza : a < z := lt_of_le_of_ne (hfin.mem_toFinset.1 hz).1.1 fun h ↦
      ha0 (h ▸ (hfin.mem_toFinset.1 hz).2)
    have hzb : z < b := lt_of_le_of_ne (hfin.mem_toFinset.1 hz).1.2 fun h ↦
      hb0 (h.symm ▸ (hfin.mem_toFinset.1 hz).2)
    let K := (Finset.range (2 ^ p)).filter fun k ↦ dyadicGridPoint a b p k < z
    have hK_ne : K.Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by positivity), by simpa using hza⟩⟩
    let k := K.max' hK_ne
    have hk_mem := Finset.max'_mem K hK_ne
    have hk_range : k < 2 ^ p := Finset.mem_range.1 (Finset.mem_filter.1 hk_mem).1
    have hk_lt : dyadicGridPoint a b p k < z := (Finset.mem_filter.1 hk_mem).2
    have hk_succ_gt : z < dyadicGridPoint a b p (k + 1) := by
      by_cases hk1 : k + 1 = 2 ^ p
      · rwa [hk1, dyadicGridPoint_pow_two]
      · have hnot : ¬ dyadicGridPoint a b p (k + 1) < z := fun hlt ↦ by
          have := Finset.le_max' K (k + 1) (Finset.mem_filter.2
            ⟨Finset.mem_range.2 (lt_of_le_of_ne hk_range hk1), hlt⟩); omega
        exact lt_of_le_of_ne (le_of_not_gt hnot) fun h ↦
          hf_grid p (k + 1) (by omega) (h ▸ (hfin.mem_toFinset.1 hz).2)
    have hsub_len : dyadicGridPoint a b p (k + 1) - dyadicGridPoint a b p k < δ z hz := by
      rw [dyadicGridPoint_sub]
      exact hp_step.trans_le ((min_le_left _ _).trans (Finset.min'_le
        (Z.attach.image fun w ↦ δ w.val w.property) (δ z hz)
        (Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_attach Z ⟨z, hz⟩, rfl⟩)))
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_range,
      hδ_prop z hz _ _ (by linarith) hk_lt hk_succ_gt (by linarith)⟩, hk_lt, hk_succ_gt⟩
  choose idx hidx_mem hidx_ioo using hloc
  have hge : Z.card ≤ S.card := by
    have hinj : Function.Injective idx := fun z₁ z₂ heq ↦ by
      by_contra hne
      have hpair : (z₁.val, z₂.val) ∈ Z.offDiag :=
        Finset.mem_offDiag.2 ⟨z₁.property, z₂.property, fun h ↦ hne (Subtype.ext h)⟩
      have hdist_ge : δ₀ ≤ |z₁.val - z₂.val| := (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨(z₁.val, z₂.val), hpair, rfl⟩)))
      have h1 := hidx_ioo z₁
      have h2 := hidx_ioo z₂
      rw [← heq] at h2
      have hlen : dyadicGridPoint a b p (idx z₁ + 1) - dyadicGridPoint a b p (idx z₁) < δ₀ := by
        rw [dyadicGridPoint_sub]; exact hp_step
      have hdist_lt : |z₁.val - z₂.val| < δ₀ := by
        rw [abs_sub_lt_iff]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      linarith
    calc Z.card = (Z.attach.image idx).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      _ ≤ S.card := Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.1 hk with ⟨z, _, rfl⟩; exact hidx_mem z
  exact le_antisymm hle hge

/-! ### Non-Vacuity and Sharpness Witnesses -/

private lemma dyadicGridPoint_zero_one_sub_one_third_ne_zero (p k : ℕ) :
    dyadicGridPoint 0 1 p k - 1 / 3 ≠ 0 := by
  intro h
  have heq : (k : ℝ) / (2 ^ p : ℝ) = 1 / 3 := by
    simpa [dyadicGridPoint] using sub_eq_zero.1 h
  have h2pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
  have hnat : 3 * k = 2 ^ p := by
    have hreal : (3 * k : ℝ) = (2 ^ p : ℝ) := by field_simp [h2pos.ne'] at heq; linarith
    exact_mod_cast hreal
  have := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) ⟨k, hnat.symm⟩
  norm_num at this

/-- Positive witness for `dyadicSignChanges` and `eventually_dyadicSignChanges_eq_ncard`:
`f(x) = x - 1/3` on `[0, 1]` has no double zeros, avoids all dyadic grid points, and has
`dyadicSignChanges 0 1 p f = 1 = Set.ncard {t ∈ Set.Icc 0 1 | f t = 0}` for every `p`. -/
theorem exists_dyadicSignChanges_eq_ncard_linear_witness :
    let f : ℝ → ℝ := fun x ↦ x - 1 / 3
    ContinuousOn f (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc 0 1, f t = 0 → deriv f t ≠ 0) ∧
      (∀ p k, k ≤ 2 ^ p → f (dyadicGridPoint 0 1 p k) ≠ 0) ∧
      (∀ p, dyadicSignChanges 0 1 p f = 1 ∧ Set.ncard {t ∈ Set.Icc 0 1 | f t = 0} = 1) := by
  intro f
  have hcont : ContinuousOn f (Set.Icc 0 1) := (continuous_id.sub continuous_const).continuousOn
  refine ⟨hcont, fun t _ _ ↦ by simp [f],
    fun p k _ ↦ dyadicGridPoint_zero_one_sub_one_third_ne_zero p k, fun p ↦ ?_⟩
  have hzero : {t ∈ Set.Icc (0 : ℝ) 1 | f t = 0} = {1 / 3} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f, sub_eq_zero]
    exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨by norm_num, rfl⟩⟩
  have hncard : Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | f t = 0} = 1 := by
    rw [hzero, Set.ncard_singleton]
  have hle1 : dyadicSignChanges 0 1 p f ≤ 1 :=
    hncard ▸ dyadicSignChanges_le_ncard (by norm_num : (0 : ℝ) < 1) p hcont
      (hzero ▸ Set.finite_singleton _)
  refine ⟨le_antisymm hle1 ?_, hncard⟩
  clear hle1
  induction p with
  | zero =>
    rw [dyadicSignChanges_zero]
    have hlt : f 0 * f 1 < 0 := by simp [f]; norm_num
    simp [hlt]
  | succ p ih =>
    exact le_trans ih (dyadicSignChanges_mono_step 0 1 p f fun k _ ↦
      dyadicGridPoint_zero_one_sub_one_third_ne_zero (p + 1) k)

/-- Negative witness showing sharpness of the no-double-zero hypothesis in
`eventually_dyadicSignChanges_eq_ncard`: `f(x) = x ^ 2` on `[-1, 1]` has `dyadicSignChanges = 0`
at all levels `p`, whereas `Set.ncard {t ∈ [-1, 1] | t ^ 2 = 0} = 1`. -/
theorem not_dyadicSignChanges_eq_ncard_sq_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    (∀ p, dyadicSignChanges (-1) 1 p f = 0) ∧
      Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = 0} = 1 ∧
      ¬ ∃ p₀, ∀ p ≥ p₀, dyadicSignChanges (-1) 1 p f =
        Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = 0} := by
  intro f
  have h0 : ∀ p, dyadicSignChanges (-1) 1 p f = 0 := fun p ↦ by
    rw [dyadicSignChanges, Finset.sum_eq_zero]; intro k _
    simp [not_lt.2 (mul_nonneg (sq_nonneg _) (sq_nonneg _) :
      0 ≤ f (dyadicGridPoint (-1) 1 p k) * f (dyadicGridPoint (-1) 1 p (k + 1)))]
  have hset : {t ∈ Set.Icc (-1 : ℝ) 1 | f t = 0} = {0} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f, sq_eq_zero_iff]
    exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨by norm_num, rfl⟩⟩
  have hncard : Set.ncard {t ∈ Set.Icc (-1 : ℝ) 1 | f t = 0} = 1 := by
    rw [hset, Set.ncard_singleton]
  refine ⟨h0, hncard, fun ⟨p₀, hp₀⟩ ↦ ?_⟩
  have := hp₀ p₀ le_rfl; rw [h0 p₀, hncard] at this; exact Nat.zero_ne_one this

/-- Negative witness showing why `dyadicSignChanges_le_ncard` requires finiteness (while
`dyadicSignChanges_le_encard` holds unconditionally): `g(x) = max 0 (x - 1/2) - max 0 (1/4 - x)`
is continuous on `[0, 1]` with `dyadicSignChanges 0 1 0 g = 1`, while its zero set `[1/4, 1/2]`
is infinite so `Set.ncard` totals to `0`. -/
theorem not_dyadicSignChanges_le_ncard_infinite_zeros_witness :
    let g : ℝ → ℝ := fun x ↦ max 0 (x - 1 / 2) - max 0 (1 / 4 - x)
    ContinuousOn g (Set.Icc 0 1) ∧
      dyadicSignChanges 0 1 0 g = 1 ∧
      Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | g t = 0} = 0 ∧
      ¬ (dyadicSignChanges 0 1 0 g ≤ Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | g t = 0}) := by
  intro g
  have hdsc : dyadicSignChanges 0 1 0 g = 1 := by
    rw [dyadicSignChanges_zero]
    have hlt : g 0 * g 1 < 0 := by simp [g]; norm_num
    simp [hlt]
  have hzero : {t ∈ Set.Icc (0 : ℝ) 1 | g t = 0} = Set.Icc (1 / 4 : ℝ) (1 / 2) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, g, sub_eq_zero]
    refine ⟨fun ⟨_, h⟩ ↦ ⟨not_lt.1 fun h1 ↦ ?_, not_lt.1 fun h2 ↦ ?_⟩,
      fun ⟨ht1, ht2⟩ ↦ ⟨⟨by linarith, by linarith⟩, by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]⟩⟩
    · rw [max_eq_left (by linarith : t - 1 / 2 ≤ 0),
        max_eq_right (by linarith : 0 ≤ 1 / 4 - t)] at h; linarith
    · rw [max_eq_right (by linarith : 0 ≤ t - 1 / 2),
        max_eq_left (by linarith : 1 / 4 - t ≤ 0)] at h; linarith
  have hncard : Set.ncard {t ∈ Set.Icc (0 : ℝ) 1 | g t = 0} = 0 :=
    Set.Infinite.ncard (hzero ▸ Set.Icc_infinite (by norm_num))
  exact ⟨by fun_prop, hdsc, hncard, by rw [hdsc, hncard]; omega⟩

end Real

namespace ProbabilityTheory

/-- Active non-vacuous Gaussian process witness satisfying both joint Gaussianity (`Part 1`) and
Bulinskaya's Lemma (`Part 2`): the random trigonometric wave `Y t (x, y) = x cos t + y sin t`
under `(gaussianReal 0 1).prod (gaussianReal 0 1)` on `[0, 1]`. -/
theorem exists_isGaussianProcess_no_double_zero_witness :
    let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let Y : ℝ → ℝ × ℝ → ℝ := fun t ω ↦ ω.1 * Real.cos t + ω.2 * Real.sin t
    IsGaussianProcess Y P ∧
      (∀ t, ∫ ω, Y t ω ∂P = 0) ∧
      (∀ ω, ContDiff ℝ 2 (Y · ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) 1, Y t ω = 0 → deriv (Y · ω) t ≠ 0) := by
  intro P Y
  have hmap1 : P.map Prod.fst = gaussianReal 0 1 := by
    simp [P, Measure.map_fst_prod]
  have hmap2 : P.map Prod.snd = gaussianReal 0 1 := by
    simp [P, Measure.map_snd_prod]
  have hgauss_fst : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) P :=
    ⟨measurable_fst.aemeasurable, by rw [hmap1]; infer_instance⟩
  have hgauss_snd : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) P :=
    ⟨measurable_snd.aemeasurable, by rw [hmap2]; infer_instance⟩
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hpair : HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) P :=
    hindep.hasGaussianLaw hgauss_fst hgauss_snd
  have hm1 : ∫ ω : ℝ × ℝ, ω.1 ∂P = 0 := by
    rw [show (∫ ω : ℝ × ℝ, ω.1 ∂P) = ∫ x : ℝ, x ∂(P.map Prod.fst) from
        (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm,
      hmap1, integral_id_gaussianReal]
  have hm2 : ∫ ω : ℝ × ℝ, ω.2 ∂P = 0 := by
    rw [show (∫ ω : ℝ × ℝ, ω.2 ∂P) = ∫ x : ℝ, x ∂(P.map Prod.snd) from
        (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm,
      hmap2, integral_id_gaussianReal]
  have hgp : IsGaussianProcess Y P := by
    refine ⟨fun I ↦ ?_⟩
    let L0 : (ℝ × ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun ω t := ω.1 * Real.cos t.val + ω.2 * Real.sin t.val
        map_add' _ _ := by ext t; simp; ring
        map_smul' _ _ := by ext t; simp; ring }
    rw [show (fun ω ↦ I.restrict (Y · ω)) = L0.toContinuousLinearMap ∘ id by ext ω t; simp [L0, Y]]
    exact hpair.map L0.toContinuousLinearMap
  have hmean : ∀ t, ∫ ω, Y t ω ∂P = 0 := fun t ↦ by
    simp only [Y]
    rw [integral_add (hgauss_fst.integrable.mul_const _) (hgauss_snd.integrable.mul_const _),
      integral_mul_const, integral_mul_const, hm1, hm2, zero_mul, zero_mul, add_zero]
  have hcd : ∀ ω, ContDiff ℝ 2 (Y · ω) := fun ω ↦
    (Real.contDiff_cos (n := 2).const_smul ω.1).add (Real.contDiff_sin (n := 2).const_smul ω.2)
  have hr : ∀ u v, Real.cos (u - v) = ∫ ω, Y u ω * Y v ω ∂P := fun u v ↦ by
    have hfst2 : ∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂P = 1 := by
      rw [show (∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂(P.map Prod.fst) from
          (integral_map measurable_fst.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
            (by fun_prop)).symm, hmap1]
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    have hsnd2 : ∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂P = 1 := by
      rw [show (∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂(P.map Prod.snd) from
          (integral_map measurable_snd.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
            (by fun_prop)).symm, hmap2]
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    have hcross : ∫ ω : ℝ × ℝ, ω.1 * ω.2 ∂P = 0 := by
      change ∫ ω : ℝ × ℝ, ((Prod.fst : ℝ × ℝ → ℝ) * (Prod.snd : ℝ × ℝ → ℝ)) ω ∂P = 0
      rw [hindep.integral_mul_eq_mul_integral measurable_fst.aestronglyMeasurable
        measurable_snd.aestronglyMeasurable, hm1, hm2, zero_mul]
    have hpt : (fun ω : ℝ × ℝ ↦ Y u ω * Y v ω) = fun ω ↦
        ((Real.cos u * Real.cos v) * ω.1 ^ 2 + (Real.sin u * Real.sin v) * ω.2 ^ 2) +
          (Real.cos u * Real.sin v + Real.sin u * Real.cos v) * (ω.1 * ω.2) := by
      ext ω; simp [Y]; ring
    have hi1 : Integrable (fun x : ℝ × ℝ ↦ (Real.cos u * Real.cos v) * x.1 ^ 2) P :=
      ((memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).1
        hgauss_fst.memLp_two).const_mul _
    have hi2 : Integrable (fun x : ℝ × ℝ ↦ (Real.sin u * Real.sin v) * x.2 ^ 2) P :=
      ((memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).1
        hgauss_snd.memLp_two).const_mul _
    have hi3 : Integrable (fun x : ℝ × ℝ ↦
        (Real.cos u * Real.sin v + Real.sin u * Real.cos v) * (x.1 * x.2)) P :=
      (hgauss_fst.memLp_two.integrable_mul hgauss_snd.memLp_two).const_mul _
    rw [hpt, integral_add (f := fun x : ℝ × ℝ ↦ (Real.cos u * Real.cos v) * x.1 ^ 2 +
        (Real.sin u * Real.sin v) * x.2 ^ 2)
      (g := fun x : ℝ × ℝ ↦ (Real.cos u * Real.sin v + Real.sin u * Real.cos v) * (x.1 * x.2))
      (hi1.add hi2) hi3, integral_add (f := fun x : ℝ × ℝ ↦ (Real.cos u * Real.cos v) * x.1 ^ 2)
      (g := fun x : ℝ × ℝ ↦ (Real.sin u * Real.sin v) * x.2 ^ 2) hi1 hi2, integral_const_mul,
      integral_const_mul, integral_const_mul, hfst2, hsnd2, hcross, Real.cos_sub]; ring
  have hcov : ∀ t, (TauCeti.covMatrix (P.map fun ω ↦
      WithLp.toLp 2 ![Y t ω, deriv (Y · ω) t])).det = 1 := fun t ↦ by
    have hdiff_all : ∀ ω, Differentiable ℝ (Y · ω) := fun ω ↦ (hcd ω).differentiable (by norm_num)
    let X : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![Y t ω, deriv (Y · ω) t]
    have hX := hgp.hasGaussianLaw_pair_deriv_euclidean hmean hdiff_all t
    have hmap_apply : ∀ i j : Fin 2, TauCeti.covMatrix (P.map X) i j =
        cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] := fun i j ↦ by
      rw [TauCeti.covMatrix_apply, covariance_map (by fun_prop) (by fun_prop) hX.aemeasurable]; rfl
    have hm_dy := hgp.integral_deriv_eq_zero hmean (fun ω ↦ hdiff_all ω t)
    have hc00 : TauCeti.covMatrix (P.map X) 0 0 = 1 := by
      rw [hmap_apply 0 0]; change cov[fun ω ↦ Y t ω, fun ω ↦ Y t ω; P] = 1
      rw [covariance_eq_sub (hgp.hasGaussianLaw_eval t).memLp_two
        (hgp.hasGaussianLaw_eval t).memLp_two, hmean t, mul_zero, sub_zero]
      change ∫ ω, Y t ω * Y t ω ∂P = 1; rw [← hr t t, sub_self, Real.cos_zero]
    have hr01 : ∀ u, HasDerivAt (fun v ↦ Real.cos (u - v)) (Real.sin (u - t)) t := fun u ↦ by
      have h := (Real.hasDerivAt_cos (u - t)).comp t ((hasDerivAt_id t).const_sub u)
      simpa [Function.comp_def] using h
    have hc01 : TauCeti.covMatrix (P.map X) 0 1 = 0 := by
      rw [hmap_apply 0 1]; change cov[fun ω ↦ Y t ω, fun ω ↦ deriv (Y · ω) t; P] = 0
      rw [covariance_eq_sub (hgp.hasGaussianLaw_eval t).memLp_two
        (hgp.hasGaussianLaw_deriv hmean hdiff_all t).memLp_two, hmean t, hm_dy, mul_zero, sub_zero]
      change ∫ ω, Y t ω * deriv (Y · ω) t ∂P = 0
      rw [hgp.integral_mul_deriv_eq (r := fun u v ↦ Real.cos (u - v)) hmean
        (fun ω ↦ hdiff_all ω t) (hr t) (hr01 t), sub_self, Real.sin_zero]
    have hc10 : TauCeti.covMatrix (P.map X) 1 0 = 0 := by rw [TauCeti.covMatrix_apply_comm, hc01]
    have hc11 : TauCeti.covMatrix (P.map X) 1 1 = 1 := by
      rw [hmap_apply 1 1]; change cov[fun ω ↦ deriv (Y · ω) t, fun ω ↦ deriv (Y · ω) t; P] = 1
      rw [covariance_eq_sub (hgp.hasGaussianLaw_deriv hmean hdiff_all t).memLp_two
        (hgp.hasGaussianLaw_deriv hmean hdiff_all t).memLp_two, hm_dy, mul_zero, sub_zero]
      have hr11 : HasDerivAt (fun u ↦ Real.sin (u - t)) (Real.cos (t - t)) t := by
        simpa [id_eq] using ((hasDerivAt_id t).sub_const t).sin
      change ∫ ω, deriv (Y · ω) t * deriv (Y · ω) t ∂P = 1
      rw [hgp.integral_deriv_mul_deriv_eq (r := fun u v ↦ Real.cos (u - v))
        (r01 := fun u v ↦ Real.sin (u - v)) hmean (fun ω ↦ hdiff_all ω t)
        (fun ω ↦ hdiff_all ω t) hr hr01 hr11, sub_self, Real.cos_zero]
    rw [Matrix.det_fin_two, hc00, hc11, hc01, hc10]; norm_num
  exact ⟨hgp, hmean, hcd, ae_no_double_zero_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (fun ω ↦ (hcd ω).contDiffOn)
    (fun t _ ↦ hgp.hasGaussianLaw_pair_deriv_pi hmean
      (fun ω ↦ (hcd ω).differentiable (by norm_num)) t)
    ⟨1, one_pos, fun t _ ↦ le_of_eq (hcov t).symm⟩⟩

end ProbabilityTheory

end
