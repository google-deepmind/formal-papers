module

public import PaperLib.Probability.Concentration.SubGamma
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Upper Law of the Iterated Logarithm for Sub-Gamma and Gaussian Quadratic-Form Sequences

This module establishes the upper law of the iterated logarithm (LIL) (under standard Lean axioms)
for mutually independent two-sided sub-gamma random variables, centered multivariate Gaussian
quadratic forms, and empirical covariance entries:

1. **Second-moment bound and zero-variance characterization**: from the elementary inequality
   `u ^ 2 ≤ exp u + exp (-u) - 2`, any two-sided `(v, c)` sub-gamma variable on a probability
   space has `∫ ω, X ω ^ 2 ∂μ ≤ v`; in particular `v = 0` forces `X =ᵐ[μ] 0`.
2. **Scalar sub-gamma upper LIL and SLLN**: combining dyadic blocks, Ottaviani's maximal
   inequality (`PaperLib.Probability.Independence.KolmogorovMaximal.Basic`), sub-gamma
   independent sum stability, the rational Bernstein tail bound, and the first Borel–Cantelli
   lemma, proves the sharp `(1 + ε) * √(2 * v) * √(n * log (log n))` upper LIL, the existential
   `∃ C > 0` bound, and almost-sure `S_n / n → 0` convergence.
3. **Multivariate Gaussian quadratic-form and coordinate-product upper LIL**: extends the
   two-sided sub-gamma MGF bound from `stdGaussian` to `multivariateGaussian 0 S` (`S.PosSemidef`)
   for any symmetric matrix `B`, symmetrizes arbitrary matrices `B` to derive the quadratic-form
   upper LIL for independent `N(0, S)` sequences, and specializes to rank-1 coordinate matrices to
   obtain the empirical covariance entry LIL and strong law `n⁻¹ ∑_{i < n} X_i(a) X_i(b) → S_{ab}`.
4. **Nontrivial positive and sharpness witnesses**: an unbounded independent centered
   `χ²(1)` product sequence satisfying `HasTwoSidedSubGammaMGF _ 2 2` and the upper LIL, together
   with a constant-copy `χ²(1)` sequence failing `iIndepFun` and violating every `c √(n log log n)`
   rate almost surely.

## Main declarations

- `ProbabilityTheory.HasTwoSidedSubGammaMGF.integral_sq_le`,
  `ProbabilityTheory.HasTwoSidedSubGammaMGF.ae_eq_zero_of_zero_left`: second-moment bound `≤ v`
  and `v = 0` a.e.-vanishing characterization.
- `ProbabilityTheory.iIndepFun.ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_atTop_of_hasTwoSidedSubGammaMGF`:
  scalar sub-gamma upper LIL and strong law of large numbers.
- `ProbabilityTheory.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian`,
  `HasLaw.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian`,
  `iIndepFun.exists_ae_eventually_abs_sum_inner_sub_trace_le_multivariateGaussian`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_sum_mul_sub_cov_le_multivariateGaussian`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_inv_mul_sum_mul_multivariateGaussian` (in namespace
  `ProbabilityTheory`): centered multivariate Gaussian quadratic-form two-sided sub-gamma MGF,
  quadratic-form LIL, and coordinate-product LIL and SLLN.
- `ProbabilityTheory.exists_nontrivial_subgamma_lil_witness`,
  `ProbabilityTheory.exists_nontrivial_subgamma_lil_sharpness_witness`: unbounded independent
  `χ²(1)` positive witness and non-independent constant-copy sharpness witness.

## References

* Valentinian Lungu, Joni Shaska, Ioannis Kontoyiannis, Urbashi Mitra, *Bayesian causal
  discovery: Posterior concentration and optimal detection*, arXiv:2507.16529 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Second-moment bound and zero-variance characterization -/

section SecondMoment

private lemma sq_le_exp_add_exp_neg_sub_two (u : ℝ) :
    u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
  let f1 : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  let f0 : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (-x) - 2 - x ^ 2
  have hderiv1 : ∀ x, HasDerivAt f1 (Real.exp x + Real.exp (-x) - 2) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hderiv1_nn : ∀ x : ℝ, 0 ≤ Real.exp x + Real.exp (-x) - 2 := fun x ↦ by
    have hsq : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 = Real.exp x + Real.exp (-x) - 2 := by
      rw [sub_sq, sq, sq, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      have hx1 : x / 2 + x / 2 = x := by ring
      have hx2 : -(x / 2) + -(x / 2) = -x := by ring
      have hx3 : x / 2 + -(x / 2) = 0 := by ring
      rw [hx1, hx2, hx3, Real.exp_zero]
      ring
    rw [← hsq]
    exact sq_nonneg _
  have hf1_zero : f1 0 = 0 := by simp [f1]
  have hf1_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f1 x := fun x hx ↦ by
    have hmono : f1 0 ≤ f1 x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun y _ ↦ (hderiv1 y).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv1 y).hasDerivWithinAt)
      (fun y _ ↦ hderiv1_nn y) (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    linarith [hf1_zero]
  have hderiv0 : ∀ x, HasDerivAt f0 (f1 x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact (((h1.add h2).sub_const 2).sub h3).congr_deriv (by dsimp [f1]; ring)
  have hf0_zero : f0 0 = 0 := by simp [f0]; norm_num
  have hf0_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f0 x := fun x hx ↦ by
    have hmono : f0 0 ≤ f0 x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun y _ ↦ (hderiv0 y).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv0 y).hasDerivWithinAt)
      (fun y hy ↦ hf1_nonneg y (interior_subset hy)) (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    linarith [hf0_zero]
  rcases le_total 0 u with hu | hu
  · linarith [hf0_nonneg u hu]
  · have h := hf0_nonneg (-u) (neg_nonneg.mpr hu)
    dsimp [f0] at h
    rw [neg_neg, neg_sq] at h
    linarith

private lemma integral_sq_le_at {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {v c : ℝ≥0} (h : HasTwoSidedSubGammaMGF X v c μ)
    {t : ℝ} (ht : 0 < t) (hct : (c : ℝ) * t < 1) :
    ∫ ω, X ω ^ 2 ∂μ ≤
      2 * (Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) - 1) / t ^ 2 := by
  have hmem2 : MemLp X 2 μ := by simpa using h.memLp 2
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmem2.integrable_sq
  have h_pos : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    h.integrable_exp_mul (by rwa [abs_of_pos ht])
  have h_neg : Integrable (fun ω ↦ Real.exp ((-t) * X ω)) μ :=
    h.integrable_exp_mul (by rwa [abs_neg, abs_of_pos ht])
  have h_rhs_int : Integrable (fun ω ↦ Real.exp (t * X ω) + Real.exp ((-t) * X ω) - 2) μ :=
    (h_pos.add h_neg).sub (integrable_const (2 : ℝ))
  have h_pt : ∀ ω, t ^ 2 * X ω ^ 2 ≤ Real.exp (t * X ω) + Real.exp ((-t) * X ω) - 2 := fun ω ↦ by
    have hsq := sq_le_exp_add_exp_neg_sub_two (t * X ω)
    rw [mul_pow] at hsq
    simpa only [neg_mul] using hsq
  have h_int_le : t ^ 2 * ∫ ω, X ω ^ 2 ∂μ ≤
      2 * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) - 2 := by
    have h_split : ∫ ω, (Real.exp (t * X ω) + Real.exp ((-t) * X ω) - 2) ∂μ =
        mgf X μ t + mgf (-X) μ t - 2 := by
      have hsub := integral_sub (h_pos.add h_neg) (integrable_const (2 : ℝ))
      have hadd := integral_add h_pos h_neg
      dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
      rw [hsub, hadd, integral_const, smul_eq_mul, probReal_univ, one_mul]
      simp only [mgf, Pi.neg_apply, mul_neg, neg_mul]
    have h1 := h.right.mgf_le ht.le hct
    have h2 := h.neg_right.mgf_le ht.le hct
    calc
      t ^ 2 * ∫ ω, X ω ^ 2 ∂μ
        = ∫ ω, t ^ 2 * X ω ^ 2 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, (Real.exp (t * X ω) + Real.exp ((-t) * X ω) - 2) ∂μ :=
          integral_mono (hX2.const_mul _) h_rhs_int h_pt
      _ = mgf X μ t + mgf (-X) μ t - 2 := h_split
      _ ≤ 2 * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) - 2 := by linarith
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  calc
    ∫ ω, X ω ^ 2 ∂μ = (t ^ 2 * ∫ ω, X ω ^ 2 ∂μ) / t ^ 2 := by field_simp [ht2.ne']
    _ ≤ (2 * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) - 2) / t ^ 2 :=
        div_le_div_of_nonneg_right h_int_le ht2.le
    _ = 2 * (Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) - 1) / t ^ 2 := by ring

/-- **Second-moment bound for two-sided sub-gamma variables**: on a probability space, every
two-sided `(v, c)` sub-gamma random variable satisfies `∫ ω, X ω ^ 2 ∂μ ≤ v`. -/
theorem HasTwoSidedSubGammaMGF.integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {v c : ℝ≥0}
    (h : HasTwoSidedSubGammaMGF X v c μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ (v : ℝ) := by
  let u : ℝ → ℝ := fun t ↦ (v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))
  let g : ℝ → ℝ := fun t ↦ (v : ℝ) / ((1 - (c : ℝ) * t) * (1 - u t))
  have hu_cont : ContinuousAt u 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hu_zero : u 0 = 0 := by simp [u]
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 0) :=
    (hu_cont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hu_zero])
  have hg_cont : ContinuousAt g 0 :=
    ContinuousAt.div continuousAt_const
      ((by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - (c : ℝ) * t) 0).mul
        (continuousAt_const.sub hu_cont)) (by simp [hu_zero])
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 (v : ℝ)) := by
    have h0 : g 0 = (v : ℝ) := by simp [g, hu_zero]
    exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [h0])
  have ht₀_pos : (0 : ℝ) < ((c : ℝ) + 1)⁻¹ := by positivity
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫ ω, X ω ^ 2 ∂μ ≤ g t := by
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos, hu_tend.eventually (Iio_mem_nhds zero_lt_one)] with
      t ht hu1
    have ht_pos : 0 < t := ht.1
    have hct : (c : ℝ) * t < 1 := by
      have h1 : (c : ℝ) * t ≤ (c : ℝ) * ((c : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left ht.2.le c.coe_nonneg
      have h2 : (c : ℝ) * ((c : ℝ) + 1)⁻¹ < 1 := by
        rw [mul_inv_lt_iff₀ (by positivity)]; linarith
      exact h1.trans_lt h2
    have hden_pos : 0 < 1 - (c : ℝ) * t := sub_pos.mpr hct
    have hu_nn : 0 ≤ u t := by dsimp only [u]; positivity
    have h1u_pos : 0 < 1 - u t := sub_pos.mpr hu1
    have hexp_le : Real.exp (u t) ≤ (1 - u t)⁻¹ := by
      have h1 : 1 - u t ≤ Real.exp (-u t) := by linarith [Real.add_one_le_exp (-u t)]
      rw [Real.exp_neg] at h1
      exact le_inv_of_le_inv₀ h1u_pos h1
    have hexp_sub : Real.exp (u t) - 1 ≤ u t / (1 - u t) := by
      calc
        Real.exp (u t) - 1 ≤ (1 - u t)⁻¹ - 1 := sub_le_sub_right hexp_le 1
        _ = u t / (1 - u t) := by field_simp [h1u_pos.ne']; ring
    have h_at := integral_sq_le_at h ht_pos hct
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    calc
      ∫ ω, X ω ^ 2 ∂μ
        ≤ 2 * (Real.exp (u t) - 1) / t ^ 2 := h_at
      _ ≤ 2 * (u t / (1 - u t)) / t ^ 2 := by
          gcongr
      _ = g t := by
          dsimp only [g, u]
          field_simp [hden_pos.ne', h1u_pos.ne', ht2_pos.ne']
  exact ge_of_tendsto hg_tend hev

/-- **Zero-variance characterization**: on a probability space, any two-sided sub-gamma random
variable with variance factor `v = 0` vanishes almost everywhere. -/
theorem HasTwoSidedSubGammaMGF.ae_eq_zero_of_zero_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasTwoSidedSubGammaMGF X 0 c μ) :
    X =ᵐ[μ] 0 := by
  have hsq_le : ∫ ω, X ω ^ 2 ∂μ ≤ 0 := by simpa using h.integral_sq_le
  have hsq_eq : ∫ ω, X ω ^ 2 ∂μ = 0 :=
    le_antisymm hsq_le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hmem2 : MemLp X 2 μ := by simpa using h.memLp 2
  have hsq_int : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmem2.integrable_sq
  have hae :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int).1 hsq_eq
  filter_upwards [hae] with ω hω
  simpa using hω

end SecondMoment

/-! ### 2. Scalar sub-gamma upper law of the iterated logarithm -/

section ScalarSubGammaUpperLil

private lemma ae_sum_range_eq_zero_of_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (h0 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∑ i ∈ Finset.range n, X i ω = 0 := by
  filter_upwards [ae_all_iff.mpr h0] with ω hω n
  exact Finset.sum_eq_zero fun i _ ↦ hω i

private lemma measureReal_abs_sum_Ico_ge_le_quarter_of_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hmem : ∀ i, MemLp (X i) 2 μ) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {v : ℝ} (hv_pos : 0 < v) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ v)
    {j N : ℕ} (hN : 1 ≤ N) (hj : j ≤ N) :
    μ.real {ω | 2 * Real.sqrt v * Real.sqrt (N : ℝ) ≤ ‖∑ i ∈ Finset.Ico j N, X i ω‖} ≤
      1 / 4 := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let s : Finset ℕ := Finset.Ico j N
  let Y : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_finsetSum s fun i _ ↦ hmem i).integrable_sq
  have h_ortho : ∫ ω, ‖Y ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ :=
    TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (fun i _ ↦ hmem i)
      (fun i _ ↦ hmean i) (fun i _ k _ hik ↦ hind.indepFun hik)
  have h_sum_le : ∫ ω, ‖Y ω‖ ^ 2 ∂μ ≤ (N : ℝ) * v := by
    rw [h_ortho]
    calc
      ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
        simp only [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i ∈ s, v := Finset.sum_le_sum fun i _ ↦ hvar i
      _ = (s.card : ℝ) * v := by simp
      _ ≤ (N : ℝ) * v := by
        gcongr; exact_mod_cast (show s.card ≤ N by rw [Nat.card_Ico]; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  let α : ℝ := 2 * Real.sqrt v * Real.sqrt (N : ℝ)
  have hα : 0 < α := by positivity
  have hα_sq : α ^ 2 = 4 * (N : ℝ) * v := by
    dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hN_pos.le]; ring
  have h_meas := TauCeti.meas_ge_le_integral_sq_div_sq (Y := fun ω ↦ ‖Y ω‖) hY_sq hα
  have h_real : μ.real {ω | α ≤ ‖Y ω‖} ≤ (∫ ω, ‖Y ω‖ ^ 2 ∂μ) / α ^ 2 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦
      sq_nonneg _) (sq_pos_of_pos hα).le)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h_meas
  calc
    μ.real {ω | α ≤ ‖Y ω‖} ≤ (∫ ω, ‖Y ω‖ ^ 2 ∂μ) / α ^ 2 := h_real
    _ ≤ ((N : ℝ) * v) / (4 * (N : ℝ) * v) := by
      rw [hα_sq]; exact div_le_div_of_nonneg_right h_sum_le (by positivity)
    _ = 1 / 4 := by field_simp [hN_pos.ne', hv_pos.ne']

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr
    ((lt_trans Real.exp_one_lt_d9 (by norm_num)).trans_le hx)

private lemma log_log_mono_of_three_le {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log (Real.log x) ≤ Real.log (Real.log y) :=
  Real.log_le_log (by linarith [one_lt_log_of_three_le hx]) (Real.log_le_log (by linarith) hxy)

private lemma sqrt_mul_log_log_ceil_pow_le {r δ : ℝ} (hr : 1 < r) (hδ : 0 < δ)
    (hr_eq : r = 1 + δ) {k n : ℕ} (hk3 : 3 ≤ k)
    (hnprev16 : 16 ≤ Nat.ceil (r ^ (k - 1))) (hnk16 : 16 ≤ Nat.ceil (r ^ k))
    (h_dr : 1 ≤ δ * r ^ k)
    (h_ll_log2 : Real.log 2 / δ ≤ Real.log (Real.log (Nat.ceil (r ^ (k - 1)) : ℝ)))
    (hk_pred_lt : Nat.ceil (r ^ (k - 1)) < n) :
    Real.sqrt ((Nat.ceil (r ^ k) : ℝ) * Real.log (Real.log (Nat.ceil (r ^ k) : ℝ))) ≤
      r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let nSeq : ℕ → ℕ := fun m ↦ Nat.ceil (r ^ m)
  have hnprev16' : 16 ≤ nSeq (k - 1) := hnprev16
  have hnk16' : 16 ≤ nSeq k := hnk16
  have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (by linarith) k))
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr
  have hll_k_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16')
  have hll_prev_pos : 0 < Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnprev16')
  have hnk_le_rk1 : (nSeq k : ℝ) ≤ r ^ (k + 1) := by
    have hnk_lt : (nSeq k : ℝ) < r ^ k + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiff : r ^ (k + 1) = r ^ k + δ * r ^ k := by rw [pow_succ, hr_eq]; ring
    linarith
  have hnk_le_r2 : (nSeq k : ℝ) ≤ r ^ 2 * (nSeq (k - 1) : ℝ) :=
    hnk_le_rk1.trans <| (le_of_eq (by rw [← pow_add, show 2 + (k - 1) = k + 1 by omega])).trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
  have hll_le : Real.log (Real.log (nSeq k : ℝ)) ≤ r * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
    have hk_nat : (k + 1 : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith
    have h_log_le : Real.log (nSeq k : ℝ) ≤ 2 * Real.log (nSeq (k - 1) : ℝ) := calc
      Real.log (nSeq k : ℝ) ≤ Real.log (r ^ (k + 1)) := Real.log_le_log hnk_pos hnk_le_rk1
      _ = (k + 1 : ℝ) * Real.log r := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 2 * ((k - 1 : ℕ) : ℝ) * Real.log r := mul_le_mul_of_nonneg_right hk_nat hlog_r_pos.le
      _ = 2 * Real.log (r ^ (k - 1)) := by rw [Real.log_pow]; ring
      _ ≤ 2 * Real.log (nSeq (k - 1) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (Nat.le_ceil _)) (by norm_num)
    have h_log_prev_pos : 1 < Real.log (nSeq (k - 1) : ℝ) :=
      one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq (k - 1)))
    have h_log_k_pos : 1 < Real.log (nSeq k : ℝ) :=
      one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq k))
    have h_log2_le : Real.log 2 ≤ δ * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left h_ll_log2 hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at h1
    calc
      Real.log (Real.log (nSeq k : ℝ))
        ≤ Real.log (2 * Real.log (nSeq (k - 1) : ℝ)) :=
          Real.log_le_log (by linarith) h_log_le
      _ = Real.log 2 + Real.log (Real.log (nSeq (k - 1) : ℝ)) :=
          Real.log_mul (by norm_num) (by linarith)
      _ ≤ r * Real.log (Real.log (nSeq (k - 1) : ℝ)) := by rw [hr_eq]; linarith
  have h_prod_le : (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) ≤
      r ^ 4 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) := calc
    (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))
      ≤ (r ^ 2 * (nSeq (k - 1) : ℝ)) * (r * Real.log (Real.log (nSeq (k - 1) : ℝ))) :=
        mul_le_mul hnk_le_r2 hll_le hll_k_pos.le (by positivity)
    _ = r ^ 3 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) := by ring
    _ ≤ r ^ 4 * ((nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le (by norm_num)) (by positivity)
  have h_mono_n : (nSeq (k - 1) : ℝ) * Real.log (Real.log (nSeq (k - 1) : ℝ)) ≤
      (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    have hn_ge : (nSeq (k - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_pred_lt.le
    exact mul_le_mul hn_ge
      (log_log_mono_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq (k - 1))) hn_ge)
      hll_prev_pos.le (Nat.cast_nonneg n)
  calc
    Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
      ≤ Real.sqrt (r ^ 4 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        Real.sqrt_le_sqrt (h_prod_le.trans (mul_le_mul_of_nonneg_left h_mono_n (by positivity)))
    _ = Real.sqrt ((r ^ 2) ^ 2 * ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring_nf
    _ = r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Scalar upper law of the iterated logarithm for sub-gamma independent sequences**: if
`(X i)` are mutually independent real random variables satisfying `HasTwoSidedSubGammaMGF`
with uniform parameters `(v, c)`, then for every `ε > 0`, almost surely eventually
`|∑ i ∈ Finset.range n, X i ω| ≤ √(2 * v) * (1 + ε) * √(n * log (log n))`. -/
theorem ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) {v c : ℝ≥0}
    (hsg : ∀ i, HasTwoSidedSubGammaMGF (X i) v c μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        Real.sqrt (2 * (v : ℝ)) * (1 + ε) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  by_cases hv0 : v = 0
  · subst hv0
    have h0 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := fun i ↦ (hsg i).ae_eq_zero_of_zero_left
    filter_upwards [ae_sum_range_eq_zero_of_ae_eq_zero h0] with ω hω
    exact Eventually.of_forall fun n ↦ by simp [hω n]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
  have hX : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hsg i).right.aemeasurable
  have hmem : ∀ i, MemLp (X i) 2 μ := fun i ↦ by simpa using (hsg i).memLp 2
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = 0 := fun i ↦ (hsg i).integral_eq_zero
  have hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂μ ≤ (v : ℝ) := fun i ↦ (hsg i).integral_sq_le
  let δ : ℝ := min (ε / 10) (1 / 10)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_tenth : δ ≤ 1 / 10 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 10 := min_le_left _ _
  let r : ℝ := 1 + δ
  have hr : 1 < r := by linarith
  have hlog_r_pos : 0 < Real.log r := Real.log_pos hr
  let nSeq : ℕ → ℕ := fun k ↦ Nat.ceil (r ^ k)
  have hn_mono : Monotone nSeq := fun _ _ hkl ↦ Nat.ceil_mono (pow_le_pow_right₀ hr.le hkl)
  have hn_pos : ∀ k, 1 ≤ nSeq k := fun k ↦ Nat.ceil_pos.mpr (pow_pos (by linarith) k)
  have hn_cast_top : Tendsto (fun k ↦ (nSeq k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_ceil (r ^ k)) (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hn_top : Tendsto nSeq atTop atTop := tendsto_natCast_atTop_iff.mp hn_cast_top
  let α : ℕ → ℝ := fun k ↦ 2 * Real.sqrt (v : ℝ) * Real.sqrt (nSeq k : ℝ)
  let β : ℕ → ℝ := fun k ↦
    (1 + δ) * Real.sqrt (2 * (v : ℝ)) * Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))
  let E : ℕ → Set Ω := fun k ↦
    {ω : Ω | ∃ j ≤ nSeq k, α k + β k ≤ |∑ i ∈ Finset.range j, X i ω|}
  have h_pow_top : Tendsto (fun k : ℕ ↦ r ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr
  have h_ll_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq k : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hn_cast_top
  have h_ll_prev_top : Tendsto (fun k : ℕ ↦ Real.log (Real.log (nSeq (k - 1) : ℝ)))
      atTop atTop := h_ll_top.comp (tendsto_sub_atTop_nat 1)
  have h_ll_div : Tendsto (fun k : ℕ ↦
      Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one).comp hn_top |>.congr fun k ↦ by simp
  let thresh : ℝ := (δ ^ 2 * (v : ℝ)) / (2 * (c : ℝ) ^ 2 * (1 + δ) ^ 2 + 1)
  have hthresh_pos : 0 < thresh := by positivity
  have h_ev : ∀ᶠ k : ℕ in atTop,
      3 ≤ k ∧ 16 ≤ nSeq (k - 1) ∧ 16 ≤ nSeq k ∧
      1 ≤ δ * r ^ k ∧
      Real.log 2 / δ ≤ Real.log (Real.log (nSeq (k - 1) : ℝ)) ∧
      2 / δ ^ 2 ≤ Real.log (Real.log (nSeq k : ℝ)) ∧
      Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ) ≤ thresh := by
    refine (eventually_ge_atTop 3).and <|
      ((hn_top.comp (tendsto_sub_atTop_nat 1)).eventually_ge_atTop 16).and <|
      (hn_top.eventually_ge_atTop 16).and <|
      ((h_pow_top.const_mul_atTop hδ_pos).eventually_ge_atTop 1).and <|
      (h_ll_prev_top.eventually_ge_atTop (Real.log 2 / δ)).and <|
      (h_ll_top.eventually_ge_atTop (2 / δ ^ 2)).and
      (h_ll_div.eventually (Iic_mem_nhds hthresh_pos))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h_ev
  have h_E_le : ∀ k ≥ K₀,
      μ.real (E k) ≤ (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
    intro k hk
    obtain ⟨hk3, _, hnk16, _, _, _, h_ll_thresh⟩ := hK₀ k hk
    have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
    have hll_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16)
    have hβ_pos : 0 < β k := by dsimp only [β]; positivity
    have h_ott : (1 - (1 / 4 : ℝ)) * μ.real (E k) ≤
        μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), X i ω|} := by
      simpa only [E, Real.norm_eq_abs] using
        measureReal_exists_add_le_norm_sum_range_le_of_tail_le hX hind (nSeq k)
          (α := α k) (β := β k) (c := 1 / 4) fun j hj ↦
            measureReal_abs_sum_Ico_ge_le_quarter_of_sq_le hind hmem hmean hv_pos hvar
              (hn_pos k) hj
    have h_ott' : μ.real (E k) ≤
        (4 / 3 : ℝ) * μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), X i ω|} := by linarith
    have hsum_sg :
        HasTwoSidedSubGammaMGF (fun ω ↦ ∑ i ∈ Finset.range (nSeq k), X i ω)
          (nSeq k • v) c μ := by
      have h0 := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hind (s := Finset.range (nSeq k))
        (fun i _ ↦ hsg i)
      refine h0.mono ?_ (Finset.sup_le fun _ _ ↦ le_rfl)
      simp [Finset.sum_const, Finset.card_range]
    have h_tail := hsum_sg.measureReal_abs_ge_le hβ_pos.le
    rw [show ((nSeq k • v : ℝ≥0) : ℝ) = (nSeq k : ℝ) * (v : ℝ) by simp] at h_tail
    have h_cβ : (c : ℝ) * β k ≤ δ * ((nSeq k : ℝ) * (v : ℝ)) := by
      have h_eq : ((c : ℝ) * β k) ^ 2 = (nSeq k : ℝ) ^ 2 * (v : ℝ) *
          (2 * (c : ℝ) ^ 2 * (1 + δ) ^ 2 * (Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ))) := by
        dsimp only [β]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (mul_nonneg hnk_pos.le hll_pos.le)]
        field_simp [hnk_pos.ne']
      have h_mul_thresh : (2 * (c : ℝ) ^ 2 * (1 + δ) ^ 2 + 1) *
          (Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ)) ≤ δ ^ 2 * (v : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left h_ll_thresh
          (by positivity : 0 ≤ 2 * (c : ℝ) ^ 2 * (1 + δ) ^ 2 + 1)
        have hden : (2 * (c : ℝ) ^ 2 * (1 + δ) ^ 2 + 1) * thresh = δ ^ 2 * (v : ℝ) := by
          dsimp only [thresh]; field_simp
        linarith
      have h_le2 : 2 * (c : ℝ) ^ 2 * (1 + δ) ^ 2 *
          (Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ)) ≤ δ ^ 2 * (v : ℝ) := by
        have h_nn : 0 ≤ Real.log (Real.log (nSeq k : ℝ)) / (nSeq k : ℝ) :=
          div_nonneg hll_pos.le hnk_pos.le
        nlinarith
      have h_sq_le : ((c : ℝ) * β k) ^ 2 ≤ (δ * (nSeq k : ℝ) * (v : ℝ)) ^ 2 := by
        rw [h_eq]
        exact (mul_le_mul_of_nonneg_left h_le2 (by positivity)).trans_eq (by ring)
      linarith [le_of_sq_le_sq h_sq_le (by positivity)]
    have h_exp_arg : (1 + δ) * Real.log (Real.log (nSeq k : ℝ)) ≤
        β k ^ 2 / (2 * ((nSeq k : ℝ) * (v : ℝ) + (c : ℝ) * β k)) := by
      have h_β_sq : β k ^ 2 =
          (1 + δ) ^ 2 * (2 * (v : ℝ)) * (nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)) := by
        dsimp only [β]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (mul_nonneg hnk_pos.le hll_pos.le)]
        ring
      have h_den_pos : 0 < 2 * ((nSeq k : ℝ) * (v : ℝ) + (c : ℝ) * β k) := by positivity
      calc
        (1 + δ) * Real.log (Real.log (nSeq k : ℝ))
          = β k ^ 2 / (2 * (1 + δ) * (nSeq k : ℝ) * (v : ℝ)) := by
              rw [h_β_sq]; field_simp [hnk_pos.ne', hv_pos.ne']
        _ ≤ β k ^ 2 / (2 * ((nSeq k : ℝ) * (v : ℝ) + (c : ℝ) * β k)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) h_den_pos (by linarith)
    have h_exp_le :
        Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * (v : ℝ) + (c : ℝ) * β k))) ≤
          (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
      have h_neg : -β k ^ 2 / (2 * ((nSeq k : ℝ) * (v : ℝ) + (c : ℝ) * β k)) ≤
          -(1 + δ) * Real.log (Real.log (nSeq k : ℝ)) := by
        rw [neg_div, neg_mul, neg_le_neg_iff]; exact h_exp_arg
      have h_log_nk : (k : ℝ) * Real.log r ≤ Real.log (nSeq k : ℝ) := by
        rw [← Real.log_pow r k]
        exact Real.log_le_log (pow_pos (by linarith) k) (Nat.le_ceil _)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_nk_pos : 0 < Real.log (nSeq k : ℝ) :=
        lt_trans zero_lt_one (one_lt_log_of_three_le (by exact_mod_cast (by omega : 3 ≤ nSeq k)))
      calc
        Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * (v : ℝ) + (c : ℝ) * β k)))
          ≤ Real.exp (-(1 + δ) * Real.log (Real.log (nSeq k : ℝ))) := Real.exp_le_exp.mpr h_neg
        _ = (Real.log (nSeq k : ℝ)) ^ (-(1 + δ)) := by
            rw [Real.rpow_def_of_pos hlog_nk_pos]; congr 1; ring
        _ ≤ ((k : ℝ) * Real.log r) ^ (-(1 + δ)) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos hk_pos hlog_r_pos) h_log_nk (by linarith)
        _ = (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by
            rw [Real.mul_rpow hk_pos.le hlog_r_pos.le, mul_comm]
    calc
      μ.real (E k) ≤ (4 / 3 : ℝ) * μ.real {ω | β k ≤ |∑ i ∈ Finset.range (nSeq k), X i ω|} :=
          h_ott'
      _ ≤ (4 / 3 : ℝ) *
            (2 * Real.exp (-β k ^ 2 / (2 * ((nSeq k : ℝ) * (v : ℝ) + (c : ℝ) * β k)))) :=
          mul_le_mul_of_nonneg_left h_tail (by norm_num)
      _ ≤ (4 / 3 : ℝ) * (2 * ((Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)))) := by gcongr
      _ = (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + δ)) * (k : ℝ) ^ (-(1 + δ)) := by ring
  have h_sum_E : Summable (fun k ↦ μ.real (E k)) := by
    have h_p : Summable (fun k : ℕ ↦
        (8 / 3 : ℝ) * (Real.log r) ^ (-(1 + δ)) * ((k + K₀ : ℕ) : ℝ) ^ (-(1 + δ))) := by
      have hp := ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ)).comp_injective
        (add_left_injective K₀)).mul_left ((8 / 3 : ℝ) * (Real.log r) ^ (-(1 + δ)))
      refine hp.congr fun k ↦ ?_
      simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg (k + K₀))]
    refine (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ h_E_le (k + K₀) (Nat.le_add_left K₀ k)) h_p)
  have h_ae_notMem : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := by
    have h_eq : (fun k ↦ ENNReal.ofReal (μ.real (E k))) = fun k ↦ μ (E k) :=
      funext fun k ↦ ofReal_measureReal
    have h_ne_top : (∑' k, μ (E k)) ≠ ∞ := by
      simpa only [h_eq] using h_sum_E.tsum_ofReal_ne_top
    exact ae_eventually_notMem h_ne_top
  filter_upwards [h_ae_notMem] with ω hω
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hω
  let K : ℕ := max K₀ K₁
  rw [eventually_atTop]
  refine ⟨nSeq K + 1, fun n hn ↦ ?_⟩
  have hex : ∃ k : ℕ, n ≤ nSeq k := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hn_top.eventually_ge_atTop n)
    exact ⟨k, hk k le_rfl⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : n ≤ nSeq k := Nat.find_spec hex
  have hk_gt : K < k := by
    by_contra hle
    have h_le : k ≤ K := not_lt.mp hle
    have := hk_spec.trans (hn_mono h_le)
    omega
  have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans hk_gt.le
  have hk_ge_K₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans hk_gt.le
  have hk_pred_ge : nSeq (k - 1) < n := by
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    exact lt_of_not_ge hmin
  have h_not_in := hK₁ k hk_ge_K₁
  simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h_not_in
  have h_lt : |∑ i ∈ Finset.range n, X i ω| < α k + β k := h_not_in n hk_spec
  obtain ⟨hk3, hnprev16, hnk16, h_dr, h_ll_log2, h_ll_α, _⟩ := hK₀ k hk_ge_K₀
  have hnk_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr (hn_pos k)
  have hll_k_pos : 0 < Real.log (Real.log (nSeq k : ℝ)) :=
    lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hnk16)
  have h_α_le : α k ≤
      δ * Real.sqrt (2 * (v : ℝ)) *
        Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
    have h2_le : 2 ≤ δ ^ 2 * Real.log (Real.log (nSeq k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left h_ll_α (sq_nonneg δ)
      rwa [mul_div_cancel₀ _ (sq_pos_of_pos hδ_pos).ne'] at h1
    have hsq : α k ^ 2 ≤ (δ * Real.sqrt (2 * (v : ℝ)) *
        Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))) ^ 2 := calc
      α k ^ 2 = 2 * (v : ℝ) * (nSeq k : ℝ) * 2 := by
        dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hnk_pos.le]; ring
      _ ≤ 2 * (v : ℝ) * (nSeq k : ℝ) * (δ ^ 2 * Real.log (Real.log (nSeq k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2_le (by positivity)
      _ = (δ * Real.sqrt (2 * (v : ℝ)) *
            Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ)))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (mul_nonneg hnk_pos.le hll_k_pos.le)]; ring
    exact le_of_sq_le_sq hsq (by positivity)
  have h_sqrt_nk_le :
      Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) ≤
        r ^ 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    sqrt_mul_log_log_ceil_pow_le hr hδ_pos rfl hk3 hnprev16 hnk16 h_dr h_ll_log2 hk_pred_ge
  have h_factor_le : (1 + 2 * δ) * r ^ 2 ≤ 1 + ε := by dsimp only [r]; nlinarith
  calc
    |∑ i ∈ Finset.range n, X i ω| ≤ α k + β k := h_lt.le
    _ ≤ (1 + 2 * δ) * Real.sqrt (2 * (v : ℝ)) *
          Real.sqrt ((nSeq k : ℝ) * Real.log (Real.log (nSeq k : ℝ))) := by
        dsimp only [β] at *; linarith
    _ ≤ ((1 + 2 * δ) * r ^ 2) *
          (Real.sqrt (2 * (v : ℝ)) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
        have := mul_le_mul_of_nonneg_left h_sqrt_nk_le
          (by positivity : 0 ≤ (1 + 2 * δ) * Real.sqrt (2 * (v : ℝ)))
        linarith
    _ ≤ Real.sqrt (2 * (v : ℝ)) * (1 + ε) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
        have := mul_le_mul_of_nonneg_right h_factor_le
          (by positivity : 0 ≤ Real.sqrt (2 * (v : ℝ)) *
            Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
        linarith

/-- Existential deterministic-constant form of the scalar sub-gamma upper LIL: there exists
`C > 0` such that almost surely eventually
`|∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * log (log n))`. -/
theorem exists_ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) {v c : ℝ≥0}
    (hsg : ∀ i, HasTwoSidedSubGammaMGF (X i) v c μ) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  refine ⟨2 * (Real.sqrt (2 * (v : ℝ)) + 1), by positivity, ?_⟩
  filter_upwards [hind.ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF hsg
    zero_lt_one] with ω hω
  refine hω.mono fun n hn ↦ hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- Sub-gamma strong law of large numbers deduced from the scalar sub-gamma upper LIL:
`(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) → 0` almost surely. -/
theorem ae_tendsto_sum_range_div_atTop_of_hasTwoSidedSubGammaMGF
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) {v c : ℝ≥0}
    (hsg : ∀ i, HasTwoSidedSubGammaMGF (X i) v c μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hae⟩ := hind.exists_ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF hsg
  have hlim : Tendsto (fun n : ℕ ↦
      C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sqrt_mul_log_log_div_atTop.const_mul C
  filter_upwards [hae] with ω hω
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn hn_pos.le

end iIndepFun

end ScalarSubGammaUpperLil

/-! ### 3. Multivariate Gaussian quadratic-form and coordinate-product upper LIL -/

section GaussianQuadraticFormLil

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

private lemma isHermitian_symmetrize {ι : Type*} (B : Matrix ι ι ℝ) :
    ((1 / 2 : ℝ) • (B + Bᵀ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, star_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial B,
    Matrix.conjTranspose_eq_transpose_of_trivial Bᵀ, Matrix.transpose_transpose, add_comm]

private lemma trace_symmetrize_mul_of_posSemidef {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (B : Matrix ι ι ℝ) :
    (((1 / 2 : ℝ) • (B + Bᵀ)) * S).trace = (B * S).trace := by
  have hST : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have htr : (Bᵀ * S).trace = (B * S).trace := by
    calc
      (Bᵀ * S).trace = (Bᵀ * Sᵀ).trace := by rw [hST]
      _ = ((S * B)ᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (S * B).trace := Matrix.trace_transpose _
      _ = (B * S).trace := Matrix.trace_mul_comm S B
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, htr, smul_eq_mul]
  ring

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}

private lemma hasTwoSidedSubGammaMGF_map_sqrt_sandwich
    (S : Matrix ι ι ℝ) {f g : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    {v c : ℝ≥0} (hg : HasTwoSidedSubGammaMGF g v c (stdGaussian (EuclideanSpace ℝ ι)))
    (heq : ∀ x, f (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) = g x) :
    HasTwoSidedSubGammaMGF f v c (multivariateGaussian 0 S) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hT : AEMeasurable T (stdGaussian (EuclideanSpace ℝ ι)) :=
    T.continuous.measurable.aemeasurable
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    hasTwoSidedSubGammaMGF_iff_abs]
  refine ⟨fun t hct ↦ ?_, fun t hct ↦ ?_⟩
  · exact (integrable_map_measure
      (((measurable_const_mul t).comp hf).exp.aestronglyMeasurable) hT).mpr
      ((hg.integrable_exp_mul hct).congr (.of_forall fun x ↦ by
        change Real.exp (t * g x) = Real.exp (t * f (T x)); rw [heq x]))
  · rw [mgf_map hT (((measurable_const_mul t).comp hf).exp.aestronglyMeasurable)]
    exact (mgf_congr (.of_forall fun x ↦ heq x)).trans_le (hg.mgf_le hct)

/-- **Two-sided sub-gamma MGF bound for symmetric quadratic forms under
`multivariateGaussian 0 S`**: for positive semidefinite `S` and symmetric `B`,
`x ↦ ⟪x, B.toEuclideanLin x⟫ - (B * S).trace` satisfies `HasTwoSidedSubGammaMGF` with variance
factor `2 * Real.toNNReal (B * S * B * S).trace` and scale parameter
`2 * ‖CFC.sqrt S * B * CFC.sqrt S‖₊`. -/
theorem hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian
    {S B : Matrix ι ι ℝ} (hS : S.PosSemidef) (hB : B.IsHermitian) :
    HasTwoSidedSubGammaMGF
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x, B.toEuclideanLin x⟫ - (B * S).trace)
      (2 * Real.toNNReal (B * S * B * S).trace) (2 * ‖CFC.sqrt S * B * CFC.sqrt S‖₊)
      (multivariateGaussian 0 S) := by
  have hM : (CFC.sqrt S * B * CFC.sqrt S).IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt S hB
  have hbase := hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hM
  rw [hS.trace_sqrt_mul_mul_sqrt B, hS.trace_sqrt_mul_mul_sqrt_mul_self B] at hbase
  exact hasTwoSidedSubGammaMGF_map_sqrt_sandwich S
    (((Continuous.inner continuous_id B.toEuclideanLin.toContinuousLinearMap.continuous).sub
      continuous_const).measurable) hbase fun x ↦ by
    dsimp; rw [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]

/-- **`HasLaw` form of the two-sided sub-gamma MGF bound for symmetric quadratic forms of centered
multivariate Gaussian random vectors**. -/
theorem HasLaw.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian
    {X : Ω → EuclideanSpace ℝ ι} {S B : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (hB : B.IsHermitian) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ⟪X ω, B.toEuclideanLin (X ω)⟫ - (B * S).trace)
      (2 * Real.toNNReal (B * S * B * S).trace) (2 * ‖CFC.sqrt S * B * CFC.sqrt S‖₊) P := by
  have hbase :=
    ProbabilityTheory.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian
      hS hB
  rw [← hX.map_eq] at hbase
  exact HasTwoSidedSubGammaMGF.of_map
    (X := fun y : EuclideanSpace ℝ ι ↦ ⟪y, B.toEuclideanLin y⟫ - (B * S).trace)
    hX.aemeasurable hbase

private lemma inner_toEuclideanLin_symmetrize (B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, ((1 / 2 : ℝ) • (B + Bᵀ)).toEuclideanLin x⟫ = ⟪x, B.toEuclideanLin x⟫ := by
  have hT : ⟪x, Bᵀ.toEuclideanLin x⟫ = ⟪x, B.toEuclideanLin x⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial B,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_right,
    inner_add_right, hT]
  ring

/-- **Upper law of the iterated logarithm for quadratic forms of independent centered multivariate
Gaussian vectors**: for mutually independent `X i ~ N(0, S)` (`S.PosSemidef`) and any (not
necessarily symmetric) matrix `B : Matrix ι ι ℝ`, there exists `C > 0` such that almost surely
eventually `|∑ i ∈ Finset.range n, (⟪X i ω, B.toEuclideanLin (X i ω)⟫ - (B * S).trace)| ≤
C * √(n * log (log n))`. -/
theorem iIndepFun.exists_ae_eventually_abs_sum_inner_sub_trace_le_multivariateGaussian
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (B : Matrix ι ι ℝ) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, (⟪X i ω, B.toEuclideanLin (X i ω)⟫ - (B * S).trace)| ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let Bsym : Matrix ι ι ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
  have hBsym : Bsym.IsHermitian := isHermitian_symmetrize B
  let Y : ℕ → Ω → ℝ := fun i ω ↦ ⟪X i ω, Bsym.toEuclideanLin (X i ω)⟫ - (Bsym * S).trace
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦
      ⟪x, Bsym.toEuclideanLin x⟫ - (Bsym * S).trace) :=
    (Continuous.inner continuous_id Bsym.toEuclideanLin.toContinuousLinearMap.continuous).sub
      continuous_const
  have hindY : iIndepFun Y P :=
    hind.comp (fun _ x ↦ ⟪x, Bsym.toEuclideanLin x⟫ - (Bsym * S).trace) fun _ ↦ hcont.measurable
  have hsgY : ∀ i, HasTwoSidedSubGammaMGF (Y i)
      (2 * Real.toNNReal (Bsym * S * Bsym * S).trace)
      (2 * ‖CFC.sqrt S * Bsym * CFC.sqrt S‖₊) P := fun i ↦
    (hX i).hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_multivariateGaussian hS hBsym
  obtain ⟨C, hC, hae⟩ :=
    hindY.exists_ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF hsgY
  refine ⟨C, hC, ?_⟩
  filter_upwards [hae] with ω hω
  refine hω.mono fun n hn ↦ ?_
  have h_eq : ∑ i ∈ Finset.range n, (⟪X i ω, B.toEuclideanLin (X i ω)⟫ - (B * S).trace) =
      ∑ i ∈ Finset.range n, Y i ω :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [Y, Bsym]
      rw [inner_toEuclideanLin_symmetrize, trace_symmetrize_mul_of_posSemidef hS]
  simpa only [h_eq] using hn

/-- **Upper law of the iterated logarithm for empirical covariance entries of independent centered
multivariate Gaussian vectors**: for mutually independent `X i ~ N(0, S)` (`S.PosSemidef`) and any
coordinates `a, b : ι`, there exists `C > 0` such that almost surely eventually
`|∑ i ∈ Finset.range n, (X i ω a * X i ω b - S a b)| ≤ C * √(n * log (log n))`. -/
theorem iIndepFun.exists_ae_eventually_abs_sum_mul_sub_cov_le_multivariateGaussian
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (a b : ι) :
    ∃ C > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, (X i ω a * X i ω b - S a b)| ≤
        C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let E : Matrix ι ι ℝ := Matrix.single a b (1 : ℝ)
  have h_inner (x : EuclideanSpace ℝ ι) : ⟪x, E.toEuclideanLin x⟫ = x a * x b := by
    simp only [E, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Matrix.single_apply]
    rw [Fintype.sum_eq_single a fun i hi ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm], zero_mul]]
    rw [Fintype.sum_eq_single b fun j hj ↦ by simp [hj.symm]]
    simp [mul_comm]
  have h_trace : (E * S).trace = S a b := by
    have hST : S b a = S a b := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS.isHermitian.eq a) b
    simp only [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Fintype.sum_eq_single a fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]]
    rw [Fintype.sum_eq_single b fun j hj ↦ by simp [hj.symm]]
    simp [hST]
  obtain ⟨C, hC, hae⟩ :=
    hind.exists_ae_eventually_abs_sum_inner_sub_trace_le_multivariateGaussian hX hS E
  exact ⟨C, hC, hae.mono fun _ hω ↦ hω.mono fun _ hn ↦ by simpa only [h_inner, h_trace] using hn⟩

/-- **Strong law of large numbers for empirical covariance entries of independent centered
multivariate Gaussian vectors**: for mutually independent `X i ~ N(0, S)` (`S.PosSemidef`) and any
coordinates `a, b : ι`, almost surely `n⁻¹ * ∑ i ∈ Finset.range n, X i ω a * X i ω b → S a b`. -/
theorem iIndepFun.ae_tendsto_inv_mul_sum_mul_multivariateGaussian
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (a b : ι) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω a * X i ω b)
        atTop (𝓝 (S a b)) := by
  obtain ⟨C, _, hae⟩ :=
    hind.exists_ae_eventually_abs_sum_mul_sub_cov_le_multivariateGaussian hX hS a b
  have hlim : Tendsto (fun n : ℕ ↦
      C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sqrt_mul_log_log_div_atTop.const_mul C
  filter_upwards [hae] with ω hω
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hlim)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdiff : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω a * X i ω b - S a b =
        (∑ i ∈ Finset.range n, (X i ω a * X i ω b - S a b)) / (n : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn hn_pos.le

end GaussianQuadraticFormLil

/-! ### 4. Nontrivial positive and sharpness witnesses -/

section Witnesses

private lemma chiSquaredMeasure_one_hasTwoSidedSubGammaMGF :
    HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x ^ 2 - 1) 2 2 (gaussianReal 0 1) := by
  have hlaw_sq : HasLaw (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_sq⟩
  have hbase := hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1
  simp only [NNReal.coe_one, mul_one] at hbase
  rw [← hlaw_sq.map_eq] at hbase
  exact HasTwoSidedSubGammaMGF.of_map (X := fun y : ℝ ↦ y - 1) hlaw_sq.aemeasurable hbase

private lemma not_ae_abs_sq_sub_one_le_gaussianReal (B : ℝ) :
    ¬ ∀ᵐ x : ℝ ∂gaussianReal 0 1, |x ^ 2 - 1| ≤ B := by
  intro hB
  let a : ℝ := max B 0 + 2
  have ha2 : 2 ≤ a := by dsimp only [a]; linarith [le_max_right B 0]
  have haB : B < a ^ 2 - 1 := by
    have h1 : B ≤ a - 2 := by dsimp only [a]; linarith [le_max_left B 0]
    nlinarith
  have hsub : Ioo a (a + 1) ⊆ {x : ℝ | B < |x ^ 2 - 1|} := fun x hx ↦
    (by nlinarith [hx.1] : B < x ^ 2 - 1).trans_le (le_abs_self _)
  have h_vol_ne : volume (Ioo a (a + 1)) ≠ 0 := by simp [Real.volume_Ioo]
  have h_gaus_ne : gaussianReal 0 1 {x : ℝ | B < |x ^ 2 - 1|} ≠ 0 := fun h0 ↦
    h_vol_ne (gaussianReal_absolutelyContinuous' 0 one_ne_zero (measure_mono_null hsub h0))
  rw [ae_iff] at hB
  exact h_gaus_ne (by simpa only [not_le] using hB)

private lemma ae_sq_sub_one_ne_zero_gaussianReal :
    ∀ᵐ x : ℝ ∂gaussianReal 0 1, x ^ 2 - 1 ≠ 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : ({(1 : ℝ)} : Set ℝ) ∪ {(-1 : ℝ)} = {x : ℝ | x ^ 2 - 1 = 0} := by
    ext x
    simp only [mem_union, mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨by rintro (rfl | rfl) <;> norm_num, fun hx ↦ ?_⟩
    rcases mul_eq_zero.mp (by linarith : (x - 1) * (x + 1) = 0) with h | h <;>
      [left; right] <;> linarith
  rw [ae_iff]
  simpa only [Classical.not_not, ← h1] using measure_union_null (measure_singleton (1 : ℝ))
    (measure_singleton (-1 : ℝ))

/-- **Nontrivial positive sub-gamma LIL witness**: on the infinite product
`P = (gaussianReal 0 1)^ℕ`, the unbounded centered `χ²(1)` coordinate sequence
`X i ω = ω i ^ 2 - 1` is mutually independent, measurable, unbounded almost surely for every
threshold `B`, satisfies `HasTwoSidedSubGammaMGF (X i) 2 2 P`, and obeys the sharp
`√(2 * 2) * (1 + ε) * √(n * log (log n))` upper LIL. -/
theorem exists_nontrivial_subgamma_lil_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ i, Measurable (X i)) ∧
        (∀ i, HasTwoSidedSubGammaMGF (X i) 2 2 P) ∧
        (∀ i (B : ℝ), ¬ ∀ᵐ ω ∂P, |X i ω| ≤ B) ∧
        ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            Real.sqrt (2 * ((2 : ℝ≥0) : ℝ)) * (1 + ε) *
              Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i ^ 2 - 1
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      (X := fun _ (x : ℝ) ↦ x ^ 2 - 1) fun _ ↦ by fun_prop
  have hm : ∀ i, Measurable (X i) := fun i ↦ ((measurable_pi_apply i).pow_const 2).sub_const 1
  have hev (i : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω i) P (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ i
  have hsg (i : ℕ) : HasTwoSidedSubGammaMGF (X i) 2 2 P := by
    have hbase := chiSquaredMeasure_one_hasTwoSidedSubGammaMGF
    rw [← (hev i).map_eq] at hbase
    exact HasTwoSidedSubGammaMGF.of_map (hev i).measurable.aemeasurable hbase
  have hunb (i : ℕ) (B : ℝ) : ¬ ∀ᵐ ω ∂P, |X i ω| ≤ B := fun hB ↦ by
    apply not_ae_abs_sq_sub_one_le_gaussianReal B
    rw [← (hev i).map_eq, ae_map_iff (hev i).measurable.aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)]
    exact hB
  have hlil : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        Real.sqrt (2 * ((2 : ℝ≥0) : ℝ)) * (1 + ε) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    fun _ hε ↦ hind.ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF hsg hε
  exact ⟨P, X, inferInstance, inferInstance, inferInstance, hind, hm, hsg, hunb, hlil⟩

/-- **Nontrivial sharpness witness for independence in the sub-gamma upper LIL**: on
`P = (gaussianReal 0 1)^ℕ`, the constant-copy centered `χ²(1)` sequence `X _ ω = ω 0 ^ 2 - 1` is
measurable and satisfies `HasTwoSidedSubGammaMGF (X i) 2 2 P`, yet fails `iIndepFun X P` and
violates `|∑ i ∈ Finset.range n, X i ω| ≤ c * √(n * log (log n))` almost surely for all
`c : ℝ`. -/
theorem exists_nontrivial_subgamma_lil_sharpness_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
        (∀ i, Measurable (X i)) ∧ (∀ i, HasTwoSidedSubGammaMGF (X i) 2 2 P) ∧
        ¬ iIndepFun X P ∧
        ∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun _ ω ↦ ω 0 ^ 2 - 1
  have hm : ∀ i, Measurable (X i) := fun _ ↦ ((measurable_pi_apply 0).pow_const 2).sub_const 1
  have hev0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ 0
  have hsg : ∀ i, HasTwoSidedSubGammaMGF (X i) 2 2 P := fun _ ↦ by
    have hbase := chiSquaredMeasure_one_hasTwoSidedSubGammaMGF
    rw [← hev0.map_eq] at hbase
    exact HasTwoSidedSubGammaMGF.of_map hev0.measurable.aemeasurable hbase
  have hae_ne : ∀ᵐ ω ∂P, ω 0 ^ 2 - 1 ≠ 0 :=
    hev0.quasiMeasurePreserving.ae ae_sq_sub_one_ne_zero_gaussianReal
  have h_not_bound : ∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    intro c h_bound
    have h_absurd : ∀ᵐ ω : ℕ → ℝ ∂P, False := by
      filter_upwards [hae_ne, h_bound] with ω hω0 hω_ev
      have hpos : 0 < |ω 0 ^ 2 - 1| := abs_pos.mpr hω0
      have hlim : Tendsto
          (fun n : ℕ ↦ c * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_sqrt_mul_log_log_div_atTop.const_mul c
      have h_ev_lt : ∀ᶠ n : ℕ in atTop,
          c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) < (n : ℝ) * |ω 0 ^ 2 - 1| := by
        filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hpos)] with
          n hn1 hlt
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have h1 : c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ) <
            |ω 0 ^ 2 - 1| := by
          simpa only [mul_div_assoc] using hlt
        exact (div_lt_iff₀ hn_pos).mp h1 |>.trans_eq (mul_comm _ _)
      obtain ⟨n, hn_lt, hn_le⟩ := (h_ev_lt.and hω_ev).exists
      have hsum_eq : |∑ i ∈ Finset.range n, X i ω| = (n : ℝ) * |ω 0 ^ 2 - 1| := by
        simp only [X, Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      linarith
    exact absurd (ae_iff.mp h_absurd) (by simp)
  have h_not_indep : ¬ iIndepFun X P := fun hind ↦ by
    obtain ⟨C, _, hae⟩ :=
      hind.exists_ae_eventually_abs_sum_range_le_of_hasTwoSidedSubGammaMGF hsg
    exact h_not_bound C hae
  exact ⟨P, X, inferInstance, inferInstance, inferInstance, hm, hsg, h_not_indep, h_not_bound⟩

end Witnesses

end ProbabilityTheory


