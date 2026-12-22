/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution

/-!
# General Ornstein–Uhlenbeck / Mehler Kernels, Weighted Measures, and Wasserstein Contraction

This module develops the general Ornstein–Uhlenbeck transition semigroup associated with the
drifted Laplacian $\Delta_f u = u'' - (k x + a) u'$ with quadratic-linear potential
$f(x) = \frac{k}{2} x^2 + a x$ for arbitrary real parameters $k, a \in \mathbb{R}$, without
restricting the sign of $k$.

The singularity-free exponential integral $I_K(t) = \int_0^t e^{K r}\,dr$ unifies the
$k > 0$, $k = 0$, and $k < 0$ regimes into a single smooth formula. With respect to the
weighted Lebesgue measure $m_{k,a}(dx) = e^{-f(x)}\,dx$, the Ornstein–Uhlenbeck transition
kernel admits an explicit symmetric heat kernel $p_t^{k,a}(x, y)$ obeying the
Chapman–Kolmogorov semigroup identity, specializing both to the classical Mehler kernel at
$(k, a) = (-2, 0)$ and to the drifted heat kernel at $k = 0$.

Using the exact translation-coupling formula `TauCeti.wassersteinEDist_map_add_right_eq_enorm`,
we prove the sharp $W_p$-Wasserstein contraction identity
$W_p(\mu_t^x, \mu_t^y) = e^{-k t} \, d(x, y)$ simultaneously for all $p \in [1, \infty]$
(including $p = \infty$) in both one dimension and `EuclideanSpace ℝ (Fin n)`.

Finally, we establish a concrete failure witness in the drifted $k = 0$ regime: the semigroup
is **not** ultracontractive from $L^1(m_{0,a})$ to $L^2(m_{0,a})$ when $a \ne 0$.

## Main declarations

- `TauCeti.OrnsteinUhlenbeck.expIntegral`: the singularity-free exponential integral
  $I_K(t) = \int_0^t e^{K r}\,dr$, with derivative, positivity, additivity, and doubling laws.
- `TauCeti.OrnsteinUhlenbeck.weightedRealMeasure`,
  `TauCeti.OrnsteinUhlenbeck.weightedEuclideanMeasure`: Lebesgue measure weighted by
  $e^{-f(x)}$ on $\mathbb{R}$ and on `EuclideanSpace ℝ (Fin n)`, with $\sigma$-finiteness,
  finiteness for $k > 0$, infinite mass at $k = 0$, and product decomposition.
- `TauCeti.OrnsteinUhlenbeck.ouMean`, `TauCeti.OrnsteinUhlenbeck.ouVar`,
  `TauCeti.OrnsteinUhlenbeck.ouKernelMeasure`, `TauCeti.OrnsteinUhlenbeck.ouHeatKernel`:
  transition mean, variance, Gaussian law, and symmetric heat kernel density with respect to
  `weightedRealMeasure`, satisfying symmetry (`ouHeatKernel_symm`), unit integral
  (`integral_ouHeatKernel_eq_one`), Mehler and drifted-heat specializations
  (`ouHeatKernel_neg_two_eq_mehler`, `ouHeatKernel_zero_eq`), and Chapman–Kolmogorov
  composition (`ouHeatKernel_chapmanKolmogorov`).
- `TauCeti.OrnsteinUhlenbeck.wassersteinEDist_ouKernelMeasure_eq`,
  `TauCeti.OrnsteinUhlenbeck.ouEuclideanMean`,
  `TauCeti.OrnsteinUhlenbeck.ouEuclideanKernelMeasure`,
  `TauCeti.OrnsteinUhlenbeck.wassersteinEDist_ouEuclideanKernelMeasure_eq`: exact
  $W_p$-Wasserstein contraction identity for all $p \in [1, \infty]$ in $1$ and $n$ dimensions.
- `TauCeti.OrnsteinUhlenbeck.ouHeatKernel_zero_diag`,
  `TauCeti.OrnsteinUhlenbeck.ouHeatKernel_zero_L2_sq`,
  `TauCeti.OrnsteinUhlenbeck.not_ultracontractive_weightedRealMeasure_drift`,
  `TauCeti.OrnsteinUhlenbeck.not_eLpNorm_ultracontractive_weightedRealMeasure_drift`: sharp
  non-ultracontractivity counterexamples for the drifted $k = 0$ measure.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace TauCeti.OrnsteinUhlenbeck

/-! ### Singularity-free exponential integral -/

section ExpIntegral

/-- The singularity-free exponential integral $I_K(t) = \int_0^t e^{K r}\,dr$, defined without
division by zero at $K = 0$. -/
def expIntegral (K t : ℝ) : ℝ :=
  if K = 0 then t else (Real.exp (K * t) - 1) / K

/-- Definitional unfolding of `expIntegral`. -/
theorem expIntegral_def (K t : ℝ) :
    expIntegral K t = if K = 0 then t else (Real.exp (K * t) - 1) / K := (rfl)

@[simp]
theorem expIntegral_zero_left (t : ℝ) : expIntegral 0 t = t := by simp [expIntegral]

@[simp]
theorem expIntegral_zero_right (K : ℝ) : expIntegral K 0 = 0 := by
  by_cases hK : K = 0 <;> simp [expIntegral, hK]

theorem expIntegral_of_ne_zero {K : ℝ} (hK : K ≠ 0) (t : ℝ) :
    expIntegral K t = (Real.exp (K * t) - 1) / K := by simp [expIntegral, hK]

/-- Multiplying `expIntegral K t` by `K` clears the denominator for all `K`, including `K = 0`. -/
theorem mul_expIntegral (K t : ℝ) : K * expIntegral K t = Real.exp (K * t) - 1 := by
  by_cases hK : K = 0
  · simp [hK]
  · rw [expIntegral_of_ne_zero hK, mul_div_cancel₀ _ hK]

/-- `expIntegral K t` equals the interval integral $\int_0^t e^{K r}\,dr$. -/
theorem expIntegral_eq_intervalIntegral (K t : ℝ) :
    expIntegral K t = ∫ r in (0 : ℝ)..t, Real.exp (K * r) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ Real.exp (K * x) / K) (Real.exp (K * r)) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ K * x) K r := by
        simpa using (hasDerivAt_id r).const_mul K
      simpa [mul_div_cancel_right₀ _ hK] using h1.exp.div_const K
    have hint : IntervalIntegrable (fun r : ℝ ↦ Real.exp (K * r)) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, expIntegral_of_ne_zero hK]
    simp [sub_div]

/-- For `t > 0`, `expIntegral K t` is strictly positive for every `K : ℝ`. -/
theorem expIntegral_pos {K t : ℝ} (ht : 0 < t) : 0 < expIntegral K t := by
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · rw [expIntegral_of_ne_zero hK.ne]
    exact div_pos_of_neg_of_neg
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hK ht))) hK
  · simpa using ht
  · rw [expIntegral_of_ne_zero hK.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hK ht))) hK

/-- For `t ≥ 0`, `expIntegral K t` is nonnegative for every `K : ℝ`. -/
theorem expIntegral_nonneg {K t : ℝ} (ht : 0 ≤ t) : 0 ≤ expIntegral K t := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp
  · exact (expIntegral_pos ht').le

/-- The time derivative of `expIntegral K` at `t` is `Real.exp (K * t)`. -/
theorem hasDerivAt_expIntegral (K t : ℝ) :
    HasDerivAt (expIntegral K) (Real.exp (K * t)) t := by
  by_cases hK : K = 0
  · subst hK
    have hfun : expIntegral 0 = id := by ext r; simp
    rw [hfun]; simpa using hasDerivAt_id t
  · have hfun : expIntegral K = fun r ↦ (Real.exp (K * r) - 1) / K := by
      ext r; exact expIntegral_of_ne_zero hK r
    rw [hfun]
    have h1 : HasDerivAt (fun r : ℝ ↦ K * r) K t := by
      simpa using (hasDerivAt_id t).const_mul K
    simpa [mul_div_cancel_right₀ _ hK] using (h1.exp.sub_const 1).div_const K

theorem differentiable_expIntegral (K : ℝ) : Differentiable ℝ (expIntegral K) :=
  fun t ↦ (hasDerivAt_expIntegral K t).differentiableAt

theorem continuous_expIntegral (K : ℝ) : Continuous (expIntegral K) :=
  (differentiable_expIntegral K).continuous

/-- Sign reflection identity: `e^{-K t} I_K(t) = I_{-K}(t)`. -/
theorem exp_neg_mul_expIntegral (K t : ℝ) :
    Real.exp (-K * t) * expIntegral K t = expIntegral (-K) t := by
  by_cases hK : K = 0
  · subst hK; simp
  · rw [expIntegral_of_ne_zero hK, expIntegral_of_ne_zero (neg_ne_zero.mpr hK)]
    have h1 : Real.exp (-(K * t)) * Real.exp (K * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show -K * t = -(K * t) by ring]
    field_simp [hK]
    linarith

/-- Cocycle / additivity law for `expIntegral`. -/
theorem expIntegral_add (K t s : ℝ) :
    expIntegral K (t + s) = expIntegral K t + Real.exp (K * t) * expIntegral K s := by
  by_cases hK : K = 0
  · subst hK; simp
  · rw [expIntegral_of_ne_zero hK, expIntegral_of_ne_zero hK, expIntegral_of_ne_zero hK]
    have h1 : Real.exp (K * (t + s)) = Real.exp (K * t) * Real.exp (K * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]; field_simp [hK]; ring

/-- Doubling identity connecting `2 * I_{-2K}(t)` and `I_{-K}(t)`. -/
theorem two_mul_expIntegral_neg_two_mul (K t : ℝ) :
    2 * expIntegral (-2 * K) t = expIntegral (-K) t * (1 + Real.exp (-K * t)) := by
  by_cases hK : K = 0
  · subst hK; simp; ring
  · have hK2 : -2 * K ≠ 0 := mul_ne_zero (by norm_num) hK
    rw [expIntegral_of_ne_zero hK2, expIntegral_of_ne_zero (neg_ne_zero.mpr hK)]
    have hsq : Real.exp (-2 * K * t) = Real.exp (-K * t) * Real.exp (-K * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsq]; field_simp [hK]; ring

/-- Variance-contraction identity `1 - K * (2 * I_{-2K}(t)) = e^{-2 K t}`. -/
theorem one_sub_mul_two_mul_expIntegral (K t : ℝ) :
    1 - K * (2 * expIntegral (-2 * K) t) = Real.exp (-2 * K * t) := by
  have h := mul_expIntegral (-2 * K) t
  linarith

end ExpIntegral

/-! ### Weighted Lebesgue measures -/

section WeightedMeasure

/-- Lebesgue measure on `ℝ` weighted by `x ↦ exp (-((k / 2) * x ^ 2 + a * x))`. -/
def weightedRealMeasure (k a : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-((k / 2) * x ^ 2 + a * x)))

/-- Definitional unfolding of `weightedRealMeasure`. -/
theorem weightedRealMeasure_def (k a : ℝ) :
    weightedRealMeasure k a =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-((k / 2) * x ^ 2 + a * x))) := (rfl)

/-- `weightedRealMeasure k a` is `σ`-finite for all real parameters `k, a`. -/
@[instance]
theorem sigmaFinite_weightedRealMeasure (k a : ℝ) : SigmaFinite (weightedRealMeasure k a) := by
  rw [weightedRealMeasure_def]
  infer_instance

/-- Total mass of `weightedRealMeasure k a` when `k > 0`. -/
theorem weightedRealMeasure_univ_of_pos {k : ℝ} (hk : 0 < k) (a : ℝ) :
    weightedRealMeasure k a Set.univ =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / k) * Real.exp (a ^ 2 / (2 * k))) := by
  rw [weightedRealMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hrewrite : ∀ x : ℝ,
      Real.exp (-((k / 2) * x ^ 2 + a * x)) =
        Real.exp (a ^ 2 / (2 * k)) * Real.exp (-(k / 2) * (x + a / k) ^ 2) := fun x ↦ by
    rw [← Real.exp_add]; congr 1; field_simp [hk.ne']; ring
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-((k / 2) * x ^ 2 + a * x))) volume := by
    simp_rw [hrewrite]
    exact ((integrable_exp_neg_mul_sq (by linarith : 0 < k / 2)).comp_add_right (a / k)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  congr 1
  simp_rw [hrewrite]
  rw [integral_const_mul,
    integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-(k / 2) * x ^ 2)) (a / k),
    integral_gaussian (k / 2), show Real.pi / (k / 2) = 2 * Real.pi / k by field_simp [hk.ne'],
    mul_comm]

/-- For `k > 0`, `weightedRealMeasure k a` is a finite measure. -/
theorem isFiniteMeasure_weightedRealMeasure {k : ℝ} (hk : 0 < k) (a : ℝ) :
    IsFiniteMeasure (weightedRealMeasure k a) where
  measure_univ_lt_top := by
    rw [weightedRealMeasure_univ_of_pos hk a]
    exact ENNReal.ofReal_lt_top

/-- When `k = 0`, `weightedRealMeasure 0 a` has infinite total mass for every `a : ℝ`. -/
theorem weightedRealMeasure_univ_eq_top_of_zero (a : ℝ) :
    weightedRealMeasure 0 a Set.univ = ⊤ := by
  rw [weightedRealMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rcases le_or_gt a 0 with ha | ha
  · refine top_unique (le_trans ?_ (setLIntegral_le_lintegral (Ici (0 : ℝ)) _))
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Ici (0 : ℝ), (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-((0 / 2) * x ^ 2 + a * x))) :=
        setLIntegral_mono' measurableSet_Ici fun x hx ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by have : 0 ≤ x := hx; nlinarith))
  · refine top_unique (le_trans ?_ (setLIntegral_le_lintegral (Iic (0 : ℝ)) _))
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Iic (0 : ℝ), (1 : ℝ≥0∞) := by simp
      _ ≤ ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-((0 / 2) * x ^ 2 + a * x))) :=
        setLIntegral_mono' measurableSet_Iic fun x hx ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by have : x ≤ 0 := hx; nlinarith))

/-- Lebesgue measure on `EuclideanSpace ℝ (Fin n)` weighted by
`x ↦ exp (-((k / 2) * ‖x‖ ^ 2 + ⟪a, x⟫))`. -/
def weightedEuclideanMeasure {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-((k / 2) * ‖x‖ ^ 2 + ⟪a, x⟫)))

/-- Definitional unfolding of `weightedEuclideanMeasure`. -/
theorem weightedEuclideanMeasure_def {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    weightedEuclideanMeasure k a =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-((k / 2) * ‖x‖ ^ 2 + ⟪a, x⟫))) :=
  (rfl)

/-- `weightedEuclideanMeasure k a` is `σ`-finite for all `n`, `k`, and `a`. -/
instance instSigmaFiniteWeightedEuclideanMeasure {n : ℕ} (k : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : SigmaFinite (weightedEuclideanMeasure k a) := by
  rw [weightedEuclideanMeasure_def]
  infer_instance

/-- Tonelli's theorem for a product of `ℝ≥0∞`-valued measurable coordinate functions on
`Fin n → ℝ` with Lebesgue product measure. -/
private theorem lintegral_fin_prod_eq_prod {n : ℕ} {f : Fin n → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, f i (x i) ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) =
      ∏ i : Fin n, ∫⁻ r : ℝ, f i r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hfun : (fun p : ℝ × (Fin n → ℝ) ↦
        ∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p) i)) =
        fun p ↦ f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
      ext p
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.prod_univ_succ]
    have hg : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, f j.succ (y j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    rw [hfun, lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable,
      ih (fun j ↦ hf j.succ), Fin.prod_univ_succ]

/-- `weightedEuclideanMeasure k a` is the pushforward along `MeasurableEquiv.toLp 2` of the
product of the coordinate measures `weightedRealMeasure k (a i)`. -/
theorem weightedEuclideanMeasure_eq_map_pi {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    weightedEuclideanMeasure k a =
      (Measure.pi fun i : Fin n ↦ weightedRealMeasure k (a i)).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  let w : Fin n → ℝ → ℝ≥0∞ :=
    fun i r ↦ ENNReal.ofReal (Real.exp (-((k / 2) * r ^ 2 + a i * r)))
  have hw_meas : ∀ i : Fin n, Measurable (w i) := fun _ ↦ by fun_prop
  have hpi : (Measure.pi fun i : Fin n ↦ weightedRealMeasure k (a i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x ↦ ∏ i : Fin n, w i (x i)) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : ∀ x : Fin n → ℝ,
        (Set.univ.pi s).indicator (fun y ↦ ∏ i : Fin n, w i (y i)) x =
          ∏ i : Fin n, (s i).indicator (w i) (x i) := fun x ↦ by
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
      · rw [Set.indicator_of_notMem hx]
        have : ∃ i : Fin n, x i ∉ s i := by
          by_contra hall; push Not at hall; exact hx fun i _ ↦ hall i
        rcases this with ⟨i, hi⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
    simp_rw [hind]
    rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)
      from rfl, lintegral_fin_prod_eq_prod fun i ↦ (hw_meas i).indicator (hs i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [lintegral_indicator (hs i), weightedRealMeasure_def, withDensity_apply _ (hs i)]
  have hdens : ∀ x : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (-((k / 2) * ‖e x‖ ^ 2 + ⟪a, e x⟫))) = ∏ i : Fin n, w i (x i) := by
    intro x
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hex : (e x).ofLp i = x i := rfl
    rw [hex]
    ring
  rw [hpi]
  ext s hs
  rw [weightedEuclideanMeasure_def, withDensity_apply _ hs,
    Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    ← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding _ s]
  exact setLIntegral_congr_fun (e.measurable hs) fun x _ ↦ hdens x

/-- For `k > 0`, `weightedEuclideanMeasure k a` is a finite measure. -/
theorem isFiniteMeasure_weightedEuclideanMeasure {n : ℕ} {k : ℝ} (hk : 0 < k)
    (a : EuclideanSpace ℝ (Fin n)) : IsFiniteMeasure (weightedEuclideanMeasure k a) := by
  have : ∀ i : Fin n, IsFiniteMeasure (weightedRealMeasure k (a i)) :=
    fun i ↦ isFiniteMeasure_weightedRealMeasure hk (a i)
  rw [weightedEuclideanMeasure_eq_map_pi]
  infer_instance

end WeightedMeasure

/-! ### General Ornstein–Uhlenbeck transition kernel on `ℝ` -/

section OUKernel1D

/-- Transition mean of the general Ornstein–Uhlenbeck semigroup associated with
`Δ_f u = u'' - (k x + a) u'`. -/
def ouMean (k a t x : ℝ) : ℝ :=
  Real.exp (-k * t) * x - a * expIntegral (-k) t

/-- Definitional unfolding of `ouMean`. -/
theorem ouMean_def (k a t x : ℝ) :
    ouMean k a t x = Real.exp (-k * t) * x - a * expIntegral (-k) t := (rfl)

@[simp]
theorem ouMean_zero_time (k a x : ℝ) : ouMean k a 0 x = x := by simp [ouMean]

theorem ouMean_zero_param (a t x : ℝ) : ouMean 0 a t x = x - a * t := by simp [ouMean]

/-- Difference of transition means: `ouMean k a t y - ouMean k a t x = e^{-k t} (y - x)`. -/
theorem ouMean_sub (k a t x y : ℝ) :
    ouMean k a t y - ouMean k a t x = Real.exp (-k * t) * (y - x) := by
  simp only [ouMean]; ring

/-- Semigroup composition identity for `ouMean`. -/
theorem ouMean_comp (k a s t x : ℝ) :
    ouMean k a t (ouMean k a s x) = ouMean k a (s + t) x := by
  simp only [ouMean]
  rw [add_comm s t, expIntegral_add (-k) t s]
  have hexp : Real.exp (-k * t) * Real.exp (-k * s) = Real.exp (-k * (t + s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_sub, ← mul_assoc, hexp]; ring

/-- Transition variance `2 * I_{-2k}(t)` of the general Ornstein–Uhlenbeck semigroup. -/
def ouVar (k t : ℝ) : ℝ :=
  2 * expIntegral (-2 * k) t

/-- Definitional unfolding of `ouVar`. -/
theorem ouVar_def (k t : ℝ) : ouVar k t = 2 * expIntegral (-2 * k) t := (rfl)

@[simp]
theorem ouVar_zero_time (k : ℝ) : ouVar k 0 = 0 := by simp [ouVar]

theorem ouVar_zero_param (t : ℝ) : ouVar 0 t = 2 * t := by simp [ouVar]

theorem ouVar_pos {k t : ℝ} (ht : 0 < t) : 0 < ouVar k t := by
  rw [ouVar_def]; exact mul_pos two_pos (expIntegral_pos ht)

theorem ouVar_nonneg {k t : ℝ} (ht : 0 ≤ t) : 0 ≤ ouVar k t := by
  rw [ouVar_def]; exact mul_nonneg zero_le_two (expIntegral_nonneg ht)

theorem ouVar_toNNReal_ne_zero {k t : ℝ} (ht : 0 < t) : (ouVar k t).toNNReal ≠ 0 := by
  rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact ouVar_pos ht

/-- Semigroup variance additivity: `v(s + t) = e^{-2 k t} v(s) + v(t)`. -/
theorem ouVar_add (k s t : ℝ) :
    ouVar k (s + t) = Real.exp (-2 * k * t) * ouVar k s + ouVar k t := by
  rw [ouVar_def, ouVar_def, ouVar_def, add_comm s t, expIntegral_add (-2 * k) t s]; ring

/-- Gaussian transition probability measure of the 1D Ornstein–Uhlenbeck semigroup. -/
def ouKernelMeasure (k a t x : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (ouMean k a t x) (ouVar k t).toNNReal

/-- Definitional unfolding of `ouKernelMeasure`. -/
theorem ouKernelMeasure_def (k a t x : ℝ) :
    ouKernelMeasure k a t x =
      ProbabilityTheory.gaussianReal (ouMean k a t x) (ouVar k t).toNNReal := (rfl)

/-- `ouKernelMeasure k a t x` is a probability measure for all `k, a, t, x : ℝ`. -/
instance instIsProbabilityMeasureOuKernelMeasure (k a t x : ℝ) :
    IsProbabilityMeasure (ouKernelMeasure k a t x) := by
  rw [ouKernelMeasure_def]; infer_instance

/-- Shifting the starting point translates the Ornstein–Uhlenbeck transition law by
`ouMean k a t y - ouMean k a t x`. -/
theorem ouKernelMeasure_eq_map_add (k a t x y : ℝ) :
    ouKernelMeasure k a t y =
      (ouKernelMeasure k a t x).map (· + (ouMean k a t y - ouMean k a t x)) := by
  rw [ouKernelMeasure_def, ouKernelMeasure_def, gaussianReal_map_add_const]; congr 1; ring

/-- The expectation of the identity under `ouKernelMeasure k a t x` is `ouMean k a t x`. -/
theorem integral_id_ouKernelMeasure (k a t x : ℝ) :
    ∫ y, y ∂(ouKernelMeasure k a t x) = ouMean k a t x := by
  rw [ouKernelMeasure_def, integral_id_gaussianReal]

/-- The Ornstein–Uhlenbeck heat kernel density with respect to `weightedRealMeasure k a`. -/
def ouHeatKernel (k a t x y : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (ouMean k a t x) (ouVar k t).toNNReal y *
    Real.exp ((k / 2) * y ^ 2 + a * y)

/-- Definitional unfolding of `ouHeatKernel`. -/
theorem ouHeatKernel_def (k a t x y : ℝ) :
    ouHeatKernel k a t x y =
      ProbabilityTheory.gaussianPDFReal (ouMean k a t x) (ouVar k t).toNNReal y *
        Real.exp ((k / 2) * y ^ 2 + a * y) := (rfl)

/-- For `t > 0`, `ouHeatKernel k a t x y` is strictly positive everywhere. -/
theorem ouHeatKernel_pos {k a t x y : ℝ} (ht : 0 < t) : 0 < ouHeatKernel k a t x y := by
  rw [ouHeatKernel_def]
  exact mul_pos (gaussianPDFReal_pos _ _ _ (ouVar_toNNReal_ne_zero ht)) (Real.exp_pos _)

/-- `ouHeatKernel k a t x y` is always nonnegative. -/
theorem ouHeatKernel_nonneg (k a t x y : ℝ) : 0 ≤ ouHeatKernel k a t x y := by
  rw [ouHeatKernel_def]
  exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le

theorem measurable_ouHeatKernel (k a t x : ℝ) : Measurable (ouHeatKernel k a t x) := by
  change Measurable fun y ↦ gaussianPDFReal (ouMean k a t x) (ouVar k t).toNNReal y *
    Real.exp ((k / 2) * y ^ 2 + a * y)
  fun_prop

/-- **Symmetry of the general Ornstein–Uhlenbeck heat kernel.** For all `k, a, x, y : ℝ` and
`t > 0`, `ouHeatKernel k a t x y = ouHeatKernel k a t y x`. -/
theorem ouHeatKernel_symm {t : ℝ} (ht : 0 < t) (k a x y : ℝ) :
    ouHeatKernel k a t x y = ouHeatKernel k a t y x := by
  have hv : 0 < ouVar k t := ouVar_pos ht
  have hv_coe : ((ouVar k t).toNNReal : ℝ) = ouVar k t := Real.coe_toNNReal _ hv.le
  rw [ouHeatKernel_def, ouHeatKernel_def, gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [hv_coe, mul_assoc _ (Real.exp _), ← Real.exp_add, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 2
  have h1 : 1 - k * ouVar k t = Real.exp (-2 * k * t) := one_sub_mul_two_mul_expIntegral k t
  have h2 : ouVar k t = expIntegral (-k) t * (1 + Real.exp (-k * t)) :=
    two_mul_expIntegral_neg_two_mul k t
  have hsq : Real.exp (-k * t) ^ 2 = Real.exp (-2 * k * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [ouMean_def, ouMean_def]
  have hnum : -(y - (Real.exp (-k * t) * x - a * expIntegral (-k) t)) ^ 2 +
      2 * ouVar k t * ((k / 2) * y ^ 2 + a * y) =
      -(x - (Real.exp (-k * t) * y - a * expIntegral (-k) t)) ^ 2 +
        2 * ouVar k t * ((k / 2) * x ^ 2 + a * x) := by
    linear_combination (y ^ 2 - x ^ 2) * (hsq - h1) + 2 * a * (y - x) * h2
  have hden : 2 * ouVar k t ≠ 0 := mul_ne_zero two_ne_zero hv.ne'
  rw [div_add' _ _ _ hden, div_add' _ _ _ hden]
  congr 1
  linear_combination hnum

/-- For `t > 0`, the Ornstein–Uhlenbeck transition law has density `ouHeatKernel k a t x` with
respect to `weightedRealMeasure k a`. -/
theorem ouKernelMeasure_eq_withDensity {t : ℝ} (ht : 0 < t) (k a x : ℝ) :
    ouKernelMeasure k a t x =
      (weightedRealMeasure k a).withDensity fun y ↦ ENNReal.ofReal (ouHeatKernel k a t x y) := by
  have hv : (ouVar k t).toNNReal ≠ 0 := ouVar_toNNReal_ne_zero ht
  rw [ouKernelMeasure_def, gaussianReal_of_var_ne_zero _ hv, weightedRealMeasure_def,
    ← withDensity_mul volume (by fun_prop)
      (Measurable.ennreal_ofReal (measurable_ouHeatKernel k a t x))]
  congr 1
  ext y
  rw [gaussianPDF_def, Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ouHeatKernel_def]
  have hmul : Real.exp (-((k / 2) * y ^ 2 + a * y)) *
      (gaussianPDFReal (ouMean k a t x) (ouVar k t).toNNReal y *
        Real.exp ((k / 2) * y ^ 2 + a * y)) =
      gaussianPDFReal (ouMean k a t x) (ouVar k t).toNNReal y := by
    calc _ = gaussianPDFReal (ouMean k a t x) (ouVar k t).toNNReal y *
          (Real.exp (-((k / 2) * y ^ 2 + a * y)) * Real.exp ((k / 2) * y ^ 2 + a * y)) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hmul]

/-- Total integral of the Ornstein–Uhlenbeck heat kernel against `weightedRealMeasure k a` is
`1`. -/
theorem integral_ouHeatKernel_eq_one {t : ℝ} (ht : 0 < t) (k a x : ℝ) :
    ∫ y, ouHeatKernel k a t x y ∂(weightedRealMeasure k a) = 1 := by
  rw [weightedRealMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun y : ℝ ↦
      (ENNReal.ofReal (Real.exp (-((k / 2) * y ^ 2 + a * y)))).toReal • ouHeatKernel k a t x y) =
      gaussianPDFReal (ouMean k a t x) (ouVar k t).toNNReal := by
    ext y
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ouHeatKernel_def]
    calc _ = gaussianPDFReal (ouMean k a t x) (ouVar k t).toNNReal y *
          (Real.exp (-((k / 2) * y ^ 2 + a * y)) * Real.exp ((k / 2) * y ^ 2 + a * y)) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [heq]
  exact integral_gaussianPDFReal_eq_one _ (ouVar_toNNReal_ne_zero ht)

/-- Specialization to the classical Mehler kernel at `k = -2, a = 0`. -/
theorem ouHeatKernel_neg_two_eq_mehler {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ouHeatKernel (-2) 0 t x y =
      (2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 / 2 : ℝ)) *
        Real.exp ((2 * x * y * Real.exp (-2 * t) - x ^ 2 - y ^ 2) /
          (1 - Real.exp (-4 * t)) - t) := by
  have hv : ouVar (-2) t = (Real.exp (4 * t) - 1) / 2 := by
    rw [ouVar_def, show (-2 : ℝ) * (-2) = 4 by norm_num,
      expIntegral_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0)]; ring
  have he4_pos : 0 < Real.exp (4 * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hv_coe : ((ouVar (-2) t).toNNReal : ℝ) = (Real.exp (4 * t) - 1) / 2 := by
    rw [Real.coe_toNNReal _ (ouVar_pos ht).le, hv]
  have hm : ouMean (-2) 0 t x = Real.exp (2 * t) * x := by rw [ouMean_def]; ring_nf
  have hsinh : 2 * Real.pi * Real.sinh (2 * t) =
      Real.pi * (Real.exp (4 * t) - 1) * Real.exp (-t) ^ 2 := by
    rw [Real.sinh_eq, sq, ← Real.exp_add, show -t + -t = -(2 * t) by ring]
    have hmul : Real.exp (4 * t) * Real.exp (-(2 * t)) = Real.exp (2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : 2 * Real.pi * ((Real.exp (2 * t) - Real.exp (-(2 * t))) / 2) =
        Real.pi * Real.exp (2 * t) - Real.pi * Real.exp (-(2 * t)) := by ring
    rw [h1, ← hmul]; ring
  rw [ouHeatKernel_def, gaussianPDFReal_def]
  dsimp only
  rw [hv_coe, hm, mul_assoc _ (Real.exp _), ← Real.exp_add]
  have hpref : (Real.sqrt (2 * Real.pi * ((Real.exp (4 * t) - 1) / 2)))⁻¹ =
      (2 * Real.pi * Real.sinh (2 * t)) ^ (-(1 / 2 : ℝ)) * Real.exp (-t) := by
    have hsq : Real.sqrt (Real.pi * (Real.exp (4 * t) - 1) * Real.exp (-t) ^ 2) =
        Real.sqrt (Real.pi * (Real.exp (4 * t) - 1)) * Real.exp (-t) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * (Real.exp (4 * t) - 1)),
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [show 2 * Real.pi * ((Real.exp (4 * t) - 1) / 2) = Real.pi * (Real.exp (4 * t) - 1) by ring,
      hsinh, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, hsq, mul_inv, mul_assoc,
      inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]
  rw [hpref, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 2
  have hinv : Real.exp (-4 * t) * Real.exp (4 * t) = 1 := by
    rw [← Real.exp_add, show -4 * t + 4 * t = 0 by ring, Real.exp_zero]
  have he2 : Real.exp (2 * t) ^ 2 = Real.exp (4 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hem2 : Real.exp (-4 * t) * Real.exp (2 * t) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsub : -(y - Real.exp (2 * t) * x) ^ 2 / (2 * ((Real.exp (4 * t) - 1) / 2)) +
      ((-2 : ℝ) / 2 * y ^ 2 + 0 * y) =
      (2 * x * y * Real.exp (-2 * t) - x ^ 2 - y ^ 2) / (1 - Real.exp (-4 * t)) := by
    calc _ = (2 * x * y * Real.exp (2 * t) - Real.exp (4 * t) * x ^ 2 - Real.exp (4 * t) * y ^ 2) /
          (Real.exp (4 * t) - 1) := by
          rw [show 2 * ((Real.exp (4 * t) - 1) / 2) = Real.exp (4 * t) - 1 by ring,
            div_add' _ _ _ he4_pos.ne']
          congr 1
          linear_combination -x ^ 2 * he2
      _ = (Real.exp (-4 * t) *
            (2 * x * y * Real.exp (2 * t) - Real.exp (4 * t) * x ^ 2 - Real.exp (4 * t) * y ^ 2)) /
          (Real.exp (-4 * t) * (Real.exp (4 * t) - 1)) :=
          (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm
      _ = (2 * x * y * Real.exp (-2 * t) - x ^ 2 - y ^ 2) / (1 - Real.exp (-4 * t)) := by
          congr 1
          · linear_combination 2 * x * y * hem2 - (x ^ 2 + y ^ 2) * hinv
          · linear_combination hinv
  linarith

/-- Specialization to the drifted heat kernel at `k = 0`. -/
theorem ouHeatKernel_zero_eq {t : ℝ} (ht : 0 < t) (a x y : ℝ) :
    ouHeatKernel 0 a t x y =
      (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(x - y) ^ 2 / (4 * t) - a ^ 2 * t / 4 + a * (x + y) / 2) := by
  have hv_coe : ((ouVar 0 t).toNNReal : ℝ) = 2 * t := by
    rw [Real.coe_toNNReal _ (ouVar_pos ht).le, ouVar_zero_param]
  rw [ouHeatKernel_def, gaussianPDFReal_def]
  dsimp only
  rw [hv_coe, ouMean_zero_param, mul_assoc _ (Real.exp _), ← Real.exp_add]
  rw [show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring,
    show (Real.sqrt (4 * Real.pi * t))⁻¹ = (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]]
  congr 2
  field_simp [ht.ne']
  ring

/-- Helper Gaussian convolution identity: integrating the product of a Gaussian density in `z`
with an affine-shifted Gaussian density in `y` yields the convolved Gaussian density. -/
private theorem integral_gaussianPDFReal_mul_affine {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (α μ₁ c y : ℝ) :
    ∫ z : ℝ,
      gaussianPDFReal μ₁ v₁.toNNReal z * gaussianPDFReal (α * z + c) v₂.toNNReal y =
      gaussianPDFReal (α * μ₁ + c) (α ^ 2 * v₁ + v₂).toNNReal y := by
  have hv₃ : 0 < α ^ 2 * v₁ + v₂ := by positivity
  set v₃ : ℝ := α ^ 2 * v₁ + v₂
  set z₀ : ℝ := (v₂ * μ₁ + α * v₁ * (y - c)) / v₃
  set A : ℝ := v₃ / (2 * v₁ * v₂)
  have hquad : ∀ z : ℝ,
      -(z - μ₁) ^ 2 / (2 * v₁) + -(y - (α * z + c)) ^ 2 / (2 * v₂) =
        -A * (z - z₀) ^ 2 + -(y - (α * μ₁ + c)) ^ 2 / (2 * v₃) := fun z ↦ by
    simp only [A, z₀, v₃]; field_simp [hv₁.ne', hv₂.ne', hv₃.ne']; ring
  simp_rw [gaussianPDFReal_def]
  rw [Real.coe_toNNReal _ hv₁.le, Real.coe_toNNReal _ hv₂.le, Real.coe_toNNReal _ hv₃.le]
  have hfun : (fun z : ℝ ↦
      ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * Real.exp (-(z - μ₁) ^ 2 / (2 * v₁))) *
        ((Real.sqrt (2 * Real.pi * v₂))⁻¹ * Real.exp (-(y - (α * z + c)) ^ 2 / (2 * v₂)))) =
      fun z : ℝ ↦
        ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ *
          Real.exp (-(y - (α * μ₁ + c)) ^ 2 / (2 * v₃))) *
          Real.exp (-A * (z - z₀) ^ 2) := by
    ext z
    have hmul : Real.exp (-(z - μ₁) ^ 2 / (2 * v₁)) *
        Real.exp (-(y - (α * z + c)) ^ 2 / (2 * v₂)) =
        Real.exp (-(y - (α * μ₁ + c)) ^ 2 / (2 * v₃)) * Real.exp (-A * (z - z₀) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, hquad z, add_comm]
    calc _ = ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹) *
          (Real.exp (-(z - μ₁) ^ 2 / (2 * v₁)) *
            Real.exp (-(y - (α * z + c)) ^ 2 / (2 * v₂))) := by ring
      _ = _ := by rw [hmul]; ring
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun z : ℝ ↦ Real.exp (-A * z ^ 2)) z₀, integral_gaussian A]
  have hsqrt : (Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ *
      Real.sqrt (Real.pi / A) = (Real.sqrt (2 * Real.pi * v₃))⁻¹ := by
    have hpi : Real.pi / A = 2 * Real.pi * v₁ * v₂ / v₃ := by
      simp only [A]; field_simp [hv₁.ne', hv₂.ne', hv₃.ne']
    rw [hpi, Real.sqrt_div (by positivity), ← mul_inv, ← Real.sqrt_mul (by positivity)]
    have hsq1 : Real.sqrt (2 * Real.pi * v₁ * (2 * Real.pi * v₂)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * v₁ * v₂) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [hsq1, Real.sqrt_mul (by positivity) v₃]
    have hp1 : Real.sqrt (2 * Real.pi * v₁ * v₂) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hp2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hp3 : Real.sqrt v₃ ≠ 0 := (Real.sqrt_pos.mpr hv₃).ne'
    field_simp [hp1, hp2, hp3]
  calc _ = ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ *
        Real.sqrt (Real.pi / A)) * Real.exp (-(y - (α * μ₁ + c)) ^ 2 / (2 * v₃)) := by ring
    _ = _ := by rw [hsqrt]

/-- **Chapman–Kolmogorov semigroup identity** for the general Ornstein–Uhlenbeck heat kernel. -/
theorem ouHeatKernel_chapmanKolmogorov {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (k a x y : ℝ) :
    ∫ z, ouHeatKernel k a s x z * ouHeatKernel k a t z y ∂(weightedRealMeasure k a) =
      ouHeatKernel k a (s + t) x y := by
  rw [weightedRealMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfun : (fun z : ℝ ↦
      (ENNReal.ofReal (Real.exp (-((k / 2) * z ^ 2 + a * z)))).toReal •
        (ouHeatKernel k a s x z * ouHeatKernel k a t z y)) =
      fun z : ℝ ↦
        Real.exp ((k / 2) * y ^ 2 + a * y) *
          (gaussianPDFReal (ouMean k a s x) (ouVar k s).toNNReal z *
            gaussianPDFReal (Real.exp (-k * t) * z + (-a * expIntegral (-k) t))
              (ouVar k t).toNNReal y) := by
    ext z
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ouHeatKernel_def,
      ouHeatKernel_def, show ouMean k a t z = Real.exp (-k * t) * z + (-a * expIntegral (-k) t)
        by rw [ouMean_def]; ring]
    have hcancel : Real.exp (-((k / 2) * z ^ 2 + a * z)) *
        Real.exp ((k / 2) * z ^ 2 + a * z) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc _ = (Real.exp (-((k / 2) * z ^ 2 + a * z)) * Real.exp ((k / 2) * z ^ 2 + a * z)) *
          (Real.exp ((k / 2) * y ^ 2 + a * y) *
            (gaussianPDFReal (ouMean k a s x) (ouVar k s).toNNReal z *
              gaussianPDFReal (Real.exp (-k * t) * z + -a * expIntegral (-k) t)
                (ouVar k t).toNNReal y)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  rw [hfun, integral_const_mul,
    integral_gaussianPDFReal_mul_affine (ouVar_pos hs) (ouVar_pos ht), ouHeatKernel_def]
  have hm : Real.exp (-k * t) * ouMean k a s x + -a * expIntegral (-k) t =
      ouMean k a (s + t) x := by
    rw [← ouMean_comp k a s t x, show ouMean k a t (ouMean k a s x) =
      Real.exp (-k * t) * ouMean k a s x - a * expIntegral (-k) t from rfl]
    ring
  have hv : Real.exp (-k * t) ^ 2 * ouVar k s + ouVar k t = ouVar k (s + t) := by
    rw [ouVar_add, sq, ← Real.exp_add]; congr 2; congr 1; ring
  rw [hm, hv, mul_comm]

/-- The squared $L^2(m_{k,a})$ norm of the heat kernel at time `t` equals its diagonal value
at time `2 * t`. -/
theorem integral_ouHeatKernel_sq {t : ℝ} (ht : 0 < t) (k a x : ℝ) :
    ∫ y, (ouHeatKernel k a t x y) ^ 2 ∂(weightedRealMeasure k a) =
      ouHeatKernel k a (2 * t) x x := by
  have hfun : (fun y : ℝ ↦ (ouHeatKernel k a t x y) ^ 2) =
      fun y ↦ ouHeatKernel k a t x y * ouHeatKernel k a t y x := by
    ext y; rw [sq, ouHeatKernel_symm ht k a x y]
  rw [hfun, ouHeatKernel_chapmanKolmogorov ht ht, two_mul]

end OUKernel1D

/-! ### Exact Wasserstein contraction in 1D and `EuclideanSpace ℝ (Fin n)` -/

section Wasserstein

/-- **Exact $W_p$-Wasserstein contraction in one dimension** for all $p \in [1, \infty]$
(including $p = \infty$) and all real parameters $k, a, t, x, y$. -/
theorem wassersteinEDist_ouKernelMeasure_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (k a t x y : ℝ) :
    TauCeti.wassersteinEDist p (ouKernelMeasure k a t x) (ouKernelMeasure k a t y) =
      ENNReal.ofReal (Real.exp (-k * t) * dist x y) := by
  rw [ouKernelMeasure_eq_map_add k a t x y,
    TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist hp,
    ouMean_sub, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.dist_eq, abs_sub_comm]

/-- Mean vector of the `n`-dimensional Ornstein–Uhlenbeck transition law on
`EuclideanSpace ℝ (Fin n)`. -/
def ouEuclideanMean {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Real.exp (-k * t) • x - expIntegral (-k) t • a

/-- Definitional unfolding of `ouEuclideanMean`. -/
theorem ouEuclideanMean_def {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ouEuclideanMean k a t x = Real.exp (-k * t) • x - expIntegral (-k) t • a := (rfl)

@[simp]
theorem ouEuclideanMean_apply {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ouEuclideanMean k a t x i = ouMean k (a i) t (x i) := by
  simp only [ouEuclideanMean, ouMean, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem ouEuclideanMean_sub {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ouEuclideanMean k a t y - ouEuclideanMean k a t x = Real.exp (-k * t) • (y - x) := by
  simp only [ouEuclideanMean]; module

/-- The `n`-dimensional Ornstein–Uhlenbeck transition law on `EuclideanSpace ℝ (Fin n)`,
defined as the pushforward of the product of the 1D coordinate transition laws along
`MeasurableEquiv.toLp 2`. -/
def ouEuclideanKernelMeasure {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun i : Fin n ↦ ouKernelMeasure k (a i) t (x i)).map
    (MeasurableEquiv.toLp 2 (Fin n → ℝ))

/-- Definitional unfolding of `ouEuclideanKernelMeasure`. -/
theorem ouEuclideanKernelMeasure_def {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ouEuclideanKernelMeasure k a t x =
      (Measure.pi fun i : Fin n ↦ ouKernelMeasure k (a i) t (x i)).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := (rfl)

/-- `ouEuclideanKernelMeasure k a t x` is a probability measure. -/
instance instIsProbabilityMeasureOuEuclideanKernelMeasure {n : ℕ} (k : ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (ouEuclideanKernelMeasure k a t x) := by
  rw [ouEuclideanKernelMeasure_def]; infer_instance

/-- Shifting the starting point translates `ouEuclideanKernelMeasure` by
`ouEuclideanMean k a t y - ouEuclideanMean k a t x`. -/
theorem ouEuclideanKernelMeasure_eq_map_add {n : ℕ} (k : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ouEuclideanKernelMeasure k a t y =
      (ouEuclideanKernelMeasure k a t x).map
        (· + (ouEuclideanMean k a t y - ouEuclideanMean k a t x)) := by
  let d : EuclideanSpace ℝ (Fin n) := ouEuclideanMean k a t y - ouEuclideanMean k a t x
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hcoord : ∀ i : Fin n,
      ouKernelMeasure k (a i) t (y i) =
        (ouKernelMeasure k (a i) t (x i)).map (· + d i) := fun i ↦ by
    have hdi : d i = ouMean k (a i) t (y i) - ouMean k (a i) t (x i) := by simp [d]
    rw [hdi]; exact ouKernelMeasure_eq_map_add k (a i) t (x i) (y i)
  rw [ouEuclideanKernelMeasure_def, ouEuclideanKernelMeasure_def]
  simp_rw [hcoord]
  have hshift_meas : Measurable (fun z : Fin n → ℝ ↦ fun i : Fin n ↦ z i + d.ofLp i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_add_const (d.ofLp i)).comp (measurable_pi_apply i)
  rw [← Measure.pi_map_pi (fun i ↦ (measurable_add_const (d i)).aemeasurable),
    Measure.map_map e.measurable hshift_meas,
    Measure.map_map (measurable_add_const d) e.measurable]
  congr 1

/-- **Exact $W_p$-Wasserstein contraction in `EuclideanSpace ℝ (Fin n)`** for all `n : ℕ`,
all `p ∈ [1, ∞]` (including `p = ∞`), and all `k : ℝ`, `a, x, y : EuclideanSpace ℝ (Fin n)`,
`t : ℝ`. -/
theorem wassersteinEDist_ouEuclideanKernelMeasure_eq {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (k : ℝ) (a : EuclideanSpace ℝ (Fin n)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.wassersteinEDist p (ouEuclideanKernelMeasure k a t x)
        (ouEuclideanKernelMeasure k a t y) =
      ENNReal.ofReal (Real.exp (-k * t) * dist x y) := by
  rw [ouEuclideanKernelMeasure_eq_map_add k a t x y,
    TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist hp,
    ouEuclideanMean_sub, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← dist_eq_norm, dist_comm]

end Wasserstein

/-! ### Failure of ultracontractivity at `k = 0` -/

section Counterexamples

/-- Diagonal value of the drifted heat kernel `ouHeatKernel 0 a (2 * t) x x`. -/
theorem ouHeatKernel_zero_diag {t : ℝ} (ht : 0 < t) (a x : ℝ) :
    ouHeatKernel 0 a (2 * t) x x =
      (8 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-a ^ 2 * t / 2 + a * x) := by
  rw [ouHeatKernel_zero_eq (by linarith : 0 < 2 * t) a x x]
  congr 1 <;> [congr 1; congr 1] <;> ring

/-- The squared $L^2(m_{0,a})$ norm of the drifted heat kernel equals its diagonal value
at time `2 * t`. -/
theorem ouHeatKernel_zero_L2_sq {t : ℝ} (ht : 0 < t) (a x : ℝ) :
    ∫ y, (ouHeatKernel 0 a t x y) ^ 2 ∂(weightedRealMeasure 0 a) =
      ouHeatKernel 0 a (2 * t) x x :=
  integral_ouHeatKernel_sq ht 0 a x

/-- Helper: `weightedRealMeasure 0 a` on a unit interval `[R, R + 1]` is finite and equals
`ENNReal.ofReal (∫ x in Icc R (R + 1), exp (-a * x))`. -/
private theorem weightedRealMeasure_zero_Icc_eq (a R : ℝ) :
    weightedRealMeasure 0 a (Icc R (R + 1)) =
      ENNReal.ofReal (∫ x in Icc R (R + 1), Real.exp (-a * x)) := by
  rw [weightedRealMeasure_def, withDensity_apply _ measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-((0 / 2) * x ^ 2 + a * x)))
      (Icc R (R + 1)) volume := Continuous.integrableOn_Icc (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by congr 1; ring

private theorem weightedRealMeasure_zero_Icc_ne_top (a R : ℝ) :
    weightedRealMeasure 0 a (Icc R (R + 1)) ≠ ⊤ := by
  rw [weightedRealMeasure_zero_Icc_eq]; exact ENNReal.ofReal_ne_top

/-- Two-sided mass bounds on `weightedRealMeasure 0 a` of a unit interval `[R, R + 1]`. -/
private theorem weightedRealMeasure_zero_Icc_bounds (a R : ℝ) :
    Real.exp (-|a|) * Real.exp (-a * R) ≤
        (weightedRealMeasure 0 a (Icc R (R + 1))).toReal ∧
      (weightedRealMeasure 0 a (Icc R (R + 1))).toReal ≤
        Real.exp |a| * Real.exp (-a * R) := by
  rw [weightedRealMeasure_zero_Icc_eq,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ (Real.exp_pos _).le)]
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Icc R (R + 1)) volume :=
    Continuous.integrableOn_Icc (by fun_prop)
  have hvol : volume.real (Icc R (R + 1)) = 1 := by simp [Measure.real, Real.volume_Icc]
  have hstep : ∀ x ∈ Icc R (R + 1), |a * (x - R)| ≤ |a| := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (abs_nonneg a)).trans_eq (mul_one _)
  constructor
  · have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp (-|a|) * Real.exp (-a * R))
        (Icc R (R + 1)) volume := integrableOn_const (by simp [Real.volume_Icc])
    have hle := setIntegral_mono_on hconst hint measurableSet_Icc fun x hx ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hstep x hx)).2])
    simpa [setIntegral_const, hvol] using hle
  · have hconst : IntegrableOn (fun _ : ℝ ↦ Real.exp |a| * Real.exp (-a * R))
        (Icc R (R + 1)) volume := integrableOn_const (by simp [Real.volume_Icc])
    have hle := setIntegral_mono_on hint hconst measurableSet_Icc fun x hx ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hstep x hx)).1])
    simpa [setIntegral_const, hvol] using hle

/-- Rewriting the drifted semigroup action on `1_{[R, R + 1]}` as a Gaussian integral against
Lebesgue measure. -/
private theorem drifted_semigroup_indicator_eq {t : ℝ} (ht : 0 < t) (a R x : ℝ) :
    ∫ y, ouHeatKernel 0 a t x y * (Icc R (R + 1)).indicator (1 : ℝ → ℝ) y
        ∂(weightedRealMeasure 0 a) =
      ∫ y in Icc R (R + 1),
        (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (-(y - (x - a * t)) ^ 2 / (4 * t)) := by
  have hv_coe : ((ouVar 0 t).toNNReal : ℝ) = 2 * t := by
    rw [Real.coe_toNNReal _ (ouVar_pos ht).le, ouVar_zero_param]
  rw [weightedRealMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfun : (fun y : ℝ ↦
      (ENNReal.ofReal (Real.exp (-((0 / 2) * y ^ 2 + a * y)))).toReal •
        (ouHeatKernel 0 a t x y * (Icc R (R + 1)).indicator (1 : ℝ → ℝ) y)) =
      (Icc R (R + 1)).indicator fun y : ℝ ↦
        (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (-(y - (x - a * t)) ^ 2 / (4 * t)) := by
    ext y
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ouHeatKernel_def,
      gaussianPDFReal_def]
    dsimp only
    rw [hv_coe, ouMean_zero_param]
    by_cases hy : y ∈ Icc R (R + 1)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one,
        show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring, show 2 * (2 * t) = 4 * t by ring]
      calc _ = (Real.exp (-((0 / 2) * y ^ 2 + a * y)) * Real.exp ((0 / 2) * y ^ 2 + a * y)) *
            ((Real.sqrt (4 * Real.pi * t))⁻¹ *
              Real.exp (-(y - (x - a * t)) ^ 2 / (4 * t))) := by ring
        _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]
  rw [hfun, integral_indicator measurableSet_Icc]

/-- Regularity and `L²(m_{0,a})`-integrability of the drifted semigroup applied to
`1_{[R, R + 1]}`. -/
private theorem drifted_semigroup_indicator_reg {t : ℝ} (ht : 0 < t) (a R : ℝ) :
    let m := weightedRealMeasure 0 a
    let g : ℝ → ℝ := (Icc R (R + 1)).indicator 1
    let Ptg : ℝ → ℝ := fun x ↦ ∫ y, ouHeatKernel 0 a t x y * g y ∂m
    Continuous Ptg ∧ Integrable (fun x ↦ (Ptg x) ^ 2) m := by
  intro m g Ptg
  have hPtg_eq : ∀ x, Ptg x = ∫ y in Icc R (R + 1),
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - (x - a * t)) ^ 2 / (4 * t)) :=
    drifted_semigroup_indicator_eq ht a R
  have hvol : volume.real (Icc R (R + 1)) = 1 := by simp [Measure.real, Real.volume_Icc]
  have hPtg_cont : Continuous Ptg := by
    rw [show Ptg = fun x ↦ ∫ y in Icc R (R + 1),
        (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - (x - a * t)) ^ 2 / (4 * t)) from
      funext hPtg_eq]
    refine continuous_of_dominated (bound := fun _ ↦ (Real.sqrt (4 * Real.pi * t))⁻¹)
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (fun x ↦ ae_of_all _ fun y ↦ ?_)
      (integrableOn_const (by simp [Real.volume_Icc])) (ae_of_all _ fun y ↦ by fun_prop)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : Real.exp (-(y - (x - a * t)) ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by linarith))
    simpa using mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (Real.sqrt (4 * Real.pi * t))⁻¹)
  have hPtg_ub : ∀ x : ℝ, 0 ≤ Ptg x ∧
      Ptg x ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (1 / (4 * t)) *
        Real.exp (-(x - a * t - R) ^ 2 / (8 * t)) := fun x ↦ by
    rw [hPtg_eq x]
    refine ⟨setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity, ?_⟩
    have hint1 : IntegrableOn (fun y : ℝ ↦
        (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - (x - a * t)) ^ 2 / (4 * t)))
        (Icc R (R + 1)) volume := Continuous.integrableOn_Icc (by fun_prop)
    have hint2 : IntegrableOn (fun _ : ℝ ↦
        (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (1 / (4 * t)) *
          Real.exp (-(x - a * t - R) ^ 2 / (8 * t)))
        (Icc R (R + 1)) volume := integrableOn_const (by simp [Real.volume_Icc])
    have hle := setIntegral_mono_on hint1 hint2 measurableSet_Icc fun y hy ↦ by
      rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq_b : (y - R) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ y - R := sub_nonneg.mpr hy.1
        have h2 : y - R ≤ 1 := by linarith [hy.2]
        nlinarith
      have hquad : (x - a * t - R) ^ 2 / 2 - (y - R) ^ 2 ≤ (y - (x - a * t)) ^ 2 := by
        have : (y - (x - a * t)) ^ 2 - ((x - a * t - R) ^ 2 / 2 - (y - R) ^ 2) =
            ((x - a * t - R) - 2 * (y - R)) ^ 2 / 2 := by ring
        linarith [sq_nonneg ((x - a * t - R) - 2 * (y - R))]
      rw [show -(x - a * t - R) ^ 2 / (8 * t) = -((x - a * t - R) ^ 2 / 2) / (4 * t) by ring,
        ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith : 0 ≤ 4 * t)
    simpa [setIntegral_const, hvol] using hle
  refine ⟨hPtg_cont, ?_⟩
  rw [show m = weightedRealMeasure 0 a from rfl, weightedRealMeasure_def,
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hsimp : (fun x : ℝ ↦
      (Ptg x) ^ 2 * (ENNReal.ofReal (Real.exp (-((0 / 2) * x ^ 2 + a * x)))).toReal) =
      fun x ↦ Real.exp (-a * x) * (Ptg x) ^ 2 := by
    ext x; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]; congr 2; ring
  rw [hsimp]
  set B : ℝ := ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (1 / (4 * t))) ^ 2
  have hdom : Integrable (fun x : ℝ ↦
      (B * Real.exp (a ^ 2 * t - a * (a * t + R))) *
        Real.exp (-(1 / (4 * t)) * (x - (a * t + R - 2 * a * t)) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).comp_sub_right _).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  have hsq_le : (Ptg x) ^ 2 ≤ B * Real.exp (-(x - a * t - R) ^ 2 / (4 * t)) := by
    refine (pow_le_pow_left₀ (hPtg_ub x).1 (hPtg_ub x).2 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
  refine (mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2; field_simp [ht.ne']; ring

/-- Quantitative counterexample inequality for `g = 1_{[R, R+1]}`. -/
private theorem exists_drift_counterexample_indicator {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t)
    (C : ℝ) :
    ∃ R : ℝ,
      let m := weightedRealMeasure 0 a
      let g : ℝ → ℝ := (Icc R (R + 1)).indicator 1
      let Ptg : ℝ → ℝ := fun x ↦ ∫ y, ouHeatKernel 0 a t x y * g y ∂m
      (∀ y, 0 ≤ g y) ∧ Integrable g m ∧ Continuous Ptg ∧ Integrable (fun x ↦ (Ptg x) ^ 2) m ∧
        C * (∫ y, |g y| ∂m) ^ 2 < ∫ x, (Ptg x) ^ 2 ∂m := by
  let c : ℝ := (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(1 : ℝ) / (4 * t))
  have hc_pos : 0 < c := by positivity
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by linarith [le_max_right C 0]
  let K : ℝ := c ^ 2 * Real.exp (-3 * |a| - a ^ 2 * t)
  have hK_pos : 0 < K := by positivity
  let R : ℝ := (Real.log (M / K) + 1) / a
  refine ⟨R, ?_⟩
  let m := weightedRealMeasure 0 a
  let g : ℝ → ℝ := (Icc R (R + 1)).indicator 1
  let Ptg : ℝ → ℝ := fun x ↦ ∫ y, ouHeatKernel 0 a t x y * g y ∂m
  have hg_nonneg : ∀ y, 0 ≤ g y := fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hg_int : Integrable g m :=
    (integrableOn_const (weightedRealMeasure_zero_Icc_ne_top a R)).integrable_indicator
      measurableSet_Icc
  have ⟨hPtg_cont, hPtg_sq_int⟩ := drifted_semigroup_indicator_reg ht a R
  have hvol : volume.real (Icc R (R + 1)) = 1 := by simp [Measure.real, Real.volume_Icc]
  let S : Set ℝ := Icc (R + a * t) (R + a * t + 1)
  have hpt_lb : ∀ x ∈ S, c ≤ Ptg x := fun x hx ↦ by
    dsimp only [Ptg, g, m]
    rw [drifted_semigroup_indicator_eq ht a R x]
    have hint1 : IntegrableOn (fun _ : ℝ ↦ c) (Icc R (R + 1)) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hint2 : IntegrableOn (fun y : ℝ ↦
        (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - (x - a * t)) ^ 2 / (4 * t)))
        (Icc R (R + 1)) volume := Continuous.integrableOn_Icc (by fun_prop)
    have hle := setIntegral_mono_on hint1 hint2 measurableSet_Icc fun y hy ↦ by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h1 : -1 ≤ y - (x - a * t) := by linarith [hy.1, hx.2]
      have h2 : y - (x - a * t) ≤ 1 := by linarith [hy.2, hx.1]
      have hsq : (y - (x - a * t)) ^ 2 ≤ 1 := by nlinarith
      exact div_le_div_of_nonneg_right (by linarith) (by linarith : 0 ≤ 4 * t)
    simpa [setIntegral_const, hvol] using hle
  have hL2 : c ^ 2 * Real.exp (-|a| - a ^ 2 * t) * Real.exp (-a * R) ≤ ∫ x, (Ptg x) ^ 2 ∂m := by
    calc c ^ 2 * Real.exp (-|a| - a ^ 2 * t) * Real.exp (-a * R)
        = c ^ 2 * (Real.exp (-|a|) * Real.exp (-a * (R + a * t))) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ c ^ 2 * (m S).toReal :=
          mul_le_mul_of_nonneg_left (weightedRealMeasure_zero_Icc_bounds a (R + a * t)).1
            (sq_nonneg c)
      _ = ∫ _ in S, c ^ 2 ∂m := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ ∫ x in S, (Ptg x) ^ 2 ∂m :=
          setIntegral_mono_on (integrableOn_const (weightedRealMeasure_zero_Icc_ne_top a _))
            hPtg_sq_int.integrableOn measurableSet_Icc fun x hx ↦
              pow_le_pow_left₀ hc_pos.le (hpt_lb x hx) 2
      _ ≤ ∫ x, (Ptg x) ^ 2 ∂m :=
          setIntegral_le_integral hPtg_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hL1 : ∫ y, |g y| ∂m = (m (Icc R (R + 1))).toReal := by
    have habs : (fun y ↦ |g y|) = (Icc R (R + 1)).indicator 1 :=
      funext fun y ↦ abs_of_nonneg (hg_nonneg y)
    rw [habs, integral_indicator measurableSet_Icc]
    simp [Measure.real]
  have hsq_ub : C * (∫ y, |g y| ∂m) ^ 2 ≤ M * (Real.exp |a| * Real.exp (-a * R)) ^ 2 := by
    rw [hL1]
    have h1 := mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0] : C ≤ M)
      (sq_nonneg (m (Icc R (R + 1))).toReal)
    have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg
      (weightedRealMeasure_zero_Icc_bounds a R).2 2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_pos.le)
  have hexp_aR : M < K * Real.exp (a * R) := by
    have haR : a * R = Real.log (M / K) + 1 := mul_div_cancel₀ _ ha
    have hdiv : M / K < Real.exp (a * R) := by
      rw [haR, Real.exp_add, Real.exp_log (div_pos hM_pos hK_pos)]
      nlinarith [Real.one_lt_exp_iff.mpr one_pos, div_pos hM_pos hK_pos]
    linarith [(div_lt_iff₀ hK_pos).mp hdiv, mul_comm (Real.exp (a * R)) K]
  have hstrict : M * (Real.exp |a| * Real.exp (-a * R)) ^ 2 <
      c ^ 2 * Real.exp (-|a| - a ^ 2 * t) * Real.exp (-a * R) := by
    refine (mul_lt_mul_of_pos_right hexp_aR (by positivity)).trans_eq ?_
    simp only [K, mul_pow, ← Real.exp_natCast_mul]
    rw [mul_assoc (c ^ 2), mul_assoc (c ^ 2), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      mul_assoc (c ^ 2), ← Real.exp_add]
    congr 2; push_cast; ring
  exact ⟨hg_nonneg, hg_int, hPtg_cont, hPtg_sq_int, by linarith⟩

/-- **Failure of $L^1 \to L^2$ ultracontractivity for `weightedRealMeasure 0 a`**
(integral form). Whenever `a ≠ 0` and `t > 0`, no constant `C : ℝ` bounds
$\int (P_t g)^2 \, dm_{0,a} \le C \bigl(\int |g| \, dm_{0,a}\bigr)^2$ over all nonnegative
$m_{0,a}$-integrable functions `g`. -/
theorem not_ultracontractive_weightedRealMeasure_drift {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    ¬ ∃ C : ℝ, ∀ g : ℝ → ℝ, (∀ y, 0 ≤ g y) → Integrable g (weightedRealMeasure 0 a) →
      ∫ x, (∫ y, ouHeatKernel 0 a t x y * g y ∂weightedRealMeasure 0 a) ^ 2
        ∂weightedRealMeasure 0 a ≤
        C * (∫ y, |g y| ∂weightedRealMeasure 0 a) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨R, hg_nonneg, hg_int, _, _, hgt⟩ := exists_drift_counterexample_indicator ha ht C
  exact hgt.not_ge (hC _ hg_nonneg hg_int)

/-- **Failure of $L^1 \to L^2$ ultracontractivity for `weightedRealMeasure 0 a`**
(`eLpNorm` form). Whenever `a ≠ 0` and `t > 0`, no constant `C : ℝ` bounds
`eLpNorm (P_t g) 2 m ≤ ENNReal.ofReal C * eLpNorm g 1 m` over all `m`-integrable `g`. -/
theorem not_eLpNorm_ultracontractive_weightedRealMeasure_drift {a t : ℝ} (ha : a ≠ 0)
    (ht : 0 < t) :
    ¬ ∃ C : ℝ, ∀ g : ℝ → ℝ, Integrable g (weightedRealMeasure 0 a) →
      eLpNorm (fun x ↦ ∫ y, ouHeatKernel 0 a t x y * g y ∂weightedRealMeasure 0 a) 2
          (weightedRealMeasure 0 a) ≤
        ENNReal.ofReal C * eLpNorm g 1 (weightedRealMeasure 0 a) := by
  rintro ⟨C, hC⟩
  obtain ⟨R, _, hg_int, hPtg_cont, hPtg_int, hgt⟩ :=
    exists_drift_counterexample_indicator ha ht ((max C 0) ^ 2)
  let m := weightedRealMeasure 0 a
  let g : ℝ → ℝ := (Icc R (R + 1)).indicator 1
  let Ptg : ℝ → ℝ := fun x ↦ ∫ y, ouHeatKernel 0 a t x y * g y ∂m
  have hle := hC g hg_int
  have hL1 : eLpNorm g 1 m = ENNReal.ofReal (∫ y, |g y| ∂m) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg_int.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hg_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun y ↦ Real.eNorm_eq_ofReal_abs (g y)
  have hL2 : eLpNorm Ptg 2 m ^ (2 : ℝ) = ENNReal.ofReal (∫ x, (Ptg x) ^ 2 ∂m) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hPtg_cont.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ofReal_integral_eq_lintegral_ofReal hPtg_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hC' : ENNReal.ofReal C = ENNReal.ofReal (max C 0) := by
    rcases le_or_gt C 0 with h | h <;> simp [h]
  have hpow : ENNReal.ofReal (∫ x, (Ptg x) ^ 2 ∂m) ≤
      ENNReal.ofReal ((max C 0) ^ 2 * (∫ y, |g y| ∂m) ^ 2) := by
    have h1 : eLpNorm Ptg 2 m ^ (2 : ℝ) ≤ (ENNReal.ofReal C * eLpNorm g 1 m) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hle (by norm_num)
    rw [hL2, hC', hL1, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h1
    refine h1.trans_eq ?_
    rw [ENNReal.rpow_two, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (le_max_right C 0),
      ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact hgt.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hpow)

end Counterexamples

end TauCeti.OrnsteinUhlenbeck

end
