module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Standard Gaussian Tail Bounds on Euclidean Balls

This module establishes explicit upper bounds and asymptotic limits for the standard Gaussian
measure of complements of Euclidean balls in arbitrary finite-dimensional real inner product spaces,
building on Gordon's Mills-ratio upper bound from `PaperLib.Probability.GaussianTail.MillsRatio`
and the isotropic density and product-law characterizations of `ProbabilityTheory.stdGaussian`.

In dimension $d = \dim_{\mathbb{R}} E$, projecting along an orthonormal basis reduces
$\|X\| \ge r$ (or $\|X\| > r$) to a union bound over $d$ coordinates exceeding $r / \sqrt{d}$ in
modulus, yielding the explicit Gaussian tail bound
$$
  \gamma_E\bigl(B(0, r)^c\bigr)
  \le \frac{2 d \sqrt{d}}{\sqrt{2\pi}\,r}\,\exp\!\left(-\frac{r^2}{2d}\right)
  \qquad (r > 0),
$$
including the degenerate zero-dimensional case $d = 0$ where both sides vanish. We also prove
convergence of the complement probability to $1$ as $r \to 0^+$ when `E` is nontrivial,
super-polynomial decay $r^p \gamma_E(B(0, r)^c) \to 0$ as $r \to +\infty$ for every $p \in
\mathbb{R}$, and positive and domain/dimension-sharpness witnesses on $\mathbb{R}^2$ and
$\mathbb{R}^0$.

## Main declarations

- `ProbabilityTheory.gaussianQ_lt_inv_mul_gaussianPDFReal`,
  `ProbabilityTheory.gaussianQ_lt_inv_mul_exp`,
  `ProbabilityTheory.gaussianQ_le_inv_mul_exp`: Gordon's $1/x$ Gaussian tail upper bounds on
  $(0, \infty)$ in density and explicit exponential form.
- `ProbabilityTheory.stdGaussian_compl_ball_le`,
  `ProbabilityTheory.stdGaussian_compl_closedBall_le`: upper bounds for
  `(stdGaussian E).real (Metric.ball 0 r)ᶜ` and `(stdGaussian E).real (Metric.closedBall 0 r)ᶜ`
  valid for all finite-dimensional real inner product spaces `E` and all $r > 0$.
- `ProbabilityTheory.tendsto_stdGaussian_compl_ball_nhdsGT_zero`,
  `ProbabilityTheory.tendsto_stdGaussian_compl_closedBall_nhdsGT_zero`: convergence to $1$ as
  $r \to 0^+$ under `[Nontrivial E]`.
- `ProbabilityTheory.tendsto_rpow_mul_stdGaussian_compl_ball_atTop`,
  `ProbabilityTheory.tendsto_rpow_mul_stdGaussian_compl_closedBall_atTop`: super-polynomial decay
  of $r^p \gamma_E(B(0, r)^c)$ and $r^p \gamma_E(\overline{B}(0, r)^c)$ as $r \to +\infty$ for
  every $p \in \mathbb{R}$.
- `ProbabilityTheory.stdGaussian_compl_ball_fin_two_one`,
  `ProbabilityTheory.not_gaussianQ_le_inv_mul_exp_of_neg`,
  `ProbabilityTheory.not_stdGaussian_compl_ball_le_of_nonpos`,
  `ProbabilityTheory.not_stdGaussian_compl_ball_le_fin_two_neg_one`,
  `ProbabilityTheory.stdGaussian_compl_ball_eq_zero_of_subsingleton`,
  `ProbabilityTheory.stdGaussian_compl_ball_fin_zero_eq_zero`,
  `ProbabilityTheory.tendsto_stdGaussian_compl_ball_fin_zero_nhdsGT_zero`,
  `ProbabilityTheory.not_tendsto_stdGaussian_compl_ball_fin_zero_nhdsGT_zero`: nondegenerate
  positive witness on `EuclideanSpace ℝ (Fin 2)` at $r = 1$ and sharpness witnesses for $x < 0$,
  $r \le 0$ ($r = -1$), and `EuclideanSpace ℝ (Fin 0)`.

## References

* Junjie Shan, Wenchuan Hu, *The $L_{p}$ Gaussian Minkowski problem for $C$-pseudo-cones*,
  arXiv:2503.00970 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Scalar Gaussian upper tail bounds -/

/-- **Gordon's $1/x$ Gaussian tail upper bound (density form)**: for every $x > 0$,
$Q(x) < x^{-1}\,\phi(x)$. -/
theorem gaussianQ_lt_inv_mul_gaussianPDFReal {x : ℝ} (hx : 0 < x) :
    gaussianQ x < x⁻¹ * gaussianPDFReal 0 1 x := by
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  exact mul_lt_mul_of_pos_right (millsRatio_lt_inv hx)
    (gaussianPDFReal_pos 0 1 x one_ne_zero)

/-- **Gordon's $1/x$ Gaussian tail upper bound (strict exponential form)**: for every $x > 0$,
$Q(x) < (\sqrt{2\pi}\,x)^{-1}\,e^{-x^2/2}$. -/
theorem gaussianQ_lt_inv_mul_exp {x : ℝ} (hx : 0 < x) :
    gaussianQ x < (Real.sqrt (2 * Real.pi) * x)⁻¹ * Real.exp (-x ^ 2 / 2) := by
  refine (gaussianQ_lt_inv_mul_gaussianPDFReal hx).trans_eq ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_inv,
    show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
  ring

/-- **Gordon's $1/x$ Gaussian tail upper bound (non-strict exponential form)**: for every $x > 0$,
$Q(x) \le (\sqrt{2\pi}\,x)^{-1}\,e^{-x^2/2}$. -/
theorem gaussianQ_le_inv_mul_exp {x : ℝ} (hx : 0 < x) :
    gaussianQ x ≤ (Real.sqrt (2 * Real.pi) * x)⁻¹ * Real.exp (-x ^ 2 / 2) :=
  (gaussianQ_lt_inv_mul_exp hx).le

/-! ### Standard Gaussian ball-complement tail bounds -/

private lemma measureReal_gaussianReal_abs_ge_le (a : ℝ) :
    (gaussianReal 0 1).real {t : ℝ | a ≤ |t|} ≤ 2 * gaussianQ a := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hset : {t : ℝ | a ≤ |t|} = Set.Ici a ∪ Set.Iic (-a) := by
    ext t
    simp [le_abs, le_neg]
  have hIci : (gaussianReal 0 1).real (Set.Ici a) = gaussianQ a := by
    rw [← measureReal_congr Ioi_ae_eq_Ici, ← gaussianQ_eq_measureReal_Ioi]
  have hIic : (gaussianReal 0 1).real (Set.Iic (-a)) = gaussianQ a := by
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      ← gaussianQ_eq_measureReal_Ioi, gaussianQ_neg]
    ring
  rw [hset]
  exact (measureReal_union_le _ _).trans_eq (by rw [hIci, hIic]; ring)

/-- **Standard Gaussian open-ball complement tail bound**: for any finite-dimensional real inner
product space `E` of dimension $d = \dim_{\mathbb{R}} E$ and any $r > 0$,
$$
  \gamma_E\bigl(B(0, r)^c\bigr)
  \le \frac{2 d \sqrt{d}}{\sqrt{2\pi}\,r}\,\exp\!\left(-\frac{r^2}{2d}\right).
$$
In dimension $d = 0$, both sides vanish. -/
theorem stdGaussian_compl_ball_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : 0 < r) :
    (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ ≤
      (2 * (Module.finrank ℝ E : ℝ) * Real.sqrt (Module.finrank ℝ E)) /
        (Real.sqrt (2 * Real.pi) * r) * Real.exp (-r ^ 2 / (2 * (Module.finrank ℝ E : ℝ))) := by
  by_cases hd0 : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have huniv : Metric.ball (0 : E) r = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ by
        rw [Subsingleton.elim x 0]
        exact Metric.mem_ball_self hr
    simp [hd0, huniv]
  · set d : ℕ := Module.finrank ℝ E
    have hd_pos_nat : 0 < d := Nat.pos_of_ne_zero hd0
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos_nat
    have _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos_nat
    let b := stdOrthonormalBasis ℝ E
    let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    let Φ : (Fin d → ℝ) → E := fun x ↦ ∑ i, x i • b i
    have hΦ_meas : Measurable Φ := by fun_prop
    have hnorm_sq : ∀ x : Fin d → ℝ, ‖Φ x‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := fun x ↦ by
      change ‖∑ i : Fin d, (WithLp.toLp 2 x).ofLp i • b i‖ ^ 2 = _
      rw [b.sum_repr_symm (WithLp.toLp 2 x), b.repr.symm.norm_map,
        EuclideanSpace.real_norm_sq_eq]
    have hmap : (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ =
        μ.real (Φ ⁻¹' (Metric.ball (0 : E) r)ᶜ) := by
      rw [stdGaussian, Measure.real_def, Measure.map_apply hΦ_meas measurableSet_ball.compl,
        ← Measure.real_def]
    let a : ℝ := r / Real.sqrt d
    have ha_pos : 0 < a := div_pos hr (Real.sqrt_pos.mpr hd_pos)
    have hsub : Φ ⁻¹' (Metric.ball (0 : E) r)ᶜ ⊆ ⋃ i : Fin d, {x : Fin d → ℝ | a ≤ |x i|} := by
      intro x hx
      rw [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      have hsq : r ^ 2 ≤ ∑ i : Fin d, x i ^ 2 := by
        rw [← hnorm_sq x]
        exact pow_le_pow_left₀ hr.le hx 2
      by_contra hno
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
      have hterm : ∀ i : Fin d, x i ^ 2 < a ^ 2 := fun i ↦ by
        rw [← sq_abs (x i)]
        exact pow_lt_pow_left₀ (hno i) (abs_nonneg (x i)) two_ne_zero
      have hsum : ∑ i : Fin d, x i ^ 2 < ∑ _i : Fin d, a ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
      have ha_sq : ∑ _i : Fin d, a ^ 2 = r ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a]
        rw [div_pow, Real.sq_sqrt hd_pos.le]
        field_simp [hd_pos.ne']
      linarith
    have hcoord : ∀ i : Fin d, μ.real {x : Fin d → ℝ | a ≤ |x i|} ≤ 2 * gaussianQ a := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i
      have hs : MeasurableSet {t : ℝ | a ≤ |t|} :=
        measurableSet_le measurable_const continuous_abs.measurable
      have hpre : μ.real {x : Fin d → ℝ | a ≤ |x i|} = (gaussianReal 0 1).real {t : ℝ | a ≤ |t|} :=
        hmp.measureReal_preimage hs.nullMeasurableSet
      rw [hpre]
      exact measureReal_gaussianReal_abs_ge_le a
    have hunion : μ.real (Φ ⁻¹' (Metric.ball (0 : E) r)ᶜ) ≤ (d : ℝ) * (2 * gaussianQ a) :=
      calc μ.real (Φ ⁻¹' (Metric.ball (0 : E) r)ᶜ)
          ≤ μ.real (⋃ i : Fin d, {x : Fin d → ℝ | a ≤ |x i|}) :=
            measureReal_mono hsub (measure_ne_top μ _)
        _ ≤ ∑ i : Fin d, μ.real {x : Fin d → ℝ | a ≤ |x i|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Fin d, 2 * gaussianQ a :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (d : ℝ) * (2 * gaussianQ a) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have htail := mul_le_mul_of_nonneg_left (gaussianQ_le_inv_mul_exp ha_pos)
      (by positivity : 0 ≤ (d : ℝ) * 2)
    rw [← mul_assoc] at htail
    have hcalc : (d : ℝ) * (2 * ((Real.sqrt (2 * Real.pi) * a)⁻¹ * Real.exp (-a ^ 2 / 2))) =
        (2 * (d : ℝ) * Real.sqrt d) / (Real.sqrt (2 * Real.pi) * r) *
          Real.exp (-r ^ 2 / (2 * (d : ℝ))) := by
      have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
      have hsd_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hsp_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp : -a ^ 2 / 2 = -r ^ 2 / (2 * (d : ℝ)) := by
        dsimp only [a]
        rw [div_pow, hsd]
        field_simp [hd_pos.ne']
      rw [hexp, show (d : ℝ) * (2 * ((Real.sqrt (2 * Real.pi) * a)⁻¹ *
            Real.exp (-r ^ 2 / (2 * (d : ℝ))))) =
          ((d : ℝ) * (2 * (Real.sqrt (2 * Real.pi) * a)⁻¹)) *
            Real.exp (-r ^ 2 / (2 * (d : ℝ))) by ring]
      congr 1
      dsimp only [a]
      field_simp [hsd_ne, hsp_ne, hr.ne']
    rw [hmap]
    exact hunion.trans (by linear_combination htail + hcalc)

/-- **Standard Gaussian closed-ball complement tail bound**: for any finite-dimensional real inner
product space `E` of dimension $d = \dim_{\mathbb{R}} E$ and any $r > 0$,
$$
  \gamma_E\bigl(\overline{B}(0, r)^c\bigr)
  \le \frac{2 d \sqrt{d}}{\sqrt{2\pi}\,r}\,\exp\!\left(-\frac{r^2}{2d}\right).
$$ -/
theorem stdGaussian_compl_closedBall_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ} (hr : 0 < r) :
    (stdGaussian E).real (Metric.closedBall (0 : E) r)ᶜ ≤
      (2 * (Module.finrank ℝ E : ℝ) * Real.sqrt (Module.finrank ℝ E)) /
        (Real.sqrt (2 * Real.pi) * r) * Real.exp (-r ^ 2 / (2 * (Module.finrank ℝ E : ℝ))) := by
  have hsub : (Metric.closedBall (0 : E) r)ᶜ ⊆ (Metric.ball (0 : E) r)ᶜ :=
    Set.compl_subset_compl.mpr Metric.ball_subset_closedBall
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (stdGaussian_compl_ball_le E hr)

/-! ### Small-radius and large-radius asymptotics -/

/-- On a nontrivial finite-dimensional real inner product space `E`, the standard Gaussian measure
of the closed-ball complement $\overline{B}(0, r)^c$ converges to $1$ as $r \to 0^+$. -/
theorem tendsto_stdGaussian_compl_closedBall_nhdsGT_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    Tendsto (fun r : ℝ ↦ (stdGaussian E).real (Metric.closedBall (0 : E) r)ᶜ) (𝓝[>] 0) (𝓝 1) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  let C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hbound : ∀ r : ℝ, 0 ≤ r →
      (stdGaussian E).real (Metric.closedBall (0 : E) r) ≤
        C * (r ^ d * (volume : Measure E).real (Metric.ball (0 : E) 1)) := by
    intro r hr
    have hdens := TauCeti.Probability.stdGaussian_eq_withDensity_norm E
    have hmeas : (stdGaussian E) (Metric.closedBall (0 : E) r) ≤
        ENNReal.ofReal C * (volume : Measure E) (Metric.closedBall (0 : E) r) := by
      rw [hdens, withDensity_apply _ measurableSet_closedBall]
      calc ∫⁻ x in Metric.closedBall (0 : E) r,
            ENNReal.ofReal (C * Real.exp (-‖x‖ ^ 2 / 2)) ∂volume
          ≤ ∫⁻ _ in Metric.closedBall (0 : E) r, ENNReal.ofReal C ∂volume := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable (.of_forall fun x _ ↦ ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp : Real.exp (-‖x‖ ^ 2 / 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
            have hC_nn : 0 ≤ C := Real.rpow_nonneg (by positivity) _
            nlinarith
        _ = ENNReal.ofReal C * (volume : Measure E) (Metric.closedBall (0 : E) r) := by
            rw [setLIntegral_const]
    have hhaar : (volume : Measure E) (Metric.closedBall (0 : E) r) =
        ENNReal.ofReal (r ^ d) * (volume : Measure E) (Metric.ball (0 : E) 1) :=
      Measure.addHaar_closedBall (volume : Measure E) 0 hr
    have hlt_top : ENNReal.ofReal C *
        (ENNReal.ofReal (r ^ d) * (volume : Measure E) (Metric.ball (0 : E) 1)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    have htoReal := ENNReal.toReal_mono hlt_top (hmeas.trans_eq (by rw [hhaar]))
    have hC_nn : 0 ≤ C := Real.rpow_nonneg (by positivity) _
    simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn,
      ENNReal.toReal_ofReal (pow_nonneg hr _)] using htoReal
  have hlim_ball : Tendsto (fun r : ℝ ↦ (stdGaussian E).real (Metric.closedBall (0 : E) r))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto
        (fun r : ℝ ↦ C * (r ^ d * (volume : Measure E).real (Metric.ball (0 : E) 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ r ^ d) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ d)) :=
        ((continuous_pow d).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rw [zero_pow hd_pos.ne'] at h0
      simpa only [mul_zero, zero_mul] using
        tendsto_const_nhds.mul (h0.mul tendsto_const_nhds)
    refine squeeze_zero' ?_ ?_ hpow
    · exact Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hbound r (le_of_lt hr)
  have hcompl : (fun r : ℝ ↦ (stdGaussian E).real (Metric.closedBall (0 : E) r)ᶜ) =
      fun r : ℝ ↦ 1 - (stdGaussian E).real (Metric.closedBall (0 : E) r) := by
    ext r
    rw [measureReal_compl measurableSet_closedBall, probReal_univ]
  rw [hcompl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_ball

/-- On a nontrivial finite-dimensional real inner product space `E`, the standard Gaussian measure
of the open-ball complement $B(0, r)^c$ converges to $1$ as $r \to 0^+$. -/
theorem tendsto_stdGaussian_compl_ball_nhdsGT_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    Tendsto (fun r : ℝ ↦ (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_stdGaussian_compl_closedBall_nhdsGT_zero E) tendsto_const_nhds ?_ ?_
  · intro r
    exact measureReal_mono (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall)
      (measure_ne_top _ _)
  · intro r
    exact measureReal_le_one

/-- For every real power $p \in \mathbb{R}$ and every finite-dimensional real inner product space
`E`, $r^p\,\gamma_E(B(0, r)^c) \to 0$ as $r \to +\infty$. -/
theorem tendsto_rpow_mul_stdGaussian_compl_ball_atTop (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ p * (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ)
      atTop (𝓝 0) := by
  by_cases hd0 : Module.finrank ℝ E = 0
  · have hzero : ∀ᶠ r in (atTop : Filter ℝ),
        r ^ p * (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hle := stdGaussian_compl_ball_le E hr
      simp only [hd0, Nat.cast_zero, mul_zero, Real.sqrt_zero, zero_div, zero_mul] at hle
      have heq : (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ = 0 :=
        le_antisymm hle MeasureTheory.measureReal_nonneg
      rw [heq, mul_zero]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  · set d : ℕ := Module.finrank ℝ E
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    let C : ℝ := (2 * (d : ℝ) * Real.sqrt d) / Real.sqrt (2 * Real.pi)
    let b : ℝ := (2 * (d : ℝ))⁻¹
    have hb_pos : 0 < b := inv_pos.mpr (by positivity)
    have hsq_top : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hcore := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p - 1) / 2) b hb_pos).comp
      hsq_top
    have hmaj : Tendsto (fun r : ℝ ↦ C * ((r ^ 2) ^ ((p - 1) / 2) * Real.exp (-b * r ^ 2)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using hcore.const_mul C
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact mul_nonneg (Real.rpow_nonneg hr.le p) MeasureTheory.measureReal_nonneg
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hball := mul_le_mul_of_nonneg_left (stdGaussian_compl_ball_le E hr)
        (Real.rpow_nonneg hr.le p)
      refine hball.trans_eq ?_
      have hrpow : (r ^ 2) ^ ((p - 1) / 2) = r ^ p * r⁻¹ := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat]
        have hexp : (2 : ℝ) * ((p - 1) / 2) = p + -1 := by ring
        rw [hexp, Real.rpow_add hr, Real.rpow_neg_one]
      have hexp_eq : -b * r ^ 2 = -r ^ 2 / (2 * (d : ℝ)) := by
        dsimp only [b]
        ring
      rw [hrpow, hexp_eq]
      dsimp only [C, d]
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring

/-- For every real power $p \in \mathbb{R}$ and every finite-dimensional real inner product space
`E`, $r^p\,\gamma_E(\overline{B}(0, r)^c) \to 0$ as $r \to +\infty$. -/
theorem tendsto_rpow_mul_stdGaussian_compl_closedBall_atTop (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ p * (stdGaussian E).real (Metric.closedBall (0 : E) r)ᶜ)
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_rpow_mul_stdGaussian_compl_ball_atTop E p)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le p) MeasureTheory.measureReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le p)
    exact measureReal_mono (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall)
      (measure_ne_top _ _)

/-! ### Nondegenerate positive and sharpness witnesses -/

/-- **Positive witness**: under the two-dimensional standard Gaussian law on
`EuclideanSpace ℝ (Fin 2)` at radius $r = 1$, the complement of the unit open ball has mass
strictly in $(0, 1)$ and satisfies the explicit ball-tail upper bound. -/
theorem stdGaussian_compl_ball_fin_two_one :
    0 < (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ < 1 ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ ≤
        (2 * (2 : ℝ) * Real.sqrt 2) / (Real.sqrt (2 * Real.pi) * 1) *
          Real.exp (-(1 : ℝ) ^ 2 / (2 * 2)) := by
  have hsupp : (stdGaussian (EuclideanSpace ℝ (Fin 2))).support = Set.univ :=
    TauCeti.Probability.support_stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hpos_open : ∀ {U : Set (EuclideanSpace ℝ (Fin 2))}, IsOpen U → U.Nonempty →
      0 < (stdGaussian (EuclideanSpace ℝ (Fin 2))).real U := by
    intro U hU ⟨x, hxU⟩
    have hx_supp : x ∈ (stdGaussian (EuclideanSpace ℝ (Fin 2))).support := by
      rw [hsupp]
      trivial
    have hμU := ((Measure.mem_support_iff_forall x).mp hx_supp) U (hU.mem_nhds hxU)
    exact ENNReal.toReal_pos hμU.ne' (measure_ne_top _ _)
  have hclosed_pos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    refine hpos_open Metric.isClosed_closedBall.isOpen_compl
      ⟨WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ), ?_⟩
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : (1 : ℝ) ^ 2 < ‖WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ))]
  have hcompl_pos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
    hclosed_pos.trans_le
      (measureReal_mono (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall)
        (measure_ne_top _ _))
  have hball_pos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hpos_open Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
  have hcompl_lt_one : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ < 1 := by
    rw [measureReal_compl measurableSet_ball, probReal_univ]
    linarith
  have hbound := stdGaussian_compl_ball_le (EuclideanSpace ℝ (Fin 2)) one_pos
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at hbound
  exact ⟨hcompl_pos, hcompl_lt_one, hbound⟩

/-- **Domain sharpness for the scalar $1/x$ bound**: for every $x < 0$,
`ProbabilityTheory.gaussianQ_le_inv_mul_exp` fails because the right-hand side is negative while
$Q(x) > 0$. -/
theorem not_gaussianQ_le_inv_mul_exp_of_neg {x : ℝ} (hx : x < 0) :
    ¬ gaussianQ x ≤ (Real.sqrt (2 * Real.pi) * x)⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [not_le]
  have hrhs : (Real.sqrt (2 * Real.pi) * x)⁻¹ * Real.exp (-x ^ 2 / 2) < 0 :=
    mul_neg_of_neg_of_pos (inv_lt_zero.mpr (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr
      (by positivity)) hx)) (Real.exp_pos _)
  exact hrhs.trans (gaussianQ_pos x)

/-- **Domain sharpness for the ball-complement bound**: for every finite-dimensional real inner
product space `E` and every $r \le 0$, the ball-complement upper bound fails because the left-hand
side equals $1$ while the right-hand side is at most $0$. -/
theorem not_stdGaussian_compl_ball_le_of_nonpos (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {r : ℝ} (hr : r ≤ 0) :
    ¬ (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ ≤
      (2 * (Module.finrank ℝ E : ℝ) * Real.sqrt (Module.finrank ℝ E)) /
        (Real.sqrt (2 * Real.pi) * r) * Real.exp (-r ^ 2 / (2 * (Module.finrank ℝ E : ℝ))) := by
  rw [not_le]
  have hlhs : (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ = 1 := by
    rw [Metric.ball_eq_empty.mpr hr, Set.compl_empty, probReal_univ]
  have hrhs : (2 * (Module.finrank ℝ E : ℝ) * Real.sqrt (Module.finrank ℝ E)) /
      (Real.sqrt (2 * Real.pi) * r) * Real.exp (-r ^ 2 / (2 * (Module.finrank ℝ E : ℝ))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hr)) (Real.exp_nonneg _)
  linarith

/-- Concrete negative-radius sharpness witness on `EuclideanSpace ℝ (Fin 2)` at $r = -1$. -/
theorem not_stdGaussian_compl_ball_le_fin_two_neg_one :
    ¬ (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (-1))ᶜ ≤
      (2 * (2 : ℝ) * Real.sqrt 2) / (Real.sqrt (2 * Real.pi) * (-1)) *
        Real.exp (-(-1 : ℝ) ^ 2 / (2 * 2)) := by
  simpa [finrank_euclideanSpace_fin] using
    not_stdGaussian_compl_ball_le_of_nonpos (EuclideanSpace ℝ (Fin 2)) (by norm_num : (-1 : ℝ) ≤ 0)

/-- In a zero-dimensional (subsingleton) space `E`, the standard Gaussian assigns mass $0$ to the
complement of every positive-radius open ball. -/
theorem stdGaussian_compl_ball_eq_zero_of_subsingleton (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [Subsingleton E] {r : ℝ} (hr : 0 < r) :
    (stdGaussian E).real (Metric.ball (0 : E) r)ᶜ = 0 := by
  have huniv : Metric.ball (0 : E) r = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      rw [Subsingleton.elim x 0]
      exact Metric.mem_ball_self hr
  simp [huniv]

/-- On `EuclideanSpace ℝ (Fin 0)`, `(stdGaussian _).real (Metric.ball 0 r)ᶜ = 0` for all $r > 0$. -/
theorem stdGaussian_compl_ball_fin_zero_eq_zero {r : ℝ} (hr : 0 < r) :
    (stdGaussian (EuclideanSpace ℝ (Fin 0))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r)ᶜ = 0 :=
  stdGaussian_compl_ball_eq_zero_of_subsingleton (EuclideanSpace ℝ (Fin 0)) hr

/-- On `EuclideanSpace ℝ (Fin 0)`, the ball-complement mass tends to $0$ as $r \to 0^+$. -/
theorem tendsto_stdGaussian_compl_ball_fin_zero_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (stdGaussian (EuclideanSpace ℝ (Fin 0))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r)ᶜ) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (stdGaussian_compl_ball_fin_zero_eq_zero hr).symm

/-- **Dimension sharpness for the small-radius limit**: `EuclideanSpace ℝ (Fin 0)` fails
`ProbabilityTheory.tendsto_stdGaussian_compl_ball_nhdsGT_zero` because the limit is $0 \ne 1$. -/
theorem not_tendsto_stdGaussian_compl_ball_fin_zero_nhdsGT_zero :
    ¬ Tendsto (fun r : ℝ ↦ (stdGaussian (EuclideanSpace ℝ (Fin 0))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r)ᶜ) (𝓝[>] 0) (𝓝 1) := by
  intro h1
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique tendsto_stdGaussian_compl_ball_fin_zero_nhdsGT_zero h1
  norm_num at h01

end ProbabilityTheory

end
