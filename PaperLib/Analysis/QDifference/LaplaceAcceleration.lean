module

public import PaperLib.Analysis.QDifference.Summability

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Analytic Properties and Acceleration of Zhang's $q$-Laplace Transform

Analytic foundation for Zhang's $q$-Laplace integral transform `QDifference.qLaplaceTransform`
along a ray direction $\theta \in \mathbb{R}$, proved under standard Lean axioms:

1. **Positive real scaling and exact intertwining (`QDifference.sectorLog_real_mul`,
   `QDifference.qLaplaceTransform_mul_pow_comp_scale`)**: positive real dilations add
   $\ln c$ to $\log_\theta(x)$, and for every $G : \mathbb{C} \to \mathbb{C}$, $s \in \mathbb{N}$,
   $t \in \mathbb{R}$, and $x \neq 0$,
   $$\mathcal{L}_{q; \delta}^\theta\bigl(\xi \mapsto \xi^s G(q^{-t} \xi)\bigr)(x)
     = q^{\delta s(s-1)/2} x^s\,\mathcal{L}_{q; \delta}^\theta(G)(q^{s\delta - t} x).$$
2. **Local holomorphy and boundedness at critical order**
   (`QDifference.exists_holomorphic_bounded_qLaplaceTransform_near_zero`): if $G$ has
   $q$-exponential growth of order $\delta > 0$ on $S(\theta, \varepsilon)$
   ($0 < \varepsilon \le \pi/2$), then $\mathcal{L}_{q; \delta}^\theta(G)$ is holomorphic and
   uniformly bounded on $S(\theta, \varepsilon) \cap B(0, r)$ for sufficiently small $r > 0$.
3. **Global holomorphy and acceleration growth (`QDifference.hasQExpGrowthOn_qLaplaceTransform`)**:
   if $0 < \delta < \alpha$ and $G$ has $q$-exponential growth of order $\alpha$ on
   $S(\theta, \varepsilon)$ ($0 < \varepsilon \le \pi/2$), then $\mathcal{L}_{q; \delta}^\theta(G)$
   has $q$-exponential growth of order $\alpha - \delta$ on $S(\theta, \varepsilon)$.
4. **Term-by-term acceleration of shifted series**
   (`QDifference.qLaplaceTransform_tsum_pureSlopeTerm`): interchange of
   $\mathcal{L}_{q; k^{-1} - (k')^{-1}}^\theta$ with finite-plus-infinite sums of shifted
   $q$-Gevrey terms along slopes $k < k' \le \ell$.

## Main declarations

* `QDifference.sectorLog_real_mul`
* `QDifference.qLaplaceTransform_mul_pow_comp_scale`
* `QDifference.exists_holomorphic_bounded_qLaplaceTransform_near_zero`
* `QDifference.hasQExpGrowthOn_qLaplaceTransform`
* `QDifference.qLaplaceTransform_tsum_pureSlopeTerm`
-/

public section

open Complex MeasureTheory Set
open scoped Real Topology

namespace QDifference

/-! ### Private kernel notation and basic logarithm properties -/

section KernelAndLog

private noncomputable def qLaplaceKernel (q δ θ : ℝ) (x : ℂ) (t : ℝ) : ℂ :=
  Complex.exp
    (-((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) ^ 2 / (2 * (δ : ℂ) * (Real.log q : ℂ)) -
      ((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) / 2 -
      ((δ : ℂ) * (Real.log q : ℂ) / 8))

private lemma qLaplaceTransform_eq_kernel (q δ θ : ℝ) (G : ℂ → ℂ) (x : ℂ) :
    qLaplaceTransform q δ θ G x =
      ((Real.sqrt (2 * Real.pi * δ * Real.log q) : ℂ)⁻¹) *
        ∫ t : ℝ, G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t :=
  rfl

private lemma norm_exp_neg_mul_I (θ : ℝ) : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma re_sectorLog (θ : ℝ) {x : ℂ} : (sectorLog θ x).re = Real.log ‖x‖ := by
  rw [sectorLog_def, Complex.add_re, Complex.log_re, norm_mul, norm_exp_neg_mul_I, one_mul]; simp

private lemma im_sectorLog (θ : ℝ) (x : ℂ) :
    (sectorLog θ x).im = (Complex.exp (-(θ : ℂ) * Complex.I) * x).arg + θ := by
  rw [sectorLog_def, Complex.add_im, Complex.log_im]; simp

private lemma real_mul_mem_dirOpenSector {θ ε c : ℝ} (hc : 0 < c) {x : ℂ}
    (hx : x ∈ dirOpenSector θ ε) : (c : ℂ) * x ∈ dirOpenSector θ ε := by
  rw [mem_dirOpenSector_iff] at hx ⊢
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hx.1, ?_⟩
  have hmul : Complex.exp (-(θ : ℂ) * Complex.I) * ((c : ℂ) * x) =
      (c : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * x) := by ring
  rw [hmul, Complex.arg_ofReal_mul hc]
  exact hx.2

/-- Positive real scaling of the directional logarithm branch:
$\log_\theta(c x) = \log_\theta(x) + \ln c$ for all $c > 0$ and $x \neq 0$. -/
theorem sectorLog_real_mul {θ c : ℝ} (hc : 0 < c) {x : ℂ} (hx : x ≠ 0) :
    sectorLog θ ((c : ℂ) * x) = sectorLog θ x + (Real.log c : ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re, re_sectorLog, re_sectorLog, Complex.ofReal_re, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hc.le, Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hx)]
    ring
  · rw [Complex.add_im, im_sectorLog, im_sectorLog, Complex.ofReal_im, add_zero]
    have hmul : Complex.exp (-(θ : ℂ) * Complex.I) * ((c : ℂ) * x) =
        (c : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) * x) := by ring
    rw [hmul, Complex.arg_ofReal_mul hc]

private lemma exp_neg_mul_I_mul_mem_slitPlane {θ ε : ℝ} (hε : ε ≤ Real.pi) {x : ℂ}
    (hx : x ∈ dirOpenSector θ ε) :
    Complex.exp (-(θ : ℂ) * Complex.I) * x ∈ Complex.slitPlane := by
  have hmul_ne : Complex.exp (-(θ : ℂ) * Complex.I) * x ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) hx.1
  have hlt_pi : |(Complex.exp (-(θ : ℂ) * Complex.I) * x).arg| < Real.pi := hx.2.trans_le hε
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  have hre_lt : (Complex.exp (-(θ : ℂ) * Complex.I) * x).re < 0 :=
    lt_of_le_of_ne hnot.1 fun hre0 ↦ hmul_ne (Complex.ext hre0 hnot.2)
  have harg_pi : (Complex.exp (-(θ : ℂ) * Complex.I) * x).arg = Real.pi :=
    Complex.arg_eq_pi_iff.mpr ⟨hre_lt, hnot.2⟩
  rw [harg_pi, abs_of_pos Real.pi_pos] at hlt_pi
  exact lt_irrefl _ hlt_pi

private lemma hasDerivAt_sectorLog {θ ε : ℝ} (hε : ε ≤ Real.pi) {x : ℂ}
    (hx : x ∈ dirOpenSector θ ε) : HasDerivAt (sectorLog θ) x⁻¹ x := by
  have hmem := exp_neg_mul_I_mul_mem_slitPlane hε hx
  have hlin : HasDerivAt (fun u : ℂ ↦ Complex.exp (-(θ : ℂ) * Complex.I) * u)
      (Complex.exp (-(θ : ℂ) * Complex.I)) x := by
    simpa using (hasDerivAt_id x).const_mul (Complex.exp (-(θ : ℂ) * Complex.I))
  have hlog := (Complex.hasDerivAt_log hmem).comp x hlin
  have hsimp : (Complex.exp (-(θ : ℂ) * Complex.I) * x)⁻¹ * Complex.exp (-(θ : ℂ) * Complex.I) =
      x⁻¹ := by
    rw [mul_inv, mul_assoc, mul_comm x⁻¹, ← mul_assoc,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  rw [hsimp] at hlog
  exact hlog.add_const ((θ : ℂ) * Complex.I)

private lemma natCast_mul_pred (s : ℕ) :
    ((s * (s - 1) : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
  rcases s with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma qLaplaceIntegrand_mul_pow_comp_scale
    {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (θ : ℝ) (G : ℂ → ℂ) (s : ℕ) (t : ℝ)
    {x : ℂ} (hx : x ≠ 0) (v : ℝ) :
    let u : ℝ := v + t * Real.log q
    let y : ℂ := ((q ^ ((s : ℝ) * δ - t) : ℝ) : ℂ) * x
    (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ^ s *
        G (((q ^ (-t) : ℝ) : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) *
        qLaplaceKernel q δ θ x u =
      ((q ^ (δ * ((s * (s - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) * x ^ s *
        (G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ y v) := by
  intro u y
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hlq : 0 < Real.log q := Real.log_pos hq
  set a : ℝ := δ * Real.log q
  have ha : 0 < a := mul_pos hδ hlq
  have ha_c : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hmul_a : (δ : ℂ) * (Real.log q : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; rfl
  have hscale_arg :
      ((q ^ (-t) : ℝ) : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) =
        Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Real.rpow_def_of_pos hq_pos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [u]; push_cast; ring
  rw [hscale_arg]
  have hy_log : sectorLog θ y =
      sectorLog θ x + ((((s : ℝ) * δ - t) * Real.log q : ℝ) : ℂ) := by
    dsimp only [y]
    rw [sectorLog_real_mul (Real.rpow_pos_of_pos hq_pos _) hx, Real.log_rpow hq_pos]
  set Z : ℂ := (v : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ y
  have hu_sub : (u : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x = Z + (s : ℂ) * (a : ℂ) := by
    dsimp only [Z, u, a]; rw [hy_log]; push_cast; ring
  have hxs : x ^ s = Complex.exp ((s : ℂ) * sectorLog θ x) := by
    rw [Complex.exp_natCast_mul, exp_sectorLog θ hx]
  have hqpow : ((q ^ (δ * ((s * (s - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
      Complex.exp ((a : ℂ) * ((s : ℂ) * ((s : ℂ) - 1)) / 2) := by
    rw [Real.rpow_def_of_pos hq_pos, Complex.ofReal_exp, natCast_mul_pred]
    congr 1; dsimp only [a]; push_cast; ring
  have hker :
      (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ^ s * qLaplaceKernel q δ θ x u =
        ((q ^ (δ * ((s * (s - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) * x ^ s * qLaplaceKernel q δ θ y v := by
    rw [hxs, hqpow]
    dsimp only [qLaplaceKernel]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hu_eq : (u : ℂ) + (θ : ℂ) * Complex.I = Z + (s : ℂ) * (a : ℂ) + sectorLog θ x := by
      linear_combination hu_sub
    rw [hu_sub, hu_eq]
    change (s : ℂ) * (Z + (s : ℂ) * (a : ℂ) + sectorLog θ x) +
        (-(Z + (s : ℂ) * (a : ℂ)) ^ 2 / (2 * (δ : ℂ) * (Real.log q : ℂ)) -
          (Z + (s : ℂ) * (a : ℂ)) / 2 - (δ : ℂ) * (Real.log q : ℂ) / 8) =
      (a : ℂ) * ((s : ℂ) * ((s : ℂ) - 1)) / 2 + (s : ℂ) * sectorLog θ x +
        (-Z ^ 2 / (2 * (δ : ℂ) * (Real.log q : ℂ)) - Z / 2 - (δ : ℂ) * (Real.log q : ℂ) / 8)
    rw [mul_assoc (2 : ℂ) (δ : ℂ) (Real.log q : ℂ), hmul_a]
    field_simp [ha_c]; ring
  calc (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ^ s *
          G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x u
      = G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) *
          ((Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ^ s * qLaplaceKernel q δ θ x u) := by
        ring
    _ = ((q ^ (δ * ((s * (s - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) * x ^ s *
          (G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ y v) := by
        rw [hker]; ring

/-- **Exact intertwining identity for Zhang's $q$-Laplace transform**:
for $q > 1$, $\delta > 0$, $\theta \in \mathbb{R}$, any $G : \mathbb{C} \to \mathbb{C}$,
$s \in \mathbb{N}$, $t \in \mathbb{R}$, and $x \neq 0$,
$$\mathcal{L}_{q; \delta}^\theta\bigl(\xi \mapsto \xi^s G(q^{-t} \xi)\bigr)(x)
  = q^{\delta s(s-1)/2} x^s\,\mathcal{L}_{q; \delta}^\theta(G)(q^{s\delta - t} x).$$ -/
theorem qLaplaceTransform_mul_pow_comp_scale
    {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) (θ : ℝ) (G : ℂ → ℂ) (s : ℕ) (t : ℝ)
    {x : ℂ} (hx : x ≠ 0) :
    qLaplaceTransform q δ θ (fun ξ ↦ ξ ^ s * G (((q ^ (-t) : ℝ) : ℂ) * ξ)) x =
      ((q ^ (δ * ((s * (s - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) * x ^ s *
        qLaplaceTransform q δ θ G (((q ^ ((s : ℝ) * δ - t) : ℝ) : ℂ) * x) := by
  rw [qLaplaceTransform_eq_kernel, qLaplaceTransform_eq_kernel,
    ← MeasureTheory.integral_add_right_eq_self _ (t * Real.log q)]
  simp_rw [qLaplaceIntegrand_mul_pow_comp_scale hq hδ θ G s t hx]
  rw [MeasureTheory.integral_const_mul]
  ring

end KernelAndLog

/-! ### Norm estimates, Gaussian/exponential integrability, and local holomorphy -/

section BoundsAndHolomorphy

private lemma norm_qLaplaceKernel (q δ θ : ℝ) (x : ℂ) (t : ℝ) :
    ‖qLaplaceKernel q δ θ x t‖ =
      Real.exp (-(t - Real.log ‖x‖) ^ 2 / (2 * (δ * Real.log q)) +
        ((Complex.exp (-(θ : ℂ) * Complex.I) * x).arg) ^ 2 / (2 * (δ * Real.log q)) -
        (t - Real.log ‖x‖) / 2 - (δ * Real.log q) / 8) := by
  set a : ℝ := δ * Real.log q
  have hmul_a : (δ : ℂ) * (Real.log q : ℂ) = (a : ℂ) := by dsimp only [a]; push_cast; rfl
  set z : ℂ := (t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x
  have hz_re : z.re = t - Real.log ‖x‖ := by
    dsimp only [z]; rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, re_sectorLog]; simp
  have hz_im : z.im = -(Complex.exp (-(θ : ℂ) * Complex.I) * x).arg := by
    dsimp only [z]; rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, im_sectorLog]; simp
  dsimp only [qLaplaceKernel]
  rw [Complex.norm_exp]
  congr 1
  change (-z ^ 2 / (2 * (δ : ℂ) * (Real.log q : ℂ)) - z / 2 -
      (δ : ℂ) * (Real.log q : ℂ) / 8).re = _
  rw [mul_assoc (2 : ℂ) (δ : ℂ) (Real.log q : ℂ), hmul_a]
  have hdiv1 : (-z ^ 2 / (2 * (a : ℂ))).re = -(z.re ^ 2 - z.im ^ 2) / (2 * a) := by
    rw [show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.neg_re, sq, Complex.mul_re, ← sq, ← sq]
  have hdiv2 : (z / 2).re = z.re / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  have hdiv3 : ((a : ℂ) / 8).re = a / 8 := by
    rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, Complex.ofReal_re]
  rw [Complex.sub_re, Complex.sub_re, hdiv1, hdiv2, hdiv3, hz_re, hz_im, neg_sq]
  ring

private lemma norm_qLaplaceKernel_le {q δ θ ε : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    {x : ℂ} (hx : x ∈ dirOpenSector θ ε) (t : ℝ) :
    ‖qLaplaceKernel q δ θ x t‖ ≤
      Real.exp (ε ^ 2 / (2 * (δ * Real.log q))) *
        Real.exp (-(t - Real.log ‖x‖) ^ 2 / (2 * (δ * Real.log q)) - (t - Real.log ‖x‖) / 2) := by
  have ha : 0 < δ * Real.log q := mul_pos hδ (Real.log_pos hq)
  rw [norm_qLaplaceKernel, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have harg_sq : ((Complex.exp (-(θ : ℂ) * Complex.I) * x).arg) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx.2.le 2
  have hdiv : ((Complex.exp (-(θ : ℂ) * Complex.I) * x).arg) ^ 2 / (2 * (δ * Real.log q)) ≤
      ε ^ 2 / (2 * (δ * Real.log q)) :=
    div_le_div_of_nonneg_right harg_sq (by positivity)
  linarith

private lemma hasDerivAt_qLaplaceKernel {q δ θ ε : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (hε : ε ≤ Real.pi) {x : ℂ} (hx : x ∈ dirOpenSector θ ε) (t : ℝ) :
    HasDerivAt (fun w ↦ qLaplaceKernel q δ θ w t)
      (qLaplaceKernel q δ θ x t *
        ((((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) / ((δ : ℂ) * (Real.log q : ℂ)) +
          1 / 2) * x⁻¹)) x := by
  have ha : 0 < δ * Real.log q := mul_pos hδ (Real.log_pos hq)
  have ha_c : (δ : ℂ) * (Real.log q : ℂ) ≠ 0 := by
    have : ((δ * Real.log q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    simpa [Complex.ofReal_mul] using this
  have hlog : HasDerivAt (sectorLog θ) x⁻¹ x := hasDerivAt_sectorLog hε hx
  have hz : HasDerivAt (fun w ↦ (t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ w) (-x⁻¹) x := by
    simpa using hlog.const_sub ((t : ℂ) + (θ : ℂ) * Complex.I)
  have hzsq : HasDerivAt (fun w ↦ ((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ w) ^ 2)
      (2 * ((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) * (-x⁻¹)) x := by
    simpa using hz.fun_pow 2
  have h1 := ((hzsq.fun_neg).div_const (2 * (δ : ℂ) * (Real.log q : ℂ)))
  have h2 := hz.div_const 2
  have hexp := ((h1.fun_sub h2).sub_const ((δ : ℂ) * (Real.log q : ℂ) / 8)).cexp
  refine hexp.congr_deriv ?_
  dsimp only [qLaplaceKernel]
  congr 1
  field_simp [ha_c]; ring

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * |t|)) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * |t|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    simp only [abs_of_nonpos ht, neg_mul, mul_neg, neg_neg]
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * |t|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos ht]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

private lemma integrable_exp_neg_quad_add_lin {κ b : ℝ} (hκ : 0 < κ) :
    Integrable (fun t : ℝ ↦ Real.exp (-κ * t ^ 2 + b * t)) := by
  have hrew : (fun t : ℝ ↦ Real.exp (-κ * t ^ 2 + b * t)) =
      fun t : ℝ ↦ Real.exp (b ^ 2 / (4 * κ)) * Real.exp (-κ * (t - b / (2 * κ)) ^ 2) := by
    ext t; rw [← Real.exp_add]; congr 1; field_simp [hκ.ne']; ring
  rw [hrew]
  exact ((integrable_exp_neg_mul_sq hκ).comp_sub_right (b / (2 * κ))).const_mul _

private lemma integrable_exp_neg_quad_sub_half {a : ℝ} (ha : 0 < a) (L : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)) := by
  have h0 : Integrable (fun u : ℝ ↦ Real.exp (-(2 * a)⁻¹ * u ^ 2 + (-(1 / 2 : ℝ)) * u)) :=
    integrable_exp_neg_quad_add_lin (inv_pos.mpr (by positivity))
  have heq : (fun t : ℝ ↦ Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)) =
      fun t : ℝ ↦ Real.exp (-(2 * a)⁻¹ * (t - L) ^ 2 + (-(1 / 2 : ℝ)) * (t - L)) := by
    ext t; congr 1; ring
  rw [heq]
  exact h0.comp_sub_right L

private lemma continuous_comp_exp_ray {θ ε : ℝ} (hε0 : 0 < ε) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (dirOpenSector θ ε)) :
    Continuous (fun t : ℝ ↦ G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I))) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hmem : Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I) ∈ dirOpenSector θ ε :=
    exp_add_mul_I_mem_dirOpenSector hε0 t
  have hGcont : ContinuousAt G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) :=
    (hG _ hmem).continuousWithinAt.continuousAt ((isOpen_dirOpenSector θ ε).mem_nhds hmem)
  have hray : Continuous (fun s : ℝ ↦ Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.add continuous_const)
  exact ContinuousAt.comp (f := fun s : ℝ ↦ Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I))
    hGcont hray.continuousAt

private lemma continuous_qLaplaceIntegrand {q δ θ ε : ℝ} (hε0 : 0 < ε) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (dirOpenSector θ ε)) (x : ℂ) :
    Continuous (fun t : ℝ ↦ G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
      qLaplaceKernel q δ θ x t) := by
  refine (continuous_comp_exp_ray hε0 hG).mul ?_
  have hz : Continuous (fun t : ℝ ↦ (t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) :=
    (Complex.continuous_ofReal.add continuous_const).sub continuous_const
  exact Complex.continuous_exp.comp
    ((((hz.pow 2).neg.div_const _).sub (hz.div_const _)).sub continuous_const)

private lemma norm_G_exp_ray_le {q γ θ ε C A : ℝ} (hε0 : 0 < ε) {G : ℂ → ℂ}
    (hbd : ∀ ξ ∈ dirOpenSector θ ε,
      ‖G ξ‖ ≤ C * Real.exp
        ((max (Real.log ‖ξ‖) 0) ^ 2 / (2 * γ * Real.log q) + A * max (Real.log ‖ξ‖) 0))
    (t : ℝ) :
    ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I))‖ ≤
      C * Real.exp ((max t 0) ^ 2 / (2 * γ * Real.log q) + A * max t 0) := by
  have hmem := exp_add_mul_I_mem_dirOpenSector (θ := θ) hε0 t
  have hnorm : ‖Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp t := by
    rw [Complex.norm_exp]; simp
  simpa [hnorm, Real.log_exp] using hbd _ hmem

private lemma norm_qLaplaceIntegrand_le_of_growth {q δ γ θ ε C A : ℝ}
    (hq : 1 < q) (hδ : 0 < δ) (hε0 : 0 < ε) (hC : 0 < C) {G : ℂ → ℂ}
    (hbd : ∀ ξ ∈ dirOpenSector θ ε,
      ‖G ξ‖ ≤ C * Real.exp
        ((max (Real.log ‖ξ‖) 0) ^ 2 / (2 * γ * Real.log q) + A * max (Real.log ‖ξ‖) 0))
    {x : ℂ} (hx : x ∈ dirOpenSector θ ε) (t : ℝ) :
    ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t‖ ≤
      C * Real.exp (ε ^ 2 / (2 * (δ * Real.log q))) *
        (Real.exp ((max t 0) ^ 2 / (2 * γ * Real.log q) + A * max t 0) *
          Real.exp (-(t - Real.log ‖x‖) ^ 2 / (2 * (δ * Real.log q)) - (t -
            Real.log ‖x‖) / 2)) := by
  rw [norm_mul]
  have hG_t := norm_G_exp_ray_le hε0 hbd t
  have hker_t := norm_qLaplaceKernel_le hq hδ hx t
  calc ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I))‖ * ‖qLaplaceKernel q δ θ x t‖
      ≤ (C * Real.exp ((max t 0) ^ 2 / (2 * γ * Real.log q) + A * max t 0)) *
          (Real.exp (ε ^ 2 / (2 * (δ * Real.log q))) *
            Real.exp (-(t - Real.log ‖x‖) ^ 2 / (2 * (δ * Real.log q)) -
              (t - Real.log ‖x‖) / 2)) := by gcongr
    _ = _ := by ring

private lemma ball_half_norm_log_bounds {x₀ x : ℂ} (hx₀ : x₀ ≠ 0)
    (hx : x ∈ Metric.ball x₀ (‖x₀‖ / 2)) :
    ‖x₀‖ / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3 * ‖x₀‖ / 2 ∧
      |Real.log ‖x‖| ≤ max |Real.log (‖x₀‖ / 2)| |Real.log (3 * ‖x₀‖ / 2)| := by
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hdist : ‖x - x₀‖ < ‖x₀‖ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hlo : ‖x₀‖ / 2 ≤ ‖x‖ := by
    have := norm_sub_norm_le x₀ x; rw [norm_sub_rev] at this; linarith
  have hhi : ‖x‖ ≤ 3 * ‖x₀‖ / 2 := by
    have := norm_sub_norm_le x x₀; linarith
  refine ⟨hlo, hhi, ?_⟩
  have hlog_lo : Real.log (‖x₀‖ / 2) ≤ Real.log ‖x‖ :=
    Real.log_le_log (half_pos hx₀_pos) hlo
  have hlog_hi : Real.log ‖x‖ ≤ Real.log (3 * ‖x₀‖ / 2) :=
    Real.log_le_log (lt_of_lt_of_le (half_pos hx₀_pos) hlo) hhi
  rw [abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le _).trans hlog_lo),
    hlog_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma differentiableAt_qLaplaceTransform_of_exp_bound
    {q δ θ ε : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (dirOpenSector θ ε))
    {x₀ : ℂ} (hx₀ : x₀ ∈ dirOpenSector θ ε)
    {ρ K₀ : ℝ} (hρ : 0 < ρ) (hK₀ : 0 ≤ K₀) (hball : Metric.ball x₀ ρ ⊆ dirOpenSector θ ε)
    (hdom : ∀ x ∈ Metric.ball x₀ ρ, ∀ t : ℝ,
      ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t‖ ≤
        K₀ * Real.exp (-(3 / 2 : ℝ) * |t|)) :
    DifferentiableAt ℂ (qLaplaceTransform q δ θ G) x₀ := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  set a : ℝ := δ * Real.log q
  have ha : 0 < a := mul_pos hδ hlq
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀.1
  set ρ' : ℝ := min ρ (‖x₀‖ / 2)
  have hρ' : 0 < ρ' := lt_min hρ (half_pos hx₀_pos)
  have hsub : Metric.ball x₀ ρ' ⊆ Metric.ball x₀ ρ := Metric.ball_subset_ball (min_le_left _ _)
  let F : ℂ → ℝ → ℂ := fun x t ↦
    G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t
  let F' : ℂ → ℝ → ℂ := fun x t ↦
    F x t * ((((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) / ((δ : ℂ) * (Real.log q : ℂ)) +
      1 / 2) * x⁻¹)
  set B_L : ℝ := max |Real.log (‖x₀‖ / 2)| |Real.log (3 * ‖x₀‖ / 2)|
  have hB_L : 0 ≤ B_L := le_trans (abs_nonneg _) (le_max_left _ _)
  set K₂ : ℝ := (2 / ‖x₀‖) * max (1 / a) ((B_L + ε) / a + 1 / 2)
  have hK₂ : 0 ≤ K₂ := by positivity
  let bound : ℝ → ℝ := fun t ↦ (2 * K₀ * K₂) * Real.exp (-|t|)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Filter.Eventually.of_forall fun x ↦
      (continuous_qLaplaceIntegrand hε0 hG x).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    refine ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 3 / 2)).const_mul K₀).mono'
      (continuous_qLaplaceIntegrand hε0 hG x₀).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t ↦ hdom x₀ (Metric.mem_ball_self hρ) t
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have hcont : Continuous (F' x₀) := by
      refine (continuous_qLaplaceIntegrand hε0 hG x₀).mul ?_
      have hz : Continuous (fun t : ℝ ↦ (t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x₀) :=
        (Complex.continuous_ofReal.add continuous_const).sub continuous_const
      exact ((hz.div_const _).add continuous_const).mul continuous_const
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    have : bound = fun t : ℝ ↦ (2 * K₀ * K₂) * Real.exp (-1 * |t|) := by ext t; simp [bound]
    rw [this]
    exact (integrable_exp_neg_mul_abs one_pos).const_mul _
  have hF'_bound : ∀ᵐ t ∂volume, ∀ x ∈ Metric.ball x₀ ρ', ‖F' x t‖ ≤ bound t := by
    refine Filter.Eventually.of_forall fun t x hx ↦ ?_
    have hx_rho : x ∈ Metric.ball x₀ ρ := hsub hx
    have hx_sec : x ∈ dirOpenSector θ ε := hball hx_rho
    obtain ⟨hnorm_lo, _, hlog_bd⟩ := ball_half_norm_log_bounds hx₀.1
      (Metric.ball_subset_ball (min_le_right _ _) hx)
    have hz_norm : ‖(t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x‖ ≤ |t| + B_L + ε := by
      set z : ℂ := (t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x
      have hz_re : z.re = t - Real.log ‖x‖ := by
        dsimp only [z]; rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, re_sectorLog]; simp
      have hz_im : z.im = -(Complex.exp (-(θ : ℂ) * Complex.I) * x).arg := by
        dsimp only [z]; rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, im_sectorLog]; simp
      have hre_le : |z.re| ≤ |t| + B_L := by
        rw [hz_re]; linarith [abs_sub t (Real.log ‖x‖)]
      have him_le : |z.im| ≤ ε := by rw [hz_im, abs_neg]; exact hx_sec.2.le
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ |t| + B_L + ε := by linarith
    have ha_norm : ‖(δ : ℂ) * (Real.log q : ℂ)‖ = a := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hfac1 : ‖((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) /
        ((δ : ℂ) * (Real.log q : ℂ)) + 1 / 2‖ ≤
        max (1 / a) ((B_L + ε) / a + 1 / 2) * (|t| + 1) := by
      have htri : ‖((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) /
          ((δ : ℂ) * (Real.log q : ℂ)) + 1 / 2‖ ≤ (|t| + B_L + ε) / a + 1 / 2 := by
        calc _ ≤ ‖((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) /
                ((δ : ℂ) * (Real.log q : ℂ))‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
          _ = ‖(t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x‖ / a + 1 / 2 := by
              rw [norm_div, ha_norm]; norm_num
          _ ≤ (|t| + B_L + ε) / a + 1 / 2 := by gcongr
      set M_fac := max (1 / a) ((B_L + ε) / a + 1 / 2)
      have hm1 : 1 / a ≤ M_fac := le_max_left _ _
      have hm2 : (B_L + ε) / a + 1 / 2 ≤ M_fac := le_max_right _ _
      have hsplit : (|t| + B_L + ε) / a + 1 / 2 = (1 / a) * |t| + ((B_L + ε) / a + 1 / 2) := by
        ring
      nlinarith [abs_nonneg t]
    have hinv_le : ‖x⁻¹‖ ≤ 2 / ‖x₀‖ := by
      rw [norm_inv]
      calc ‖x‖⁻¹ ≤ (‖x₀‖ / 2)⁻¹ := inv_anti₀ (half_pos hx₀_pos) hnorm_lo
        _ = 2 / ‖x₀‖ := by rw [inv_div]
    have hlin_exp : |t| + 1 ≤ 2 * Real.exp ((1 / 2 : ℝ) * |t|) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * |t|)]
    have hexp_mul : Real.exp (-(3 / 2 : ℝ) * |t|) * Real.exp ((1 / 2 : ℝ) * |t|) =
        Real.exp (-|t|) := by rw [← Real.exp_add]; congr 1; ring
    have hF_bd := hdom x hx_rho t
    calc ‖F' x t‖
        = ‖F x t‖ * (‖((t : ℂ) + (θ : ℂ) * Complex.I - sectorLog θ x) /
            ((δ : ℂ) * (Real.log q : ℂ)) + 1 / 2‖ * ‖x⁻¹‖) := by
          simp only [F', F, norm_mul]
      _ ≤ (K₀ * Real.exp (-(3 / 2 : ℝ) * |t|)) *
            ((max (1 / a) ((B_L + ε) / a + 1 / 2) * (|t| + 1)) * (2 / ‖x₀‖)) := by gcongr
      _ = K₀ * K₂ * Real.exp (-(3 / 2 : ℝ) * |t|) * (|t| + 1) := by dsimp only [K₂]; ring
      _ ≤ K₀ * K₂ * Real.exp (-(3 / 2 : ℝ) * |t|) * (2 * Real.exp ((1 / 2 : ℝ) * |t|)) := by
          exact mul_le_mul_of_nonneg_left hlin_exp (by positivity)
      _ = (2 * K₀ * K₂) * (Real.exp (-(3 / 2 : ℝ) * |t|) * Real.exp ((1 / 2 : ℝ) * |t|)) := by
          ring
      _ = bound t := by rw [hexp_mul]
  have hderiv : ∀ᵐ t ∂volume, ∀ x ∈ Metric.ball x₀ ρ', HasDerivAt (fun w ↦ F w t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t x hx ↦ ?_
    have hker := hasDerivAt_qLaplaceKernel hq hδ (hεpi.trans (by linarith [Real.pi_pos]))
      (hball (hsub hx)) t
    simpa only [F, F', mul_assoc] using hker.const_mul (G (Complex.exp ((t : ℂ) +
      (θ : ℂ) * Complex.I)))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hρ')
    hF_meas hF_int hF'_meas hF'_bound hbound_int hderiv
  have hfun : qLaplaceTransform q δ θ G =
      fun x ↦ ((Real.sqrt (2 * Real.pi * δ * Real.log q) : ℂ)⁻¹) * ∫ t : ℝ, F x t := by
    ext x; exact qLaplaceTransform_eq_kernel q δ θ G x
  rw [hfun]
  exact hres.2.differentiableAt.const_mul _

end BoundsAndHolomorphy

/-! ### Critical-order local holomorphy, uniform $L^1$ bound, and acceleration growth -/

section LocalAndGlobal

private lemma exists_radius_integrable_norm_bound_qLaplaceIntegrand
    {q δ θ ε : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2)
    {G : ℂ → ℂ} (hG : HasQExpGrowthOn q δ θ ε G) :
    ∃ r I₀ : ℝ, 0 < r ∧ 0 < I₀ ∧
      ∀ x ∈ dirOpenSector θ ε ∩ Metric.ball 0 r,
        Integrable (fun t : ℝ ↦
          G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t) ∧
        ∫ t : ℝ, ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
          qLaplaceKernel q δ θ x t‖ ≤ I₀ := by
  obtain ⟨hG_diff, C, hC, A, hA, hbd⟩ := hG
  have hlq : 0 < Real.log q := Real.log_pos hq
  set a : ℝ := δ * Real.log q
  have ha : 0 < a := mul_pos hδ hlq
  set r : ℝ := Real.exp (-(A + 1) * a)
  have hr : 0 < r := Real.exp_pos _
  set K_φ : ℝ := C * Real.exp ((Real.pi / 2) ^ 2 / (2 * a))
  have hK_φ : 0 < K_φ := by positivity
  set J₁ : ℝ := ∫ u : ℝ, Real.exp (-u ^ 2 / (2 * a) - u / 2)
  have hJ₁_nonneg : 0 ≤ J₁ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set I₀ : ℝ := K_φ * (J₁ + 1) + 1
  have hI₀ : 0 < I₀ := by positivity
  refine ⟨r, I₀, hr, hI₀, fun x hx ↦ ?_⟩
  have hx_sec : x ∈ dirOpenSector θ ε := hx.1
  have hx_ball : ‖x‖ < r := by simpa [Metric.mem_ball] using hx.2
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_sec.1
  set L : ℝ := Real.log ‖x‖
  have hL_lt : L < -(A + 1) * a := by
    have := Real.log_lt_log hx_pos hx_ball
    simpa [L, r, Real.log_exp] using this
  have hL_neg : L < 0 := by nlinarith
  let env : ℝ → ℝ := fun t ↦
    K_φ * (Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) +
      Set.indicator (Ioi 0) (fun s : ℝ ↦ Real.exp (-s)) t)
  have h1_int : Integrable (fun t : ℝ ↦ Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)) :=
    integrable_exp_neg_quad_sub_half ha L
  have h2_int : Integrable (Set.indicator (Ioi 0) (fun s : ℝ ↦ Real.exp (-s))) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr one_pos) 0
  have h_env_int : Integrable env := (h1_int.add h2_int).const_mul K_φ
  have hpt : ∀ t : ℝ,
      ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t‖ ≤ env t := by
    intro t
    have hmul_le0 := norm_qLaplaceIntegrand_le_of_growth hq hδ hε0 hC hbd hx_sec t
    have hden : 2 * δ * Real.log q = 2 * a := by dsimp only [a]; ring
    rw [hden] at hmul_le0
    have hK_le : C * Real.exp (ε ^ 2 / (2 * a)) ≤ K_φ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hε0.le hεpi 2) (by positivity)
    have hmul_le := hmul_le0.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
    refine hmul_le.trans (mul_le_mul_of_nonneg_left ?_ hK_φ.le)
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht, zero_pow two_ne_zero, zero_div, mul_zero, add_zero, Real.exp_zero,
        one_mul]
      have hind : 0 ≤ Set.indicator (Ioi 0) (fun s : ℝ ↦ Real.exp (-s)) t :=
        Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) t
      linarith
    · rw [max_eq_left ht.le, ← Real.exp_add, Set.indicator_of_mem ht]
      have hexp_le : t ^ 2 / (2 * a) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) ≤ -t := by
        have hident : t ^ 2 / (2 * a) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) =
            (A + L / a - 1 / 2) * t - L ^ 2 / (2 * a) + L / 2 := by
          field_simp [ha.ne']; ring
        rw [hident]
        have hLa : L / a < -(A + 1) := (div_lt_iff₀ ha).mpr (by linarith)
        have hsq : 0 ≤ L ^ 2 / (2 * a) := by positivity
        nlinarith
      have h1 : Real.exp (t ^ 2 / (2 * a) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)) ≤
          Real.exp (-t) := Real.exp_le_exp.mpr hexp_le
      linarith [Real.exp_pos (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)]
  have hint : Integrable (fun t : ℝ ↦
      G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t) :=
    h_env_int.mono' (continuous_qLaplaceIntegrand hε0 hG_diff x).aestronglyMeasurable
      (Filter.Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  have hle_int : ∫ t : ℝ, ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
      qLaplaceKernel q δ θ x t‖ ≤ ∫ t : ℝ, env t :=
    integral_mono hint.norm h_env_int hpt
  have henv_val : ∫ t : ℝ, env t = K_φ * (J₁ + 1) := by
    dsimp only [env]
    rw [integral_const_mul, integral_add h1_int h2_int,
      MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * a) - u / 2)) L,
      MeasureTheory.integral_indicator measurableSet_Ioi]
    simpa [J₁] using congrArg (fun z ↦ K_φ * (J₁ + z)) integral_exp_neg_Ioi_zero
  linarith

/-- **Local holomorphy and uniform boundedness at critical order $\delta$**:
if $G$ has $q$-exponential growth of order $\delta > 0$ on $S(\theta, \varepsilon)$
($0 < \varepsilon \le \pi/2$), then $\mathcal{L}_{q; \delta}^\theta(G)$ is holomorphic and
uniformly bounded on $S(\theta, \varepsilon) \cap B(0, r)$ for sufficiently small $r > 0$. -/
theorem exists_holomorphic_bounded_qLaplaceTransform_near_zero
    {q δ θ ε : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2)
    {G : ℂ → ℂ} (hG : HasQExpGrowthOn q δ θ ε G) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
      DifferentiableOn ℂ (qLaplaceTransform q δ θ G) (dirOpenSector θ ε ∩ Metric.ball 0 r) ∧
      (∀ x ∈ dirOpenSector θ ε ∩ Metric.ball 0 r, ‖qLaplaceTransform q δ θ G x‖ ≤ M) := by
  obtain ⟨r₁, I₀, hr₁, hI₀, hL1⟩ :=
    exists_radius_integrable_norm_bound_qLaplaceIntegrand hq hδ hε0 hεpi hG
  obtain ⟨hG_diff, C, hC, A, hA, hbd⟩ := hG
  have hlq : 0 < Real.log q := Real.log_pos hq
  set a : ℝ := δ * Real.log q
  have ha : 0 < a := mul_pos hδ hlq
  set r₂ : ℝ := Real.exp (-(A + 1) * a)
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ (Real.exp_pos _)
  set s_norm : ℝ := (Real.sqrt (2 * Real.pi * δ * Real.log q))⁻¹
  have hs_pos : 0 < s_norm := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨r, s_norm * I₀, hr, mul_pos hs_pos hI₀, ?_, ?_⟩
  · intro x₀ hx₀
    have hU_open : IsOpen (dirOpenSector θ ε ∩ Metric.ball 0 r) :=
      (isOpen_dirOpenSector θ ε).inter Metric.isOpen_ball
    obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀.1.1
    set ρ' : ℝ := min ρ (‖x₀‖ / 2)
    have hρ' : 0 < ρ' := lt_min hρ (half_pos hx₀_pos)
    have hballU' : Metric.ball x₀ ρ' ⊆ dirOpenSector θ ε ∩ Metric.ball 0 r :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hballU
    set B_L : ℝ := max |Real.log (‖x₀‖ / 2)| |Real.log (3 * ‖x₀‖ / 2)|
    have hB_L : 0 ≤ B_L := le_trans (abs_nonneg _) (le_max_left _ _)
    set K_neg : ℝ := a / 2 * (B_L / a + 2) ^ 2 + B_L / 2
    have hK_neg : 0 ≤ K_neg := by positivity
    set K₀ : ℝ := C * Real.exp (ε ^ 2 / (2 * a) + K_neg)
    have hK₀ : 0 ≤ K₀ := by positivity
    have hdiff_at : DifferentiableAt ℂ (qLaplaceTransform q δ θ G) x₀ := by
      refine differentiableAt_qLaplaceTransform_of_exp_bound hq hδ hε0 hεpi hG_diff hx₀.1
        hρ' hK₀ (hballU'.trans Set.inter_subset_left) fun x hx t ↦ ?_
      have hxU := hballU' hx
      have hx_sec : x ∈ dirOpenSector θ ε := hxU.1
      have hx_ball : ‖x‖ < r := by simpa [Metric.mem_ball] using hxU.2
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_sec.1
      set L : ℝ := Real.log ‖x‖
      have hL_lt : L < -(A + 1) * a := by
        have := Real.log_lt_log hx_pos (hx_ball.trans_le (min_le_right _ _))
        simpa [L, r₂, Real.log_exp] using this
      have hL_neg : L < 0 := by nlinarith
      obtain ⟨_, _, hlog_bd⟩ := ball_half_norm_log_bounds hx₀.1.1
        (Metric.ball_subset_ball (min_le_right _ _) hx)
      have hprod := norm_qLaplaceIntegrand_le_of_growth hq hδ hε0 hC hbd hx_sec t
      have hden : 2 * δ * Real.log q = 2 * a := by dsimp only [a]; ring
      rw [hden] at hprod
      refine hprod.trans ?_
      dsimp only [K₀]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      rcases le_or_gt t 0 with ht | ht
      · rw [max_eq_right ht, abs_of_nonpos ht, zero_pow two_ne_zero, zero_div, mul_zero,
          add_zero, zero_add]
        have hL_le : L ≤ B_L := (le_abs_self L).trans hlog_bd
        have hnegL_le : -L ≤ B_L := (neg_le_abs L).trans hlog_bd
        have hident : -(t - L) ^ 2 / (2 * a) - (t - L) / 2 - (-(3 / 2 : ℝ) * (-t)) =
            -(t ^ 2 / (2 * a)) + (L / a - 2) * t - L ^ 2 / (2 * a) + L / 2 := by
          field_simp [ha.ne']; ring
        have hlin_t : (L / a - 2) * t ≤ (B_L / a + 2) * (-t) := by
          have h1 : -(B_L / a) ≤ L / a := by
            rw [← neg_div]
            exact div_le_div_of_nonneg_right (by linarith) ha.le
          nlinarith
        have hsq_comp : -(t ^ 2 / (2 * a)) + (B_L / a + 2) * (-t) ≤
            a / 2 * (B_L / a + 2) ^ 2 := by
          have hnonneg : 0 ≤ (1 / (2 * a)) * (-t - a * (B_L / a + 2)) ^ 2 := by positivity
          have hexp : (1 / (2 * a)) * (-t - a * (B_L / a + 2)) ^ 2 =
              t ^ 2 / (2 * a) - (B_L / a + 2) * (-t) + a / 2 * (B_L / a + 2) ^ 2 := by
            field_simp [ha.ne']; ring
          linarith
        have hLsq : 0 ≤ L ^ 2 / (2 * a) := by positivity
        dsimp only [K_neg]
        linarith
      · rw [max_eq_left ht.le, abs_of_pos ht]
        have hident : t ^ 2 / (2 * a) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) =
            (A + L / a - 1 / 2) * t - L ^ 2 / (2 * a) + L / 2 := by
          field_simp [ha.ne']; ring
        have hLa : L / a < -(A + 1) := (div_lt_iff₀ ha).mpr (by linarith)
        have hsq : 0 ≤ L ^ 2 / (2 * a) := by positivity
        nlinarith
    exact hdiff_at.differentiableWithinAt
  · intro x hx
    have hx₁ : x ∈ dirOpenSector θ ε ∩ Metric.ball 0 r₁ :=
      ⟨hx.1, Metric.ball_subset_ball (min_le_left _ _) hx.2⟩
    rw [qLaplaceTransform_eq_kernel, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc s_norm * ‖∫ t : ℝ, G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
            qLaplaceKernel q δ θ x t‖
        ≤ s_norm * ∫ t : ℝ, ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
            qLaplaceKernel q δ θ x t‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hs_pos.le
      _ ≤ s_norm * I₀ := mul_le_mul_of_nonneg_left (hL1 x hx₁).2 hs_pos.le

/-- **Global holomorphy and $q$-Laplace acceleration growth theorem**:
if $0 < \delta < \alpha$, $0 < \varepsilon \le \pi/2$, and $G$ has $q$-exponential growth of
order $\alpha$ on $S(\theta, \varepsilon)$, then $\mathcal{L}_{q; \delta}^\theta(G)$ has
$q$-exponential growth of order $\alpha - \delta$ on $S(\theta, \varepsilon)$. -/
theorem hasQExpGrowthOn_qLaplaceTransform
    {q δ α θ ε : ℝ} (hq : 1 < q) (hδ : 0 < δ) (hδα : δ < α)
    (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2)
    {G : ℂ → ℂ} (hG : HasQExpGrowthOn q α θ ε G) :
    HasQExpGrowthOn q (α - δ) θ ε (qLaplaceTransform q δ θ G) := by
  obtain ⟨hG_diff, C, hC, A, hA, hbd⟩ := hG
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hβ : 0 < α - δ := sub_pos.mpr hδα
  have hα : 0 < α := hδ.trans hδα
  set a : ℝ := δ * Real.log q
  set b : ℝ := α * Real.log q
  set c : ℝ := (α - δ) * Real.log q
  have ha : 0 < a := mul_pos hδ hlq
  have hb : 0 < b := mul_pos hα hlq
  have hc : 0 < c := mul_pos hβ hlq
  have hcab : c = b - a := by dsimp only [a, b, c]; ring
  set κ : ℝ := c / (2 * a * b)
  have hκ : 0 < κ := by positivity
  have hκ_le : κ ≤ 1 / (2 * a) := by
    have : c / (2 * a * b) ≤ b / (2 * a * b) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsimp : b / (2 * a * b) = 1 / (2 * a) := by field_simp [ha.ne', hb.ne']
    linarith
  have hden_b : 2 * α * Real.log q = 2 * b := by dsimp only [b]; ring
  have hden_c : 2 * (α - δ) * Real.log q = 2 * c := by dsimp only [c]; ring
  refine ⟨?_, ?_⟩
  · -- Global holomorphy on `dirOpenSector θ ε`
    intro x₀ hx₀
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_dirOpenSector θ ε) x₀ hx₀
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀.1
    set ρ' : ℝ := min ρ (‖x₀‖ / 2)
    have hρ' : 0 < ρ' := lt_min hρ (half_pos hx₀_pos)
    have hball' : Metric.ball x₀ ρ' ⊆ dirOpenSector θ ε :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball
    set B_L : ℝ := max |Real.log (‖x₀‖ / 2)| |Real.log (3 * ‖x₀‖ / 2)|
    have hB_L : 0 ≤ B_L := le_trans (abs_nonneg _) (le_max_left _ _)
    set M_lin : ℝ := A + B_L / a + 2
    set K_const : ℝ := M_lin ^ 2 / (4 * κ) + B_L / 2
    set K₀ : ℝ := C * Real.exp (ε ^ 2 / (2 * a) + K_const)
    have hK₀ : 0 ≤ K₀ := by positivity
    have hdiff_at : DifferentiableAt ℂ (qLaplaceTransform q δ θ G) x₀ := by
      refine differentiableAt_qLaplaceTransform_of_exp_bound hq hδ hε0 hεpi hG_diff hx₀
        hρ' hK₀ hball' fun x hx t ↦ ?_
      have hx_sec : x ∈ dirOpenSector θ ε := hball' hx
      set L : ℝ := Real.log ‖x‖
      obtain ⟨_, _, hlog_bd⟩ := ball_half_norm_log_bounds hx₀.1
        (Metric.ball_subset_ball (min_le_right _ _) hx)
      have hprod := norm_qLaplaceIntegrand_le_of_growth hq hδ hε0 hC hbd hx_sec t
      rw [hden_b] at hprod
      refine hprod.trans ?_
      dsimp only [K₀]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have hquad_bound : (max t 0) ^ 2 / (2 * b) + A * max t 0 +
          (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) ≤
          -κ * t ^ 2 + (M_lin - 3 / 2) * |t| + B_L / 2 := by
        have hL_le : L ≤ B_L := (le_abs_self L).trans hlog_bd
        have hLt : (L / a - 1 / 2) * t ≤ (B_L / a + 1 / 2) * |t| := by
          have h1 : |L / a - 1 / 2| ≤ B_L / a + 1 / 2 := by
            calc |L / a - 1 / 2| ≤ |L / a| + |1 / 2| := abs_sub _ _
              _ = |L| / a + 1 / 2 := by rw [abs_div, abs_of_pos ha]; norm_num
              _ ≤ B_L / a + 1 / 2 := by gcongr
          calc (L / a - 1 / 2) * t ≤ |(L / a - 1 / 2) * t| := le_abs_self _
            _ = |L / a - 1 / 2| * |t| := abs_mul _ _
            _ ≤ (B_L / a + 1 / 2) * |t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
        have hLsq : 0 ≤ L ^ 2 / (2 * a) := by positivity
        have hexpand : -(t - L) ^ 2 / (2 * a) - (t - L) / 2 =
            -(1 / (2 * a)) * t ^ 2 + (L / a - 1 / 2) * t - L ^ 2 / (2 * a) + L / 2 := by
          field_simp [ha.ne']; ring
        rw [hexpand]
        rcases le_or_gt t 0 with ht | ht
        · rw [max_eq_right ht, zero_pow two_ne_zero, zero_div, mul_zero, add_zero, zero_add]
          have h1 : -(1 / (2 * a)) * t ^ 2 ≤ -κ * t ^ 2 := by nlinarith [sq_nonneg t]
          have h2 : (B_L / a + 1 / 2) * |t| ≤ (M_lin - 3 / 2) * |t| := by
            exact mul_le_mul_of_nonneg_right (by dsimp only [M_lin]; linarith) (abs_nonneg t)
          linarith
        · rw [max_eq_left ht.le]
          have hquad_coeff : t ^ 2 / (2 * b) + -(1 / (2 * a)) * t ^ 2 = -κ * t ^ 2 := by
            dsimp only [κ]; rw [hcab]; field_simp [ha.ne', hb.ne']; ring
          have hA_eq : A * t + (B_L / a + 1 / 2) * |t| = (M_lin - 3 / 2) * |t| := by
            rw [abs_of_pos ht]; dsimp only [M_lin]; ring
          linarith
      have hcomp : -κ * t ^ 2 + (M_lin - 3 / 2) * |t| + B_L / 2 ≤ -(3 / 2 : ℝ) * |t| + K_const := by
        have hsq : 0 ≤ κ * (|t| - M_lin / (2 * κ)) ^ 2 := by positivity
        have h1 : κ * (|t| - M_lin / (2 * κ)) ^ 2 =
            κ * |t| ^ 2 - M_lin * |t| + M_lin ^ 2 / (4 * κ) := by
          field_simp [hκ.ne']; ring
        rw [sq_abs] at h1
        dsimp only [K_const]; linarith
      linarith
    exact hdiff_at.differentiableWithinAt
  · -- Global `q`-exponential growth bound of order `α - δ`
    set K_φ : ℝ := C * Real.exp (ε ^ 2 / (2 * a))
    have hK_φ : 0 < K_φ := by positivity
    set s_norm : ℝ := (Real.sqrt (2 * Real.pi * δ * Real.log q))⁻¹
    have hs_pos : 0 < s_norm := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    set J₁ : ℝ := ∫ u : ℝ, Real.exp (-u ^ 2 / (2 * a) - u / 2)
    have hJ₁_nonneg : 0 ≤ J₁ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    set J₂ : ℝ := ∫ t : ℝ, Real.exp (-κ * t ^ 2 + (A - 1 / 2) * t)
    have hJ₂_nonneg : 0 ≤ J₂ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    set J₃ : ℝ := Real.exp ((A - 1 / 2) ^ 2 * a * b / (2 * c)) * ∫ u : ℝ, Real.exp (-κ * u ^ 2)
    have hJ₃_nonneg : 0 ≤ J₃ :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    set C' : ℝ := s_norm * K_φ * (J₁ + max J₂ J₃) + 1
    have hC' : 0 < C' := by positivity
    set A' : ℝ := A * b / c
    have hA' : 0 ≤ A' := by positivity
    refine ⟨C', hC', A', hA', fun x hx ↦ ?_⟩
    set L : ℝ := Real.log ‖x‖
    rw [hden_c, qLaplaceTransform_eq_kernel, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hbase : ∀ t : ℝ,
        ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t‖ ≤
          K_φ * (Real.exp ((max t 0) ^ 2 / (2 * b) + A * max t 0) *
            Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)) := by
      intro t
      have := norm_qLaplaceIntegrand_le_of_growth hq hδ hε0 hC hbd hx t
      rwa [hden_b] at this
    rcases le_or_gt L 0 with hL | hL
    · rw [max_eq_right hL, zero_pow two_ne_zero, zero_div, mul_zero, add_zero, Real.exp_zero,
        mul_one]
      let env : ℝ → ℝ := fun t ↦
        K_φ * (Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) +
          Real.exp (-κ * t ^ 2 + (A - 1 / 2) * t))
      have h1_int := integrable_exp_neg_quad_sub_half ha L
      have h2_int := integrable_exp_neg_quad_add_lin (b := A - 1 / 2) hκ
      have henv_int : Integrable env := (h1_int.add h2_int).const_mul K_φ
      have hpt : ∀ t : ℝ,
          ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t‖ ≤
            env t := by
        intro t
        refine (hbase t).trans (mul_le_mul_of_nonneg_left ?_ hK_φ.le)
        rcases le_or_gt t 0 with ht | ht
        · rw [max_eq_right ht, zero_pow two_ne_zero, zero_div, mul_zero, add_zero,
            Real.exp_zero, one_mul]
          linarith [Real.exp_pos (-κ * t ^ 2 + (A - 1 / 2) * t)]
        · rw [max_eq_left ht.le, ← Real.exp_add]
          have hexp_le : t ^ 2 / (2 * b) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) ≤
              -κ * t ^ 2 + (A - 1 / 2) * t := by
            have hident : t ^ 2 / (2 * b) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) =
                -κ * t ^ 2 + (A - 1 / 2) * t + (L / a) * t - L ^ 2 / (2 * a) + L / 2 := by
              dsimp only [κ]; rw [hcab]; field_simp [ha.ne', hb.ne']; ring
            rw [hident]
            have hLt : (L / a) * t ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hL ha.le) ht.le
            have hLsq : 0 ≤ L ^ 2 / (2 * a) := by positivity
            linarith
          linarith [Real.exp_le_exp.mpr hexp_le,
            Real.exp_pos (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)]
      have hint : Integrable (fun t : ℝ ↦
          G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t) :=
        henv_int.mono' (continuous_qLaplaceIntegrand hε0 hG_diff x).aestronglyMeasurable
          (Filter.Eventually.of_forall hpt)
      have hle_int : ∫ t : ℝ, ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
          qLaplaceKernel q δ θ x t‖ ≤ K_φ * (J₁ + J₂) := by
        calc _ ≤ ∫ t : ℝ, env t := integral_mono hint.norm henv_int hpt
          _ = K_φ * ((∫ t : ℝ, Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)) + J₂) := by
              dsimp only [env]; rw [integral_const_mul, integral_add h1_int h2_int]
          _ = K_φ * (J₁ + J₂) := by
              rw [MeasureTheory.integral_sub_right_eq_self
                (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * a) - u / 2)) L]
      calc s_norm * ‖∫ t : ℝ, G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
              qLaplaceKernel q δ θ x t‖
          ≤ s_norm * ∫ t : ℝ, ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
              qLaplaceKernel q δ θ x t‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hs_pos.le
        _ ≤ s_norm * (K_φ * (J₁ + J₂)) := mul_le_mul_of_nonneg_left hle_int hs_pos.le
        _ ≤ C' := by
            have : J₂ ≤ max J₂ J₃ := le_max_left _ _
            dsimp only [C']; nlinarith [mul_pos hs_pos hK_φ]
    · rw [max_eq_left hL.le]
      set E_L : ℝ := Real.exp (L ^ 2 / (2 * c) + A' * L)
      have hE_L_ge : 1 ≤ E_L := Real.one_le_exp (by positivity)
      set p : ℝ := L / a + A - 1 / 2
      set shift : ℝ := p / (2 * κ)
      let env : ℝ → ℝ := fun t ↦
        K_φ * (Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) +
          Real.exp ((A - 1 / 2) ^ 2 * a * b / (2 * c)) * E_L *
            Real.exp (-κ * (t - shift) ^ 2))
      have h1_int := integrable_exp_neg_quad_sub_half ha L
      have h2_int : Integrable (fun t : ℝ ↦
          Real.exp ((A - 1 / 2) ^ 2 * a * b / (2 * c)) * E_L *
            Real.exp (-κ * (t - shift) ^ 2)) :=
        ((integrable_exp_neg_mul_sq hκ).comp_sub_right shift).const_mul _
      have henv_int : Integrable env := (h1_int.add h2_int).const_mul K_φ
      have hpt : ∀ t : ℝ,
          ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t‖ ≤
            env t := by
        intro t
        refine (hbase t).trans (mul_le_mul_of_nonneg_left ?_ hK_φ.le)
        rcases le_or_gt t 0 with ht | ht
        · rw [max_eq_right ht, zero_pow two_ne_zero, zero_div, mul_zero, add_zero,
            Real.exp_zero, one_mul]
          have hpos : 0 ≤ Real.exp ((A - 1 / 2) ^ 2 * a * b / (2 * c)) * E_L *
              Real.exp (-κ * (t - shift) ^ 2) := by positivity
          linarith
        · rw [max_eq_left ht.le, ← Real.exp_add]
          have hcomp : t ^ 2 / (2 * b) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) ≤
              (A - 1 / 2) ^ 2 * a * b / (2 * c) + (L ^ 2 / (2 * c) + A' * L) +
                (-κ * (t - shift) ^ 2) := by
            have hident : t ^ 2 / (2 * b) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2) -
                ((A - 1 / 2) ^ 2 * a * b / (2 * c) + (L ^ 2 / (2 * c) + A' * L) +
                  (-κ * (t - shift) ^ 2)) = -(a / (2 * c)) * L := by
              dsimp only [shift, p, κ, A']
              rw [hcab]; field_simp [ha.ne', hb.ne', (show b - a ≠ 0 by linarith)]; ring
            have hpos : 0 ≤ (a / (2 * c)) * L := by positivity
            linarith
          have hle : Real.exp (t ^ 2 / (2 * b) + A * t + (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)) ≤
              Real.exp ((A - 1 / 2) ^ 2 * a * b / (2 * c)) * E_L *
                Real.exp (-κ * (t - shift) ^ 2) := by
            dsimp only [E_L]; rw [← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.mpr hcomp
          linarith [Real.exp_pos (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)]
      have hint : Integrable (fun t : ℝ ↦
          G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) * qLaplaceKernel q δ θ x t) :=
        henv_int.mono' (continuous_qLaplaceIntegrand hε0 hG_diff x).aestronglyMeasurable
          (Filter.Eventually.of_forall hpt)
      have hle_int : ∫ t : ℝ, ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
          qLaplaceKernel q δ θ x t‖ ≤ K_φ * (J₁ + J₃ * E_L) := by
        calc _ ≤ ∫ t : ℝ, env t := integral_mono hint.norm henv_int hpt
          _ = K_φ * ((∫ t : ℝ, Real.exp (-(t - L) ^ 2 / (2 * a) - (t - L) / 2)) +
                Real.exp ((A - 1 / 2) ^ 2 * a * b / (2 * c)) * E_L *
                  ∫ t : ℝ, Real.exp (-κ * (t - shift) ^ 2)) := by
              dsimp only [env]
              rw [integral_const_mul, integral_add h1_int h2_int, integral_const_mul]
          _ = K_φ * (J₁ + J₃ * E_L) := by
              rw [MeasureTheory.integral_sub_right_eq_self
                    (fun u : ℝ ↦ Real.exp (-u ^ 2 / (2 * a) - u / 2)) L,
                MeasureTheory.integral_sub_right_eq_self
                    (fun u : ℝ ↦ Real.exp (-κ * u ^ 2)) shift]
              dsimp only [J₃]; ring
      calc s_norm * ‖∫ t : ℝ, G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
              qLaplaceKernel q δ θ x t‖
          ≤ s_norm * ∫ t : ℝ, ‖G (Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) *
              qLaplaceKernel q δ θ x t‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hs_pos.le
        _ ≤ s_norm * (K_φ * (J₁ + J₃ * E_L)) := mul_le_mul_of_nonneg_left hle_int hs_pos.le
        _ ≤ C' * E_L := by
            have hJ₁_le : J₁ ≤ J₁ * E_L := le_mul_of_one_le_right hJ₁_nonneg hE_L_ge
            have hJ₃_le : J₃ * E_L ≤ max J₂ J₃ * E_L :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
            dsimp only [C']; nlinarith [mul_pos hs_pos hK_φ]

end LocalAndGlobal

/-! ### Term-by-term acceleration of shifted series -/

section TermByTerm

private lemma summable_pow_mul_q_inv_tri {q γ : ℝ} (hq : 1 < q) (hγ : 0 < γ)
    (M : ℝ) (hM : 0 ≤ M) :
    Summable (fun m : ℕ ↦ M ^ m * q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2)) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hlq : 0 < Real.log q := Real.log_pos hq
  set α : ℝ := γ * Real.log q
  have hα : 0 < α := mul_pos hγ hlq
  set L : ℝ := Real.log (max (2 * M) 1)
  set U : ℝ := Real.exp (L ^ 2 / (2 * α) + L / 2 + α / 8)
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    ((summable_geometric_two).mul_left U)
  have h2M_pos : 0 < max (2 * M) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_le : (2 * M) ^ m ≤ (max (2 * M) 1) ^ m :=
    pow_le_pow_left₀ (by positivity) (le_max_left _ _) m
  have hpow : (max (2 * M) 1) ^ m = Real.exp ((m : ℝ) * L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2M_pos]; congr 1; ring
  have hq_exp : q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2) =
      Real.exp (-α * ((m : ℝ) * ((m : ℝ) - 1) / 2)) := by
    rw [Real.rpow_def_of_pos hq_pos, natCast_mul_pred]; congr 1; dsimp only [α]; ring
  have hbound : (2 * M) ^ m * q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2) ≤ U := by
    refine (mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hq_pos.le _)).trans ?_
    rw [hpow, hq_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hquad : (m : ℝ) * L + -α * ((m : ℝ) * ((m : ℝ) - 1) / 2) =
        -(α / 2) * ((m : ℝ) - (L / α + 1 / 2)) ^ 2 + (L ^ 2 / (2 * α) + L / 2 + α / 8) := by
      field_simp [hα.ne']; ring
    have hsq : 0 ≤ (α / 2) * ((m : ℝ) - (L / α + 1 / 2)) ^ 2 := by positivity
    linarith
  have hsplit : M ^ m * q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2) =
      ((2 * M) ^ m * q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2)) * (1 / 2 : ℝ) ^ m := by
    rw [mul_pow, one_div, inv_pow]
    have h2 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m (by norm_num))
    calc M ^ m * q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2)
        = M ^ m * q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2) * 1 := (mul_one _).symm
      _ = M ^ m * q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2) * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹) := by
          rw [h2]
      _ = (2 ^ m * M ^ m * q ^ (-γ * ((m * (m - 1) : ℕ) : ℝ) / 2)) * ((2 : ℝ) ^ m)⁻¹ := by ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hbound (by positivity)

private lemma mul_pred_mono {a b : ℕ} (h : a ≤ b) : a * (a - 1) ≤ b * (b - 1) :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

private lemma integrable_finset_sum_priv {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun u : ℝ ↦ ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun u : ℝ ↦ ∑ i ∈ insert a s, f i u) =
        fun u : ℝ ↦ f a u + ∑ i ∈ s, f i u := by ext u; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_priv {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ u : ℝ, (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun u : ℝ ↦ ∑ i ∈ insert a s, f i u) =
        fun u : ℝ ↦ f a u + ∑ i ∈ s, f i u := by ext u; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_priv s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma pureSlope_exponent_shift (k k' ℓ : ℕ+) (hk : k < k') (hkl : k' ≤ ℓ) (j m : ℕ) :
    ((j * (ℓ : ℕ) + m : ℕ) : ℝ) * ((k : ℝ)⁻¹ - (k' : ℝ)⁻¹) -
        ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) / (k : ℝ) =
      -(((j * ((ℓ : ℕ) - (k' : ℕ)) + m : ℕ) : ℝ) / (k' : ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk'_ne : (k' : ℝ) ≠ 0 := by positivity
  have hkl_nat : (k' : ℕ) ≤ (ℓ : ℕ) := hkl
  have hkl_k : (k : ℕ) ≤ (ℓ : ℕ) := le_trans (le_of_lt hk) hkl
  push_cast [Nat.cast_sub hkl_nat, Nat.cast_sub hkl_k]
  field_simp [hk_ne, hk'_ne]; ring

private lemma pureSlope_exponent_quad (k k' : ℕ+) (s : ℕ) :
    -(((s * (s - 1) : ℕ) : ℝ) / (2 * (k : ℝ))) +
        ((k : ℝ)⁻¹ - (k' : ℝ)⁻¹) * ((s * (s - 1) : ℕ) : ℝ) / 2 =
      -(((s * (s - 1) : ℕ) : ℝ) / (2 * (k' : ℝ))) := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk'_ne : (k' : ℝ) ≠ 0 := by positivity
  field_simp [hk_ne, hk'_ne]; ring

/-- **Term-by-term acceleration of shifted $q$-Gevrey series**:
for slopes $k < k' \le \ell$, $q > 1$, $0 < \varepsilon \le \pi/2$, exponentially bounded
coefficients $c_{j, m}$ ($0 \le j \le d$, $m \ge 0$), and $G$ with $q$-exponential growth of
order $k^{-1} - (k')^{-1}$ on $S(\theta, \varepsilon)$, Zhang's $q$-Laplace transform
$\mathcal{L}_{q; k^{-1} - (k')^{-1}}^\theta$ commutes term-by-term with the double sum
$\sum_{j=0}^d \sum_{m=0}^\infty$ on $S(\theta, \varepsilon) \cap B(0, r)$ for sufficiently
small $r > 0$. -/
theorem qLaplaceTransform_tsum_pureSlopeTerm
    {q θ ε : ℝ} (hq : 1 < q) (k k' ℓ : ℕ+) (hk : k < k') (hkl : k' ≤ ℓ)
    (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2)
    (d : ℕ) (c : ℕ → ℕ → ℂ)
    (hc : ∃ C₀ R₀ : ℝ, 0 ≤ C₀ ∧ 0 < R₀ ∧ ∀ j ≤ d, ∀ m : ℕ, ‖c j m‖ ≤ C₀ * R₀ ^ m)
    {G : ℂ → ℂ} (hG : HasQExpGrowthOn q ((k : ℝ)⁻¹ - (k' : ℝ)⁻¹) θ ε G) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ dirOpenSector θ ε ∩ Metric.ball 0 r,
      qLaplaceTransform q ((k : ℝ)⁻¹ - (k' : ℝ)⁻¹) θ
        (fun ξ ↦ ∑ j ∈ Finset.range (d + 1), ∑' m : ℕ,
          c j m *
            ((q ^ (-(((j * (ℓ : ℕ) + m) * (j * (ℓ : ℕ) + m - 1) : ℕ) : ℝ) /
              (2 * (k : ℝ))) : ℝ) : ℂ) *
            ξ ^ (j * (ℓ : ℕ) + m) *
            G (((q ^ (-(((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) / (k : ℝ))) : ℝ) : ℂ) * ξ)) x =
      ∑ j ∈ Finset.range (d + 1), ∑' m : ℕ,
        c j m *
          ((q ^ (-(((j * (ℓ : ℕ) + m) * (j * (ℓ : ℕ) + m - 1) : ℕ) : ℝ) /
            (2 * (k' : ℝ))) : ℝ) : ℂ) *
          x ^ (j * (ℓ : ℕ) + m) *
          qLaplaceTransform q ((k : ℝ)⁻¹ - (k' : ℝ)⁻¹) θ G
            (((q ^ (-(((j * ((ℓ : ℕ) - (k' : ℕ)) + m : ℕ) : ℝ) / (k' : ℝ))) : ℝ) : ℂ) * x) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hk_lt_real : (k : ℝ) < (k' : ℝ) := Nat.cast_lt.mpr hk
  have hδ : 0 < (k : ℝ)⁻¹ - (k' : ℝ)⁻¹ :=
    sub_pos.mpr (inv_strictAnti₀ (by positivity) hk_lt_real)
  set δ : ℝ := (k : ℝ)⁻¹ - (k' : ℝ)⁻¹
  obtain ⟨r, I₀, hr, hI₀, hL1⟩ :=
    exists_radius_integrable_norm_bound_qLaplaceIntegrand hq hδ hε0 hεpi hG
  obtain ⟨_, C_G, hC_G, A_G, hA_G, hG_bd⟩ := hG
  obtain ⟨C₀, R₀, hC₀, hR₀, hc_bd⟩ := hc
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  have hx_sec : x ∈ dirOpenSector θ ε := hx.1
  have hx_ne : x ≠ 0 := hx_sec.1
  have hx_ball : ‖x‖ < r := by simpa [Metric.mem_ball] using hx.2
  let s : ℕ → ℕ → ℕ := fun j m ↦ j * (ℓ : ℕ) + m
  let t : ℕ → ℕ → ℝ := fun j m ↦ ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) / (k : ℝ)
  let t' : ℕ → ℕ → ℝ := fun j m ↦ ((j * ((ℓ : ℕ) - (k' : ℕ)) + m : ℕ) : ℝ) / (k' : ℝ)
  let coef : ℕ → ℕ → ℂ := fun j m ↦
    c j m * ((q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k : ℝ)))) : ℝ) : ℂ)
  let coef' : ℕ → ℕ → ℂ := fun j m ↦
    c j m * ((q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k' : ℝ)))) : ℝ) : ℂ)
  let F : ℕ → ℕ → ℝ → ℂ := fun j m u ↦
    coef j m *
      ((Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ^ (s j m) *
        G (((q ^ (-(t j m)) : ℝ) : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) *
      qLaplaceKernel q δ θ x u
  have hpow_shift : ∀ j m, ((s j m : ℝ) * δ - t j m) = -(t' j m) :=
    fun j m ↦ pureSlope_exponent_shift k k' ℓ hk hkl j m
  have hq_mul : ∀ j m,
      ((q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k : ℝ)))) : ℝ) : ℂ) *
        ((q ^ (δ * ((s j m * (s j m - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
      ((q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k' : ℝ)))) : ℝ) : ℂ) := by
    intro j m
    rw [← Complex.ofReal_mul, ← Real.rpow_add hq_pos]
    congr 2; exact pureSlope_exponent_quad k k' (s j m)
  have hF_shift : ∀ j m (v : ℝ),
      F j m (v + t j m * Real.log q) =
        (coef' j m * x ^ (s j m)) *
          (G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) *
            qLaplaceKernel q δ θ (((q ^ (-(t' j m)) : ℝ) : ℂ) * x) v) := by
    intro j m v
    dsimp only [F]
    have hpt := qLaplaceIntegrand_mul_pow_comp_scale hq hδ θ G (s j m) (t j m) hx_ne v
    rw [hpow_shift j m] at hpt
    calc coef j m * ((Complex.exp (((v + t j m * Real.log q : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) ^
              (s j m) *
            G (((q ^ (-(t j m)) : ℝ) : ℂ) *
              Complex.exp (((v + t j m * Real.log q : ℝ) : ℂ) + (θ : ℂ) * Complex.I))) *
          qLaplaceKernel q δ θ x (v + t j m * Real.log q)
        = coef j m * ((Complex.exp (((v + t j m * Real.log q : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) ^
              (s j m) *
            G (((q ^ (-(t j m)) : ℝ) : ℂ) *
              Complex.exp (((v + t j m * Real.log q : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) *
            qLaplaceKernel q δ θ x (v + t j m * Real.log q)) := by ring
      _ = coef j m * (((q ^ (δ * ((s j m * (s j m - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
            x ^ (s j m) * (G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) *
              qLaplaceKernel q δ θ (((q ^ (-(t' j m)) : ℝ) : ℂ) * x) v)) := by rw [hpt]
      _ = (c j m * (((q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k : ℝ)))) : ℝ) : ℂ) *
              ((q ^ (δ * ((s j m * (s j m - 1) : ℕ) : ℝ) / 2) : ℝ) : ℂ)) * x ^ (s j m)) *
            (G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) *
              qLaplaceKernel q δ θ (((q ^ (-(t' j m)) : ℝ) : ℂ) * x) v) := by
          dsimp only [coef]; ring
      _ = (coef' j m * x ^ (s j m)) *
            (G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) *
              qLaplaceKernel q δ θ (((q ^ (-(t' j m)) : ℝ) : ℂ) * x) v) := by
          rw [hq_mul j m]
  have hy_mem : ∀ j m, ((q ^ (-(t' j m)) : ℝ) : ℂ) * x ∈ dirOpenSector θ ε ∩ Metric.ball 0 r := by
    intro j m
    have hpos : 0 < q ^ (-(t' j m)) := Real.rpow_pos_of_pos hq_pos _
    refine ⟨real_mul_mem_dirOpenSector hpos hx_sec, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have ht'_nonneg : 0 ≤ t' j m := by dsimp only [t']; positivity
    have hle_one : q ^ (-(t' j m)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
    calc q ^ (-(t' j m)) * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hle_one (norm_nonneg x)
      _ = ‖x‖ := one_mul _
      _ < r := hx_ball
  have hF_int : ∀ j m, Integrable (F j m) := by
    intro j m
    have hshifted : Integrable (fun v : ℝ ↦ F j m (v + t j m * Real.log q)) := by
      simp_rw [hF_shift]; exact ((hL1 _ (hy_mem j m)).1).const_mul _
    simpa using hshifted.comp_sub_right (t j m * Real.log q)
  have hF_norm_sum : ∀ j ≤ d, Summable (fun m : ℕ ↦ ∫ u : ℝ, ‖F j m u‖) := by
    intro j hj
    have hsum_base :=
      summable_pow_mul_q_inv_tri hq (inv_pos.mpr (by positivity : (0 : ℝ) < (k' : ℝ)))
      (R₀ * ‖x‖) (by positivity)
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hsum_base.mul_left (C₀ * ‖x‖ ^ (j * (ℓ : ℕ)) * I₀))
    have hshift_norm : ∫ u : ℝ, ‖F j m u‖ =
        ‖coef' j m * x ^ (s j m)‖ *
          ∫ v : ℝ, ‖G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) *
            qLaplaceKernel q δ θ (((q ^ (-(t' j m)) : ℝ) : ℂ) * x) v‖ := by
      rw [← MeasureTheory.integral_add_right_eq_self (fun u ↦ ‖F j m u‖) (t j m * Real.log q)]
      simp_rw [hF_shift, norm_mul]
      exact integral_const_mul _ _
    rw [hshift_norm]
    have hI_le := (hL1 _ (hy_mem j m)).2
    have hcoef_le : ‖coef' j m * x ^ (s j m)‖ ≤
        (C₀ * ‖x‖ ^ (j * (ℓ : ℕ))) *
          ((R₀ * ‖x‖) ^ m * q ^ (-(k' : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2)) := by
      dsimp only [coef']
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _), norm_pow]
      have hq_mono : q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k' : ℝ)))) ≤
          q ^ (-(k' : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
        have hreal : ((m * (m - 1) : ℕ) : ℝ) ≤ ((s j m * (s j m - 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (mul_pred_mono (Nat.le_add_left m _))
        rw [show -(k' : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2 =
            -(((m * (m - 1) : ℕ) : ℝ) / (2 * (k' : ℝ))) by ring]
        exact neg_le_neg (div_le_div_of_nonneg_right hreal (by positivity))
      have hpow_split : ‖x‖ ^ (s j m) = ‖x‖ ^ (j * (ℓ : ℕ)) * ‖x‖ ^ m := by
        dsimp only [s]; rw [pow_add]
      rw [hpow_split, mul_pow]
      calc ‖c j m‖ * q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k' : ℝ)))) *
              (‖x‖ ^ (j * (ℓ : ℕ)) * ‖x‖ ^ m)
          ≤ (C₀ * R₀ ^ m) * q ^ (-(k' : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2) *
              (‖x‖ ^ (j * (ℓ : ℕ)) * ‖x‖ ^ m) := by gcongr; exact hc_bd j hj m
        _ = (C₀ * ‖x‖ ^ (j * (ℓ : ℕ))) *
              (R₀ ^ m * ‖x‖ ^ m * q ^ (-(k' : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2)) := by ring
    calc ‖coef' j m * x ^ (s j m)‖ *
            ∫ v : ℝ, ‖G (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) *
              qLaplaceKernel q δ θ (((q ^ (-(t' j m)) : ℝ) : ℂ) * x) v‖
        ≤ ((C₀ * ‖x‖ ^ (j * (ℓ : ℕ))) *
            ((R₀ * ‖x‖) ^ m * q ^ (-(k' : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2))) * I₀ :=
          mul_le_mul hcoef_le hI_le (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ = C₀ * ‖x‖ ^ (j * (ℓ : ℕ)) * I₀ *
            ((R₀ * ‖x‖) ^ m * q ^ (-(k' : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2)) := by ring
  -- Pointwise summability of `F j · u` for every `j ≤ d` and `u : ℝ`
  have hF_pt_sum : ∀ j ≤ d, ∀ u : ℝ, Summable (fun m : ℕ ↦ F j m u) := by
    intro j hj u
    set M_u : ℝ := C_G * Real.exp ((max u 0) ^ 2 / (2 * δ * Real.log q) + A_G * max u 0)
    have hsum_u := summable_pow_mul_q_inv_tri hq (inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ)))
      (R₀ * Real.exp u) (by positivity)
    refine Summable.of_norm_bounded (g := fun m : ℕ ↦
        (C₀ * (Real.exp u) ^ (j * (ℓ : ℕ)) * M_u * ‖qLaplaceKernel q δ θ x u‖) *
          ((R₀ * Real.exp u) ^ m * q ^ (-(k : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2)))
      (hsum_u.mul_left _) fun m ↦ ?_
    have hξ_mem : ((q ^ (-(t j m)) : ℝ) : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) ∈
        dirOpenSector θ ε :=
      real_mul_mem_dirOpenSector (Real.rpow_pos_of_pos hq_pos _)
        (exp_add_mul_I_mem_dirOpenSector hε0 u)
    have hξ_norm : ‖((q ^ (-(t j m)) : ℝ) : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
        Real.exp u := by
      have hpos : 0 < q ^ (-(t j m)) := Real.rpow_pos_of_pos hq_pos _
      have ht_nonneg : 0 ≤ t j m := by dsimp only [t]; positivity
      have hle_one : q ^ (-(t j m)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.norm_exp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      calc q ^ (-(t j m)) * Real.exp u ≤ 1 * Real.exp u :=
            mul_le_mul_of_nonneg_right hle_one (Real.exp_pos u).le
        _ = Real.exp u := one_mul _
    have hlog_le : max (Real.log ‖((q ^ (-(t j m)) : ℝ) : ℂ) *
        Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖) 0 ≤ max u 0 := by
      refine max_le_max_right 0 ?_
      have hpos_norm : 0 < ‖((q ^ (-(t j m)) : ℝ) : ℂ) *
          Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hξ_mem.1
      simpa [Real.log_exp] using Real.log_le_log hpos_norm hξ_norm
    have hG_le : ‖G (((q ^ (-(t j m)) : ℝ) : ℂ) *
        Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))‖ ≤ M_u := by
      refine (hG_bd _ hξ_mem).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_G.le)
      have hlq : 0 < Real.log q := Real.log_pos hq
      have hsq : (max (Real.log ‖((q ^ (-(t j m)) : ℝ) : ℂ) *
          Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖) 0) ^ 2 ≤ (max u 0) ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) hlog_le 2
      have h1 : _ / (2 * δ * Real.log q) ≤ (max u 0) ^ 2 / (2 * δ * Real.log q) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hlog_le hA_G
      linarith
    have hq_mono : q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k : ℝ)))) ≤
        q ^ (-(k : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
      have hreal : ((m * (m - 1) : ℕ) : ℝ) ≤ ((s j m * (s j m - 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (mul_pred_mono (Nat.le_add_left m _))
      rw [show -(k : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2 =
          -(((m * (m - 1) : ℕ) : ℝ) / (2 * (k : ℝ))) by ring]
      exact neg_le_neg (div_le_div_of_nonneg_right hreal (by positivity))
    have hexp_norm : ‖Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp u := by
      rw [Complex.norm_exp]; simp
    dsimp only [F, coef]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hexp_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
    have hpow_split : (Real.exp u) ^ (s j m) = (Real.exp u) ^ (j * (ℓ : ℕ)) * (Real.exp u) ^ m := by
      dsimp only [s]; rw [pow_add]
    rw [hpow_split, mul_pow]
    calc ‖c j m‖ * q ^ (-(((s j m * (s j m - 1) : ℕ) : ℝ) / (2 * (k : ℝ)))) *
            ((Real.exp u) ^ (j * (ℓ : ℕ)) * (Real.exp u) ^ m *
              ‖G (((q ^ (-(t j m)) : ℝ) : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))‖) *
            ‖qLaplaceKernel q δ θ x u‖
        ≤ (C₀ * R₀ ^ m) * q ^ (-(k : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2) *
            ((Real.exp u) ^ (j * (ℓ : ℕ)) * (Real.exp u) ^ m * M_u) *
            ‖qLaplaceKernel q δ θ x u‖ := by gcongr; exact hc_bd j hj m
      _ = (C₀ * (Real.exp u) ^ (j * (ℓ : ℕ)) * M_u * ‖qLaplaceKernel q δ θ x u‖) *
            (R₀ ^ m * (Real.exp u) ^ m * q ^ (-(k : ℝ)⁻¹ * ((m * (m - 1) : ℕ) : ℝ) / 2)) := by
          ring
  -- Swap `∑ j` and `∑' m`, then commute `∫` with `∑' m` and `∑ j`
  let G_m : ℕ → ℝ → ℂ := fun m u ↦ ∑ j ∈ Finset.range (d + 1), F j m u
  have hG_m_int : ∀ m : ℕ, Integrable (G_m m) := fun m ↦
    integrable_finset_sum_priv (Finset.range (d + 1)) (fun j u ↦ F j m u) (fun j _ ↦ hF_int j m)
  have hG_m_norm_sum : Summable (fun m : ℕ ↦ ∫ u : ℝ, ‖G_m m u‖) := by
    have hsum_fin : Summable (fun m : ℕ ↦ ∑ j ∈ Finset.range (d + 1), ∫ u : ℝ, ‖F j m u‖) :=
      summable_sum fun j hj ↦ hF_norm_sum j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hsum_fin
    have hdom_m : ∀ u : ℝ, ‖G_m m u‖ ≤ ∑ j ∈ Finset.range (d + 1), ‖F j m u‖ :=
      fun u ↦ norm_sum_le _ _
    have hint_sum_norm : Integrable (fun u : ℝ ↦ ∑ j ∈ Finset.range (d + 1), ‖F j m u‖) :=
      integrable_finset_sum_priv (Finset.range (d + 1)) (fun j u ↦ ‖F j m u‖)
        (fun j _ ↦ (hF_int j m).norm)
    have hint_eq : ∫ u : ℝ, (∑ j ∈ Finset.range (d + 1), ‖F j m u‖) =
        ∑ j ∈ Finset.range (d + 1), ∫ u : ℝ, ‖F j m u‖ :=
      integral_finset_sum_priv (Finset.range (d + 1)) (fun j u ↦ ‖F j m u‖)
        (fun j _ ↦ (hF_int j m).norm)
    calc ∫ u : ℝ, ‖G_m m u‖ ≤ ∫ u : ℝ, (∑ j ∈ Finset.range (d + 1), ‖F j m u‖) :=
          integral_mono (hG_m_int m).norm hint_sum_norm hdom_m
      _ = ∑ j ∈ Finset.range (d + 1), ∫ u : ℝ, ‖F j m u‖ := hint_eq
  rw [qLaplaceTransform_eq_kernel]
  have hrewrite_integrand :
      (fun u : ℝ ↦ (∑ j ∈ Finset.range (d + 1), ∑' m : ℕ,
          c j m *
            ((q ^ (-(((j * (ℓ : ℕ) + m) * (j * (ℓ : ℕ) + m - 1) : ℕ) : ℝ) /
              (2 * (k : ℝ))) : ℝ) : ℂ) *
            (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ^ (j * (ℓ : ℕ) + m) *
            G (((q ^ (-(((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) / (k : ℝ))) : ℝ) : ℂ) *
              Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) * qLaplaceKernel q δ θ x u) =
        fun u : ℝ ↦ ∑' m : ℕ, G_m m u := by
    ext u
    rw [Finset.sum_mul]
    have hswap : (∑ j ∈ Finset.range (d + 1), (∑' m : ℕ, F j m u)) =
        ∑' m : ℕ, ∑ j ∈ Finset.range (d + 1), F j m u :=
      (Summable.tsum_finsetSum fun j hj ↦
        hF_pt_sum j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) u).symm
    rw [← hswap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F, coef, s, t]; simp only [neg_div]; ring
  rw [hrewrite_integrand,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_m_int hG_m_norm_sum]
  have hint_Gm : ∀ m : ℕ, ∫ u : ℝ, G_m m u = ∑ j ∈ Finset.range (d + 1), ∫ u : ℝ, F j m u :=
    fun m ↦ integral_finset_sum_priv (Finset.range (d + 1)) (fun j u ↦ F j m u)
      (fun j _ ↦ hF_int j m)
  simp_rw [hint_Gm]
  have hint_sum : ∀ j ∈ Finset.range (d + 1), Summable (fun m : ℕ ↦ ∫ u : ℝ, F j m u) := by
    intro j hj
    exact (hF_norm_sum j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).of_norm_bounded
      fun m ↦ norm_integral_le_integral_norm _
  rw [Summable.tsum_finsetSum hint_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hterm : ((Real.sqrt (2 * Real.pi * δ * Real.log q) : ℂ)⁻¹) * ∫ u : ℝ, F j m u =
      coef j m * qLaplaceTransform q δ θ
        (fun ξ ↦ ξ ^ (s j m) * G (((q ^ (-(t j m)) : ℝ) : ℂ) * ξ)) x := by
    rw [qLaplaceTransform_eq_kernel]
    have hfactor : (fun u : ℝ ↦ F j m u) = fun u : ℝ ↦
        coef j m * ((Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) ^ (s j m) *
          G (((q ^ (-(t j m)) : ℝ) : ℂ) * Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) *
          qLaplaceKernel q δ θ x u) := by ext u; dsimp only [F]; ring
    rw [hfactor, integral_const_mul]; ring
  rw [hterm, qLaplaceTransform_mul_pow_comp_scale hq hδ θ G (s j m) (t j m) hx_ne, hpow_shift j m]
  have hq_m := hq_mul j m
  dsimp only [coef, s, t'] at hq_m ⊢
  simp only [neg_div] at hq_m ⊢
  rw [← mul_assoc, ← mul_assoc, mul_assoc (c j m), hq_m]

end TermByTerm

end QDifference
