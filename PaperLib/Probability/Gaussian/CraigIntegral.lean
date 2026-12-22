module

public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Sum

/-!
# Craig's Integral Representation and Rayleigh Fading Product Bounds

This module establishes Craig's improper-integral representation of the standard Gaussian upper
tail function `ProbabilityTheory.gaussianQ`, defines the Taricco–Biglieri rational-binomial
fading weight `ProbabilityTheory.tariccoBiglieriB`, evaluates the Alouini–Simon diversity
integral, and derives the Taricco–Biglieri and Chernoff upper bounds for Rayleigh product integrals
over arbitrary finite index sets.

## Main declarations

- `ProbabilityTheory.gaussianQ_eq_rationalCraigIntegral`: Craig's rational-substitution
  integral representation
  $Q(x) = \pi^{-1} \int_0^\infty e^{-(x^2 / 2)(t^2 + 1)} / (t^2 + 1)\,dt$ for all $x \ge 0$.
- `ProbabilityTheory.tariccoBiglieriB`, `ProbabilityTheory.tariccoBiglieriB_def`,
  `ProbabilityTheory.tariccoBiglieriB_zero`, `ProbabilityTheory.tariccoBiglieriB_one`,
  `ProbabilityTheory.tariccoBiglieriB_zero_right`,
  `ProbabilityTheory.tariccoBiglieriB_one_right`, `ProbabilityTheory.tariccoBiglieriB_nonneg`,
  `ProbabilityTheory.tariccoBiglieriB_pos`, `ProbabilityTheory.tariccoBiglieriB_antitone`,
  `ProbabilityTheory.tariccoBiglieriB_le_half`: the Taricco–Biglieri weight
  $B_G(\delta) = 4^{-G} \sum_{l=0}^{G-1} \binom{G - 1 + l}{l} (2 / (1 + \delta))^{G - l}$
  together with its evaluations at $G = 0, 1$ and $\delta = 0, 1$, positivity, monotonicity, and
  half-line bound $B_G(\delta) \le 1/2$.
- `ProbabilityTheory.alouiniSimon_integral_eq`: exact evaluation
  $\pi^{-1} \int_0^\infty ((t^2 + 1)(1 + \delta t^2)^G)^{-1}\,dt = B_G(\sqrt{\delta})$ for
  $G \ge 1$ and $\delta > 0$.
- `ProbabilityTheory.tariccoBiglieri_integral_le`: comparison bound
  $\pi^{-1} \int_0^\infty ((t^2 + 1)(1 + \delta t^2)^G)^{-1}\,dt \le B_G(\delta)$ for
  $G \ge 1$ and $0 < \delta \le 1$.
- `ProbabilityTheory.rayleighProduct_craigIntegral_le`,
  `ProbabilityTheory.rayleighProduct_craigIntegral_le_chernoff`: Taricco–Biglieri and Chernoff
  upper bounds for $\pi^{-1} \int_0^\infty (t^2 + 1)^{-1} \prod_{i \in s}
  (1 + \gamma_i (t^2 + 1))^{-1}\,dt$.

## References

* Qu Luo, Zilong Liu, Gaojie Chen, Pei Xiao, *Enhancing Signal Space Diversity for SCMA Over
  Rayleigh Fading Channels*, arXiv:2308.13330 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Craig's integral representation of `gaussianQ` -/

private lemma integrableOn_Ioi_inv_sq_add_one :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) (Set.Ioi 0) := by
  simpa only [add_comm] using integrable_inv_one_add_sq.integrableOn

private lemma integral_Ioi_inv_sq_add_one :
    ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ = Real.pi / 2 := by
  have h : ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ = ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [h, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]

private lemma integrableOn_Ioi_craigIntegrand (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) / (t ^ 2 + 1))
      (Set.Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦
      Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) / (t ^ 2 + 1) :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun t ↦ by positivity
  refine integrableOn_Ioi_inv_sq_add_one.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  have hden : 0 < t ^ 2 + 1 := by positivity
  have hexp_le : Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hden.le)
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) hexp_le

private lemma hasDerivAt_craigIntegral {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt
      (fun x ↦ (Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) / (t ^ 2 + 1))
      (-gaussianPDFReal 0 1 x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) / (t ^ 2 + 1)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -x * Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1))
  let bound : ℝ → ℝ := fun t ↦ (2 * x₀) * Real.exp (-((x₀ / 2) ^ 2 / 2) * t ^ 2)
  have hs : Set.Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (F x) (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall fun x ↦
      (Continuous.div₀ (by fun_prop) (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable
  have hF_int : Integrable (F x₀) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_Ioi_craigIntegrand x₀
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Continuous (F' x₀)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ∀ x ∈ Set.Ioo (x₀ / 2) (2 * x₀), ‖F' x t‖ ≤ bound t := by
    refine ae_of_all _ fun t x hx ↦ ?_
    have hx_pos : 0 < x := by linarith [hx.1]
    have hx_sq : (x₀ / 2) ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
    have hexp : Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) ≤
        Real.exp (-((x₀ / 2) ^ 2 / 2) * t ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg t]
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hx_pos,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (by linarith [hx.2]) hexp (Real.exp_pos _).le (by positivity)
  have bound_int : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < (x₀ / 2) ^ 2 / 2)).integrableOn.const_mul
      (2 * x₀)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ∀ x ∈ Set.Ioo (x₀ / 2) (2 * x₀), HasDerivAt (F · t) (F' x t) x := by
    refine ae_of_all _ fun t x _ ↦ ?_
    have hpow : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2) * (t ^ 2 + 1)) (-x * (t ^ 2 + 1)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert (((h1.div_const 2).neg).mul_const (t ^ 2 + 1)) using 1
      ring
    have hexp := hpow.exp
    have hdiv := hexp.div_const (t ^ 2 + 1)
    refine hdiv.congr_deriv ?_
    have hden : t ^ 2 + 1 ≠ 0 := by positivity
    dsimp only [F']
    field_simp [hden]
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_int h_diff
  have hint_eval : (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F' x₀ t = -gaussianPDFReal 0 1 x₀ := by
    have hfun : (fun t : ℝ ↦ F' x₀ t) =
        fun t : ℝ ↦ (-x₀ * Real.exp (-x₀ ^ 2 / 2)) * Real.exp (-(x₀ ^ 2 / 2) * t ^ 2) := by
      ext t
      dsimp only [F']
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfun, integral_const_mul, integral_gaussian_Ioi]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(x₀ ^ 2 / 2) = -x₀ ^ 2 / 2 by ring]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt_div : Real.sqrt (Real.pi / (x₀ ^ 2 / 2)) =
        Real.sqrt (2 * Real.pi) / x₀ := by
      rw [show Real.pi / (x₀ ^ 2 / 2) = (2 * Real.pi) / x₀ ^ 2 by field_simp [hx₀.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_sq hx₀.le]
    have hsqrt2p_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [hsqrt_div]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hinv_eq : Real.sqrt (2 * Real.pi) / (2 * Real.pi) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      calc
        Real.sqrt (2 * Real.pi) / (2 * Real.pi)
            = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
                (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
              field_simp [hpi.ne', hsqrt2p_pos.ne']
        _ = (2 * Real.pi) * (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by rw [hsq]
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := by
              field_simp [hpi.ne']
    calc
      (Real.pi)⁻¹ * ((-x₀ * Real.exp (-x₀ ^ 2 / 2)) * (Real.sqrt (2 * Real.pi) / x₀ / 2))
          = -(Real.sqrt (2 * Real.pi) / (2 * Real.pi)) * Real.exp (-x₀ ^ 2 / 2) := by
              field_simp [hpi.ne', hx₀.ne']
      _ = -((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x₀ ^ 2 / 2)) := by
              rw [hinv_eq]
              ring
  simpa only [hint_eval] using hderiv.2.const_mul (Real.pi)⁻¹

private lemma tendsto_craigIntegral_atTop :
    Tendsto
      (fun x : ℝ ↦ (Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) / (t ^ 2 + 1))
      atTop (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) / (t ^ 2 + 1)
  have hint_lim : Tendsto (fun x : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), F x t) atTop (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := fun _ : ℝ ↦ (0 : ℝ)) (l := (atTop : Filter ℝ))
      (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) ?_ ?_ integrableOn_Ioi_inv_sq_add_one ?_
    · simpa only [integral_zero] using hlim
    · exact Eventually.of_forall fun x ↦
        (Continuous.div₀ (by fun_prop) (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ae_of_all _ fun t ↦ ?_
      have hden : 0 < t ^ 2 + 1 := by positivity
      have hexp_le : Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hden.le)
      dsimp only [F]
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) hexp_le
    · refine ae_of_all _ fun t ↦ ?_
      have harg : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2) * (t ^ 2 + 1)) atTop atBot := by
        have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
          tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hneg : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const two_pos)
        exact hneg.atBot_mul_const (by positivity : 0 < t ^ 2 + 1)
      have hexp := Real.tendsto_exp_atBot.comp harg
      simpa only [Function.comp_def, F, zero_div] using hexp.div_const (t ^ 2 + 1)
  simpa only [mul_zero] using hint_lim.const_mul (Real.pi)⁻¹

/-- **Craig's rational-substitution integral representation of the standard Gaussian upper tail**:
for every $x \ge 0$,
$Q(x) = \pi^{-1} \int_0^\infty \exp(-(x^2 / 2)(t^2 + 1)) / (t^2 + 1)\,dt$. -/
theorem gaussianQ_eq_rationalCraigIntegral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x =
      (Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2) * (t ^ 2 + 1)) / (t ^ 2 + 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_pow two_ne_zero, zero_div, neg_zero, zero_mul, Real.exp_zero, one_div]
    rw [integral_Ioi_inv_sq_add_one, gaussianQ_zero, inv_mul_eq_div]
    field_simp [Real.pi_pos.ne']
  · let craigInt : ℝ → ℝ := fun y ↦
      (Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(y ^ 2 / 2) * (t ^ 2 + 1)) / (t ^ 2 + 1)
    let diff : ℝ → ℝ := fun y ↦ craigInt y - gaussianQ y
    have hdiff_deriv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt diff 0 y := fun y hy ↦ by
      have h1 := hasDerivAt_craigIntegral hy
      have h2 := hasDerivAt_gaussianQ y
      simpa only [sub_self] using h1.fun_sub h2
    have hconst : ∀ y ∈ Set.Ioi (0 : ℝ), diff y = diff x := fun y hy ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun z hz ↦ (hdiff_deriv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hdiff_deriv z hz).deriv) hy hx_pos
    have htend0 : Tendsto diff atTop (𝓝 0) := by
      simpa only [sub_zero] using tendsto_craigIntegral_atTop.sub tendsto_gaussianQ_atTop
    have htendx : Tendsto diff atTop (𝓝 (diff x)) :=
      tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨1, fun y (hy : 1 ≤ y) ↦
          (hconst y (by change (0 : ℝ) < y; linarith)).symm⟩)
    have hzero : diff x = 0 := tendsto_nhds_unique htendx htend0
    exact (sub_eq_zero.mp hzero).symm

/-! ### The Taricco–Biglieri weight and its algebraic properties -/

/-- The Taricco–Biglieri rational-binomial fading weight
$B_G(\delta) = 4^{-G} \sum_{l=0}^{G-1} \binom{G - 1 + l}{l}
\left(\frac{2}{1 + \delta}\right)^{G - l}$. -/
def tariccoBiglieriB (G : ℕ) (δ : ℝ) : ℝ :=
  (4 : ℝ)⁻¹ ^ G *
    ∑ l ∈ Finset.range G, (Nat.choose (G - 1 + l) l : ℝ) * (2 / (1 + δ)) ^ (G - l)

/-- Defining finite-sum formula for `ProbabilityTheory.tariccoBiglieriB`. -/
theorem tariccoBiglieriB_def (G : ℕ) (δ : ℝ) :
    tariccoBiglieriB G δ =
      (4 : ℝ)⁻¹ ^ G *
        ∑ l ∈ Finset.range G, (Nat.choose (G - 1 + l) l : ℝ) * (2 / (1 + δ)) ^ (G - l) := by
  unfold tariccoBiglieriB
  rfl

/-- At diversity order $G = 0$, the Taricco–Biglieri weight vanishes. -/
@[simp]
theorem tariccoBiglieriB_zero (δ : ℝ) : tariccoBiglieriB 0 δ = 0 := by
  simp [tariccoBiglieriB_def]

/-- At diversity order $G = 1$, $B_1(\delta) = \frac{1}{2}(1 + \delta)^{-1}$. -/
@[simp]
theorem tariccoBiglieriB_one (δ : ℝ) : tariccoBiglieriB 1 δ = (1 / 2) * (1 + δ)⁻¹ := by
  simp [tariccoBiglieriB_def]
  ring

/-- Nonnegativity of `ProbabilityTheory.tariccoBiglieriB` for $\delta \ge 0$. -/
theorem tariccoBiglieriB_nonneg (G : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ tariccoBiglieriB G δ := by
  rw [tariccoBiglieriB_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ ?_)
  positivity

/-- Strict positivity of `ProbabilityTheory.tariccoBiglieriB` for $G \ge 1$ and $\delta \ge 0$. -/
theorem tariccoBiglieriB_pos {G : ℕ} (hG : 1 ≤ G) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 < tariccoBiglieriB G δ := by
  rw [tariccoBiglieriB_def]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun l _ ↦ by positivity) ?_)
  refine ⟨0, Finset.mem_range.mpr hG, ?_⟩
  have h1 : (0 : ℝ) < 1 + δ := by linarith
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero]
  positivity

/-- For every $G \in \mathbb{N}$, $\delta \mapsto B_G(\delta)$ is antitone on $[0, \infty)$. -/
theorem tariccoBiglieriB_antitone {G : ℕ} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (h₁₂ : δ₁ ≤ δ₂) :
    tariccoBiglieriB G δ₂ ≤ tariccoBiglieriB G δ₁ := by
  rw [tariccoBiglieriB_def, tariccoBiglieriB_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
  have hpos : 0 ≤ 2 / (1 + δ₂) := div_nonneg (by norm_num) (by linarith)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos ?_ _) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- Exact evaluation at $\delta = 1$:
$B_G(1) = 4^{-G} \binom{2G - 1}{G}$ for every $G \ge 1$. -/
theorem tariccoBiglieriB_one_right {G : ℕ} (hG : 1 ≤ G) :
    tariccoBiglieriB G 1 = (4 : ℝ)⁻¹ ^ G * (Nat.choose (2 * G - 1) G : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hG)
  rw [tariccoBiglieriB_def]
  congr 1
  have hterm : ∀ l ∈ Finset.range (k + 1),
      (Nat.choose (k + 1 - 1 + l) l : ℝ) * ((2 : ℝ) / (1 + 1)) ^ (k + 1 - l) =
        ((Nat.choose (l + k) k : ℕ) : ℝ) := fun l _ ↦ by
    have hdiv : (2 : ℝ) / (1 + 1) = 1 := by norm_num
    rw [hdiv, one_pow, mul_one, Nat.add_sub_cancel, Nat.add_comm k l, Nat.choose_symm_add]
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, Nat.sum_range_add_choose]
  have hidx : k + k + 1 = 2 * (k + 1) - 1 := by omega
  rw [hidx, ← Nat.choose_symm (by omega : k + 1 ≤ 2 * (k + 1) - 1)]

private lemma choose_two_mul_succ (k : ℕ) :
    Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ',
    Nat.choose_symm_half]
  omega

private lemma tariccoBiglieriB_recurrence {G : ℕ} (hG : 1 ≤ G) {u : ℝ} (hu : 1 + u ≠ 0) :
    (1 - u ^ 2) * tariccoBiglieriB (G + 1) u =
      tariccoBiglieriB G u -
        u * ((2 * (4 : ℝ) ^ G)⁻¹ * (Nat.choose (2 * G) G : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hG)
  set n : ℕ := k + 1
  set r : ℝ := 2 / (1 + u)
  have hr_mul : (1 + u) / 2 * r = 1 := by
    dsimp only [r]
    field_simp [hu]
  have h1mu_mul : (1 - u ^ 2) * (4 : ℝ)⁻¹ * r = 1 - (1 + u) / 2 := by
    dsimp only [r]
    field_simp [hu]
    ring
  rw [tariccoBiglieriB_def, tariccoBiglieriB_def]
  have hpow4_step :
      (4 : ℝ)⁻¹ ^ (n + 1) * ∑ l ∈ Finset.range (n + 1),
          (Nat.choose (n + 1 - 1 + l) l : ℝ) * r ^ (n + 1 - l) =
        (4 : ℝ)⁻¹ ^ n * ∑ l ∈ Finset.range (n + 1),
          (Nat.choose (n + l) l : ℝ) * ((4 : ℝ)⁻¹ * r ^ (n + 1 - l)) := by
    rw [pow_succ, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Nat.add_sub_cancel]
    ring
  change (1 - u ^ 2) * ((4 : ℝ)⁻¹ ^ (n + 1) * ∑ l ∈ Finset.range (n + 1),
      (Nat.choose (n + 1 - 1 + l) l : ℝ) * r ^ (n + 1 - l)) =
    (4 : ℝ)⁻¹ ^ n * ∑ l ∈ Finset.range n,
      (Nat.choose (n - 1 + l) l : ℝ) * r ^ (n - l) -
      u * ((2 * (4 : ℝ) ^ n)⁻¹ * (Nat.choose (2 * n) n : ℝ))
  rw [hpow4_step, ← mul_assoc, mul_comm (1 - u ^ 2) ((4 : ℝ)⁻¹ ^ n), mul_assoc, Finset.mul_sum]
  have hsum_step :
      (∑ l ∈ Finset.range (n + 1),
        (1 - u ^ 2) * ((Nat.choose (n + l) l : ℝ) * ((4 : ℝ)⁻¹ * r ^ (n + 1 - l)))) =
        (∑ l ∈ Finset.range n, (Nat.choose (n - 1 + l) l : ℝ) * r ^ (n - l)) -
          (u / 2) * (Nat.choose (2 * n) n : ℝ) := by
    have hsplit : ∀ l ∈ Finset.range (n + 1),
        (1 - u ^ 2) * ((Nat.choose (n + l) l : ℝ) * ((4 : ℝ)⁻¹ * r ^ (n + 1 - l))) =
          (Nat.choose (n + l) l : ℝ) * r ^ (n - l) -
            (Nat.choose (n + l) l : ℝ) * ((1 + u) / 2 * r ^ (n - l)) := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [show n + 1 - l = (n - l) + 1 by omega, pow_succ']
      linear_combination (Nat.choose (n + l) l : ℝ) * r ^ (n - l) * h1mu_mul
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hS1 :
        ∑ l ∈ Finset.range (n + 1), (Nat.choose (n + l) l : ℝ) * r ^ (n - l) =
          (∑ l ∈ Finset.range n, (Nat.choose (n + l) l : ℝ) * r ^ (n - l)) +
            (Nat.choose (2 * n) n : ℝ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, show n + n = 2 * n by omega]
    have hS2 :
        ∑ l ∈ Finset.range (n + 1),
            (Nat.choose (n + l) l : ℝ) * ((1 + u) / 2 * r ^ (n - l)) =
          (∑ l ∈ Finset.range n, (Nat.choose (n + l) l : ℝ) * r ^ (n - 1 - l)) +
            (Nat.choose (2 * n) n : ℝ) * ((1 + u) / 2) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, show n + n = 2 * n by omega]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_range] at hl
      rw [show n - l = (n - 1 - l) + 1 by omega, pow_succ']
      linear_combination (Nat.choose (n + l) l : ℝ) * r ^ (n - 1 - l) * hr_mul
    rw [hS1, hS2]
    have hshift1 :
        ∑ l ∈ Finset.range n, (Nat.choose (n + l) l : ℝ) * r ^ (n - l) =
          r ^ n + ∑ l ∈ Finset.range k, (Nat.choose (n + 1 + l) (l + 1) : ℝ) * r ^ (k - l) := by
      dsimp only [n]
      rw [Finset.sum_range_succ', add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        tsub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [show k + 1 + (l + 1) = k + 1 + 1 + l by omega,
        show k + 1 - (l + 1) = k - l by omega]
    have hshift2 :
        ∑ l ∈ Finset.range n, (Nat.choose (n + l) l : ℝ) * r ^ (n - 1 - l) =
          (∑ l ∈ Finset.range k, (Nat.choose (n + l) l : ℝ) * r ^ (k - l)) +
            (Nat.choose (2 * k + 1) k : ℝ) := by
      dsimp only [n]
      rw [Finset.sum_range_succ]
      have hsum_eq :
          ∑ l ∈ Finset.range k, (Nat.choose (k + 1 + l) l : ℝ) * r ^ (k + 1 - 1 - l) =
            ∑ l ∈ Finset.range k, (Nat.choose (k + 1 + l) l : ℝ) * r ^ (k - l) :=
        Finset.sum_congr rfl fun l _ ↦ by
          have hidx : k + 1 - 1 - l = k - l := by omega
          rw [hidx]
      have hidx1 : k + 1 + k = 2 * k + 1 := by omega
      have hidx2 : k + 1 - 1 - k = 0 := by omega
      rw [hsum_eq, hidx1, hidx2, pow_zero, mul_one]
    have hshift0 :
        ∑ l ∈ Finset.range n, (Nat.choose (n - 1 + l) l : ℝ) * r ^ (n - l) =
          r ^ n + ∑ l ∈ Finset.range k, (Nat.choose (n + l) (l + 1) : ℝ) * r ^ (k - l) := by
      dsimp only [n]
      rw [Finset.sum_range_succ', Nat.add_sub_cancel, add_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul, tsub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [show k + (l + 1) = k + 1 + l by omega, show k + 1 - (l + 1) = k - l by omega]
    have hdiff_sum :
        (∑ l ∈ Finset.range k, (Nat.choose (n + 1 + l) (l + 1) : ℝ) * r ^ (k - l)) -
          (∑ l ∈ Finset.range k, (Nat.choose (n + l) l : ℝ) * r ^ (k - l)) =
          ∑ l ∈ Finset.range k, (Nat.choose (n + l) (l + 1) : ℝ) * r ^ (k - l) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hpas : Nat.choose (n + 1 + l) (l + 1) =
          Nat.choose (n + l) l + Nat.choose (n + l) (l + 1) := by
        simpa only [show n + l + 1 = n + 1 + l by omega] using Nat.choose_succ_succ' (n + l) l
      rw [← sub_mul,
        ← Nat.cast_sub (by omega : Nat.choose (n + l) l ≤ Nat.choose (n + 1 + l) (l + 1))]
      congr 2
      omega
    have hcomb : (Nat.choose (2 * n) n : ℝ) = 2 * (Nat.choose (2 * k + 1) k : ℝ) := by
      exact_mod_cast choose_two_mul_succ k
    rw [hshift1, hshift2, hshift0]
    linarith [hdiff_sum, hcomb]
  rw [hsum_step, mul_sub]
  congr 1
  have hpow4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [inv_pow]
  field_simp [hpow4]

/-- At $\delta = 0$, the Taricco–Biglieri weight equals $1 / 2$ for every $G \ge 1$. -/
theorem tariccoBiglieriB_zero_right {G : ℕ} (hG : 1 ≤ G) :
    tariccoBiglieriB G 0 = 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hG)
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := tariccoBiglieriB_recurrence (Nat.succ_pos k) (u := 0) (by norm_num)
    simp only [zero_pow two_ne_zero, sub_zero, one_mul, zero_mul] at hrec
    exact hrec.trans (ih (Nat.succ_pos k))

/-- Uniform upper bound $B_G(\delta) \le 1 / 2$ for every $G \ge 1$ and $\delta \ge 0$. -/
theorem tariccoBiglieriB_le_half {G : ℕ} (hG : 1 ≤ G) {δ : ℝ} (hδ : 0 ≤ δ) :
    tariccoBiglieriB G δ ≤ 1 / 2 :=
  (tariccoBiglieriB_antitone le_rfl hδ).trans_eq (tariccoBiglieriB_zero_right hG)

/-! ### Alouini–Simon diversity integral and Rayleigh fading bounds -/

private lemma integrableOn_Ioi_inv_one_add_sq_pow {G : ℕ} (hG : 1 ≤ G) :
    IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹ ^ G) (Set.Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ (1 + t ^ 2)⁻¹ ^ G :=
    (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).pow G
  refine integrableOn_Ioi_inv_sq_add_one.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  have hden : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
  have hinv_le : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  have hpow_le : (1 + t ^ 2)⁻¹ ^ G ≤ (1 + t ^ 2)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by positivity) hinv_le hG
  rw [Real.norm_of_nonneg (by positivity)]
  rw [pow_one] at hpow_le
  simpa only [add_comm] using hpow_le

private lemma integral_Ioi_inv_one_add_sq_pow (k : ℕ) :
    (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ ^ (k + 1) =
      (2 * (4 : ℝ) ^ k)⁻¹ * (Nat.choose (2 * k) k : ℝ) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one]
    rw [show (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) = fun t : ℝ ↦ (t ^ 2 + 1)⁻¹ by ext t; ring,
      integral_Ioi_inv_sq_add_one]
    field_simp [Real.pi_pos.ne']
  | succ k ih =>
    set G : ℕ := k + 1
    let f : ℝ → ℝ := fun t ↦ t / (1 + t ^ 2) ^ G
    let f' : ℝ → ℝ := fun t ↦
      (1 - 2 * (G : ℝ)) * (1 + t ^ 2)⁻¹ ^ G + 2 * (G : ℝ) * (1 + t ^ 2)⁻¹ ^ (G + 1)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (f' t) t := fun t _ ↦ by
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      have hnum : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
      have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ G)
          ((G : ℝ) * (1 + t ^ 2) ^ (G - 1) * (2 * t)) t := by
        convert hpoly.pow G using 1
      refine (hnum.fun_div hpow (pow_ne_zero G hden)).congr_deriv ?_
      dsimp only [f']
      have hsplit : (1 + t ^ 2) ^ G = (1 + t ^ 2) * (1 + t ^ 2) ^ (G - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_pos k)]
      have hsub : (1 + t ^ 2) ^ (G - 1) ≠ 0 := pow_ne_zero _ hden
      have hnum_eq :
          1 * (1 + t ^ 2) ^ G - t * ((G : ℝ) * (1 + t ^ 2) ^ (G - 1) * (2 * t)) =
            (1 + t ^ 2 - 2 * (G : ℝ) * t ^ 2) * (1 + t ^ 2) ^ (G - 1) := by
        rw [hsplit]
        ring
      have hden_eq :
          ((1 + t ^ 2) ^ G) ^ 2 = ((1 + t ^ 2) * (1 + t ^ 2) ^ G) * (1 + t ^ 2) ^ (G - 1) := by
        calc
          ((1 + t ^ 2) ^ G) ^ 2 = (1 + t ^ 2) ^ G * (1 + t ^ 2) ^ G := sq _
          _ = ((1 + t ^ 2) * (1 + t ^ 2) ^ (G - 1)) * (1 + t ^ 2) ^ G := by rw [← hsplit]
          _ = ((1 + t ^ 2) * (1 + t ^ 2) ^ G) * (1 + t ^ 2) ^ (G - 1) := by ring
      rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hsub]
      rw [inv_pow, inv_pow, pow_succ]
      field_simp [hden]
      ring
    have hf'int : IntegrableOn f' (Set.Ioi 0) :=
      ((integrableOn_Ioi_inv_one_add_sq_pow (Nat.succ_pos k)).const_mul _).add
        ((integrableOn_Ioi_inv_one_add_sq_pow (Nat.succ_pos (k + 1))).const_mul _)
    have hftend : Tendsto f atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun t ht ↦ div_nonneg ht (by positivity)⟩)
        (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩) tendsto_inv_atTop_zero
      have ht_pos : 0 < t := by linarith
      have hpow_ge : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ G :=
        le_self_pow₀ (by linarith [sq_nonneg t]) (Nat.ne_of_gt (Nat.succ_pos k))
      have h1 : t / (1 + t ^ 2) ^ G ≤ t / (1 + t ^ 2) :=
        div_le_div_of_nonneg_left ht_pos.le (by positivity) hpow_ge
      have h2 : t / (1 + t ^ 2) ≤ t⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : t⁻¹ * (1 + t ^ 2) = t⁻¹ + t := by
          field_simp [ht_pos.ne']
        nlinarith [inv_pos.mpr ht_pos]
      exact h1.trans h2
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'int hftend
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero] at hftc
    set A : ℝ := ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ ^ G
    set B : ℝ := ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ ^ (G + 1)
    have hint_eq : ∫ t in Set.Ioi (0 : ℝ), f' t = (1 - 2 * (G : ℝ)) * A + 2 * (G : ℝ) * B := by
      have hiA : IntegrableOn (fun t : ℝ ↦ (1 - 2 * (G : ℝ)) * (1 + t ^ 2)⁻¹ ^ G) (Set.Ioi 0) :=
        (integrableOn_Ioi_inv_one_add_sq_pow (Nat.succ_pos k)).const_mul _
      have hiB :
          IntegrableOn (fun t : ℝ ↦ 2 * (G : ℝ) * (1 + t ^ 2)⁻¹ ^ (G + 1)) (Set.Ioi 0) :=
        (integrableOn_Ioi_inv_one_add_sq_pow (Nat.succ_pos (k + 1))).const_mul _
      have hint_add :
          ∫ t in Set.Ioi (0 : ℝ),
              ((1 - 2 * (G : ℝ)) * (1 + t ^ 2)⁻¹ ^ G +
                2 * (G : ℝ) * (1 + t ^ 2)⁻¹ ^ (G + 1)) =
            (∫ t in Set.Ioi (0 : ℝ), (1 - 2 * (G : ℝ)) * (1 + t ^ 2)⁻¹ ^ G) +
              (∫ t in Set.Ioi (0 : ℝ), 2 * (G : ℝ) * (1 + t ^ 2)⁻¹ ^ (G + 1)) :=
        integral_add hiA hiB
      rw [integral_const_mul, integral_const_mul] at hint_add
      exact hint_add
    rw [hint_eq] at hftc
    have hrec : 2 * (G : ℝ) * ((Real.pi)⁻¹ * B) = (2 * (G : ℝ) - 1) * ((Real.pi)⁻¹ * A) := by
      have h0 : (Real.pi)⁻¹ * ((1 - 2 * (G : ℝ)) * A + 2 * (G : ℝ) * B) = 0 := by
        rw [hftc, mul_zero]
      linarith [h0]
    have hG_pos : (0 : ℝ) < G := by positivity
    rw [ih] at hrec
    have hbinom_id :
        2 * (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
          4 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) k :=
        choose_two_mul_succ k
      have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) k * (k + 1) := by
        simpa [Nat.choose_symm_half] using Nat.add_one_mul_choose_eq (2 * k) k
      calc
        2 * (k + 1) * Nat.choose (2 * (k + 1)) (k + 1)
            = 2 * (k + 1) * (2 * Nat.choose (2 * k + 1) k) := by rw [h1]
        _ = 4 * (Nat.choose (2 * k + 1) k * (k + 1)) := by ring
        _ = 4 * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← h2]
        _ = 4 * (2 * k + 1) * Nat.choose (2 * k) k := by ring
    have hbinom_real :
        (2 : ℝ) * (G : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          4 * (2 * (G : ℝ) - 1) * (Nat.choose (2 * k) k : ℝ) := by
      have hcast : ((2 * (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℝ) =
          ((4 * (2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℝ) := by
        exact_mod_cast hbinom_id
      push_cast at hcast
      have hGk : (G : ℝ) = (k : ℝ) + 1 := by simp [G]
      rw [hGk]
      linarith [hcast]
    have hgoal :
        2 * (G : ℝ) * ((2 * (4 : ℝ) ^ (k + 1))⁻¹ * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) =
          (2 * (G : ℝ) - 1) * ((2 * (4 : ℝ) ^ k)⁻¹ * (Nat.choose (2 * k) k : ℝ)) := by
      rw [pow_succ]
      have hpow4 : (4 : ℝ) ^ k ≠ 0 := by positivity
      calc
        2 * (G : ℝ) * ((2 * ((4 : ℝ) ^ k * 4))⁻¹ * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ))
            = ((2 * (G : ℝ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) / 4) *
                (2 * (4 : ℝ) ^ k)⁻¹ := by
              field_simp [hpow4]
        _ = ((4 * (2 * (G : ℝ) - 1) * (Nat.choose (2 * k) k : ℝ)) / 4) *
              (2 * (4 : ℝ) ^ k)⁻¹ := by
              rw [hbinom_real]
        _ = (2 * (G : ℝ) - 1) * ((2 * (4 : ℝ) ^ k)⁻¹ * (Nat.choose (2 * k) k : ℝ)) := by
              ring
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hG_pos.ne') (hrec.trans hgoal.symm)

private lemma integrableOn_Ioi_craigFading (G : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ G)⁻¹) (Set.Ioi 0) := by
  have hpoly : Continuous fun t : ℝ ↦ (t ^ 2 + 1) * (1 + δ * t ^ 2) ^ G :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 + 1).mul
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 + δ * t ^ 2).pow G)
  have hcont : Continuous fun t : ℝ ↦ ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ G)⁻¹ :=
    Continuous.inv₀ hpoly fun t ↦ by positivity
  refine integrableOn_Ioi_inv_sq_add_one.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  have h1 : 0 < t ^ 2 + 1 := by positivity
  have h2 : 1 ≤ (1 + δ * t ^ 2) ^ G := one_le_pow₀ (by nlinarith [sq_nonneg t])
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ h1 (le_mul_of_one_le_right h1.le h2)

private lemma integrableOn_Ioi_inv_one_add_mul_sq_pow {G : ℕ} (hG : 1 ≤ G)
    {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ (1 + u ^ 2 * t ^ 2)⁻¹ ^ G) (Set.Ioi 0) := by
  have hfun : (fun t : ℝ ↦ (1 + u ^ 2 * t ^ 2)⁻¹ ^ G) =
      fun t : ℝ ↦ (1 + (u * t) ^ 2)⁻¹ ^ G := by
    ext t
    ring
  rw [hfun, integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ ↦ (1 + s ^ 2)⁻¹ ^ G) 0 hu, mul_zero]
  exact integrableOn_Ioi_inv_one_add_sq_pow hG

private lemma integral_Ioi_inv_one_add_mul_sq_pow {G : ℕ} {u : ℝ} (hu : 0 < u) :
    ∫ t in Set.Ioi (0 : ℝ), (1 + u ^ 2 * t ^ 2)⁻¹ ^ (G + 1) =
      u⁻¹ * ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ ^ (G + 1) := by
  have hfun : (fun t : ℝ ↦ (1 + u ^ 2 * t ^ 2)⁻¹ ^ (G + 1)) =
      fun t : ℝ ↦ (1 + (u * t) ^ 2)⁻¹ ^ (G + 1) := by
    ext t
    ring
  rw [hfun, integral_comp_mul_left_Ioi (fun s : ℝ ↦ (1 + s ^ 2)⁻¹ ^ (G + 1)) 0 hu,
    mul_zero, smul_eq_mul]

/-- **Alouini–Simon diversity integral evaluation**: for every $G \ge 1$ and $\delta > 0$,
$\pi^{-1} \int_0^\infty ((t^2 + 1)(1 + \delta t^2)^G)^{-1}\,dt = B_G(\sqrt{\delta})$. -/
theorem alouiniSimon_integral_eq {G : ℕ} (hG : 1 ≤ G) {δ : ℝ} (hδ : 0 < δ) :
    (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ G)⁻¹ =
      tariccoBiglieriB G (Real.sqrt δ) := by
  set u : ℝ := Real.sqrt δ
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hδ
  have hu_sq : u ^ 2 = δ := Real.sq_sqrt hδ.le
  rw [show (fun t : ℝ ↦ ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ G)⁻¹) =
      fun t : ℝ ↦ ((t ^ 2 + 1) * (1 + u ^ 2 * t ^ 2) ^ G)⁻¹ by ext t; rw [hu_sq]]
  by_cases hu1 : u = 1
  · rw [hu1]
    have hfun : (fun t : ℝ ↦ ((t ^ 2 + 1) * (1 + (1 : ℝ) ^ 2 * t ^ 2) ^ G)⁻¹) =
        fun t : ℝ ↦ (1 + t ^ 2)⁻¹ ^ (G + 1) := by
      ext t
      have h1 : (1 + (1 : ℝ) ^ 2 * t ^ 2) = 1 + t ^ 2 := by ring
      have h2 : t ^ 2 + 1 = 1 + t ^ 2 := add_comm _ _
      rw [h1, h2, ← pow_succ', inv_pow]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hG)
    rw [hfun, integral_Ioi_inv_one_add_sq_pow (k + 1), tariccoBiglieriB_one_right (Nat.succ_pos k)]
    have hcomb : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
        2 * (Nat.choose (2 * (k + 1) - 1) (k + 1) : ℝ) := by
      have h := choose_two_mul_succ k
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.choose_symm_half]
      exact_mod_cast h
    rw [hcomb]
    have hpow4 : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    calc
      (2 * (4 : ℝ) ^ (k + 1))⁻¹ * (2 * (Nat.choose (2 * (k + 1) - 1) (k + 1) : ℝ))
          = (2 * (2 * (4 : ℝ) ^ (k + 1))⁻¹) *
              (Nat.choose (2 * (k + 1) - 1) (k + 1) : ℝ) := by ring
      _ = (4 : ℝ)⁻¹ ^ (k + 1) * (Nat.choose (2 * (k + 1) - 1) (k + 1) : ℝ) := by
              congr 1
              rw [inv_pow]
              field_simp [hpow4]
  · have h1mu2 : 1 - u ^ 2 ≠ 0 := by
      rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu1)) (by linarith)
    let J : ℕ → ℝ := fun m ↦
      (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ((t ^ 2 + 1) * (1 + u ^ 2 * t ^ 2) ^ m)⁻¹
    have hstep : ∀ m : ℕ,
        (1 - u ^ 2) * J (m + 1) =
          J m - u * ((2 * (4 : ℝ) ^ m)⁻¹ * (Nat.choose (2 * m) m : ℝ)) := fun m ↦ by
      have hpf : (fun t : ℝ ↦ (1 - u ^ 2) * ((t ^ 2 + 1) * (1 + u ^ 2 * t ^ 2) ^ (m + 1))⁻¹) =
          fun t : ℝ ↦
            ((t ^ 2 + 1) * (1 + u ^ 2 * t ^ 2) ^ m)⁻¹ -
              u ^ 2 * (1 + u ^ 2 * t ^ 2)⁻¹ ^ (m + 1) := by
        ext t
        have hd1 : t ^ 2 + 1 ≠ 0 := by positivity
        have hd2 : 1 + u ^ 2 * t ^ 2 ≠ 0 := by positivity
        rw [inv_pow]
        field_simp [hd1, hd2]
        ring
      have hint1 := integrableOn_Ioi_craigFading m (sq_nonneg u)
      have hint2 :=
        (integrableOn_Ioi_inv_one_add_mul_sq_pow (Nat.succ_pos m) hu_pos).const_mul (u ^ 2)
      have hint_eq := congrArg (fun f : ℝ → ℝ ↦ (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), f t) hpf
      change (Real.pi)⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ), (1 - u ^ 2) * ((t ^ 2 + 1) * (1 + u ^ 2 * t ^ 2) ^ (m + 1))⁻¹ =
        (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          (((t ^ 2 + 1) * (1 + u ^ 2 * t ^ 2) ^ m)⁻¹ -
            u ^ 2 * (1 + u ^ 2 * t ^ 2)⁻¹ ^ (m + 1)) at hint_eq
      rw [integral_const_mul, integral_sub hint1 hint2, integral_const_mul,
        integral_Ioi_inv_one_add_mul_sq_pow hu_pos] at hint_eq
      have hscaled :
          (Real.pi)⁻¹ * (u ^ 2 * (u⁻¹ * ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ ^ (m + 1))) =
            u * ((Real.pi)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 2)⁻¹ ^ (m + 1)) := by
        field_simp [hu_pos.ne']
      rw [mul_sub, hscaled, integral_Ioi_inv_one_add_sq_pow m] at hint_eq
      dsimp only [J]
      rw [show (1 - u ^ 2) * ((Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
            ((t ^ 2 + 1) * (1 + u ^ 2 * t ^ 2) ^ (m + 1))⁻¹) =
          (Real.pi)⁻¹ * ((1 - u ^ 2) * ∫ t in Set.Ioi (0 : ℝ),
            ((t ^ 2 + 1) * (1 + u ^ 2 * t ^ 2) ^ (m + 1))⁻¹) by ring]
      exact hint_eq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hG)
    change J (k + 1) = tariccoBiglieriB (k + 1) u
    induction k with
    | zero =>
      have h0 := hstep 0
      have hJ0 : J 0 = 1 / 2 := by
        dsimp only [J]
        simp only [pow_zero, mul_one, integral_Ioi_inv_sq_add_one]
        field_simp [Real.pi_pos.ne']
      rw [hJ0, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one] at h0
      rw [zero_add, tariccoBiglieriB_one]
      have h1mu : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
      have h1pu : 1 + u ≠ 0 := by linarith
      have h1mu2_eq : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      have hJ_eq : J 1 = ((1 - u ^ 2) * J 1) / (1 - u ^ 2) := by
        field_simp [h1mu2]
      rw [hJ_eq, h0, h1mu2_eq]
      field_simp [h1mu, h1pu]
    | succ k ih =>
      have hm := hstep (k + 1)
      have hrec := tariccoBiglieriB_recurrence (Nat.succ_pos k) (u := u) (by linarith)
      rw [ih (Nat.succ_pos k)] at hm
      exact mul_left_cancel₀ h1mu2 (hm.trans hrec.symm)

/-- **Taricco–Biglieri diversity integral bound**: for every $G \ge 1$ and $\delta \in (0, 1]$,
$\pi^{-1} \int_0^\infty ((t^2 + 1)(1 + \delta t^2)^G)^{-1}\,dt \le B_G(\delta)$. -/
theorem tariccoBiglieri_integral_le {G : ℕ} (hG : 1 ≤ G) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ G)⁻¹ ≤
      tariccoBiglieriB G δ := by
  rw [alouiniSimon_integral_eq hG hδ0]
  exact tariccoBiglieriB_antitone hδ0.le (Real.le_sqrt_of_sq_le (by nlinarith))

private lemma continuous_finset_prod' {ι M X : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [CommMonoid M] [ContinuousMul M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_Ioi_rayleighIntegrand {ι : Type*} (s : Finset ι) (γ : ι → ℝ)
    (hγ : ∀ i ∈ s, 0 ≤ γ i) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹)
      (Set.Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ := by
    refine (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).mul ?_
    refine continuous_finset_prod' s _ fun i hi ↦ Continuous.inv₀ (by fun_prop) fun t ↦ ?_
    have := hγ i hi
    positivity
  refine integrableOn_Ioi_inv_sq_add_one.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  have hprod_nn : 0 ≤ ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ :=
    Finset.prod_nonneg fun i hi ↦ by have := hγ i hi; positivity
  have hprod_le : ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i hi ↦ by have := hγ i hi; positivity) fun i hi ↦ ?_
    exact inv_le_one_of_one_le₀ (by nlinarith [hγ i hi, sq_nonneg t])
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hprod_nn)]
  exact mul_le_of_le_one_right (by positivity) hprod_le

/-- **Taricco–Biglieri product bound for Craig integrals**: for any nonempty finite index set
$s$ and positive gains $\gamma_i > 0$,
$\pi^{-1} \int_0^\infty (t^2 + 1)^{-1} \prod_{i \in s} (1 + \gamma_i (t^2 + 1))^{-1}\,dt
\le B_{|s|}(\min_{i \in s} \frac{\gamma_i}{1 + \gamma_i}) \prod_{i \in s} (1 + \gamma_i)^{-1}$. -/
theorem rayleighProduct_craigIntegral_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (γ : ι → ℝ) (hγ : ∀ i ∈ s, 0 < γ i) :
    (Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ ≤
      tariccoBiglieriB s.card (s.inf' hs fun i ↦ γ i / (1 + γ i)) *
        ∏ i ∈ s, (1 + γ i)⁻¹ := by
  set δ : ℝ := s.inf' hs fun i ↦ γ i / (1 + γ i)
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff hs).mpr fun i hi ↦
    div_pos (hγ i hi) (by linarith [hγ i hi])
  have hδ1 : δ ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := hs
    exact (Finset.inf'_le (fun i ↦ γ i / (1 + γ i)) hi₀).trans
      ((div_le_one (by linarith [hγ i₀ hi₀])).mpr (by linarith [hγ i₀ hi₀]))
  have hC_nn : 0 ≤ ∏ i ∈ s, (1 + γ i)⁻¹ :=
    Finset.prod_nonneg fun i hi ↦ inv_nonneg.mpr (by linarith [hγ i hi])
  have hpt : ∀ t : ℝ,
      (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ ≤
        (∏ i ∈ s, (1 + γ i)⁻¹) * ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ s.card)⁻¹ := fun t ↦ by
    have hprod_le :
        ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ ≤
          (∏ i ∈ s, (1 + γ i)⁻¹) * (1 + δ * t ^ 2)⁻¹ ^ s.card := by
      have hprod_eq :
          ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ =
            ∏ i ∈ s, ((1 + γ i)⁻¹ * (1 + (γ i / (1 + γ i)) * t ^ 2)⁻¹) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have h1γ : 1 + γ i ≠ 0 := by linarith [hγ i hi]
        rw [← mul_inv]
        congr 1
        field_simp [h1γ]
        ring
      have hconst_prod :
          ∏ _i ∈ s, (1 + δ * t ^ 2)⁻¹ = (1 + δ * t ^ 2)⁻¹ ^ s.card :=
        Finset.prod_const (1 + δ * t ^ 2)⁻¹
      rw [hprod_eq, ← hconst_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i hi ↦ by have := hγ i hi; positivity) fun i hi ↦ ?_
      have h1γ : 0 < 1 + γ i := by linarith [hγ i hi]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
      have hinf : δ ≤ γ i / (1 + γ i) := Finset.inf'_le (fun j ↦ γ j / (1 + γ j)) hi
      nlinarith [sq_nonneg t]
    calc
      (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹
          ≤ (t ^ 2 + 1)⁻¹ * ((∏ i ∈ s, (1 + γ i)⁻¹) * (1 + δ * t ^ 2)⁻¹ ^ s.card) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (∏ i ∈ s, (1 + γ i)⁻¹) * ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ s.card)⁻¹ := by
        rw [inv_pow, mul_inv]
        ring
  have hint_mono :
      ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ ≤
        (∏ i ∈ s, (1 + γ i)⁻¹) *
          ∫ t in Set.Ioi (0 : ℝ), ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ s.card)⁻¹ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      (integrableOn_Ioi_rayleighIntegrand s γ fun i hi ↦ (hγ i hi).le)
      ((integrableOn_Ioi_craigFading s.card hδ0.le).const_mul _)
      measurableSet_Ioi fun t _ ↦ hpt t
  have hpi_inv : 0 ≤ (Real.pi)⁻¹ := by positivity
  calc
    (Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹
        ≤ (∏ i ∈ s, (1 + γ i)⁻¹) *
            ((Real.pi)⁻¹ *
              ∫ t in Set.Ioi (0 : ℝ), ((t ^ 2 + 1) * (1 + δ * t ^ 2) ^ s.card)⁻¹) := by
          linarith [mul_le_mul_of_nonneg_left hint_mono hpi_inv]
    _ ≤ (∏ i ∈ s, (1 + γ i)⁻¹) * tariccoBiglieriB s.card δ :=
      mul_le_mul_of_nonneg_left (tariccoBiglieri_integral_le hs.card_pos hδ0 hδ1) hC_nn
    _ = tariccoBiglieriB s.card δ * ∏ i ∈ s, (1 + γ i)⁻¹ := mul_comm _ _

/-- **Chernoff product bound for Craig integrals**: for any finite index set $s$ and nonnegative
gains $\gamma_i \ge 0$,
$\pi^{-1} \int_0^\infty (t^2 + 1)^{-1} \prod_{i \in s} (1 + \gamma_i (t^2 + 1))^{-1}\,dt
\le \frac{1}{2} \prod_{i \in s} (1 + \gamma_i)^{-1}$. -/
theorem rayleighProduct_craigIntegral_le_chernoff {ι : Type*} (s : Finset ι) (γ : ι → ℝ)
    (hγ : ∀ i ∈ s, 0 ≤ γ i) :
    (Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ ≤
      (1 / 2) * ∏ i ∈ s, (1 + γ i)⁻¹ := by
  have hint_mono :
      ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ ≤
        (∏ i ∈ s, (1 + γ i)⁻¹) * ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_Ioi_rayleighIntegrand s γ hγ)
      (integrableOn_Ioi_inv_sq_add_one.const_mul _) measurableSet_Ioi fun t _ ↦ ?_
    have hprod_le : ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹ ≤ ∏ i ∈ s, (1 + γ i)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun i hi ↦ by have := hγ i hi; positivity) fun i hi ↦ ?_
      exact inv_anti₀ (by linarith [hγ i hi]) (by nlinarith [hγ i hi, sq_nonneg t])
    calc
      (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹
          ≤ (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i)⁻¹ :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (∏ i ∈ s, (1 + γ i)⁻¹) * (t ^ 2 + 1)⁻¹ := mul_comm _ _
  rw [integral_Ioi_inv_sq_add_one] at hint_mono
  have hpi : 0 < Real.pi := Real.pi_pos
  calc
    (Real.pi)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ * ∏ i ∈ s, (1 + γ i * (t ^ 2 + 1))⁻¹
        ≤ (Real.pi)⁻¹ * ((∏ i ∈ s, (1 + γ i)⁻¹) * (Real.pi / 2)) :=
      mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = (1 / 2) * ∏ i ∈ s, (1 + γ i)⁻¹ := by
      field_simp [hpi.ne']

end ProbabilityTheory

end
