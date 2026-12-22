module

public import PaperLib.Dynamics.Complex.MandelbrotSet

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Joint Continuity of the Quadratic Green's Function and Exterior Böttcher Uniformization

This module develops uniform parameter control of the dynamical Green's function
$(c, z) \mapsto G_{Q_c}(z)$ and the explicit exterior Böttcher coordinate
$\varphi^{\mathrm{ext}}_c(z)$ near infinity for the complex quadratic family
$q_c(z) = z^2 + c$ ($Q_c(X) = X^2 + c \in \mathbb{C}[X]$).

We establish uniform logarithmic growth bounds and joint continuity of $(c, z) \mapsto G_{Q_c}(z)$
on $\mathbb{C} \times \mathbb{C}$, construct the convergent exterior Böttcher logarithmic series
on the open escaping domain
$\{(c, z) \mid 4 < \lVert z \rVert \land \lVert c \rVert < (3/2) \lVert z \rVert\}$, establish its
functional equation $\varphi^{\mathrm{ext}}_c(q_c(z)) = (\varphi^{\mathrm{ext}}_c(z))^2$, Green
identity $\lVert \varphi^{\mathrm{ext}}_c(z) \rVert = \exp(G_{Q_c}(z))$, holomorphicity in $z$ and
along Mandelbrot polynomials $M_{k+1}(c)$, and joint continuity in $(c, z)$, and prove via Cauchy's
derivative estimate and the Banach contraction principle that $\varphi^{\mathrm{ext}}_c$ maps an
explicit uniform Green superlevel set biholomorphically onto the exterior of a circle with jointly
continuous inverse. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.Complex.quadraticBoettcherLogSeries`: the exterior Böttcher logarithmic
  series $S(c, z) = \sum_{k=0}^\infty 2^{-(k+1)} \mathrm{Log}(1 + c / (q_c^{[k]}(z))^2)$.
- `PaperLib.Dynamics.Complex.quadraticBoettcherExt`: the explicit exterior Böttcher map
  $\varphi^{\mathrm{ext}}_c(z) = z \exp(S(c, z))$.
- `PaperLib.Dynamics.Complex.exteriorBoettcherLevel`: explicit uniform Green superlevel threshold
  $L_0(R)$ for parameters $\lVert c \rVert \le R$ ($R \ge 2$).
- `PaperLib.Dynamics.Complex.quadraticBoettcherExtInv`: the inverse of
  $\varphi^{\mathrm{ext}}_c$ on the Green superlevel set $\{z \mid G_{Q_c}(z) > L_0(R)\}$.

## Main results

- `PaperLib.Dynamics.Complex.abs_quadraticDynamicalGreen_sub_log_max_le`: uniform logarithmic
  growth estimate $|G_{Q_c}(z) - \log \max(R + 2, \lVert z \rVert)| \le \log(R + 2)$ for
  $\lVert c \rVert \le R$ ($R \ge 2$).
- `PaperLib.Dynamics.Complex.continuous_quadraticDynamicalGreen_prod`,
  `PaperLib.Dynamics.Complex.continuous_quadraticDynamicalGreen_zero`: joint continuity of
  $(c, z) \mapsto G_{Q_c}(z)$ and continuity of the critical Green potential $c \mapsto G_{Q_c}(0)$.
- `PaperLib.Dynamics.Complex.two_pow_mul_norm_le_norm_iterate_quadraticMap`,
  `PaperLib.Dynamics.Complex.iterate_quadraticMap_mem_extDomain`,
  `PaperLib.Dynamics.Complex.summable_norm_quadraticBoettcherLogSeries_term`,
  `PaperLib.Dynamics.Complex.norm_quadraticBoettcherLogSeries_le`,
  `PaperLib.Dynamics.Complex.norm_quadraticBoettcherExt_div_sub_one_le`,
  `PaperLib.Dynamics.Complex.half_norm_le_norm_quadraticBoettcherExt_and_le_two_mul`,
  `PaperLib.Dynamics.Complex.quadraticBoettcherExt_quadraticMap`,
  `PaperLib.Dynamics.Complex.norm_quadraticBoettcherExt_eq_exp_dynamicalGreen`:
  escape growth, absolute summability, quantitative bounds, Böttcher functional equation, and
  Green norm identity on the escaping exterior domain.
- `PaperLib.Dynamics.Complex.differentiableOn_quadraticBoettcherExt`,
  `PaperLib.Dynamics.Complex.continuousOn_quadraticBoettcherExt_prod`,
  `PaperLib.Dynamics.Complex.differentiableOn_quadraticBoettcherExt_mandelbrotPoly`:
  holomorphicity in $z$, joint continuity in $(c, z)$, and holomorphicity along $M_{k+1}(c)$.
- `PaperLib.Dynamics.Complex.norm_gt_eight_div_of_exteriorBoettcherLevel_lt`,
  `PaperLib.Dynamics.Complex.bijOn_quadraticBoettcherExt_superlevel`,
  `PaperLib.Dynamics.Complex.continuousOn_quadraticBoettcherExtInv_prod`:
  uniform exterior biholomorphism onto $\{w \mid \lVert w \rVert > \exp(L_0(R))\}$ with sharp
  superlevel lower bound, asymptotic bound, and jointly continuous inverse on
  $B(0, R) \times \{w \mid \lVert w \rVert > \exp(L_0(R))\}$.

## References

- A. Douady and J. H. Hubbard, *Itération des polynômes quadratiques complexes*,
  C. R. Acad. Sci. Paris Sér. I Math. **294** (1982), no. 3, 123–126.
- L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext, Springer-Verlag, New York,
  1993, Chapter VIII, §1. ISBN 978-0-387-97942-7.
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies,
  vol. 160, Princeton University Press, Princeton, NJ, 2006, §§9, 18. ISBN 978-0-691-12488-9.
* Nicolae Mihalache, Francois Vigneron, *Factorization of the quadratic Misiurewicz-Thurston
  polynomials*, arXiv:2506.17662 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Polynomial Set
open scoped Topology

namespace PaperLib.Dynamics.Complex

/-! ### Joint Continuity and Uniform Growth Bounds for the Quadratic Green's Function -/

section GreenFunctionJointContinuity

private noncomputable def quadGreenModApprox (R : ℝ) (n : ℕ) (p : ℂ × ℂ) : ℝ :=
  ((2 : ℝ)⁻¹) ^ n * Real.log (max (R + 2) ‖(_root_.Complex.quadraticMap p.1)^[n] p.2‖)

private lemma continuous_iterate_quadraticMap_prod (n : ℕ) :
    Continuous (fun p : ℂ × ℂ ↦ (_root_.Complex.quadraticMap p.1)^[n] p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simpa only [Function.iterate_succ_apply', _root_.Complex.quadraticMap_def] using
      (ih.fun_pow 2).fun_add continuous_fst

private lemma continuous_quadGreenModApprox {R : ℝ} (hR : 2 ≤ R) (n : ℕ) :
    Continuous (quadGreenModApprox R n) := by
  have hpos : ∀ p : ℂ × ℂ,
      max (R + 2) ‖(_root_.Complex.quadraticMap p.1)^[n] p.2‖ ≠ 0 := fun p ↦
    ne_of_gt ((by linarith : (0 : ℝ) < R + 2).trans_le (le_max_left _ _))
  exact continuous_const.mul <| Real.continuousOn_log.comp_continuous
    (continuous_const.max (continuous_iterate_quadraticMap_prod n).norm) hpos

private lemma tendsto_quadGreenModApprox {R : ℝ} (hR : 2 ≤ R) (c z : ℂ) :
    Tendsto (fun n : ℕ ↦ quadGreenModApprox R n (c, z)) atTop
      (𝓝 ((_root_.Complex.quadraticPoly c).dynamicalGreen z)) := by
  have hM1 : (1 : ℝ) ≤ R + 2 := by linarith
  have hMpos : (0 : ℝ) < R + 2 := by linarith
  have hlo (n : ℕ) :
      (_root_.Complex.quadraticPoly c).greenApprox n z ≤ quadGreenModApprox R n (c, z) := by
    rw [Polynomial.greenApprox_def, _root_.Complex.natDegree_quadraticPoly,
      _root_.Complex.eval_quadraticPoly_eq_quadraticMap, quadGreenModApprox]
    push_cast
    refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by positivity)
    · exact zero_lt_one.trans_le (le_max_left 1 _)
    · exact max_le_max_right _ hM1
  have hhi (n : ℕ) : quadGreenModApprox R n (c, z) ≤
      (_root_.Complex.quadraticPoly c).greenApprox n z +
        ((2 : ℝ)⁻¹) ^ n * Real.log (R + 2) := by
    rw [Polynomial.greenApprox_def, _root_.Complex.natDegree_quadraticPoly,
      _root_.Complex.eval_quadraticPoly_eq_quadraticMap, quadGreenModApprox]
    push_cast
    set w := (_root_.Complex.quadraticMap c)^[n] z
    have h1w : (0 : ℝ) < max 1 ‖w‖ := zero_lt_one.trans_le (le_max_left 1 _)
    have hmax_le : max (R + 2) ‖w‖ ≤ (R + 2) * max 1 ‖w‖ := max_le
      (le_mul_of_one_le_right hMpos.le (le_max_left 1 _))
      (le_mul_of_one_le_left (norm_nonneg w) hM1 |>.trans
        (mul_le_mul_of_nonneg_left (le_max_right 1 _) hMpos.le))
    have hlog : Real.log (max (R + 2) ‖w‖) ≤ Real.log (R + 2) + Real.log (max 1 ‖w‖) := by
      rw [← Real.log_mul hMpos.ne' h1w.ne']
      exact Real.log_le_log (hMpos.trans_le (le_max_left _ _)) hmax_le
    calc ((2 : ℝ)⁻¹) ^ n * Real.log (max (R + 2) ‖w‖)
        ≤ ((2 : ℝ)⁻¹) ^ n * (Real.log (R + 2) + Real.log (max 1 ‖w‖)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = ((2 : ℝ)⁻¹) ^ n * Real.log (max 1 ‖w‖) + ((2 : ℝ)⁻¹) ^ n * Real.log (R + 2) := by ring
  have hgreen : Tendsto (fun n : ℕ ↦ (_root_.Complex.quadraticPoly c).greenApprox n z) atTop
      (𝓝 ((_root_.Complex.quadraticPoly c).dynamicalGreen z)) :=
    Polynomial.tendsto_greenApprox (by simp) z
  have hrem : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n * Real.log (R + 2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const
        (Real.log (R + 2))
  have hhi_tend : Tendsto
      (fun n : ℕ ↦ (_root_.Complex.quadraticPoly c).greenApprox n z +
        ((2 : ℝ)⁻¹) ^ n * Real.log (R + 2))
      atTop (𝓝 ((_root_.Complex.quadraticPoly c).dynamicalGreen z)) := by
    simpa only [add_zero] using hgreen.add hrem
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hgreen hhi_tend hlo hhi

private lemma abs_log_max_quadraticMap_sub_two_mul_le {R : ℝ} (hR : 2 ≤ R) {c : ℂ}
    (hc : ‖c‖ ≤ R) (w : ℂ) :
    |Real.log (max (R + 2) ‖_root_.Complex.quadraticMap c w‖) -
        2 * Real.log (max (R + 2) ‖w‖)| ≤ Real.log (R + 2) := by
  set M : ℝ := R + 2
  set u : ℝ := max M ‖w‖
  have hM4 : 4 ≤ M := by dsimp [M]; linarith
  have hMpos : 0 < M := by linarith
  have huM : M ≤ u := le_max_left M ‖w‖
  have hwu : ‖w‖ ≤ u := le_max_right M ‖w‖
  have hupos : 0 < u := hMpos.trans_le huM
  have hupper : max M ‖_root_.Complex.quadraticMap c w‖ ≤ M * u ^ 2 := by
    refine max_le (by nlinarith) ?_
    rw [_root_.Complex.quadraticMap_def]
    have htri : ‖w ^ 2 + c‖ ≤ ‖w‖ ^ 2 + ‖c‖ := (norm_add_le _ _).trans (by rw [norm_pow])
    nlinarith [norm_nonneg w]
  have hlower : M⁻¹ * u ^ 2 ≤ max M ‖_root_.Complex.quadraticMap c w‖ := by
    by_cases hwm : M ≤ ‖w‖
    · have hu_eq : u = ‖w‖ := max_eq_right hwm
      have htri := norm_add_le (w ^ 2 + c) (-c)
      rw [add_neg_cancel_right, norm_pow, norm_neg, ← _root_.Complex.quadraticMap_def] at htri
      have hsub : u ^ 2 - R ≤ ‖_root_.Complex.quadraticMap c w‖ := by rw [hu_eq]; linarith
      have hinv_le : M⁻¹ * u ^ 2 ≤ u ^ 2 - R := by
        rw [inv_mul_eq_div, div_le_iff₀ hMpos]
        dsimp [M] at hM4 huM ⊢
        nlinarith
      exact hinv_le.trans (hsub.trans (le_max_right _ _))
    · push Not at hwm
      have hu_eq : u = M := max_eq_left hwm.le
      have heq : M⁻¹ * u ^ 2 = M := by
        rw [hu_eq, sq, ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
      rw [heq]; exact le_max_left _ _
  have hlog_hi : Real.log (max M ‖_root_.Complex.quadraticMap c w‖) ≤
      Real.log M + 2 * Real.log u := by
    have h1 := Real.log_le_log (hMpos.trans_le (le_max_left _ _)) hupper
    rw [Real.log_mul hMpos.ne' (pow_ne_zero 2 hupos.ne'), Real.log_pow] at h1
    simpa only [Nat.cast_ofNat] using h1
  have hlog_lo : -Real.log M + 2 * Real.log u ≤
      Real.log (max M ‖_root_.Complex.quadraticMap c w‖) := by
    have h1 := Real.log_le_log (mul_pos (inv_pos.mpr hMpos) (pow_pos hupos 2)) hlower
    rw [Real.log_mul (inv_ne_zero hMpos.ne') (pow_ne_zero 2 hupos.ne'), Real.log_inv,
      Real.log_pow] at h1
    simpa only [Nat.cast_ofNat] using h1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_quadGreenModApprox_succ_sub_le {R : ℝ} (hR : 2 ≤ R) {c : ℂ} (hc : ‖c‖ ≤ R)
    (z : ℂ) (n : ℕ) :
    |quadGreenModApprox R (n + 1) (c, z) - quadGreenModApprox R n (c, z)| ≤
      ((2 : ℝ)⁻¹) ^ (n + 1) * Real.log (R + 2) := by
  have hdiff : quadGreenModApprox R (n + 1) (c, z) - quadGreenModApprox R n (c, z) =
      ((2 : ℝ)⁻¹) ^ (n + 1) *
        (Real.log (max (R + 2) ‖_root_.Complex.quadraticMap c
            ((_root_.Complex.quadraticMap c)^[n] z)‖) -
          2 * Real.log (max (R + 2) ‖(_root_.Complex.quadraticMap c)^[n] z‖)) := by
    simp only [quadGreenModApprox, Function.iterate_succ_apply', pow_succ]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (abs_log_max_quadraticMap_sub_two_mul_le hR hc _) (by positivity)

private lemma abs_quadGreenModApprox_add_sub_le {R : ℝ} (hR : 2 ≤ R) {c : ℂ} (hc : ‖c‖ ≤ R)
    (z : ℂ) (n k : ℕ) :
    |quadGreenModApprox R (n + k) (c, z) - quadGreenModApprox R n (c, z)| ≤
      (((2 : ℝ)⁻¹) ^ n - ((2 : ℝ)⁻¹) ^ (n + k)) * Real.log (R + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := abs_quadGreenModApprox_succ_sub_le hR hc z (n + k)
    have htri : |quadGreenModApprox R (n + (k + 1)) (c, z) - quadGreenModApprox R n (c, z)| ≤
        |quadGreenModApprox R (n + k + 1) (c, z) - quadGreenModApprox R (n + k) (c, z)| +
          |quadGreenModApprox R (n + k) (c, z) - quadGreenModApprox R n (c, z)| := by
      simpa only [Nat.add_assoc] using
        abs_sub_le (quadGreenModApprox R (n + k + 1) (c, z))
          (quadGreenModApprox R (n + k) (c, z)) (quadGreenModApprox R n (c, z))
    have halg : ((2 : ℝ)⁻¹) ^ (n + k + 1) * Real.log (R + 2) +
        (((2 : ℝ)⁻¹) ^ n - ((2 : ℝ)⁻¹) ^ (n + k)) * Real.log (R + 2) =
        (((2 : ℝ)⁻¹) ^ n - ((2 : ℝ)⁻¹) ^ (n + (k + 1))) * Real.log (R + 2) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    linarith

private lemma abs_quadraticDynamicalGreen_sub_quadGreenModApprox_le {R : ℝ} (hR : 2 ≤ R)
    {c : ℂ} (hc : ‖c‖ ≤ R) (z : ℂ) (n : ℕ) :
    |(_root_.Complex.quadraticPoly c).dynamicalGreen z - quadGreenModApprox R n (c, z)| ≤
      ((2 : ℝ)⁻¹) ^ n * Real.log (R + 2) := by
  have htend : Tendsto
      (fun k : ℕ ↦ |quadGreenModApprox R (n + k) (c, z) - quadGreenModApprox R n (c, z)|)
      atTop (𝓝 |(_root_.Complex.quadraticPoly c).dynamicalGreen z -
        quadGreenModApprox R n (c, z)|) := by
    have hshift : Tendsto (fun k : ℕ ↦ quadGreenModApprox R (n + k) (c, z)) atTop
        (𝓝 ((_root_.Complex.quadraticPoly c).dynamicalGreen z)) := by
      simpa only [add_comm] using
        (tendsto_add_atTop_iff_nat n).mpr (tendsto_quadGreenModApprox hR c z)
    exact (hshift.sub tendsto_const_nhds).abs
  have hlog_nonneg : 0 ≤ Real.log (R + 2) := Real.log_nonneg (by linarith)
  refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  refine (abs_quadGreenModApprox_add_sub_le hR hc z n k).trans ?_
  have hnonneg : 0 ≤ ((2 : ℝ)⁻¹) ^ (n + k) * Real.log (R + 2) := by positivity
  linarith

/-- Uniform logarithmic growth bound for the quadratic dynamical Green's function: for every
$R \ge 2$, $\lVert c \rVert \le R$, and $z \in \mathbb{C}$,
$|G_{Q_c}(z) - \log \max(R + 2, \lVert z \rVert)| \le \log(R + 2)$. -/
theorem abs_quadraticDynamicalGreen_sub_log_max_le {R : ℝ} (hR : 2 ≤ R) {c : ℂ}
    (hc : ‖c‖ ≤ R) (z : ℂ) :
    |(_root_.Complex.quadraticPoly c).dynamicalGreen z - Real.log (max (R + 2) ‖z‖)| ≤
      Real.log (R + 2) := by
  simpa only [quadGreenModApprox, pow_zero, one_mul, Function.iterate_zero_apply] using
    abs_quadraticDynamicalGreen_sub_quadGreenModApprox_le hR hc z 0

/-- Joint continuity of the quadratic dynamical Green's function $(c, z) \mapsto G_{Q_c}(z)$
on $\mathbb{C} \times \mathbb{C}$. -/
theorem continuous_quadraticDynamicalGreen_prod :
    Continuous (fun p : ℂ × ℂ ↦ (_root_.Complex.quadraticPoly p.1).dynamicalGreen p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  set R : ℝ := max ‖p₀.1‖ 2 + 1
  have hR : 2 ≤ R := by dsimp [R]; linarith [le_max_right ‖p₀.1‖ 2]
  have hR_gt : ‖p₀.1‖ < R := by dsimp [R]; linarith [le_max_left ‖p₀.1‖ 2]
  let S : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) R ×ˢ (Set.univ : Set ℂ)
  have hunif : TendstoUniformlyOn (quadGreenModApprox R)
      (fun p : ℂ × ℂ ↦ (_root_.Complex.quadraticPoly p.1).dynamicalGreen p.2) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hrem : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n * Real.log (R + 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
          |>.mul_const (Real.log (R + 2))
    filter_upwards [(tendsto_order.mp hrem).2 ε hε] with n hn p hp
    have hpc : ‖p.1‖ ≤ R := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hp.1
    rw [Real.dist_eq]
    exact (abs_quadraticDynamicalGreen_sub_quadGreenModApprox_le hR hpc p.2 n).trans_lt hn
  have hcontOn : ContinuousOn
      (fun p : ℂ × ℂ ↦ (_root_.Complex.quadraticPoly p.1).dynamicalGreen p.2) S :=
    hunif.continuousOn (Eventually.of_forall fun n ↦
      (continuous_quadGreenModApprox hR n).continuousOn).frequently
  have hmem_nhds : S ∈ 𝓝 p₀ := by
    have hopen : IsOpen (Metric.ball (0 : ℂ) R ×ˢ (Set.univ : Set ℂ)) :=
      Metric.isOpen_ball.prod isOpen_univ
    refine Filter.mem_of_superset
      (hopen.mem_nhds ⟨by simpa [Metric.mem_ball, dist_zero_right] using hR_gt, trivial⟩) ?_
    exact Set.prod_mono Metric.ball_subset_closedBall Subset.rfl
  exact hcontOn.continuousAt hmem_nhds

/-- Continuity of the critical quadratic Green potential $c \mapsto G_{Q_c}(0)$ on $\mathbb{C}$. -/
theorem continuous_quadraticDynamicalGreen_zero :
    Continuous (fun c : ℂ ↦ (_root_.Complex.quadraticPoly c).dynamicalGreen 0) :=
  Continuous.comp (f := fun c : ℂ ↦ (c, (0 : ℂ)))
    (g := fun p : ℂ × ℂ ↦ (_root_.Complex.quadraticPoly p.1).dynamicalGreen p.2)
    continuous_quadraticDynamicalGreen_prod (continuous_id'.prodMk continuous_const)

end GreenFunctionJointContinuity

/-! ### Explicit Exterior Böttcher Logarithmic Series and Map -/

section ExteriorBoettcherMap

/-- Exterior Böttcher logarithmic series
$S(c, z) := \sum_{k=0}^\infty 2^{-(k+1)} \mathrm{Log}(1 + c / (q_c^{[k]}(z))^2)$. -/
@[expose] noncomputable def quadraticBoettcherLogSeries (c z : ℂ) : ℂ :=
  ∑' k : ℕ,
    (1 / ((2 : ℂ) ^ (k + 1))) *
      _root_.Complex.log (1 + c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2)

/-- Explicit exterior Böttcher map $\varphi^{\mathrm{ext}}_c(z) := z \exp(S(c, z))$. -/
@[expose] noncomputable def quadraticBoettcherExt (c z : ℂ) : ℂ :=
  z * _root_.Complex.exp (quadraticBoettcherLogSeries c z)

private noncomputable def boettcherTerm (k : ℕ) (c z : ℂ) : ℂ :=
  (1 / ((2 : ℂ) ^ (k + 1))) *
    _root_.Complex.log (1 + c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2)

/-- Exponential escape growth on the exterior domain: if $\lVert z \rVert > 4$ and
$\lVert c \rVert < (3 / 2) \lVert z \rVert$, then
$\lVert q_c^{[k]}(z) \rVert \ge 2^k \lVert z \rVert$ for every $k \in \mathbb{N}$. -/
theorem two_pow_mul_norm_le_norm_iterate_quadraticMap {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (k : ℕ) :
    (2 : ℝ) ^ k * ‖z‖ ≤ ‖(_root_.Complex.quadraticMap c)^[k] z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    set w := (_root_.Complex.quadraticMap c)^[k] z
    have hzw : ‖z‖ ≤ ‖w‖ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith [norm_nonneg z]
    have htri := norm_add_le (w ^ 2 + c) (-c)
    rw [add_neg_cancel_right, norm_pow, norm_neg, ← _root_.Complex.quadraticMap_def] at htri
    rw [Function.iterate_succ_apply', pow_succ']
    nlinarith

private lemma iterate_quadraticMap_ne_zero {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (k : ℕ) :
    (_root_.Complex.quadraticMap c)^[k] z ≠ 0 := by
  refine norm_ne_zero_iff.mp (ne_of_gt ?_)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k * ‖z‖ := by positivity
  exact hpos.trans_le (two_pow_mul_norm_le_norm_iterate_quadraticMap hz hc k)

/-- Forward invariance of the exterior escaping domain under all iterates of $q_c$: if
$\lVert z \rVert > 4$ and $\lVert c \rVert < (3 / 2) \lVert z \rVert$, then
$\lVert q_c^{[k]}(z) \rVert > 4$ and $\lVert c \rVert < (3 / 2) \lVert q_c^{[k]}(z) \rVert$ for
every $k \in \mathbb{N}$. -/
theorem iterate_quadraticMap_mem_extDomain {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (k : ℕ) :
    4 < ‖(_root_.Complex.quadraticMap c)^[k] z‖ ∧
      ‖c‖ < (3 / 2 : ℝ) * ‖(_root_.Complex.quadraticMap c)^[k] z‖ := by
  have hle : ‖z‖ ≤ ‖(_root_.Complex.quadraticMap c)^[k] z‖ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hgrow := two_pow_mul_norm_le_norm_iterate_quadraticMap hz hc k
    nlinarith [norm_nonneg z]
  exact ⟨hz.trans_le hle, hc.trans_le (by linarith)⟩

private lemma norm_c_div_sq_iterate_le {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (k : ℕ) :
    ‖c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2‖ ≤ (3 / 2 : ℝ) / ((4 : ℝ) ^ k * ‖z‖) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hgrow := two_pow_mul_norm_le_norm_iterate_quadraticMap hz hc k
  have hsq : (4 : ℝ) ^ k * ‖z‖ ^ 2 ≤ ‖(_root_.Complex.quadraticMap c)^[k] z‖ ^ 2 := by
    have h1 : ((2 : ℝ) ^ k * ‖z‖) ^ 2 ≤ ‖(_root_.Complex.quadraticMap c)^[k] z‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hgrow 2
    have h2 : ((2 : ℝ) ^ k * ‖z‖) ^ 2 = (4 : ℝ) ^ k * ‖z‖ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rwa [h2] at h1
  rw [norm_div, norm_pow]
  calc ‖c‖ / ‖(_root_.Complex.quadraticMap c)^[k] z‖ ^ 2
      ≤ ((3 / 2 : ℝ) * ‖z‖) / ((4 : ℝ) ^ k * ‖z‖ ^ 2) :=
        div_le_div₀ (by positivity) hc.le (by positivity) hsq
    _ = (3 / 2 : ℝ) / ((4 : ℝ) ^ k * ‖z‖) := by field_simp [hz_pos.ne']

private lemma norm_c_div_sq_iterate_le_half {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (k : ℕ) :
    ‖c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2‖ ≤ 1 / 2 := by
  refine (norm_c_div_sq_iterate_le hz hc k).trans ?_
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private lemma one_add_c_div_sq_iterate_mem_slitPlane {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (k : ℕ) :
    1 + c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2 ∈ _root_.Complex.slitPlane := by
  set u : ℂ := c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2
  have hu : ‖u‖ ≤ 1 / 2 := norm_c_div_sq_iterate_le_half hz hc k
  have hre : -‖u‖ ≤ u.re := by linarith [neg_abs_le u.re, _root_.Complex.abs_re_le_norm u]
  rw [_root_.Complex.mem_slitPlane_iff]
  left
  simp only [_root_.Complex.add_re, _root_.Complex.one_re]
  linarith

private lemma norm_log_one_add_le_two_mul {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖_root_.Complex.log (1 + u)‖ ≤ 2 * ‖u‖ := by
  have h1 := _root_.Complex.norm_log_one_add_le (by linarith : ‖u‖ < 1)
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsq : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ ‖u‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u‖]
  nlinarith [norm_nonneg u]

private lemma norm_boettcherTerm_le {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (k : ℕ) :
    ‖boettcherTerm k c z‖ ≤ (3 / 2 : ℝ) / ‖z‖ * ((8 : ℝ)⁻¹) ^ k := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hlog : ‖_root_.Complex.log (1 + c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2)‖ ≤
      2 * ((3 / 2 : ℝ) / ((4 : ℝ) ^ k * ‖z‖)) :=
    (norm_log_one_add_le_two_mul (norm_c_div_sq_iterate_le_half hz hc k)).trans
      (mul_le_mul_of_nonneg_left (norm_c_div_sq_iterate_le hz hc k) (by norm_num))
  rw [boettcherTerm, norm_mul, norm_div, norm_one, norm_pow, _root_.Complex.norm_ofNat]
  calc 1 / (2 : ℝ) ^ (k + 1) *
        ‖_root_.Complex.log (1 + c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2)‖
      ≤ 1 / (2 : ℝ) ^ (k + 1) * (2 * ((3 / 2 : ℝ) / ((4 : ℝ) ^ k * ‖z‖))) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (3 / 2 : ℝ) / ‖z‖ * ((8 : ℝ)⁻¹) ^ k := by
        rw [inv_pow, pow_succ', show (8 : ℝ) ^ k = (2 : ℝ) ^ k * (4 : ℝ) ^ k by
          rw [← mul_pow]; norm_num]
        field_simp [hz_pos.ne']

private lemma norm_boettcherTerm_le_uniform {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (k : ℕ) :
    ‖boettcherTerm k c z‖ ≤ (3 / 8 : ℝ) * ((8 : ℝ)⁻¹) ^ k := by
  refine (norm_boettcherTerm_le hz hc k).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma summable_boettcherTerm {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) :
    Summable (fun k : ℕ ↦ boettcherTerm k c z) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (8 : ℝ)⁻¹ < 1)).mul_left
      ((3 / 2 : ℝ) / ‖z‖))
    (norm_boettcherTerm_le hz hc)

/-- Absolute summability of the exterior Böttcher logarithmic series on the escaping domain. -/
theorem summable_norm_quadraticBoettcherLogSeries_term {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) :
    Summable (fun k : ℕ ↦ ‖(1 / ((2 : ℂ) ^ (k + 1))) *
      _root_.Complex.log (1 + c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2)‖) :=
  (summable_boettcherTerm hz hc).norm

/-- Quantitative upper bound $\lVert S(c, z) \rVert \le 2 / \lVert z \rVert$ for the exterior
Böttcher logarithmic series on the escaping domain. -/
theorem norm_quadraticBoettcherLogSeries_le {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) :
    ‖quadraticBoettcherLogSeries c z‖ ≤ 2 / ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hgeom : Summable (fun k : ℕ ↦ (3 / 2 : ℝ) / ‖z‖ * ((8 : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (8 : ℝ)⁻¹ < 1)).mul_left _
  have hsum := summable_boettcherTerm hz hc
  change ‖∑' k : ℕ, boettcherTerm k c z‖ ≤ 2 / ‖z‖
  calc ‖∑' k : ℕ, boettcherTerm k c z‖
      ≤ ∑' k : ℕ, ‖boettcherTerm k c z‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k : ℕ, (3 / 2 : ℝ) / ‖z‖ * ((8 : ℝ)⁻¹) ^ k :=
        Summable.tsum_le_tsum (norm_boettcherTerm_le hz hc) hsum.norm hgeom
    _ = (3 / 2 : ℝ) / ‖z‖ * (1 - (8 : ℝ)⁻¹)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 2 / ‖z‖ := by
        have h12 : (3 / 2 : ℝ) / ‖z‖ * (1 - (8 : ℝ)⁻¹)⁻¹ = (12 / 7 : ℝ) / ‖z‖ := by ring
        rw [h12]
        exact div_le_div_of_nonneg_right (by norm_num) hz_pos.le

/-- Asymptotic identity estimate
$\lVert \varphi^{\mathrm{ext}}_c(z) / z - 1 \rVert \le 4 / \lVert z \rVert$ for
$\lVert z \rVert \ge 8$ and $\lVert c \rVert < (3 / 2) \lVert z \rVert$. -/
theorem norm_quadraticBoettcherExt_div_sub_one_le {c z : ℂ} (hz : 8 ≤ ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) :
    ‖quadraticBoettcherExt c z / z - 1‖ ≤ 4 / ‖z‖ := by
  have hz4 : 4 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hS : ‖quadraticBoettcherLogSeries c z‖ ≤ 2 / ‖z‖ :=
    norm_quadraticBoettcherLogSeries_le hz4 hc
  have hS1 : ‖quadraticBoettcherLogSeries c z‖ ≤ 1 := by
    refine hS.trans ?_
    rw [div_le_one (by linarith)]
    linarith
  rw [quadraticBoettcherExt, mul_div_cancel_left₀ _ hz_ne]
  calc ‖_root_.Complex.exp (quadraticBoettcherLogSeries c z) - 1‖
      ≤ 2 * ‖quadraticBoettcherLogSeries c z‖ := _root_.Complex.norm_exp_sub_one_le hS1
    _ ≤ 2 * (2 / ‖z‖) := by linarith
    _ = 4 / ‖z‖ := by ring

/-- Two-sided linear modulus bounds
$\frac{1}{2} \lVert z \rVert \le \lVert \varphi^{\mathrm{ext}}_c(z) \rVert \le 2 \lVert z \rVert$
for $\lVert z \rVert \ge 16$ and $\lVert c \rVert < (3 / 2) \lVert z \rVert$. -/
theorem half_norm_le_norm_quadraticBoettcherExt_and_le_two_mul {c z : ℂ} (hz : 16 ≤ ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖quadraticBoettcherExt c z‖ ∧
      ‖quadraticBoettcherExt c z‖ ≤ 2 * ‖z‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have h4 := norm_quadraticBoettcherExt_div_sub_one_le (by linarith) hc
  have hlt : ‖quadraticBoettcherExt c z / z - 1‖ ≤ 1 / 4 :=
    h4.trans (by rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith)
  have hdiv_ge : (1 / 2 : ℝ) ≤ ‖quadraticBoettcherExt c z / z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (quadraticBoettcherExt c z / z)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hdiv_le : ‖quadraticBoettcherExt c z / z‖ ≤ 2 := by
    have htri := norm_add_le (quadraticBoettcherExt c z / z - 1) 1
    rw [sub_add_cancel, norm_one] at htri; linarith
  rw [norm_div] at hdiv_ge hdiv_le
  exact ⟨(le_div_iff₀ hz_pos).mp hdiv_ge, (div_le_iff₀ hz_pos).mp hdiv_le⟩

/-- Böttcher functional equation
$\varphi^{\mathrm{ext}}_c(q_c(z)) = (\varphi^{\mathrm{ext}}_c(z))^2$ on the exterior escaping
domain. -/
theorem quadraticBoettcherExt_quadraticMap {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) :
    quadraticBoettcherExt c (_root_.Complex.quadraticMap c z) =
      (quadraticBoettcherExt c z) ^ 2 := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hsum := summable_boettcherTerm hz hc
  have hsplit : quadraticBoettcherLogSeries c z =
      boettcherTerm 0 c z + ∑' k : ℕ, boettcherTerm (k + 1) c z := hsum.tsum_eq_zero_add
  have hshift : ∀ k : ℕ, boettcherTerm (k + 1) c z =
      (1 / 2 : ℂ) * boettcherTerm k c (_root_.Complex.quadraticMap c z) := fun k ↦ by
    simp only [boettcherTerm, Function.iterate_succ_apply, pow_succ']
    ring
  have hseries : quadraticBoettcherLogSeries c z =
      (1 / 2 : ℂ) * _root_.Complex.log (1 + c / z ^ 2) +
        (1 / 2 : ℂ) * quadraticBoettcherLogSeries c (_root_.Complex.quadraticMap c z) := by
    rw [hsplit, tsum_congr hshift, tsum_mul_left]
    simp only [boettcherTerm, Function.iterate_zero_apply, zero_add, pow_one]
    rfl
  have htwoS : 2 * quadraticBoettcherLogSeries c z =
      _root_.Complex.log (1 + c / z ^ 2) +
        quadraticBoettcherLogSeries c (_root_.Complex.quadraticMap c z) := by
    rw [hseries]; ring
  have h1c_ne : 1 + c / z ^ 2 ≠ 0 := by
    have hmem := one_add_c_div_sq_iterate_mem_slitPlane hz hc 0
    simp only [Function.iterate_zero_apply, _root_.Complex.mem_slitPlane_iff] at hmem
    intro h0
    rw [h0] at hmem
    simp at hmem
  have hexp_sq : (_root_.Complex.exp (quadraticBoettcherLogSeries c z)) ^ 2 =
      _root_.Complex.exp (2 * quadraticBoettcherLogSeries c z) := by
    rw [sq, ← _root_.Complex.exp_add, two_mul]
  rw [quadraticBoettcherExt, quadraticBoettcherExt, mul_pow, hexp_sq, htwoS,
    _root_.Complex.exp_add, _root_.Complex.exp_log h1c_ne, ← mul_assoc]
  congr 1
  rw [_root_.Complex.quadraticMap_def]
  field_simp [hz_ne]

private lemma quadraticBoettcherExt_iterate {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) (n : ℕ) :
    quadraticBoettcherExt c ((_root_.Complex.quadraticMap c)^[n] z) =
      (quadraticBoettcherExt c z) ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem := iterate_quadraticMap_mem_extDomain hz hc n
    rw [Function.iterate_succ_apply', quadraticBoettcherExt_quadraticMap hmem.1 hmem.2, ih,
      ← pow_mul, pow_succ]

/-- Green norm identity $\lVert \varphi^{\mathrm{ext}}_c(z) \rVert = \exp(G_{Q_c}(z))$
on the exterior escaping domain. -/
theorem norm_quadraticBoettcherExt_eq_exp_dynamicalGreen {c z : ℂ} (hz : 4 < ‖z‖)
    (hc : ‖c‖ < (3 / 2 : ℝ) * ‖z‖) :
    ‖quadraticBoettcherExt c z‖ = Real.exp ((_root_.Complex.quadraticPoly c).dynamicalGreen z) := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have hphi_pos : 0 < ‖quadraticBoettcherExt c z‖ := by
    rw [quadraticBoettcherExt, norm_mul, _root_.Complex.norm_exp]
    exact mul_pos hz_pos (Real.exp_pos _)
  have heq (n : ℕ) : Real.log ‖quadraticBoettcherExt c z‖ =
      (_root_.Complex.quadraticPoly c).greenApprox n z +
        ((2 : ℝ)⁻¹) ^ n *
          (quadraticBoettcherLogSeries c ((_root_.Complex.quadraticMap c)^[n] z)).re := by
    set w := (_root_.Complex.quadraticMap c)^[n] z
    have hmem := iterate_quadraticMap_mem_extDomain hz hc n
    have hw1 : 1 ≤ ‖w‖ := by linarith [hmem.1]
    have hw_pos : 0 < ‖w‖ := by linarith [hmem.1]
    have hnorm_iter : ‖w‖ * Real.exp (quadraticBoettcherLogSeries c w).re =
        ‖quadraticBoettcherExt c z‖ ^ (2 ^ n) := by
      have h := congrArg norm (quadraticBoettcherExt_iterate hz hc n)
      simpa only [quadraticBoettcherExt, norm_mul, _root_.Complex.norm_exp, norm_pow] using h
    have hlog_eq := congrArg Real.log hnorm_iter
    rw [Real.log_mul hw_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, Nat.cast_pow,
      Nat.cast_ofNat] at hlog_eq
    rw [Polynomial.greenApprox_def, _root_.Complex.natDegree_quadraticPoly,
      _root_.Complex.eval_quadraticPoly_eq_quadraticMap]
    push_cast
    change Real.log ‖quadraticBoettcherExt c z‖ =
      ((2 : ℝ)⁻¹) ^ n * Real.log (max 1 ‖w‖) +
        ((2 : ℝ)⁻¹) ^ n * (quadraticBoettcherLogSeries c w).re
    rw [max_eq_right hw1, ← mul_add, hlog_eq, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  have hgreen : Tendsto (fun n : ℕ ↦ (_root_.Complex.quadraticPoly c).greenApprox n z) atTop
      (𝓝 ((_root_.Complex.quadraticPoly c).dynamicalGreen z)) :=
    Polynomial.tendsto_greenApprox (by simp) z
  have hrem : Tendsto
      (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n *
        (quadraticBoettcherLogSeries c ((_root_.Complex.quadraticMap c)^[n] z)).re)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n * (1 / 2 : ℝ)) (fun n ↦ ?_) ?_
    · have hmem := iterate_quadraticMap_mem_extDomain hz hc n
      have hS := norm_quadraticBoettcherLogSeries_le hmem.1 hmem.2
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (_root_.Complex.abs_re_le_norm _).trans <| hS.trans <| by
        rw [div_le_iff₀ (by linarith [hmem.1])]; linarith [hmem.1]
    · simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
          |>.mul_const (1 / 2 : ℝ)
  have hsum_tend : Tendsto (fun _ : ℕ ↦ Real.log ‖quadraticBoettcherExt c z‖) atTop
      (𝓝 ((_root_.Complex.quadraticPoly c).dynamicalGreen z)) := by
    have h := hgreen.add hrem
    rw [add_zero] at h
    exact h.congr fun n ↦ (heq n).symm
  have hlog_eq : Real.log ‖quadraticBoettcherExt c z‖ =
      (_root_.Complex.quadraticPoly c).dynamicalGreen z :=
    tendsto_nhds_unique tendsto_const_nhds hsum_tend
  rw [← hlog_eq, Real.exp_log hphi_pos]

/-- Holomorphicity of $z \mapsto \varphi^{\mathrm{ext}}_c(z)$ on the open escaping slice
$\{z \in \mathbb{C} \mid 4 < \lVert z \rVert \land \lVert c \rVert < (3 / 2) \lVert z \rVert\}$. -/
@[fun_prop]
theorem differentiableOn_quadraticBoettcherExt (c : ℂ) :
    DifferentiableOn ℂ (quadraticBoettcherExt c)
      {z : ℂ | 4 < ‖z‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖z‖} := by
  let W : Set ℂ := {z : ℂ | 4 < ‖z‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖z‖}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_norm))
  have hterm_diff (k : ℕ) : DifferentiableOn ℂ (fun z ↦ boettcherTerm k c z) W := fun z hz ↦ by
    have hiter : DifferentiableAt ℂ (fun w ↦ (_root_.Complex.quadraticMap c)^[k] w) z :=
      ((_root_.Complex.differentiable_quadraticMap c).iterate k).differentiableAt
    have hsq_ne : ((_root_.Complex.quadraticMap c)^[k] z) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (iterate_quadraticMap_ne_zero hz.1 hz.2 k)
    have harg : DifferentiableAt ℂ
        (fun w ↦ 1 + c / ((_root_.Complex.quadraticMap c)^[k] w) ^ 2) z :=
      (differentiableAt_const _).add ((differentiableAt_const _).div (hiter.pow 2) hsq_ne)
    have hlog_at : DifferentiableAt ℂ _root_.Complex.log
        (1 + c / ((_root_.Complex.quadraticMap c)^[k] z) ^ 2) :=
      _root_.Complex.differentiableAt_log (one_add_c_div_sq_iterate_mem_slitPlane hz.1 hz.2 k)
    have hlog : DifferentiableAt ℂ
        (fun w ↦ _root_.Complex.log (1 + c / ((_root_.Complex.quadraticMap c)^[k] w) ^ 2)) z :=
      DifferentiableAt.comp
        (f := fun w ↦ 1 + c / ((_root_.Complex.quadraticMap c)^[k] w) ^ 2) z hlog_at harg
    exact ((differentiableAt_const _).mul hlog).differentiableWithinAt
  have hunif : TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ Finset.range N, boettcherTerm k c z)
      (quadraticBoettcherLogSeries c) atTop W :=
    tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (8 : ℝ)⁻¹ < 1)).mul_left
        (3 / 8 : ℝ))
      fun k z hz ↦ norm_boettcherTerm_le_uniform hz.1 hz.2 k
  have hS_diff : DifferentiableOn ℂ (quadraticBoettcherLogSeries c) W :=
    hunif.differentiableOn
      (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun k _ ↦ hterm_diff k) hW_open
  exact differentiableOn_id.mul hS_diff.cexp

/-- Joint continuity of $(c, z) \mapsto \varphi^{\mathrm{ext}}_c(z)$ on the exterior escaping
domain $\{(c, z) \mid 4 < \lVert z \rVert \land \lVert c \rVert < (3 / 2) \lVert z \rVert\}$. -/
@[fun_prop]
theorem continuousOn_quadraticBoettcherExt_prod :
    ContinuousOn (fun p : ℂ × ℂ ↦ quadraticBoettcherExt p.1 p.2)
      {p : ℂ × ℂ | 4 < ‖p.2‖ ∧ ‖p.1‖ < (3 / 2 : ℝ) * ‖p.2‖} := by
  let W : Set (ℂ × ℂ) := {p : ℂ × ℂ | 4 < ‖p.2‖ ∧ ‖p.1‖ < (3 / 2 : ℝ) * ‖p.2‖}
  have hterm_cont (k : ℕ) : ContinuousOn (fun p : ℂ × ℂ ↦ boettcherTerm k p.1 p.2) W :=
    fun p hp ↦ by
      have hsq_ne : ((_root_.Complex.quadraticMap p.1)^[k] p.2) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (iterate_quadraticMap_ne_zero hp.1 hp.2 k)
      have harg : ContinuousAt
          (fun q : ℂ × ℂ ↦ 1 + q.1 / ((_root_.Complex.quadraticMap q.1)^[k] q.2) ^ 2) p :=
        continuousAt_const.add
          (continuousAt_fst.div
            ((continuous_iterate_quadraticMap_prod k).fun_pow 2).continuousAt hsq_ne)
      have hlog_at : ContinuousAt _root_.Complex.log
          (1 + p.1 / ((_root_.Complex.quadraticMap p.1)^[k] p.2) ^ 2) :=
        (_root_.Complex.differentiableAt_log
          (one_add_c_div_sq_iterate_mem_slitPlane hp.1 hp.2 k)).continuousAt
      have hlog : ContinuousAt
          (fun q : ℂ × ℂ ↦ _root_.Complex.log
            (1 + q.1 / ((_root_.Complex.quadraticMap q.1)^[k] q.2) ^ 2)) p :=
        ContinuousAt.comp
          (f := fun q : ℂ × ℂ ↦ 1 + q.1 / ((_root_.Complex.quadraticMap q.1)^[k] q.2) ^ 2)
          (x := p) hlog_at harg
      exact (continuousAt_const.mul hlog).continuousWithinAt
  have hpart_cont (N : ℕ) :
      ContinuousOn (fun p : ℂ × ℂ ↦ ∑ k ∈ Finset.range N, boettcherTerm k p.1 p.2) W := by
    induction N with
    | zero => simpa only [Finset.range_zero, Finset.sum_empty] using continuousOn_const
    | succ N ih => simpa only [Finset.sum_range_succ] using ih.fun_add (hterm_cont N)
  have hunif : TendstoUniformlyOn
      (fun N (p : ℂ × ℂ) ↦ ∑ k ∈ Finset.range N, boettcherTerm k p.1 p.2)
      (fun p : ℂ × ℂ ↦ quadraticBoettcherLogSeries p.1 p.2) atTop W :=
    tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (8 : ℝ)⁻¹ < 1)).mul_left
        (3 / 8 : ℝ))
      fun k p hp ↦ norm_boettcherTerm_le_uniform hp.1 hp.2 k
  have hS_cont : ContinuousOn (fun p : ℂ × ℂ ↦ quadraticBoettcherLogSeries p.1 p.2) W :=
    hunif.continuousOn (Eventually.of_forall hpart_cont).frequently
  exact continuousOn_snd.mul (_root_.Complex.continuous_exp.comp_continuousOn hS_cont)

/-- Holomorphicity of $c \mapsto \varphi^{\mathrm{ext}}_c(M_{k+1}(c))$ on any open set
$U \subseteq \mathbb{C}$ where $(c, M_{k+1}(c))$ lies in the exterior escaping domain. -/
theorem differentiableOn_quadraticBoettcherExt_mandelbrotPoly {k : ℕ} {U : Set ℂ}
    (hU : IsOpen U)
    (hmem : ∀ c ∈ U, 4 < ‖(_root_.Complex.mandelbrotPoly (k + 1)).eval c‖ ∧
      ‖c‖ < (3 / 2 : ℝ) * ‖(_root_.Complex.mandelbrotPoly (k + 1)).eval c‖) :
    DifferentiableOn ℂ
      (fun c ↦ quadraticBoettcherExt c ((_root_.Complex.mandelbrotPoly (k + 1)).eval c)) U := by
  have hiter_eq (j : ℕ) (c : ℂ) :
      (_root_.Complex.quadraticMap c)^[j] ((_root_.Complex.mandelbrotPoly (k + 1)).eval c) =
        (_root_.Complex.mandelbrotPoly (j + (k + 1))).eval c := by
    rw [_root_.Complex.eval_mandelbrotPoly, ← Function.iterate_add_apply,
      _root_.Complex.eval_mandelbrotPoly]
  have hterm_diff (j : ℕ) : DifferentiableOn ℂ
      (fun c ↦ boettcherTerm j c ((_root_.Complex.mandelbrotPoly (k + 1)).eval c)) U :=
    fun c hc ↦ by
      have hsub := hmem c hc
      have hsq_ne : ((_root_.Complex.mandelbrotPoly (j + (k + 1))).eval c) ^ 2 ≠ 0 := by
        rw [← hiter_eq j c]
        exact pow_ne_zero 2 (iterate_quadraticMap_ne_zero hsub.1 hsub.2 j)
      have hpoly : DifferentiableAt ℂ
          (fun w ↦ (_root_.Complex.mandelbrotPoly (j + (k + 1))).eval w) c :=
        (_root_.Complex.mandelbrotPoly (j + (k + 1))).differentiable.differentiableAt
      have harg : DifferentiableAt ℂ
          (fun w ↦ 1 + w / ((_root_.Complex.mandelbrotPoly (j + (k + 1))).eval w) ^ 2) c :=
        (differentiableAt_const _).add (differentiableAt_id.div (hpoly.pow 2) hsq_ne)
      have hslit : 1 + c / ((_root_.Complex.mandelbrotPoly (j + (k + 1))).eval c) ^ 2 ∈
          _root_.Complex.slitPlane := by
        rw [← hiter_eq j c]
        exact one_add_c_div_sq_iterate_mem_slitPlane hsub.1 hsub.2 j
      have hlog_at : DifferentiableAt ℂ _root_.Complex.log
          (1 + c / ((_root_.Complex.mandelbrotPoly (j + (k + 1))).eval c) ^ 2) :=
        _root_.Complex.differentiableAt_log hslit
      have hlog : DifferentiableAt ℂ
          (fun w ↦ _root_.Complex.log
            (1 + w / ((_root_.Complex.mandelbrotPoly (j + (k + 1))).eval w) ^ 2)) c :=
        DifferentiableAt.comp
          (f := fun w ↦ 1 + w / ((_root_.Complex.mandelbrotPoly (j + (k + 1))).eval w) ^ 2)
          c hlog_at harg
      have hdiff_eq :
          (fun w ↦ boettcherTerm j w ((_root_.Complex.mandelbrotPoly (k + 1)).eval w)) =
          (fun w ↦ (1 / ((2 : ℂ) ^ (j + 1))) * _root_.Complex.log
            (1 + w / ((_root_.Complex.mandelbrotPoly (j + (k + 1))).eval w) ^ 2)) := by
        funext w; simp only [boettcherTerm, hiter_eq]
      rw [hdiff_eq]
      exact ((differentiableAt_const _).mul hlog).differentiableWithinAt
  have hunif : TendstoUniformlyOn
      (fun N c ↦ ∑ j ∈ Finset.range N,
        boettcherTerm j c ((_root_.Complex.mandelbrotPoly (k + 1)).eval c))
      (fun c ↦ quadraticBoettcherLogSeries c ((_root_.Complex.mandelbrotPoly (k + 1)).eval c))
      atTop U :=
    tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (8 : ℝ)⁻¹ < 1)).mul_left
        (3 / 8 : ℝ))
      fun j c hc ↦ norm_boettcherTerm_le_uniform (hmem c hc).1 (hmem c hc).2 j
  have hS_diff : DifferentiableOn ℂ
      (fun c ↦ quadraticBoettcherLogSeries c ((_root_.Complex.mandelbrotPoly (k + 1)).eval c))
      U :=
    hunif.differentiableOn
      (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun j _ ↦ hterm_diff j) hU
  exact (_root_.Complex.mandelbrotPoly (k + 1)).differentiable.differentiableOn.mul hS_diff.cexp

end ExteriorBoettcherMap

/-! ### Uniform Exterior Biholomorphism and Jointly Continuous Inverse -/

section ExteriorBiholomorphism

/-- Explicit uniform Green superlevel threshold $L_0(R)$ ensuring that $\varphi^{\mathrm{ext}}_c$
is a biholomorphism on $\{z \in \mathbb{C} \mid G_{Q_c}(z) > L_0(R)\}$ for all
$\lVert c \rVert \le R$ ($R \ge 2$). -/
@[expose] noncomputable def exteriorBoettcherLevel (R : ℝ) : ℝ :=
  max (Real.log (8 * (R + 2) / min ((2 * (R + 2))⁻¹) (1 / 64)))
    (2 * Real.log (R + 2) + 1)

/-- Inverse of the exterior Böttcher map $\varphi^{\mathrm{ext}}_c$ on the Green superlevel set
$\{z \in \mathbb{C} \mid G_{Q_c}(z) > L_0(R)\}$. -/
@[expose] noncomputable def quadraticBoettcherExtInv (R : ℝ) (c : ℂ) : ℂ → ℂ :=
  Function.invFunOn (quadraticBoettcherExt c)
    {z : ℂ | exteriorBoettcherLevel R < (_root_.Complex.quadraticPoly c).dynamicalGreen z}

private noncomputable def boettcherRecipRadius (R : ℝ) : ℝ :=
  min ((2 * (R + 2))⁻¹) (1 / 64)

private lemma boettcherRecipRadius_pos {R : ℝ} (hR : 2 ≤ R) :
    0 < boettcherRecipRadius R :=
  lt_min (inv_pos.mpr (by linarith)) (by norm_num)

private lemma norm_gt_of_exteriorBoettcherLevel_lt {R : ℝ} (hR : 2 ≤ R) {c z : ℂ}
    (hc : ‖c‖ ≤ R)
    (hz : exteriorBoettcherLevel R < (_root_.Complex.quadraticPoly c).dynamicalGreen z) :
    8 / boettcherRecipRadius R < ‖z‖ := by
  set M : ℝ := R + 2
  set r₁ : ℝ := boettcherRecipRadius R
  have hMpos : 0 < M := by dsimp [M]; linarith
  have hr₁ : 0 < r₁ := boettcherRecipRadius_pos hR
  have hG_sub := abs_quadraticDynamicalGreen_sub_log_max_le hR hc z
  have hL1 : 2 * Real.log M + 1 ≤ exteriorBoettcherLevel R := le_max_right _ _
  have hL2 : Real.log (8 * M / r₁) ≤ exteriorBoettcherLevel R := le_max_left _ _
  have hlog_gt : Real.log M < Real.log (max M ‖z‖) := by
    have hupper := (abs_le.mp hG_sub).2
    linarith
  have hmax_gt : M < max M ‖z‖ :=
    (Real.log_lt_log_iff hMpos (hMpos.trans_le (le_max_left M ‖z‖))).mp hlog_gt
  have hMz : M < ‖z‖ := by
    by_contra hle; push Not at hle
    rw [max_eq_left hle] at hmax_gt
    exact lt_irrefl M hmax_gt
  have hz_pos : 0 < ‖z‖ := hMpos.trans hMz
  have hlog_prod : Real.log (8 * M / r₁) < Real.log (M * ‖z‖) := by
    rw [Real.log_mul hMpos.ne' hz_pos.ne']
    have hupper := (abs_le.mp hG_sub).2
    rw [max_eq_right hMz.le] at hupper
    linarith
  have hprod : 8 * M / r₁ < M * ‖z‖ :=
    (Real.log_lt_log_iff (by positivity) (mul_pos hMpos hz_pos)).mp hlog_prod
  have hprod' : M * (8 / r₁) < M * ‖z‖ := by
    simpa only [show M * (8 / r₁) = 8 * M / r₁ by ring] using hprod
  exact lt_of_mul_lt_mul_left hprod' hMpos.le

/-- Sharp modulus lower bound on the uniform Green superlevel set: if $R \ge 2$,
$\lVert c \rVert \le R$, and $G_{Q_c}(z) > L_0(R)$, then
$\lVert z \rVert > 8 / \min((2(R+2))^{-1}, 1/64) \ge 16(R+2) > 16$. -/
theorem norm_gt_eight_div_of_exteriorBoettcherLevel_lt {R : ℝ} (hR : 2 ≤ R) {c z : ℂ}
    (hc : ‖c‖ ≤ R)
    (hz : exteriorBoettcherLevel R < (_root_.Complex.quadraticPoly c).dynamicalGreen z) :
    8 / min ((2 * (R + 2))⁻¹) (1 / 64) < ‖z‖ ∧
      16 * (R + 2) ≤ 8 / min ((2 * (R + 2))⁻¹) (1 / 64) ∧ 16 < ‖z‖ := by
  have hgt : 8 / min ((2 * (R + 2))⁻¹) (1 / 64) < ‖z‖ :=
    norm_gt_of_exteriorBoettcherLevel_lt hR hc hz
  have hmin_pos : 0 < min ((2 * (R + 2))⁻¹) (1 / 64 : ℝ) := boettcherRecipRadius_pos hR
  have hge : 16 * (R + 2) ≤ 8 / min ((2 * (R + 2))⁻¹) (1 / 64 : ℝ) := by
    rw [le_div_iff₀ hmin_pos]
    have hle : min ((2 * (R + 2))⁻¹) (1 / 64 : ℝ) ≤ (2 * (R + 2))⁻¹ := min_le_left _ _
    calc 16 * (R + 2) * min ((2 * (R + 2))⁻¹) (1 / 64 : ℝ)
        ≤ 16 * (R + 2) * (2 * (R + 2))⁻¹ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 8 := by field_simp [show (R + 2 : ℝ) ≠ 0 by linarith]; ring
  exact ⟨hgt, hge, by linarith⟩

private lemma inv_mem_ball_of_eight_div_lt {R : ℝ} (hR : 2 ≤ R) {z : ℂ}
    (hz : 8 / boettcherRecipRadius R < ‖z‖) :
    z⁻¹ ∈ Metric.ball (0 : ℂ) (boettcherRecipRadius R) := by
  set r₁ := boettcherRecipRadius R
  have hr₁_pos : 0 < r₁ := boettcherRecipRadius_pos hR
  have hz_pos : 0 < ‖z‖ := (div_pos (by norm_num) hr₁_pos).trans hz
  rw [Metric.mem_ball, dist_zero_right, norm_inv, inv_lt_comm₀ hz_pos hr₁_pos]
  have hlt : r₁⁻¹ < 8 / r₁ := by
    rw [inv_eq_one_div]; exact div_lt_div_of_pos_right (by norm_num) hr₁_pos
  exact hlt.trans hz

private lemma superlevel_mem_extDomain {R : ℝ} (hR : 2 ≤ R) {c z : ℂ} (hc : ‖c‖ ≤ R)
    (hz : exteriorBoettcherLevel R < (_root_.Complex.quadraticPoly c).dynamicalGreen z) :
    16 < ‖z‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖z‖ := by
  have h8 : 8 / boettcherRecipRadius R < ‖z‖ :=
    norm_gt_of_exteriorBoettcherLevel_lt hR hc hz
  have hr₁_pos : 0 < boettcherRecipRadius R := boettcherRecipRadius_pos hR
  have hr₁_64 : boettcherRecipRadius R ≤ 1 / 64 := min_le_right _ _
  have hr₁_M : boettcherRecipRadius R ≤ (2 * (R + 2))⁻¹ := min_le_left _ _
  have h512 : (512 : ℝ) ≤ 8 / boettcherRecipRadius R := by
    rw [le_div_iff₀ hr₁_pos]; linarith
  have h16M : 16 * (R + 2) ≤ 8 / boettcherRecipRadius R := by
    rw [le_div_iff₀ hr₁_pos]
    calc 16 * (R + 2) * boettcherRecipRadius R
        ≤ 16 * (R + 2) * (2 * (R + 2))⁻¹ :=
          mul_le_mul_of_nonneg_left hr₁_M (by linarith)
      _ = 8 := by field_simp [show (R + 2 : ℝ) ≠ 0 by linarith]; ring
  exact ⟨by linarith, by linarith⟩

private noncomputable def invBoettcher (c u : ℂ) : ℂ :=
  if u = 0 then 0 else (quadraticBoettcherExt c u⁻¹)⁻¹

private noncomputable def invBoettcherErr (c u : ℂ) : ℂ :=
  invBoettcher c u - u

private lemma invBoettcher_zero (c : ℂ) : invBoettcher c 0 = 0 := by
  simp [invBoettcher]

private lemma invBoettcher_of_ne_zero {c u : ℂ} (hu : u ≠ 0) :
    invBoettcher c u = (quadraticBoettcherExt c u⁻¹)⁻¹ := by
  simp [invBoettcher, hu]

private lemma invBoettcherErr_zero (c : ℂ) : invBoettcherErr c 0 = 0 := by
  simp [invBoettcherErr, invBoettcher_zero]

private lemma inv_mem_extDomain_of_mem_ball_two_mul {R : ℝ} (hR : 2 ≤ R) {c u : ℂ}
    (hc : ‖c‖ ≤ R) (hu_ne : u ≠ 0) (hu : u ∈ Metric.ball (0 : ℂ) (2 * boettcherRecipRadius R)) :
    4 < ‖u⁻¹‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖u⁻¹‖ := by
  have hr₁_pos : 0 < boettcherRecipRadius R := boettcherRecipRadius_pos hR
  have hr₁_64 : boettcherRecipRadius R ≤ 1 / 64 := min_le_right _ _
  have hr₁_M : boettcherRecipRadius R ≤ (2 * (R + 2))⁻¹ := min_le_left _ _
  have hu_lt : ‖u‖ < 2 * boettcherRecipRadius R := by simpa [Metric.mem_ball] using hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  rw [norm_inv]
  have h32 : (32 : ℝ) < ‖u‖⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hu_pos]; linarith
  have hM_lt : R + 2 < ‖u‖⁻¹ := by
    rw [lt_inv_comm₀ (by linarith) hu_pos]
    have h2r : 2 * boettcherRecipRadius R ≤ (R + 2)⁻¹ := by
      calc 2 * boettcherRecipRadius R ≤ 2 * (2 * (R + 2))⁻¹ := by linarith
        _ = (R + 2)⁻¹ := by field_simp [show (R + 2 : ℝ) ≠ 0 by linarith]
    exact hu_lt.trans_le h2r
  exact ⟨by linarith, by linarith⟩

private lemma norm_invBoettcherErr_le {R : ℝ} (hR : 2 ≤ R) {c u : ℂ} (hc : ‖c‖ ≤ R)
    (hu : u ∈ Metric.ball (0 : ℂ) (2 * boettcherRecipRadius R)) :
    ‖invBoettcherErr c u‖ ≤ 4 * ‖u‖ ^ 2 := by
  by_cases hu0 : u = 0
  · subst hu0; simp [invBoettcherErr_zero]
  · have hdom := inv_mem_extDomain_of_mem_ball_two_mul hR hc hu0 hu
    have hr₁_64 : boettcherRecipRadius R ≤ 1 / 64 := min_le_right _ _
    have hu_lt : ‖u‖ < 2 * boettcherRecipRadius R := by simpa [Metric.mem_ball] using hu
    have hinv_eq : invBoettcher c u =
        u * _root_.Complex.exp (-quadraticBoettcherLogSeries c u⁻¹) := by
      rw [invBoettcher_of_ne_zero hu0, quadraticBoettcherExt, mul_inv, inv_inv,
        _root_.Complex.exp_neg, mul_comm]
    have herr_eq : invBoettcherErr c u =
        u * (_root_.Complex.exp (-quadraticBoettcherLogSeries c u⁻¹) - 1) := by
      rw [invBoettcherErr, hinv_eq]; ring
    have hS : ‖-quadraticBoettcherLogSeries c u⁻¹‖ ≤ 2 * ‖u‖ := by
      rw [norm_neg]
      have h := norm_quadraticBoettcherLogSeries_le hdom.1 hdom.2
      rwa [norm_inv, div_inv_eq_mul] at h
    have hS1 : ‖-quadraticBoettcherLogSeries c u⁻¹‖ ≤ 1 := by linarith
    rw [herr_eq, norm_mul]
    calc ‖u‖ * ‖_root_.Complex.exp (-quadraticBoettcherLogSeries c u⁻¹) - 1‖
        ≤ ‖u‖ * (2 * ‖-quadraticBoettcherLogSeries c u⁻¹‖) :=
          mul_le_mul_of_nonneg_left (_root_.Complex.norm_exp_sub_one_le hS1) (norm_nonneg u)
      _ ≤ ‖u‖ * (2 * (2 * ‖u‖)) := by nlinarith [norm_nonneg u]
      _ = 4 * ‖u‖ ^ 2 := by ring

private lemma differentiableOn_invBoettcherErr {R : ℝ} (hR : 2 ≤ R) {c : ℂ} (hc : ‖c‖ ≤ R) :
    DifferentiableOn ℂ (invBoettcherErr c) (Metric.ball (0 : ℂ) (2 * boettcherRecipRadius R)) := by
  set r₁ := boettcherRecipRadius R
  have hr₁_pos : 0 < r₁ := boettcherRecipRadius_pos hR
  have hball_nhds : Metric.ball (0 : ℂ) (2 * r₁) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  rw [← _root_.Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball_nhds]
  constructor
  · have hW_open : IsOpen {z : ℂ | 4 < ‖z‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖z‖} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_norm))
    have hdiff_raw : DifferentiableOn ℂ
        (fun u : ℂ ↦ (quadraticBoettcherExt c u⁻¹)⁻¹ - u)
        (Metric.ball (0 : ℂ) (2 * r₁) \ {0}) := fun u hu ↦ by
      have hu_ne : u ≠ 0 := hu.2
      have hdom := inv_mem_extDomain_of_mem_ball_two_mul hR hc hu_ne hu.1
      have hphi_at : DifferentiableAt ℂ (quadraticBoettcherExt c) u⁻¹ :=
        (differentiableOn_quadraticBoettcherExt c).differentiableAt (hW_open.mem_nhds hdom)
      have hphi_ne : quadraticBoettcherExt c u⁻¹ ≠ 0 := by
        refine norm_ne_zero_iff.mp ?_
        rw [norm_quadraticBoettcherExt_eq_exp_dynamicalGreen hdom.1 hdom.2]
        exact (Real.exp_pos _).ne'
      exact (((hphi_at.comp u (differentiableAt_inv hu_ne)).inv hphi_ne).sub
        differentiableAt_id).differentiableWithinAt
    refine hdiff_raw.congr fun u hu ↦ ?_
    rw [invBoettcherErr, invBoettcher_of_ne_zero hu.2]
  · rw [ContinuousAt, invBoettcherErr_zero]
    have hquad : Tendsto (fun u : ℂ ↦ 4 * ‖u‖ ^ 2) (𝓝 (0 : ℂ)) (𝓝 0) := by
      have h := ((continuous_norm.fun_pow 2).const_mul (4 : ℝ)).continuousAt (x := (0 : ℂ))
      simpa only [ContinuousAt, norm_zero, zero_pow two_ne_zero, mul_zero] using h
    refine squeeze_zero_norm' ?_ hquad
    filter_upwards [hball_nhds] with u hu
    exact norm_invBoettcherErr_le hR hc hu

private lemma invBoettcherErr_lipschitz_half {R : ℝ} (hR : 2 ≤ R) {c : ℂ} (hc : ‖c‖ ≤ R)
    {u₁ u₂ : ℂ} (hu₁ : u₁ ∈ Metric.ball (0 : ℂ) (boettcherRecipRadius R))
    (hu₂ : u₂ ∈ Metric.ball (0 : ℂ) (boettcherRecipRadius R)) :
    ‖invBoettcherErr c u₁ - invBoettcherErr c u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
  set r₁ := boettcherRecipRadius R
  have hr₁_pos : 0 < r₁ := boettcherRecipRadius_pos hR
  have hr₁_64 : r₁ ≤ 1 / 64 := min_le_right _ _
  have hdiff2 := differentiableOn_invBoettcherErr hR hc
  have hsub_ball (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) r₁) :
      Metric.ball u r₁ ⊆ Metric.ball (0 : ℂ) (2 * r₁) := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri := norm_add_le (y - u) u
    rw [sub_add_cancel] at htri
    linarith
  have hdiffAt : ∀ u ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℂ (invBoettcherErr c) u :=
    fun u hu ↦ hdiff2.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hsub_ball u hu (Metric.mem_ball_self hr₁_pos)))
  have hfderiv : ∀ u ∈ Metric.ball (0 : ℂ) r₁, ‖fderiv ℂ (invBoettcherErr c) u‖ ≤ 1 / 2 :=
    fun u hu ↦ by
      have hbound : ∀ y ∈ Metric.ball u r₁, ‖invBoettcherErr c y‖ ≤ 16 * r₁ ^ 2 := fun y hy ↦ by
        have hy2 := hsub_ball u hu hy
        have hy_norm : ‖y‖ < 2 * r₁ := by simpa [Metric.mem_ball] using hy2
        refine (norm_invBoettcherErr_le hR hc hy2).trans ?_
        nlinarith [norm_nonneg y]
      have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
        (hdiff2.mono (hsub_ball u hu)) hr₁_pos hbound
      have halg : 2 * (16 * r₁ ^ 2) / r₁ = 32 * r₁ := by field_simp [hr₁_pos.ne']; ring
      rw [halg] at hcauchy
      linarith
  simpa only [norm_sub_rev] using
    Convex.norm_image_sub_le_of_norm_fderiv_le hdiffAt hfderiv (convex_ball (0 : ℂ) r₁) hu₁ hu₂

private lemma half_norm_sub_le_invBoettcher {R : ℝ} (hR : 2 ≤ R) {c : ℂ} (hc : ‖c‖ ≤ R)
    {u₁ u₂ : ℂ} (hu₁ : u₁ ∈ Metric.ball (0 : ℂ) (boettcherRecipRadius R))
    (hu₂ : u₂ ∈ Metric.ball (0 : ℂ) (boettcherRecipRadius R)) :
    (1 / 2 : ℝ) * ‖u₁ - u₂‖ ≤ ‖invBoettcher c u₁ - invBoettcher c u₂‖ := by
  have hlip := invBoettcherErr_lipschitz_half hR hc hu₁ hu₂
  have hid : u₁ - u₂ =
      (invBoettcher c u₁ - invBoettcher c u₂) - (invBoettcherErr c u₁ - invBoettcherErr c u₂) := by
    simp only [invBoettcherErr]; ring
  have htri : ‖u₁ - u₂‖ ≤
      ‖invBoettcher c u₁ - invBoettcher c u₂‖ + ‖invBoettcherErr c u₁ - invBoettcherErr c u₂‖ := by
    rw [hid]; exact norm_sub_le _ _
  linarith

/-- Uniform exterior biholomorphism theorem: for every $R \ge 2$ and $\lVert c \rVert \le R$,
the explicit exterior Böttcher map $\varphi^{\mathrm{ext}}_c$ maps the Green superlevel set
$\{z \mid G_{Q_c}(z) > L_0(R)\}$ bijectively onto $\{w \mid \lVert w \rVert > \exp(L_0(R))\}$,
with complex differentiable inverse $\psi^{\mathrm{ext}}_c$ satisfying
$\lVert \psi^{\mathrm{ext}}_c(w) / w - 1 \rVert \le 4 / \lVert w \rVert$. -/
theorem bijOn_quadraticBoettcherExt_superlevel {R : ℝ} (hR : 2 ≤ R) {c : ℂ} (hc : ‖c‖ ≤ R) :
    (∀ z, exteriorBoettcherLevel R < (_root_.Complex.quadraticPoly c).dynamicalGreen z →
      16 < ‖z‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖z‖) ∧
    Set.BijOn (quadraticBoettcherExt c)
      {z : ℂ | exteriorBoettcherLevel R < (_root_.Complex.quadraticPoly c).dynamicalGreen z}
      {w : ℂ | Real.exp (exteriorBoettcherLevel R) < ‖w‖} ∧
    Set.LeftInvOn (quadraticBoettcherExtInv R c) (quadraticBoettcherExt c)
      {z : ℂ | exteriorBoettcherLevel R < (_root_.Complex.quadraticPoly c).dynamicalGreen z} ∧
    Set.RightInvOn (quadraticBoettcherExtInv R c) (quadraticBoettcherExt c)
      {w : ℂ | Real.exp (exteriorBoettcherLevel R) < ‖w‖} ∧
    DifferentiableOn ℂ (quadraticBoettcherExtInv R c)
      {w : ℂ | Real.exp (exteriorBoettcherLevel R) < ‖w‖} ∧
    ∀ w, Real.exp (exteriorBoettcherLevel R) < ‖w‖ →
      ‖quadraticBoettcherExtInv R c w / w - 1‖ ≤ 4 / ‖w‖ := by
  set L₀ := exteriorBoettcherLevel R
  set r₁ := boettcherRecipRadius R
  set U := {z : ℂ | L₀ < (_root_.Complex.quadraticPoly c).dynamicalGreen z}
  set A := {w : ℂ | Real.exp L₀ < ‖w‖}
  have hr₁_pos : 0 < r₁ := boettcherRecipRadius_pos hR
  have hsuper : ∀ z ∈ U, 16 < ‖z‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖z‖ := fun z hz ↦
    superlevel_mem_extDomain hR hc hz
  have hmaps : Set.MapsTo (quadraticBoettcherExt c) U A := fun z hz ↦ by
    have hdom := hsuper z hz
    change Real.exp L₀ < ‖quadraticBoettcherExt c z‖
    rw [norm_quadraticBoettcherExt_eq_exp_dynamicalGreen (by linarith [hdom.1]) hdom.2]
    exact Real.exp_lt_exp.mpr hz
  have hinj : Set.InjOn (quadraticBoettcherExt c) U := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith [(hsuper z₁ hz₁).1])
    have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith [(hsuper z₂ hz₂).1])
    have hu₁ := inv_mem_ball_of_eight_div_lt hR (norm_gt_of_exteriorBoettcherLevel_lt hR hc hz₁)
    have hu₂ := inv_mem_ball_of_eight_div_lt hR (norm_gt_of_exteriorBoettcherLevel_lt hR hc hz₂)
    have hinv_eq : invBoettcher c z₁⁻¹ = invBoettcher c z₂⁻¹ := by
      rw [invBoettcher_of_ne_zero (inv_ne_zero hz₁_ne),
        invBoettcher_of_ne_zero (inv_ne_zero hz₂_ne), inv_inv, inv_inv, heq]
    have hle := half_norm_sub_le_invBoettcher hR hc hu₁ hu₂
    rw [hinv_eq, sub_self, norm_zero] at hle
    have hnorm0 : ‖z₁⁻¹ - z₂⁻¹‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact inv_injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm0))
  have hsurj : Set.SurjOn (quadraticBoettcherExt c) U A := fun w hw ↦ by
    have hw_pos : 0 < ‖w‖ := (Real.exp_pos L₀).trans hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
    set v : ℂ := w⁻¹
    have hv_ne : v ≠ 0 := inv_ne_zero hw_ne
    have hv_lt : ‖v‖ < r₁ / 4 := by
      have hexp_ge : 8 * (R + 2) / r₁ ≤ Real.exp L₀ := by
        have h1 := Real.exp_le_exp.mpr (le_max_left (Real.log (8 * (R + 2) / r₁))
          (2 * Real.log (R + 2) + 1))
        rwa [Real.exp_log (by positivity)] at h1
      have hw_gt : 8 * (R + 2) / r₁ < ‖w‖ := hexp_ge.trans_lt hw
      have h4_lt : 4 / r₁ < ‖w‖ := by
        refine lt_of_le_of_lt ?_ hw_gt
        exact div_le_div_of_nonneg_right (by linarith) hr₁_pos.le
      rw [norm_inv, lt_div_iff₀ (by norm_num), inv_mul_eq_div, div_lt_iff₀ hw_pos]
      have hmul := (div_lt_iff₀ hr₁_pos).mp h4_lt
      linarith
    set K : Set ℂ := Metric.closedBall (0 : ℂ) (r₁ / 2)
    have hK_sub : K ⊆ Metric.ball (0 : ℂ) r₁ :=
      Metric.closedBall_subset_ball (by linarith)
    let T : ℂ → ℂ := fun u ↦ v - invBoettcherErr c u
    have hT_maps : Set.MapsTo T K K := fun u hu ↦ by
      have hu_norm : ‖u‖ ≤ r₁ / 2 := by simpa [K, Metric.mem_closedBall] using hu
      have herr_le : ‖invBoettcherErr c u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := by
        have h := invBoettcherErr_lipschitz_half hR hc (hK_sub hu) (Metric.mem_ball_self hr₁_pos)
        simpa only [invBoettcherErr_zero, sub_zero] using h
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_sub_le v (invBoettcherErr c u)).trans (by linarith)
    have hcontract : ContractingWith (1 / 2 : NNReal) (hT_maps.restrict T K K) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simp only [Subtype.dist_eq, dist_eq_norm, MapsTo.val_restrict_apply]
      have hsub : T x.val - T y.val = invBoettcherErr c y.val - invBoettcherErr c x.val := by
        dsimp [T]; ring
      rw [hsub]
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, norm_sub_rev] using
        invBoettcherErr_lipschitz_half hR hc (hK_sub y.property) (hK_sub x.property)
    obtain ⟨u, huK, hfix, -, -⟩ := hcontract.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hT_maps
      (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ r₁ / 2)) (edist_ne_top 0 (T 0))
    have hhu : invBoettcher c u = v := by
      have hEq : v - invBoettcherErr c u = u := hfix
      dsimp only [invBoettcherErr] at hEq
      linear_combination -hEq
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, invBoettcher_zero] at hhu
      exact hv_ne hhu.symm
    set z : ℂ := u⁻¹
    have hz_phi : quadraticBoettcherExt c z = w := by
      have h1 : (quadraticBoettcherExt c z)⁻¹ = w⁻¹ := by
        simpa only [invBoettcher_of_ne_zero hu_ne, z, v] using hhu
      exact inv_injective h1
    have hdom_z : 4 < ‖z‖ ∧ ‖c‖ < (3 / 2 : ℝ) * ‖z‖ := by
      have hu_ball : u ∈ Metric.ball (0 : ℂ) (2 * r₁) :=
        Metric.closedBall_subset_ball (by linarith) huK
      exact inv_mem_extDomain_of_mem_ball_two_mul hR hc hu_ne hu_ball
    have hzU : z ∈ U := by
      change L₀ < (_root_.Complex.quadraticPoly c).dynamicalGreen z
      rw [← Real.exp_lt_exp, ← norm_quadraticBoettcherExt_eq_exp_dynamicalGreen hdom_z.1 hdom_z.2,
        hz_phi]
      exact hw
    exact ⟨z, hzU, hz_phi⟩
  have hbij : Set.BijOn (quadraticBoettcherExt c) U A := ⟨hmaps, hinj, hsurj⟩
  have hleft : Set.LeftInvOn (quadraticBoettcherExtInv R c) (quadraticBoettcherExt c) U :=
    hinj.leftInvOn_invFunOn
  have hright : Set.RightInvOn (quadraticBoettcherExtInv R c) (quadraticBoettcherExt c) A :=
    hsurj.rightInvOn_invFunOn
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Polynomial.continuous_dynamicalGreen (by simp))
  have hphi_diff : DifferentiableOn ℂ (quadraticBoettcherExt c) U :=
    (differentiableOn_quadraticBoettcherExt c).mono fun z hz ↦
      ⟨by linarith [(hsuper z hz).1], (hsuper z hz).2⟩
  have hinv_diff : DifferentiableOn ℂ (quadraticBoettcherExtInv R c) A := by
    rw [← hbij.image_eq]
    exact hphi_diff.invFunOn hU_open hinj
  have hasymp : ∀ w ∈ A, ‖quadraticBoettcherExtInv R c w / w - 1‖ ≤ 4 / ‖w‖ := fun w hw ↦ by
    set z := quadraticBoettcherExtInv R c w
    have hzU : z ∈ U := hsurj.mapsTo_invFunOn hw
    have hdom := hsuper z hzU
    have hzw : quadraticBoettcherExt c z = w := hright hw
    have hw_pos : 0 < ‖w‖ := (Real.exp_pos L₀).trans hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
    have hz_pos : 0 < ‖z‖ := by linarith [hdom.1]
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
    have hsub4 : ‖w - z‖ ≤ 4 := by
      have h1 := norm_quadraticBoettcherExt_div_sub_one_le (by linarith [hdom.1]) hdom.2
      rw [hzw, div_sub_one hz_ne, norm_div] at h1
      exact (div_le_div_iff_of_pos_right hz_pos).mp h1
    rw [div_sub_one hw_ne, norm_div, norm_sub_rev]
    exact div_le_div_of_nonneg_right hsub4 hw_pos.le
  exact ⟨hsuper, hbij, hleft, hright, hinv_diff, hasymp⟩

/-- Joint continuity of the exterior Böttcher inverse $(c, w) \mapsto \psi^{\mathrm{ext}}_c(w)$
on $B(0, R) \times \{w \in \mathbb{C} \mid \lVert w \rVert > \exp(L_0(R))\}$ for every $R \ge 2$. -/
@[fun_prop]
theorem continuousOn_quadraticBoettcherExtInv_prod {R : ℝ} (hR : 2 ≤ R) :
    ContinuousOn (fun p : ℂ × ℂ ↦ quadraticBoettcherExtInv R p.1 p.2)
      (Metric.ball (0 : ℂ) R ×ˢ {w : ℂ | Real.exp (exteriorBoettcherLevel R) < ‖w‖}) := by
  set L₀ := exteriorBoettcherLevel R
  set A : Set ℂ := {w : ℂ | Real.exp L₀ < ‖w‖}
  set S : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) R ×ˢ A
  intro p₀ hp₀
  rcases p₀ with ⟨c₀, w₀⟩
  have hc₀ : ‖c₀‖ ≤ R := (mem_ball_zero_iff.mp hp₀.1).le
  have hw₀ : Real.exp L₀ < ‖w₀‖ := hp₀.2
  have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp ((Real.exp_pos L₀).trans hw₀).ne'
  obtain ⟨hsuper₀, hbij₀, -, hright₀, -, -⟩ := bijOn_quadraticBoettcherExt_superlevel hR hc₀
  set z₀ : ℂ := quadraticBoettcherExtInv R c₀ w₀
  have hz₀U : L₀ < (_root_.Complex.quadraticPoly c₀).dynamicalGreen z₀ :=
    hbij₀.surjOn.mapsTo_invFunOn hw₀
  have hdom₀ : 16 < ‖z₀‖ ∧ ‖c₀‖ < (3 / 2 : ℝ) * ‖z₀‖ := hsuper₀ z₀ hz₀U
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith [hdom₀.1])
  have hphi₀ : quadraticBoettcherExt c₀ z₀ = w₀ := hright₀ hw₀
  set u₀ : ℂ := z₀⁻¹
  have hu₀_ne : u₀ ≠ 0 := inv_ne_zero hz₀_ne
  have hu₀_ball := inv_mem_ball_of_eight_div_lt hR
    (norm_gt_of_exteriorBoettcherLevel_lt hR hc₀ hz₀U)
  have hh₀ : invBoettcher c₀ u₀ = w₀⁻¹ := by
    rw [invBoettcher_of_ne_zero hu₀_ne, show u₀⁻¹ = z₀ from inv_inv z₀, hphi₀]
  have hW_open : IsOpen {q : ℂ × ℂ | 4 < ‖q.2‖ ∧ ‖q.1‖ < (3 / 2 : ℝ) * ‖q.2‖} :=
    (isOpen_lt continuous_const continuous_snd.norm).inter
      (isOpen_lt continuous_fst.norm (continuous_const.mul continuous_snd.norm))
  have hphi_contAt : ContinuousAt
      (fun p : ℂ × ℂ ↦ quadraticBoettcherExt p.1 z₀) (c₀, w₀) := by
    have h1 : ContinuousAt (fun q : ℂ × ℂ ↦ quadraticBoettcherExt q.1 q.2) (c₀, z₀) :=
      continuousOn_quadraticBoettcherExt_prod.continuousAt
        (hW_open.mem_nhds ⟨by linarith [hdom₀.1], hdom₀.2⟩)
    exact ContinuousAt.comp (f := fun p : ℂ × ℂ ↦ (p.1, z₀)) (x := (c₀, w₀)) h1
      (continuous_fst.prodMk continuous_const).continuousAt
  have hh_contAt : ContinuousAt (fun p : ℂ × ℂ ↦ invBoettcher p.1 u₀) (c₀, w₀) := by
    have heq : (fun p : ℂ × ℂ ↦ invBoettcher p.1 u₀) =
        (fun p : ℂ × ℂ ↦ (quadraticBoettcherExt p.1 z₀)⁻¹) := by
      funext p; rw [invBoettcher_of_ne_zero hu₀_ne, show u₀⁻¹ = z₀ from inv_inv z₀]
    rw [heq]
    exact hphi_contAt.inv₀ (by simpa only [hphi₀] using hw₀_ne)
  have hbound : ∀ p ∈ S,
      ‖(quadraticBoettcherExtInv R p.1 p.2)⁻¹ - u₀‖ ≤
        2 * (‖p.2⁻¹ - w₀⁻¹‖ + ‖invBoettcher c₀ u₀ - invBoettcher p.1 u₀‖) := by
    rintro ⟨c, w⟩ ⟨hc_ball, hwA⟩
    have hc : ‖c‖ ≤ R := (mem_ball_zero_iff.mp hc_ball).le
    obtain ⟨hsuper, hbij, -, hright, -, -⟩ := bijOn_quadraticBoettcherExt_superlevel hR hc
    set z := quadraticBoettcherExtInv R c w
    have hzU : L₀ < (_root_.Complex.quadraticPoly c).dynamicalGreen z :=
      hbij.surjOn.mapsTo_invFunOn hwA
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [(hsuper z hzU).1])
    have hu_ball := inv_mem_ball_of_eight_div_lt hR
      (norm_gt_of_exteriorBoettcherLevel_lt hR hc hzU)
    have hhu : invBoettcher c z⁻¹ = w⁻¹ := by
      rw [invBoettcher_of_ne_zero (inv_ne_zero hz_ne), inv_inv]
      exact congrArg Inv.inv (hright hwA)
    have hexp := half_norm_sub_le_invBoettcher hR hc hu_ball hu₀_ball
    have htri : ‖invBoettcher c z⁻¹ - invBoettcher c u₀‖ ≤
        ‖w⁻¹ - w₀⁻¹‖ + ‖invBoettcher c₀ u₀ - invBoettcher c u₀‖ := by
      have hid : invBoettcher c z⁻¹ - invBoettcher c u₀ =
          (w⁻¹ - w₀⁻¹) + (invBoettcher c₀ u₀ - invBoettcher c u₀) := by
        rw [hhu, hh₀]; ring
      rw [hid]
      exact norm_add_le _ _
    linarith
  have hrhs_tend : Tendsto
      (fun p : ℂ × ℂ ↦ 2 * (‖p.2⁻¹ - w₀⁻¹‖ + ‖invBoettcher c₀ u₀ - invBoettcher p.1 u₀‖))
      (𝓝[S] (c₀, w₀)) (𝓝 0) := by
    have hv_tend : Tendsto (fun p : ℂ × ℂ ↦ ‖p.2⁻¹ - w₀⁻¹‖) (𝓝[S] (c₀, w₀)) (𝓝 0) := by
      have h1 : Tendsto (fun p : ℂ × ℂ ↦ p.2⁻¹) (𝓝 (c₀, w₀)) (𝓝 w₀⁻¹) :=
        (continuousAt_inv₀ hw₀_ne).comp continuousAt_snd
      have h2 : Tendsto (fun p : ℂ × ℂ ↦ ‖p.2⁻¹ - w₀⁻¹‖) (𝓝[S] (c₀, w₀)) (𝓝 ‖w₀⁻¹ - w₀⁻¹‖) :=
        ((h1.sub tendsto_const_nhds).norm).mono_left nhdsWithin_le_nhds
      simpa only [sub_self, norm_zero] using h2
    have hhc_tend : Tendsto (fun p : ℂ × ℂ ↦ ‖invBoettcher c₀ u₀ - invBoettcher p.1 u₀‖)
        (𝓝[S] (c₀, w₀)) (𝓝 0) := by
      have h2 : Tendsto (fun p : ℂ × ℂ ↦ ‖invBoettcher c₀ u₀ - invBoettcher p.1 u₀‖)
          (𝓝[S] (c₀, w₀)) (𝓝 ‖invBoettcher c₀ u₀ - invBoettcher c₀ u₀‖) :=
        ((tendsto_const_nhds.sub hh_contAt.tendsto).norm).mono_left nhdsWithin_le_nhds
      simpa only [sub_self, norm_zero] using h2
    simpa only [add_zero, mul_zero] using (hv_tend.add hhc_tend).const_mul (2 : ℝ)
  have hu_tend : Tendsto (fun p : ℂ × ℂ ↦ (quadraticBoettcherExtInv R p.1 p.2)⁻¹)
      (𝓝[S] (c₀, w₀)) (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall hbound) hrhs_tend
  have hinv_tend := (continuousAt_inv₀ hu₀_ne).tendsto.comp hu_tend
  simpa only [ContinuousWithinAt, Function.comp_def, u₀, inv_inv] using hinv_tend

end ExteriorBiholomorphism

end PaperLib.Dynamics.Complex
