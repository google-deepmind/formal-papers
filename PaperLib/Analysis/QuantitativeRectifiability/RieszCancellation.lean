module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszT1

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tent Averaging and Riesz Cancellation Operator on ADR Sets

This module develops the tent-averaging and cancellation decomposition of the coordinate Riesz
derivative square function on any $(n, C)$-Ahlfors–David regular (ADR) subset
$E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$):

1. **Tent kernel and averaging operator**: Lipschitz cutoff
   $\varphi(x, y) = \max(0, 2 - \lVert x - y \rVert / (4 \, \mathrm{dist}(x, E)))$, total weight
   $W(x) = \int_E \varphi(x, y) \, d\mathcal{H}^n(y)$, and tent average $A_x f$.
2. **Coordinate Riesz operator $\Theta_{j,k}$ and cancellation operator $R_{j,k}$**:
   $\sigma$-finiteness of $\mathcal{H}^n \llcorner_E$, integrability, uniform size and
   $\Theta_{j,k}(1)$ bounds, exact cancellation
   $\int_E K_{\mathrm{can}}(x, y) \, d\mathcal{H}^n(y) = 0$ on $\mathrm{nearSet}\; E$, and
   continuity on $E^c$ and $\mathrm{nearSet}\; E$.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Section 1: Sigma-Finiteness, Tent Averaging, and Cancellation Definitions -/

section Definitions

/-- Every $(n, C)$-ADR subset $E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$) has a $\sigma$-finite
restricted $n$-dimensional Hausdorff measure $\mathcal{H}^n \llcorner_E$. -/
theorem IsADRegularSetWith.sigmaFinite_restrict {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E) (hn : 1 ≤ n) :
    SigmaFinite (μH[n].restrict E) := by
  refine ⟨⟨{
    set := fun k ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ((k : ℝ) + 1)
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun k ↦ by
      rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      exact (hE.upper_bound_all hn 0 (by positivity)).trans_lt ENNReal.ofReal_lt_top
    spanning := by
      ext x
      simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
      exact ⟨Nat.floor ‖x‖, Nat.lt_floor_add_one ‖x‖⟩
  }⟩⟩

/-- Lipschitz tent cutoff kernel
$\varphi(x, y) = \max(0, 2 - \lVert x - y \rVert / (4 \, \mathrm{dist}(x, E)))$. -/
noncomputable def rTentKer {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin m)))
    (x y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  max 0 (2 - ‖x - y‖ / (4 * Metric.infDist x E))

/-- Total tent weight $W(x) = \int_E \varphi(x, y) \, d\mathcal{H}^n(y)$. -/
noncomputable def tentWeight (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ y in E, rTentKer E x y ∂μH[n]

/-- Tent averaging operator $A_x f = W(x)^{-1} \int_E \varphi(x, y) f(y) \, d\mathcal{H}^n(y)$. -/
noncomputable def rTentAvg (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (tentWeight n E x)⁻¹ * ∫ y in E, rTentKer E x y * f y ∂μH[n]

/-- Normalized coordinate Riesz derivative operator
$\Theta_{j,k} f(x) = \mathrm{dist}(x, E) \int_E \partial_k K_{n, j}(x - y) f(y)
\, d\mathcal{H}^n(y)$. -/
noncomputable def rieszTheta (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Metric.infDist x E * ∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n]

/-- Constant-input evaluation $\Theta_{j,k}(1)(x)$. -/
noncomputable def rieszThetaOne (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  rieszTheta n j k E (fun _ ↦ 1) x

/-- Cancellation kernel
$K_{\mathrm{can}}(x, y) = \mathrm{dist}(x, E) \partial_k K_{n, j}(x - y) -
\Theta_{j,k}(1)(x) W(x)^{-1} \varphi(x, y)$. -/
noncomputable def rieszCancelKernel (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Metric.infDist x E * rieszDerivKernel n j k (x - y) -
    rieszThetaOne n j k E x * (tentWeight n E x)⁻¹ * rTentKer E x y

/-- Cancellation operator $R_{j,k} f(x) = \Theta_{j,k} f(x) - \Theta_{j,k}(1)(x) A_x f$. -/
noncomputable def rieszCancelOp (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  rieszTheta n j k E f x - rieszThetaOne n j k E x * rTentAvg n E f x

/-- Definitional expansion of `rTentAvg`. -/
theorem tentAvg_def (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rTentAvg n E f x = (tentWeight n E x)⁻¹ * ∫ y in E, rTentKer E x y * f y ∂μH[n] := rfl

/-- Definitional expansion of `rieszTheta`. -/
theorem rieszTheta_def (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszTheta n j k E f x =
      Metric.infDist x E * ∫ y in E, rieszDerivKernel n j k (x - y) * f y ∂μH[n] := rfl

/-- Definitional expansion of `rieszCancelKernel`. -/
theorem rieszCancelKernel_def (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszCancelKernel n j k E x y =
      Metric.infDist x E * rieszDerivKernel n j k (x - y) -
        rieszThetaOne n j k E x * (tentWeight n E x)⁻¹ * rTentKer E x y := rfl

/-- Definitional expansion of `rieszCancelOp`. -/
theorem rieszCancelOp_def (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszCancelOp n j k E f x =
      rieszTheta n j k E f x - rieszThetaOne n j k E x * rTentAvg n E f x := rfl

@[simp]
theorem rTentKer_nonneg {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin m)))
    (x y : EuclideanSpace ℝ (Fin m)) : 0 ≤ rTentKer E x y :=
  le_max_left _ _

@[simp]
theorem rieszThetaOne_eq (n : ℕ) (j k : Fin (n + 1))
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszThetaOne n j k E x =
      Metric.infDist x E * ∫ y in E, rieszDerivKernel n j k (x - y) ∂μH[n] := by
  simp [rieszThetaOne, rieszTheta]

theorem rTentKer_le_two {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin m)))
    (x y : EuclideanSpace ℝ (Fin m)) : rTentKer E x y ≤ 2 := by
  unfold rTentKer
  refine max_le (by norm_num) ?_
  have hnn : 0 ≤ ‖x - y‖ / (4 * Metric.infDist x E) :=
    div_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) Metric.infDist_nonneg)
  linarith

theorem tentKernel_eq_zero_of_le {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x y : EuclideanSpace ℝ (Fin m)} (ht : 0 < Metric.infDist x E)
    (hxy : 8 * Metric.infDist x E ≤ ‖x - y‖) :
    rTentKer E x y = 0 := by
  unfold rTentKer
  refine max_eq_left ?_
  have hge : 2 ≤ ‖x - y‖ / (4 * Metric.infDist x E) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

theorem one_le_tentKernel_of_le {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x y : EuclideanSpace ℝ (Fin m)} (ht : 0 < Metric.infDist x E)
    (hxy : ‖x - y‖ ≤ 4 * Metric.infDist x E) :
    1 ≤ rTentKer E x y := by
  unfold rTentKer
  refine le_max_of_le_right ?_
  have hle : ‖x - y‖ / (4 * Metric.infDist x E) ≤ 1 := (div_le_one (by positivity)).mpr hxy
  linarith

theorem abs_rTentKer_sub_le {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {x y y' : EuclideanSpace ℝ (Fin m)} (ht : 0 < Metric.infDist x E) :
    |rTentKer E x y - rTentKer E x y'| ≤ ‖y - y'‖ / (4 * Metric.infDist x E) := by
  unfold rTentKer
  have h4t : 0 < 4 * Metric.infDist x E := by positivity
  set a : ℝ := 2 - ‖x - y‖ / (4 * Metric.infDist x E)
  set b : ℝ := 2 - ‖x - y'‖ / (4 * Metric.infDist x E)
  have hmax : |max 0 a - max 0 b| ≤ |a - b| := by
    rcases max_cases (0 : ℝ) a with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases max_cases (0 : ℝ) b with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rw [h1, h2, abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  calc |max 0 a - max 0 b|
      ≤ |a - b| := hmax
    _ = |(‖x - y'‖ - ‖x - y‖) / (4 * Metric.infDist x E)| := by dsimp [a, b]; congr 1; ring
    _ = |‖x - y'‖ - ‖x - y‖| / (4 * Metric.infDist x E) := by
          rw [abs_div, abs_of_pos h4t]
    _ ≤ ‖(x - y') - (x - y)‖ / (4 * Metric.infDist x E) := by
          gcongr; exact abs_norm_sub_norm_le _ _
    _ = ‖y - y'‖ / (4 * Metric.infDist x E) := by congr 2; abel

end Definitions

/-! ### Section 2: Integrability, Pointwise Bounds, Cancellation, and Continuity -/

section BoundsAndContinuity

/-- Every shifted radial power $(s + \lVert z - y \rVert)^{-(n + \alpha)}$ ($\alpha > 0$, $s > 0$)
is integrable on an $(n, C)$-ADR set $E \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$). -/
theorem IsADRegularSetWith.integrable_add_norm_rpow_neg {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin (n + 1))) {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    Integrable (fun y ↦ (s + ‖z - y‖) ^ (-((n : ℝ) + α))) (μH[n].restrict E) := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (s + ‖z - y‖) ^ (-((n : ℝ) + α)) :=
    (continuous_const.add (continuous_const.sub continuous_id).norm).rpow_const fun y ↦
      Or.inl (by positivity : 0 < s + ‖z - y‖).ne'
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun y ↦ ‖(s + ‖z - y‖) ^ (-((n : ℝ) + α))‖ₑ) =
      fun y ↦ ENNReal.ofReal ((s + ‖z - y‖) ^ (-((n : ℝ) + α))) := by
    ext y
    exact Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)
  rw [heq]
  exact (hE.lintegral_add_norm_rpow_neg_le hn z hs hα).trans_lt ENNReal.ofReal_lt_top

/-- Every shifted radial power $(s + \lVert z - y \rVert)^{-(n + \alpha)}$ ($\alpha > 0$, $s > 0$)
belongs to $L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem IsADRegularSetWith.memLp_add_norm_rpow_neg {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (z : EuclideanSpace ℝ (Fin (n + 1))) {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    MemLp (fun y ↦ (s + ‖z - y‖) ^ (-((n : ℝ) + α))) 2 (μH[n].restrict E) := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (s + ‖z - y‖) ^ (-((n : ℝ) + α)) :=
    (continuous_const.add (continuous_const.sub continuous_id).norm).rpow_const fun y ↦
      Or.inl (by positivity : 0 < s + ‖z - y‖).ne'
  refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
  have hsq : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ((s + ‖z - y‖) ^ (-((n : ℝ) + α))) ^ 2) =
      fun y ↦ (s + ‖z - y‖) ^ (-((n : ℝ) + ((n : ℝ) + 2 * α))) := by
    ext y
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rw [hsq]
  exact hE.integrable_add_norm_rpow_neg hn z hs (by positivity)

/-- Pointwise integrable bound for `rTentKer E x` on $E$ when $x \in E^c$. -/
theorem IsADRegularSetWith.integrableOn_tentKernel {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    IntegrableOn (fun y ↦ rTentKer E x y) E μH[n] := by
  have ht : 0 < Metric.infDist x E := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
  have hcont : Continuous fun y ↦ rTentKer E x y :=
    continuous_const.max (continuous_const.sub
      ((continuous_const.sub continuous_id).norm.div_const _))
  have hfin : μH[n] (E ∩ Metric.closedBall x (8 * Metric.infDist x E)) < ∞ :=
    (hE.upper_bound_closedBall_all hn x (by positivity)).trans_lt ENNReal.ofReal_lt_top
  have hdom : Integrable ((Metric.closedBall x (8 * Metric.infDist x E)).indicator fun _ ↦ (2 : ℝ))
      (μH[n].restrict E) := by
    refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall, inter_comm]
    exact integrableOn_const (by simpa [inter_comm] using hfin.ne)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (rTentKer_nonneg E x y)]
  by_cases hy : y ∈ Metric.closedBall x (8 * Metric.infDist x E)
  · rw [Set.indicator_of_mem hy]; exact rTentKer_le_two E x y
  · rw [Set.indicator_of_notMem hy]
    have hgt : 8 * Metric.infDist x E < ‖x - y‖ := by
      simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using hy
    rw [tentKernel_eq_zero_of_le ht hgt.le]

/-- Two-sided ADR bounds for `tentWeight n E x` on `nearSet E`. -/
theorem IsADRegularSetWith.tentWeight_bounds {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ nearSet E) :
    C⁻¹ * (Metric.infDist x E) ^ n ≤ tentWeight n E x ∧
      tentWeight n E x ≤
        2 * (20 : ℝ) ^ (n + 1) * (8 : ℝ) ^ n * C * (Metric.infDist x E) ^ n := by
  have hC_pos := hE.pos_constant
  set t : ℝ := Metric.infDist x E
  have ht : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
  have hint := hE.integrableOn_tentKernel hn hx.1
  constructor
  · obtain ⟨y₀, hy₀E, hxy₀⟩ := exists_dist_eq_infDist hE.isClosed hE.nonempty x
    have hdiam : ENNReal.ofReal t ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans hx.2
    have hmeas_lo : ENNReal.ofReal (C⁻¹ * t ^ n) ≤ μH[n] (E ∩ Metric.ball y₀ t) :=
      hE.lower_bound hy₀E ht hdiam
    have hmeas_fin : μH[n] (E ∩ Metric.ball y₀ t) < ∞ :=
      (hE.upper_bound_all hn y₀ ht).trans_lt ENNReal.ofReal_lt_top
    have hind_int : Integrable ((Metric.ball y₀ t).indicator fun _ ↦ (1 : ℝ))
        (μH[n].restrict E) := by
      refine (integrable_indicator_iff measurableSet_ball).mpr ?_
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_ball, inter_comm]
      exact integrableOn_const (by simpa [inter_comm] using hmeas_fin.ne)
    have hle : ∫ y in E, (Metric.ball y₀ t).indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n] ≤
        tentWeight n E x := by
      refine integral_mono hind_int hint fun y ↦ ?_
      by_cases hy : y ∈ Metric.ball y₀ t
      · rw [Set.indicator_of_mem hy]
        have hxy : ‖x - y‖ ≤ 4 * t := by
          have hy_lt : dist y₀ y < t := by simpa [Metric.mem_ball, dist_comm] using hy
          have hd : dist x y ≤ 2 * t := by
            calc dist x y ≤ dist x y₀ + dist y₀ y := dist_triangle x y₀ y
              _ ≤ t + t := by linarith [hxy₀]
              _ = 2 * t := by ring
          rw [← dist_eq_norm]; linarith
        exact one_le_tentKernel_of_le ht hxy
      · rw [Set.indicator_of_notMem hy]; exact rTentKer_nonneg E x y
    have hind_eq : ∫ y in E, (Metric.ball y₀ t).indicator (fun _ ↦ (1 : ℝ)) y ∂μH[n] =
        (μH[n] (E ∩ Metric.ball y₀ t)).toReal := by
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.restrict_apply measurableSet_ball, inter_comm]
    rw [hind_eq] at hle
    have htoReal : C⁻¹ * t ^ n ≤ (μH[n] (E ∩ Metric.ball y₀ t)).toReal := by
      rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ C⁻¹ * t ^ n)]
      exact ENNReal.toReal_mono hmeas_fin.ne hmeas_lo
    exact htoReal.trans hle
  · have hmeas_fin : μH[n] (E ∩ Metric.closedBall x (8 * t)) < ∞ :=
      (hE.upper_bound_closedBall_all hn x (by positivity)).trans_lt ENNReal.ofReal_lt_top
    have hind_int : Integrable ((Metric.closedBall x (8 * t)).indicator fun _ ↦ (2 : ℝ))
        (μH[n].restrict E) := by
      refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall, inter_comm]
      exact integrableOn_const (by simpa [inter_comm] using hmeas_fin.ne)
    have hle : tentWeight n E x ≤
        ∫ y in E, (Metric.closedBall x (8 * t)).indicator (fun _ ↦ (2 : ℝ)) y ∂μH[n] := by
      refine integral_mono hint hind_int fun y ↦ ?_
      by_cases hy : y ∈ Metric.closedBall x (8 * t)
      · rw [Set.indicator_of_mem hy]; exact rTentKer_le_two E x y
      · rw [Set.indicator_of_notMem hy]
        have hgt : 8 * t < ‖x - y‖ := by
          simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using hy
        rw [tentKernel_eq_zero_of_le ht hgt.le]
    have hind_eq : ∫ y in E, (Metric.closedBall x (8 * t)).indicator (fun _ ↦ (2 : ℝ)) y ∂μH[n] =
        (μH[n] (E ∩ Metric.closedBall x (8 * t))).toReal * 2 := by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
        measureReal_def, Measure.restrict_apply measurableSet_closedBall, inter_comm]
    rw [hind_eq] at hle
    have hup : (μH[n] (E ∩ Metric.closedBall x (8 * t))).toReal ≤
        (20 : ℝ) ^ (n + 1) * C * (8 * t) ^ n := by
      rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ (20 : ℝ) ^ (n + 1) * C * (8 * t) ^ n)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hE.upper_bound_closedBall_all hn x (by positivity))
    calc tentWeight n E x ≤ (μH[n] (E ∩ Metric.closedBall x (8 * t))).toReal * 2 := hle
      _ ≤ ((20 : ℝ) ^ (n + 1) * C * (8 * t) ^ n) * 2 := by gcongr
      _ = 2 * (20 : ℝ) ^ (n + 1) * (8 : ℝ) ^ n * C * t ^ n := by rw [mul_pow]; ring

theorem IsADRegularSetWith.tentWeight_pos {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ nearSet E) :
    0 < tentWeight n E x := by
  have hC_pos := hE.pos_constant
  have ht : 0 < Metric.infDist x E := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
  exact lt_of_lt_of_le (by positivity) (hE.tentWeight_bounds hn hx).1

theorem IsADRegularSetWith.tentAvg_one {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ nearSet E) :
    rTentAvg n E (fun _ ↦ 1) x = 1 := by
  simp only [rTentAvg, mul_one]
  exact inv_mul_cancel₀ (hE.tentWeight_pos hn hx).ne'

/-- On $E$, for $x \in E^c$, $\lVert x - y \rVert^{-(n+1)} \le
2^{n+1} (\mathrm{dist}(x, E) + \lVert x - y \rVert)^{-(n+1)}$. -/
lemma norm_sub_rpow_neg_le_add_rpow_neg {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (ht : 0 < Metric.infDist x E) (hy : y ∈ E) :
    ‖x - y‖ ^ (-((n : ℝ) + 1)) ≤
      (2 : ℝ) ^ (n + 1) * (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by
  have hty : Metric.infDist x E ≤ ‖x - y‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hy
  have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le ht hty
  have h2le : Metric.infDist x E + ‖x - y‖ ≤ 2 * ‖x - y‖ := by linarith
  have hpow : (2 * ‖x - y‖) ^ (-((n : ℝ) + 1)) ≤
      (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h2le (by linarith)
  rw [Real.mul_rpow zero_le_two hxy_pos.le] at hpow
  have h2inv : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (-((n : ℝ) + 1)) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_add zero_lt_two]
    simp
  calc ‖x - y‖ ^ (-((n : ℝ) + 1))
      = (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (-((n : ℝ) + 1)) * ‖x - y‖ ^ (-((n : ℝ) + 1))) := by
          rw [← mul_assoc, h2inv, one_mul]
    _ ≤ (2 : ℝ) ^ (n + 1) * (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by gcongr

/-- Integrability of `rieszDerivKernel n j k (x - ·)` on $E$ for $x \in E^c$. -/
theorem IsADRegularSetWith.integrableOn_rieszDerivKernel {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    IntegrableOn (fun y ↦ rieszDerivKernel n j k (x - y)) E μH[n] := by
  have ht : 0 < Metric.infDist x E := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
  have hcont : ContinuousOn (fun y ↦ rieszDerivKernel n j k (x - y)) E :=
    (continuousOn_rieszDerivKernel n j k).comp (continuous_const.sub continuous_id).continuousOn
      fun y hy ↦ sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
  have hdom : Integrable (fun y ↦ (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
      (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1))) (μH[n].restrict E) :=
    (hE.integrable_add_norm_rpow_neg hn x ht zero_lt_one).const_mul _
  refine hdom.mono' (hcont.aestronglyMeasurable hE.isClosed.measurableSet) ?_
  filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
  rw [Real.norm_eq_abs]
  calc |rieszDerivKernel n j k (x - y)|
      ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) := abs_rieszDerivKernel_le j k hxy
    _ ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) *
          (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1))) := by
          gcongr; exact norm_sub_rpow_neg_le_add_rpow_neg ht hy
    _ = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
          (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by ring

/-- Uniform pointwise bound on $|\Theta_{j,k}(1)(x)|$ for all $x \in E^c$. -/
theorem IsADRegularSetWith.abs_rieszThetaOne_le {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    |rieszThetaOne n j k E x| ≤
      2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C := by
  have hC_pos := hE.pos_constant
  set t : ℝ := Metric.infDist x E
  have ht : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
  rw [rieszThetaOne_eq, abs_mul, abs_of_pos ht]
  have hdom_int := hE.integrable_add_norm_rpow_neg hn x ht zero_lt_one
  have hint_le : |∫ y in E, rieszDerivKernel n j k (x - y) ∂μH[n]| ≤
      (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
        ∫ y in E, (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] := by
    calc |∫ y in E, rieszDerivKernel n j k (x - y) ∂μH[n]|
        ≤ ∫ y in E, |rieszDerivKernel n j k (x - y)| ∂μH[n] := abs_integral_le_integral_abs
      _ ≤ ∫ y in E, (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
            (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] := by
          refine integral_mono_ae (hE.integrableOn_rieszDerivKernel hn j k hx).abs
            (hdom_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
          have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
          calc |rieszDerivKernel n j k (x - y)|
              ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) := abs_rieszDerivKernel_le j k hxy
            _ ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * (t + ‖x - y‖) ^ (-((n : ℝ) + 1))) := by
                  gcongr; exact norm_sub_rpow_neg_le_add_rpow_neg ht hy
            _ = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by ring
      _ = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
            ∫ y in E, (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] := integral_const_mul _ _
  have hlin_eq : ∫ y in E, (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) ∂μH[n] =
      (∫⁻ y in E, ENNReal.ofReal ((t + ‖x - y‖) ^ (-((n : ℝ) + 1))) ∂μH[n]).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (by positivity) _) hdom_int.aestronglyMeasurable]
  have hlin_le : (∫⁻ y in E, ENNReal.ofReal ((t + ‖x - y‖) ^ (-((n : ℝ) + 1))) ∂μH[n]).toReal ≤
      2 * (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C * t⁻¹ := by
    have hbound := hE.lintegral_add_norm_rpow_neg_le hn x ht zero_lt_one
    have h2m1 : (1 - (2 : ℝ) ^ (-(1 : ℝ))) = (2 : ℝ)⁻¹ := by
      rw [Real.rpow_neg_one]; norm_num
    have htm1 : t ^ (-(1 : ℝ)) = t⁻¹ := Real.rpow_neg_one t
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (by rw [h2m1, htm1]; positivity), h2m1, htm1] at htoReal
    exact htoReal.trans_eq (by ring)
  calc t * |∫ y in E, rieszDerivKernel n j k (x - y) ∂μH[n]|
      ≤ t * ((((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
          (2 * (10 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * C * t⁻¹)) := by
          gcongr
          exact hint_le.trans (mul_le_mul_of_nonneg_left (hlin_eq ▸ hlin_le) (by positivity))
    _ = 2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
          (2 : ℝ) ^ (n + 1) * C * (t * t⁻¹) := by ring
    _ = 2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
          (2 : ℝ) ^ (n + 1) * C := by
          rw [mul_inv_cancel₀ ht.ne', mul_one]

/-- Integrability of `rieszDerivKernel n j k (x - ·) * f` on $E$ for
$f \in L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem IsADRegularSetWith.integrableOn_rieszDerivKernel_mul {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f 2 (μH[n].restrict E)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    IntegrableOn (fun y ↦ rieszDerivKernel n j k (x - y) * f y) E μH[n] := by
  have ht : 0 < Metric.infDist x E := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
  have hcont : ContinuousOn (fun y ↦ rieszDerivKernel n j k (x - y)) E :=
    (continuousOn_rieszDerivKernel n j k).comp (continuous_const.sub continuous_id).continuousOn
      fun y hy ↦ sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
  have hdom : Integrable (fun y ↦ ((((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
      (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1))) * ‖f y‖) (μH[n].restrict E) :=
    ((hE.memLp_add_norm_rpow_neg hn x ht zero_lt_one).const_mul _).integrable_mul hf.norm
  refine hdom.mono'
    ((hcont.aestronglyMeasurable hE.isClosed.measurableSet).mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hy)
  rw [norm_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc |rieszDerivKernel n j k (x - y)|
      ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) := abs_rieszDerivKernel_le j k hxy
    _ ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) *
          (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1))) := by
          gcongr; exact norm_sub_rpow_neg_le_add_rpow_neg ht hy
    _ = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) *
          (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by ring

/-- Integrability of `rTentKer E x · * f` on $E$ for $f \in L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem IsADRegularSetWith.integrableOn_tentKernel_mul {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f 2 (μH[n].restrict E)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    IntegrableOn (fun y ↦ rTentKer E x y * f y) E μH[n] := by
  have ht : 0 < Metric.infDist x E := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx
  have hcont : Continuous fun y ↦ rTentKer E x y :=
    continuous_const.max (continuous_const.sub
      ((continuous_const.sub continuous_id).norm.div_const _))
  have hmem2 : MemLp (fun y ↦ rTentKer E x y) 2 (μH[n].restrict E) := by
    refine (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr ?_
    refine ((hE.integrableOn_tentKernel hn hx).const_mul 2).mono'
      (hcont.pow 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (rTentKer_le_two E x y) (rTentKer_nonneg E x y)
  exact hmem2.integrable_mul hf

/-- Integral representation of `rieszCancelOp` on $E^c$ for
$f \in L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem IsADRegularSetWith.rieszCancelOp_eq_integral {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f 2 (μH[n].restrict E)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Eᶜ) :
    rieszCancelOp n j k E f x = ∫ y in E, rieszCancelKernel n j k E x y * f y ∂μH[n] := by
  have h1 := (hE.integrableOn_rieszDerivKernel_mul hn j k hf hx).const_mul (Metric.infDist x E)
  have h2 := (hE.integrableOn_tentKernel_mul hn hf hx).const_mul
    (rieszThetaOne n j k E x * (tentWeight n E x)⁻¹)
  have hfun : (fun y ↦ rieszCancelKernel n j k E x y * f y) =
      fun y ↦ Metric.infDist x E * (rieszDerivKernel n j k (x - y) * f y) -
        (rieszThetaOne n j k E x * (tentWeight n E x)⁻¹) * (rTentKer E x y * f y) := by
    ext y; simp only [rieszCancelKernel]; ring
  rw [hfun, integral_sub h1 h2, integral_const_mul, integral_const_mul]
  simp only [rieszCancelOp, rieszTheta, rTentAvg]; ring

/-- Exact cancellation of `rieszCancelKernel` on `nearSet E`:
$\int_E K_{\mathrm{can}}(x, y) \, d\mathcal{H}^n(y) = 0$. -/
theorem IsADRegularSetWith.integral_rieszCancelKernel_eq_zero {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ nearSet E) :
    ∫ y in E, rieszCancelKernel n j k E x y ∂μH[n] = 0 := by
  have h1 := (hE.integrableOn_rieszDerivKernel hn j k hx.1).const_mul (Metric.infDist x E)
  have h2 := (hE.integrableOn_tentKernel hn hx.1).const_mul
    (rieszThetaOne n j k E x * (tentWeight n E x)⁻¹)
  have hfun : (fun y ↦ rieszCancelKernel n j k E x y) =
      fun y ↦ Metric.infDist x E * rieszDerivKernel n j k (x - y) -
        (rieszThetaOne n j k E x * (tentWeight n E x)⁻¹) * rTentKer E x y := by
    ext y; rfl
  rw [hfun, integral_sub h1 h2, integral_const_mul, integral_const_mul, ← tentWeight,
    ← rieszThetaOne_eq, mul_assoc, inv_mul_cancel₀ (hE.tentWeight_pos hn hx).ne', mul_one, sub_self]

/-- Uniform size bound for `rieszCancelKernel` on `nearSet E × E`:
$|K_{\mathrm{can}}(x, y)| \le C_{\mathrm{sz}}(n, C) \, \mathrm{dist}(x, E)
(\mathrm{dist}(x, E) + \lVert x - y \rVert)^{-(n+1)}$. -/
theorem IsADRegularSetWith.abs_rieszCancelKernel_le {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ nearSet E) (hy : y ∈ E) :
    |rieszCancelKernel n j k E x y| ≤
      (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) +
        4 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
          (2 : ℝ) ^ (n + 1) * (9 : ℝ) ^ (n + 1) * C ^ 2) *
        Metric.infDist x E * (Metric.infDist x E + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by
  have hC_pos := hE.pos_constant
  set t : ℝ := Metric.infDist x E
  have ht : 0 < t := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx.1
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hx.1 (h ▸ hy)
  have hterm1 : |t * rieszDerivKernel n j k (x - y)| ≤
      (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) * t * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by
    rw [abs_mul, abs_of_pos ht]
    calc t * |rieszDerivKernel n j k (x - y)|
        ≤ t * (((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1))) := by
            gcongr; exact abs_rieszDerivKernel_le j k hxy
      _ ≤ t * (((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)))) := by
            gcongr; exact norm_sub_rpow_neg_le_add_rpow_neg ht hy
      _ = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) * t * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by ring
  set Cθ : ℝ := 2 * ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (10 : ℝ) ^ (n + 1) *
    (2 : ℝ) ^ (n + 1) * C
  have hterm2 : |rieszThetaOne n j k E x * (tentWeight n E x)⁻¹ * rTentKer E x y| ≤
      (2 * Cθ * C * (9 : ℝ) ^ (n + 1)) * t * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by
    by_cases hfar : 8 * t ≤ ‖x - y‖
    · rw [tentKernel_eq_zero_of_le ht hfar, mul_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) ht.le) (Real.rpow_nonneg (by positivity) _)
    · push Not at hfar
      have h9 : t + ‖x - y‖ ≤ 9 * t := by linarith
      have hpow9 : (9 * t) ^ (-((n : ℝ) + 1)) ≤ (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h9 (by linarith)
      rw [Real.mul_rpow (by norm_num) ht.le] at hpow9
      have h9inv : (9 : ℝ) ^ (n + 1) * (9 : ℝ) ^ (-((n : ℝ) + 1)) = 1 := by
        rw [← Real.rpow_natCast (9 : ℝ) (n + 1), ← Real.rpow_add (by norm_num)]
        simp
      have htn : (t ^ n)⁻¹ = t * t ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_natCast t n, ← Real.rpow_neg ht.le,
          show -((n : ℝ) + 1) = -1 + -(n : ℝ) by ring, Real.rpow_add ht, Real.rpow_neg_one,
          ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
      have hwinv : (tentWeight n E x)⁻¹ ≤ C * (t ^ n)⁻¹ := by
        have hlo := (hE.tentWeight_bounds hn hx).1
        have hinv := inv_anti₀ (by positivity : 0 < C⁻¹ * t ^ n) hlo
        simpa [mul_inv, inv_inv, mul_comm] using hinv
      have hwnn : 0 ≤ (tentWeight n E x)⁻¹ := inv_nonneg.mpr (hE.tentWeight_pos hn hx).le
      have htnn : 0 ≤ rTentKer E x y := rTentKer_nonneg E x y
      have hθle : |rieszThetaOne n j k E x| ≤ Cθ := hE.abs_rieszThetaOne_le hn j k hx.1
      have htle : rTentKer E x y ≤ 2 := rTentKer_le_two E x y
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hE.tentWeight_pos hn hx)),
        abs_of_nonneg htnn]
      calc |rieszThetaOne n j k E x| * (tentWeight n E x)⁻¹ * rTentKer E x y
          ≤ Cθ * (C * (t ^ n)⁻¹) * 2 := by
              exact mul_le_mul (mul_le_mul hθle hwinv hwnn (by positivity)) htle htnn
                (by positivity)
        _ = 2 * Cθ * C * (t * t ^ (-((n : ℝ) + 1))) := by rw [htn]; ring
        _ = (2 * Cθ * C * (9 : ℝ) ^ (n + 1)) * t *
              ((9 : ℝ) ^ (-((n : ℝ) + 1)) * t ^ (-((n : ℝ) + 1))) := by
              calc 2 * Cθ * C * (t * t ^ (-((n : ℝ) + 1)))
                  = 2 * Cθ * C * ((9 : ℝ) ^ (n + 1) * (9 : ℝ) ^ (-((n : ℝ) + 1))) *
                      (t * t ^ (-((n : ℝ) + 1))) := by rw [h9inv, mul_one]
                _ = _ := by ring
        _ ≤ (2 * Cθ * C * (9 : ℝ) ^ (n + 1)) * t * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) := by gcongr
  calc |rieszCancelKernel n j k E x y|
      ≤ |t * rieszDerivKernel n j k (x - y)| +
          |rieszThetaOne n j k E x * (tentWeight n E x)⁻¹ * rTentKer E x y| := abs_sub _ _
    _ ≤ (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1)) * t * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) +
          (2 * Cθ * C * (9 : ℝ) ^ (n + 1)) * t * (t + ‖x - y‖) ^ (-((n : ℝ) + 1)) :=
          add_le_add hterm1 hterm2
    _ = _ := by dsimp only [Cθ]; ring

/-- Helper: on a half-distance ball $B(x_0, \mathrm{dist}(x_0, E)/2)$ around $x_0 \in E^c$,
every $x$ lies in $E^c$ and satisfies $\lVert x - y \rVert \ge \frac12 \lVert x_0 - y \rVert$
for all $y \in E$. -/
private lemma ball_half_infDist_props {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hEc : IsClosed E) (hEne : E.Nonempty) {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ Eᶜ) :
    let r₀ := Metric.infDist x₀ E / 2
    0 < r₀ ∧
    Metric.ball x₀ r₀ ⊆ Eᶜ ∧
    ∀ x ∈ Metric.ball x₀ r₀,
      r₀ ≤ Metric.infDist x E ∧ Metric.infDist x E ≤ 3 * r₀ ∧
      ∀ y ∈ E, (1 / 2 : ℝ) * ‖x₀ - y‖ ≤ ‖x - y‖ := by
  intro r₀
  have hr₀_eq : Metric.infDist x₀ E = 2 * r₀ := by dsimp [r₀]; ring
  have ht₀ : 0 < Metric.infDist x₀ E := (hEc.notMem_iff_infDist_pos hEne).mp hx₀
  have hr₀ : 0 < r₀ := by linarith
  have hsub : Metric.ball x₀ r₀ ⊆ Eᶜ := fun x hx hxE ↦ by
    have h1 : Metric.infDist x₀ E ≤ dist x₀ x := Metric.infDist_le_dist_of_mem hxE
    have h2 : dist x₀ x < r₀ := by simpa [Metric.mem_ball, dist_comm] using hx
    linarith
  refine ⟨hr₀, hsub, fun x hx ↦ ?_⟩
  have hdx : dist x x₀ < r₀ := Metric.mem_ball.mp hx
  have hlip := Metric.infDist_le_infDist_add_dist (x := x₀) (y := x) (s := E)
  have hlip' := Metric.infDist_le_infDist_add_dist (x := x) (y := x₀) (s := E)
  rw [dist_comm] at hlip
  refine ⟨by linarith, by linarith, fun y hyE ↦ ?_⟩
  have h2r : 2 * r₀ ≤ ‖x₀ - y‖ := by
    have := Metric.infDist_le_dist_of_mem (x := x₀) hyE
    rw [dist_eq_norm] at this
    linarith
  have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
    simpa [dist_eq_norm] using dist_triangle x₀ x y
  have hxx₀ : ‖x₀ - x‖ < r₀ := by simpa [dist_comm, dist_eq_norm] using hdx
  linarith

/-- Local-to-global continuity on $E^c$ from half-distance balls around each $x_0 \in E^c$. -/
private lemma continuousOn_compl_of_ball {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hEc : IsClosed E) (hEne : E.Nonempty) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hball : ∀ x₀ ∈ Eᶜ, ContinuousOn g (Metric.ball x₀ (Metric.infDist x₀ E / 2))) :
    ContinuousOn g Eᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨x₀, hx₀⟩ ↦ ?_
  have hr₀ : 0 < Metric.infDist x₀ E / 2 := half_pos ((hEc.notMem_iff_infDist_pos hEne).mp hx₀)
  have hcat : ContinuousAt g x₀ :=
    (hball x₀ hx₀).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  change ContinuousAt (g ∘ Subtype.val) ⟨x₀, hx₀⟩
  exact hcat.comp continuous_subtypeVal.continuousAt

/-- Domination of `rTentKer E x y` on the half-distance ball around $x_0 \in E^c$. -/
private lemma tentKernel_le_indicator_ball {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    (hEc : IsClosed E) (hEne : E.Nonempty) {x₀ x : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ Eᶜ)
    (hx : x ∈ Metric.ball x₀ (Metric.infDist x₀ E / 2)) (y : EuclideanSpace ℝ (Fin m)) :
    rTentKer E x y ≤
      (Metric.closedBall x₀ (25 * (Metric.infDist x₀ E / 2))).indicator (fun _ ↦ (2 : ℝ)) y := by
  set r₀ : ℝ := Metric.infDist x₀ E / 2
  have hr₀_eq : r₀ = Metric.infDist x₀ E / 2 := rfl
  obtain ⟨hr₀, _, hball⟩ := ball_half_infDist_props hEc hEne hx₀
  rw [← hr₀_eq] at hr₀ hball
  obtain ⟨htlo, hthi, _⟩ := hball x hx
  by_cases hy : y ∈ Metric.closedBall x₀ (25 * r₀)
  · rw [Set.indicator_of_mem hy]; exact rTentKer_le_two E x y
  · rw [Set.indicator_of_notMem hy]
    have hfar : 25 * r₀ < ‖x₀ - y‖ := by
      simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using hy
    have hdx : ‖x₀ - x‖ < r₀ := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hx
    have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
      simpa [dist_eq_norm] using dist_triangle x₀ x y
    have h8 : 8 * Metric.infDist x E ≤ ‖x - y‖ := by linarith
    rw [tentKernel_eq_zero_of_le (lt_of_lt_of_le hr₀ htlo) h8]

/-- Domination of `|rieszDerivKernel n j k (x - y)|` on the half-distance ball
around $x_0 \in E^c$. -/
private lemma abs_rieszDerivKernel_le_ball {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hEc : IsClosed E) (hEne : E.Nonempty)
    (j k : Fin (n + 1)) {x₀ x y : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ Eᶜ)
    (hx : x ∈ Metric.ball x₀ (Metric.infDist x₀ E / 2)) (hy : y ∈ E) :
    |rieszDerivKernel n j k (x - y)| ≤
      (((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1)) *
        (Metric.infDist x₀ E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) := by
  obtain ⟨_, hsub, hball⟩ := ball_half_infDist_props hEc hEne hx₀
  have ht₀ : 0 < Metric.infDist x₀ E := (hEc.notMem_iff_infDist_pos hEne).mp hx₀
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hsub hx (h ▸ hy)
  have hx₀y : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ hy))
  have hnorm := (hball x hx).2.2 y hy
  have hhalf : ‖x - y‖ ^ (-((n : ℝ) + 1)) ≤ (2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-((n : ℝ) + 1)) := by
    have h1 : ‖x - y‖ ^ (-((n : ℝ) + 1)) ≤ ((1 / 2 : ℝ) * ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnorm (by linarith)
    rw [Real.mul_rpow (by positivity) hx₀y.le] at h1
    have h2eq : ((1 / 2 : ℝ)) ^ (-((n : ℝ) + 1)) = (2 : ℝ) ^ (n + 1) := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv,
        ← Real.rpow_natCast (2 : ℝ) (n + 1)]
      push_cast; rfl
    rwa [h2eq] at h1
  calc |rieszDerivKernel n j k (x - y)|
      ≤ ((n : ℝ) + 2) * ‖x - y‖ ^ (-((n : ℝ) + 1)) := abs_rieszDerivKernel_le j k hxy
    _ ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖x₀ - y‖ ^ (-((n : ℝ) + 1))) := by gcongr
    _ ≤ ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) *
          ((2 : ℝ) ^ (n + 1) * (Metric.infDist x₀ E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)))) := by
          gcongr; exact norm_sub_rpow_neg_le_add_rpow_neg ht₀ hy
    _ = (((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1)) *
          (Metric.infDist x₀ E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)) := by
          have h4 : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = (4 : ℝ) ^ (n + 1) := by
            rw [← mul_pow]; norm_num
          rw [← mul_assoc, ← mul_assoc, mul_assoc ((n : ℝ) + 2), h4]

/-- Continuity of `tentWeight n E` on $E^c$. -/
theorem IsADRegularSetWith.continuousOn_tentWeight {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E) (hn : 1 ≤ n) :
    ContinuousOn (tentWeight n E) Eᶜ := by
  refine continuousOn_compl_of_ball hE.isClosed hE.nonempty fun x₀ hx₀ ↦ ?_
  set r₀ : ℝ := Metric.infDist x₀ E / 2
  have hr₀_eq : r₀ = Metric.infDist x₀ E / 2 := rfl
  obtain ⟨hr₀, _, hball⟩ := ball_half_infDist_props hE.isClosed hE.nonempty hx₀
  rw [← hr₀_eq] at hr₀ hball
  have hmeas_fin : μH[n] (E ∩ Metric.closedBall x₀ (25 * r₀)) < ∞ :=
    (hE.upper_bound_closedBall_all hn x₀ (by positivity)).trans_lt ENNReal.ofReal_lt_top
  have hdom : Integrable ((Metric.closedBall x₀ (25 * r₀)).indicator fun _ ↦ (2 : ℝ))
      (μH[n].restrict E) := by
    refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall, inter_comm]
    exact integrableOn_const (by simpa [inter_comm] using hmeas_fin.ne)
  refine continuousOn_of_dominated (μ := μH[n].restrict E)
    (bound := (Metric.closedBall x₀ (25 * r₀)).indicator fun _ ↦ (2 : ℝ)) ?_ ?_ hdom ?_
  · intro x _
    exact (continuous_const.max (continuous_const.sub
      ((continuous_const.sub continuous_id).norm.div_const _))).aestronglyMeasurable
  · intro x hx
    filter_upwards with y
    rw [Real.norm_of_nonneg (rTentKer_nonneg E x y)]
    exact tentKernel_le_indicator_ball hE.isClosed hE.nonempty hx₀ hx y
  · filter_upwards with y
    refine continuous_max.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_const.sub ?_))
    refine ((continuous_id.sub continuous_const).norm.continuousOn).div
      (continuousOn_const.mul (Metric.continuous_infDist_pt E).continuousOn) fun x hx ↦ ?_
    have ht : 0 < Metric.infDist x E := lt_of_lt_of_le hr₀ (hball x hx).1
    positivity

/-- Continuity of `rieszTheta n j k E f` on $E^c$ for any $f \in L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem IsADRegularSetWith.continuousOn_rieszTheta {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f 2 (μH[n].restrict E)) :
    ContinuousOn (rieszTheta n j k E f) Eᶜ := by
  refine (Metric.continuous_infDist_pt E).continuousOn.mul
    (continuousOn_compl_of_ball hE.isClosed hE.nonempty fun x₀ hx₀ ↦ ?_)
  obtain ⟨_, hsub, _⟩ := ball_half_infDist_props hE.isClosed hE.nonempty hx₀
  have ht₀ : 0 < Metric.infDist x₀ E := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx₀
  set K₀ : ℝ := ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1)
  have hdom : Integrable (fun y ↦ (K₀ * (Metric.infDist x₀ E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1))) *
      ‖f y‖) (μH[n].restrict E) :=
    ((hE.memLp_add_norm_rpow_neg hn x₀ ht₀ zero_lt_one).const_mul K₀).integrable_mul hf.norm
  refine continuousOn_of_dominated (μ := μH[n].restrict E) ?_ ?_ hdom ?_
  · intro x hx
    exact (hE.integrableOn_rieszDerivKernel_mul hn j k hf (hsub hx)).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (abs_rieszDerivKernel_le_ball hE.isClosed hE.nonempty j k hx₀ hx hy) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
    refine ((continuousOn_rieszDerivKernel n j k).comp
      (continuous_id.sub continuous_const).continuousOn fun x hx ↦
        sub_ne_zero.mpr fun (h : x = y) ↦ hsub hx (h ▸ hy)).mul continuousOn_const

/-- Continuity of `rieszThetaOne n j k E` on $E^c$. -/
theorem IsADRegularSetWith.continuousOn_rieszThetaOne {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) :
    ContinuousOn (rieszThetaOne n j k E) Eᶜ := by
  have hfun : rieszThetaOne n j k E =
      fun x ↦ Metric.infDist x E * ∫ y in E, rieszDerivKernel n j k (x - y) ∂μH[n] := by
    ext x; exact rieszThetaOne_eq n j k E x
  rw [hfun]
  refine (Metric.continuous_infDist_pt E).continuousOn.mul
    (continuousOn_compl_of_ball hE.isClosed hE.nonempty fun x₀ hx₀ ↦ ?_)
  obtain ⟨_, hsub, _⟩ := ball_half_infDist_props hE.isClosed hE.nonempty hx₀
  have ht₀ : 0 < Metric.infDist x₀ E := (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hx₀
  set K₀ : ℝ := ((n : ℝ) + 2) * (4 : ℝ) ^ (n + 1)
  have hdom : Integrable (fun y ↦ K₀ * (Metric.infDist x₀ E + ‖x₀ - y‖) ^ (-((n : ℝ) + 1)))
      (μH[n].restrict E) :=
    (hE.integrable_add_norm_rpow_neg hn x₀ ht₀ zero_lt_one).const_mul K₀
  refine continuousOn_of_dominated (μ := μH[n].restrict E) ?_ ?_ hdom ?_
  · intro x hx
    exact (hE.integrableOn_rieszDerivKernel hn j k (hsub hx)).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
    rw [Real.norm_eq_abs]
    exact abs_rieszDerivKernel_le_ball hE.isClosed hE.nonempty j k hx₀ hx hy
  · filter_upwards [ae_restrict_mem hE.isClosed.measurableSet] with y hy
    exact (continuousOn_rieszDerivKernel n j k).comp
      (continuous_id.sub continuous_const).continuousOn fun x hx ↦
        sub_ne_zero.mpr fun (h : x = y) ↦ hsub hx (h ▸ hy)

/-- Continuity of `rTentAvg n E f` on `nearSet E` for any $f \in L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem IsADRegularSetWith.continuousOn_tentAvg {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f 2 (μH[n].restrict E)) :
    ContinuousOn (rTentAvg n E f) (nearSet E) := by
  have hsub_near : nearSet E ⊆ Eᶜ := fun _ hx ↦ hx.1
  have hwinv : ContinuousOn (fun x ↦ (tentWeight n E x)⁻¹) (nearSet E) :=
    ((hE.continuousOn_tentWeight hn).mono hsub_near).inv₀ fun x hx ↦
      (hE.tentWeight_pos hn hx).ne'
  refine hwinv.mul
    ((continuousOn_compl_of_ball hE.isClosed hE.nonempty fun x₀ hx₀ ↦ ?_).mono hsub_near)
  set r₀ : ℝ := Metric.infDist x₀ E / 2
  have hr₀_eq : r₀ = Metric.infDist x₀ E / 2 := rfl
  obtain ⟨hr₀, hsub, hball⟩ := ball_half_infDist_props hE.isClosed hE.nonempty hx₀
  rw [← hr₀_eq] at hr₀ hsub hball
  have hmeas_fin : μH[n] (E ∩ Metric.closedBall x₀ (25 * r₀)) < ∞ :=
    (hE.upper_bound_closedBall_all hn x₀ (by positivity)).trans_lt ENNReal.ofReal_lt_top
  have hmem2 : MemLp ((Metric.closedBall x₀ (25 * r₀)).indicator fun _ ↦ (2 : ℝ)) 2
      (μH[n].restrict E) := by
    refine (memLp_two_iff_integrable_sq
      (aestronglyMeasurable_const.indicator measurableSet_closedBall)).mpr ?_
    have hsq : (fun y ↦ ((Metric.closedBall x₀ (25 * r₀)).indicator (fun _ ↦ (2 : ℝ)) y) ^ 2) =
        (Metric.closedBall x₀ (25 * r₀)).indicator (fun _ ↦ (4 : ℝ)) := by
      ext y; by_cases hy : y ∈ Metric.closedBall x₀ (25 * r₀) <;> simp [hy]; norm_num
    rw [hsq]
    refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall, inter_comm]
    exact integrableOn_const (by simpa [inter_comm] using hmeas_fin.ne)
  have hdom : Integrable (fun y ↦
      ((Metric.closedBall x₀ (25 * r₀)).indicator (fun _ ↦ (2 : ℝ)) y) * ‖f y‖)
      (μH[n].restrict E) := hmem2.integrable_mul hf.norm
  refine continuousOn_of_dominated (μ := μH[n].restrict E) ?_ ?_ hdom ?_
  · intro x hx
    exact (hE.integrableOn_tentKernel_mul hn hf (hsub hx)).aestronglyMeasurable
  · intro x hx
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (rTentKer_nonneg E x y)]
    exact mul_le_mul_of_nonneg_right
      (tentKernel_le_indicator_ball hE.isClosed hE.nonempty hx₀ hx y) (norm_nonneg _)
  · filter_upwards with y
    refine (continuous_max.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_const.sub ?_))).mul continuousOn_const
    refine ((continuous_id.sub continuous_const).norm.continuousOn).div
      (continuousOn_const.mul (Metric.continuous_infDist_pt E).continuousOn) fun x hx ↦ ?_
    have ht : 0 < Metric.infDist x E := lt_of_lt_of_le hr₀ (hball x hx).1
    positivity

/-- Continuity of `rieszCancelOp n j k E f` on `nearSet E` for
$f \in L^2(\mathcal{H}^n \llcorner_E)$. -/
theorem IsADRegularSetWith.continuousOn_rieszCancelOp {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : MemLp f 2 (μH[n].restrict E)) :
    ContinuousOn (rieszCancelOp n j k E f) (nearSet E) := by
  have hsub : nearSet E ⊆ Eᶜ := fun _ hx ↦ hx.1
  exact ((hE.continuousOn_rieszTheta hn j k hf).mono hsub).sub
    (((hE.continuousOn_rieszThetaOne hn j k).mono hsub).mul (hE.continuousOn_tentAvg hn hf))

/-- Joint continuity of `rieszCancelKernel n j k E` on `nearSet E ×ˢ E`. -/
theorem IsADRegularSetWith.continuousOn_rieszCancelKernel_prod {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hn : 1 ≤ n) (j k : Fin (n + 1)) :
    ContinuousOn (Function.uncurry (rieszCancelKernel n j k E)) (nearSet E ×ˢ E) := by
  have hsub : nearSet E ⊆ Eᶜ := fun _ hx ↦ hx.1
  have hterm1 : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        Metric.infDist p.1 E * rieszDerivKernel n j k (p.1 - p.2)) (nearSet E ×ˢ E) := by
    refine ((Metric.continuous_infDist_pt E).comp continuous_fst).continuousOn.mul ?_
    exact (continuousOn_rieszDerivKernel n j k).comp
      (continuous_fst.sub continuous_snd).continuousOn
      fun p hp ↦ sub_ne_zero.mpr fun h ↦ hp.1.1 (h ▸ hp.2)
  have hterm2 : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        rieszThetaOne n j k E p.1 * (tentWeight n E p.1)⁻¹ * rTentKer E p.1 p.2)
      (nearSet E ×ˢ E) := by
    have hθ : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          rieszThetaOne n j k E p.1) (nearSet E ×ˢ E) :=
      ((hE.continuousOn_rieszThetaOne hn j k).mono hsub).comp continuous_fst.continuousOn
        fun _ hp ↦ hp.1
    have hwinv : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          (tentWeight n E p.1)⁻¹) (nearSet E ×ˢ E) :=
      (((hE.continuousOn_tentWeight hn).mono hsub).inv₀ fun x hx ↦
        (hE.tentWeight_pos hn hx).ne').comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    have htent : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          rTentKer E p.1 p.2) (nearSet E ×ˢ E) := by
      refine continuous_max.comp_continuousOn
        (continuousOn_const.prodMk (continuousOn_const.sub ?_))
      refine (continuous_fst.sub continuous_snd).norm.continuousOn.div
        (continuousOn_const.mul ((Metric.continuous_infDist_pt E).comp continuous_fst).continuousOn)
        fun p hp ↦ ?_
      have ht : 0 < Metric.infDist p.1 E :=
        (hE.isClosed.notMem_iff_infDist_pos hE.nonempty).mp hp.1.1
      positivity
    exact (hθ.mul hwinv).mul htent
  exact hterm1.sub hterm2

end BoundsAndContinuity

end MeasureTheory
