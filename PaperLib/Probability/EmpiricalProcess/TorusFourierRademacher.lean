module

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.TensorKernel
public import PaperLib.Topology.MetricSpace.BoundedLipschitz

import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Fourier–Fejér Rademacher Complexity Bounds for Bounded Lipschitz Classes on the Torus

Quantitative finite-sample Fourier–Fejér approximation, finite-difference Parseval $L^2$ gradient
bounds, and distribution-free empirical and population Rademacher complexity bounds for bounded
Lipschitz function classes on compact unit additive tori `UnitAddTorus d = (ℝ / ℤ)^d`.

## Main declarations

- `AddCircle.integral_fejerKernel_mul_norm_le`: first-moment bound
  $\int_{\mathbb{T}} K_N(x) \|x\|\,\mathrm{d}x \le (1 + \log N) / N$ for every $N \ge 1$.
- `UnitAddTorus.abs_sub_mFejerConv_le`, `UnitAddTorus.abs_sub_mFejerConv_re_le`: uniform $L^\infty$
  approximation rate $L d (1 + \log N) / N$ of tensor-product Fejér convolution on $L$-Lipschitz
  functions on `UnitAddTorus d`.
- `UnitAddTorus.sum_sq_mul_norm_mFourierCoeff_sq_le`: coordinatewise finite-difference Parseval
  energy bound $\sum_{k \in S} k_r^2 \|\widehat{f}(k)\|^2 \le (L / (2\pi))^2$ for every
  $L$-Lipschitz function on `UnitAddTorus d`.
- `ProbabilityTheory.absEmpiricalRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le`,
  `ProbabilityTheory.absPopulationRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le`:
  dimension-$2$ Fourier–Fejér Rademacher complexity bound
  $O((B + L\sqrt{1 + \log n}) / \sqrt{n})$ for
  `Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B`, together with one-sided corollaries
  and a `[Nontrivial]` non-vacuity witness on `UnitAddTorus (Fin 2)`.

## References

* Krisanu Sarkar, *Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks
  on Manifolds*, arXiv:2507.02999 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate NNReal Topology

/-! ### 1. First-Moment Bound for the 1D Fejér Kernel -/

namespace AddCircle

section
open PaperLib.AddCircle

/-- **First-moment bound** for the 1D Fejér kernel on `UnitAddCircle`: for every positive integer
bandwidth `0 < N`, `∫ x : UnitAddCircle, fejerKernel N x * ‖x‖ ≤ (1 + Real.log N) / N`. -/
theorem integral_fejerKernel_mul_norm_le {N : ℕ} (hN : 0 < N) :
    ∫ x : UnitAddCircle, fejerKernel N x * ‖x‖ ≤ (1 + Real.log (N : ℝ)) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint_prod : Integrable fun x : UnitAddCircle ↦ fejerKernel N x * ‖x‖ :=
    ((continuous_fejerKernel N).mul continuous_norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  set B : Set UnitAddCircle := Metric.closedBall 0 (N : ℝ)⁻¹
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  rw [← integral_add_compl hB_meas hint_prod]
  have hinner : ∫ x in B, fejerKernel N x * ‖x‖ ≤ (N : ℝ)⁻¹ := by
    calc
      ∫ x in B, fejerKernel N x * ‖x‖
          ≤ ∫ x in B, fejerKernel N x * (N : ℝ)⁻¹ := by
            refine setIntegral_mono_on hint_prod.integrableOn
              ((integrable_fejerKernel N).mul_const _).integrableOn hB_meas fun x hx ↦ ?_
            have hx_le : ‖x‖ ≤ (N : ℝ)⁻¹ := by
              simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
            exact mul_le_mul_of_nonneg_left hx_le (fejerKernel_nonneg N x)
      _ ≤ ∫ x : UnitAddCircle, fejerKernel N x * (N : ℝ)⁻¹ :=
            setIntegral_le_integral ((integrable_fejerKernel N).mul_const _)
              (Eventually.of_forall fun x ↦
                mul_nonneg (fejerKernel_nonneg N x) (inv_nonneg.mpr hN_pos.le))
      _ = (N : ℝ)⁻¹ := by
            rw [integral_mul_const, integral_fejerKernel hN, one_mul]
  have houter : ∫ x in Bᶜ, fejerKernel N x * ‖x‖ ≤ Real.log (N : ℝ) / (N : ℝ) := by
    rcases Nat.eq_or_lt_of_le hN with hN1 | hN2
    · subst hN1
      have hB_univ : B = Set.univ := by
        refine AddCircle.closedBall_eq_univ_of_half_period_le (1 : ℝ) one_ne_zero 0 ?_
        norm_num
      simp [hB_univ]
    · have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hinv_le : (N : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hN_ge2
      set g : ℝ → ℝ :=
        (Set.Ioc (N : ℝ)⁻¹ (1 / 2)).indicator fun t ↦ (4 * (N : ℝ))⁻¹ * t⁻¹
      have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦ by
        by_cases ht : t ∈ Set.Ioc (N : ℝ)⁻¹ (1 / 2)
        · simp only [g, Set.indicator_of_mem ht]
          have ht_pos : 0 < t := lt_trans (inv_pos.mpr hN_pos) ht.1
          positivity
        · dsimp only [g]
          rw [Set.indicator_of_notMem ht]
      have hg_meas : Measurable g :=
        (measurable_const.mul measurable_inv).indicator measurableSet_Ioc
      have hnot0 : (0 : ℝ) ∉ Set.uIcc (N : ℝ)⁻¹ (1 / 2 : ℝ) :=
        Set.notMem_uIcc_of_lt (inv_pos.mpr hN_pos) (by norm_num)
      have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (N : ℝ)⁻¹ (1 / 2) :=
        (continuousOn_inv₀.mono fun _ hz ↦ ne_of_mem_of_not_mem hz hnot0).intervalIntegrable
      have hint_Ioc :
          IntegrableOn (fun t : ℝ ↦ (4 * (N : ℝ))⁻¹ * t⁻¹) (Set.Ioc (N : ℝ)⁻¹ (1 / 2)) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hinv_le).mp hint_inv).const_mul _
      have hint_g_pos : IntegrableOn g (Set.Ioi 0) :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr hint_Ioc).integrableOn
      have hpt (x : UnitAddCircle) :
          Bᶜ.indicator (fun x ↦ fejerKernel N x * ‖x‖) x ≤ g ‖x‖ := by
        by_cases hx : x ∈ Bᶜ
        · have hx_gt : (N : ℝ)⁻¹ < ‖x‖ := by
            simpa [B, Metric.mem_closedBall, dist_zero_right] using hx
          have hx_le : ‖x‖ ≤ 1 / 2 := by
            simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x)
          have hx_pos : 0 < ‖x‖ := lt_trans (inv_pos.mpr hN_pos) hx_gt
          have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
          have hmem : ‖x‖ ∈ Set.Ioc (N : ℝ)⁻¹ (1 / 2) := ⟨hx_gt, hx_le⟩
          simp only [g, Set.indicator_of_mem hx, Set.indicator_of_mem hmem]
          calc
            fejerKernel N x * ‖x‖
                ≤ (4 * (N : ℝ) * ‖x‖ ^ 2)⁻¹ * ‖x‖ :=
                  mul_le_mul_of_nonneg_right (fejerKernel_le_inv_four_mul_norm_sq N hx_ne)
                    hx_pos.le
            _ = (4 * (N : ℝ))⁻¹ * ‖x‖⁻¹ := by
                  have h4N : (4 * (N : ℝ)) ≠ 0 := by positivity
                  field_simp [hx_pos.ne', h4N]
        · rw [Set.indicator_of_notMem hx]
          exact hg_nonneg ‖x‖
      have hlint : ∫⁻ x : UnitAddCircle,
            ENNReal.ofReal (Bᶜ.indicator (fun x ↦ fejerKernel N x * ‖x‖) x) ≤
          2 * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) := by
        calc
          ∫⁻ x : UnitAddCircle,
              ENNReal.ofReal (Bᶜ.indicator (fun x ↦ fejerKernel N x * ‖x‖) x)
              ≤ ∫⁻ x : UnitAddCircle, ENNReal.ofReal (g ‖x‖) :=
                lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt x)
          _ ≤ 2 * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) :=
                lintegral_comp_norm_le hg_meas.ennreal_ofReal
      have hlhs_eq : ∫ x in Bᶜ, fejerKernel N x * ‖x‖ =
          (∫⁻ x : UnitAddCircle,
            ENNReal.ofReal (Bᶜ.indicator (fun x ↦ fejerKernel N x * ‖x‖) x)).toReal := by
        rw [← integral_indicator hB_meas.compl,
          integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun y _ ↦
              mul_nonneg (fejerKernel_nonneg N y) (norm_nonneg y)) x)
            (hint_prod.indicator hB_meas.compl).aestronglyMeasurable]
      have hrhs_fin : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t) ≠ ⊤ := by
        simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (hg_nonneg _)] using
          hint_g_pos.hasFiniteIntegral.ne
      have hsub_ray : Set.Ioc (N : ℝ)⁻¹ (1 / 2) ⊆ Set.Ioi (0 : ℝ) :=
        fun _ ht ↦ lt_trans (inv_pos.mpr hN_pos) ht.1
      have hrhs_eq : (2 * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t)).toReal =
          2 * ∫ t in Set.Ioc (N : ℝ)⁻¹ (1 / 2), (4 * (N : ℝ))⁻¹ * t⁻¹ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
          ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ hg_nonneg t)
            hint_g_pos.aestronglyMeasurable]
        congr 1
        have hind_eq : (Set.Ioi (0 : ℝ)).indicator g = g := by
          funext t
          by_cases ht : t ∈ Set.Ioc (N : ℝ)⁻¹ (1 / 2)
          · exact Set.indicator_of_mem (hsub_ray ht) g
          · have hg0 : g t = 0 := Set.indicator_of_notMem ht _
            rw [Set.indicator_apply, hg0, ite_self]
        rw [← integral_indicator measurableSet_Ioi, hind_eq, integral_indicator measurableSet_Ioc]
      have hint_val : ∫ t in Set.Ioc (N : ℝ)⁻¹ (1 / 2), t⁻¹ = Real.log ((N : ℝ) / 2) := by
        rw [← intervalIntegral.integral_of_le hinv_le,
          integral_inv_of_pos (inv_pos.mpr hN_pos) (by norm_num)]
        congr 1
        field_simp [hN_pos.ne']
      have hlog_le : Real.log ((N : ℝ) / 2) ≤ Real.log (N : ℝ) := by
        rw [Real.log_div hN_pos.ne' (by norm_num)]
        linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      calc
        ∫ x in Bᶜ, fejerKernel N x * ‖x‖
            ≤ (2 * ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (g t)).toReal := by
              rw [hlhs_eq]
              exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hrhs_fin) hlint
        _ = 2 * ((4 * (N : ℝ))⁻¹ * ∫ t in Set.Ioc (N : ℝ)⁻¹ (1 / 2), t⁻¹) := by
              rw [hrhs_eq, integral_const_mul]
        _ = 2 * ((4 * (N : ℝ))⁻¹ * Real.log ((N : ℝ) / 2)) := by rw [hint_val]
        _ ≤ 2 * ((4 * (N : ℝ))⁻¹ * Real.log (N : ℝ)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog_le (by positivity)) zero_le_two
        _ = Real.log (N : ℝ) / (2 * (N : ℝ)) := by
              field_simp [hN_pos.ne']
              ring
        _ ≤ Real.log (N : ℝ) / (N : ℝ) := by
              exact div_le_div_of_nonneg_left hlog_nn hN_pos (by linarith)
  calc
    (∫ x in B, fejerKernel N x * ‖x‖) + ∫ x in Bᶜ, fejerKernel N x * ‖x‖
        ≤ (N : ℝ)⁻¹ + Real.log (N : ℝ) / (N : ℝ) := add_le_add hinner houter
    _ = (1 + Real.log (N : ℝ)) / (N : ℝ) := by
          rw [inv_eq_one_div, add_div]

end

end AddCircle

/-! ### 2. Multidimensional Fejér Uniform Approximation for Lipschitz Functions -/

namespace UnitAddTorus

section
open PaperLib.UnitAddTorus

/-- **Real-valued multidimensional Fejér Lipschitz approximation**: for any $L$-Lipschitz
function $f$ on `UnitAddTorus d` ($L \ge 0$) and positive bandwidth $N \ge 1$,
$|f(x) - (K_N * f)(x)| \le L \, |d| \, (1 + \log N) / N$ uniformly in $x$. -/
theorem abs_sub_mFejerConv_le {d : Type*} [Fintype d] {L : ℝ} (hL : 0 ≤ L)
    {f : UnitAddTorus d → ℝ} (hf : f ∈ Metric.lipschitzSet (UnitAddTorus d) L)
    {N : ℕ} (hN : 0 < N) (x : UnitAddTorus d) :
    |f x - mFejerConv (fun _ ↦ N) f x| ≤
      L * (Fintype.card d : ℝ) * ((1 + Real.log (N : ℝ)) / (N : ℝ)) := by
  classical
  have hf_cont : Continuous f := Metric.continuous_of_mem_lipschitzSet hf
  have hN_pos : ∀ _ : d, 0 < N := fun _ ↦ hN
  have hint_conv : Integrable fun y : UnitAddTorus d ↦ mFejerKernel (fun _ ↦ N) y * f (x - y) :=
    ((continuous_mFejerKernel (fun _ ↦ N)).mul
      (hf_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hint_const : Integrable fun y : UnitAddTorus d ↦ mFejerKernel (fun _ ↦ N) y * f x :=
    ((continuous_mFejerKernel (fun _ ↦ N)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint_diff :
      Integrable fun y : UnitAddTorus d ↦ mFejerKernel (fun _ ↦ N) y * |f x - f (x - y)| :=
    ((continuous_mFejerKernel (fun _ ↦ N)).mul
      (continuous_const.sub
        (hf_cont.comp (continuous_const.sub continuous_id))).abs).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hint_coord (i : d) :
      Integrable fun y : UnitAddTorus d ↦ mFejerKernel (fun _ ↦ N) y * ‖y i‖ :=
    ((continuous_mFejerKernel (fun _ ↦ N)).mul
      (continuous_apply i).norm).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_sum :
      Integrable fun y : UnitAddTorus d ↦ mFejerKernel (fun _ ↦ N) y * (L * ∑ i : d, ‖y i‖) :=
    ((continuous_mFejerKernel (fun _ ↦ N)).mul (continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply i).norm))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hdiff_eq :
      f x - mFejerConv (fun _ ↦ N) f x =
        ∫ y : UnitAddTorus d, mFejerKernel (fun _ ↦ N) y * (f x - f (x - y)) := by
    have hfx : f x = ∫ y : UnitAddTorus d, mFejerKernel (fun _ ↦ N) y * f x := by
      rw [integral_mul_const, integral_mFejerKernel hN_pos, one_mul]
    conv_lhs => rw [hfx, mFejerConv_def]
    simp_rw [smul_eq_mul]
    rw [← integral_sub hint_const hint_conv]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    ring
  have hfactor (i : d) :
      ∫ y : UnitAddTorus d, mFejerKernel (fun _ ↦ N) y * ‖y i‖ =
        ∫ u : UnitAddCircle, PaperLib.AddCircle.fejerKernel N u * ‖u‖ := by
    let g : d → UnitAddCircle → ℝ := fun j u ↦
      PaperLib.AddCircle.fejerKernel N u * if j = i then ‖u‖ else 1
    have hfg (y : UnitAddTorus d) :
        mFejerKernel (fun _ ↦ N) y * ‖y i‖ = ∏ j : d, g j (y j) := by
      simp only [g, Finset.prod_mul_distrib, ← mFejerKernel_def, Finset.prod_ite_eq']
      simp
    simp_rw [hfg]
    rw [show (∫ y : UnitAddTorus d, ∏ j : d, g j (y j)) =
          ∫ y : d → UnitAddCircle, ∏ j : d, g j (y j) from rfl,
      integral_fintype_prod_volume_eq_prod g, Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g, hji, PaperLib.AddCircle.integral_fejerKernel hN]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hnorm_sum (y : UnitAddTorus d) : dist x (x - y) ≤ ∑ i : d, ‖y i‖ := by
    rw [dist_eq_norm, sub_sub_cancel, pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    intro i
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (y j)) (Finset.mem_univ i)
  calc
    |f x - mFejerConv (fun _ ↦ N) f x|
        = ‖∫ y : UnitAddTorus d, mFejerKernel (fun _ ↦ N) y * (f x - f (x - y))‖ := by
          rw [hdiff_eq, Real.norm_eq_abs]
    _ ≤ ∫ y : UnitAddTorus d, ‖mFejerKernel (fun _ ↦ N) y * (f x - f (x - y))‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ y : UnitAddTorus d, mFejerKernel (fun _ ↦ N) y * |f x - f (x - y)| := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mFejerKernel_nonneg _ y)]
    _ ≤ ∫ y : UnitAddTorus d, mFejerKernel (fun _ ↦ N) y * (L * ∑ i : d, ‖y i‖) := by
          refine integral_mono hint_diff hint_sum fun y ↦ ?_
          exact mul_le_mul_of_nonneg_left
            ((hf x (x - y)).trans (mul_le_mul_of_nonneg_left (hnorm_sum y) hL))
            (mFejerKernel_nonneg _ y)
    _ = L * ∑ i : d, ∫ y : UnitAddTorus d, mFejerKernel (fun _ ↦ N) y * ‖y i‖ := by
          have hlin (y : UnitAddTorus d) :
              mFejerKernel (fun _ ↦ N) y * (L * ∑ i : d, ‖y i‖) =
                L * ∑ i : d, mFejerKernel (fun _ ↦ N) y * ‖y i‖ := by
            rw [← mul_assoc, mul_comm (mFejerKernel (fun _ ↦ N) y) L, mul_assoc, Finset.mul_sum]
          simp_rw [hlin]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    _ = L * ∑ _i : d, ∫ u : UnitAddCircle, PaperLib.AddCircle.fejerKernel N u * ‖u‖ := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hfactor i
    _ ≤ L * ∑ _i : d, (1 + Real.log (N : ℝ)) / (N : ℝ) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun _ _ ↦ AddCircle.integral_fejerKernel_mul_norm_le hN) hL
    _ = L * (Fintype.card d : ℝ) * ((1 + Real.log (N : ℝ)) / (N : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Complex-valued real-part Fejér Lipschitz approximation**: for any $L$-Lipschitz function
$f : \mathbb{T}^d \to \mathbb{R}$ ($L \ge 0$) and positive bandwidth $N \ge 1$,
$|f(x) - \mathrm{Re}((K_N * f_{\mathbb{C}})(x))| \le L \, |d| \, (1 + \log N) / N$. -/
theorem abs_sub_mFejerConv_re_le {d : Type*} [Fintype d] {L : ℝ} (hL : 0 ≤ L)
    {f : UnitAddTorus d → ℝ} (hf : f ∈ Metric.lipschitzSet (UnitAddTorus d) L)
    {N : ℕ} (hN : 0 < N) (x : UnitAddTorus d) :
    |f x - (mFejerConv (fun _ ↦ N) (fun z ↦ (f z : ℂ)) x).re| ≤
      L * (Fintype.card d : ℝ) * ((1 + Real.log (N : ℝ)) / (N : ℝ)) := by
  have hf_cont : Continuous f := Metric.continuous_of_mem_lipschitzSet hf
  have hint_c :
      Integrable fun y : UnitAddTorus d ↦ mFejerKernel (fun _ ↦ N) y • (f (x - y) : ℂ) :=
    ((continuous_mFejerKernel (fun _ ↦ N)).smul
      (Complex.continuous_ofReal.comp
        (hf_cont.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hre : (mFejerConv (fun _ ↦ N) (fun z ↦ (f z : ℂ)) x).re =
      mFejerConv (fun _ ↦ N) f x := by
    rw [mFejerConv_def, mFejerConv_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [Complex.real_smul, smul_eq_mul]
  rw [hre]
  exact abs_sub_mFejerConv_le hL hf hN x

end

end UnitAddTorus

/-! ### 3. Elementary Parseval Finite-Difference Gradient Bound -/

namespace UnitAddTorus

/-- **Finite-difference Parseval $L^2$ gradient bound**: for any $L$-Lipschitz function
$f : \mathbb{T}^d \to \mathbb{R}$ ($L \ge 0$), every finite set $S \subseteq \mathbb{Z}^d$ of
frequencies, and every coordinate $r \in d$,
$\sum_{k \in S} k_r^2 \|\widehat{f}(k)\|^2 \le (L / (2\pi))^2$. -/
theorem sum_sq_mul_norm_mFourierCoeff_sq_le {d : Type*} [Fintype d] {L : ℝ} (hL : 0 ≤ L)
    {f : UnitAddTorus d → ℝ} (hf : f ∈ Metric.lipschitzSet (UnitAddTorus d) L)
    (S : Finset (d → ℤ)) (r : d) :
    ∑ k ∈ S, ((k r : ℝ) ^ 2 * ‖mFourierCoeff (fun z ↦ (f z : ℂ)) k‖ ^ 2) ≤
      (L / (2 * Real.pi)) ^ 2 := by
  classical
  have hf_cont : Continuous f := Metric.continuous_of_mem_lipschitzSet hf
  let fC : UnitAddTorus d → ℂ := fun z ↦ (f z : ℂ)
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf_cont
  let e : ℝ → UnitAddTorus d := fun h ↦ Pi.single r (h : UnitAddCircle)
  have he_norm {h : ℝ} (hh : 0 ≤ h) : ‖e h‖ ≤ h := by
    rw [Pi.norm_single, AddCircle.norm_eq, inv_one, one_mul]
    simpa [abs_of_nonneg hh] using round_le h 0
  have he_mFourier (k : d → ℤ) (h : ℝ) :
      mFourier k (e h) = Complex.exp (2 * Real.pi * Complex.I * (k r : ℂ) * h) := by
    rw [mFourier, ContinuousMap.coe_mk, Finset.prod_eq_single r]
    · simp only [e, Pi.single_eq_same, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
    · intro i _ hir
      simp [e, Pi.single_eq_of_ne hir]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  have hstep {h : ℝ} (hh : 0 < h) :
      ∑ k ∈ S, ‖Complex.exp (2 * Real.pi * Complex.I * (k r : ℂ) * h) - 1‖ ^ 2 / h ^ 2 *
          ‖mFourierCoeff fC k‖ ^ 2 ≤ L ^ 2 := by
    let gFun : UnitAddTorus d → ℂ := fun z ↦ fC (z + e h) - fC z
    have hg_cont : Continuous gFun :=
      (hfC_cont.comp (continuous_id.add continuous_const)).sub hfC_cont
    let gMap : C(UnitAddTorus d, ℂ) := ⟨gFun, hg_cont⟩
    let μ : Measure (UnitAddTorus d) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
    have hμ : (volume : Measure (UnitAddTorus d)) = μ :=
      TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
    let gLp : Lp ℂ 2 μ := gMap.toLp 2 μ ℂ
    have hcoeff (k : d → ℤ) :
        mFourierCoeff gLp k =
          (Complex.exp (2 * Real.pi * Complex.I * (k r : ℂ) * h) - 1) * mFourierCoeff fC k := by
      have hm : mFourierCoeff gLp k = mFourierCoeff gMap k := mFourierCoeff_toLp gMap k
      rw [hm]
      have h1 : Integrable (fun z ↦ fC (z + e h)) :=
        (hfC_cont.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have h2 : Integrable (fun z ↦ -fC z) :=
        hfC_cont.neg.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hsplit : (gMap : UnitAddTorus d → ℂ) = (fun z ↦ fC (z + e h)) + fun z ↦ -fC z := by
        ext z
        simp [gMap, gFun, sub_eq_add_neg]
      rw [hsplit, mFourierCoeff_add h1 h2, mFourierCoeff_comp_add fC (e h) k,
        show (fun z ↦ -fC z) = (-1 : ℂ) • fC by ext z; simp, mFourierCoeff_smul,
        he_mFourier k h, smul_eq_mul]
      ring
    have hbessel : ∑ k ∈ S, ‖mFourierCoeff gLp k‖ ^ 2 ≤ ∫ z : UnitAddTorus d, ‖gLp z‖ ^ 2 ∂μ :=
      sum_le_hasSum S (fun k _ ↦ sq_nonneg _) (hasSum_sq_mFourierCoeff gLp)
    have hint_g : ∫ z : UnitAddTorus d, ‖gLp z‖ ^ 2 ∂μ ≤ (L * h) ^ 2 := by
      have hae_fn : (gLp : UnitAddTorus d → ℂ) =ᵐ[μ] gMap :=
        ContinuousMap.coeFn_toLp (E := ℂ) μ gMap
      have hae : (fun z : UnitAddTorus d ↦ ‖gLp z‖ ^ 2) =ᵐ[μ]
          fun z : UnitAddTorus d ↦ ‖gFun z‖ ^ 2 := by
        filter_upwards [hae_fn] with z hz
        rw [hz]
        rfl
      rw [integral_congr_ae hae, ← hμ]
      have hint_l : Integrable fun z : UnitAddTorus d ↦ ‖gFun z‖ ^ 2 :=
        (hg_cont.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      calc
        ∫ z : UnitAddTorus d, ‖gFun z‖ ^ 2
            ≤ ∫ _ : UnitAddTorus d, (L * h) ^ 2 := by
              refine integral_mono hint_l (integrable_const _) fun z ↦ ?_
              have hpt : ‖gFun z‖ ≤ L * h := by
                have hdist : dist (z + e h) z ≤ h := by
                  rw [dist_eq_norm, add_sub_cancel_left]
                  exact he_norm hh.le
                have hlip_z : |f (z + e h) - f z| ≤ L * h :=
                  (hf (z + e h) z).trans (mul_le_mul_of_nonneg_left hdist hL)
                simpa [gFun, fC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                  using hlip_z
              exact pow_le_pow_left₀ (norm_nonneg _) hpt 2
        _ = (L * h) ^ 2 := by simp [probReal_univ]
    have hdiv := div_le_div_of_nonneg_right (hbessel.trans hint_g) (sq_nonneg h)
    rw [Finset.sum_div, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hh.ne')] at hdiv
    refine hdiv.trans_eq' ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k, norm_mul, mul_pow, mul_div_right_comm]
  have htend_term (k : d → ℤ) :
      Tendsto (fun h : ℝ ↦
          ‖Complex.exp (2 * Real.pi * Complex.I * (k r : ℂ) * h) - 1‖ ^ 2 / h ^ 2 *
            ‖mFourierCoeff fC k‖ ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 * Real.pi) ^ 2 * (k r : ℝ) ^ 2 * ‖mFourierCoeff fC k‖ ^ 2)) := by
    let c : ℂ := 2 * Real.pi * Complex.I * (k r : ℂ)
    have hderiv : HasDerivAt (fun h : ℝ ↦ Complex.exp (c * (h : ℂ))) c 0 := by
      have hlin : HasDerivAt (fun h : ℝ ↦ c * (h : ℂ)) c 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul c
      simpa [c] using hlin.cexp
    have hslope := hderiv.tendsto_slope_zero_right
    have hnorm_sq : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (Complex.exp (c * (h : ℂ)) - 1)‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖c‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto c).comp (by simpa using hslope)
    have hlim_val : ‖c‖ ^ 2 = (2 * Real.pi) ^ 2 * (k r : ℝ) ^ 2 := by
      have hc_norm : ‖c‖ = 2 * Real.pi * |(k r : ℝ)| := by
        simp [c, abs_of_pos Real.pi_pos]
      rw [hc_norm, mul_pow, sq_abs]
    rw [hlim_val] at hnorm_sq
    refine (hnorm_sq.mul_const (‖mFourierCoeff fC k‖ ^ 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_pos : 0 < h := hh
    rw [Complex.real_smul, Complex.ofReal_inv, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hh_pos.le, inv_mul_eq_div, div_pow]
  have htend_sum :
      Tendsto (fun h : ℝ ↦ ∑ k ∈ S,
          ‖Complex.exp (2 * Real.pi * Complex.I * (k r : ℂ) * h) - 1‖ ^ 2 / h ^ 2 *
            ‖mFourierCoeff fC k‖ ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 * Real.pi) ^ 2 * ∑ k ∈ S, (k r : ℝ) ^ 2 * ‖mFourierCoeff fC k‖ ^ 2)) := by
    have hsum := tendsto_finsetSum S fun k _ ↦ htend_term k
    refine hsum.trans_eq (congrArg 𝓝 ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hle_prod : (2 * Real.pi) ^ 2 * ∑ k ∈ S, (k r : ℝ) ^ 2 * ‖mFourierCoeff fC k‖ ^ 2 ≤ L ^ 2 :=
    le_of_tendsto htend_sum (eventually_nhdsWithin_of_forall fun h hh ↦ hstep hh)
  rw [div_pow]
  exact (le_div_iff₀' (sq_pos_of_pos (mul_pos zero_lt_two Real.pi_pos))).mpr hle_prod

end UnitAddTorus

/-! ### 4. Rademacher $L^2$ Orthogonality, 2D Lattice Sums, and Torus Complexity Bounds -/

namespace ProbabilityTheory

private lemma expect_fin_units_classical {n : ℕ} (g : (Fin n → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin n); 𝔼 ε : Fin n → ℤˣ, g ε) = 𝔼 ε : Fin n → ℤˣ, g ε :=
  congrArg (fun s : Finset (Fin n → ℤˣ) ↦ s.expect g) (by ext; simp)

private lemma expect_le_sqrt_expect_sq {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) : 𝔼 i, g i ≤ √(𝔼 i, g i ^ 2) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_nn : 0 ≤ 𝔼 i, g i := Finset.expect_nonneg fun i _ ↦ hg i
  have hsq : (𝔼 i, g i) ^ 2 ≤ 𝔼 i, g i ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
      div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) g
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    calc
      (∑ i : ι, g i) ^ 2 * (Fintype.card ι : ℝ)
          ≤ ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2) * (Fintype.card ι : ℝ) :=
            mul_le_mul_of_nonneg_right hcs hcard_pos.le
      _ = (∑ i : ι, g i ^ 2) * (Fintype.card ι : ℝ) ^ 2 := by ring
  calc
    𝔼 i, g i = √((𝔼 i, g i) ^ 2) := (Real.sqrt_sq hexp_nn).symm
    _ ≤ √(𝔼 i, g i ^ 2) := Real.sqrt_le_sqrt hsq

private lemma expect_norm_sum_rademacher_sq {n : ℕ} (v : Fin n → ℂ) :
    𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ((ε i : ℤ) : ℂ) * v i‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hpt (ε : Fin n → ℤˣ) :
      ‖∑ i : Fin n, ((ε i : ℤ) : ℂ) * v i‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * (v i * conj (v j)).re := by
    let w : ℂ := ∑ i : Fin n, ((ε i : ℤ) : ℂ) * v i
    have hconj : conj w = ∑ j : Fin n, ((ε j : ℤ) : ℂ) * conj (v j) := by
      simp [w, map_sum, map_mul]
    have hnormSq : ‖w‖ ^ 2 = (w * conj w).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnormSq]
    have hprod : w * conj w =
        ∑ i : Fin n, ∑ j : Fin n,
          (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) : ℂ) * (v i * conj (v j)) := by
      rw [show w = ∑ i : Fin n, ((ε i : ℤ) : ℂ) * v i from rfl, hconj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hprod, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  simp_rw [hpt, Finset.expect_sum_comm, ← Finset.expect_mul]
  have horth (i j : Fin n) :
      (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      have hsq : ∀ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      simp [hsq, Finset.expect_const Finset.univ_nonempty]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      let swap : (Fin n → ℤˣ) → (Fin n → ℤˣ) := fun ε ↦ Function.update ε i (-ε i)
      let e : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
        { toFun := swap
          invFun := swap
          left_inv := fun ε ↦ by
            ext k
            by_cases hk : k = i
            · subst hk; simp [swap]
            · simp [swap, hk]
          right_inv := fun ε ↦ by
            ext k
            by_cases hk : k = i
            · subst hk; simp [swap]
            · simp [swap, hk] }
      have hflip :
          (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
            -(𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
        calc
          𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)
              = 𝔼 ε : Fin n → ℤˣ, ((e ε i : ℤ) : ℝ) * ((e ε j : ℤ) : ℝ) :=
                (Fintype.expect_equiv e _ _ fun _ ↦ rfl).symm
          _ = 𝔼 ε : Fin n → ℤˣ, -(((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
                refine Finset.expect_congr rfl fun ε _ ↦ ?_
                have hji : j ≠ i := Ne.symm hij
                simp [e, swap, hji, neg_mul]
          _ = -(𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
                rw [← Finset.expect_neg_distrib]
      linarith
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [horth i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro j _ hji
    rw [horth i j, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_inv_sq_torus_fin_two_le (n : ℕ) :
    ∑ k ∈ (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0,
        ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹ ≤
      8 * (1 + Real.log (n : ℝ)) := by
  let Q : Finset (Fin 2 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0
  let shell (m : ℕ) : Finset (Fin 2 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
      fun k ↦ max (k 0).natAbs (k 1).natAbs = m
  have hQ_sub : Q ⊆ (Finset.Icc 1 n).biUnion shell := by
    intro k hk
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk_box := Fintype.mem_piFinset.mp (Finset.mem_erase.mp hk).2
    let m : ℕ := max (k 0).natAbs (k 1).natAbs
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have h0 : (k 0).natAbs = 0 := Nat.le_zero.mp (hm_eq ▸ le_max_left _ _)
      have h1 : (k 1).natAbs = 0 := Nat.le_zero.mp (hm_eq ▸ le_max_right _ _)
      apply hk_ne
      ext i
      fin_cases i
      · exact Int.natAbs_eq_zero.mp h0
      · exact Int.natAbs_eq_zero.mp h1
    have hm_le : m ≤ n := by
      refine max_le ?_ ?_
      · have hk0 := Finset.mem_Icc.mp (hk_box 0)
        omega
      · have hk1 := Finset.mem_Icc.mp (hk_box 1)
        omega
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩⟩
    have hki : (k i).natAbs ≤ m := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdisj : (Finset.Icc 1 n : Set ℕ).Pairwise (Function.onFun Disjoint shell) := by
    intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
    exact (Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2
  have hshell_card (m : ℕ) (hm : 1 ≤ m) : (shell m).card ≤ 8 * m := by
    let emb : (Fin 2 → ℤ) ↪ ℤ × ℤ :=
      ⟨fun k ↦ (k 0, k 1), fun a b hab ↦ by
        ext i
        fin_cases i
        · exact congrArg Prod.fst hab
        · exact congrArg Prod.snd hab⟩
    let A : Finset (ℤ × ℤ) := ({(m : ℤ), -(m : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)
    let B : Finset (ℤ × ℤ) :=
      Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ) ×ˢ ({(m : ℤ), -(m : ℤ)} : Finset ℤ)
    have hmap_sub : (shell m).map emb ⊆ A ∪ B := by
      rintro ⟨a, b⟩ hab
      obtain ⟨k, hk, hpair⟩ := Finset.mem_map.mp hab
      have hka : k 0 = a := congrArg Prod.fst hpair
      have hkb : k 1 = b := congrArg Prod.snd hpair
      have hbox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hk).1
      have hmax : max (k 0).natAbs (k 1).natAbs = m := (Finset.mem_filter.mp hk).2
      have ha_bd := Finset.mem_Icc.mp (hka ▸ hbox 0)
      have hb_bd := Finset.mem_Icc.mp (hkb ▸ hbox 1)
      rw [hka, hkb] at hmax
      by_cases ha_eq : a.natAbs = m
      · refine Finset.mem_union_left B (Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr hb_bd⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have ha_lt : a.natAbs < m := lt_of_le_of_ne (hmax ▸ le_max_left _ _) ha_eq
        have hb_eq : b.natAbs = m := by omega
        refine Finset.mem_union_right A (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩)
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
    have hA_card : A.card ≤ 2 * (2 * m + 1) := by
      rw [Finset.card_product]
      refine Nat.mul_le_mul Finset.card_le_two ?_
      rw [Int.card_Icc]
      omega
    have hB_card : B.card ≤ (2 * m - 1) * 2 := by
      rw [Finset.card_product]
      refine Nat.mul_le_mul ?_ Finset.card_le_two
      rw [Int.card_Icc]
      omega
    calc
      (shell m).card = ((shell m).map emb).card := (Finset.card_map emb).symm
      _ ≤ (A ∪ B).card := Finset.card_le_card hmap_sub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ 2 * (2 * m + 1) + (2 * m - 1) * 2 := Nat.add_le_add hA_card hB_card
      _ = 8 * m := by omega
  have hshell_sum (m : ℕ) (hm : 1 ≤ m) :
      ∑ k ∈ shell m, ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹ ≤ 8 * (m : ℝ)⁻¹ := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hpt : ∀ k ∈ shell m, ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹ ≤ ((m : ℝ) ^ 2)⁻¹ := by
      intro k hk
      have hmax : max (k 0).natAbs (k 1).natAbs = m := (Finset.mem_filter.mp hk).2
      have hsq_ge : (m : ℝ) ^ 2 ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
        rcases le_total (k 0).natAbs (k 1).natAbs with h01 | h10
        · have hk1 : (k 1).natAbs = m := by omega
          have h1 : ((k 1).natAbs : ℝ) ^ 2 = (k 1 : ℝ) ^ 2 := by
            have h1z : ((k 1).natAbs : ℤ) = k 1 ∨ ((k 1).natAbs : ℤ) = -k 1 := by omega
            rcases h1z with h | h
            · rw [← Int.cast_natCast, h]
            · rw [← Int.cast_natCast, h, Int.cast_neg, neg_sq]
          have hk1_sq : (m : ℝ) ^ 2 = (k 1 : ℝ) ^ 2 := by simpa [hk1] using h1
          linarith [sq_nonneg (k 0 : ℝ)]
        · have hk0 : (k 0).natAbs = m := by omega
          have h0 : ((k 0).natAbs : ℝ) ^ 2 = (k 0 : ℝ) ^ 2 := by
            have h0z : ((k 0).natAbs : ℤ) = k 0 ∨ ((k 0).natAbs : ℤ) = -k 0 := by omega
            rcases h0z with h | h
            · rw [← Int.cast_natCast, h]
            · rw [← Int.cast_natCast, h, Int.cast_neg, neg_sq]
          have hk0_sq : (m : ℝ) ^ 2 = (k 0 : ℝ) ^ 2 := by simpa [hk0] using h0
          linarith [sq_nonneg (k 1 : ℝ)]
      exact inv_anti₀ (sq_pos_of_pos hm_pos) hsq_ge
    calc
      ∑ k ∈ shell m, ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹
          ≤ ∑ _k ∈ shell m, ((m : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hpt
      _ = ((shell m).card : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by simp
      _ ≤ (8 * (m : ℝ)) * ((m : ℝ) ^ 2)⁻¹ := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hshell_card m hm) (by positivity)
      _ = 8 * (m : ℝ)⁻¹ := by
            field_simp [hm_pos.ne']
  have hharm : (∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹) ≤ 1 + Real.log (n : ℝ) := by
    have h := harmonic_le_one_add_log n
    simpa [harmonic_eq_sum_Icc] using h
  calc
    ∑ k ∈ Q, ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ (Finset.Icc 1 n).biUnion shell, ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ by positivity
    _ = ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ shell m, ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)⁻¹ :=
          Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ Finset.Icc 1 n, 8 * (m : ℝ)⁻¹ :=
          Finset.sum_le_sum fun m hm ↦ hshell_sum m (Finset.mem_Icc.mp hm).1
    _ = 8 * ∑ m ∈ Finset.Icc 1 n, (m : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * (1 + Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hharm (by norm_num)

private lemma hasCountablePointwiseDense_lipschitzBoundedBySet (d : Type*) [Fintype d]
    (L B : ℝ) :
    HasCountablePointwiseDense (Metric.lipschitzBoundedBySet (UnitAddTorus d) L B) := by
  let ℱ := Metric.lipschitzBoundedBySet (UnitAddTorus d) L B
  let S : Set C(UnitAddTorus d, ℝ) := {g | (g : UnitAddTorus d → ℝ) ∈ ℱ}
  let Φ : C(UnitAddTorus d, ℝ) → UnitAddTorus d → ℝ := fun g ↦ g
  have himg : Φ '' S = ℱ := by
    ext f
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · have hf_cont : Continuous f := Metric.continuous_of_mem_lipschitzSet hf.2
      exact ⟨⟨f, hf_cont⟩, hf, rfl⟩
  change HasCountablePointwiseDense ℱ
  rw [← himg]
  exact hasCountablePointwiseDense_image_of_continuous S Φ fun x ↦ continuous_eval_const x

/-- **Fourier–Fejér empirical Rademacher complexity bound on the 2-torus**: for every
$L \ge 0$, $B \ge 0$, sample size $n \ge 1$, and sample $x : \mathrm{Fin}\,n \to \mathbb{T}^2$,
the two-sided empirical Rademacher complexity of
`Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B` is at most
$12 (B + L \sqrt{1 + \log n}) / \sqrt{n}$. -/
theorem absEmpiricalRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddTorus (Fin 2)) :
    absEmpiricalRademacherComplexity
        (Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B) x ≤
      12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ) := by
  classical
  let ℱ : Set (UnitAddTorus (Fin 2) → ℝ) :=
    Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B
  have h0_mem : (0 : UnitAddTorus (Fin 2) → ℝ) ∈ ℱ :=
    Metric.zero_mem_lipschitzBoundedBySet hL hB
  have hℱ_ne : ℱ.Nonempty := ⟨0, h0_mem⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog1_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hlog1_le_n : 1 + Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hsqrt_le : √(1 + Real.log (n : ℝ)) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hlog1_le_n
  let Q : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hQ0 : (0 : Fin 2 → ℤ) ∈ Q :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨by simp, by simp⟩
  let Q' : Finset (Fin 2 → ℤ) := Q.erase 0
  let A : (Fin 2 → ℤ) → ℝ := fun k ↦ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2
  have hA_pos : ∀ k ∈ Q', 0 < A k := fun k hk ↦ by
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have h01 : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hk_ne
      ext i
      fin_cases i <;> simp [h]
    rcases h01 with h0 | h1
    · have hk0 : (0 : ℝ) < (k 0 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h0)
      linarith [sq_nonneg (k 1 : ℝ)]
    · have hk1 : (0 : ℝ) < (k 1 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h1)
      linarith [sq_nonneg (k 0 : ℝ)]
  let rad0 : (Fin n → ℤˣ) → ℝ := fun ε ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ)|
  let radMode : (Fin n → ℤˣ) → (Fin 2 → ℤ) → ℂ := fun ε k ↦
    ((n : ℝ)⁻¹ : ℂ) * ∑ i : Fin n, ((ε i : ℤ) : ℂ) * UnitAddTorus.mFourier k (x i)
  let tailErr : (Fin n → ℤˣ) → ℝ :=
    fun ε ↦ √(∑ k ∈ Q', (A k)⁻¹ * ‖radMode ε k‖ ^ 2)
  have hpt (ε : Fin n → ℤˣ) {f : UnitAddTorus (Fin 2) → ℝ} (hf : f ∈ ℱ) :
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)| ≤
        2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) + B * rad0 ε +
          √2 * (L / (2 * Real.pi)) * tailErr ε := by
    have hf_bdd : ∀ z, |f z| ≤ B := hf.1
    have hf_lip : f ∈ Metric.lipschitzSet (UnitAddTorus (Fin 2)) L := hf.2
    have hf_cont : Continuous f := Metric.continuous_of_mem_lipschitzSet hf_lip
    let fC : UnitAddTorus (Fin 2) → ℂ := fun z ↦ (f z : ℂ)
    have hfC_int : Integrable fC :=
      (Complex.continuous_ofReal.comp hf_cont).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    let P : UnitAddTorus (Fin 2) → ℝ :=
      fun z ↦ (PaperLib.UnitAddTorus.mFejerConv (fun _ ↦ n) fC z).re
    have happrox : ∀ i : Fin n, |f (x i) - P (x i)| ≤
        2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) := fun i ↦ by
      have h := UnitAddTorus.abs_sub_mFejerConv_re_le hL hf_lip hn (x i)
      rw [Fintype.card_fin] at h
      exact h.trans_eq (by push_cast; ring)
    have hterm1 : |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - P (x i))| ≤
        2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc
        (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - P (x i))|
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * (f (x i) - P (x i))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              have hε_abs : |((ε i : ℤ) : ℝ)| = 1 := by
                rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
              rw [abs_mul, hε_abs, one_mul]
              exact happrox i
        _ = 2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) := by
              simp [hn_pos.ne']
    have hP_exp (i : Fin n) :
        P (x i) = (∑ k ∈ Q, (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
          UnitAddTorus.mFourierCoeff fC k * UnitAddTorus.mFourier k (x i)).re := by
      dsimp only [P]
      rw [PaperLib.UnitAddTorus.mFejerConv_eq_sum_mBartlettWeight_mFourierCoeff
        hfC_int (fun _ ↦ n) (x i)]
    have hre_sum :
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * P (x i) =
          (∑ k ∈ Q, (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
            UnitAddTorus.mFourierCoeff fC k * radMode ε k).re := by
      simp_rw [hP_exp]
      have hterm (i : Fin n) :
          (n : ℝ)⁻¹ * (((ε i : ℤ) : ℝ) *
              (∑ k ∈ Q, (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
                UnitAddTorus.mFourierCoeff fC k * UnitAddTorus.mFourier k (x i)).re) =
            (∑ k ∈ Q, ((n : ℝ)⁻¹ : ℂ) * ((ε i : ℤ) : ℂ) *
              ((PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
                UnitAddTorus.mFourierCoeff fC k * UnitAddTorus.mFourier k (x i))).re := by
        rw [← mul_assoc, ← Complex.re_ofReal_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      have hcomm :
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
              (∑ k ∈ Q, (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
                UnitAddTorus.mFourierCoeff fC k * UnitAddTorus.mFourier k (x i)).re =
            (∑ i : Fin n, ∑ k ∈ Q,
              ((n : ℝ)⁻¹ : ℂ) * ((ε i : ℤ) : ℂ) *
                ((PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
                  UnitAddTorus.mFourierCoeff fC k * UnitAddTorus.mFourier k (x i))).re := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hterm i, Complex.re_sum]
      rw [hcomm, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [radMode, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hterm2 :
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * P (x i)| ≤
          B * rad0 ε + √2 * (L / (2 * Real.pi)) * tailErr ε := by
      rw [hre_sum]
      have hnorm : |(∑ k ∈ Q, (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
          UnitAddTorus.mFourierCoeff fC k * radMode ε k).re| ≤
          ‖∑ k ∈ Q, (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
            UnitAddTorus.mFourierCoeff fC k * radMode ε k‖ :=
        Complex.abs_re_le_norm _
      have hsplit :
          ‖∑ k ∈ Q, (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
              UnitAddTorus.mFourierCoeff fC k * radMode ε k‖ ≤
            ‖(PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) (0 : Fin 2 → ℤ) : ℂ) *
                UnitAddTorus.mFourierCoeff fC 0 * radMode ε 0‖ +
              ‖∑ k ∈ Q', (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
                UnitAddTorus.mFourierCoeff fC k * radMode ε k‖ := by
        rw [← Finset.add_sum_erase Q _ hQ0]
        exact norm_add_le _ _
      have hk0 :
          ‖(PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) (0 : Fin 2 → ℤ) : ℂ) *
              UnitAddTorus.mFourierCoeff fC 0 * radMode ε 0‖ ≤ B * rad0 ε := by
        have hw0 :
            PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) (0 : Fin 2 → ℤ) = 1 :=
          PaperLib.UnitAddTorus.mBartlettWeight_zero_right fun _ ↦ hn
        have hc0 : ‖UnitAddTorus.mFourierCoeff fC 0‖ ≤ B :=
          TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ by simpa [fC] using hf_bdd z) 0
        have hr0 : ‖radMode ε 0‖ = rad0 ε := by
          have hsum_eq : (∑ i : Fin n, ((ε i : ℤ) : ℂ) * UnitAddTorus.mFourier 0 (x i)) =
              Complex.ofReal (∑ i : Fin n, ((ε i : ℤ) : ℝ)) := by
            rw [Complex.ofReal_sum]
            simp [UnitAddTorus.mFourier_zero]
          dsimp only [radMode, rad0]
          rw [hsum_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.norm_real,
            Real.norm_eq_abs]
        rw [hw0, Complex.ofReal_one, one_mul, norm_mul, hr0]
        exact mul_le_mul_of_nonneg_right hc0 (abs_nonneg _)
      have hk_tail :
          ‖∑ k ∈ Q', (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
              UnitAddTorus.mFourierCoeff fC k * radMode ε k‖ ≤
            √2 * (L / (2 * Real.pi)) * tailErr ε := by
        have htri :
            ‖∑ k ∈ Q', (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
                UnitAddTorus.mFourierCoeff fC k * radMode ε k‖ ≤
              ∑ k ∈ Q', ‖UnitAddTorus.mFourierCoeff fC k‖ * ‖radMode ε k‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (PaperLib.UnitAddTorus.mBartlettWeight_nonneg _ _)]
          calc
            PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k *
                ‖UnitAddTorus.mFourierCoeff fC k‖ * ‖radMode ε k‖
                ≤ 1 * ‖UnitAddTorus.mFourierCoeff fC k‖ * ‖radMode ε k‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (PaperLib.UnitAddTorus.mBartlettWeight_le_one _ _) (norm_nonneg _))
                    (norm_nonneg _)
            _ = ‖UnitAddTorus.mFourierCoeff fC k‖ * ‖radMode ε k‖ := by rw [one_mul]
        let u : (Fin 2 → ℤ) → ℝ := fun k ↦ √(A k) * ‖UnitAddTorus.mFourierCoeff fC k‖
        let v : (Fin 2 → ℤ) → ℝ := fun k ↦ (√(A k))⁻¹ * ‖radMode ε k‖
        have huv :
            ∑ k ∈ Q', ‖UnitAddTorus.mFourierCoeff fC k‖ * ‖radMode ε k‖ =
              ∑ k ∈ Q', u k * v k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hs_ne : √(A k) ≠ 0 := (Real.sqrt_pos.mpr (hA_pos k hk)).ne'
          dsimp only [u, v]
          rw [mul_assoc, mul_left_comm ‖UnitAddTorus.mFourierCoeff fC k‖,
            ← mul_assoc √(A k), mul_inv_cancel₀ hs_ne, one_mul]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Q' u v
        have hsum_nn : 0 ≤ ∑ k ∈ Q', u k * v k :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
            (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
        have hu_sq : ∑ k ∈ Q', u k ^ 2 ≤ 2 * (L / (2 * Real.pi)) ^ 2 := by
          have h0 := UnitAddTorus.sum_sq_mul_norm_mFourierCoeff_sq_le hL hf_lip Q' 0
          have h1 := UnitAddTorus.sum_sq_mul_norm_mFourierCoeff_sq_le hL hf_lip Q' 1
          calc
            ∑ k ∈ Q', u k ^ 2
                = ∑ k ∈ Q', (A k * ‖UnitAddTorus.mFourierCoeff fC k‖ ^ 2) := by
                  refine Finset.sum_congr rfl fun k hk ↦ ?_
                  dsimp only [u]
                  rw [mul_pow, Real.sq_sqrt (hA_pos k hk).le]
            _ = (∑ k ∈ Q', (k 0 : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff fC k‖ ^ 2) +
                  ∑ k ∈ Q', (k 1 : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff fC k‖ ^ 2 := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  dsimp only [A]
                  ring
            _ ≤ (L / (2 * Real.pi)) ^ 2 + (L / (2 * Real.pi)) ^ 2 := add_le_add h0 h1
            _ = 2 * (L / (2 * Real.pi)) ^ 2 := by ring
        have hv_sq : ∑ k ∈ Q', v k ^ 2 = tailErr ε ^ 2 := by
          have hnn : 0 ≤ ∑ k ∈ Q', (A k)⁻¹ * ‖radMode ε k‖ ^ 2 :=
            Finset.sum_nonneg fun k hk ↦ mul_nonneg (inv_nonneg.mpr (hA_pos k hk).le) (sq_nonneg _)
          rw [Real.sq_sqrt hnn]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          dsimp only [v]
          rw [mul_pow, inv_pow, Real.sq_sqrt (hA_pos k hk).le]
        have hsqrt_u : √(∑ k ∈ Q', u k ^ 2) ≤ √2 * (L / (2 * Real.pi)) := by
          calc
            √(∑ k ∈ Q', u k ^ 2) ≤ √(2 * (L / (2 * Real.pi)) ^ 2) := Real.sqrt_le_sqrt hu_sq
            _ = √2 * √((L / (2 * Real.pi)) ^ 2) := Real.sqrt_mul zero_le_two _
            _ = √2 * (L / (2 * Real.pi)) := by
                  rw [Real.sqrt_sq (div_nonneg hL (by positivity))]
        have hsqrt_v : √(∑ k ∈ Q', v k ^ 2) = tailErr ε := by
          rw [hv_sq, Real.sqrt_sq (Real.sqrt_nonneg _)]
        calc
          ‖∑ k ∈ Q', (PaperLib.UnitAddTorus.mBartlettWeight (fun _ : Fin 2 ↦ n) k : ℂ) *
              UnitAddTorus.mFourierCoeff fC k * radMode ε k‖
              ≤ ∑ k ∈ Q', u k * v k := htri.trans_eq huv
          _ = √((∑ k ∈ Q', u k * v k) ^ 2) := (Real.sqrt_sq hsum_nn).symm
          _ ≤ √((∑ k ∈ Q', u k ^ 2) * ∑ k ∈ Q', v k ^ 2) := Real.sqrt_le_sqrt hcs
          _ = √(∑ k ∈ Q', u k ^ 2) * √(∑ k ∈ Q', v k ^ 2) :=
                Real.sqrt_mul (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) _
          _ ≤ (√2 * (L / (2 * Real.pi))) * tailErr ε := by
                rw [hsqrt_v]
                exact mul_le_mul_of_nonneg_right hsqrt_u (Real.sqrt_nonneg _)
      exact (hnorm.trans hsplit).trans (add_le_add hk0 hk_tail)
    calc
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|
          = |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - P (x i)) +
              (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * P (x i)| := by
            congr 1
            rw [← mul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (f (x i) - P (x i))| +
            |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * P (x i)| := abs_add_le _ _
      _ ≤ 2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) +
            (B * rad0 ε + √2 * (L / (2 * Real.pi)) * tailErr ε) :=
          add_le_add hterm1 hterm2
      _ = 2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) + B * rad0 ε +
            √2 * (L / (2 * Real.pi)) * tailErr ε := by ring
  have hsup (ε : Fin n → ℤˣ) :
      sSup ((fun f : UnitAddTorus (Fin 2) → ℝ ↦
          |((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ) ≤
        2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) + B * rad0 ε +
          √2 * (L / (2 * Real.pi)) * tailErr ε := by
    refine csSup_le (hℱ_ne.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    simpa [Fintype.card_fin] using hpt ε hf
  have hexp_rad0 : 𝔼 ε : Fin n → ℤˣ, rad0 ε ≤ 1 / √(n : ℝ) := by
    have hsq : 𝔼 ε : Fin n → ℤˣ, rad0 ε ^ 2 = (n : ℝ)⁻¹ := by
      have hsq_eq : ∀ ε : Fin n → ℤˣ,
          rad0 ε ^ 2 = (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, ((ε i : ℤ) : ℂ) * (1 : ℂ)‖ ^ 2 := fun ε ↦ by
        have hnorm_sum : ‖∑ i : Fin n, ((ε i : ℤ) : ℂ) * (1 : ℂ)‖ =
            |∑ i : Fin n, ((ε i : ℤ) : ℝ)| := by
          have hsum_c : (∑ i : Fin n, ((ε i : ℤ) : ℂ) * (1 : ℂ)) =
              Complex.ofReal (∑ i : Fin n, ((ε i : ℤ) : ℝ)) := by
            rw [Complex.ofReal_sum]
            simp
          rw [hsum_c, Complex.norm_real, Real.norm_eq_abs]
        dsimp only [rad0]
        rw [hnorm_sum, abs_mul, mul_pow, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), sq_abs]
      simp_rw [hsq_eq, ← Finset.mul_expect, expect_norm_sum_rademacher_sq]
      simp only [norm_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hn_pos.ne']
    calc
      𝔼 ε : Fin n → ℤˣ, rad0 ε ≤ √(𝔼 ε : Fin n → ℤˣ, rad0 ε ^ 2) :=
        expect_le_sqrt_expect_sq rad0 fun _ ↦ abs_nonneg _
      _ = √((n : ℝ)⁻¹) := by rw [hsq]
      _ = 1 / √(n : ℝ) := by rw [Real.sqrt_inv, one_div]
  have hexp_tail : 𝔼 ε : Fin n → ℤˣ, tailErr ε ≤
      √(8 * (1 + Real.log (n : ℝ))) / √(n : ℝ) := by
    have hsq : 𝔼 ε : Fin n → ℤˣ, tailErr ε ^ 2 ≤
        8 * (1 + Real.log (n : ℝ)) * (n : ℝ)⁻¹ := by
      have hsq_eq : ∀ ε : Fin n → ℤˣ,
          tailErr ε ^ 2 = ∑ k ∈ Q', (A k)⁻¹ * ‖radMode ε k‖ ^ 2 := fun ε ↦
        Real.sq_sqrt (Finset.sum_nonneg fun k hk ↦
          mul_nonneg (inv_nonneg.mpr (hA_pos k hk).le) (sq_nonneg _))
      have hmode (k : Fin 2 → ℤ) : 𝔼 ε : Fin n → ℤˣ, ‖radMode ε k‖ ^ 2 = (n : ℝ)⁻¹ := by
        have hpt_m (ε : Fin n → ℤˣ) : ‖radMode ε k‖ ^ 2 =
            (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, ((ε i : ℤ) : ℂ) * UnitAddTorus.mFourier k (x i)‖ ^ 2 := by
          dsimp only [radMode]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, mul_pow]
        simp_rw [hpt_m, ← Finset.mul_expect, expect_norm_sum_rademacher_sq]
        simp only [UnitAddTorus.norm_mFourier_apply, one_pow, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one]
        field_simp [hn_pos.ne']
      simp_rw [hsq_eq, Finset.expect_sum_comm, ← Finset.mul_expect, hmode, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_inv_sq_torus_fin_two_le n) (by positivity)
    calc
      𝔼 ε : Fin n → ℤˣ, tailErr ε ≤ √(𝔼 ε : Fin n → ℤˣ, tailErr ε ^ 2) :=
        expect_le_sqrt_expect_sq tailErr fun _ ↦ Real.sqrt_nonneg _
      _ ≤ √(8 * (1 + Real.log (n : ℝ)) * (n : ℝ)⁻¹) := Real.sqrt_le_sqrt hsq
      _ = √(8 * (1 + Real.log (n : ℝ))) / √(n : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, div_eq_mul_inv]
  have hlog_div_le : (1 + Real.log (n : ℝ)) / (n : ℝ) ≤ √(1 + Real.log (n : ℝ)) / √(n : ℝ) := by
    have h1 : (1 + Real.log (n : ℝ)) / (n : ℝ) =
        √(1 + Real.log (n : ℝ)) * (√(1 + Real.log (n : ℝ)) / (n : ℝ)) := by
      rw [← mul_div_assoc, Real.mul_self_sqrt hlog1_pos.le]
    have h2 : √(1 + Real.log (n : ℝ)) * (√(1 + Real.log (n : ℝ)) / (n : ℝ)) ≤
        √(n : ℝ) * (√(1 + Real.log (n : ℝ)) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
    have h3 : √(n : ℝ) * (√(1 + Real.log (n : ℝ)) / (n : ℝ)) =
        √(1 + Real.log (n : ℝ)) / √(n : ℝ) := by
      have hsqn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      conv_lhs =>
        rw [← mul_div_assoc, mul_comm √(n : ℝ), mul_div_assoc, div_eq_mul_inv]
        rhs
        rhs
        rw [← Real.mul_self_sqrt hn_pos.le]
      field_simp [hsqn]
    exact h1.symm ▸ (h2.trans_eq h3)
  have hsqrt_prod : √2 * √(8 * (1 + Real.log (n : ℝ))) = 4 * √(1 + Real.log (n : ℝ)) := by
    calc
      √2 * √(8 * (1 + Real.log (n : ℝ)))
          = √2 * (√8 * √(1 + Real.log (n : ℝ))) := by rw [Real.sqrt_mul (by norm_num)]
      _ = (√2 * √8) * √(1 + Real.log (n : ℝ)) := by ring
      _ = √16 * √(1 + Real.log (n : ℝ)) := by
            rw [← Real.sqrt_mul (by norm_num)]; norm_num
      _ = 4 * √(1 + Real.log (n : ℝ)) := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htail_coeff :
      √2 * (L / (2 * Real.pi)) * (√(8 * (1 + Real.log (n : ℝ))) / √(n : ℝ)) ≤
        L * √(1 + Real.log (n : ℝ)) / √(n : ℝ) := by
    have heq : √2 * (L / (2 * Real.pi)) * (√(8 * (1 + Real.log (n : ℝ))) / √(n : ℝ)) =
        (2 / Real.pi) * (L * √(1 + Real.log (n : ℝ)) / √(n : ℝ)) := by
      calc
        √2 * (L / (2 * Real.pi)) * (√(8 * (1 + Real.log (n : ℝ))) / √(n : ℝ))
            = (√2 * √(8 * (1 + Real.log (n : ℝ)))) * L / (2 * Real.pi) / √(n : ℝ) := by ring
        _ = (4 * √(1 + Real.log (n : ℝ))) * L / (2 * Real.pi) / √(n : ℝ) := by rw [hsqrt_prod]
        _ = (2 / Real.pi) * (L * √(1 + Real.log (n : ℝ)) / √(n : ℝ)) := by
              field_simp [Real.pi_ne_zero]
              ring
    rw [heq]
    have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    exact mul_le_of_le_one_left (by positivity) h2pi
  rw [absEmpiricalRademacherComplexity_def, expect_fin_units_classical]
  calc
    𝔼 ε : Fin n → ℤˣ, sSup ((fun f : UnitAddTorus (Fin 2) → ℝ ↦
        |((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℱ)
        ≤ 𝔼 ε : Fin n → ℤˣ, (2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) + B * rad0 ε +
            √2 * (L / (2 * Real.pi)) * tailErr ε) :=
          Finset.expect_le_expect fun ε _ ↦ hsup ε
    _ = 2 * L * ((1 + Real.log (n : ℝ)) / (n : ℝ)) + B * 𝔼 ε : Fin n → ℤˣ, rad0 ε +
          √2 * (L / (2 * Real.pi)) * 𝔼 ε : Fin n → ℤˣ, tailErr ε := by
          simp_rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
            ← Finset.mul_expect]
    _ ≤ 2 * L * (√(1 + Real.log (n : ℝ)) / √(n : ℝ)) + B * (1 / √(n : ℝ)) +
          √2 * (L / (2 * Real.pi)) * (√(8 * (1 + Real.log (n : ℝ))) / √(n : ℝ)) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hlog_div_le (by positivity))
              (mul_le_mul_of_nonneg_left hexp_rad0 hB))
            (mul_le_mul_of_nonneg_left hexp_tail (by positivity))
    _ ≤ 2 * L * (√(1 + Real.log (n : ℝ)) / √(n : ℝ)) + B * (1 / √(n : ℝ)) +
          L * √(1 + Real.log (n : ℝ)) / √(n : ℝ) :=
          add_le_add le_rfl htail_coeff
    _ = (B + 3 * (L * √(1 + Real.log (n : ℝ)))) / √(n : ℝ) := by ring
    _ ≤ 12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          nlinarith [mul_nonneg hL (Real.sqrt_nonneg (1 + Real.log (n : ℝ)))]

/-- **One-sided empirical Rademacher complexity bound on the 2-torus**: for every $L \ge 0$,
$B \ge 0$, $n \ge 1$, and sample $x : \mathrm{Fin}\,n \to \mathbb{T}^2$,
`empiricalRademacherComplexity (Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B) x` is at
most $12 (B + L \sqrt{1 + \log n}) / \sqrt{n}$. -/
theorem empiricalRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) {n : ℕ} (hn : 0 < n)
    (x : Fin n → UnitAddTorus (Fin 2)) :
    empiricalRademacherComplexity
        (Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B) x ≤
      12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ) :=
  (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
    (ℱ := Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B) (x := x)
    ⟨B, fun _ hf _ ↦ hf.1 _⟩).trans
    (absEmpiricalRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le hL hB hn x)

/-- **Fourier–Fejér population Rademacher complexity bound on the 2-torus**: for every probability
measure $P$ on `UnitAddTorus (Fin 2)`, $L \ge 0$, $B \ge 0$, and $n \ge 1$,
`absPopulationRademacherComplexity (Fin n) P` of
`Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B` is at most
$12 (B + L \sqrt{1 + \log n}) / \sqrt{n}$. -/
theorem absPopulationRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le
    (P : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure P]
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) {n : ℕ} (hn : 0 < n) :
    absPopulationRademacherComplexity (Fin n) P
        (Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B) ≤
      12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ) := by
  let ℱ := Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_lipschitzBoundedBySet (Fin 2) L B
  have hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ B := fun _ hf z ↦ hf.1 z
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f :=
    fun f hf ↦ (Metric.continuous_of_mem_lipschitzSet (hsub hf).2).measurable
  have hbdd₀ : ∀ f ∈ ℱ₀, ∀ z, |f z| ≤ B := fun f hf z ↦ hbdd f (hsub hf) z
  have hint : Integrable (absEmpiricalRademacherComplexity ℱ₀) (Measure.pi fun _ : Fin n ↦ P) :=
    integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt hm₀ hB hbdd₀
  rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    absPopulationRademacherComplexity_def]
  calc
    ∫ x : Fin n → UnitAddTorus (Fin 2), absEmpiricalRademacherComplexity ℱ₀ x
        ∂Measure.pi (fun _ : Fin n ↦ P)
        ≤ ∫ _x : Fin n → UnitAddTorus (Fin 2),
            12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ)
            ∂Measure.pi (fun _ : Fin n ↦ P) := by
          refine integral_mono hint (integrable_const _) fun x ↦ ?_
          rw [← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
          exact absEmpiricalRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le hL hB hn x
    _ = 12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ) := by simp [probReal_univ]

/-- **One-sided population Rademacher complexity bound on the 2-torus**: for every probability
measure $P$ on `UnitAddTorus (Fin 2)`, $L \ge 0$, $B \ge 0$, and $n \ge 1$,
`populationRademacherComplexity (Fin n) P` of
`Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B` is at most
$12 (B + L \sqrt{1 + \log n}) / \sqrt{n}$. -/
theorem populationRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le
    (P : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure P]
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) {n : ℕ} (hn : 0 < n) :
    populationRademacherComplexity (Fin n) P
        (Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B) ≤
      12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ) := by
  let ℱ := Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) L B
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hasCountablePointwiseDense_lipschitzBoundedBySet (Fin 2) L B
  have hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ B := fun _ hf z ↦ hf.1 z
  have hm₀ : ∀ f ∈ ℱ₀, Measurable f :=
    fun f hf ↦ (Metric.continuous_of_mem_lipschitzSet (hsub hf).2).measurable
  have hbdd₀ : ∀ f ∈ ℱ₀, ∀ z, |f z| ≤ B := fun f hf z ↦ hbdd f (hsub hf) z
  have hint : Integrable (empiricalRademacherComplexity ℱ₀) (Measure.pi fun _ : Fin n ↦ P) :=
    integrable_empiricalRademacherComplexity_of_bdd P hcnt hm₀ hB hbdd₀
  rw [populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd hlim,
    populationRademacherComplexity_def]
  calc
    ∫ x : Fin n → UnitAddTorus (Fin 2), empiricalRademacherComplexity ℱ₀ x
        ∂Measure.pi (fun _ : Fin n ↦ P)
        ≤ ∫ _x : Fin n → UnitAddTorus (Fin 2),
            12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ)
            ∂Measure.pi (fun _ : Fin n ↦ P) := by
          refine integral_mono hint (integrable_const _) fun x ↦ ?_
          rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
          exact empiricalRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le hL hB hn x
    _ = 12 * (B + L * √(1 + Real.log (n : ℝ))) / √(n : ℝ) := by simp [probReal_univ]

/-! ### 5. `[Nontrivial]` Non-Vacuity Witness on `UnitAddTorus (Fin 2)` -/

/-- Active `[Nontrivial]` non-vacuity witness on `UnitAddTorus (Fin 2)`: the $1$-bounded
$1$-Lipschitz class `Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) 1 1` separates distinct
points of the torus, attains strictly positive empirical Rademacher complexity at $n = 1$, and
satisfies both the empirical and Haar-population Fourier–Fejér upper bounds. -/
theorem exists_nontrivial_torus_lipschitz_rademacher_witness :
    Nontrivial (UnitAddTorus (Fin 2)) ∧
      IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) ∧
      let ℱ := Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) 1 1
      let x₀ : UnitAddTorus (Fin 2) := ![((1 / 2 : ℝ) : UnitAddCircle), 0]
      (∃ f ∈ ℱ, f 0 ≠ f x₀) ∧
        0 < absEmpiricalRademacherComplexity ℱ (fun _ : Fin 1 ↦ x₀) ∧
        absEmpiricalRademacherComplexity ℱ (fun _ : Fin 1 ↦ x₀) ≤
          12 * (1 + 1 * √(1 + Real.log (1 : ℝ))) / √(1 : ℝ) ∧
        absPopulationRademacherComplexity (Fin 4) (volume : Measure (UnitAddTorus (Fin 2))) ℱ ≤
          12 * (1 + 1 * √(1 + Real.log (4 : ℝ))) / √(4 : ℝ) := by
  let x₀ : UnitAddTorus (Fin 2) := ![((1 / 2 : ℝ) : UnitAddCircle), 0]
  have hx₀_0 : ‖x₀ 0‖ = 1 / 2 := by
    have habs : |(1 / 2 : ℝ)| ≤ |(1 : ℝ)| / 2 := by norm_num
    dsimp only [x₀]
    rw [Matrix.cons_val_zero, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr habs]
    norm_num
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i
      · simp [hx₀_0]
      · simp [x₀]
    · exact hx₀_0 ▸ norm_le_pi_norm x₀ 0
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have : ‖x₀‖ = 0 := by simp [h]
    linarith [hx₀_norm]
  let f₀ : UnitAddTorus (Fin 2) → ℝ := fun z ↦ ‖z‖
  have hf₀_mem : f₀ ∈ Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) 1 1 := by
    refine ⟨fun z ↦ ?_, fun y z ↦ ?_⟩
    · rw [abs_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      exact (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := z i)).trans (by norm_num)
    · rw [one_mul, dist_eq_norm]
      exact abs_norm_sub_norm_le y z
  have hf₀_sep : f₀ 0 ≠ f₀ x₀ := by
    simp [f₀, hx₀_norm]
  have hpos : 0 < absEmpiricalRademacherComplexity
      (Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) 1 1) (fun _ : Fin 1 ↦ x₀) := by
    rw [absEmpiricalRademacherComplexity_def, expect_fin_units_classical]
    have hbdd : ∀ ε : Fin 1 → ℤˣ, BddAbove ((fun f : UnitAddTorus (Fin 2) → ℝ ↦
        |((Fintype.card (Fin 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * f x₀|) ''
        Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) 1 1) := fun ε ↦ ⟨1, by
      rintro _ ⟨f, hf, rfl⟩
      simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
      rw [abs_mul]
      have hε : |((ε 0 : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (ε 0) with h | h <;> simp [h]
      rw [hε, one_mul]
      exact hf.1 x₀⟩
    have hge : ∀ ε : Fin 1 → ℤˣ, 1 / 2 ≤ sSup ((fun f : UnitAddTorus (Fin 2) → ℝ ↦
        |((Fintype.card (Fin 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * f x₀|) ''
        Metric.lipschitzBoundedBySet (UnitAddTorus (Fin 2)) 1 1) := fun ε ↦ by
      have hval : |((Fintype.card (Fin 1) : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin 1, ((ε i : ℤ) : ℝ) * f₀ x₀| = 1 / 2 := by
        simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, abs_mul]
        have hε : |((ε 0 : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (ε 0) with h | h <;> simp [h]
        rw [hε, one_mul, abs_of_nonneg (norm_nonneg _)]
        exact hx₀_norm
      exact hval.symm.le.trans (le_csSup (hbdd ε) ⟨f₀, hf₀_mem, rfl⟩)
    calc
      (0 : ℝ) < 1 / 2 := by norm_num
      _ = 𝔼 _ε : Fin 1 → ℤˣ, (1 / 2 : ℝ) := (Finset.expect_const Finset.univ_nonempty _).symm
      _ ≤ _ := Finset.expect_le_expect fun ε _ ↦ hge ε
  refine ⟨⟨⟨x₀, 0, hx₀_ne⟩⟩, inferInstance, ⟨f₀, hf₀_mem, hf₀_sep⟩, hpos, ?_, ?_⟩
  · exact (absEmpiricalRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le
      zero_le_one zero_le_one (by decide : 0 < 1) (fun _ : Fin 1 ↦ x₀)).trans_eq (by simp)
  · exact (absPopulationRademacherComplexity_lipschitzBoundedBySet_torus_fin_two_le
      (volume : Measure (UnitAddTorus (Fin 2))) zero_le_one zero_le_one
      (by decide : 0 < 4)).trans_eq (by simp)

end ProbabilityTheory
