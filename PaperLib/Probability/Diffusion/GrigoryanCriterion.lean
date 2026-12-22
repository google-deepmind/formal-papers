module

public import PaperLib.Probability.Diffusion.RiemannianBrownian

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Probability.Diffusion.GrigoryanResolventDecay
import PaperLib.Probability.Diffusion.RiemannianBrownianExistence

/-!
# Grigor'yan's Volume-Growth Criterion for Stochastic Completeness

This module proves Grigor'yan's volume-growth integral criterion for stochastic completeness of
connected, geodesically complete, smooth boundaryless Riemannian manifolds, together with
unconditional analytical threshold theorems proved under standard Lean axioms and standard
geometric corollaries:

1. **Criticality of the quadratic-exponential threshold** (under standard Lean axioms):
   `tendsto_integral_div_max_log_of_le_exp_sq` proves divergence of the clamped Grigor'yan integral
   whenever $0 < V(r) \le C \exp(c r^2)$ for $r \ge a$, whereas
   `not_tendsto_integral_div_max_log_exp_rpow_of_two_lt` proves uniform boundedness (hence failure
   of divergence) for every super-quadratic exponential profile $V(r) = \exp(c r^\alpha)$ with
   $\alpha > 2$.
2. **Grigor'yan's stochastic completeness theorem** (`isStochasticallyComplete_of_grigoryan`): if a
   geodesically complete smooth boundaryless Lindelöf Riemannian manifold $(M, g)$ satisfies
   $\int_a^R \frac{r}{\max(\log V(x, r), 1)}\,\mathrm{d}r \to +\infty$ as $R \to \infty$ for some
   $x \in M$ and $a > 0$, then $(M, g)$ is stochastically complete.
3. **Geometric corollaries**: unclamped logarithmic integral
   divergence (`isStochasticallyComplete_of_tendsto_integral_div_log_geodesicBallVolume`),
   quadratic-exponential geodesic ball volume growth
   (`isStochasticallyComplete_of_geodesicBallVolume_le_exp_sq`), compact smooth boundaryless
   Riemannian manifolds (`isStochasticallyComplete_of_compactSpace`), and finite-dimensional real
   inner product spaces (`isStochasticallyComplete_euclidean`).

## Main declarations

* `ProbabilityTheory.tendsto_integral_div_max_log_of_le_exp_sq`,
  `ProbabilityTheory.integral_div_max_log_exp_rpow_le_of_two_lt`,
  `ProbabilityTheory.not_tendsto_integral_div_max_log_exp_rpow_of_two_lt`: quadratic-exponential
  divergence and super-quadratic convergence across the critical exponent $\alpha = 2$.
* `ProbabilityTheory.isStochasticallyComplete_of_grigoryan`: Grigor'yan's volume-growth criterion
  for stochastic completeness.
* `ProbabilityTheory.isStochasticallyComplete_of_tendsto_integral_div_log_geodesicBallVolume`:
  unclamped logarithmic integral form of Grigor'yan's criterion.
* `ProbabilityTheory.isStochasticallyComplete_of_geodesicBallVolume_le_exp_sq`: stochastic
  completeness under quadratic-exponential geodesic ball volume bounds $V(x, r) \le C \exp(c r^2)$.
* `ProbabilityTheory.isStochasticallyComplete_of_compactSpace`: stochastic completeness of compact
  smooth boundaryless Riemannian manifolds.
* `ProbabilityTheory.isStochasticallyComplete_euclidean`: stochastic completeness of
  finite-dimensional real inner product spaces.

## References

* Karen Habermann, Emmanuel Hartman, *Brownian motion on spaces of discrete regular curves*,
  arXiv:2510.24593 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold NNReal Topology

section QuadraticThreshold

/-- Analytical quadratic-exponential divergence (under standard Lean axioms): if $V : \mathbb{R} \to
\mathbb{R}$ is nondecreasing and positive on $[a, \infty)$ ($a > 0$) and satisfies
$V(r) \le C \exp(c r^2)$ for all $r \ge a$ ($C > 0$, $c > 0$), then for $b = \max(a, 1) > 0$ the
clamped Grigor'yan integral $\int_b^R \frac{r}{\max(\log V(r), 1)}\,\mathrm{d}r$ diverges to
$+\infty$ as $R \to \infty$. -/
theorem tendsto_integral_div_max_log_of_le_exp_sq
    {V : ℝ → ℝ} {a C c : ℝ} (ha : 0 < a) (hC : 0 < C) (hc : 0 < c)
    (hmono : MonotoneOn V (Ici a))
    (hpos : ∀ r ≥ a, 0 < V r)
    (hle : ∀ r ≥ a, V r ≤ C * Real.exp (c * r ^ 2)) :
    Tendsto (fun R : ℝ ↦ ∫ r in max a 1..R, r / max (Real.log (V r)) 1) atTop atTop := by
  let b : ℝ := max a 1
  have hb_ge_a : a ≤ b := le_max_left a 1
  have hb_ge_one : (1 : ℝ) ≤ b := le_max_right a 1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge_one
  let K : ℝ := |Real.log C| + c + 1
  have hK_ge_one : (1 : ℝ) ≤ K := by linarith [abs_nonneg (Real.log C), hc]
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  let d : ℝ → ℝ := fun r ↦ max (Real.log (V (max r b))) 1
  have hd_mono : Monotone d := fun r₁ r₂ hr ↦ by
    have hm1 : a ≤ max r₁ b := hb_ge_a.trans (le_max_right r₁ b)
    have hm2 : a ≤ max r₂ b := hb_ge_a.trans (le_max_right r₂ b)
    have hV12 : V (max r₁ b) ≤ V (max r₂ b) := hmono hm1 hm2 (max_le_max_right b hr)
    exact max_le_max_right 1 (Real.log_le_log (hpos _ hm1) hV12)
  have hlower : ∀ R ≥ b, (Real.log R - Real.log b) / K ≤
      ∫ r in b..R, r / max (Real.log (V r)) 1 := fun R hRb ↦ by
    have hint_g : IntervalIntegrable (fun r : ℝ ↦ r / max (Real.log (V r)) 1) volume b R := by
      have hmeas : Measurable (fun r : ℝ ↦ r / d r) := measurable_id.div hd_mono.measurable
      have : Fact (volume (Ioc b R) < ⊤) := ⟨measure_Ioc_lt_top⟩
      have hon_d : IntegrableOn (fun r : ℝ ↦ r / d r) (Ioc b R) volume := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable.restrict R ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr_pos : 0 < r := hb_pos.trans hr.1
        have hd_ge : 1 ≤ d r := le_max_right _ 1
        rw [Real.norm_eq_abs, abs_of_pos (div_pos hr_pos (zero_lt_one.trans_le hd_ge))]
        exact (div_le_self hr_pos.le hd_ge).trans hr.2
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hRb).mpr
        (hon_d.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc)
      simp [d, max_eq_left hr.1.le]
    have hinv_cont : ContinuousOn (fun r : ℝ ↦ K⁻¹ * r⁻¹) (uIcc b R) := by
      rw [uIcc_of_le hRb]
      exact continuousOn_const.mul
        (continuousOn_id.inv₀ fun r hr ↦ (hb_pos.trans_le hr.1).ne')
    have hmono_int : ∫ r in b..R, K⁻¹ * r⁻¹ ≤ ∫ r in b..R, r / max (Real.log (V r)) 1 := by
      refine intervalIntegral.integral_mono_on hRb hinv_cont.intervalIntegrable hint_g
        fun r hr ↦ ?_
      have hr_ge_b : b ≤ r := hr.1
      have hr_ge_a : a ≤ r := hb_ge_a.trans hr_ge_b
      have hr_ge_one : (1 : ℝ) ≤ r := hb_ge_one.trans hr_ge_b
      have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge_one
      have hr2_ge_one : 1 ≤ r ^ 2 := by nlinarith [hr_ge_one]
      have hlogV : Real.log (V r) ≤ K * r ^ 2 := by
        have h1 : Real.log (V r) ≤ Real.log (C * Real.exp (c * r ^ 2)) :=
          Real.log_le_log (hpos r hr_ge_a) (hle r hr_ge_a)
        have h2 : Real.log (C * Real.exp (c * r ^ 2)) = Real.log C + c * r ^ 2 := by
          rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
        have h3 : Real.log C ≤ |Real.log C| * r ^ 2 :=
          (le_abs_self (Real.log C)).trans
            (le_mul_of_one_le_right (abs_nonneg _) hr2_ge_one)
        have h4 : |Real.log C| + c ≤ K := by dsimp [K]; linarith
        have h5 : (|Real.log C| + c) * r ^ 2 ≤ K * r ^ 2 :=
          mul_le_mul_of_nonneg_right h4 (sq_nonneg r)
        linarith
      have hmax_le : max (Real.log (V r)) 1 ≤ K * r ^ 2 :=
        max_le hlogV (by nlinarith [hK_ge_one, hr2_ge_one])
      have hrew : K⁻¹ * r⁻¹ = r / (K * r ^ 2) := by field_simp
      rw [hrew]
      exact div_le_div_of_nonneg_left hr_pos.le
        (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)) hmax_le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ K⁻¹ * Real.log r) (f' := fun r : ℝ ↦ K⁻¹ * r⁻¹)
      (fun r hr ↦ by
        rw [uIcc_of_le hRb] at hr
        exact (Real.hasDerivAt_log (hb_pos.trans_le hr.1).ne').const_mul K⁻¹)
      hinv_cont.intervalIntegrable
    rw [hftc] at hmono_int
    linarith [show K⁻¹ * Real.log R - K⁻¹ * Real.log b = (Real.log R - Real.log b) / K by ring]
  have htend_lb : Tendsto (fun R : ℝ ↦ (Real.log R - Real.log b) / K) atTop atTop := by
    have h1 : Tendsto (fun R : ℝ ↦ Real.log R - Real.log b) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-Real.log b) Real.tendsto_log_atTop
    exact h1.atTop_div_const hK_pos
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop b).mono hlower) htend_lb

/-- Super-quadratic uniform upper bound (under standard Lean axioms): for any exponent $\alpha > 2$,
scale $c > 0$, and lower limit $a > 0$, the clamped Grigor'yan integral for
$V(r) = \exp(c r^\alpha)$ is uniformly bounded above for all $R \ge a$. -/
theorem integral_div_max_log_exp_rpow_le_of_two_lt
    {α c a : ℝ} (hα : 2 < α) (hc : 0 < c) (ha : 0 < a) :
    ∃ B : ℝ, ∀ R ≥ a,
      ∫ r in a..R, r / max (Real.log (Real.exp (c * r ^ α))) 1 ≤ B := by
  have hα_nonneg : 0 ≤ α := by linarith
  let g : ℝ → ℝ := fun r ↦ r / max (c * r ^ α) 1
  have hg_cont : Continuous g :=
    continuous_id.div
      ((continuous_const.mul (Real.continuous_rpow_const hα_nonneg)).max continuous_const)
      fun _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)).ne'
  have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := fun r hr ↦
    div_nonneg hr (zero_lt_one.trans_le (le_max_right _ 1)).le
  let r₁ : ℝ := max a (max 1 (c⁻¹ + 1))
  have hr₁_ge_a : a ≤ r₁ := le_max_left _ _
  have hr₁_ge_one : (1 : ℝ) ≤ r₁ := (le_max_left 1 _).trans (le_max_right a _)
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le hr₁_ge_one
  have hr₁_gt_cinv : c⁻¹ < r₁ :=
    (lt_add_one c⁻¹).trans_le ((le_max_right 1 _).trans (le_max_right a _))
  refine ⟨(∫ r in (0 : ℝ)..r₁, g r) + r₁ ^ (2 - α) / (c * (α - 2)), fun R haR ↦ ?_⟩
  let M : ℝ := max R r₁
  have hr₁M : r₁ ≤ M := le_max_right R r₁
  have hle_0M : ∫ r in a..R, g r ≤ ∫ r in (0 : ℝ)..M, g r := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 a) (hg_cont.intervalIntegrable a R)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 R) (hg_cont.intervalIntegrable R M)
    have hpos1 : 0 ≤ ∫ r in (0 : ℝ)..a, g r :=
      intervalIntegral.integral_nonneg ha.le fun r hr ↦ hg_nonneg r hr.1
    have hpos2 : 0 ≤ ∫ r in R..M, g r :=
      intervalIntegral.integral_nonneg (le_max_left R r₁) fun r hr ↦
        hg_nonneg r (ha.le.trans (haR.trans hr.1))
    linarith
  have hsplit_r₁ : ∫ r in (0 : ℝ)..M, g r =
      (∫ r in (0 : ℝ)..r₁, g r) + ∫ r in r₁..M, g r :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 r₁) (hg_cont.intervalIntegrable r₁ M)).symm
  have htail_cont : ContinuousOn (fun r : ℝ ↦ c⁻¹ * r ^ (1 - α)) (uIcc r₁ M) := by
    rw [uIcc_of_le hr₁M]
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hr₁_pos.trans_le hr.1).ne')
  have htail_eq : ∫ r in r₁..M, g r = ∫ r in r₁..M, c⁻¹ * r ^ (1 - α) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hr₁M] at hr
    have hr_ge_one : 1 ≤ r := hr₁_ge_one.trans hr.1
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge_one
    have hrpow_ge : r ≤ r ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr_ge_one (by linarith : (1 : ℝ) ≤ α)
    have hcr : 1 ≤ c * r ^ α := by
      have h1 : 1 < c * r₁ := by
        rw [mul_comm]
        exact (inv_lt_iff_one_lt_mul₀ hc).mp hr₁_gt_cinv
      have h2 : c * r₁ ≤ c * r := mul_le_mul_of_nonneg_left hr.1 hc.le
      have h3 : c * r ≤ c * r ^ α := mul_le_mul_of_nonneg_left hrpow_ge hc.le
      linarith
    simp only [g, max_eq_left hcr]
    rw [Real.rpow_sub hr_pos, Real.rpow_one]
    field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ ↦ (c⁻¹ / (2 - α)) * r ^ (2 - α))
    (f' := fun r : ℝ ↦ c⁻¹ * r ^ (1 - α))
    (fun r hr ↦ by
      rw [uIcc_of_le hr₁M] at hr
      have hr0 : r ≠ 0 := (hr₁_pos.trans_le hr.1).ne'
      have h2α : (2 : ℝ) - α ≠ 0 := by linarith
      have hd := (Real.hasDerivAt_rpow_const (p := 2 - α) (Or.inl hr0)).const_mul (c⁻¹ / (2 - α))
      refine hd.congr_deriv ?_
      rw [show (2 : ℝ) - α - 1 = 1 - α by ring]
      field_simp [h2α])
    htail_cont.intervalIntegrable
  have hM_pos : 0 < M := hr₁_pos.trans_le hr₁M
  have hM_term_nonpos : (c⁻¹ / (2 - α)) * M ^ (2 - α) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.le) (by linarith))
      (Real.rpow_nonneg hM_pos.le _)
  have hr₁_term : -((c⁻¹ / (2 - α)) * r₁ ^ (2 - α)) = r₁ ^ (2 - α) / (c * (α - 2)) := by
    have h2α : (2 : ℝ) - α ≠ 0 := by linarith
    have hα2 : α - 2 ≠ 0 := by linarith
    field_simp [hc.ne', h2α, hα2]
    ring
  have htail_le : ∫ r in r₁..M, g r ≤ r₁ ^ (2 - α) / (c * (α - 2)) := by
    rw [htail_eq, hftc]
    linarith [hM_term_nonpos, hr₁_term]
  simpa [g, Real.log_exp] using hle_0M.trans (by linarith [hsplit_r₁, htail_le])

/-- Criticality sharpness (under standard Lean axioms): for every exponent $\alpha > 2$, $c > 0$,
and $a > 0$, the Grigor'yan integral for $V(r) = \exp(c r^\alpha)$ does not diverge to $+\infty$. -/
theorem not_tendsto_integral_div_max_log_exp_rpow_of_two_lt
    {α c a : ℝ} (hα : 2 < α) (hc : 0 < c) (ha : 0 < a) :
    ¬ Tendsto (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (Real.exp (c * r ^ α))) 1)
        atTop atTop := by
  intro htend
  obtain ⟨B, hB⟩ := integral_div_max_log_exp_rpow_le_of_two_lt hα hc ha
  obtain ⟨R, hR_ge, hR_gt⟩ :=
    ((eventually_ge_atTop a).and (htend.eventually_gt_atTop B)).exists
  linarith [hB R hR_ge]

end QuadraticThreshold

section GrigoryanPillar

/-- **Grigor'yan's Volume-Growth Criterion for Stochastic Completeness** (A. Grigor'yan 1986,
*Dokl. Akad. Nauk SSSR* 290(3), 534–537, Theorem 1; A. Grigor'yan 1999, *Bull. Amer. Math. Soc.
(N.S.)* 36(2), 135–249, Theorem 9.1): let $(M, g)$ be a geodesically complete, smooth boundaryless
Lindelöf Riemannian manifold whose metric distance is induced by $g$. If there exist $x \in M$ and
$a > 0$ such that $\int_a^R \frac{r}{\max(\log V(x, r), 1)}\,\mathrm{d}r \to +\infty$ as
$R \to \infty$, then $(M, g)$ is stochastically complete. -/
theorem isStochasticallyComplete_of_grigoryan
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hcomplete : ∀ p : M, TauCeti.Manifold.IsGeodesicallyCompleteAt I M p)
    {x : M} {a : ℝ} (ha : 0 < a)
    (hvol : Tendsto
      (fun R : ℝ ↦ ∫ r in a..R, r / max (Real.log (geodesicBallVolume I x r)) 1)
      atTop atTop) :
    IsStochasticallyComplete I M := by
  let _ : ProperSpace M := properSpace_of_isGeodesicallyCompleteAt (hcomplete x)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun p : M ↦ TangentSpace I p) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [PaperLib.ProbabilityTheory.isStochasticallyComplete_of_forall_ae_explosionTime_eq_top]
  intro y Ω mΩ P ℱ X hX
  by_cases hd0 : Module.finrank ℝ E = 0
  · classical
    have _ : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hy_src : (extChartAt I y).source = {y} := by
      ext z
      refine ⟨fun hz ↦ (extChartAt I y).injOn hz (mem_extChartAt_source y)
        (Subsingleton.elim _ _), fun hz ↦ hz.symm ▸ mem_extChartAt_source y⟩
    have hy_open : IsOpen ({y} : Set M) := hy_src ▸ isOpen_extChartAt_source y
    let ind : M → ℝ := fun z ↦ if z = y then 1 else 0
    have hind_cont : Continuous ind := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hzy : z = y
      · exact continuousAt_const.congr
          (Filter.Eventually.mono (hy_open.mem_nhds hzy) fun w hw ↦ (ite_eq_left hw).symm)
      · exact continuousAt_const.congr
          (Filter.Eventually.mono (isClosed_singleton.isOpen_compl.mem_nhds hzy)
            fun w hw ↦ (ite_eq_right hw).symm)
    have hind_supp : HasCompactSupport ind :=
      HasCompactSupport.intro isCompact_singleton fun z hz ↦ ite_eq_right hz
    let g : OnePoint M → ℝ := onePointZeroExt ind
    have hg_cont : Continuous g := continuous_onePointZeroExt hind_cont hind_supp
    have hg_eq : g ⁻¹' {1} = g ⁻¹' Ioi (0 : ℝ) := by
      ext p
      induction p using OnePoint.rec with
      | infty => simp [g, ind]
      | coe z => by_cases hz : z = y <;> simp [g, ind, hz]
    have hg_clopen : IsClopen (g ⁻¹' {1}) :=
      ⟨isClosed_singleton.preimage hg_cont, hg_eq ▸ isOpen_Ioi.preimage hg_cont⟩
    rcases isExplodingRiemannianBrownianMotion_iff.mp hX with ⟨_, h0, hcont, _, _, _⟩
    filter_upwards [h0, hcont] with om hom0 homc
    rw [explosionTime_eq_top_iff]
    intro t
    have hsub : range (fun s : ℝ≥0 ↦ X s om) ⊆ g ⁻¹' {1} :=
      (isPreconnected_range homc).subset_isClopen hg_clopen
        ⟨(y : OnePoint M), ⟨0, hom0⟩, by simp [g, ind]⟩
    have hgt : g (X t om) = 1 := hsub ⟨t, rfl⟩
    intro hinf
    rw [hinf] at hgt
    simp [g] at hgt
  · have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr hd0
    have hint_V : ∀ (z : M) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ →
        IntervalIntegrable (fun r : ℝ ↦ r / max (Real.log (geodesicBallVolume I z r)) 1)
          volume r₁ r₂ := fun z {r₁ r₂} hr₁ hr₁₂ ↦ by
      let dz : ℝ → ℝ := fun r ↦ max (Real.log (geodesicBallVolume I z (max r r₁))) 1
      have hdz_mono : Monotone dz := fun s₁ s₂ hs ↦ by
        have hm1 : 0 < max s₁ r₁ := hr₁.trans_le (le_max_right s₁ r₁)
        exact max_le_max_right 1 (Real.log_le_log (geodesicBallVolume_pos I hm1)
          (geodesicBallVolume_mono_of_properSpace I z (max_le_max_right r₁ hs)))
      have hmeas : Measurable (fun r : ℝ ↦ r / dz r) := measurable_id.div hdz_mono.measurable
      have : Fact (volume (Ioc r₁ r₂) < ⊤) := ⟨measure_Ioc_lt_top⟩
      have hon : IntegrableOn (fun r : ℝ ↦ r / dz r) (Ioc r₁ r₂) volume := by
        refine Integrable.of_bound hmeas.aestronglyMeasurable.restrict r₂ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr_pos : 0 < r := hr₁.trans hr.1
        have hdz_ge : 1 ≤ dz r := le_max_right _ 1
        rw [Real.norm_eq_abs, abs_of_pos (div_pos hr_pos (zero_lt_one.trans_le hdz_ge))]
        exact (div_le_self hr_pos.le hdz_ge).trans hr.2
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂).mpr
        (hon.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc)
      simp [dz, max_eq_left hr.1.le]
    let d : ℝ := dist y x
    have hd_nn : 0 ≤ d := dist_nonneg
    let b : ℝ := max a (d + 1)
    have hb_ge_a : a ≤ b := le_max_left _ _
    have hb_ge_d1 : d + 1 ≤ b := le_max_right _ _
    have hb : 0 < b := ha.trans_le hb_ge_a
    have ha_bd : a ≤ b + d := by linarith
    let fx : ℝ → ℝ := fun s ↦ s / max (Real.log (geodesicBallVolume I x s)) 1
    let fy : ℝ → ℝ := fun r ↦ r / max (Real.log (geodesicBallVolume I y r)) 1
    have htend_bd : Tendsto (fun S : ℝ ↦ ∫ s in (b + d)..S, fx s) atTop atTop := by
      let C₀ : ℝ := ∫ s in a..(b + d), fx s
      have hsplit : ∀ᶠ S : ℝ in atTop, (∫ s in a..S, fx s) - C₀ = ∫ s in (b + d)..S, fx s := by
        filter_upwards [eventually_ge_atTop (b + d)] with S hS
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint_V x ha ha_bd) (hint_V x (by linarith) hS)
        dsimp only [C₀, fx]
        linarith
      exact (tendsto_atTop_add_const_right atTop (-C₀) hvol).congr'
        (hsplit.mono fun S hS ↦ by dsimp only [fx] at hS ⊢; linarith)
    have htend_shift : Tendsto (fun R : ℝ ↦ (∫ s in (b + d)..(R + d), fx s) / 2) atTop atTop :=
      (htend_bd.comp (tendsto_atTop_add_const_right atTop d tendsto_id)).atTop_div_const two_pos
    have hvol_y : Tendsto (fun R : ℝ ↦ ∫ r in b..R, fy r) atTop atTop := by
      refine tendsto_atTop_mono' atTop ((eventually_ge_atTop b).mono fun R hRb ↦ ?_) htend_shift
      have hcomp : ∫ r in b..R, fx (r + d) = ∫ s in (b + d)..(R + d), fx s :=
        intervalIntegral.integral_comp_add_right fx d
      rw [← hcomp, ← intervalIntegral.integral_div]
      have hint_lhs : IntervalIntegrable (fun r ↦ fx (r + d) / 2) volume b R := by
        let dxs : ℝ → ℝ := fun r ↦ max (Real.log (geodesicBallVolume I x (max r b + d))) 1
        have hdxs_mono : Monotone dxs := fun s₁ s₂ hs ↦ by
          have hm1 : 0 < max s₁ b + d := by linarith [le_max_right s₁ b]
          exact max_le_max_right 1 (Real.log_le_log (geodesicBallVolume_pos I hm1)
            (geodesicBallVolume_mono_of_properSpace I x
              (by linarith [max_le_max_right b hs])))
        have hmeas : Measurable (fun r : ℝ ↦ ((r + d) / dxs r) / 2) :=
          ((measurable_id.add_const d).div hdxs_mono.measurable).div_const 2
        have : Fact (volume (Ioc b R) < ⊤) := ⟨measure_Ioc_lt_top⟩
        have hon : IntegrableOn (fun r : ℝ ↦ ((r + d) / dxs r) / 2) (Ioc b R) volume := by
          refine Integrable.of_bound hmeas.aestronglyMeasurable.restrict (R + d) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hr_pos : 0 < r + d := by linarith [hb.trans hr.1]
          have hd_ge : 1 ≤ dxs r := le_max_right _ 1
          have hq_pos : 0 < ((r + d) / dxs r) / 2 :=
            half_pos (div_pos hr_pos (zero_lt_one.trans_le hd_ge))
          rw [Real.norm_eq_abs, abs_of_pos hq_pos]
          have hle1 : (r + d) / dxs r ≤ r + d := div_le_self hr_pos.le hd_ge
          linarith [hr.2]
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hRb).mpr
          (hon.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc)
        simp [fx, dxs, max_eq_left hr.1.le]
      refine intervalIntegral.integral_mono_on hRb hint_lhs (hint_V y hb hRb) fun r hr ↦ ?_
      have hr_ge_b : b ≤ r := hr.1
      have hr_pos : 0 < r := hb.trans_le hr_ge_b
      have hVy_le_Vx : geodesicBallVolume I y r ≤ geodesicBallVolume I x (r + d) := by
        let _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
          IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
        rw [geodesicBallVolume_eq_toReal_riemannianVolume,
          geodesicBallVolume_eq_toReal_riemannianVolume]
        refine ENNReal.toReal_mono
          (riemannianVolume_ball_lt_top_of_properSpace I x (r + d)).ne
          (measure_mono fun z hz ↦ Metric.mem_ball.mpr ?_)
        calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ < r + d := by dsimp only [d]; linarith [Metric.mem_ball.mp hz]
      have hmax_le : max (Real.log (geodesicBallVolume I y r)) 1 ≤
          max (Real.log (geodesicBallVolume I x (r + d))) 1 :=
        max_le_max_right 1 (Real.log_le_log (geodesicBallVolume_pos I hr_pos) hVy_le_Vx)
      have hden_pos : 0 < max (Real.log (geodesicBallVolume I y r)) 1 :=
        zero_lt_one.trans_le (le_max_right _ 1)
      have hden_x_pos : 0 < max (Real.log (geodesicBallVolume I x (r + d))) 1 :=
        zero_lt_one.trans_le (le_max_right _ 1)
      calc fx (r + d) / 2
          = ((r + d) / 2) / max (Real.log (geodesicBallVolume I x (r + d))) 1 :=
            div_right_comm _ _ _
        _ ≤ r / max (Real.log (geodesicBallVolume I x (r + d))) 1 :=
            div_le_div_of_nonneg_right (by linarith) hden_x_pos.le
        _ ≤ r / max (Real.log (geodesicBallVolume I y r)) 1 :=
            div_le_div_of_nonneg_left hr_pos.le hden_pos hmax_le
    exact PaperLib.ProbabilityTheory.ae_explosionTime_eq_top_of_grigoryan_pos_dim
      hd_pos hb hvol_y hX

/-- Unclamped logarithmic integral form of Grigor'yan's criterion: divergence of
$\int_a^R \frac{r}{\log V(x, r)}\,\mathrm{d}r \to +\infty$ implies stochastic completeness. -/
theorem isStochasticallyComplete_of_tendsto_integral_div_log_geodesicBallVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hcomplete : ∀ p : M, TauCeti.Manifold.IsGeodesicallyCompleteAt I M p)
    {x : M} {a : ℝ} (ha : 0 < a)
    (hvol : Tendsto
      (fun R : ℝ ↦ ∫ r in a..R, r / Real.log (geodesicBallVolume I x r))
      atTop atTop) :
    IsStochasticallyComplete I M := by
  obtain ⟨b, hb, hvol_max⟩ := tendsto_integral_div_max_log_one_of_tendsto_integral_div_log
    (fun r hr ↦ geodesicBallVolume_pos_of_isGeodesicallyCompleteAt (hcomplete x) hr)
    ((geodesicBallVolume_mono_of_isGeodesicallyCompleteAt (hcomplete x) x).monotoneOn (Ioi 0))
    ha hvol
  exact isStochasticallyComplete_of_grigoryan hcomplete hb hvol_max

/-- Quadratic-exponential volume growth corollary: if a geodesically complete smooth boundaryless
Riemannian manifold satisfies $V(x, r) \le C \exp(c r^2)$ for all $r \ge a$ ($a, C, c > 0$), then
it is stochastically complete. -/
theorem isStochasticallyComplete_of_geodesicBallVolume_le_exp_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    (hcomplete : ∀ p : M, TauCeti.Manifold.IsGeodesicallyCompleteAt I M p)
    {x : M} {a C c : ℝ} (ha : 0 < a) (hC : 0 < C) (hc : 0 < c)
    (hvol : ∀ r ≥ a, geodesicBallVolume I x r ≤ C * Real.exp (c * r ^ 2)) :
    IsStochasticallyComplete I M := by
  have hb : 0 < max a 1 := lt_of_lt_of_le zero_lt_one (le_max_right a 1)
  have htend := tendsto_integral_div_max_log_of_le_exp_sq ha hC hc
    ((geodesicBallVolume_mono_of_isGeodesicallyCompleteAt (hcomplete x) x).monotoneOn (Ici a))
    (fun r hr ↦ geodesicBallVolume_pos_of_isGeodesicallyCompleteAt (hcomplete x)
      (ha.trans_le hr))
    hvol
  exact isStochasticallyComplete_of_grigoryan hcomplete hb htend

/-- Every compact smooth boundaryless Riemannian manifold whose metric distance is induced by the
Riemannian metric is stochastically complete. -/
theorem isStochasticallyComplete_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] :
    IsStochasticallyComplete I M := by
  by_cases hne : Nonempty M
  · obtain ⟨x⟩ := hne
    have hcomplete : ∀ p : M, TauCeti.Manifold.IsGeodesicallyCompleteAt I M p := fun p ↦
      (TauCeti.Manifold.completeSpace_iff_isGeodesicallyCompleteAt p).mp inferInstance
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    let Vtot : ℝ := (TauCeti.riemannianVolume I M univ).toReal
    have hfin_univ : TauCeti.riemannianVolume I M univ < ⊤ := isCompact_univ.measure_lt_top
    refine isStochasticallyComplete_of_geodesicBallVolume_le_exp_sq hcomplete (x := x)
      zero_lt_one (lt_of_lt_of_le zero_lt_one (le_max_right Vtot 1)) zero_lt_one fun r hr ↦ ?_
    have hball_le : geodesicBallVolume I x r ≤ Vtot := by
      rw [geodesicBallVolume_eq_toReal_riemannianVolume]
      exact ENNReal.toReal_mono hfin_univ.ne (measure_mono (subset_univ _))
    have hC_le : max Vtot 1 ≤ max Vtot 1 * Real.exp (1 * r ^ 2) :=
      le_mul_of_one_le_right (zero_lt_one.trans_le (le_max_right Vtot 1)).le
        (Real.one_le_exp (by positivity))
    exact hball_le.trans ((le_max_left Vtot 1).trans hC_le)
  · rw [not_nonempty_iff] at hne
    rw [isStochasticallyComplete_iff]
    exact fun x ↦ IsEmpty.elim hne x

/-- Every finite-dimensional real inner product space equipped with its canonical flat Riemannian
metric and Borel $\sigma$-algebra is stochastically complete. -/
theorem isStochasticallyComplete_euclidean
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    IsStochasticallyComplete 𝓘(ℝ, E) E := by
  have hcomplete : ∀ p : E, TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, E) E p := fun p ↦
    (TauCeti.Manifold.completeSpace_iff_isGeodesicallyCompleteAt p).mp inferInstance
  let V₁ : ℝ := (volume (Metric.ball (0 : E) 1)).toReal
  have hV₁_pos : 0 < V₁ := by
    refine ENNReal.toReal_pos ?_ (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne
    exact (Metric.isOpen_ball.measure_pos (volume : Measure E)
      (Metric.nonempty_ball.mpr zero_lt_one)).ne'
  let d : ℝ := Module.finrank ℝ E
  refine isStochasticallyComplete_of_geodesicBallVolume_le_exp_sq hcomplete (x := (0 : E))
    (a := 1) (C := V₁) (c := d + 1) zero_lt_one hV₁_pos (by positivity) fun r hr ↦ ?_
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rw [geodesicBallVolume_euclidean (0 : E) hr_pos]
  have hpow_le : r ^ Module.finrank ℝ E ≤ Real.exp ((d + 1) * r ^ 2) := by
    rw [← Real.rpow_natCast r (Module.finrank ℝ E), Real.rpow_def_of_pos hr_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log r ≤ r ^ 2 := by
      have h1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
      nlinarith [hr]
    have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
    have hmul : Real.log r * d ≤ (d + 1) * r ^ 2 := by
      have h2 : d * Real.log r ≤ d * r ^ 2 := mul_le_mul_of_nonneg_left hlog_le hd_nonneg
      nlinarith [sq_nonneg r]
    exact hmul
  simpa [V₁, mul_comm] using mul_le_mul_of_nonneg_right hpow_le hV₁_pos.le

end GrigoryanPillar

end ProbabilityTheory
