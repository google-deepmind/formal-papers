/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dissipative Differential Inequalities and Second-Order Gradient Systems

This module establishes differential-inequality integral comparison bounds, a Barbalat-type
asymptotic decay criterion, compactness $\omega$-limit existence, and energy-dissipation and
equilibrium cluster-point theorems for finite families of coupled second-order damped gradient
systems in real inner product spaces, all under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Differential-inequality integration and mean-value bounds**: integrating
   $\Phi'(t) \le -k w(t)$ over $[a, b]$ yields $k \int_a^b w(t)\,dt \le \Phi(a) - \Phi(b)$,
   implying scalar and inner-product-space vector integral bounds
   $\|f(b) - f(a)\| \le \int_a^b w(t)\,dt$ whenever $\|f'(t)\| \le w(t)$.
2. **Barbalat-type asymptotic decay**: if $F \ge F_{\min}$ satisfies $F'(t) \le -k_1 u(t)$ with
   $k_1 > 0$, $u \ge 0$, and uniformly bounded derivative $|u'(t)| \le M$ on $[0, \infty)$, then
   $F$ is nonincreasing on $[0, \infty)$ and $u(t) \to 0$ as $t \to \infty$.
3. **Second-order damped gradient systems**: for coupled equations
   $m_i \ddot{x}_i + c_i \dot{x}_i + \nabla_{x_i} U(x) = 0$ with $m_i, c_i > 0$ on a product
   $\iota \to E$ of real inner product spaces, the mechanical energy
   $E(t) = \frac{1}{2} \sum_i m_i \|v_i(t)\|^2 + U(x(t))$ dissipates at rate
   $-\sum_i c_i \|v_i(t)\|^2$. Along any trajectory confined to a compact set $K$, the energy is
   nonincreasing, the velocities decay to $0$, every $\omega$-limit cluster point $x_e$ is a
   critical point $\nabla U(x_e) = 0$, and $E(t) \downarrow U(x_e)$.
4. **Witness and sharpness examples**: a critically damped scalar harmonic oscillator
   $x(t) = (1 + t) e^{-t}$ instantiates the energy-monotonicity and velocity-decay theorem,
   while the undamped harmonic oscillator $x(t) = \cos t$ ($c = 0$) demonstrates that strict
   positivity of the damping coefficients cannot be relaxed to $c_i \ge 0$.

## Main declarations

* `ODE.integral_le_of_hasDerivAt_le_neg_mul`
* `ODE.abs_sub_le_integral_of_hasDerivAt_le`
* `ODE.tendsto_zero_of_hasDerivAt_le_neg_mul`
* `ODE.norm_sub_le_integral_of_hasDerivAt`
* `ODE.exists_cluster_point_of_isCompact`
* `ODE.opNorm_fderiv_le_sum_norm_grad`
* `ODE.hasDerivAt_energy_second_order`
* `ODE.tendsto_zero_and_antitone_energy_of_second_order`
* `ODE.gradU_eq_zero_and_tendsto_energy_of_cluster_point`
* `ODE.damped_gradient_decay_exp_witness`
* `ODE.undamped_oscillator_not_tendsto_zero`

## References

* Hemanta Ban, Seddik M. Djouadi, Kevin Tomsovic, *Distributed Attraction-Repulsion Potential
  for Multi-Agent Formation Control*, arXiv:2605.01161 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Topology
open scoped InnerProductSpace

section DissipativeGradientDecay

/-! ### Differential-Inequality Integration and Barbalat-Type Decay -/

/-- Integrating a differential inequality $\Phi'(t) \le -k w(t)$ over $[a, b]$ yields
$k \int_a^b w(t)\,dt \le \Phi(a) - \Phi(b)$. -/
theorem integral_le_of_hasDerivAt_le_neg_mul {Φ Φ' w : ℝ → ℝ} {k a b : ℝ}
    (hab : a ≤ b) (hw_cont : ContinuousOn w (Set.Icc a b))
    (hΦ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt Φ (Φ' t) t)
    (hle : ∀ t ∈ Set.Icc a b, Φ' t ≤ -k * w t) :
    k * ∫ t in a..b, w t ≤ Φ a - Φ b := by
  let proj : ℝ → ℝ := fun t ↦ max a (min t b)
  have hproj_cont : Continuous proj :=
    continuous_const.max (continuous_id.min continuous_const)
  have hproj_mem : ∀ t : ℝ, proj t ∈ Set.Icc a b :=
    fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hproj_eq : ∀ t ∈ Set.Icc a b, proj t = t := fun t ht ↦ by
    dsimp only [proj]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  let w₀ : ℝ → ℝ := fun t ↦ w (proj t)
  have hw₀_cont : Continuous w₀ := hw_cont.comp_continuous hproj_cont hproj_mem
  let G : ℝ → ℝ := fun t ↦ Φ t + k * ∫ s in a..t, w₀ s
  have hG_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt G (Φ' t + k * w t) t := fun t ht ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hw₀_cont.intervalIntegrable a t)
      (hw₀_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hw₀_cont.continuousAt
    rw [show w₀ t = w t from congrArg w (hproj_eq t ht)] at hint
    exact (hΦ_deriv t ht).add (hint.const_mul k)
  have hG_anti : AntitoneOn G (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hG_deriv t (interior_subset ht)).deriv]
        linarith [hle t (interior_subset ht)])
  have hGb_le : G b ≤ G a := hG_anti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hGa : G a = Φ a := by simp [G]
  have hint_eq : ∫ s in a..b, w₀ s = ∫ s in a..b, w s :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      exact congrArg w (hproj_eq t ht)
  rw [hGa] at hGb_le
  dsimp only [G] at hGb_le
  rw [hint_eq] at hGb_le
  linarith

/-- Scalar mean-value integral bound $|g(b) - g(a)| \le \int_a^b w(t)\,dt$ when $|g'(t)| \le w(t)$
on $[a, b]$. -/
theorem abs_sub_le_integral_of_hasDerivAt_le {g g' w : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw_cont : ContinuousOn w (Set.Icc a b))
    (hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Set.Icc a b, |g' t| ≤ w t) :
    |g b - g a| ≤ ∫ t in a..b, w t := by
  have h1 := integral_le_of_hasDerivAt_le_neg_mul (k := -1) hab hw_cont hg_deriv
    fun t ht ↦ by linarith [(abs_le.mp (hle t ht)).2]
  have h2 := integral_le_of_hasDerivAt_le_neg_mul (Φ := fun t ↦ -g t) (Φ' := fun t ↦ -g' t)
    (k := -1) hab hw_cont (fun t ht ↦ (hg_deriv t ht).neg)
    fun t ht ↦ by linarith [(abs_le.mp (hle t ht)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Barbalat-type decay lemma: if $F \ge F_{\min}$ satisfies $F'(t) \le -k_1 u(t)$ for $u(t) \ge 0$
with uniformly bounded derivative $|u'(t)| \le M$ on $[0, \infty)$, then $F$ is antitone on
$[0, \infty)$ and $u(t) \to 0$ as $t \to \infty$. -/
theorem tendsto_zero_of_hasDerivAt_le_neg_mul {F F' u u' : ℝ → ℝ} {k₁ F_min M : ℝ}
    (hk₁ : 0 < k₁) (hM : 0 < M)
    (hu_nonneg : ∀ t ≥ 0, 0 ≤ u t) (hF_min : ∀ t ≥ 0, F_min ≤ F t)
    (hF_deriv : ∀ t ≥ 0, HasDerivAt F (F' t) t) (hF'_le : ∀ t ≥ 0, F' t ≤ -k₁ * u t)
    (hu_deriv : ∀ t ≥ 0, HasDerivAt u (u' t) t) (hu'_bd : ∀ t ≥ 0, |u' t| ≤ M) :
    AntitoneOn F (Set.Ici 0) ∧ Tendsto u atTop (𝓝 0) := by
  have hu_cont : ContinuousOn u (Set.Ici 0) :=
    fun t ht ↦ (hu_deriv t ht).continuousAt.continuousWithinAt
  have hint_le : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → k₁ * ∫ s in a..b, u s ≤ F a - F b :=
    fun {a b} ha hab ↦ integral_le_of_hasDerivAt_le_neg_mul hab
      (hu_cont.mono fun s hs ↦ ha.trans hs.1)
      (fun s hs ↦ hF_deriv s (ha.trans hs.1))
      (fun s hs ↦ hF'_le s (ha.trans hs.1))
  have hF_anti : AntitoneOn F (Set.Ici 0) := fun a ha b _ hab ↦ by
    have h0 : 0 ≤ k₁ * ∫ s in a..b, u s :=
      mul_nonneg hk₁.le
        (intervalIntegral.integral_nonneg hab fun s hs ↦ hu_nonneg s (ha.trans hs.1))
    linarith [hint_le ha hab]
  refine ⟨hF_anti, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := by positivity
  let η : ℝ := k₁ * (ε / 2 * δ)
  have hη_pos : 0 < η := by positivity
  have hF_ne : (F '' Set.Ici (0 : ℝ)).Nonempty := ⟨F 0, 0, le_rfl, rfl⟩
  have hF_bdd : BddBelow (F '' Set.Ici (0 : ℝ)) := by
    refine ⟨F_min, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hF_min t ht
  obtain ⟨_, ⟨T, hT_nonneg, rfl⟩, hFT_lt⟩ :=
    exists_lt_of_csInf_lt hF_ne (lt_add_of_pos_right (sInf (F '' Set.Ici (0 : ℝ))) hη_pos)
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT_nonneg.trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg t ht0)]
  by_contra hnot
  push Not at hnot
  have hulb : ∀ s ∈ Set.Icc t (t + δ), ε / 2 ≤ u s := fun s hs ↦ by
    have hdiff := abs_sub_le_integral_of_hasDerivAt_le (w := fun _ ↦ M) hs.1 continuousOn_const
      (fun r hr ↦ hu_deriv r (ht0.trans hr.1))
      (fun r hr ↦ hu'_bd r (ht0.trans hr.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hdiff
    have hle : u t - u s ≤ (s - t) * M := by linarith [(abs_le.mp hdiff).1]
    have hsd : (s - t) * M ≤ δ * M :=
      mul_le_mul_of_nonneg_right (by linarith [hs.2]) hM.le
    have hδM : δ * M = ε / 2 := by dsimp only [δ]; field_simp
    linarith
  have hint_lb : ε / 2 * δ ≤ ∫ s in t..(t + δ), u s := by
    have hconst : ∫ _ in t..(t + δ), (ε / 2) = ε / 2 * δ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]; ring
    rw [← hconst]
    have htle : t ≤ t + δ := le_add_of_nonneg_right hδ_pos.le
    have hu_int : IntervalIntegrable u volume t (t + δ) :=
      (hu_cont.mono (fun s (hs : s ∈ Set.Icc t (t + δ)) ↦ ht0.trans hs.1)).intervalIntegrable_of_Icc
        htle
    exact intervalIntegral.integral_mono_on htle continuousOn_const.intervalIntegrable
      hu_int hulb
  have hF_td : sInf (F '' Set.Ici (0 : ℝ)) ≤ F (t + δ) :=
    csInf_le hF_bdd ⟨t + δ, add_nonneg ht0 hδ_pos.le, rfl⟩
  have hF_t : F t ≤ F T := hF_anti hT_nonneg ht0 ht
  have hint_ub := hint_le ht0 (le_add_of_nonneg_right hδ_pos.le : t ≤ t + δ)
  have hlt : k₁ * (ε / 2 * δ) ≤ k₁ * ∫ s in t..(t + δ), u s :=
    mul_le_mul_of_nonneg_left hint_lb hk₁.le
  dsimp only [η] at hFT_lt
  linarith

/-- Vector mean-value integral bound $\|f(b) - f(a)\| \le \int_a^b w(t)\,dt$ in a real inner
product space when $\|f'(t)\| \le w(t)$ on $[a, b]$. -/
theorem norm_sub_le_integral_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f f' : ℝ → E} {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hf_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Set.Icc a b, ‖f' t‖ ≤ w t) :
    ‖f b - f a‖ ≤ ∫ t in a..b, w t := by
  by_cases hzero : ‖f b - f a‖ = 0
  · rw [hzero]
    exact intervalIntegral.integral_nonneg hab fun t ht ↦ (norm_nonneg _).trans (hle t ht)
  · have hpos : 0 < ‖f b - f a‖ := (norm_nonneg _).lt_of_ne' hzero
    let u : E := ‖f b - f a‖⁻¹ • (f b - f a)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hzero]
    let g : ℝ → ℝ := fun t ↦ ⟪u, f t⟫_ℝ
    let g' : ℝ → ℝ := fun t ↦ ⟪u, f' t⟫_ℝ
    have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t := fun t ht ↦
      ((hasDerivAt_const t u).inner ℝ (hf_deriv t ht)).congr_deriv (by simp [g'])
    have hg'_le : ∀ t ∈ Set.Icc a b, |g' t| ≤ w t := fun t ht ↦ by
      calc |⟪u, f' t⟫_ℝ| ≤ ‖u‖ * ‖f' t‖ := abs_real_inner_le_norm u (f' t)
        _ = ‖f' t‖ := by rw [hu_norm, one_mul]
        _ ≤ w t := hle t ht
    have hbd := abs_sub_le_integral_of_hasDerivAt_le hab hw_cont hg_deriv hg'_le
    have hgb_ga : g b - g a = ‖f b - f a‖ := by
      dsimp only [g, u]
      rw [← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ hzero]
    rw [hgb_ga, abs_of_pos hpos] at hbd
    exact hbd

/-! ### Compactness Cluster Points and Product Gradient Operator-Norm Bound -/

/-- Any trajectory $x \colon [0, \infty) \to K$ in a compact metric subset $K$ has an $\omega$-limit
cluster point $x_e \in K$. -/
theorem exists_cluster_point_of_isCompact {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {x : ℝ → X} (hx : ∀ t ≥ 0, x t ∈ K) :
    ∃ x_e ∈ K, ∀ δ > 0, ∀ T : ℝ, ∃ t ≥ T, dist (x t) x_e < δ := by
  by_contra hnot
  push Not at hnot
  choose δ hδ_pos T hT using hnot
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y : K ↦ Metric.ball y.val (δ y.val y.property))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos y hy)⟩)
  let t : ℝ := ∑ y ∈ s, max (T y.val y.property) 0
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hxt := hs (hx t ht0)
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hxt
  obtain ⟨y, hys, hdist⟩ := hxt
  have hTy : T y.val y.property ≤ t := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun z : K ↦ max (T z.val z.property) 0)
      (fun _ _ ↦ le_max_right _ _) hys)
  exact not_lt_of_ge (hT y.val y.property t hTy) hdist

/-- Every continuous real-valued function on a compact set $K$ is bounded in absolute value by a
strictly positive constant $B > 0$. -/
private lemma exists_pos_abs_le_of_isCompact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ B > 0, ∀ y ∈ K, |f y| ≤ B := by
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove
  refine ⟨max C 0 + 1, by positivity, fun y hy ↦ ?_⟩
  have hyC : |f y| ≤ C := hC ⟨y, hy, rfl⟩
  linarith [le_max_left C 0]

/-- Operator-norm upper bound $\|DU(y)\| \le \sum_{i \in \iota} \|\nabla_{x_i} U(y)\|$ on a product
of real inner product spaces $\iota \to E$. -/
theorem opNorm_fderiv_le_sum_norm_grad {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : (ι → E) → ℝ} {g : ι → E} {y : ι → E}
    (hU : HasFDerivAt U
      (∑ i : ι, (innerSL ℝ (g i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i)) y) :
    ‖fderiv ℝ U y‖ ≤ ∑ i : ι, ‖g i‖ := by
  rw [hU.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) fun δx ↦ ?_
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, Real.norm_eq_abs]
  calc |∑ i : ι, ⟪g i, δx i⟫_ℝ|
      ≤ ∑ i : ι, |⟪g i, δx i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ‖g i‖ * ‖δx‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (abs_real_inner_le_norm (g i) (δx i)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm δx i) (norm_nonneg _))
    _ = (∑ i : ι, ‖g i‖) * ‖δx‖ := by rw [← Finset.sum_mul]

/-! ### Second-Order Damped Gradient Energy Dissipation and Cluster Points -/

/-- Instantaneous energy dissipation $\frac{d}{dt}(\frac{1}{2}\sum_i m_i \|v_i\|^2 + U(x)) =
-\sum_i c_i \|v_i\|^2$ for a general second-order damped gradient system. -/
theorem hasDerivAt_energy_second_order {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m c : ι → ℝ} (hm : ∀ i, 0 < m i)
    {U : (ι → E) → ℝ} {gradU : (ι → E) → (ι → E)}
    {x v : ℝ → (ι → E)} {t : ℝ}
    (hU_fderiv : HasFDerivAt U
      (∑ i : ι, (innerSL ℝ (gradU (x t) i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i)) (x t))
    (hdx : ∀ i, HasDerivAt (fun s ↦ x s i) (v t i) t)
    (hdv : ∀ i, HasDerivAt (fun s ↦ v s i)
      ((m i)⁻¹ • (-c i • v t i - gradU (x t) i)) t) :
    HasDerivAt (fun s ↦ (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2 + U (x s))
      (-∑ i : ι, c i * ‖v t i‖ ^ 2) t := by
  have hK : HasDerivAt (fun s ↦ (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2)
      (∑ i : ι, m i * ⟪v t i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ) t := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : ι, m i * ‖v s i‖ ^ 2)
        (∑ i : ι, m i * (2 * ⟪v t i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ)) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hinner := HasDerivAt.inner ℝ (hdv i) (hdv i)
      rw [real_inner_comm (v t i), ← two_mul] at hinner
      have hnorm : HasDerivAt (fun s ↦ ‖v s i‖ ^ 2)
          (2 * ⟪v t i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ) t := by
        simpa only [real_inner_self_eq_norm_sq] using hinner
      exact hnorm.const_mul (m i)
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hU_t : HasDerivAt (fun s ↦ U (x s)) (∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ) t := by
    have hd := hU_fderiv.comp_hasDerivAt t (hasDerivAt_pi.mpr hdx)
    simpa only [Function.comp_def, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, innerSL_apply_apply] using hd
  refine (hK.add hU_t).congr_deriv ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmi : m i ≠ 0 := (hm i).ne'
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (gradU (x t) i) (v t i)]
  field_simp [hmi]
  ring

/-- Energy monotonicity and velocity decay $v(t) \to 0$ for a second-order damped gradient
trajectory confined to a compact set $K$. -/
theorem tendsto_zero_and_antitone_energy_of_second_order
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m c : ι → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {U : (ι → E) → ℝ} {gradU : (ι → E) → (ι → E)}
    {K : Set (ι → E)} (hK : IsCompact K)
    (hU_cont : ContinuousOn U K)
    (hgrad_cont : ∀ i, ContinuousOn (fun z ↦ gradU z i) K)
    (hU_fderiv : ∀ y ∈ K, HasFDerivAt U
      (∑ i : ι, (innerSL ℝ (gradU y i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i)) y)
    {x v : ℝ → (ι → E)} (hxK : ∀ t ≥ 0, x t ∈ K)
    (hdx : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ x s i) (v t i) t)
    (hdv : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ v s i)
      ((m i)⁻¹ • (-c i • v t i - gradU (x t) i)) t) :
    let E_fun := fun s ↦ (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2 + U (x s)
    AntitoneOn E_fun (Set.Ici 0) ∧
      Tendsto (fun s ↦ ∑ i : ι, ‖v s i‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto v atTop (𝓝 0) := by
  intro E_fun
  obtain ⟨B_U, hB_U_pos, hB_U⟩ := exists_pos_abs_le_of_isCompact hK hU_cont
  have hB_G_ex : ∀ i : ι, ∃ B > 0, ∀ y ∈ K, |‖gradU y i‖| ≤ B := fun i ↦
    exists_pos_abs_le_of_isCompact hK (continuous_norm.comp_continuousOn (hgrad_cont i))
  choose B_G_i hB_G_i_pos hB_G_i using hB_G_ex
  let B_G : ℝ := ∑ i : ι, B_G_i i + 1
  have hB_G_pos : 0 < B_G := by
    have : 0 ≤ ∑ i : ι, B_G_i i := Finset.sum_nonneg fun i _ ↦ (hB_G_i_pos i).le
    positivity
  have hgrad_le : ∀ t ≥ 0, ∀ i : ι, ‖gradU (x t) i‖ ≤ B_G := fun t ht i ↦ by
    have h1 : ‖gradU (x t) i‖ ≤ B_G_i i :=
      (le_abs_self _).trans (hB_G_i i (x t) (hxK t ht))
    have h2 : B_G_i i ≤ ∑ j : ι, B_G_i j :=
      Finset.single_le_sum (f := B_G_i)
        (fun j _ ↦ (hB_G_i_pos j).le) (Finset.mem_univ i)
    dsimp only [B_G]
    linarith
  have hU_lb : ∀ t ≥ 0, -B_U ≤ U (x t) := fun t ht ↦
    neg_le_of_abs_le (hB_U (x t) (hxK t ht))
  have hE_lb : ∀ t ≥ 0, -B_U ≤ E_fun t := fun t ht ↦ by
    have hK_nonneg : 0 ≤ (1 / 2) * ∑ i : ι, m i * ‖v t i‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _))
    dsimp only [E_fun]
    linarith [hU_lb t ht]
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc i
  have hc_min_le : ∀ i : ι, c_min ≤ c i := fun i ↦ Finset.inf'_le c (Finset.mem_univ i)
  let m_min : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hm i
  have hm_min_le : ∀ i : ι, m_min ≤ m i := fun i ↦ Finset.inf'_le m (Finset.mem_univ i)
  let u : ℝ → ℝ := fun s ↦ ∑ i : ι, ‖v s i‖ ^ 2
  let E' : ℝ → ℝ := fun s ↦ -∑ i : ι, c i * ‖v s i‖ ^ 2
  have hE_deriv : ∀ t ≥ 0, HasDerivAt E_fun (E' t) t := fun t ht ↦
    hasDerivAt_energy_second_order hm (hU_fderiv (x t) (hxK t ht)) (hdx t ht) (hdv t ht)
  have hE'_le : ∀ t ≥ 0, E' t ≤ -c_min * u t := fun t _ ↦ by
    dsimp only [E', u]
    rw [neg_mul, neg_le_neg_iff, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc_min_le i) (sq_nonneg _)
  have hE_anti₀ : AntitoneOn E_fun (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hE_deriv t ht0).deriv]
        have hu_nonneg : 0 ≤ u t := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        nlinarith [hE'_le t ht0])
  let B_v : ℝ := Real.sqrt (2 * (|E_fun 0| + B_U + 1) / m_min)
  have hB_v_pos : 0 < B_v := Real.sqrt_pos.mpr (by positivity)
  have hv_le : ∀ t ≥ 0, ∀ i : ι, ‖v t i‖ ≤ B_v := fun t ht i ↦ by
    have hEt : E_fun t ≤ E_fun 0 := hE_anti₀ le_rfl ht ht
    have hK_le : (1 / 2) * (m_min * ‖v t i‖ ^ 2) ≤ |E_fun 0| + B_U + 1 := by
      have h1 : m_min * ‖v t i‖ ^ 2 ≤ m i * ‖v t i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hm_min_le i) (sq_nonneg _)
      have h2 : m i * ‖v t i‖ ^ 2 ≤ ∑ j : ι, m j * ‖v t j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : ι ↦ m j * ‖v t j‖ ^ 2)
          (fun j _ ↦ mul_nonneg (hm j).le (sq_nonneg _)) (Finset.mem_univ i)
      have h3 : (1 / 2) * ∑ j : ι, m j * ‖v t j‖ ^ 2 = E_fun t - U (x t) := by
        dsimp only [E_fun]; ring
      linarith [hU_lb t ht, le_abs_self (E_fun 0)]
    have hsq : ‖v t i‖ ^ 2 ≤ B_v ^ 2 := by
      dsimp only [B_v]
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ hm_min_pos]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hB_v_pos.le hsq
  let u' : ℝ → ℝ := fun t ↦
    ∑ i : ι, 2 * ⟪v t i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ
  have hu_deriv : ∀ t ≥ 0, HasDerivAt u (u' t) t := fun t ht ↦ by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hinner := HasDerivAt.inner ℝ (hdv t ht i) (hdv t ht i)
    rw [real_inner_comm (v t i), ← two_mul] at hinner
    simpa only [real_inner_self_eq_norm_sq] using hinner
  let M_u : ℝ := ∑ i : ι, 2 * B_v * (m i)⁻¹ * (c i * B_v + B_G) + 1
  have hM_u_pos : 0 < M_u := by
    have : 0 ≤ ∑ i : ι, 2 * B_v * (m i)⁻¹ * (c i * B_v + B_G) :=
      Finset.sum_nonneg fun i _ ↦ by
        have := hm i; have := hc i
        positivity
    positivity
  have hu'_bd : ∀ t ≥ 0, |u' t| ≤ M_u := fun t ht ↦ by
    have hsum_le : |u' t| ≤ ∑ i : ι, 2 * B_v * (m i)⁻¹ * (c i * B_v + B_G) := by
      calc |u' t| ≤ ∑ i : ι, |2 * ⟪v t i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, 2 * B_v * (m i)⁻¹ * (c i * B_v + B_G) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmi := hm i
            have hci := hc i
            rw [abs_mul, abs_of_pos zero_lt_two]
            have hcs := abs_real_inner_le_norm (v t i)
              ((m i)⁻¹ • (-c i • v t i - gradU (x t) i))
            have hnorm_acc : ‖(m i)⁻¹ • (-c i • v t i - gradU (x t) i)‖ ≤
                (m i)⁻¹ * (c i * B_v + B_G) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmi)]
              refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hmi).le
              calc ‖-c i • v t i - gradU (x t) i‖
                  ≤ ‖-c i • v t i‖ + ‖gradU (x t) i‖ := norm_sub_le _ _
                _ = c i * ‖v t i‖ + ‖gradU (x t) i‖ := by
                    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hci]
                _ ≤ c i * B_v + B_G :=
                    add_le_add (mul_le_mul_of_nonneg_left (hv_le t ht i) hci.le) (hgrad_le t ht i)
            calc 2 * |⟪v t i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ|
                ≤ 2 * (‖v t i‖ * ‖(m i)⁻¹ • (-c i • v t i - gradU (x t) i)‖) :=
                  mul_le_mul_of_nonneg_left hcs zero_le_two
              _ ≤ 2 * (B_v * ((m i)⁻¹ * (c i * B_v + B_G))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (hv_le t ht i) hnorm_acc (norm_nonneg _) hB_v_pos.le) zero_le_two
              _ = 2 * B_v * (m i)⁻¹ * (c i * B_v + B_G) := by ring
    linarith
  obtain ⟨hE_anti, hu_lim⟩ := tendsto_zero_of_hasDerivAt_le_neg_mul hc_min_pos hM_u_pos
    (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hE_lb hE_deriv hE'_le hu_deriv hu'_bd
  have hv_lim_i : ∀ i : ι, Tendsto (fun t ↦ v t i) atTop (𝓝 0) := fun i ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hu_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsqrt
    rw [← Real.sqrt_sq (norm_nonneg (v t i))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j : ι ↦ ‖v t j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact ⟨hE_anti, hu_lim, tendsto_pi_nhds.mpr hv_lim_i⟩

/-- Every $\omega$-limit cluster point $x_e$ of a second-order damped gradient trajectory satisfies
$\nabla U(x_e) = 0$, and the mechanical energy $E(t)$ converges monotonically down to $U(x_e)$. -/
theorem gradU_eq_zero_and_tendsto_energy_of_cluster_point
    {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m c : ι → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {U : (ι → E) → ℝ} {gradU : (ι → E) → (ι → E)}
    {x v : ℝ → (ι → E)} {x_e : ι → E}
    (hU_cont_xe : ContinuousAt U x_e)
    (hgrad_cont_xe : ∀ i, ContinuousAt (fun z ↦ gradU z i) x_e)
    (hdx : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ x s i) (v t i) t)
    (hdv : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ v s i)
      ((m i)⁻¹ • (-c i • v t i - gradU (x t) i)) t)
    (hE_anti : AntitoneOn (fun s ↦ (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2 + U (x s)) (Set.Ici 0))
    (hu_lim : Tendsto (fun s ↦ ∑ i : ι, ‖v s i‖ ^ 2) atTop (𝓝 0))
    (hv_lim : Tendsto v atTop (𝓝 0))
    (hcluster : ∀ δ > 0, ∀ T : ℝ, ∃ t ≥ T, dist (x t) x_e < δ) :
    gradU x_e = 0 ∧
      (∀ t ≥ 0, U x_e ≤ (1 / 2) * ∑ i : ι, m i * ‖v t i‖ ^ 2 + U (x t)) ∧
      Tendsto (fun s ↦ (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2 + U (x s)) atTop (𝓝 (U x_e)) := by
  have hgrad_zero : gradU x_e = 0 := by
    ext i : 1
    rw [Pi.zero_apply, ← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hnot
    push Not at hnot
    have hmi : 0 < m i := hm i
    have hci : 0 < c i := hc i
    let K_c : ℝ := 2 * m i + c i + 1
    have hK_c_pos : 0 < K_c := by positivity
    let η : ℝ := ‖gradU x_e i‖ / (2 * K_c)
    have hη_pos : 0 < η := div_pos hnot (by positivity)
    obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ :=
      Metric.continuousAt_iff.mp (hgrad_cont_xe i) η hη_pos
    let ε_v : ℝ := min η (δ_g / 2)
    have hε_v_pos : 0 < ε_v := lt_min hη_pos (half_pos hδ_g_pos)
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hv_lim ε_v hε_v_pos
    let T₁ : ℝ := max T₀ 0
    obtain ⟨t, ht_ge, hxt_dist⟩ := hcluster (δ_g / 2) (half_pos hδ_g_pos) T₁
    have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht_ge
    have ht_T₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht_ge
    have hv_small : ∀ s ≥ t, ‖v s‖ < ε_v := fun s hs ↦ by
      simpa only [dist_zero_right] using hT₀ s (ht_T₀.trans hs)
    have hxs_dist : ∀ s ∈ Set.Icc t (t + 1), dist (x s) x_e < δ_g := fun s hs ↦ by
      have hxs_xt : dist (x s) (x t) ≤ ε_v := by
        rw [dist_pi_le_iff hε_v_pos.le]
        intro j
        rw [dist_eq_norm]
        have hbd := norm_sub_le_integral_of_hasDerivAt (w := fun _ ↦ ε_v) hs.1 continuousOn_const
          (fun r hr ↦ hdx r (ht0.trans hr.1) j)
          (fun r hr ↦ (norm_le_pi_norm (v r) j).trans (hv_small r hr.1).le)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
        have hst : s - t ≤ 1 := by linarith [hs.2]
        have hmul_le : (s - t) * ε_v ≤ ε_v := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hst hε_v_pos.le
        exact hbd.trans hmul_le
      calc dist (x s) x_e ≤ dist (x s) (x t) + dist (x t) x_e := dist_triangle _ _ _
        _ < δ_g / 2 + δ_g / 2 :=
            add_lt_add_of_le_of_lt (hxs_xt.trans (min_le_right _ _)) hxt_dist
        _ = δ_g := add_halves δ_g
    let f : ℝ → E := fun s ↦ v s i + (s - t) • ((m i)⁻¹ • gradU x_e i)
    let f' : ℝ → E := fun s ↦
      (m i)⁻¹ • (-c i • v s i - gradU (x s) i) + (m i)⁻¹ • gradU x_e i
    have hf_deriv : ∀ s ∈ Set.Icc t (t + 1), HasDerivAt f (f' s) s := fun s hs ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ (r - t) • ((m i)⁻¹ • gradU x_e i))
          ((m i)⁻¹ • gradU x_e i) s := by
        simpa only [id_eq, one_smul] using
          ((hasDerivAt_id s).sub_const t).smul_const ((m i)⁻¹ • gradU x_e i)
      exact (hdv s (ht0.trans hs.1) i).add hlin
    have hf'_le : ∀ s ∈ Set.Icc t (t + 1), ‖f' s‖ ≤ (m i)⁻¹ * (c i + 1) * η := fun s hs ↦ by
      have h1 : f' s = (m i)⁻¹ • (-c i • v s i + (gradU x_e i - gradU (x s) i)) := by
        dsimp only [f']
        rw [← smul_add]
        congr 1
        abel
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmi), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hmi).le
      have hvi : ‖v s i‖ ≤ η :=
        ((norm_le_pi_norm (v s) i).trans (hv_small s hs.1).le).trans (min_le_left _ _)
      have hgi : ‖gradU x_e i - gradU (x s) i‖ ≤ η := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact (hδ_g (hxs_dist s hs)).le
      calc ‖-c i • v s i + (gradU x_e i - gradU (x s) i)‖
          ≤ ‖-c i • v s i‖ + ‖gradU x_e i - gradU (x s) i‖ := norm_add_le _ _
        _ = c i * ‖v s i‖ + ‖gradU x_e i - gradU (x s) i‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hci]
        _ ≤ c i * η + η := add_le_add (mul_le_mul_of_nonneg_left hvi hci.le) hgi
        _ = (c i + 1) * η := by ring
    have hft := norm_sub_le_integral_of_hasDerivAt (w := fun _ ↦ (m i)⁻¹ * (c i + 1) * η)
      (by linarith : t ≤ t + 1) continuousOn_const hf_deriv hf'_le
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hft
    have hdiff : f (t + 1) - f t = (v (t + 1) i - v t i) + (m i)⁻¹ • gradU x_e i := by
      dsimp only [f]
      rw [add_sub_cancel_left, one_smul, sub_self, zero_smul, add_zero]
      abel
    have hnorm_g : (m i)⁻¹ * ‖gradU x_e i‖ ≤
        ‖f (t + 1) - f t‖ + ‖v (t + 1) i‖ + ‖v t i‖ := by
      have h2 : (m i)⁻¹ • gradU x_e i = (f (t + 1) - f t) - v (t + 1) i + v t i := by
        rw [hdiff]; abel
      have h3 : ‖(m i)⁻¹ • gradU x_e i‖ ≤ ‖f (t + 1) - f t‖ + ‖v (t + 1) i‖ + ‖v t i‖ := by
        rw [h2]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmi)] at h3
    have hvt : ‖v t i‖ ≤ η :=
      ((norm_le_pi_norm (v t) i).trans (hv_small t le_rfl).le).trans (min_le_left _ _)
    have hvt1 : ‖v (t + 1) i‖ ≤ η :=
      ((norm_le_pi_norm (v (t + 1)) i).trans (hv_small (t + 1) (by linarith)).le).trans
        (min_le_left _ _)
    have hmul_m : ‖gradU x_e i‖ ≤ K_c * η := by
      have hle : (m i)⁻¹ * ‖gradU x_e i‖ ≤ ((m i)⁻¹ * (c i + 1) + 2) * η := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle hmi.le
      have hL : m i * ((m i)⁻¹ * ‖gradU x_e i‖) = ‖gradU x_e i‖ := by
        field_simp [hmi.ne']
      have hR : m i * (((m i)⁻¹ * (c i + 1) + 2) * η) = K_c * η := by
        dsimp only [K_c]; field_simp [hmi.ne']; ring
      linarith
    have hK_η : K_c * η = ‖gradU x_e i‖ / 2 := by
      dsimp only [η]; field_simp [hK_c_pos.ne']
    linarith
  let E_fun := fun s ↦ (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2 + U (x s)
  have hK_lim : Tendsto (fun s ↦ (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2) atTop (𝓝 0) := by
    let M_m : ℝ := ∑ i : ι, m i
    have hbd : ∀ s : ℝ, (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2 ≤
        ((1 / 2) * M_m) * ∑ i : ι, ‖v s i‖ ^ 2 := fun s ↦ by
      rw [mul_assoc, Finset.mul_sum (a := M_m)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Finset.single_le_sum (f := m) (fun j _ ↦ (hm j).le) (Finset.mem_univ i)
    have h0 : Tendsto (fun s ↦ ((1 / 2) * M_m) * ∑ i : ι, ‖v s i‖ ^ 2) atTop (𝓝 0) := by
      simpa using hu_lim.const_mul ((1 / 2) * M_m)
    exact squeeze_zero
      (fun s ↦ mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)))
      hbd h0
  have hE_near : ∀ ε > 0, ∀ T ≥ 0, ∃ t ≥ T, |E_fun t - U x_e| < ε := fun ε hε T hT ↦ by
    obtain ⟨T_K, hT_K⟩ := Metric.tendsto_atTop.mp hK_lim (ε / 2) (half_pos hε)
    obtain ⟨δ_U, hδ_U_pos, hδ_U⟩ := Metric.continuousAt_iff.mp hU_cont_xe (ε / 2) (half_pos hε)
    obtain ⟨t, ht_ge, hxt⟩ := hcluster δ_U hδ_U_pos (max T T_K)
    refine ⟨t, (le_max_left T T_K).trans ht_ge, ?_⟩
    have hKt : |(1 / 2) * ∑ i : ι, m i * ‖v t i‖ ^ 2| < ε / 2 := by
      simpa only [Real.dist_eq, sub_zero] using hT_K t ((le_max_right T T_K).trans ht_ge)
    have hUt : |U (x t) - U x_e| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ_U hxt
    have hdecomp : E_fun t - U x_e =
        (1 / 2) * ∑ i : ι, m i * ‖v t i‖ ^ 2 + (U (x t) - U x_e) := by
      dsimp only [E_fun]; ring
    rw [hdecomp]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hE_ge : ∀ t ≥ 0, U x_e ≤ E_fun t := fun t ht ↦ by
    by_contra hlt
    push Not at hlt
    obtain ⟨t₁, ht₁, hEt₁⟩ := hE_near (U x_e - E_fun t) (sub_pos.mpr hlt) t ht
    have hanti : E_fun t₁ ≤ E_fun t := hE_anti ht (ht.trans ht₁) ht₁
    linarith [(abs_lt.mp hEt₁).1]
  refine ⟨hgrad_zero, hE_ge, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨T, hT0, hET⟩ := hE_near ε hε 0 le_rfl
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT0.trans ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hE_ge t ht0))]
  have hanti : E_fun t ≤ E_fun T := hE_anti hT0 ht0 ht
  linarith [(abs_lt.mp hET).2]

/-! ### Witness and Sharpness Examples -/

/-- Fréchet derivative of the quadratic potential $U(y) = \frac{1}{2} y_0^2$ on
$\mathrm{Fin}\,1 \to \mathbb{R}$. -/
private lemma hasFDerivAt_half_sq_fin1 (y : Fin 1 → ℝ) :
    HasFDerivAt (fun z : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (z 0) ^ 2)
      (∑ i : Fin 1, (innerSL ℝ (y i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i)) y := by
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hsq : HasFDerivAt (fun z : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (z 0) ^ 2)
      ((y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y := by
    have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (y 0) (y 0) := by
      refine ((hasDerivAt_pow 2 (y 0)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      norm_num
      ring
    exact show HasFDerivAt ((fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) ∘ fun z : Fin 1 → ℝ ↦ z 0) _ y from
      hd.comp_hasFDerivAt y hproj
  refine hsq.congr_fderiv ?_
  ext δ
  simp
  ring

/-- Critically damped harmonic oscillator witness on $\mathrm{Fin}\,1 \to \mathbb{R}$ with
$m \equiv 1$, $c \equiv 2$, $U(y) = \frac{1}{2} y_0^2$, $x(t)_0 = (1 + t)e^{-t}$, and
$v(t)_0 = -t e^{-t}$: the trajectory remains in the compact ball $\overline{B}(0, 2)$, so
`ODE.tendsto_zero_and_antitone_energy_of_second_order` yields antitone mechanical energy and
velocity decay $v(t) \to 0$. -/
theorem damped_gradient_decay_exp_witness :
    let x : ℝ → (Fin 1 → ℝ) := fun t _ ↦ (1 + t) * Real.exp (-t)
    let v : ℝ → (Fin 1 → ℝ) := fun t _ ↦ -t * Real.exp (-t)
    let U : (Fin 1 → ℝ) → ℝ := fun y ↦ (1 / 2) * (y 0) ^ 2
    let E_fun : ℝ → ℝ := fun s ↦ (1 / 2) * ∑ i : Fin 1, (1 : ℝ) * ‖v s i‖ ^ 2 + U (x s)
    AntitoneOn E_fun (Set.Ici 0) ∧
      Tendsto (fun s ↦ ∑ i : Fin 1, ‖v s i‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto v atTop (𝓝 0) := by
  intro x v U E_fun
  have hK : IsCompact (Metric.closedBall (0 : Fin 1 → ℝ) 2) := isCompact_closedBall 0 2
  have hU_cont : ContinuousOn U (Metric.closedBall (0 : Fin 1 → ℝ) 2) :=
    ((continuous_const.mul ((continuous_apply (0 : Fin 1)).pow 2))).continuousOn
  have hgrad_cont : ∀ i : Fin 1,
      ContinuousOn (fun z : Fin 1 → ℝ ↦ z i) (Metric.closedBall (0 : Fin 1 → ℝ) 2) :=
    fun i ↦ (continuous_apply i).continuousOn
  have hxK : ∀ t ≥ 0, x t ∈ Metric.closedBall (0 : Fin 1 → ℝ) 2 := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
    have hle : (1 + t) * Real.exp (-t) ≤ 1 := by
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      calc (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hdx : ∀ t ≥ 0, ∀ i : Fin 1, HasDerivAt (fun s ↦ x s i) (v t i) t := fun t _ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    refine (h1.fun_mul h2).congr_deriv ?_
    dsimp only [v]
    ring
  have hdv : ∀ t ≥ 0, ∀ i : Fin 1, HasDerivAt (fun s ↦ v s i)
      ((1 : ℝ)⁻¹ • (-(2 : ℝ) • v t i - x t i)) t := fun t _ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    refine (h1.fun_mul h2).congr_deriv ?_
    dsimp only [x, v]
    simp only [smul_eq_mul, inv_one, one_mul]
    ring
  exact tendsto_zero_and_antitone_energy_of_second_order
    (m := fun _ ↦ 1) (c := fun _ ↦ 2) (gradU := id)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_two) hK hU_cont hgrad_cont
    (fun y _ ↦ hasFDerivAt_half_sq_fin1 y) hxK hdx hdv

/-- Sharpness counterexample showing that strict positivity $c_i > 0$ cannot be relaxed to
$c_i \ge 0$ in `ODE.tendsto_zero_and_antitone_energy_of_second_order`: the undamped harmonic
oscillator $x(t)_0 = \cos t$, $v(t)_0 = -\sin t$ on $\mathrm{Fin}\,1 \to \mathbb{R}$ with
$m \equiv 1$, $c \equiv 0$, and $U(y) = \frac{1}{2} y_0^2$ stays in the compact ball
$\overline{B}(0, 1)$ and solves the second-order system, yet $v(t)$ does not converge to $0$. -/
theorem undamped_oscillator_not_tendsto_zero :
    let x : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.cos t
    let v : ℝ → (Fin 1 → ℝ) := fun t _ ↦ -Real.sin t
    let U : (Fin 1 → ℝ) → ℝ := fun y ↦ (1 / 2) * (y 0) ^ 2
    let gradU : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y ↦ y
    (∀ t ≥ 0, x t ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1) ∧
    (∀ y ∈ Metric.closedBall (0 : Fin 1 → ℝ) 1,
      HasFDerivAt U
        (∑ i : Fin 1, (innerSL ℝ (gradU y i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i)) y) ∧
    (∀ t ≥ 0, ∀ i : Fin 1, HasDerivAt (fun s ↦ x s i) (v t i) t) ∧
    (∀ t ≥ 0, ∀ i : Fin 1, HasDerivAt (fun s ↦ v s i)
      ((1 : ℝ)⁻¹ • (-(0 : ℝ) • v t i - gradU (x t) i)) t) ∧
    ¬ Tendsto v atTop (𝓝 0) := by
  intro x v U gradU
  refine ⟨?_, fun y _ ↦ hasFDerivAt_half_sq_fin1 y, ?_, ?_, ?_⟩
  · intro t _
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one t
  · intro t _ _
    exact Real.hasDerivAt_cos t
  · intro t _ _
    refine (Real.hasDerivAt_sin t).neg.congr_deriv ?_
    dsimp only [x, v, gradU]
    simp only [smul_eq_mul, inv_one, one_mul, neg_zero, zero_mul, zero_sub]
  · intro hv
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hv (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt T
    let t : ℝ := Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
    have ht_ge : T ≤ t := by
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hn_le : (n : ℝ) ≤ (n : ℝ) * (2 * Real.pi) :=
        le_mul_of_one_le_right (Nat.cast_nonneg n) hpi
      dsimp only [t]
      linarith
    have hdist : dist (v t) 0 < 1 / 2 := hT t ht_ge
    have hnorm0 : ‖v t 0‖ < 1 / 2 := by
      calc ‖v t 0‖ ≤ ‖v t‖ := norm_le_pi_norm (v t) 0
        _ = dist (v t) 0 := (dist_zero_right (v t)).symm
        _ < 1 / 2 := hdist
    have hsin : Real.sin t = 1 := by
      dsimp only [t]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have hv0 : ‖v t 0‖ = 1 := by
      dsimp only [v]
      rw [hsin, Real.norm_eq_abs, abs_neg, abs_one]
    linarith

end DissipativeGradientDecay

end ODE
