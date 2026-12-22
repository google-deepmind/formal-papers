module

public import PaperLib.Analysis.ODE.BarbalatSplit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.ODE.Gronwall

/-!
# Fradkov's Speed-Gradient Method and Adaptive Diffusive Synchronization

Continuous-time Lyapunov, Barbalat, and uniqueness theory for **Fradkov's speed-gradient adaptation
method** and **adaptive partial-state diffusive synchronization** on real normed and inner product
spaces (Fradkov 1990; Miroshnik, Nikiforov & Fradkov 2000; Fradkov 2007):

1. **Speed-gradient storage functional, dissipation, and monotone gain convergence**: we define
   `ODE.speedGradientLyapunov γ θStar Q θ = Q + ‖θ - θStar‖ ^ 2 / (2 * γ)` on any seminormed
   additive commutative group `P`, prove its evaluation, nonnegativity, sublevel parameter-norm
   bound, and Hilbert-space differentiation rules under $\dot{\theta} = -\gamma g(t)$, and establish
   Fradkov's continuous-time speed-gradient dissipation and Barbalat theorem
   (`ODE.tendsto_zero_of_speedGradient_dissipation`) together with scalar monotone gain convergence
   (`ODE.exists_tendsto_of_speedGradient_scalar_nonpos`).
2. **Adaptive partial-state diffusive synchronization of coupled planar/cascaded systems**: for
   error dynamics $\dot{e}_1 = F(t) - 2 \sigma(t) e_1$, $\dot{e}_2 = G(t)$ coupled only in the
   first coordinate via the adaptive speed-gradient gain law $\dot{\sigma} = 2 \gamma e_1^2$
   ($\gamma > 0$), where $F, G$ satisfy linear sector bounds and the uncoupled subsystem satisfies
   strict damping $e_2 G(t) \le L_{21} |e_1| |e_2| - \alpha e_2^2$ ($\alpha > 0$), we prove without
   any a priori boundedness assumption that $e_1(t) \to 0$, $e_2(t) \to 0$, and $\sigma(t)$
   converges monotonically to a finite limit (`ODE.tendsto_zero_of_adaptive_coupled_planar`).
3. **Backward uniqueness of the identical synchronization manifold and exclusion of finite-time
   synchronization**: for two trajectories $x_1, x_2 \colon \mathbb{R} \to E$ of an arbitrary real
   normed space $E$ governed by a locally Lipschitz vector field $v \colon E \to E$ and continuous
   bidirectional diffusive coupling $\pm \sigma(t) B(x_2 - x_1)$, backward time-reversal and
   Grönwall's inequality show that $x_1(T) = x_2(T)$ at any $T \ge 0$ forces $x_1 = x_2$ on $[0, T]$
   (`ODE.eq_of_coupled_locallyLipschitz_eq_at`), excluding exact synchronization in finite time
   whenever $x_1(0) \neq x_2(0)$ (`ODE.ne_of_coupled_locallyLipschitz_of_ne_zero`).
4. **Destabilizing-gain witness and sharpness counterexamples**: we construct an explicit global
   trajectory starting at negative, initially destabilizing coupling $\sigma(0) = -1 < 0$ where the
   goal functional $Q(t) = \tfrac{1}{2}(e_1^2 + e_2^2)$ initially increases ($Q'(0) = 2 > 0$, hence
   is not antitone on $[0, \infty)$) yet still achieves global asymptotic synchronization and finite
   gain convergence while remaining strictly nonzero at all finite times, alongside sharpness
   counterexamples for both $\alpha > 0$ and `LocallyLipschitz v`.

## Main declarations

* `ODE.speedGradientLyapunov`, `ODE.speedGradientLyapunov_def`, `ODE.speedGradientLyapunov_real`,
  `ODE.speedGradientLyapunov_self`, `ODE.le_speedGradientLyapunov`,
  `ODE.speedGradientLyapunov_nonneg`, `ODE.norm_sub_le_of_speedGradientLyapunov_le`,
  `ODE.hasDerivWithinAt_speedGradientLyapunov`, `ODE.hasDerivAt_speedGradientLyapunov`.
* `ODE.antitoneOn_speedGradientLyapunov`, `ODE.bounds_of_speedGradient_nonpos`,
  `ODE.integrableOn_of_speedGradient_dissipation`,
  `ODE.tendsto_zero_of_speedGradient_dissipation`,
  `ODE.tendsto_zero_of_speedGradient_dissipation_hasDerivAt`,
  `ODE.exists_tendsto_of_speedGradient_scalar_nonpos`,
  `ODE.exists_tendsto_of_speedGradient_scalar_nonpos_hasDerivAt`.
* `ODE.tendsto_zero_of_adaptive_coupled_planar`,
  `ODE.tendsto_zero_of_adaptive_coupled_planar_hasDerivAt`.
* `ODE.eq_of_coupled_locallyLipschitz_eq_at_Ici`, `ODE.ne_of_coupled_locallyLipschitz_of_ne_Ici`,
  `ODE.eq_of_coupled_locallyLipschitz_eq_at`, `ODE.ne_of_coupled_locallyLipschitz_of_ne_zero`.
* `ODE.exists_adaptive_coupled_planar_destabilizing_init_witness`,
  `ODE.not_tendsto_zero_adaptive_coupled_planar_alpha_zero`,
  `ODE.exists_coupled_continuous_finite_time_sync`.

## References

* A. V. Rybalko, D. M. Semenov, A. L. Fradkov, *Synchronization of Morris-Lecar mathematical
  models of neural activity*, arXiv:2311.06955 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace ODE

/-! ### 1. Speed-Gradient Storage Functional, Dissipation, and Monotone Gain Law -/

section StorageFunctional

/-- Fradkov's speed-gradient Lyapunov storage functional
`Q + ‖θ - θStar‖ ^ 2 / (2 * γ)`, combining a scalar goal value `Q : ℝ` with quadratic parameter
discrepancy relative to a reference parameter `θStar : P` at adaptation gain `γ : ℝ`. -/
noncomputable def speedGradientLyapunov {P : Type*} [SeminormedAddCommGroup P]
    (γ : ℝ) (θStar : P) (Q : ℝ) (θ : P) : ℝ :=
  Q + ‖θ - θStar‖ ^ 2 / (2 * γ)

/-- Definitional equation for `ODE.speedGradientLyapunov`. -/
theorem speedGradientLyapunov_def {P : Type*} [SeminormedAddCommGroup P]
    (γ : ℝ) (θStar : P) (Q : ℝ) (θ : P) :
    speedGradientLyapunov γ θStar Q θ = Q + ‖θ - θStar‖ ^ 2 / (2 * γ) :=
  rfl

/-- Scalar specialization of `ODE.speedGradientLyapunov` on `ℝ`, replacing `‖θ - θStar‖ ^ 2` by
`(θ - θStar) ^ 2`. -/
theorem speedGradientLyapunov_real (γ θStar Q θ : ℝ) :
    speedGradientLyapunov γ θStar Q θ = Q + (θ - θStar) ^ 2 / (2 * γ) := by
  rw [speedGradientLyapunov_def, Real.norm_eq_abs, sq_abs]

@[simp, grind =]
theorem speedGradientLyapunov_self {P : Type*} [SeminormedAddCommGroup P]
    (γ : ℝ) (θStar : P) (Q : ℝ) :
    speedGradientLyapunov γ θStar Q θStar = Q := by
  simp [speedGradientLyapunov_def]

/-- When `0 < γ`, the goal value `Q` is bounded above by `speedGradientLyapunov γ θStar Q θ`. -/
theorem le_speedGradientLyapunov {P : Type*} [SeminormedAddCommGroup P]
    {γ Q : ℝ} {θStar θ : P} (hγ : 0 < γ) :
    Q ≤ speedGradientLyapunov γ θStar Q θ := by
  rw [speedGradientLyapunov_def]
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))

/-- Nonnegativity of `ODE.speedGradientLyapunov` whenever `0 ≤ Q` and `0 < γ`. -/
theorem speedGradientLyapunov_nonneg {P : Type*} [SeminormedAddCommGroup P]
    {γ Q : ℝ} {θStar θ : P} (hQ : 0 ≤ Q) (hγ : 0 < γ) :
    0 ≤ speedGradientLyapunov γ θStar Q θ :=
  hQ.trans (le_speedGradientLyapunov hγ)

/-- Sublevel parameter-error bound: if `0 ≤ Q`, `0 < γ`, and
`speedGradientLyapunov γ θStar Q θ ≤ B`, then `‖θ - θStar‖ ≤ √(2 * γ * B)`. -/
theorem norm_sub_le_of_speedGradientLyapunov_le {P : Type*} [SeminormedAddCommGroup P]
    {γ Q B : ℝ} {θStar θ : P} (hQ : 0 ≤ Q) (hγ : 0 < γ)
    (hle : speedGradientLyapunov γ θStar Q θ ≤ B) :
    ‖θ - θStar‖ ≤ Real.sqrt (2 * γ * B) := by
  have h2γ : 0 < 2 * γ := by positivity
  have hdiv : ‖θ - θStar‖ ^ 2 / (2 * γ) ≤ B := by
    rw [speedGradientLyapunov_def] at hle
    linarith
  have hsq : ‖θ - θStar‖ ^ 2 ≤ 2 * γ * B := by
    have := (div_le_iff₀ h2γ).mp hdiv
    linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

end StorageFunctional

section SpeedGradientCalculus

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Within-set derivative of `t ↦ speedGradientLyapunov γ θStar (Q t) (θ t)` along the
speed-gradient adaptation law `HasDerivWithinAt θ (-γ • g) s t` for `0 < γ`. -/
theorem hasDerivWithinAt_speedGradientLyapunov {Q : ℝ → ℝ} {θ : ℝ → P}
    {γ Q' : ℝ} {θStar g : P} {s : Set ℝ} {t : ℝ} (hγ : 0 < γ)
    (hQ : HasDerivWithinAt Q Q' s t) (hθ : HasDerivWithinAt θ (-γ • g) s t) :
    HasDerivWithinAt (fun u ↦ speedGradientLyapunov γ θStar (Q u) (θ u))
      (Q' - ⟪θ t - θStar, g⟫) s t := by
  have hsub : HasDerivWithinAt (fun u ↦ θ u - θStar) (-γ • g) s t := hθ.sub_const θStar
  have hsq : HasDerivWithinAt (fun u ↦ ‖θ u - θStar‖ ^ 2)
      (2 * ⟪θ t - θStar, -γ • g⟫) s t := by
    have h1 : HasDerivWithinAt (fun u ↦ ‖θ u - θStar‖ ^ 2)
        (⟪θ t - θStar, -γ • g⟫ + ⟪-γ • g, θ t - θStar⟫) s t := by
      simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hsub hsub
    exact h1.congr_deriv (by rw [real_inner_comm (-γ • g) (θ t - θStar), two_mul])
  refine (hQ.add (hsq.div_const (2 * γ))).congr_deriv ?_
  rw [inner_smul_right]
  field_simp [hγ.ne']
  ring

/-- Two-sided derivative of `t ↦ speedGradientLyapunov γ θStar (Q t) (θ t)` along the
speed-gradient adaptation law `HasDerivAt θ (-γ • g) t` for `0 < γ`. -/
theorem hasDerivAt_speedGradientLyapunov {Q : ℝ → ℝ} {θ : ℝ → P}
    {γ Q' : ℝ} {θStar g : P} {t : ℝ} (hγ : 0 < γ)
    (hQ : HasDerivAt Q Q' t) (hθ : HasDerivAt θ (-γ • g) t) :
    HasDerivAt (fun u ↦ speedGradientLyapunov γ θStar (Q u) (θ u))
      (Q' - ⟪θ t - θStar, g⟫) t := by
  rw [← hasDerivWithinAt_univ] at hQ hθ ⊢
  exact hasDerivWithinAt_speedGradientLyapunov hγ hQ hθ

/-- Monotonicity of `ODE.speedGradientLyapunov` on `[t₀, ∞)` whenever Fradkov's speed-gradient
dissipation expression `Q' t - ⟪θ t - θStar, g t⟫` is nonpositive on `[t₀, ∞)`. -/
theorem antitoneOn_speedGradientLyapunov {Q Q' : ℝ → ℝ} {θ g : ℝ → P}
    {t₀ γ : ℝ} {θStar : P} (hγ : 0 < γ)
    (hQd : ∀ t ∈ Ici t₀, HasDerivWithinAt Q (Q' t) (Ici t₀) t)
    (hθd : ∀ t ∈ Ici t₀, HasDerivWithinAt θ (-γ • g t) (Ici t₀) t)
    (hdiss : ∀ t ∈ Ici t₀, Q' t - ⟪θ t - θStar, g t⟫ ≤ 0) :
    AntitoneOn (fun t ↦ speedGradientLyapunov γ θStar (Q t) (θ t)) (Ici t₀) := by
  let V : ℝ → ℝ := fun t ↦ speedGradientLyapunov γ θStar (Q t) (θ t)
  let V' : ℝ → ℝ := fun t ↦ Q' t - ⟪θ t - θStar, g t⟫
  have hVd : ∀ t ∈ Ici t₀, HasDerivWithinAt V (V' t) (Ici t₀) t := fun t ht ↦
    hasDerivWithinAt_speedGradientLyapunov hγ (hQd t ht) (hθd t ht)
  have hVc : ContinuousOn V (Ici t₀) := fun t ht ↦ (hVd t ht).continuousWithinAt
  intro a ha b _ hab
  have hle := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (g := V) (g' := V') (T := a) (lam := 0)
    (hVc.mono (Ici_subset_Ici.mpr ha))
    (fun s hs ↦ (hVd s (ha.trans hs)).mono (Ici_subset_Ici.mpr (ha.trans hs)))
    (fun s hs ↦ by simp only [neg_zero, zero_mul]; exact hdiss s (ha.trans hs)) hab
  simpa using hle

/-- Uniform goal and parameter-error bounds on `[t₀, ∞)` from nonpositive speed-gradient
dissipation and `0 ≤ Q t`. -/
theorem bounds_of_speedGradient_nonpos {Q Q' : ℝ → ℝ} {θ g : ℝ → P}
    {t₀ γ : ℝ} {θStar : P} (hγ : 0 < γ)
    (hQ_nn : ∀ t ∈ Ici t₀, 0 ≤ Q t)
    (hQd : ∀ t ∈ Ici t₀, HasDerivWithinAt Q (Q' t) (Ici t₀) t)
    (hθd : ∀ t ∈ Ici t₀, HasDerivWithinAt θ (-γ • g t) (Ici t₀) t)
    (hdiss : ∀ t ∈ Ici t₀, Q' t - ⟪θ t - θStar, g t⟫ ≤ 0)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    Q t ≤ speedGradientLyapunov γ θStar (Q t₀) (θ t₀) ∧
      ‖θ t - θStar‖ ≤ Real.sqrt (2 * γ * speedGradientLyapunov γ θStar (Q t₀) (θ t₀)) := by
  have hanti := antitoneOn_speedGradientLyapunov hγ hQd hθd hdiss
  have hVt : speedGradientLyapunov γ θStar (Q t) (θ t) ≤
      speedGradientLyapunov γ θStar (Q t₀) (θ t₀) :=
    hanti self_mem_Ici ht ht
  exact ⟨(le_speedGradientLyapunov hγ).trans hVt,
    norm_sub_le_of_speedGradientLyapunov_le (hQ_nn t ht) hγ hVt⟩

private lemma icc_mem_nhdsWithin_Ici_of_lt {a b u : ℝ} (hau : a ≤ u) (hub : u < b) :
    Icc a b ∈ 𝓝[Ici u] u :=
  mem_of_superset (inter_mem_nhdsWithin (Ici u) (Iio_mem_nhds hub))
    fun _ hs ↦ ⟨hau.trans hs.1, hs.2.le⟩

/-- Finite-horizon dissipation estimate and improper $L^1([t_0, \infty))$ integrability of a
continuous nonnegative error rate `r` under Fradkov's speed-gradient dissipation inequality
`Q' t - ⟪θ t - θStar, g t⟫ ≤ -c * r t` (`0 < γ`, `0 < c`). -/
theorem integrableOn_of_speedGradient_dissipation {Q Q' r : ℝ → ℝ} {θ g : ℝ → P}
    {t₀ γ c : ℝ} {θStar : P} (hγ : 0 < γ) (hc : 0 < c)
    (hQ_nn : ∀ t ∈ Ici t₀, 0 ≤ Q t)
    (hQd : ∀ t ∈ Ici t₀, HasDerivWithinAt Q (Q' t) (Ici t₀) t)
    (hθd : ∀ t ∈ Ici t₀, HasDerivWithinAt θ (-γ • g t) (Ici t₀) t)
    (hr_nn : ∀ t ∈ Ici t₀, 0 ≤ r t)
    (hdiss : ∀ t ∈ Ici t₀, Q' t - ⟪θ t - θStar, g t⟫ ≤ -c * r t)
    (hr_cont : ContinuousOn r (Ici t₀)) :
    (∀ t ∈ Ici t₀, c * ∫ s in t₀..t, r s ≤ speedGradientLyapunov γ θStar (Q t₀) (θ t₀)) ∧
      IntegrableOn r (Ici t₀) volume := by
  let V : ℝ → ℝ := fun t ↦ speedGradientLyapunov γ θStar (Q t) (θ t)
  let V' : ℝ → ℝ := fun t ↦ Q' t - ⟪θ t - θStar, g t⟫
  have hVd : ∀ t ∈ Ici t₀, HasDerivWithinAt V (V' t) (Ici t₀) t := fun t ht ↦
    hasDerivWithinAt_speedGradientLyapunov hγ (hQd t ht) (hθd t ht)
  have hVc : ContinuousOn V (Ici t₀) := fun t ht ↦ (hVd t ht).continuousWithinAt
  have hfin : ∀ t ∈ Ici t₀, c * ∫ s in t₀..t, r s ≤ V t₀ := fun t ht ↦ by
    let T : ℝ := t + 1
    have hsub_T : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
    have hprim_d : ∀ u ∈ Icc t₀ T,
        HasDerivWithinAt (fun x ↦ ∫ s in t₀..x, r s) (r u) (Icc t₀ T) u := fun u hu ↦ by
      have : Fact (u ∈ Icc t₀ T) := ⟨hu⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((hr_cont.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Ici_self)).intervalIntegrable)
        ((hr_cont.mono hsub_T).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u)
        ((hr_cont.mono hsub_T) u hu)
    have hprim_c : ContinuousOn (fun x ↦ ∫ s in t₀..x, r s) (Icc t₀ T) :=
      fun u hu ↦ (hprim_d u hu).continuousWithinAt
    let W : ℝ → ℝ := fun u ↦ V u + c * ∫ s in t₀..u, r s
    have hWc : ContinuousOn W (Icc t₀ t) :=
      (hVc.mono Icc_subset_Ici_self).add
        (continuousOn_const.mul (hprim_c.mono (Icc_subset_Icc_right (by dsimp [T]; linarith))))
    have hWd : ∀ u ∈ Ico t₀ t, HasDerivWithinAt W (V' u + c * r u) (Ici u) u := fun u hu ↦ by
      have huT : u ∈ Icc t₀ T := ⟨hu.1, by dsimp [T]; linarith [hu.2]⟩
      have hdR : HasDerivWithinAt (fun x ↦ ∫ s in t₀..x, r s) (r u) (Ici u) u :=
        (hprim_d u huT).mono_of_mem_nhdsWithin
          (icc_mem_nhdsWithin_Ici_of_lt hu.1 (by dsimp [T]; linarith [hu.2]))
      exact ((hVd u hu.1).mono (Ici_subset_Ici.mpr hu.1)).add (hdR.const_mul c)
    have hWle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := W)
      (V' := fun u ↦ V' u + c * r u) (a := t₀) (b := t) (lam := 0) hWc hWd
      (fun u hu ↦ by simp only [neg_zero, zero_mul]; dsimp [V']; linarith [hdiss u hu.1])
      ⟨ht, le_rfl⟩
    have hWt₀ : W t₀ = V t₀ := by simp [W]
    have hVt_nn : 0 ≤ V t := speedGradientLyapunov_nonneg (hQ_nn t ht) hγ
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, hWt₀] at hWle
    dsimp [W] at hWle
    linarith
  refine ⟨hfin, ?_⟩
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V t₀ / c) t₀
    (b := id) (l := atTop) ?_ tendsto_id ?_
  · intro b
    rw [id_eq]
    by_cases hle : b ≤ t₀
    · rw [Ioc_eq_empty_of_le hle]
      exact integrableOn_empty
    · exact ((hr_cont.mono (Icc_subset_Ici_self : Icc t₀ b ⊆ Ici t₀)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  · filter_upwards [eventually_ge_atTop t₀] with b hb
    have hnorm_eq : ∫ x in t₀..b, ‖r x‖ = ∫ x in t₀..b, r x := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hb] at hx
      exact Real.norm_of_nonneg (hr_nn x hx.1)
    rw [id_eq, hnorm_eq, le_div_iff₀ hc, mul_comm]
    exact hfin b hb

/-- **Fradkov's continuous-time speed-gradient dissipation and Barbalat theorem** (right-derivative
/ half-line `[t₀, ∞)` form): if `0 < γ`, `0 < c`, `Q ≥ 0` on `[t₀, ∞)`, `θ` follows the
speed-gradient law `HasDerivWithinAt θ (-γ • g t) (Ici t₀) t`, and
`Q' t - ⟪θ t - θStar, g t⟫ ≤ -c * r t` for a nonnegative uniformly continuous rate `r` on
`[t₀, ∞)`, then:
1. `t ↦ speedGradientLyapunov γ θStar (Q t) (θ t)` is antitone on `[t₀, ∞)`;
2. `Q t` and `‖θ t - θStar‖` are uniformly bounded on `[t₀, ∞)`;
3. `c * ∫ s in t₀..t, r s ≤ speedGradientLyapunov γ θStar (Q t₀) (θ t₀)` for all `t ≥ t₀`;
4. `r` is Lebesgue integrable on `[t₀, ∞)`; and
5. `r t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_speedGradient_dissipation {Q Q' r : ℝ → ℝ} {θ g : ℝ → P}
    {t₀ γ c : ℝ} {θStar : P} (hγ : 0 < γ) (hc : 0 < c)
    (hQ_nn : ∀ t ∈ Ici t₀, 0 ≤ Q t)
    (hQd : ∀ t ∈ Ici t₀, HasDerivWithinAt Q (Q' t) (Ici t₀) t)
    (hθd : ∀ t ∈ Ici t₀, HasDerivWithinAt θ (-γ • g t) (Ici t₀) t)
    (hr_nn : ∀ t ∈ Ici t₀, 0 ≤ r t)
    (hdiss : ∀ t ∈ Ici t₀, Q' t - ⟪θ t - θStar, g t⟫ ≤ -c * r t)
    (hr_uc : UniformContinuousOn r (Ici t₀)) :
    AntitoneOn (fun t ↦ speedGradientLyapunov γ θStar (Q t) (θ t)) (Ici t₀) ∧
      (∀ t ∈ Ici t₀, Q t ≤ speedGradientLyapunov γ θStar (Q t₀) (θ t₀) ∧
        ‖θ t - θStar‖ ≤ Real.sqrt (2 * γ * speedGradientLyapunov γ θStar (Q t₀) (θ t₀))) ∧
      (∀ t ∈ Ici t₀, c * ∫ s in t₀..t, r s ≤ speedGradientLyapunov γ θStar (Q t₀) (θ t₀)) ∧
      IntegrableOn r (Ici t₀) volume ∧
      Tendsto r atTop (𝓝 0) := by
  have hdiss_nonpos : ∀ t ∈ Ici t₀, Q' t - ⟪θ t - θStar, g t⟫ ≤ 0 := fun t ht ↦
    (hdiss t ht).trans (by nlinarith [hr_nn t ht])
  obtain ⟨hfin, hint⟩ := integrableOn_of_speedGradient_dissipation hγ hc hQ_nn hQd hθd hr_nn hdiss
    hr_uc.continuousOn
  exact ⟨antitoneOn_speedGradientLyapunov hγ hQd hθd hdiss_nonpos,
    fun t ht ↦ bounds_of_speedGradient_nonpos hγ hQ_nn hQd hθd hdiss_nonpos ht,
    hfin, hint, tendsto_zero_of_integrableOn_of_uniformContinuousOn hint hr_uc⟩

/-- **Fradkov's continuous-time speed-gradient dissipation and Barbalat theorem** (two-sided
`HasDerivAt` corollary on `[t₀, ∞)`). -/
theorem tendsto_zero_of_speedGradient_dissipation_hasDerivAt {Q Q' r : ℝ → ℝ} {θ g : ℝ → P}
    {t₀ γ c : ℝ} {θStar : P} (hγ : 0 < γ) (hc : 0 < c)
    (hQ_nn : ∀ t ∈ Ici t₀, 0 ≤ Q t)
    (hQd : ∀ t ∈ Ici t₀, HasDerivAt Q (Q' t) t)
    (hθd : ∀ t ∈ Ici t₀, HasDerivAt θ (-γ • g t) t)
    (hr_nn : ∀ t ∈ Ici t₀, 0 ≤ r t)
    (hdiss : ∀ t ∈ Ici t₀, Q' t - ⟪θ t - θStar, g t⟫ ≤ -c * r t)
    (hr_uc : UniformContinuousOn r (Ici t₀)) :
    AntitoneOn (fun t ↦ speedGradientLyapunov γ θStar (Q t) (θ t)) (Ici t₀) ∧
      (∀ t ∈ Ici t₀, Q t ≤ speedGradientLyapunov γ θStar (Q t₀) (θ t₀) ∧
        ‖θ t - θStar‖ ≤ Real.sqrt (2 * γ * speedGradientLyapunov γ θStar (Q t₀) (θ t₀))) ∧
      (∀ t ∈ Ici t₀, c * ∫ s in t₀..t, r s ≤ speedGradientLyapunov γ θStar (Q t₀) (θ t₀)) ∧
      IntegrableOn r (Ici t₀) volume ∧
      Tendsto r atTop (𝓝 0) :=
  tendsto_zero_of_speedGradient_dissipation hγ hc hQ_nn
    (fun t ht ↦ (hQd t ht).hasDerivWithinAt) (fun t ht ↦ (hθd t ht).hasDerivWithinAt)
    hr_nn hdiss hr_uc

end SpeedGradientCalculus

section ScalarGain

/-- **Monotone scalar gain convergence**: when a scalar parameter `θ : ℝ → ℝ` evolves under the
speed-gradient adaptation law `HasDerivWithinAt θ (-γ * g t) (Ici t₀) t` (`0 < γ`) with nonpositive
speed-gradient `g t ≤ 0` and nonpositive dissipation `Q' t - (θ t - θStar) * g t ≤ 0` relative to
a nonnegative goal functional `Q ≥ 0` on `[t₀, ∞)`, `θ` is monotone nondecreasing and bounded above
on `[t₀, ∞)` and converges to a finite asymptotic gain `θInf` as `t → +∞`. -/
theorem exists_tendsto_of_speedGradient_scalar_nonpos {Q Q' θ g : ℝ → ℝ}
    {t₀ γ θStar : ℝ} (hγ : 0 < γ)
    (hQ_nn : ∀ t ∈ Ici t₀, 0 ≤ Q t)
    (hQd : ∀ t ∈ Ici t₀, HasDerivWithinAt Q (Q' t) (Ici t₀) t)
    (hθd : ∀ t ∈ Ici t₀, HasDerivWithinAt θ (-γ * g t) (Ici t₀) t)
    (hdiss : ∀ t ∈ Ici t₀, Q' t - (θ t - θStar) * g t ≤ 0)
    (hg_np : ∀ t ∈ Ici t₀, g t ≤ 0) :
    MonotoneOn θ (Ici t₀) ∧ BddAbove (θ '' Ici t₀) ∧ ∃ θInf : ℝ, Tendsto θ atTop (𝓝 θInf) := by
  have hθd' : ∀ t ∈ Ici t₀, HasDerivWithinAt θ (-γ • g t) (Ici t₀) t := fun t ht ↦ by
    simpa only [smul_eq_mul] using hθd t ht
  have hdiss' : ∀ t ∈ Ici t₀, Q' t - ⟪θ t - θStar, g t⟫ ≤ 0 := fun t ht ↦ by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm (g t)] using hdiss t ht
  have hmono : MonotoneOn θ (Ici t₀) := by
    have hθc : ContinuousOn (fun t ↦ -θ t) (Ici t₀) :=
      fun t ht ↦ (hθd t ht).neg.continuousWithinAt
    intro a ha b _ hab
    have hle := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (g := fun t ↦ -θ t)
      (g' := fun t ↦ γ * g t) (T := a) (lam := 0)
      (hθc.mono (Ici_subset_Ici.mpr ha))
      (fun s hs ↦ (((hθd s (ha.trans hs)).neg).congr_deriv (by ring)).mono
        (Ici_subset_Ici.mpr (ha.trans hs)))
      (fun s hs ↦ by
        simp only [neg_zero, zero_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hγ.le (hg_np s (ha.trans hs)))
      hab
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    linarith
  let B : ℝ := θStar + Real.sqrt (2 * γ * speedGradientLyapunov γ θStar (Q t₀) (θ t₀))
  have hub : ∀ t ∈ Ici t₀, θ t ≤ B := fun t ht ↦ by
    have hb := (bounds_of_speedGradient_nonpos hγ hQ_nn hQd hθd' hdiss' ht).2
    rw [Real.norm_eq_abs] at hb
    dsimp [B]
    linarith [(abs_le.mp hb).2]
  have hbdd : BddAbove (θ '' Ici t₀) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hub t ht⟩
  let φ : ℝ → ℝ := fun s ↦ θ (max s t₀)
  have hφ_mono : Monotone φ := fun s₁ s₂ hs ↦
    hmono (le_max_right _ _) (le_max_right _ _) (max_le_max_right t₀ hs)
  have hφ_bdd : BddAbove (range φ) :=
    ⟨B, by rintro _ ⟨s, rfl⟩; exact hub (max s t₀) (le_max_right _ _)⟩
  refine ⟨hmono, hbdd, ⨆ s, φ s, (tendsto_atTop_ciSup hφ_mono hφ_bdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with s hs
  simp [φ, max_eq_left hs]

/-- Two-sided `HasDerivAt` corollary of `ODE.exists_tendsto_of_speedGradient_scalar_nonpos`. -/
theorem exists_tendsto_of_speedGradient_scalar_nonpos_hasDerivAt {Q Q' θ g : ℝ → ℝ}
    {t₀ γ θStar : ℝ} (hγ : 0 < γ)
    (hQ_nn : ∀ t ∈ Ici t₀, 0 ≤ Q t)
    (hQd : ∀ t ∈ Ici t₀, HasDerivAt Q (Q' t) t)
    (hθd : ∀ t ∈ Ici t₀, HasDerivAt θ (-γ * g t) t)
    (hdiss : ∀ t ∈ Ici t₀, Q' t - (θ t - θStar) * g t ≤ 0)
    (hg_np : ∀ t ∈ Ici t₀, g t ≤ 0) :
    MonotoneOn θ (Ici t₀) ∧ BddAbove (θ '' Ici t₀) ∧ ∃ θInf : ℝ, Tendsto θ atTop (𝓝 θInf) :=
  exists_tendsto_of_speedGradient_scalar_nonpos hγ hQ_nn
    (fun t ht ↦ (hQd t ht).hasDerivWithinAt) (fun t ht ↦ (hθd t ht).hasDerivWithinAt)
    hdiss hg_np

end ScalarGain

/-! ### 2. Adaptive Partial-State Diffusive Synchronization of Coupled Planar Systems -/

section AdaptiveCoupledPlanar

/-- **Adaptive partial-state diffusive synchronization of coupled planar/cascaded systems**:
suppose on `[t₀, ∞)` that `e₁, e₂, σ : ℝ → ℝ` satisfy
* `HasDerivWithinAt e₁ (F t - 2 * σ t * e₁ t) (Ici t₀) t`,
* `HasDerivWithinAt e₂ (G t) (Ici t₀) t`,
* `HasDerivWithinAt σ (2 * γ * e₁ t ^ 2) (Ici t₀) t` (`0 < γ`),
where `F, G : ℝ → ℝ` satisfy sector bounds `|F t| ≤ L₁₁ * |e₁ t| + L₁₂ * |e₂ t|` and
`|G t| ≤ L₂₁ * |e₁ t| + L₂₂ * |e₂ t|` (`0 ≤ Lᵢⱼ`) together with uncoupled-coordinate damping
`e₂ t * G t ≤ L₂₁ * |e₁ t| * |e₂ t| - α * e₂ t ^ 2` (`0 < α`). Then, without any separate a priori
boundedness assumption on `e₁`, `e₂`, or `σ`, both error coordinates converge to `0` as `t → +∞`
and `σ` is monotone nondecreasing, bounded above on `[t₀, ∞)`, and convergent to a finite
asymptotic gain `σInf`. -/
theorem tendsto_zero_of_adaptive_coupled_planar {e₁ e₂ σ F G : ℝ → ℝ}
    {t₀ γ L₁₁ L₁₂ L₂₁ L₂₂ α : ℝ}
    (hγ : 0 < γ) (hL₁₁ : 0 ≤ L₁₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁) (hL₂₂ : 0 ≤ L₂₂)
    (hα : 0 < α)
    (he₁ : ∀ t ∈ Ici t₀, HasDerivWithinAt e₁ (F t - 2 * σ t * e₁ t) (Ici t₀) t)
    (he₂ : ∀ t ∈ Ici t₀, HasDerivWithinAt e₂ (G t) (Ici t₀) t)
    (hσ : ∀ t ∈ Ici t₀, HasDerivWithinAt σ (2 * γ * e₁ t ^ 2) (Ici t₀) t)
    (hF : ∀ t ∈ Ici t₀, |F t| ≤ L₁₁ * |e₁ t| + L₁₂ * |e₂ t|)
    (hG : ∀ t ∈ Ici t₀, |G t| ≤ L₂₁ * |e₁ t| + L₂₂ * |e₂ t|)
    (he₂G : ∀ t ∈ Ici t₀, e₂ t * G t ≤ L₂₁ * |e₁ t| * |e₂ t| - α * e₂ t ^ 2) :
    Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) ∧
      MonotoneOn σ (Ici t₀) ∧ BddAbove (σ '' Ici t₀) ∧
      ∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf) := by
  let Q : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (e₁ t ^ 2 + e₂ t ^ 2)
  let Q' : ℝ → ℝ := fun t ↦ e₁ t * (F t - 2 * σ t * e₁ t) + e₂ t * G t
  let g : ℝ → ℝ := fun t ↦ -2 * e₁ t ^ 2
  let σStar : ℝ := (L₁₁ + (L₁₂ + L₂₁) ^ 2 / (2 * α) + α / 2) / 2
  have hQ_nn : ∀ t ∈ Ici t₀, 0 ≤ Q t := fun t _ ↦ by dsimp [Q]; positivity
  have hQd : ∀ t ∈ Ici t₀, HasDerivWithinAt Q (Q' t) (Ici t₀) t := fun t ht ↦ by
    have h1 := ((he₁ t ht).pow 2).add ((he₂ t ht).pow 2)
    refine (h1.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp [Q']
    ring
  have hσd_mul : ∀ t ∈ Ici t₀, HasDerivWithinAt σ (-γ * g t) (Ici t₀) t := fun t ht ↦
    (hσ t ht).congr_deriv (by dsimp [g]; ring)
  have hσd_smul : ∀ t ∈ Ici t₀, HasDerivWithinAt σ (-γ • g t) (Ici t₀) t := fun t ht ↦ by
    simpa only [smul_eq_mul] using hσd_mul t ht
  have hdiss_scalar : ∀ t ∈ Ici t₀, Q' t - (σ t - σStar) * g t ≤ -α * Q t := fun t ht ↦ by
    have he₁F : e₁ t * F t ≤ L₁₁ * e₁ t ^ 2 + L₁₂ * |e₁ t| * |e₂ t| := by
      calc e₁ t * F t ≤ |e₁ t * F t| := le_abs_self _
        _ = |e₁ t| * |F t| := abs_mul _ _
        _ ≤ |e₁ t| * (L₁₁ * |e₁ t| + L₁₂ * |e₂ t|) :=
            mul_le_mul_of_nonneg_left (hF t ht) (abs_nonneg _)
        _ = L₁₁ * e₁ t ^ 2 + L₁₂ * |e₁ t| * |e₂ t| := by
            linear_combination L₁₁ * sq_abs (e₁ t)
    have hyoung : (L₁₂ + L₂₁) * |e₁ t| * |e₂ t| ≤
        (α / 2) * e₂ t ^ 2 + ((L₁₂ + L₂₁) ^ 2 / (2 * α)) * e₁ t ^ 2 := by
      have hsq : 0 ≤ (α * |e₂ t| - (L₁₂ + L₂₁) * |e₁ t|) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (α * |e₂ t| - (L₁₂ + L₂₁) * |e₁ t|) ^ 2 / (2 * α) :=
        div_nonneg hsq (by positivity)
      have hexp : (α * |e₂ t| - (L₁₂ + L₂₁) * |e₁ t|) ^ 2 / (2 * α) =
          (α / 2) * e₂ t ^ 2 + ((L₁₂ + L₂₁) ^ 2 / (2 * α)) * e₁ t ^ 2 -
            (L₁₂ + L₂₁) * |e₁ t| * |e₂ t| := by
        have h1 : |e₁ t| ^ 2 = e₁ t ^ 2 := sq_abs _
        have h2 : |e₂ t| ^ 2 = e₂ t ^ 2 := sq_abs _
        field_simp [hα.ne']
        linear_combination α ^ 2 * h2 + (L₁₂ + L₂₁) ^ 2 * h1
      linarith
    have hid : Q' t - (σ t - σStar) * g t = e₁ t * F t + e₂ t * G t - 2 * σStar * e₁ t ^ 2 := by
      dsimp [Q', g]; ring
    have h2σ : 2 * σStar = L₁₁ + (L₁₂ + L₂₁) ^ 2 / (2 * α) + α / 2 := by dsimp [σStar]; ring
    rw [hid, h2σ]
    dsimp [Q]
    linarith [he₂G t ht]
  have hdiss_inner : ∀ t ∈ Ici t₀, Q' t - ⟪σ t - σStar, g t⟫ ≤ -α * Q t := fun t ht ↦ by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm (g t)] using hdiss_scalar t ht
  have hdiss_np : ∀ t ∈ Ici t₀, Q' t - ⟪σ t - σStar, g t⟫ ≤ 0 := fun t ht ↦
    (hdiss_inner t ht).trans (by nlinarith [hQ_nn t ht])
  let V₀ : ℝ := speedGradientLyapunov γ σStar (Q t₀) (σ t₀)
  let E_bd : ℝ := Real.sqrt (2 * V₀)
  let S_bd : ℝ := |σStar| + Real.sqrt (2 * γ * V₀)
  have hE_nn : 0 ≤ E_bd := Real.sqrt_nonneg _
  have hS_nn : 0 ≤ S_bd := by positivity
  have hbounds : ∀ t ∈ Ici t₀, |e₁ t| ≤ E_bd ∧ |e₂ t| ≤ E_bd ∧ |σ t| ≤ S_bd := fun t ht ↦ by
    obtain ⟨hQt, hσt⟩ := bounds_of_speedGradient_nonpos hγ hQ_nn hQd hσd_smul hdiss_np ht
    rw [Real.norm_eq_abs] at hσt
    have he₁_sq : e₁ t ^ 2 ≤ 2 * V₀ := by dsimp [Q] at hQt; nlinarith [sq_nonneg (e₂ t)]
    have he₂_sq : e₂ t ^ 2 ≤ 2 * V₀ := by dsimp [Q] at hQt; nlinarith [sq_nonneg (e₁ t)]
    have he₁_abs : |e₁ t| ≤ E_bd := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt he₁_sq
    have he₂_abs : |e₂ t| ≤ E_bd := by
      simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt he₂_sq
    have hσ_abs : |σ t| ≤ S_bd := by
      calc |σ t| = |(σ t - σStar) + σStar| := by rw [sub_add_cancel]
        _ ≤ |σ t - σStar| + |σStar| := abs_add_le _ _
        _ ≤ S_bd := by dsimp [S_bd]; linarith
    exact ⟨he₁_abs, he₂_abs, hσ_abs⟩
  let M : ℝ := E_bd * ((L₁₁ + L₁₂) * E_bd + 2 * S_bd * E_bd) + E_bd * ((L₂₁ + L₂₂) * E_bd)
  have hM_nn : 0 ≤ M := by positivity
  have hQ'_bd : ∀ t ∈ Ici t₀, ‖Q' t‖₊ ≤ M.toNNReal := fun t ht ↦ by
    obtain ⟨hb₁, hb₂, hbσ⟩ := hbounds t ht
    have hFt : |F t| ≤ (L₁₁ + L₁₂) * E_bd := by
      calc |F t| ≤ L₁₁ * |e₁ t| + L₁₂ * |e₂ t| := hF t ht
        _ ≤ L₁₁ * E_bd + L₁₂ * E_bd := by gcongr
        _ = (L₁₁ + L₁₂) * E_bd := by ring
    have hGt : |G t| ≤ (L₂₁ + L₂₂) * E_bd := by
      calc |G t| ≤ L₂₁ * |e₁ t| + L₂₂ * |e₂ t| := hG t ht
        _ ≤ L₂₁ * E_bd + L₂₂ * E_bd := by gcongr
        _ = (L₂₁ + L₂₂) * E_bd := by ring
    have h1 : |F t - 2 * σ t * e₁ t| ≤ (L₁₁ + L₁₂) * E_bd + 2 * S_bd * E_bd := by
      calc |F t - 2 * σ t * e₁ t| ≤ |F t| + |2 * σ t * e₁ t| := abs_sub _ _
        _ = |F t| + 2 * |σ t| * |e₁ t| := by
            rw [abs_mul (2 * σ t), abs_mul 2, abs_of_nonneg (a := (2 : ℝ)) two_pos.le]
        _ ≤ (L₁₁ + L₁₂) * E_bd + 2 * S_bd * E_bd := by gcongr
    have hQ'abs : |Q' t| ≤ M := by
      calc |Q' t| ≤ |e₁ t * (F t - 2 * σ t * e₁ t)| + |e₂ t * G t| := abs_add_le _ _
        _ = |e₁ t| * |F t - 2 * σ t * e₁ t| + |e₂ t| * |G t| := by rw [abs_mul, abs_mul]
        _ ≤ E_bd * ((L₁₁ + L₁₂) * E_bd + 2 * S_bd * E_bd) + E_bd * ((L₂₁ + L₂₂) * E_bd) := by
            gcongr
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal M hM_nn]
    exact hQ'abs
  have hQ_uc : UniformContinuousOn Q (Ici t₀) :=
    ((convex_Ici t₀).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hQd hQ'_bd).uniformContinuousOn
  have hQ_zero : Tendsto Q atTop (𝓝 0) :=
    (tendsto_zero_of_speedGradient_dissipation hγ hα hQ_nn hQd hσd_smul hQ_nn hdiss_inner
      hQ_uc).2.2.2.2
  have hsqrt_zero : Tendsto (fun t ↦ Real.sqrt (2 * Q t)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hQ_zero).sqrt
  have he₁_zero : Tendsto e₁ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_zero
      (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [Q]; nlinarith [sq_nonneg (e₂ t)])
  have he₂_zero : Tendsto e₂ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_zero
      (fun _ ↦ norm_nonneg _) fun t ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [Q]; nlinarith [sq_nonneg (e₁ t)])
  have hσ_lim := exists_tendsto_of_speedGradient_scalar_nonpos hγ hQ_nn hQd hσd_mul
    (fun t ht ↦ (hdiss_scalar t ht).trans (by nlinarith [hQ_nn t ht]))
    (fun t _ ↦ by dsimp [g]; nlinarith [sq_nonneg (e₁ t)])
  exact ⟨he₁_zero, he₂_zero, hσ_lim.1, hσ_lim.2.1, hσ_lim.2.2⟩

/-- Two-sided `HasDerivAt` corollary of `ODE.tendsto_zero_of_adaptive_coupled_planar`. -/
theorem tendsto_zero_of_adaptive_coupled_planar_hasDerivAt {e₁ e₂ σ F G : ℝ → ℝ}
    {t₀ γ L₁₁ L₁₂ L₂₁ L₂₂ α : ℝ}
    (hγ : 0 < γ) (hL₁₁ : 0 ≤ L₁₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂₁ : 0 ≤ L₂₁) (hL₂₂ : 0 ≤ L₂₂)
    (hα : 0 < α)
    (he₁ : ∀ t ∈ Ici t₀, HasDerivAt e₁ (F t - 2 * σ t * e₁ t) t)
    (he₂ : ∀ t ∈ Ici t₀, HasDerivAt e₂ (G t) t)
    (hσ : ∀ t ∈ Ici t₀, HasDerivAt σ (2 * γ * e₁ t ^ 2) t)
    (hF : ∀ t ∈ Ici t₀, |F t| ≤ L₁₁ * |e₁ t| + L₁₂ * |e₂ t|)
    (hG : ∀ t ∈ Ici t₀, |G t| ≤ L₂₁ * |e₁ t| + L₂₂ * |e₂ t|)
    (he₂G : ∀ t ∈ Ici t₀, e₂ t * G t ≤ L₂₁ * |e₁ t| * |e₂ t| - α * e₂ t ^ 2) :
    Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) ∧
      MonotoneOn σ (Ici t₀) ∧ BddAbove (σ '' Ici t₀) ∧
      ∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf) :=
  tendsto_zero_of_adaptive_coupled_planar hγ hL₁₁ hL₁₂ hL₂₁ hL₂₂ hα
    (fun t ht ↦ (he₁ t ht).hasDerivWithinAt)
    (fun t ht ↦ (he₂ t ht).hasDerivWithinAt)
    (fun t ht ↦ (hσ t ht).hasDerivWithinAt) hF hG he₂G

end AdaptiveCoupledPlanar

/-! ### 3. Backward Uniqueness of Identical Synchronization & Exclusion of Finite-Time Sync -/

section CoupledUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Backward uniqueness of the identical synchronization manifold on `[t₀, T]`**: if `v : E → E`
is locally Lipschitz on a real normed space `E`, `B : E →L[ℝ] E`, `σ : ℝ → ℝ` is continuous on
`[t₀, ∞)`, and `x₁, x₂ : ℝ → E` satisfy the bidirectionally diffusively coupled ODEs
`x₁' = v(x₁) + σ(t) • B(x₂ - x₁)` and `x₂' = v(x₂) + σ(t) • B(x₁ - x₂)` on `[t₀, ∞)`, then
`x₁ T = x₂ T` for any `T ≥ t₀` implies `EqOn x₁ x₂ (Icc t₀ T)` and `x₁ t₀ = x₂ t₀`. -/
theorem eq_of_coupled_locallyLipschitz_eq_at_Ici {v : E → E} {B : E →L[ℝ] E}
    {σ : ℝ → ℝ} {x₁ x₂ : ℝ → E} {t₀ T : ℝ}
    (hv : LocallyLipschitz v) (hσ : ContinuousOn σ (Ici t₀))
    (hx₁ : ∀ t ∈ Ici t₀, HasDerivWithinAt x₁ (v (x₁ t) + σ t • B (x₂ t - x₁ t)) (Ici t₀) t)
    (hx₂ : ∀ t ∈ Ici t₀, HasDerivWithinAt x₂ (v (x₂ t) + σ t • B (x₁ t - x₂ t)) (Ici t₀) t)
    (hT : t₀ ≤ T) (heqT : x₁ T = x₂ T) :
    EqOn x₁ x₂ (Icc t₀ T) ∧ x₁ t₀ = x₂ t₀ := by
  have heqOn : EqOn x₁ x₂ (Icc t₀ T) := by
    rcases hT.eq_or_lt with rfl | hlt
    · intro t ht
      obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
      exact heqT
    · have hx₁_c : ContinuousOn x₁ (Ici t₀) := fun t ht ↦ (hx₁ t ht).continuousWithinAt
      have hx₂_c : ContinuousOn x₂ (Ici t₀) := fun t ht ↦ (hx₂ t ht).continuousWithinAt
      have hx₁_cont : ContinuousOn x₁ (Icc t₀ T) := hx₁_c.mono Icc_subset_Ici_self
      have hx₂_cont : ContinuousOn x₂ (Icc t₀ T) := hx₂_c.mono Icc_subset_Ici_self
      let K : Set E := (x₁ '' Icc t₀ T) ∪ (x₂ '' Icc t₀ T)
      have hK_comp : IsCompact K :=
        (isCompact_Icc.image_of_continuousOn hx₁_cont).union
          (isCompact_Icc.image_of_continuousOn hx₂_cont)
      obtain ⟨L, hL⟩ := hv.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
      obtain ⟨M, hM⟩ :=
        isCompact_Icc.exists_bound_of_continuousOn (hσ.mono (Icc_subset_Ici_self : Icc t₀ T ⊆ _))
      let M' : ℝ := max M 0
      have hM'_nn : 0 ≤ M' := le_max_right _ _
      let Δ : ℝ := T - t₀
      let w : ℝ → E := fun s ↦ x₁ (T - s) - x₂ (T - s)
      let w' : ℝ → E := fun s ↦
        -(v (x₁ (T - s)) - v (x₂ (T - s)) - (2 * σ (T - s)) • B (w s))
      have hmaps : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 Δ) (Icc t₀ T) :=
        fun s hs ↦ ⟨by dsimp [Δ] at hs; linarith [hs.2], by linarith [hs.1]⟩
      have hw_cont : ContinuousOn w (Icc 0 Δ) :=
        (hx₁_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps).sub
          (hx₂_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps)
      have hw_deriv : ∀ s ∈ Ico 0 Δ, HasDerivWithinAt w (w' s) (Ici s) s := fun s hs ↦ by
        have ht_gt : t₀ < T - s := by dsimp [Δ] at hs; linarith [hs.2]
        have hd₁ : HasDerivAt x₁
            (v (x₁ (T - s)) + σ (T - s) • B (x₂ (T - s) - x₁ (T - s))) (T - s) :=
          (hx₁ (T - s) ht_gt.le).hasDerivAt (Ici_mem_nhds ht_gt)
        have hd₂ : HasDerivAt x₂
            (v (x₂ (T - s)) + σ (T - s) • B (x₁ (T - s) - x₂ (T - s))) (T - s) :=
          (hx₂ (T - s) ht_gt.le).hasDerivAt (Ici_mem_nhds ht_gt)
        have hde : HasDerivAt (fun u ↦ x₁ u - x₂ u)
            (v (x₁ (T - s)) - v (x₂ (T - s)) - (2 * σ (T - s)) • B (w s)) (T - s) := by
          refine (hd₁.sub hd₂).congr_deriv ?_
          have hBneg : B (x₂ (T - s) - x₁ (T - s)) = -B (w s) := by
            dsimp [w]
            rw [← neg_sub (x₁ (T - s)), map_neg]
          rw [hBneg, smul_neg, two_mul, add_smul]
          abel
        have hrev : HasDerivAt (fun u : ℝ ↦ T - u) (-1) s := by
          simpa using (hasDerivAt_id' s).const_sub T
        have hcomp : HasDerivAt w (w' s) s := by
          refine (hde.scomp s hrev).congr_deriv ?_
          dsimp [w']
          rw [neg_one_smul]
        exact hcomp.hasDerivWithinAt
      have hw_bd : ∀ s ∈ Ico 0 Δ, ‖w' s‖ ≤ ((L : ℝ) + 2 * M' * ‖B‖) * ‖w s‖ := fun s hs ↦ by
        have ht_mem : T - s ∈ Icc t₀ T := hmaps (Ico_subset_Icc_self hs)
        have hlip_s : ‖v (x₁ (T - s)) - v (x₂ (T - s))‖ ≤ (L : ℝ) * ‖w s‖ := by
          simpa only [dist_eq_norm, w] using
            hL.dist_le_mul _ (Or.inl ⟨T - s, ht_mem, rfl⟩) _ (Or.inr ⟨T - s, ht_mem, rfl⟩)
        have hσ_bd : |σ (T - s)| ≤ M' := by
          have h1 : |σ (T - s)| ≤ M := by simpa only [Real.norm_eq_abs] using hM (T - s) ht_mem
          exact h1.trans (le_max_left M 0)
        have hB_s : ‖(2 * σ (T - s)) • B (w s)‖ ≤ (2 * M' * ‖B‖) * ‖w s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg two_pos.le]
          calc (2 * |σ (T - s)|) * ‖B (w s)‖
              ≤ (2 * M') * (‖B‖ * ‖w s‖) :=
                mul_le_mul (by linarith) (B.le_opNorm (w s)) (norm_nonneg _) (by positivity)
            _ = (2 * M' * ‖B‖) * ‖w s‖ := by ring
        calc ‖w' s‖
            = ‖v (x₁ (T - s)) - v (x₂ (T - s)) - (2 * σ (T - s)) • B (w s)‖ := norm_neg _
          _ ≤ ‖v (x₁ (T - s)) - v (x₂ (T - s))‖ + ‖(2 * σ (T - s)) • B (w s)‖ := norm_sub_le _ _
          _ ≤ (L : ℝ) * ‖w s‖ + (2 * M' * ‖B‖) * ‖w s‖ := add_le_add hlip_s hB_s
          _ = ((L : ℝ) + 2 * M' * ‖B‖) * ‖w s‖ := by ring
      have hw_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hw_cont hw_deriv
        (by simp [w, heqT]) hw_bd
      intro t ht
      have hs_mem : T - t ∈ Icc 0 Δ := ⟨sub_nonneg.mpr ht.2, by dsimp [Δ]; linarith [ht.1]⟩
      have h0 := hw_zero (T - t) hs_mem
      dsimp [w] at h0
      rw [sub_sub_cancel] at h0
      exact sub_eq_zero.mp h0
  exact ⟨heqOn, heqOn ⟨le_rfl, hT⟩⟩

/-- **Exclusion of finite-time synchronization on `[t₀, ∞)`**: contrapositive of
`ODE.eq_of_coupled_locallyLipschitz_eq_at_Ici`. -/
theorem ne_of_coupled_locallyLipschitz_of_ne_Ici {v : E → E} {B : E →L[ℝ] E}
    {σ : ℝ → ℝ} {x₁ x₂ : ℝ → E} {t₀ : ℝ}
    (hv : LocallyLipschitz v) (hσ : ContinuousOn σ (Ici t₀))
    (hx₁ : ∀ t ∈ Ici t₀, HasDerivWithinAt x₁ (v (x₁ t) + σ t • B (x₂ t - x₁ t)) (Ici t₀) t)
    (hx₂ : ∀ t ∈ Ici t₀, HasDerivWithinAt x₂ (v (x₂ t) + σ t • B (x₁ t - x₂ t)) (Ici t₀) t)
    (hne : x₁ t₀ ≠ x₂ t₀) {t : ℝ} (ht : t ∈ Ici t₀) :
    x₁ t ≠ x₂ t ∧ 0 < ‖x₁ t - x₂ t‖ := by
  have hne_t : x₁ t ≠ x₂ t := fun heq ↦
    hne (eq_of_coupled_locallyLipschitz_eq_at_Ici hv hσ hx₁ hx₂ ht heq).2
  exact ⟨hne_t, norm_sub_pos_iff.mpr hne_t⟩

/-- **Backward uniqueness of the identical synchronization manifold on `[0, T]`**: if `v : E → E`
is locally Lipschitz on a real normed space `E`, `B : E →L[ℝ] E`, `σ : ℝ → ℝ` is continuous on
`[0, ∞)`, and `x₁, x₂ : ℝ → E` solve the bidirectionally diffusively coupled ODEs on `[0, ∞)`, then
`x₁ T = x₂ T` for some `T ≥ 0` forces `EqOn x₁ x₂ (Icc 0 T)` and `x₁ 0 = x₂ 0`. -/
theorem eq_of_coupled_locallyLipschitz_eq_at {v : E → E} {B : E →L[ℝ] E}
    {σ : ℝ → ℝ} {x₁ x₂ : ℝ → E} {T : ℝ}
    (hv : LocallyLipschitz v) (hσ : ContinuousOn σ (Ici 0))
    (hx₁ : ∀ t ∈ Ici 0, HasDerivWithinAt x₁ (v (x₁ t) + σ t • B (x₂ t - x₁ t)) (Ici 0) t)
    (hx₂ : ∀ t ∈ Ici 0, HasDerivWithinAt x₂ (v (x₂ t) + σ t • B (x₁ t - x₂ t)) (Ici 0) t)
    (hT : 0 ≤ T) (heqT : x₁ T = x₂ T) :
    EqOn x₁ x₂ (Icc 0 T) ∧ x₁ 0 = x₂ 0 :=
  eq_of_coupled_locallyLipschitz_eq_at_Ici hv hσ hx₁ hx₂ hT heqT

/-- **Exclusion of finite-time synchronization on `[0, ∞)`**: for any locally Lipschitz vector
field `v : E → E` and continuous coupling gain `σ` on `[0, ∞)`, coupled trajectories starting at
distinct initial states `x₁ 0 ≠ x₂ 0` satisfy `x₁ t ≠ x₂ t` and `0 < ‖x₁ t - x₂ t‖` at every
finite time `t ≥ 0`. -/
theorem ne_of_coupled_locallyLipschitz_of_ne_zero {v : E → E} {B : E →L[ℝ] E}
    {σ : ℝ → ℝ} {x₁ x₂ : ℝ → E}
    (hv : LocallyLipschitz v) (hσ : ContinuousOn σ (Ici 0))
    (hx₁ : ∀ t ∈ Ici 0, HasDerivWithinAt x₁ (v (x₁ t) + σ t • B (x₂ t - x₁ t)) (Ici 0) t)
    (hx₂ : ∀ t ∈ Ici 0, HasDerivWithinAt x₂ (v (x₂ t) + σ t • B (x₁ t - x₂ t)) (Ici 0) t)
    (hne : x₁ 0 ≠ x₂ 0) {t : ℝ} (ht : t ∈ Ici 0) :
    x₁ t ≠ x₂ t ∧ 0 < ‖x₁ t - x₂ t‖ :=
  ne_of_coupled_locallyLipschitz_of_ne_Ici hv hσ hx₁ hx₂ hne ht

end CoupledUniqueness

/-! ### 4. Destabilizing-Gain Positive Witness and Hypothesis-Sharpness Counterexamples -/

section Witnesses

/-- **Positive witness with negative destabilizing initial coupling**: the adaptive planar system
$\dot{e}_1 = e_2 - 2 \sigma e_1$, $\dot{e}_2 = -e_2$, $\dot{\sigma} = 2 e_1^2$ starting at
$(e_1(0), e_2(0), \sigma(0)) = (1, 0, -1)$ admits a global trajectory on `[0, ∞)` such that:
1. the initial coupling is strictly negative (`σ 0 = -1 < 0`);
2. the quadratic goal functional `t ↦ (1 / 2) * (e₁ t ^ 2 + e₂ t ^ 2)` has strictly positive right
   derivative `2 > 0` at `t = 0` and is **not** antitone on `[0, ∞)`;
3. nevertheless `e₁ t → 0` and `e₂ t → 0` as `t → +∞`, `(e₁ t, e₂ t) ≠ (0, 0)` for all `t ≥ 0`,
   and `σ` converges monotonically to a finite asymptotic gain `σInf`. -/
theorem exists_adaptive_coupled_planar_destabilizing_init_witness :
    ∃ e₁ e₂ σ : ℝ → ℝ,
      e₁ 0 = 1 ∧ e₂ 0 = 0 ∧ σ 0 = -1 ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt e₁ (e₂ t - 2 * σ t * e₁ t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt e₂ (-e₂ t) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt σ (2 * e₁ t ^ 2) (Ici 0) t) ∧
      HasDerivWithinAt (fun t ↦ (1 / 2 : ℝ) * (e₁ t ^ 2 + e₂ t ^ 2)) 2 (Ici 0) 0 ∧
      ¬ AntitoneOn (fun t ↦ (1 / 2 : ℝ) * (e₁ t ^ 2 + e₂ t ^ 2)) (Ici 0) ∧
      Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) ∧
      (∀ t ∈ Ici (0 : ℝ), (e₁ t, e₂ t) ≠ (0, 0)) ∧
      MonotoneOn σ (Ici 0) ∧ ∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf) := by
  let w : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ :=
    fun z ↦ ((z.1.2 - 2 * z.2 * z.1.1, -z.1.2), 2 * z.1.1 ^ 2)
  let z₀ : (ℝ × ℝ) × ℝ := ((1, 0), -1)
  let V : (ℝ × ℝ) × ℝ → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * (z.1.1 ^ 2 + z.1.2 ^ 2) + (z.2 - 1 / 2) ^ 2 / 2
  have hw_lip : LocallyLipschitzOn univ w :=
    (show ContDiff ℝ 1 w by fun_prop).locallyLipschitz.locallyLipschitzOn
  have hV_cont : ContinuousOn V univ := (show Continuous V by fun_prop).continuousOn
  have hsub : {z ∈ (univ : Set ((ℝ × ℝ) × ℝ)) | V z ≤ V z₀} ⊆ closedBall 0 4 := by
    rintro ⟨⟨a, b⟩, s⟩ ⟨_, hle⟩
    have hVz₀ : V z₀ = 13 / 8 := by dsimp [V, z₀]; norm_num
    rw [hVz₀] at hle
    have ha : |a| ≤ 4 := by
      have hsq : a ^ 2 ≤ 4 ^ 2 := by
        dsimp [V] at hle; nlinarith [sq_nonneg b, sq_nonneg (s - 1 / 2)]
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
        Real.sqrt_le_sqrt hsq
    have hb : |b| ≤ 4 := by
      have hsq : b ^ 2 ≤ 4 ^ 2 := by
        dsimp [V] at hle; nlinarith [sq_nonneg a, sq_nonneg (s - 1 / 2)]
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
        Real.sqrt_le_sqrt hsq
    have hs : |s| ≤ 4 := by
      have hsq : (s - 1 / 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        dsimp [V] at hle; nlinarith [sq_nonneg a, sq_nonneg b]
      have habs : |s - 1 / 2| ≤ 3 := by
        simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using
          Real.sqrt_le_sqrt hsq
      exact abs_le.mpr ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    rw [mem_closedBall_zero_iff]
    simp only [Prod.norm_mk, Real.norm_eq_abs, max_le_iff]
    exact ⟨⟨ha, hb⟩, hs⟩
  have hVd : ∀ T ≥ 0, ∀ z : ℝ → (ℝ × ℝ) × ℝ, IsLocalForwardODESol w univ z₀ T z →
      ∀ t ∈ Ico 0 T, ∃ d : ℝ, HasDerivWithinAt (V ∘ z) d (Ici t) t ∧ d ≤ 0 := by
    intro T _ z hz t ht
    have hzt := hz.hasDerivWithinAt_Ici ht
    have hd_a : HasDerivWithinAt (fun u ↦ (z u).1.1)
        ((z t).1.2 - 2 * (z t).2 * (z t).1.1) (Ici t) t := hzt.fst.fst
    have hd_b : HasDerivWithinAt (fun u ↦ (z u).1.2) (-(z t).1.2) (Ici t) t := hzt.fst.snd
    have hd_s : HasDerivWithinAt (fun u ↦ (z t |> fun _ ↦ (z u).2))
        (2 * (z t).1.1 ^ 2) (Ici t) t := hzt.snd
    let d : ℝ := (z t).1.1 * ((z t).1.2 - 2 * (z t).2 * (z t).1.1) +
      (z t).1.2 * (-(z t).1.2) + ((z t).2 - 1 / 2) * (2 * (z t).1.1 ^ 2)
    refine ⟨d, ?_, ?_⟩
    · have h1 := (((hd_a.pow 2).add (hd_b.pow 2)).const_mul (1 / 2 : ℝ)).add
        (((hd_s.sub_const (1 / 2 : ℝ)).pow 2).div_const 2)
      exact h1.congr_deriv (by dsimp [d]; ring)
    · dsimp [d]
      nlinarith [sq_nonneg ((z t).1.1 - (z t).1.2), sq_nonneg (z t).1.1, sq_nonneg (z t).1.2]
  obtain ⟨z, hz, _, _, _⟩ := exists_globalForwardODESol_of_lyapunov_deriv_nonpos isOpen_univ hw_lip
    (isCompact_closedBall (0 : (ℝ × ℝ) × ℝ) 4) (subset_univ _) trivial hV_cont hsub hVd
  let e₁ : ℝ → ℝ := fun t ↦ (z t).1.1
  let e₂ : ℝ → ℝ := fun t ↦ (z t).1.2
  let σ : ℝ → ℝ := fun t ↦ (z t).2
  have hz0 : z 0 = z₀ := hz.apply_zero
  have he₁0 : e₁ 0 = 1 := by simp [e₁, hz0, z₀]
  have he₂0 : e₂ 0 = 0 := by simp [e₂, hz0, z₀]
  have hσ0 : σ 0 = -1 := by simp [σ, hz0, z₀]
  have he₁d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt e₁ (e₂ t - 2 * σ t * e₁ t) (Ici 0) t :=
    fun t ht ↦ (hz.hasDerivWithinAt ht).fst.fst
  have he₂d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt e₂ (-e₂ t) (Ici 0) t :=
    fun t ht ↦ (hz.hasDerivWithinAt ht).fst.snd
  have hσd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt σ (2 * e₁ t ^ 2) (Ici 0) t :=
    fun t ht ↦ (hz.hasDerivWithinAt ht).snd
  let Q : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (e₁ t ^ 2 + e₂ t ^ 2)
  have hQd0 : HasDerivWithinAt Q 2 (Ici 0) 0 := by
    have h1 := (((he₁d 0 self_mem_Ici).pow 2).add ((he₂d 0 self_mem_Ici).pow 2)).const_mul
      (1 / 2 : ℝ)
    refine h1.congr_deriv ?_
    rw [he₁0, he₂0, hσ0]
    norm_num
  have hnot_anti : ¬ AntitoneOn Q (Ici 0) := by
    intro hanti
    have hslope : Tendsto (slope Q 0) (𝓝[>] 0) (𝓝 2) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hQd0).mono_left
        (nhdsWithin_mono 0 fun s (hs : 0 < s) ↦ ⟨hs.le, hs.ne'⟩)
    have hle : (2 : ℝ) ≤ 0 := le_of_tendsto hslope <|
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti self_mem_Ici ht.le ht.le))
          (sub_nonneg.mpr ht.le)
    linarith
  obtain ⟨he₁_lim, he₂_lim, hσ_mono, _, hσ_lim⟩ := tendsto_zero_of_adaptive_coupled_planar
    (t₀ := 0) (γ := 1) (L₁₁ := 0) (L₁₂ := 1) (L₂₁ := 0) (L₂₂ := 1) (α := 1)
    zero_lt_one le_rfl zero_le_one le_rfl zero_le_one zero_lt_one he₁d he₂d
    (fun t ht ↦ (hσd t ht).congr_deriv (by ring))
    (fun t _ ↦ by simp) (fun t _ ↦ by simp) (fun t _ ↦ by nlinarith)
  have hne : ∀ t ∈ Ici (0 : ℝ), (e₁ t, e₂ t) ≠ (0, 0) := by
    let v : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.2, -u.2)
    let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
    let x₁ : ℝ → ℝ × ℝ := fun t ↦ (1 / 2 : ℝ) • (z t).1
    let x₂ : ℝ → ℝ × ℝ := fun t ↦ (-(1 / 2 : ℝ)) • (z t).1
    have hv_lip : LocallyLipschitz v := (show ContDiff ℝ 1 v by fun_prop).locallyLipschitz
    have hσ_cont : ContinuousOn σ (Ici 0) := fun t ht ↦ (hσd t ht).continuousWithinAt
    have hx₁d : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt x₁ (v (x₁ t) + σ t • B (x₂ t - x₁ t)) (Ici 0) t := fun t ht ↦ by
      refine (HasDerivWithinAt.const_smul (1 / 2 : ℝ) (hz.hasDerivWithinAt ht).fst).congr_deriv ?_
      ext <;> simp [v, B, x₁, x₂, w, σ]; ring
    have hx₂d : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt x₂ (v (x₂ t) + σ t • B (x₁ t - x₂ t)) (Ici 0) t := fun t ht ↦ by
      refine (HasDerivWithinAt.const_smul (-(1 / 2 : ℝ))
        (hz.hasDerivWithinAt ht).fst).congr_deriv ?_
      ext <;> simp [v, B, x₁, x₂, w, σ]; ring
    have hne0 : x₁ 0 ≠ x₂ 0 := by
      intro h
      have h1 := congr_arg Prod.fst h
      simp [x₁, x₂, hz0, z₀] at h1
      norm_num at h1
    intro t ht hzero
    have hxt := (ne_of_coupled_locallyLipschitz_of_ne_zero hv_lip hσ_cont hx₁d hx₂d hne0 ht).1
    have hz1 : (z t).1 = (0, 0) := hzero
    exact hxt (by simp [x₁, x₂, hz1])
  exact ⟨e₁, e₂, σ, he₁0, he₂0, hσ0, he₁d, he₂d, hσd, hQd0, hnot_anti,
    he₁_lim, he₂_lim, hne, hσ_mono, hσ_lim⟩

/-- **Sharpness counterexample (`α = 0` in `ODE.tendsto_zero_of_adaptive_coupled_planar`)**:
when strict uncoupled damping `0 < α` is relaxed to `α = 0`, the constant functions `e₁ = 0`,
`e₂ = 1`, `σ = 1`, `F = 0`, `G = 0` satisfy every remaining hypothesis of
`ODE.tendsto_zero_of_adaptive_coupled_planar` (with `γ = 1` and `L₁₁ = L₁₂ = L₂₁ = L₂₂ = 0`), yet
`e₂` does not converge to `0` as `t → +∞`. -/
theorem not_tendsto_zero_adaptive_coupled_planar_alpha_zero :
    ∃ e₁ e₂ σ F G : ℝ → ℝ,
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt e₁ (F t - 2 * σ t * e₁ t) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt e₂ (G t) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt σ (2 * (1 : ℝ) * e₁ t ^ 2) t) ∧
      (∀ t ∈ Ici (0 : ℝ), |F t| ≤ 0 * |e₁ t| + 0 * |e₂ t|) ∧
      (∀ t ∈ Ici (0 : ℝ), |G t| ≤ 0 * |e₁ t| + 0 * |e₂ t|) ∧
      (∀ t ∈ Ici (0 : ℝ), e₂ t * G t ≤ 0 * |e₁ t| * |e₂ t| - 0 * e₂ t ^ 2) ∧
      ¬ Tendsto e₂ atTop (𝓝 0) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
    fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℝ),
    fun t _ ↦ hasDerivAt_const t (1 : ℝ),
    fun t _ ↦ by simpa using hasDerivAt_const t (1 : ℝ),
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, ?_⟩
  intro hlim
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h1

/-- **Sharpness counterexample (`LocallyLipschitz v` in
`ODE.ne_of_coupled_locallyLipschitz_of_ne_zero`)**: for the continuous (non-Lipschitz) vector
field `v(x) = -2 * sgn(x) * √|x|` on `ℝ` with `B = 0` and `σ = 0`, two trajectories starting at
distinct initial states `x₁ 0 = 1 ≠ -1 = x₂ 0` synchronize in finite time `x₁ 1 = 0 = x₂ 1`. -/
theorem exists_coupled_continuous_finite_time_sync :
    ∃ (v : ℝ → ℝ) (x₁ x₂ : ℝ → ℝ),
      Continuous v ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt x₁ (v (x₁ t) + (0 : ℝ) • (0 : ℝ →L[ℝ] ℝ) (x₂ t - x₁ t)) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivAt x₂ (v (x₂ t) + (0 : ℝ) • (0 : ℝ →L[ℝ] ℝ) (x₁ t - x₂ t)) t) ∧
      x₁ 0 ≠ x₂ 0 ∧ x₁ 1 = x₂ 1 := by
  let v : ℝ → ℝ := fun x ↦ if 0 ≤ x then -2 * Real.sqrt x else 2 * Real.sqrt (-x)
  let x₁ : ℝ → ℝ := fun t ↦ if t ≤ 1 then (1 - t) ^ 2 else 0
  let x₂ : ℝ → ℝ := fun t ↦ -x₁ t
  have hv_cont : Continuous v := by
    refine continuous_if_le continuous_const continuous_id
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
    intro x hx
    subst hx
    simp
  have hx₁_nn : ∀ t, 0 ≤ x₁ t := fun t ↦ by
    dsimp [x₁]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hx₁_deriv : ∀ t : ℝ, HasDerivAt x₁ (v (x₁ t)) t := by
    intro t
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hpar : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t :=
        ((((hasDerivAt_id' t).const_sub 1).pow 2).congr_deriv (by ring))
      have hev : x₁ =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - s) ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ite_eq_left hs.le
      have hvx : v (x₁ t) = -2 * (1 - t) := by
        have hxt : x₁ t = (1 - t) ^ 2 := ite_eq_left hlt.le
        rw [hxt]
        dsimp [v]
        rw [ite_eq_left (sq_nonneg _), Real.sqrt_sq (by linarith)]
      rw [hvx]
      exact hpar.congr_of_eventuallyEq hev
    · have hd_left : HasDerivWithinAt x₁ 0 (Iic 1) 1 := by
        have hpar : HasDerivWithinAt (fun s : ℝ ↦ (1 - s) ^ 2) 0 (Iic 1) 1 :=
          ((((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 2).congr_deriv (by ring)).hasDerivWithinAt
        exact hpar.congr (fun s hs ↦ ite_eq_left hs) (by simp [x₁])
      have hd_right : HasDerivWithinAt x₁ 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
          (fun s (hs : 1 ≤ s) ↦ by
            dsimp [x₁]
            split_ifs with h
            · obtain rfl : s = 1 := le_antisymm h hs; norm_num
            · rfl)
          (by simp [x₁])
      have hd_univ : HasDerivWithinAt x₁ 0 univ 1 := by
        rw [← Iic_union_Ici]
        exact hd_left.union hd_right
      have hv1 : v (x₁ 1) = 0 := by simp [v, x₁]
      rw [hv1, ← hasDerivWithinAt_univ]
      exact hd_univ
    · have hev : x₁ =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact ite_eq_right (not_le.mpr hs)
      have hvx : v (x₁ t) = 0 := by
        have hxt : x₁ t = 0 := ite_eq_right (not_le.mpr hgt)
        simp [v, hxt]
      rw [hvx]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hx₂_deriv : ∀ t : ℝ, HasDerivAt x₂ (v (x₂ t)) t := fun t ↦ by
    have hodd : v (x₂ t) = -v (x₁ t) := by
      rcases (hx₁_nn t).eq_or_lt with h0 | hpos
      · simp [x₂, ← h0, v]
      · dsimp [x₂, v]
        rw [ite_eq_right (not_le.mpr (neg_lt_zero.mpr hpos)), ite_eq_left hpos.le, neg_neg]
        ring
    rw [hodd]
    exact (hx₁_deriv t).neg
  refine ⟨v, x₁, x₂, hv_cont,
    fun t _ ↦ by simpa using hx₁_deriv t,
    fun t _ ↦ by simpa using hx₂_deriv t,
    by simp [x₁, x₂]; norm_num, by simp [x₁, x₂]⟩

end Witnesses

end ODE
