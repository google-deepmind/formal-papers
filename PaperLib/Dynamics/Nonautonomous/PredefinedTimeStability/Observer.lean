module

public import PaperLib.Dynamics.Nonautonomous.PredefinedTimeStability.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Disturbance Observer Error Convergence

Exponential convergence, time-varying gain lower bounds, and uniform ultimate boundedness for
linear and nonlinear disturbance observer error dynamics:

1. **Observer transient settling time (`PaperLib.Dynamics.observerTransientTime`)**:
   Explicit transient duration
   $$T_{\mathrm{obs}}(L, a_{\min}, M, \varepsilon) =
     \frac{1}{L a_{\min}} \ln\!\left(\max\!\left(1, \frac{M}{\varepsilon}\right)\right)$$
   required for an initial disturbance estimation error bounded by $M \ge 0$ to enter an
   $\varepsilon$-neighborhood of the asymptotic error ball, with definitional unfolding
   (`PaperLib.Dynamics.observerTransientTime_def`), nonnegativity
   (`PaperLib.Dynamics.observerTransientTime_nonneg`), boundary simplifications, and monotonicity
   properties.
2. **Observer state and error differentiation**:
   Exact cancellation of the known plant drift $f_0(t)$ in the auxiliary observer state
   $\hat{d}(t) = z(t) + L x(t)$ (`PaperLib.Dynamics.observerEstimate_hasDerivAt`), yielding the
   linear time-varying error equation $e_d'(t) = -L a(t) e_d(t) + \dot{d}(t)$
   (`PaperLib.Dynamics.observerError_hasDerivAt`).
3. **Variation of constants and exponential convolution bound**:
   - `PaperLib.Dynamics.disturbanceObserver_variation_of_constants`: exact integral representation
     of $e_d(t)$ via the integrating factor $\exp(L \int_{t_0}^t a(u)\,\mathrm{d}u)$.
   - `PaperLib.Dynamics.disturbanceObserver_conv_bound`: exponential convolution bound
     $|e_d(t)| \le \exp(-L a_{\min}(t - t_0)) |e_d(t_0)| +
     \int_{t_0}^t \exp(-L a_{\min}(t - s)) |\eta(s)|\,\mathrm{d}s$.
4. **Exponential stability and uniform ultimate boundedness**:
   - `PaperLib.Dynamics.disturbanceObserver_exp_decay_of_zero`: exponential decay at rate
     $L a_{\min}$ and convergence $e_d(t) \to 0$ as $t \to \infty$ for constant disturbances
     ($\eta \equiv 0$).
   - `PaperLib.Dynamics.disturbanceObserver_uub_envelope`: explicit exponential-to-ball envelope,
     global maximum bound, positive invariance of the closed ball of radius
     $\bar{\eta} / (L a_{\min})$, and transient reaching time bound via
     `PaperLib.Dynamics.observerTransientTime`.
5. **Stability hierarchy bridge and sharpness witness**:
   - `PaperLib.Dynamics.disturbanceObserver_isLocallyLyapunovStable` and
     `PaperLib.Dynamics.disturbanceObserver_isLocallyAsymptoticallyStable`: connection to the
     general stability predicates in `PaperLib.Dynamics`.
   - `PaperLib.Dynamics.observerSharpTrajectory`: explicit constant-gain, constant-rate trajectory
     achieving exact equality in the uniform ultimate boundedness envelope and converging to
     $\bar{\eta} / (L a_{\min})$.

## Main definitions

- `PaperLib.Dynamics.observerTransientTime`, `PaperLib.Dynamics.observerSharpTrajectory`.

## Main results

- `PaperLib.Dynamics.observerTransientTime_def`, `PaperLib.Dynamics.observerTransientTime_nonneg`,
  `PaperLib.Dynamics.observerTransientTime_zero_left`,
  `PaperLib.Dynamics.observerTransientTime_zero_right`,
  `PaperLib.Dynamics.observerTransientTime_zero_M`,
  `PaperLib.Dynamics.observerTransientTime_eq_zero_of_le`,
  `PaperLib.Dynamics.observerTransientTime_eq_div_of_le`,
  `PaperLib.Dynamics.observerTransientTime_mono_M`,
  `PaperLib.Dynamics.observerTransientTime_anti_eps`.
- `PaperLib.Dynamics.observerEstimate_hasDerivAt`, `PaperLib.Dynamics.observerError_hasDerivAt`,
  `PaperLib.Dynamics.observerError_hasDerivAt_on`.
- `PaperLib.Dynamics.disturbanceObserver_variation_of_constants`,
  `PaperLib.Dynamics.disturbanceObserver_conv_bound`,
  `PaperLib.Dynamics.disturbanceObserver_exp_decay_of_zero`,
  `PaperLib.Dynamics.disturbanceObserver_uub_envelope`,
  `PaperLib.Dynamics.disturbanceObserver_uub_bound`,
  `PaperLib.Dynamics.disturbanceObserver_uub_max`,
  `PaperLib.Dynamics.disturbanceObserver_uub_ball_invariant`,
  `PaperLib.Dynamics.disturbanceObserver_uub_transient_bound`.
- `PaperLib.Dynamics.disturbanceObserver_isLocallyLyapunovStable`,
  `PaperLib.Dynamics.disturbanceObserver_isLocallyAsymptoticallyStable`,
  `PaperLib.Dynamics.observerSharpTrajectory_def`,
  `PaperLib.Dynamics.observerSharpTrajectory_hasDerivAt`,
  `PaperLib.Dynamics.observerSharpTrajectory_eq_envelope`,
  `PaperLib.Dynamics.observerSharpTrajectory_tendsto`.

## References

- A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides*, Mathematics and Its
  Applications, Springer Netherlands, 1988, DOI `10.1007/978-94-015-7793-9`.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied
  Mathematics **7**, Springer-Verlag, New York, 2001, DOI `10.1007/978-1-4613-0003-8`.
- C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Texts in Applied
  Mathematics **34**, Springer, New York, 2006, DOI `10.1007/0-387-35794-7`.
- J. D. Sánchez-Torres, D. Gómez-Gutiérrez, E. López, and A. G. Loukianov, *A class of
  predefined-time stable dynamical systems*, IMA J. Math. Control Inform. **35** (2017),
  Suppl. 1, i1–i29, DOI `10.1093/imamci/dnx004`.
- E. Jimenez-Rodriguez, A. J. Munoz-Vazquez, J. D. Sanchez-Torres, M. Defoort, and
  A. G. Loukianov, *A Lyapunov-Like Characterization of Predefined-Time Stability*, IEEE Trans.
  Automat. Control **65** (2020), no. 11, 4922–4927, DOI `10.1109/TAC.2020.2967555`.
* Alireza Mohammadi, Hafiz Malik, Masoud Abbaszadeh, *Generation of Wheel Lockup Attacks on
  Nonlinear Dynamics of Vehicle Traction*, arXiv:2112.09229 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Dynamics

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Observer Transient Settling Time -/

section TransientTime

/-- Transient time `Real.log (max 1 (M / eps)) / (L * aMin)` required for the disturbance
observer error starting with `|ed t₀| ≤ M` to enter an `eps`-neighborhood of the asymptotic error
ball of radius `ηBar / (L * aMin)`. -/
@[expose] noncomputable def observerTransientTime (L aMin M eps : ℝ) : ℝ :=
  Real.log (max 1 (M / eps)) / (L * aMin)

/-- Definitional unfolding of `PaperLib.Dynamics.observerTransientTime`. -/
theorem observerTransientTime_def (L aMin M eps : ℝ) :
    observerTransientTime L aMin M eps = Real.log (max 1 (M / eps)) / (L * aMin) :=
  rfl

/-- The observer transient time `observerTransientTime L aMin M eps` is nonnegative whenever
`0 ≤ L` and `0 ≤ aMin`. -/
theorem observerTransientTime_nonneg {L aMin : ℝ} (hL : 0 ≤ L) (haMin : 0 ≤ aMin)
    (M eps : ℝ) : 0 ≤ observerTransientTime L aMin M eps :=
  div_nonneg (Real.log_nonneg (le_max_left 1 (M / eps))) (mul_nonneg hL haMin)

/-- When the observer gain `L` vanishes, `observerTransientTime` evaluates to `0`. -/
@[simp]
theorem observerTransientTime_zero_left (aMin M eps : ℝ) :
    observerTransientTime 0 aMin M eps = 0 := by
  simp [observerTransientTime_def]

/-- When the input gain lower bound `aMin` vanishes, `observerTransientTime` evaluates to `0`. -/
@[simp]
theorem observerTransientTime_zero_right (L M eps : ℝ) :
    observerTransientTime L 0 M eps = 0 := by
  simp [observerTransientTime_def]

/-- When the initial error bound `M` is `0`, the transient time `observerTransientTime` is `0`. -/
@[simp]
theorem observerTransientTime_zero_M (L aMin eps : ℝ) :
    observerTransientTime L aMin 0 eps = 0 := by
  simp [observerTransientTime_def]

/-- If `M ≤ eps` with `0 < eps`, then the initial bound already lies within `eps` of the
asymptotic ball and `observerTransientTime L aMin M eps = 0`. -/
theorem observerTransientTime_eq_zero_of_le {L aMin M eps : ℝ}
    (heps : 0 < eps) (hMe : M ≤ eps) :
    observerTransientTime L aMin M eps = 0 := by
  have hdiv : M / eps ≤ 1 := (div_le_one heps).mpr hMe
  simp [observerTransientTime_def, max_eq_left hdiv]

/-- If `eps ≤ M` with `0 < eps`, then `observerTransientTime L aMin M eps` simplifies to
`Real.log (M / eps) / (L * aMin)`. -/
theorem observerTransientTime_eq_div_of_le {L aMin M eps : ℝ}
    (heps : 0 < eps) (heM : eps ≤ M) :
    observerTransientTime L aMin M eps = Real.log (M / eps) / (L * aMin) := by
  have hdiv : 1 ≤ M / eps := (one_le_div heps).mpr heM
  rw [observerTransientTime_def, max_eq_right hdiv]

/-- Monotonicity of `observerTransientTime` in the initial error bound `M`. -/
theorem observerTransientTime_mono_M {L aMin M₁ M₂ eps : ℝ}
    (hL : 0 ≤ L) (haMin : 0 ≤ aMin) (heps : 0 < eps) (hM : M₁ ≤ M₂) :
    observerTransientTime L aMin M₁ eps ≤ observerTransientTime L aMin M₂ eps := by
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg hL haMin)
  refine Real.log_le_log (by positivity) ?_
  exact max_le_max_left 1 (div_le_div_of_nonneg_right hM heps.le)

/-- Antitonicity of `observerTransientTime` in the tolerance `eps > 0` for `M ≥ 0`. -/
theorem observerTransientTime_anti_eps {L aMin M eps₁ eps₂ : ℝ}
    (hL : 0 ≤ L) (haMin : 0 ≤ aMin) (hM : 0 ≤ M) (heps₁ : 0 < eps₁) (heps : eps₁ ≤ eps₂) :
    observerTransientTime L aMin M eps₂ ≤ observerTransientTime L aMin M eps₁ := by
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg hL haMin)
  refine Real.log_le_log (by positivity) ?_
  exact max_le_max_left 1 (div_le_div_of_nonneg_left hM heps₁ heps)

end TransientTime

/-! ### 2. Observer State and Error Differentiation -/

section ObserverDynamics

/-- Differentiation identity for the disturbance observer estimate `dHat t = z t + L * x t`:
along a plant trajectory `x'(t) = f0 t + a t * d t` and auxiliary observer state
`z'(t) = -L * a t * (z t + L * x t) - L * f0 t`, the known drift `f0 t` cancels and
`dHat'(t) = L * a t * (d t - dHat t)`. -/
theorem observerEstimate_hasDerivAt {L t : ℝ} {x z d dHat f0 a : ℝ → ℝ}
    (hdHat : ∀ s, dHat s = z s + L * x s)
    (hx : HasDerivAt x (f0 t + a t * d t) t)
    (hz : HasDerivAt z (-L * a t * (z t + L * x t) - L * f0 t) t) :
    HasDerivAt dHat (L * a t * (d t - dHat t)) t := by
  have hsum : HasDerivAt (fun s ↦ z s + L * x s)
      ((-L * a t * (z t + L * x t) - L * f0 t) + L * (f0 t + a t * d t)) t :=
    hz.add (hx.const_mul L)
  have hfun : (fun s ↦ z s + L * x s) = dHat := funext fun s ↦ (hdHat s).symm
  have hval : (-L * a t * (z t + L * x t) - L * f0 t) + L * (f0 t + a t * d t) =
      L * a t * (d t - dHat t) := by
    rw [hdHat t]
    ring
  rw [hfun, hval] at hsum
  exact hsum

/-- Auxiliary observer state and estimation error differentiation lemma: if `dHat s = z s + L * x s`
everywhere and `x`, `z`, `d` satisfy the plant, observer, and disturbance derivative relations at
`t`, then `HasDerivAt dHat (L * a t * (d t - dHat t)) t` and
`HasDerivAt (fun s ↦ d s - dHat s) (-L * a t * (d t - dHat t) + dd t) t`. -/
theorem observerError_hasDerivAt {L t : ℝ} {x z d dHat f0 a dd : ℝ → ℝ}
    (hdHat : ∀ s, dHat s = z s + L * x s)
    (hx : HasDerivAt x (f0 t + a t * d t) t)
    (hz : HasDerivAt z (-L * a t * (z t + L * x t) - L * f0 t) t)
    (hd : HasDerivAt d (dd t) t) :
    HasDerivAt dHat (L * a t * (d t - dHat t)) t ∧
      HasDerivAt (fun s ↦ d s - dHat s) (-L * a t * (d t - dHat t) + dd t) t := by
  have hdHat' : HasDerivAt dHat (L * a t * (d t - dHat t)) t :=
    observerEstimate_hasDerivAt hdHat hx hz
  refine ⟨hdHat', ?_⟩
  have hsub := hd.sub hdHat'
  have hval : dd t - L * a t * (d t - dHat t) = -L * a t * (d t - dHat t) + dd t := by ring
  rwa [hval] at hsub

/-- Time-interval version of `PaperLib.Dynamics.observerError_hasDerivAt` for state-dependent
plant drift `f0 : ℝ → ℝ → ℝ` on `[t₀, ∞)`. -/
theorem observerError_hasDerivAt_on {t₀ L : ℝ} {x z d dHat a dd : ℝ → ℝ} {f0 : ℝ → ℝ → ℝ}
    (hdHat : ∀ s, dHat s = z s + L * x s)
    (hx : ∀ t ≥ t₀, HasDerivAt x (f0 t (x t) + a t * d t) t)
    (hz : ∀ t ≥ t₀, HasDerivAt z (-L * a t * (z t + L * x t) - L * f0 t (x t)) t)
    (hd : ∀ t ≥ t₀, HasDerivAt d (dd t) t) :
    ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ d s - dHat s) (-L * a t * (d t - dHat t) + dd t) t :=
  fun t ht ↦
    (observerError_hasDerivAt (f0 := fun s ↦ f0 s (x s))
      hdHat (hx t ht) (hz t ht) (hd t ht)).2

end ObserverDynamics

/-! ### 3. Integrating-Factor and Integral Comparison Helpers -/

section Helpers

private lemma intervalIntegrable_of_continuousOn_Icc {t₁ t₂ u v : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₁ t₂)) (hu : u ∈ Set.Icc t₁ t₂) (hv : v ∈ Set.Icc t₁ t₂) :
    IntervalIntegrable f volume u v :=
  (hf.mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable

private lemma primitive_hasDerivAt_on_Ioo {t₁ t₂ s : ℝ} {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Icc t₁ t₂)) (hs : s ∈ Set.Ioo t₁ t₂) :
    HasDerivAt (fun u ↦ ∫ v in t₁..u, a v) (a s) s := by
  have hint : IntervalIntegrable a volume t₁ s :=
    intervalIntegrable_of_continuousOn_Icc ha_cont
      (Set.left_mem_Icc.2 (hs.1.trans hs.2).le) ⟨hs.1.le, hs.2.le⟩
  have ha_Ioo : ContinuousOn a (Set.Ioo t₁ t₂) := ha_cont.mono Set.Ioo_subset_Icc_self
  have hcontAt : ContinuousAt a s := ha_Ioo.continuousAt (isOpen_Ioo.mem_nhds hs)
  have hmeas : StronglyMeasurableAtFilter a (𝓝 s) :=
    ha_Ioo.stronglyMeasurableAtFilter isOpen_Ioo s hs
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) (t₀ : ℝ) :
    Filter.Tendsto (fun t ↦ Real.exp (-c * (t - t₀))) Filter.atTop (𝓝 0) := by
  have harg : Filter.Tendsto (fun t ↦ c * (t - t₀)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc (tendsto_atTop_add_const_right Filter.atTop (-t₀) tendsto_id)
  have hcomp : (fun t ↦ Real.exp (-c * (t - t₀))) =
      (fun x ↦ Real.exp (-x)) ∘ (fun t ↦ c * (t - t₀)) := by
    ext t
    simp [Function.comp_apply, neg_mul]
  rw [hcomp]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp harg

private lemma variation_of_constants_on_Icc {t₁ t₂ L : ℝ} (ht₁₂ : t₁ ≤ t₂) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Icc t₁ t₂)) (hη_cont : ContinuousOn η (Set.Icc t₁ t₂))
    (hed_cont : ContinuousOn ed (Set.Icc t₁ t₂))
    (hderiv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt ed (-L * a t * ed t + η t) t) :
    ed t₂ = Real.exp (-L * ∫ u in t₁..t₂, a u) * ed t₁ +
      ∫ s in t₁..t₂,
        Real.exp (-L * ((∫ u in t₁..t₂, a u) - (∫ u in t₁..s, a u))) * η s := by
  rcases ht₁₂.eq_or_lt with rfl | _
  · simp
  let A : ℝ → ℝ := fun s ↦ ∫ u in t₁..s, a u
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (L * A s) * ed s
  let ψ' : ℝ → ℝ := fun s ↦ Real.exp (L * A s) * η s
  have ha_uIcc : ContinuousOn a (Set.uIcc t₁ t₂) := by
    rwa [Set.uIcc_of_le ht₁₂]
  have hA_cont : ContinuousOn A (Set.Icc t₁ t₂) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ha_uIcc.integrableOn_uIcc
    rwa [Set.uIcc_of_le ht₁₂] at hprim
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (L * A s)) (Set.Icc t₁ t₂) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hA_cont)
  have hψ_cont : ContinuousOn ψ (Set.Icc t₁ t₂) := hexp_cont.mul hed_cont
  have hψ_deriv : ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt ψ (ψ' s) s := by
    intro s hs
    have hA_s : HasDerivAt A (a s) s := primitive_hasDerivAt_on_Ioo ha_cont hs
    have hexp_s : HasDerivAt (fun u ↦ Real.exp (L * A u))
        (Real.exp (L * A s) * (L * a s)) s :=
      (hA_s.const_mul L).exp
    have hmul := hexp_s.mul (hderiv s hs)
    have hval : Real.exp (L * A s) * (L * a s) * ed s +
        Real.exp (L * A s) * (-L * a s * ed s + η s) = ψ' s := by
      dsimp [ψ']
      ring
    rwa [hval] at hmul
  have hψ'_int : IntervalIntegrable ψ' volume t₁ t₂ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht₁₂]
    exact hexp_cont.mul hη_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁₂ hψ_cont hψ_deriv hψ'_int
  have hψ₁ : ψ t₁ = ed t₁ := by
    simp [ψ, A]
  rw [hψ₁] at hftc
  have hψ₂ : ψ t₂ = ed t₁ + ∫ s in t₁..t₂, ψ' s := sub_eq_iff_eq_add'.mp hftc.symm
  have hmul_eq : Real.exp (-L * A t₂) * ψ t₂ =
      Real.exp (-L * A t₂) * (ed t₁ + ∫ s in t₁..t₂, ψ' s) :=
    congrArg (Real.exp (-L * A t₂) * ·) hψ₂
  have lhs_eq : Real.exp (-L * A t₂) * ψ t₂ = ed t₂ := by
    dsimp [ψ]
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have rhs_eq : Real.exp (-L * A t₂) * (ed t₁ + ∫ s in t₁..t₂, ψ' s) =
      Real.exp (-L * A t₂) * ed t₁ +
        ∫ s in t₁..t₂, Real.exp (-L * (A t₂ - A s)) * η s := by
    rw [mul_add, ← intervalIntegral.integral_const_mul (Real.exp (-L * A t₂))]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [ψ']
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  exact lhs_eq.symm.trans (hmul_eq.trans rhs_eq)

private lemma integral_a_sub_ge {t₀ aMin s t : ℝ} {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (ha_ge : ∀ u ≥ t₀, aMin ≤ a u)
    (hs : t₀ ≤ s) (hst : s ≤ t) :
    aMin * (t - s) ≤ (∫ u in t₀..t, a u) - (∫ u in t₀..s, a u) := by
  have ha_Icc : ContinuousOn a (Set.Icc t₀ t) := ha_cont.mono Set.Icc_subset_Ici_self
  have hat : IntervalIntegrable a volume t₀ t :=
    intervalIntegrable_of_continuousOn_Icc ha_Icc
      (Set.left_mem_Icc.2 (hs.trans hst)) (Set.right_mem_Icc.2 (hs.trans hst))
  have has : IntervalIntegrable a volume t₀ s :=
    intervalIntegrable_of_continuousOn_Icc ha_Icc
      (Set.left_mem_Icc.2 (hs.trans hst)) ⟨hs, hst⟩
  have hast : IntervalIntegrable a volume s t :=
    intervalIntegrable_of_continuousOn_Icc ha_Icc
      ⟨hs, hst⟩ (Set.right_mem_Icc.2 (hs.trans hst))
  rw [intervalIntegral.integral_interval_sub_left hat has]
  have hmono : (∫ _ in s..t, aMin) ≤ ∫ u in s..t, a u :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hast
      fun u hu ↦ ha_ge u (hs.trans hu.1)
  have hconst : (∫ _ in s..t, aMin) = aMin * (t - s) := by
    simp [smul_eq_mul, mul_comm]
  exact hconst ▸ hmono

private lemma intervalIntegrable_exp_decay_mul {L aMin t₀ t : ℝ} (ht : t₀ ≤ t)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc t₀ t)) :
    IntervalIntegrable (fun s ↦ Real.exp (-L * aMin * (t - s)) * g s) volume t₀ t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le ht]
  have hkern : ContinuousOn (fun s ↦ Real.exp (-L * aMin * (t - s))) (Set.Icc t₀ t) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul
        (continuous_const.sub continuous_id))).continuousOn
  exact hkern.mul hg

private lemma integral_exp_decay {c t₀ t : ℝ} (hc : 0 < c) :
    (∫ s in t₀..t, Real.exp (-c * (t - s))) = (1 - Real.exp (-c * (t - t₀))) / c := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-c * (t - s)) / c
  have hF_deriv : ∀ s ∈ Set.uIcc t₀ t, HasDerivAt F (Real.exp (-c * (t - s))) s := by
    intro s _
    have hlin : HasDerivAt (fun u ↦ -c * (t - u)) c s := by
      have hsub : HasDerivAt (fun u ↦ c * u - c * t) c s := by
        simpa using (hasDerivAt_id' s).const_mul c |>.sub_const (c * t)
      have hfun : (fun u ↦ c * u - c * t) = fun u ↦ -c * (t - u) := by
        ext u
        ring
      rwa [hfun] at hsub
    have hdiv := hlin.exp.div_const c
    have hval : Real.exp (-c * (t - s)) * c / c = Real.exp (-c * (t - s)) :=
      mul_div_cancel_right₀ _ hc.ne'
    rwa [hval] at hdiv
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-c * (t - s))) volume t₀ t :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp [F]
  rw [sub_self, mul_zero, Real.exp_zero, sub_div]

end Helpers

/-! ### 4. Disturbance Observer Convergence and Ultimate Boundedness -/

section ConvergenceTheorems

/-- Exact variation-of-constants representation for the disturbance observer error dynamics
`ed'(t) = -L * a t * ed t + η t` on `[t₀, ∞)`. -/
theorem disturbanceObserver_variation_of_constants
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (hη_cont : ContinuousOn η (Set.Ici t₀))
    (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt ed (-L * a t * ed t + η t) t) :
    ∀ t ≥ t₀,
      ed t = Real.exp (-L * ∫ u in t₀..t, a u) * ed t₀ +
        ∫ s in t₀..t,
          Real.exp (-L * ((∫ u in t₀..t, a u) - (∫ u in t₀..s, a u))) * η s := by
  intro t ht
  have hed_cont : ContinuousOn ed (Set.Icc t₀ t) := fun s hs ↦
    (hderiv s hs.1).continuousAt.continuousWithinAt
  have hvoc := variation_of_constants_on_Icc ht
    (ha_cont.mono Set.Icc_subset_Ici_self)
    (hη_cont.mono Set.Icc_subset_Ici_self)
    hed_cont
    fun s hs ↦ hderiv s hs.1.le
  have hA_nonneg : 0 ≤ ∫ u in t₀..t, a u := by
    have hsub := integral_a_sub_ge ha_cont ha_ge le_rfl ht
    have hprod : 0 ≤ aMin * (t - t₀) := mul_nonneg haMin.le (sub_nonneg.mpr ht)
    have h0 : (∫ u in t₀..t₀, a u) = 0 := intervalIntegral.integral_same
    linarith
  have hexp_pos : 0 < Real.exp (L * ∫ u in t₀..t, a u) :=
    zero_lt_one.trans_le (Real.one_le_exp (mul_nonneg hL.le hA_nonneg))
  refine mul_left_cancel₀ hexp_pos.ne' ?_
  rw [hvoc]

/-- Exponential-convolution upper bound for the disturbance observer error `|ed t|` under the
uniform input gain lower bound `aMin ≤ a t` on `[t₀, ∞)`. -/
theorem disturbanceObserver_conv_bound
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (hη_cont : ContinuousOn η (Set.Ici t₀))
    (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt ed (-L * a t * ed t + η t) t) :
    ∀ t ≥ t₀,
      |ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀| +
        ∫ s in t₀..t, Real.exp (-L * aMin * (t - s)) * |η s| := by
  intro t ht
  have hvoc := disturbanceObserver_variation_of_constants
    hL haMin ha_cont hη_cont ha_ge hderiv t ht
  let A : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, a u
  have hexp_bound : ∀ s, t₀ ≤ s → s ≤ t →
      Real.exp (-L * (A t - A s)) ≤ Real.exp (-L * aMin * (t - s)) := by
    intro s hs hst
    refine Real.exp_le_exp.mpr ?_
    have hsub := integral_a_sub_ge ha_cont ha_ge hs hst
    have hmul := mul_le_mul_of_nonneg_left hsub hL.le
    linarith
  have hterm1 : |Real.exp (-L * A t) * ed t₀| ≤
      Real.exp (-L * aMin * (t - t₀)) * |ed t₀| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h0 : Real.exp (-L * A t) ≤ Real.exp (-L * aMin * (t - t₀)) := by
      simpa [A] using hexp_bound t₀ le_rfl ht
    exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
  have ha_uIcc : ContinuousOn a (Set.uIcc t₀ t) := by
    rw [Set.uIcc_of_le ht]
    exact ha_cont.mono Set.Icc_subset_Ici_self
  have hA_cont : ContinuousOn A (Set.Icc t₀ t) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ha_uIcc.integrableOn_uIcc
    rwa [Set.uIcc_of_le ht] at hprim
  have hf1_int : IntervalIntegrable
      (fun s ↦ |Real.exp (-L * (A t - A s)) * η s|) volume t₀ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht]
    have hkern : ContinuousOn (fun s ↦ Real.exp (-L * (A t - A s))) (Set.Icc t₀ t) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.sub hA_cont))
    exact (hkern.mul (hη_cont.mono Set.Icc_subset_Ici_self)).abs
  have hf2_int : IntervalIntegrable
      (fun s ↦ Real.exp (-L * aMin * (t - s)) * |η s|) volume t₀ t :=
    intervalIntegrable_exp_decay_mul ht (hη_cont.mono Set.Icc_subset_Ici_self).abs
  have hterm2 : |∫ s in t₀..t, Real.exp (-L * (A t - A s)) * η s| ≤
      ∫ s in t₀..t, Real.exp (-L * aMin * (t - s)) * |η s| := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    refine intervalIntegral.integral_mono_on ht hf1_int hf2_int fun s hs ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hexp_bound s hs.1 hs.2) (abs_nonneg _)
  calc
    |ed t| = |Real.exp (-L * A t) * ed t₀ +
        ∫ s in t₀..t, Real.exp (-L * (A t - A s)) * η s| := by rw [hvoc]
    _ ≤ |Real.exp (-L * A t) * ed t₀| +
        |∫ s in t₀..t, Real.exp (-L * (A t - A s)) * η s| := abs_add_le _ _
    _ ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀| +
        ∫ s in t₀..t, Real.exp (-L * aMin * (t - s)) * |η s| := add_le_add hterm1 hterm2

/-- Exponential convergence of the disturbance observer error when the disturbance rate vanishes
identically (`∀ t ≥ t₀, η t = 0`): `|ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀|` for all
`t ≥ t₀`, and `ed t → 0` as `t → ∞`. -/
theorem disturbanceObserver_exp_decay_of_zero
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (hη_cont : ContinuousOn η (Set.Ici t₀))
    (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt ed (-L * a t * ed t + η t) t)
    (hη_zero : ∀ t ≥ t₀, η t = 0) :
    (∀ t ≥ t₀, |ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀|) ∧
      Filter.Tendsto ed Filter.atTop (𝓝 0) := by
  have hbound : ∀ t ≥ t₀, |ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀| := by
    intro t ht
    have hconv := disturbanceObserver_conv_bound hL haMin ha_cont hη_cont ha_ge hderiv t ht
    have hint_zero : (∫ s in t₀..t, Real.exp (-L * aMin * (t - s)) * |η s|) = 0 := by
      rw [← intervalIntegral.integral_zero (a := t₀) (b := t) (μ := volume) (E := ℝ)]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht] at hs
      simp [hη_zero s hs.1]
    linarith
  refine ⟨hbound, ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hc : 0 < L * aMin := mul_pos hL haMin
  have hexp : Filter.Tendsto (fun t ↦ Real.exp (-L * aMin * (t - t₀)) * |ed t₀|)
      Filter.atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_exp_neg_mul_atTop hc t₀).mul_const |ed t₀|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun t ↦ abs_nonneg (ed t)) ?_
  exact Filter.eventually_atTop.2 ⟨t₀, hbound⟩

/-- Explicit exponential-to-ball envelope, positive invariance, and transient reaching bound for
the disturbance observer error under bounded disturbance rate `|η t| ≤ ηBar`:
1. `|ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀| +
     (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀)))` for all `t ≥ t₀`;
2. `|ed t| ≤ max |ed t₀| (ηBar / (L * aMin))` for all `t ≥ t₀`;
3. `|ed t₀| ≤ ηBar / (L * aMin) → ∀ t ≥ t₀, |ed t| ≤ ηBar / (L * aMin)` (positive invariance);
4. for every `eps > 0` and `M ≥ 0` with `|ed t₀| ≤ M`,
   `|ed t| ≤ ηBar / (L * aMin) + eps` for all `t ≥ t₀ + observerTransientTime L aMin M eps`. -/
theorem disturbanceObserver_uub_envelope
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (hη_cont : ContinuousOn η (Set.Ici t₀))
    (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt ed (-L * a t * ed t + η t) t)
    {ηBar : ℝ} (hηBar : 0 ≤ ηBar) (hη_bound : ∀ t ≥ t₀, |η t| ≤ ηBar) :
    (∀ t ≥ t₀,
      |ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀| +
        (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀)))) ∧
    (∀ t ≥ t₀, |ed t| ≤ max |ed t₀| (ηBar / (L * aMin))) ∧
    (|ed t₀| ≤ ηBar / (L * aMin) → ∀ t ≥ t₀, |ed t| ≤ ηBar / (L * aMin)) ∧
    (∀ eps > 0, ∀ M ≥ 0, |ed t₀| ≤ M →
      ∀ t ≥ t₀ + observerTransientTime L aMin M eps,
        |ed t| ≤ ηBar / (L * aMin) + eps) := by
  have hc : 0 < L * aMin := mul_pos hL haMin
  have h1 : ∀ t ≥ t₀,
      |ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀| +
        (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀))) := by
    intro t ht
    have hconv := disturbanceObserver_conv_bound hL haMin ha_cont hη_cont ha_ge hderiv t ht
    have hf1_int : IntervalIntegrable
        (fun s ↦ Real.exp (-L * aMin * (t - s)) * |η s|) volume t₀ t :=
      intervalIntegrable_exp_decay_mul ht (hη_cont.mono Set.Icc_subset_Ici_self).abs
    have hf2_int : IntervalIntegrable
        (fun s ↦ Real.exp (-L * aMin * (t - s)) * ηBar) volume t₀ t :=
      intervalIntegrable_exp_decay_mul ht continuousOn_const
    have hmono : (∫ s in t₀..t, Real.exp (-L * aMin * (t - s)) * |η s|) ≤
        ∫ s in t₀..t, Real.exp (-L * aMin * (t - s)) * ηBar :=
      intervalIntegral.integral_mono_on ht hf1_int hf2_int fun s hs ↦
        mul_le_mul_of_nonneg_left (hη_bound s hs.1) (Real.exp_pos _).le
    have hint_eval : (∫ s in t₀..t, Real.exp (-L * aMin * (t - s)) * ηBar) =
        (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀))) := by
      rw [intervalIntegral.integral_mul_const]
      have hdecay : (∫ s in t₀..t, Real.exp (-L * aMin * (t - s))) =
          (1 - Real.exp (-L * aMin * (t - t₀))) / (L * aMin) := by
        simpa [mul_assoc] using integral_exp_decay (t₀ := t₀) (t := t) hc
      rw [hdecay]
      ring
    linarith
  have h2 : ∀ t ≥ t₀, |ed t| ≤ max |ed t₀| (ηBar / (L * aMin)) := by
    intro t ht
    set M₀ : ℝ := max |ed t₀| (ηBar / (L * aMin))
    set θ : ℝ := Real.exp (-L * aMin * (t - t₀))
    have hθ_nonneg : 0 ≤ θ := (Real.exp_pos _).le
    have hθ_le : θ ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hprod : 0 ≤ (L * aMin) * (t - t₀) := mul_nonneg hc.le (sub_nonneg.mpr ht)
      linarith
    have h_env := h1 t ht
    have hm1 : θ * |ed t₀| ≤ θ * M₀ :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hθ_nonneg
    have hm2 : (ηBar / (L * aMin)) * (1 - θ) ≤ M₀ * (1 - θ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hθ_le)
    linarith [show θ * M₀ + M₀ * (1 - θ) = M₀ by ring]
  have h3 : |ed t₀| ≤ ηBar / (L * aMin) → ∀ t ≥ t₀, |ed t| ≤ ηBar / (L * aMin) := by
    intro h0 t ht
    have hmax : max |ed t₀| (ηBar / (L * aMin)) = ηBar / (L * aMin) := max_eq_right h0
    exact hmax ▸ h2 t ht
  have h4 : ∀ eps > 0, ∀ M ≥ 0, |ed t₀| ≤ M →
      ∀ t ≥ t₀ + observerTransientTime L aMin M eps,
        |ed t| ≤ ηBar / (L * aMin) + eps := by
    intro eps heps M _ h0 t ht
    have hT_nonneg : 0 ≤ observerTransientTime L aMin M eps :=
      observerTransientTime_nonneg hL.le haMin.le M eps
    have ht₀ : t₀ ≤ t := by linarith
    have hlog_le : Real.log (max 1 (M / eps)) ≤ (L * aMin) * (t - t₀) := by
      have hdiv : Real.log (max 1 (M / eps)) / (L * aMin) ≤ t - t₀ := by
        rw [observerTransientTime_def] at ht
        linarith
      have hmul := (div_le_iff₀ hc).mp hdiv
      linarith
    have hexp_le : Real.exp (-L * aMin * (t - t₀)) ≤ (max 1 (M / eps))⁻¹ := by
      have hneg : -L * aMin * (t - t₀) ≤ -Real.log (max 1 (M / eps)) := by linarith
      refine (Real.exp_le_exp.mpr hneg).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))]
    have hterm1 : Real.exp (-L * aMin * (t - t₀)) * |ed t₀| ≤ eps := by
      have hstep1 : Real.exp (-L * aMin * (t - t₀)) * |ed t₀| ≤ (max 1 (M / eps))⁻¹ * M :=
        mul_le_mul hexp_le h0 (abs_nonneg _)
          (inv_nonneg.mpr (le_trans zero_le_one (le_max_left 1 _)))
      have hmax_pos : 0 < max 1 (M / eps) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have hdiv_le : (M / eps) / max 1 (M / eps) ≤ 1 :=
        (div_le_one hmax_pos).mpr (le_max_right 1 _)
      have hstep2 : (max 1 (M / eps))⁻¹ * M ≤ eps := by
        calc
          (max 1 (M / eps))⁻¹ * M = eps * ((M / eps) / max 1 (M / eps)) := by
            field_simp [heps.ne']
          _ ≤ eps * 1 := mul_le_mul_of_nonneg_left hdiv_le heps.le
          _ = eps := mul_one eps
      exact hstep1.trans hstep2
    have hterm2 : (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀))) ≤
        ηBar / (L * aMin) := by
      have hball_nonneg : 0 ≤ ηBar / (L * aMin) := div_nonneg hηBar hc.le
      have hfactor_le : 1 - Real.exp (-L * aMin * (t - t₀)) ≤ 1 :=
        sub_le_self 1 (Real.exp_pos _).le
      calc
        (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀)))
            ≤ (ηBar / (L * aMin)) * 1 := mul_le_mul_of_nonneg_left hfactor_le hball_nonneg
        _ = ηBar / (L * aMin) := mul_one _
    linarith [h1 t ht₀]
  exact ⟨h1, h2, h3, h4⟩

/-- First conclusion of `PaperLib.Dynamics.disturbanceObserver_uub_envelope`: explicit
exponential-to-ball upper envelope on `|ed t|` for `t ≥ t₀`. -/
theorem disturbanceObserver_uub_bound
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (hη_cont : ContinuousOn η (Set.Ici t₀))
    (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt ed (-L * a t * ed t + η t) t)
    {ηBar : ℝ} (hηBar : 0 ≤ ηBar) (hη_bound : ∀ t ≥ t₀, |η t| ≤ ηBar) :
    ∀ t ≥ t₀,
      |ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀| +
        (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀))) :=
  (disturbanceObserver_uub_envelope hL haMin ha_cont hη_cont ha_ge hderiv hηBar hη_bound).1

/-- Second conclusion of `PaperLib.Dynamics.disturbanceObserver_uub_envelope`: uniform global bound
by `max |ed t₀| (ηBar / (L * aMin))` for `t ≥ t₀`. -/
theorem disturbanceObserver_uub_max
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (hη_cont : ContinuousOn η (Set.Ici t₀))
    (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt ed (-L * a t * ed t + η t) t)
    {ηBar : ℝ} (hηBar : 0 ≤ ηBar) (hη_bound : ∀ t ≥ t₀, |η t| ≤ ηBar) :
    ∀ t ≥ t₀, |ed t| ≤ max |ed t₀| (ηBar / (L * aMin)) :=
  (disturbanceObserver_uub_envelope hL haMin ha_cont hη_cont ha_ge hderiv hηBar hη_bound).2.1

/-- Third conclusion of `PaperLib.Dynamics.disturbanceObserver_uub_envelope`: positive invariance
of the closed ball `{e | |e| ≤ ηBar / (L * aMin)}`. -/
theorem disturbanceObserver_uub_ball_invariant
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (hη_cont : ContinuousOn η (Set.Ici t₀))
    (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt ed (-L * a t * ed t + η t) t)
    {ηBar : ℝ} (hηBar : 0 ≤ ηBar) (hη_bound : ∀ t ≥ t₀, |η t| ≤ ηBar) :
    |ed t₀| ≤ ηBar / (L * aMin) → ∀ t ≥ t₀, |ed t| ≤ ηBar / (L * aMin) :=
  (disturbanceObserver_uub_envelope hL haMin ha_cont hη_cont ha_ge hderiv hηBar hη_bound).2.2.1

/-- Fourth conclusion of `PaperLib.Dynamics.disturbanceObserver_uub_envelope`: explicit transient
time bound to enter the `eps`-neighborhood of the ultimate error ball. -/
theorem disturbanceObserver_uub_transient_bound
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a η ed : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (hη_cont : ContinuousOn η (Set.Ici t₀))
    (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    (hderiv : ∀ t ≥ t₀, HasDerivAt ed (-L * a t * ed t + η t) t)
    {ηBar : ℝ} (hηBar : 0 ≤ ηBar) (hη_bound : ∀ t ≥ t₀, |η t| ≤ ηBar) :
    ∀ eps > 0, ∀ M ≥ 0, |ed t₀| ≤ M →
      ∀ t ≥ t₀ + observerTransientTime L aMin M eps,
        |ed t| ≤ ηBar / (L * aMin) + eps :=
  (disturbanceObserver_uub_envelope hL haMin ha_cont hη_cont ha_ge hderiv hηBar hη_bound).2.2.2

end ConvergenceTheorems

/-! ### 5. Stability Hierarchy Bridge and Sharpness Witness -/

section StabilityAndSharpness

private lemma slidingSolution_zero_disturbance_decay
    {t₀ L aMin : ℝ} (hL : 0 < L) {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (ha_ge : ∀ t ≥ t₀, aMin ≤ a t)
    {ed : ℝ → ℝ} (hed : IsSlidingSolution (fun t (e : ℝ) ↦ -L * a t * e) {0} t₀ ed) :
    ∀ t ≥ t₀, |ed t| ≤ Real.exp (-L * aMin * (t - t₀)) * |ed t₀| := by
  classical
  intro t ht
  rcases eq_or_ne (ed t) 0 with hzt | hne
  · rw [hzt, abs_zero]
    exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hed_cont : ContinuousOn ed (Set.Ici t₀) := hed.continuousOn
  set S : Set ℝ := Set.Icc t₀ t ∩ ed ⁻¹' {0}
  by_cases hS : S.Nonempty
  · have hS_bdd : BddAbove S := ⟨t, fun _ hx ↦ hx.1.2⟩
    have hS_closed : IsClosed S :=
      (hed_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    set sStar : ℝ := sSup S
    have hsStar_mem : sStar ∈ S := hS_closed.csSup_mem hS hS_bdd
    have hsStar_eq : ed sStar = 0 := hsStar_mem.2
    have hsStar_lt : sStar < t := lt_of_le_of_ne hsStar_mem.1.2 fun h ↦
      hne (h ▸ hsStar_eq)
    have hnonvan : ∀ s ∈ Set.Ioo sStar t, ed s ≠ 0 := by
      intro s hs hzero
      have hs_mem : s ∈ S := ⟨⟨hsStar_mem.1.1.trans hs.1.le, hs.2.le⟩, hzero⟩
      exact hs.1.not_ge (le_csSup hS_bdd hs_mem)
    have hsub_Icc : Set.Icc sStar t ⊆ Set.Ici t₀ :=
      Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.2 hsStar_mem.1.1)
    have hvoc := variation_of_constants_on_Icc (L := L) (η := fun _ ↦ 0) hsStar_lt.le
      (ha_cont.mono hsub_Icc) continuousOn_const (hed_cont.mono hsub_Icc)
      (fun s hs ↦ by
        simpa only [add_zero] using
          hed.hasDerivAt (hsStar_mem.1.1.trans_lt hs.1) (hnonvan s hs))
    simp only [hsStar_eq, mul_zero, zero_add, intervalIntegral.integral_zero] at hvoc
    exact absurd hvoc hne
  · have hnonvan : ∀ s ∈ Set.Ioo t₀ t, ed s ≠ 0 := fun s hs hzero ↦
      hS ⟨s, ⟨hs.1.le, hs.2.le⟩, hzero⟩
    have hvoc := variation_of_constants_on_Icc (L := L) (η := fun _ ↦ 0) ht
      (ha_cont.mono Set.Icc_subset_Ici_self) continuousOn_const
      (hed_cont.mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ by simpa only [add_zero] using hed.hasDerivAt hs.1 (hnonvan s hs))
    have hint_zero : (∫ s in t₀..t,
        Real.exp (-L * ((∫ u in t₀..t, a u) - (∫ u in t₀..s, a u))) * (0 : ℝ)) = 0 := by
      simp
    have hed_eq : ed t = Real.exp (-L * ∫ u in t₀..t, a u) * ed t₀ :=
      hvoc.trans (by rw [hint_zero, add_zero])
    rw [hed_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsub : aMin * (t - t₀) ≤ ∫ u in t₀..t, a u := by
      simpa using integral_a_sub_ge ha_cont ha_ge le_rfl ht
    have hexp : Real.exp (-L * ∫ u in t₀..t, a u) ≤ Real.exp (-L * aMin * (t - t₀)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hsub hL.le
      linarith
    exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)

/-- When the disturbance rate vanishes (`η ≡ 0`), the observer error system
`e' = -L * a t * e` is locally Lyapunov stable around `{0}` from initial time `t₀`. -/
theorem disturbanceObserver_isLocallyLyapunovStable
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (ha_ge : ∀ t ≥ t₀, aMin ≤ a t) :
    IsLocallyLyapunovStable (fun t (e : ℝ) ↦ -L * a t * e) {0} t₀ := by
  refine ⟨⟨0, rfl⟩, fun eps heps ↦ ?_⟩
  refine ⟨eps, heps, fun ed hed hed₀ t ht ↦ ?_⟩
  rw [Metric.infDist_singleton, Real.dist_eq, sub_zero] at hed₀ ⊢
  have hdecay := slidingSolution_zero_disturbance_decay hL ha_cont ha_ge hed t ht
  have hexp_le : Real.exp (-L * aMin * (t - t₀)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hprod : 0 ≤ (L * aMin) * (t - t₀) :=
      mul_nonneg (mul_pos hL haMin).le (sub_nonneg.mpr ht)
    linarith
  have hmul : Real.exp (-L * aMin * (t - t₀)) * |ed t₀| ≤ |ed t₀| := by
    simpa using mul_le_mul_of_nonneg_right hexp_le (abs_nonneg (ed t₀))
  exact hdecay.trans_lt (hmul.trans_lt hed₀)

/-- When the disturbance rate vanishes (`η ≡ 0`), the observer error system
`e' = -L * a t * e` is locally asymptotically stable around `{0}` from initial time `t₀`. -/
theorem disturbanceObserver_isLocallyAsymptoticallyStable
    {t₀ L aMin : ℝ} (hL : 0 < L) (haMin : 0 < aMin) {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Ici t₀)) (ha_ge : ∀ t ≥ t₀, aMin ≤ a t) :
    IsLocallyAsymptoticallyStable (fun t (e : ℝ) ↦ -L * a t * e) {0} t₀ := by
  refine ⟨disturbanceObserver_isLocallyLyapunovStable hL haMin ha_cont ha_ge,
    1, zero_lt_one, fun ed hed _ ↦ ?_⟩
  have hdist : (fun t ↦ Metric.infDist (ed t) ({0} : Set ℝ)) = fun t ↦ |ed t| := by
    ext t
    simp
  rw [hdist]
  have hc : 0 < L * aMin := mul_pos hL haMin
  have hexp : Filter.Tendsto (fun t ↦ Real.exp (-L * aMin * (t - t₀)) * |ed t₀|)
      Filter.atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_exp_neg_mul_atTop hc t₀).mul_const |ed t₀|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun t ↦ abs_nonneg (ed t)) ?_
  exact Filter.eventually_atTop.2
    ⟨t₀, slidingSolution_zero_disturbance_decay hL ha_cont ha_ge hed⟩

/-- Explicit closed-form observer error trajectory for constant input gain `a(t) ≡ aMin` and
constant disturbance rate `η(t) ≡ ηBar`, demonstrating sharpness of the decay rate `L * aMin`
and asymptotic error radius `ηBar / (L * aMin)`. -/
@[expose] noncomputable def observerSharpTrajectory (t₀ L aMin e₀ ηBar t : ℝ) : ℝ :=
  Real.exp (-L * aMin * (t - t₀)) * e₀ +
    (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀)))

/-- Definitional unfolding of `PaperLib.Dynamics.observerSharpTrajectory`. -/
theorem observerSharpTrajectory_def (t₀ L aMin e₀ ηBar t : ℝ) :
    observerSharpTrajectory t₀ L aMin e₀ ηBar t =
      Real.exp (-L * aMin * (t - t₀)) * e₀ +
        (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀))) :=
  rfl

/-- `PaperLib.Dynamics.observerSharpTrajectory` solves the constant-gain, constant-rate observer
error ODE `ed'(t) = -L * aMin * ed t + ηBar` everywhere on `ℝ` when `L * aMin ≠ 0`. -/
theorem observerSharpTrajectory_hasDerivAt {t₀ L aMin e₀ ηBar t : ℝ} (hLa : L * aMin ≠ 0) :
    HasDerivAt (observerSharpTrajectory t₀ L aMin e₀ ηBar)
      (-L * aMin * observerSharpTrajectory t₀ L aMin e₀ ηBar t + ηBar) t := by
  have hL0 : L ≠ 0 := left_ne_zero_of_mul hLa
  have ha0 : aMin ≠ 0 := right_ne_zero_of_mul hLa
  have hlin : HasDerivAt (fun s ↦ -L * aMin * (s - t₀)) (-L * aMin) t := by
    have h1 : HasDerivAt (fun s ↦ (-L * aMin) * s - (-L * aMin) * t₀) (-L * aMin) t := by
      simpa using (hasDerivAt_id' t).const_mul (-L * aMin) |>.sub_const ((-L * aMin) * t₀)
    have hfun : (fun s ↦ (-L * aMin) * s - (-L * aMin) * t₀) =
        fun s ↦ -L * aMin * (s - t₀) := by
      ext s
      ring
    rwa [hfun] at h1
  have hexp := hlin.exp
  have h1 : HasDerivAt (fun s ↦ Real.exp (-L * aMin * (s - t₀)) * e₀)
      (Real.exp (-L * aMin * (t - t₀)) * (-L * aMin) * e₀) t :=
    hexp.mul_const e₀
  have h2 : HasDerivAt (fun s ↦ (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (s - t₀))))
      ((ηBar / (L * aMin)) * (0 - Real.exp (-L * aMin * (t - t₀)) * (-L * aMin))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (ηBar / (L * aMin))
  have hsum := h1.add h2
  have hval : Real.exp (-L * aMin * (t - t₀)) * (-L * aMin) * e₀ +
      (ηBar / (L * aMin)) * (0 - Real.exp (-L * aMin * (t - t₀)) * (-L * aMin)) =
      -L * aMin * observerSharpTrajectory t₀ L aMin e₀ ηBar t + ηBar := by
    dsimp [observerSharpTrajectory]
    field_simp [hL0, ha0]
    ring
  rw [hval] at hsum
  exact hsum

/-- Sharpness of `PaperLib.Dynamics.disturbanceObserver_uub_envelope`: for `0 < L`, `0 < aMin`,
`0 ≤ e₀`, and `0 ≤ ηBar`, `PaperLib.Dynamics.observerSharpTrajectory` achieves exact equality in
the upper envelope for all `t ≥ t₀`. -/
theorem observerSharpTrajectory_eq_envelope {t₀ L aMin e₀ ηBar t : ℝ}
    (hL : 0 < L) (haMin : 0 < aMin) (he₀ : 0 ≤ e₀) (hηBar : 0 ≤ ηBar) (ht : t₀ ≤ t) :
    |observerSharpTrajectory t₀ L aMin e₀ ηBar t| =
      Real.exp (-L * aMin * (t - t₀)) * |e₀| +
        (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀))) := by
  have hc : 0 < L * aMin := mul_pos hL haMin
  have hθ_le : Real.exp (-L * aMin * (t - t₀)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hprod : 0 ≤ (L * aMin) * (t - t₀) := mul_nonneg hc.le (sub_nonneg.mpr ht)
    linarith
  have hnonneg : 0 ≤ observerSharpTrajectory t₀ L aMin e₀ ηBar t := by
    dsimp [observerSharpTrajectory]
    have ht1 : 0 ≤ Real.exp (-L * aMin * (t - t₀)) * e₀ :=
      mul_nonneg (Real.exp_pos _).le he₀
    have ht2 : 0 ≤ (ηBar / (L * aMin)) * (1 - Real.exp (-L * aMin * (t - t₀))) :=
      mul_nonneg (div_nonneg hηBar hc.le) (sub_nonneg.mpr hθ_le)
    linarith
  rw [abs_of_nonneg hnonneg, abs_of_nonneg he₀]
  rfl

/-- Asymptotic limit of `PaperLib.Dynamics.observerSharpTrajectory`: as `t → ∞`, the trajectory
converges to the exact ultimate error radius `ηBar / (L * aMin)` when `0 < L * aMin`. -/
theorem observerSharpTrajectory_tendsto {t₀ L aMin e₀ ηBar : ℝ} (hLa : 0 < L * aMin) :
    Filter.Tendsto (observerSharpTrajectory t₀ L aMin e₀ ηBar)
      Filter.atTop (𝓝 (ηBar / (L * aMin))) := by
  have hexp : Filter.Tendsto (fun t ↦ Real.exp (-(L * aMin) * (t - t₀))) Filter.atTop (𝓝 0) :=
    tendsto_exp_neg_mul_atTop hLa t₀
  have hlim : Filter.Tendsto
      (fun t ↦ Real.exp (-(L * aMin) * (t - t₀)) * e₀ +
        (ηBar / (L * aMin)) * (1 - Real.exp (-(L * aMin) * (t - t₀))))
      Filter.atTop (𝓝 (0 * e₀ + (ηBar / (L * aMin)) * (1 - 0))) :=
    (hexp.mul_const e₀).add ((tendsto_const_nhds.sub hexp).const_mul (ηBar / (L * aMin)))
  have hfun : (fun t ↦ Real.exp (-(L * aMin) * (t - t₀)) * e₀ +
      (ηBar / (L * aMin)) * (1 - Real.exp (-(L * aMin) * (t - t₀)))) =
      observerSharpTrajectory t₀ L aMin e₀ ηBar := by
    ext t
    simp only [observerSharpTrajectory_def]
    ring_nf
  rw [hfun] at hlim
  simpa using hlim

end StabilityAndSharpness

end PaperLib.Dynamics

end
