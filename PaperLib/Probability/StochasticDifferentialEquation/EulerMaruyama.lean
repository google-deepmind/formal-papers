module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.ODE.DiscreteGronwall
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Euler–Maruyama Discretizations on Filtered Brownian Grids

Formalizes Euler–Maruyama grid schemes on deterministic nondecreasing partitions over filtered real
pre-Brownian motion (`TauCeti.Probability.IsFilteredPreBrownianReal`), establishing filtration
adaptedness, pathwise telescoping decompositions, conditional drift and stopped martingale
identities, uniform $L^2$ moment propagation under quadratic linear growth, quantitative
mean-square Grönwall stability in initial data and perturbed coefficients, and exact affine-linear
mean-variance recurrences with step-size stability thresholds.

## Main declarations

* `ProbabilityTheory.eulerMaruyamaStep`, `ProbabilityTheory.eulerMaruyamaGrid`,
  `ProbabilityTheory.eulerMaruyamaGrid_eq_add_sum`,
  `ProbabilityTheory.stronglyMeasurable_eulerMaruyamaGrid`,
  `ProbabilityTheory.eulerMaruyamaGrid_linear_witness`.
* `ProbabilityTheory.indepFun_past_sub`, `ProbabilityTheory.integral_orthogonal_add_sq`,
  `ProbabilityTheory.integral_add_mul_sub_sq`: shared filtered Brownian increment independence and
  $L^2$ orthogonality identities reused by Euler–Maruyama and Milstein moment decompositions.
* `ProbabilityTheory.memLp_eulerMaruyamaGrid_diffusive`,
  `ProbabilityTheory.integrable_eulerMaruyamaGrid_succ`,
  `ProbabilityTheory.condExp_eulerMaruyamaGrid_diffusive`,
  `ProbabilityTheory.condExp_eulerMaruyamaGrid_sub`,
  `ProbabilityTheory.integral_eulerMaruyamaGrid_succ`,
  `ProbabilityTheory.martingale_stopped_eulerMaruyamaGrid_zero_drift`.
* `ProbabilityTheory.memLp_eulerMaruyamaGrid`,
  `ProbabilityTheory.one_add_integral_eulerMaruyamaGrid_succ_sq_le`,
  `ProbabilityTheory.one_add_integral_eulerMaruyamaGrid_sq_le`,
  `ProbabilityTheory.memLp_eulerMaruyamaGrid_of_lipschitz`,
  `ProbabilityTheory.memLp_eulerMaruyamaGrid_of_perturbed`,
  `ProbabilityTheory.integral_eulerMaruyamaGrid_sub_succ_sq_le`,
  `ProbabilityTheory.integral_eulerMaruyamaGrid_sub_sq_le`,
  `ProbabilityTheory.integral_eulerMaruyamaGrid_sub_sq_le_of_eq`.
* `ProbabilityTheory.integral_eulerMaruyamaGrid_affine_succ`,
  `ProbabilityTheory.variance_eulerMaruyamaGrid_affine_succ`,
  `ProbabilityTheory.integral_eulerMaruyamaGrid_linear_uniform`,
  `ProbabilityTheory.variance_eulerMaruyamaGrid_linear_uniform`,
  `ProbabilityTheory.tendsto_variance_eulerMaruyamaGrid_linear_uniform`,
  `ProbabilityTheory.tendsto_atTop_variance_eulerMaruyamaGrid_linear_uniform`,
  `ProbabilityTheory.bddAbove_variance_eulerMaruyamaGrid_linear_uniform_iff`.

## References

* Alexandre J. Chorin, Xuemin Tu, *Interpolation and Iteration for Nonlinear Filters*,
  arXiv:0910.3241 (2009) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace ProbabilityTheory
open MeasureTheory Filter Finset TauCeti.Probability
open scoped NNReal ENNReal Topology

section Definitions
variable {Ω : Type*}

/-- One-step Euler–Maruyama map $x + b(x)\,\Delta t + \sigma(x)\,\Delta w$. -/
def eulerMaruyamaStep (b σ : ℝ → ℝ) (x dt dw : ℝ) : ℝ := x + b x * dt + σ x * dw

/-- Function-level definition of `eulerMaruyamaStep`. -/
lemma eulerMaruyamaStep_def (b σ : ℝ → ℝ) : eulerMaruyamaStep b σ = fun x dt dw ↦ x + b x * dt + σ
    x * dw := rfl

/-- Pointwise evaluation formula for `eulerMaruyamaStep`. -/
@[simp, grind =] theorem eulerMaruyamaStep_apply (b σ : ℝ → ℝ) (x dt dw : ℝ) : eulerMaruyamaStep b σ
    x dt dw = x + b x * dt + σ x * dw := rfl

/-- At zero drift $b \equiv 0$, `eulerMaruyamaStep` reduces to $x + \sigma(x)\,\Delta w$. -/
theorem eulerMaruyamaStep_zero_drift (σ : ℝ → ℝ) (x dt dw : ℝ) : eulerMaruyamaStep
    0 σ x dt dw = x + σ x * dw := by simp [eulerMaruyamaStep_apply]

/-- At zero volatility $\sigma \equiv 0$, `eulerMaruyamaStep` reduces to $x + b(x)\,\Delta t$. -/
theorem eulerMaruyamaStep_zero_volatility (b : ℝ → ℝ) (x dt dw : ℝ) :
    eulerMaruyamaStep b 0 x dt dw = x + b x * dt := by simp [eulerMaruyamaStep_apply]

/-- Recursive Euler–Maruyama grid approximation started at $\xi$ along $(\tau, W)$. -/
def eulerMaruyamaGrid (b σ : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) : ℕ → Ω → ℝ :=
    Nat.rec ξ fun n X ω ↦ eulerMaruyamaStep b σ (X ω) ((τ (n + 1) : ℝ) - τ n) (W (τ (n + 1)) ω - W
    (τ n) ω)

/-- Recursive function-level definition of `eulerMaruyamaGrid`. -/
lemma eulerMaruyamaGrid_def (b σ : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) :
    eulerMaruyamaGrid b σ τ W ξ = Nat.rec ξ fun n X ω ↦ eulerMaruyamaStep b σ (X ω) ((τ (n + 1) : ℝ)
    - τ n) (W (τ (n + 1)) ω - W (τ n) ω) := rfl

/-- Initial grid value $X_0 = \xi$ of `eulerMaruyamaGrid`. -/
@[simp, grind =] theorem eulerMaruyamaGrid_zero (b σ : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω
    → ℝ) : eulerMaruyamaGrid b σ τ W ξ 0 = ξ := rfl

/-- One-step recursion for `eulerMaruyamaGrid` at step $n + 1$. -/
@[simp, grind =] theorem eulerMaruyamaGrid_succ (b σ : ℝ → ℝ) (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω
    → ℝ) (n : ℕ) (ω : Ω) : eulerMaruyamaGrid b σ τ W ξ (n + 1) ω = eulerMaruyamaStep b σ
    (eulerMaruyamaGrid b σ τ W ξ n ω) ((τ (n + 1) : ℝ) - τ n) (W (τ (n + 1)) ω - W (τ n) ω) := rfl


end Definitions

section GridTheory
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {b σ b₁ σ₁ b₂ σ₂ : ℝ → ℝ} {τ : ℕ → ℝ≥0} {N n : ℕ} {ξ ξ₁ ξ₂ : Ω → ℝ}

/-- Independence of any $\mathcal{F}_s$-strongly measurable random variable from the subsequent
pre-Brownian increment $W_t - W_s$ ($s \le t$). -/
theorem indepFun_past_sub {s t : ℝ≥0} (hW : IsFilteredPreBrownianReal ℱ W P) (hst : s ≤ t)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[ℱ s] Z) : IndepFun Z (W t - W s) P :=
  (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left (hW.indep_sub hst).symm
    hZ.measurable.comap_le)

/-- Pathwise telescoping decomposition of `eulerMaruyamaGrid` over `Finset.range n`. -/
theorem eulerMaruyamaGrid_eq_add_sum (τ : ℕ → ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    eulerMaruyamaGrid b σ τ W ξ n ω = ξ ω + (∑ k ∈ range n, b (eulerMaruyamaGrid b σ τ W ξ k ω) *
    ((τ (k + 1) : ℝ) - τ k)) + ∑ k ∈ range n, σ (eulerMaruyamaGrid b σ τ W ξ k ω) * (W (τ (k + 1)) ω
    - W (τ k) ω) := by
  induction n with | zero => simp | succ m ih =>
    rw [eulerMaruyamaGrid_succ, eulerMaruyamaStep_apply, sum_range_succ, sum_range_succ]
    nth_rw 1 [ih]; ring

/-- Strong $\mathcal{F}_{\tau_n}$-measurability of `eulerMaruyamaGrid` for $n \le N$ when
$b, \sigma$ are Borel measurable, $\tau$ is nondecreasing on $\{0, \dots, N\}$, $W$ is
$(\mathcal{F}_t)$-adapted, and $\xi$ is strongly $\mathcal{F}_{\tau_0}$-measurable. -/
theorem stronglyMeasurable_eulerMaruyamaGrid (hb : Measurable b) (hσ : Measurable σ) (hτ :
    MonotoneOn τ (Set.Iic N)) (hW : Adapted ℱ W) (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n ≤ N) :
    StronglyMeasurable[ℱ (τ n)] (eulerMaruyamaGrid b σ τ W ξ n) := by
  induction n with
  | zero => exact hξ
  | succ k ih =>
    have hkN := Nat.lt_of_succ_le hn
    have hstep : τ k ≤ τ (k + 1) := hτ hkN.le hkN (Nat.le_succ k)
    have hXk := (ih hkN.le).mono (ℱ.mono hstep)
    have hΔW := (hW.stronglyAdapted (τ (k + 1))).sub
      ((hW.stronglyAdapted (τ k)).mono (ℱ.mono hstep))
    exact (hXk.add ((hb.stronglyMeasurable.comp_measurable hXk.measurable).mul_const _)).add
      ((hσ.stronglyMeasurable.comp_measurable hXk.measurable).mul hΔW)

/-- Square-integrability of the diffusive Euler–Maruyama increment $\sigma(X_n)\,\Delta W_n$. -/
theorem memLp_eulerMaruyamaGrid_diffusive (hb : Measurable b) (hσ : Measurable σ) (hτ : MonotoneOn τ
    (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n
    < N) (hσ₂ : MemLp (fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ n ω)) 2 P) : MemLp (fun ω ↦ σ
    (eulerMaruyamaGrid b σ τ W ξ n ω) * (W (τ (n + 1)) ω - W (τ n) ω)) 2 P :=
  hW.memLp_mul_sub (hτ hn.le hn (Nat.le_succ n)) (hσ.stronglyMeasurable.comp_measurable
    (stronglyMeasurable_eulerMaruyamaGrid hb hσ hτ hW.adapted hξ hn.le).measurable) hσ₂

/-- One-step $L^1(P)$ integrability propagation for `eulerMaruyamaGrid`. -/
theorem integrable_eulerMaruyamaGrid_succ (hb : Measurable b) (hσ : Measurable σ) (hτ : MonotoneOn τ
    (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n
    < N) (hX₁ : Integrable (eulerMaruyamaGrid b σ τ W ξ n) P) (hb₁ : Integrable (fun ω ↦ b
    (eulerMaruyamaGrid b σ τ W ξ n ω)) P) (hσ₂ : MemLp (fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ n ω))
    2 P) : Integrable (eulerMaruyamaGrid b σ τ W ξ (n + 1)) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hX₁.add (hb₁.mul_const _)).add ((memLp_eulerMaruyamaGrid_diffusive hb hσ hτ hW hξ hn
    hσ₂).integrable one_le_two)

/-- Zero conditional expectation $E[\sigma(X_n)\,\Delta W_n \mid \mathcal{F}_{\tau_n}] = 0$ a.e. -/
theorem condExp_eulerMaruyamaGrid_diffusive (hb : Measurable b) (hσ : Measurable σ) (hτ : MonotoneOn
    τ (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn :
    n < N) (hσ₂ : MemLp (fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ n ω)) 2 P) : P[fun ω ↦ σ
    (eulerMaruyamaGrid b σ τ W ξ n ω) * (W (τ (n + 1)) ω - W (τ n) ω) | ℱ (τ n)] =ᵐ[P] 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  have hσm : StronglyMeasurable[ℱ (τ n)] (fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ n ω)) :=
    hσ.stronglyMeasurable.comp_measurable (stronglyMeasurable_eulerMaruyamaGrid hb hσ hτ hW.adapted
      hξ hn.le).measurable
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ (τ n)) (f := fun ω ↦ σ
    (eulerMaruyamaGrid b σ τ W ξ n ω)) (g := W (τ (n + 1)) - W (τ n)) hσm ((hW.memLp_mul_sub hstep
    hσm hσ₂).integrable one_le_two) ((hW.integrable_eval (τ (n + 1))).sub (hW.integrable_eval (τ
    n)))
  change P[(fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ n ω)) * (W (τ (n + 1)) - W (τ n)) | ℱ (τ n)]
    =ᵐ[P] 0
  filter_upwards [hpull, hW.condExp_sub hstep] with ω hp hz
  rw [hp, Pi.mul_apply, hz, mul_zero, Pi.zero_apply]

/-- Conditional drift $E[X_{n+1} - X_n \mid \mathcal{F}_{\tau_n}] = (\tau_{n+1} - \tau_n)b(X_n)$. -/
theorem condExp_eulerMaruyamaGrid_sub (hb : Measurable b) (hσ : Measurable σ) (hτ : MonotoneOn τ
    (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n
    < N) (hb₁ : Integrable (fun ω ↦ b (eulerMaruyamaGrid b σ τ W ξ n ω)) P) (hσ₂ : MemLp (fun ω ↦ σ
    (eulerMaruyamaGrid b σ τ W ξ n ω)) 2 P) : P[eulerMaruyamaGrid b σ τ W ξ (n + 1) -
    eulerMaruyamaGrid b σ τ W ξ n | ℱ (τ n)] =ᵐ[P] fun ω ↦ ((τ (n + 1) : ℝ) - τ n) * b
    (eulerMaruyamaGrid b σ τ W ξ n ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; have hbm : StronglyMeasurable[ℱ (τ n)] (fun ω ↦
      ((τ (n + 1) : ℝ) - τ n) * b (eulerMaruyamaGrid b σ τ W ξ n ω)) :=
    (hb.stronglyMeasurable.comp_measurable (stronglyMeasurable_eulerMaruyamaGrid hb hσ hτ hW.adapted
      hξ hn.le).measurable).const_mul _
  have hbi := hb₁.const_mul ((τ (n + 1) : ℝ) - τ n)
  have hdi := (memLp_eulerMaruyamaGrid_diffusive hb hσ hτ hW hξ hn hσ₂).integrable one_le_two
  rw [show eulerMaruyamaGrid b σ τ W ξ (n + 1) - eulerMaruyamaGrid b σ τ W ξ n = (fun ω ↦ ((τ (n +
    1) : ℝ) - τ n) * b (eulerMaruyamaGrid b σ τ W ξ n ω)) + fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ
    n ω) * (W (τ (n + 1)) ω - W (τ n) ω) by
    ext ω; simp [eulerMaruyamaStep_apply]; ring]
  filter_upwards [condExp_add hbi hdi (ℱ (τ n)), condExp_eulerMaruyamaGrid_diffusive hb hσ hτ hW hξ
    hn hσ₂] with ω hadd hzero
  rw [hadd, Pi.add_apply, condExp_of_stronglyMeasurable (ℱ.le (τ n)) hbm hbi, hzero, Pi.zero_apply,
    add_zero]

/-- Unconditional drift $E[X_{n+1}] = E[X_n] + (\tau_{n+1} - \tau_n)\,E[b(X_n)]$. -/
theorem integral_eulerMaruyamaGrid_succ (hb : Measurable b) (hσ : Measurable σ) (hτ : MonotoneOn τ
    (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hn : n
    < N) (hX₁ : Integrable (eulerMaruyamaGrid b σ τ W ξ n) P) (hb₁ : Integrable (fun ω ↦ b
    (eulerMaruyamaGrid b σ τ W ξ n ω)) P) (hσ₂ : MemLp (fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ n ω))
    2 P) : ∫ ω, eulerMaruyamaGrid b σ τ W ξ (n + 1) ω ∂P = (∫ ω, eulerMaruyamaGrid b σ τ W ξ n ω ∂P)
    + ((τ (n + 1) : ℝ) - τ n) * ∫ ω, b (eulerMaruyamaGrid b σ τ W ξ n ω) ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hσm : StronglyMeasurable[ℱ (τ n)] (fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ n ω)) :=
    hσ.stronglyMeasurable.comp_measurable (stronglyMeasurable_eulerMaruyamaGrid hb hσ hτ hW.adapted
      hξ hn.le).measurable
  have hdi := (memLp_eulerMaruyamaGrid_diffusive hb hσ hτ hW hξ hn hσ₂).integrable one_le_two
  have hbi := hb₁.mul_const ((τ (n + 1) : ℝ) - τ n)
  simp_rw [eulerMaruyamaGrid_succ, eulerMaruyamaStep_apply]
  rw [integral_add (f := fun ω ↦ eulerMaruyamaGrid b σ τ W ξ n ω + b (eulerMaruyamaGrid b σ τ W ξ n
    ω) * ((τ (n + 1) : ℝ) - τ n)) (g := fun ω ↦ σ (eulerMaruyamaGrid b σ τ W ξ n ω) * (W (τ (n +
    1)) ω - W (τ n) ω)) (hX₁.add hbi) hdi, integral_add (f := eulerMaruyamaGrid b σ τ W ξ n) (g :=
    fun ω ↦ b (eulerMaruyamaGrid b σ τ W ξ n ω) * ((τ (n + 1) : ℝ) - τ n)) hX₁ hbi,
    integral_mul_const, hW.integral_mul_sub_eq_zero (hτ hn.le hn (Nat.le_succ n)) hσm]; ring

/-- When $b \equiv 0$, $\xi \in L^1(P)$ is strongly $\mathcal{F}_{\tau_0}$-measurable, and
$\sigma(X_k) \in L^2(P)$ for every $k < N$ on a nondecreasing grid $\tau$ over
`IsFilteredPreBrownianReal`, the stopped sequence $(X_{n \wedge N})_{n \in \mathbb{N}}$ is an
$(\mathcal{F}_{\tau_{n \wedge N}})$-martingale. -/
theorem martingale_stopped_eulerMaruyamaGrid_zero_drift (hσ : Measurable σ) (hτ : MonotoneOn τ
    (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξ : StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₁ :
    Integrable ξ P) (hσ₂ : ∀ k < N, MemLp (fun ω ↦ σ (eulerMaruyamaGrid 0 σ τ W ξ k ω)) 2 P) :
    Martingale (fun n ω ↦ eulerMaruyamaGrid 0 σ τ W ξ (min n N) ω) (Filtration.mk (fun n ↦ ℱ (τ (min
    n N))) (fun i j hij ↦ ℱ.mono (hτ (Set.mem_Iic.mpr (min_le_right i N)) (Set.mem_Iic.mpr
    (min_le_right j N)) (min_le_min_right N hij))) (fun n ↦ ℱ.le (τ (min n N)))) P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint_le : ∀ n ≤ N, Integrable (eulerMaruyamaGrid 0 σ τ W ξ n) P := fun n hn ↦ by
    induction n with | zero => exact hξ₁ | succ k ih =>
      have hkN := Nat.lt_of_succ_le hn
      exact integrable_eulerMaruyamaGrid_succ measurable_const hσ hτ hW hξ hkN (ih hkN.le)
        (integrable_zero _ _ _) (hσ₂ k hkN)
  refine martingale_of_condExp_sub_eq_zero_nat (fun n ↦ stronglyMeasurable_eulerMaruyamaGrid
    measurable_const hσ hτ hW.adapted hξ (min_le_right n N)) (fun n ↦ hint_le (min n N)
    (min_le_right n N)) fun n ↦ ?_
  change P[(fun ω ↦ eulerMaruyamaGrid 0 σ τ W ξ (min (n + 1) N) ω) - (fun ω ↦ eulerMaruyamaGrid 0 σ
    τ W ξ (min n N) ω) | ℱ (τ (min n N))] =ᵐ[P] 0
  rcases lt_or_ge n N with hnN | hNn
  · rw [min_eq_left hnN.le, min_eq_left (Nat.succ_le_of_lt hnN)]
    filter_upwards [condExp_eulerMaruyamaGrid_sub (b := (0 : ℝ → ℝ)) measurable_const hσ hτ hW hξ
      hnN (integrable_zero _ _ _) (hσ₂ n hnN)] with ω hω
    simpa only [Pi.zero_apply, mul_zero] using hω
  · rw [min_eq_right hNn, min_eq_right (Nat.le_succ_of_le hNn), sub_self]
    exact ae_of_all _ fun ω ↦ by rw [condExp_zero]

private lemma memLp_comp_of_sq_le [IsProbabilityMeasure P] {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ}
    (hK : ∀ x, g x ^ 2 ≤ K * (1 + x ^ 2)) {X : Ω → ℝ} (hX : MemLp X 2 P) : MemLp (fun ω ↦ g (X ω)) 2
    P := by
  have hgm := hg.aestronglyMeasurable.comp_aemeasurable hX.aemeasurable
  refine (memLp_two_iff_integrable_sq hgm).mpr ((((integrable_const (1 : ℝ)).add
    hX.integrable_sq).const_mul |K|).mono' (hgm.pow 2) (Eventually.of_forall fun ω ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (hK (X ω)).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))

/-- Pythagorean $L^2$ identity $E[(A + B)^2] = E[A^2] + E[B^2]$ for orthogonal $A, B \in L^2$. -/
theorem integral_orthogonal_add_sq {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P)
    (h0 : ∫ ω, A ω * B ω ∂P = 0) :
    ∫ ω, (A ω + B ω) ^ 2 ∂P = (∫ ω, A ω ^ 2 ∂P) + ∫ ω, B ω ^ 2 ∂P := by
  have hci : Integrable (fun ω ↦ 2 * (A ω * B ω)) P := by
    simpa only [Pi.mul_apply] using (hA.integrable_mul hB).const_mul 2
  simp_rw [show ∀ ω, (A ω + B ω) ^ 2 = (A ω ^ 2 + 2 * (A ω * B ω)) + B ω ^ 2 from fun _ ↦ by ring]
  rw [integral_add (f := fun ω ↦ A ω ^ 2 + 2 * (A ω * B ω)) (g := fun ω ↦ B ω ^ 2)
      (hA.integrable_sq.add hci) hB.integrable_sq,
    integral_add (f := fun ω ↦ A ω ^ 2) (g := fun ω ↦ 2 * (A ω * B ω)) hA.integrable_sq hci,
    integral_const_mul, h0, mul_zero, add_zero]

/-- Exact one-step $L^2$ orthogonality $E[(U + V(W_t - W_s))^2] = E[U^2] + (t - s)\,E[V^2]$
for $\mathcal{F}_s$-strongly measurable square-integrable $U, V$ ($s \le t$). -/
theorem integral_add_mul_sub_sq {s t : ℝ≥0} (hW : IsFilteredPreBrownianReal ℱ W P) (hst : s ≤ t)
    {U V : Ω → ℝ} (hUm : StronglyMeasurable[ℱ s] U) (hVm : StronglyMeasurable[ℱ s] V)
    (hU₂ : MemLp U 2 P) (hV₂ : MemLp V 2 P) :
    ∫ ω, (U ω + V ω * (W t ω - W s ω)) ^ 2 ∂P =
      (∫ ω, U ω ^ 2 ∂P) + ((t : ℝ) - s) * ∫ ω, V ω ^ 2 ∂P := by
  rw [integral_orthogonal_add_sq hU₂ (hW.memLp_mul_sub hst hVm hV₂), hW.integral_sq_mul_sub hst hVm,
    mul_comm]
  simp_rw [← mul_assoc]
  exact hW.integral_mul_sub_eq_zero (ξ := fun ω ↦ U ω * V ω) hst (hUm.mul hVm)

private lemma integral_affine_sq_bound [IsProbabilityMeasure P] {D B : Ω → ℝ} (hD₂ : MemLp D 2 P)
    (hB₂ : MemLp B 2 P) {A C : ℝ} (hpt : ∀ ω, B ω ^ 2 ≤ A * D ω ^ 2 + C) : ∫ ω, B ω ^ 2 ∂P ≤ A * (∫
    ω, D ω ^ 2 ∂P) + C := by
  refine (integral_mono (g := fun ω ↦ A * D ω ^ 2 + C) hB₂.integrable_sq
    ((hD₂.integrable_sq.const_mul A).add (integrable_const C)) hpt).trans_eq ?_
  rw [integral_add (f := fun ω ↦ A * D ω ^ 2) (g := fun _ ↦ C) (hD₂.integrable_sq.const_mul A)
    (integrable_const C), integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma integral_drift_step_sq_le [IsProbabilityMeasure P] {D B : Ω → ℝ} (hD₂ : MemLp D 2 P)
    (hB₂ : MemLp B 2 P) {dt T A C : ℝ} (hdt0 : 0 ≤ dt) (hdtT : dt ≤ T) (hB : ∀ ω, B ω ^ 2 ≤ A * D ω
    ^ 2 + C) : ∫ ω, (D ω + B ω * dt) ^ 2 ∂P ≤ (1 + dt) * (∫ ω, D ω ^ 2 ∂P) + dt * (1 + T) * (A * (∫
    ω, D ω ^ 2 ∂P) + C) := by
  have hdom : Integrable (fun ω ↦ A * D ω ^ 2 + C) P := (hD₂.integrable_sq.const_mul A).add
    (integrable_const C)
  have hpt : ∀ ω, (D ω + B ω * dt) ^ 2 ≤ (1 + dt) * D ω ^ 2 + dt * (1 + T) * (A * D ω ^ 2 + C) :=
    fun ω ↦ by
    have h1 : (D ω + B ω * dt) ^ 2 ≤ (1 + dt) * D ω ^ 2 + dt * (1 + dt) * B ω ^ 2 := by
      nlinarith [mul_nonneg hdt0 (sq_nonneg (D ω - B ω))]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : 1 + dt ≤ 1 + T)
      hdt0) (sq_nonneg (B ω))
    linarith [mul_le_mul_of_nonneg_left (hB ω) (mul_nonneg hdt0 (by linarith : 0 ≤ 1 + T))]
  refine (integral_mono (g := fun ω ↦ (1 + dt) * D ω ^ 2 + dt * (1 + T) * (A * D ω ^ 2 + C))
    (hD₂.add (hB₂.mul_const dt)).integrable_sq ((hD₂.integrable_sq.const_mul _).add
    (hdom.const_mul _)) hpt).trans_eq ?_
  rw [integral_add (f := fun ω ↦ (1 + dt) * D ω ^ 2) (g := fun ω ↦ dt * (1 + T) * (A * D ω ^ 2 + C))
    (hD₂.integrable_sq.const_mul _) (hdom.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (f := fun ω ↦ A * D ω ^ 2) (g := fun _ ↦ C) (hD₂.integrable_sq.const_mul A)
    (integrable_const C), integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma lipschitz_measurable_and_sq_le {g : ℝ → ℝ} {L : ℝ} (hg : ∀ x y, |g x - g y| ≤ L * |x -
    y|) : Measurable g ∧ ∀ x, g x ^ 2 ≤ 2 * (g 0 ^ 2 + L ^ 2) * (1 + x ^ 2) := by
  refine ⟨(LipschitzWith.of_dist_le' fun x y ↦ by simpa [Real.dist_eq] using hg x y
    ).continuous.measurable, fun x ↦ ?_⟩
  have h0 := hg x 0; rw [sub_zero] at h0; have htri : |g x| ≤ |g 0| + |L| * |x| := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg x), abs_sub_abs_le_abs_sub (g
      x) (g 0)]
  have hsq1 : g x ^ 2 ≤ (|g 0| + |L| * |x|) ^ 2 := by
    rw [← sq_abs (g x)]
    exact sq_le_sq' (by linarith [abs_nonneg (g x), abs_nonneg (g 0), abs_nonneg L, abs_nonneg x])
      htri
  nlinarith [sq_nonneg (|g 0| - |L| * |x|), sq_abs (g 0), sq_abs L, sq_abs x, sq_nonneg x, sq_nonneg
    (g 0), sq_nonneg L]

private lemma perturbed_sq_le {g₁ g₂ : ℝ → ℝ} {L ε : ℝ} (hg₁ : ∀ x y, |g₁ x - g₁ y| ≤ L * |x - y|)
    (hε : ∀ y, |g₁ y - g₂ y| ≤ ε) : ∀ x, g₂ x ^ 2 ≤ (4 * (g₁ 0 ^ 2 + L ^ 2) + 2 * ε ^ 2) * (1 + x ^
    2) := by
  have hg1 := (lipschitz_measurable_and_sq_le hg₁).2; intro x
  have hp := hε x; rw [abs_sub_comm] at hp; have hdiff : |g₂ x| ≤ |g₁ x| + |ε| := by
    linarith [abs_sub_abs_le_abs_sub (g₂ x) (g₁ x), le_abs_self ε]
  have hsq1 : g₂ x ^ 2 ≤ (|g₁ x| + |ε|) ^ 2 := by
    have ha : -(|g₁ x| + |ε|) ≤ |g₂ x| := by
      linarith [abs_nonneg (g₂ x), abs_nonneg (g₁ x), abs_nonneg ε]
    rw [← sq_abs (g₂ x)]; exact sq_le_sq' ha hdiff
  nlinarith [sq_nonneg (|g₁ x| - |ε|), sq_abs (g₁ x), sq_abs ε, hg1 x, sq_nonneg x, sq_nonneg ε]

private lemma perturbed_diff_sq_le {g₁ g₂ : ℝ → ℝ} {L ε x y : ℝ} (hL : 0 ≤ L) (hε0 : 0 ≤ ε) (hg₁ : ∀
    u v, |g₁ u - g₁ v| ≤ L * |u - v|) (hε : ∀ v, |g₁ v - g₂ v| ≤ ε) : (g₁ x - g₂ y) ^ 2 ≤ 2 * L ^ 2
    * (x - y) ^ 2 + 2 * ε ^ 2 := by
  have h3 := abs_add_le (g₁ x - g₁ y) (g₁ y - g₂ y)
  rw [show (g₁ x - g₁ y) + (g₁ y - g₂ y) = g₁ x - g₂ y from by ring] at h3
  have htri : |g₁ x - g₂ y| ≤ L * |x - y| + ε := by linarith [hg₁ x y, hε y]
  have hnonneg : 0 ≤ L * |x - y| + ε := add_nonneg (mul_nonneg hL (abs_nonneg (x - y))) hε0
  have hsq1 : (g₁ x - g₂ y) ^ 2 ≤ (L * |x - y| + ε) ^ 2 := by
    rw [← sq_abs (g₁ x - g₂ y)]; exact sq_le_sq' (by linarith [abs_nonneg (g₁ x - g₂ y)]) htri
  nlinarith [sq_nonneg (L * |x - y| - ε), sq_abs (x - y)]

/-- Uniform $L^2(P)$ moment propagation under quadratic linear growth. -/
theorem memLp_eulerMaruyamaGrid (hb : Measurable b) (hσ : Measurable σ) {K : ℝ} (hb_growth : ∀ x, b
    x ^ 2 ≤ K * (1 + x ^ 2)) (hσ_growth : ∀ x, σ x ^ 2 ≤ K * (1 + x ^ 2)) (hτ : MonotoneOn τ
    (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ :
    MemLp ξ 2 P) (hn : n ≤ N) : MemLp (eulerMaruyamaGrid b σ τ W ξ n) 2 P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction n with | zero => exact hξ₂ | succ k ih =>
    have hkN := Nat.lt_of_succ_le hn; have hXk := ih hkN.le
    exact ((hXk.add ((memLp_comp_of_sq_le hb hb_growth hXk).mul_const _)).add
      (memLp_eulerMaruyamaGrid_diffusive hb hσ hτ hW hξm hkN (memLp_comp_of_sq_le hσ hσ_growth
      hXk)))

/-- One-step mean-square moment bound under quadratic linear growth ($0 \le n < N$). -/
theorem one_add_integral_eulerMaruyamaGrid_succ_sq_le (hb : Measurable b) (hσ : Measurable σ) {K :
    ℝ} (hK : 0 ≤ K) (hb_growth : ∀ x, b x ^ 2 ≤ K * (1 + x ^ 2)) (hσ_growth : ∀ x, σ x ^ 2 ≤ K * (1
    + x ^ 2)) (hτ : MonotoneOn τ (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξm :
    StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ : MemLp ξ 2 P) (hn : n < N) : 1 + ∫ ω, (eulerMaruyamaGrid b
    σ τ W ξ (n + 1) ω) ^ 2 ∂P ≤ (1 + (1 + K * (((τ N : ℝ) - τ 0) + 2)) * ((τ (n + 1) : ℝ) - τ n)) *
    (1 + ∫ ω, (eulerMaruyamaGrid b σ τ W ξ n ω) ^ 2 ∂P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Xn := eulerMaruyamaGrid b σ τ W ξ n; let dt : ℝ := (τ (n + 1) : ℝ) - τ n
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  have hdt0 : 0 ≤ dt := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hstep)
  have hdtT : dt ≤ (τ N : ℝ) - τ 0 := sub_le_sub
    (NNReal.coe_le_coe.mpr (hτ hn Set.self_mem_Iic hn))
    (NNReal.coe_le_coe.mpr (hτ (Nat.zero_le N) hn.le (Nat.zero_le n)))
  have hKdt : 0 ≤ K * dt := mul_nonneg hK hdt0
  have hXm := stronglyMeasurable_eulerMaruyamaGrid hb hσ hτ hW.adapted hξm hn.le
  have hX₂ := memLp_eulerMaruyamaGrid hb hσ hb_growth hσ_growth hτ hW hξm hξ₂ hn.le
  have hb₂ := memLp_comp_of_sq_le hb hb_growth hX₂; have hσ₂ := memLp_comp_of_sq_le hσ hσ_growth hX₂
  have hUm : StronglyMeasurable[ℱ (τ n)] (fun ω ↦ Xn ω + b (Xn ω) * dt) := hXm.add
    ((hb.stronglyMeasurable.comp_measurable hXm.measurable).mul_const dt)
  have hσm : StronglyMeasurable[ℱ (τ n)] (fun ω ↦ σ (Xn ω)) := hσ.stronglyMeasurable.comp_measurable
    hXm.measurable
  have hiso := integral_add_mul_sub_sq hW hstep hUm hσm (hX₂.add (hb₂.mul_const dt)) hσ₂
  have hUb := integral_drift_step_sq_le hX₂ hb₂ hdt0 hdtT (A := K) (C := K) fun ω ↦ by
    linarith [hb_growth (Xn ω)]
  have hσb := integral_affine_sq_bound hX₂ hσ₂ (A := K) (C := K) fun ω ↦ by
    linarith [hσ_growth (Xn ω)]
  change 1 + ∫ ω, (Xn ω + b (Xn ω) * dt + σ (Xn ω) * (W (τ (n + 1)) ω - W (τ n) ω)) ^ 2 ∂P ≤ (1 + (1
    + K * (((τ N : ℝ) - τ 0) + 2)) * dt) * (1 + ∫ ω, Xn ω ^ 2 ∂P)
  rw [hiso]; nlinarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (Xn ω), mul_le_mul_of_nonneg_left
    hσb hdt0, hKdt]

private lemma gronwall_grid_le (hτ : MonotoneOn τ (Set.Iic N)) {u : ℕ → ℝ} (hu : ∀ k ≤ N, 0 ≤ u k)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hstep : ∀ k < N, u (k + 1) ≤ (1 + β * ((τ (k + 1) : ℝ) - τ
    k)) * u k + δ * ((τ (k + 1) : ℝ) - τ k)) (hn : n ≤ N) : u n ≤ (u 0 + δ * ((τ n : ℝ) - τ 0)) *
    Real.exp (β * ((τ n : ℝ) - τ 0)) := by
  let u' : ℕ → ℝ := fun k ↦ if k ≤ N then u k else 0
  let c : ℕ → ℝ := fun k ↦ if k < N then β * ((τ (k + 1) : ℝ) - τ k) else 0
  let d : ℕ → ℝ := fun k ↦ if k < N then δ * ((τ (k + 1) : ℝ) - τ k) else 0
  have hdg := discrete_gronwall (u := u') (c := c) (b := d) (n₀ := 0)
    (by simp [u', hu 0 (Nat.zero_le N)])
    (fun k _ ↦ by
      by_cases hk : k < N
      · simp only [u', c, d, hk, hk.le, Nat.succ_le_of_lt hk, ↓reduceIte]; exact hstep k hk
      · have hsucc : ¬ k + 1 ≤ N := fun h ↦ hk (Nat.lt_of_succ_le h)
        simp only [u', c, d, hk, hsucc, ↓reduceIte, add_zero, one_mul]
        split_ifs with hle; exacts [hu k hle, le_rfl])
    (fun k _ ↦ by
      dsimp only [c]; split_ifs with hk
      · exact mul_nonneg hβ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ hk.le hk (Nat.le_succ k))))
      · exact le_rfl)
    (fun k _ ↦ by
      dsimp only [d]; split_ifs with hk
      · exact mul_nonneg hδ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ hk.le hk (Nat.le_succ k))))
      · exact le_rfl)
    (Nat.zero_le n)
  have hsum_c : ∑ i ∈ Ico 0 n, c i = β * ((τ n : ℝ) - τ 0) := by
    rw [Nat.Ico_zero_eq_range,
      sum_congr rfl fun i hi ↦ ite_eq_left (lt_of_lt_of_le (mem_range.mp hi) hn),
      ← mul_sum, sum_range_sub (fun k ↦ (τ k : ℝ)) n]
  have hsum_d : ∑ i ∈ Ico 0 n, d i = δ * ((τ n : ℝ) - τ 0) := by
    rw [Nat.Ico_zero_eq_range,
      sum_congr rfl fun i hi ↦ ite_eq_left (lt_of_lt_of_le (mem_range.mp hi) hn),
      ← mul_sum, sum_range_sub (fun k ↦ (τ k : ℝ)) n]
  rw [hsum_c, hsum_d] at hdg
  simpa [u', hn] using hdg

/-- Global exponential mean-square moment bound under quadratic linear growth ($0 \le n \le N$). -/
theorem one_add_integral_eulerMaruyamaGrid_sq_le (hb : Measurable b) (hσ : Measurable σ) {K : ℝ} (hK
    : 0 ≤ K) (hb_growth : ∀ x, b x ^ 2 ≤ K * (1 + x ^ 2)) (hσ_growth : ∀ x, σ x ^ 2 ≤ K * (1 + x ^
    2)) (hτ : MonotoneOn τ (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξm :
    StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ : MemLp ξ 2 P) (hn : n ≤ N) : 1 + ∫ ω, (eulerMaruyamaGrid b
    σ τ W ξ n ω) ^ 2 ∂P ≤ (1 + ∫ ω, ξ ω ^ 2 ∂P) * Real.exp ((1 + K * (((τ N : ℝ) - τ 0) + 2)) * ((τ
    n : ℝ) - τ 0)) := by
  have hα : 0 ≤ 1 + K * (((τ N : ℝ) - τ 0) + 2) := by
    have : 0 ≤ (τ N : ℝ) - τ 0 :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.zero_le N) Set.self_mem_Iic (Nat.zero_le N)))
    positivity
  have hstep : ∀ k < N, 1 + ∫ ω, (eulerMaruyamaGrid b σ τ W ξ (k + 1) ω) ^ 2 ∂P ≤ (1 + (1 + K * (((τ
      N : ℝ) - τ 0) + 2)) * ((τ (k + 1) : ℝ) - τ k)) * (1 + ∫ ω, (eulerMaruyamaGrid b σ τ W ξ k ω) ^
        2 ∂P) + 0 * ((τ (k + 1) : ℝ) - τ k) := by
    intro k hk
    simpa using one_add_integral_eulerMaruyamaGrid_succ_sq_le hb hσ hK hb_growth hσ_growth hτ hW hξm
      hξ₂ hk
  simpa using gronwall_grid_le hτ (u := fun k ↦ 1 + ∫ ω, (eulerMaruyamaGrid b σ τ W ξ k ω) ^ 2 ∂P)
    (fun _ _ ↦ add_nonneg zero_le_one (integral_nonneg fun _ ↦ sq_nonneg _)) hα le_rfl hstep hn

/-- $L^2(P)$ membership of `eulerMaruyamaGrid` under global $L$-Lipschitz coefficients. -/
theorem memLp_eulerMaruyamaGrid_of_lipschitz {L : ℝ} (hb₁ : ∀ x y, |b₁ x - b₁ y| ≤ L * |x - y|) (hσ₁
    : ∀ x y, |σ₁ x - σ₁ y| ≤ L * |x - y|) (hτ : MonotoneOn τ (Set.Iic N)) (hW :
    IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ : MemLp ξ 2 P) (hn :
    n ≤ N) : MemLp (eulerMaruyamaGrid b₁ σ₁ τ W ξ n) 2 P := by
  obtain ⟨hbm, hbg⟩ := lipschitz_measurable_and_sq_le hb₁
  obtain ⟨hσm, hσg⟩ := lipschitz_measurable_and_sq_le hσ₁
  exact memLp_eulerMaruyamaGrid hbm hσm (fun x ↦ (hbg x).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity))) (fun x ↦ (hσg x).trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (by positivity))) hτ hW hξm hξ₂ hn

/-- $L^2(P)$ membership of `eulerMaruyamaGrid` for coefficients close to Lipschitz ones. -/
theorem memLp_eulerMaruyamaGrid_of_perturbed {L εb εσ : ℝ} (hb₁ : ∀ x y, |b₁ x - b₁ y| ≤ L * |x -
    y|) (hσ₁ : ∀ x y, |σ₁ x - σ₁ y| ≤ L * |x - y|) (hb₂m : Measurable b₂) (hσ₂m : Measurable σ₂)
    (hεb : ∀ y, |b₁ y - b₂ y| ≤ εb) (hεσ : ∀ y, |σ₁ y - σ₂ y| ≤ εσ) (hτ : MonotoneOn τ (Set.Iic N))
    (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ : MemLp ξ 2 P)
    (hn : n ≤ N) : MemLp (eulerMaruyamaGrid b₂ σ₂ τ W ξ n) 2 P :=
  memLp_eulerMaruyamaGrid hb₂m hσ₂m (fun x ↦ (perturbed_sq_le hb₁ hεb x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun x ↦ (perturbed_sq_le hσ₁ hεσ x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
      positivity))) hτ hW hξm hξ₂ hn

/-- One-step quantitative $L^2(P)$ stability in initial data and perturbed coefficients. -/
theorem integral_eulerMaruyamaGrid_sub_succ_sq_le {L εb εσ : ℝ} (hL : 0 ≤ L) (hεb0 : 0 ≤ εb) (hεσ0 :
    0 ≤ εσ) (hb₁ : ∀ x y, |b₁ x - b₁ y| ≤ L * |x - y|) (hσ₁ : ∀ x y, |σ₁ x - σ₁ y| ≤ L * |x - y|)
    (hb₂m : Measurable b₂) (hσ₂m : Measurable σ₂) (hεb : ∀ y, |b₁ y - b₂ y| ≤ εb) (hεσ : ∀ y, |σ₁ y
    - σ₂ y| ≤ εσ) (hτ : MonotoneOn τ (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξ₁m :
    StronglyMeasurable[ℱ (τ 0)] ξ₁) (hξ₂m : StronglyMeasurable[ℱ (τ 0)] ξ₂) (hξ₁₂ : MemLp ξ₁ 2 P)
    (hξ₂₂ : MemLp ξ₂ 2 P) (hn : n < N) : ∫ ω, (eulerMaruyamaGrid b₁ σ₁ τ W ξ₁ (n + 1) ω -
    eulerMaruyamaGrid b₂ σ₂ τ W ξ₂ (n + 1) ω) ^ 2 ∂P ≤ (1 + (1 + 2 * L ^ 2 * (((τ N : ℝ) - τ 0) +
    2)) * ((τ (n + 1) : ℝ) - τ n)) * (∫ ω, (eulerMaruyamaGrid b₁ σ₁ τ W ξ₁ n ω - eulerMaruyamaGrid
    b₂ σ₂ τ W ξ₂ n ω) ^ 2 ∂P) + (2 * (((τ N : ℝ) - τ 0) + 1) * εb ^ 2 + 2 * εσ ^ 2) * ((τ (n + 1) :
    ℝ) - τ n) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hb₁m, hb₁g⟩ := lipschitz_measurable_and_sq_le hb₁
  obtain ⟨hσ₁m, hσ₁g⟩ := lipschitz_measurable_and_sq_le hσ₁
  let X₁ := eulerMaruyamaGrid b₁ σ₁ τ W ξ₁ n; let X₂ := eulerMaruyamaGrid b₂ σ₂ τ W ξ₂ n
  let D : Ω → ℝ := fun ω ↦ X₁ ω - X₂ ω; let dt : ℝ := (τ (n + 1) : ℝ) - τ n
  let Δb : Ω → ℝ := fun ω ↦ b₁ (X₁ ω) - b₂ (X₂ ω); let Δσ : Ω → ℝ := fun ω ↦ σ₁ (X₁ ω) - σ₂ (X₂ ω)
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  have hdt0 : 0 ≤ dt := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hstep)
  have hdtT : dt ≤ (τ N : ℝ) - τ 0 := sub_le_sub
    (NNReal.coe_le_coe.mpr (hτ hn Set.self_mem_Iic hn))
    (NNReal.coe_le_coe.mpr (hτ (Nat.zero_le N) hn.le (Nat.zero_le n)))
  have hX₁m := stronglyMeasurable_eulerMaruyamaGrid hb₁m hσ₁m hτ hW.adapted hξ₁m hn.le
  have hX₂m := stronglyMeasurable_eulerMaruyamaGrid hb₂m hσ₂m hτ hW.adapted hξ₂m hn.le
  have hX₁₂ := memLp_eulerMaruyamaGrid_of_lipschitz hb₁ hσ₁ hτ hW hξ₁m hξ₁₂ hn.le
  have hX₂₂ := memLp_eulerMaruyamaGrid_of_perturbed hb₁ hσ₁ hb₂m hσ₂m hεb hεσ hτ hW hξ₂m hξ₂₂ hn.le
  have hD₂ : MemLp D 2 P := hX₁₂.sub hX₂₂; have hΔbm : StronglyMeasurable[ℱ (τ n)] Δb :=
    (hb₁m.stronglyMeasurable.comp_measurable hX₁m.measurable).sub
      (hb₂m.stronglyMeasurable.comp_measurable hX₂m.measurable)
  have hΔσm : StronglyMeasurable[ℱ (τ n)] Δσ := (hσ₁m.stronglyMeasurable.comp_measurable
    hX₁m.measurable).sub (hσ₂m.stronglyMeasurable.comp_measurable hX₂m.measurable)
  have hΔb₂ : MemLp Δb 2 P := (memLp_comp_of_sq_le hb₁m hb₁g hX₁₂).sub (memLp_comp_of_sq_le hb₂m
    (perturbed_sq_le hb₁ hεb) hX₂₂)
  have hΔσ₂ : MemLp Δσ 2 P := (memLp_comp_of_sq_le hσ₁m hσ₁g hX₁₂).sub (memLp_comp_of_sq_le hσ₂m
    (perturbed_sq_le hσ₁ hεσ) hX₂₂)
  have hUm : StronglyMeasurable[ℱ (τ n)] (fun ω ↦ D ω + Δb ω * dt) := (hX₁m.sub hX₂m).add
    (hΔbm.mul_const dt)
  have hiso := integral_add_mul_sub_sq hW hstep hUm hΔσm (hD₂.add (hΔb₂.mul_const dt)) hΔσ₂
  have hUb := integral_drift_step_sq_le hD₂ hΔb₂ hdt0 hdtT fun _ ↦ perturbed_diff_sq_le hL hεb0 hb₁
    hεb
  have hσb := integral_affine_sq_bound hD₂ hΔσ₂ fun _ ↦ perturbed_diff_sq_le hL hεσ0 hσ₁ hεσ
  simp_rw [show ∀ ω, (eulerMaruyamaGrid b₁ σ₁ τ W ξ₁ (n + 1) ω - eulerMaruyamaGrid b₂ σ₂ τ W ξ₂ (n +
    1) ω) ^ 2 = ((D ω + Δb ω * dt) + Δσ ω * (W (τ (n + 1)) ω - W (τ n) ω)) ^ 2 from fun ω ↦ by
    change (eulerMaruyamaStep b₁ σ₁ (X₁ ω) dt (W (τ (n + 1)) ω - W (τ n) ω) - eulerMaruyamaStep b₂
      σ₂ (X₂ ω) dt (W (τ (n + 1)) ω - W (τ n) ω)) ^ 2 = _
    rw [eulerMaruyamaStep_apply, eulerMaruyamaStep_apply]; dsimp [D, Δb, Δσ]; ring]
  rw [hiso]; nlinarith [mul_le_mul_of_nonneg_left hσb hdt0]

/-- Closed-form quantitative $L^2(P)$ Grönwall stability bound over $0 \le n \le N$. -/
theorem integral_eulerMaruyamaGrid_sub_sq_le {L εb εσ : ℝ} (hL : 0 ≤ L) (hεb0 : 0 ≤ εb) (hεσ0 : 0 ≤
    εσ) (hb₁ : ∀ x y, |b₁ x - b₁ y| ≤ L * |x - y|) (hσ₁ : ∀ x y, |σ₁ x - σ₁ y| ≤ L * |x - y|) (hb₂m
    : Measurable b₂) (hσ₂m : Measurable σ₂) (hεb : ∀ y, |b₁ y - b₂ y| ≤ εb) (hεσ : ∀ y, |σ₁ y - σ₂
    y| ≤ εσ) (hτ : MonotoneOn τ (Set.Iic N)) (hW : IsFilteredPreBrownianReal ℱ W P) (hξ₁m :
    StronglyMeasurable[ℱ (τ 0)] ξ₁) (hξ₂m : StronglyMeasurable[ℱ (τ 0)] ξ₂) (hξ₁₂ : MemLp ξ₁ 2 P)
    (hξ₂₂ : MemLp ξ₂ 2 P) (hn : n ≤ N) : ∫ ω, (eulerMaruyamaGrid b₁ σ₁ τ W ξ₁ n ω -
    eulerMaruyamaGrid b₂ σ₂ τ W ξ₂ n ω) ^ 2 ∂P ≤ ((∫ ω, (ξ₁ ω - ξ₂ ω) ^ 2 ∂P) + (2 * (((τ N : ℝ) - τ
    0) + 1) * εb ^ 2 + 2 * εσ ^ 2) * ((τ n : ℝ) - τ 0)) * Real.exp ((1 + 2 * L ^ 2 * (((τ N : ℝ) - τ
    0) + 2)) * ((τ n : ℝ) - τ 0)) := by
  have hT0 : 0 ≤ (τ N : ℝ) - τ 0 :=
    sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.zero_le N) Set.self_mem_Iic (Nat.zero_le N)))
  exact gronwall_grid_le hτ (u := fun k ↦ ∫ ω, (eulerMaruyamaGrid b₁ σ₁ τ W ξ₁ k ω -
    eulerMaruyamaGrid b₂ σ₂ τ W ξ₂ k ω) ^ 2 ∂P)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity) (by positivity)
    (fun _ hk ↦ integral_eulerMaruyamaGrid_sub_succ_sq_le hL hεb0 hεσ0 hb₁ hσ₁ hb₂m hσ₂m hεb hεσ hτ
      hW hξ₁m hξ₂m hξ₁₂ hξ₂₂ hk) hn

/-- Initial-data $L^2(P)$ Grönwall stability under $L$-Lipschitz coefficients $(b, \sigma)$. -/
theorem integral_eulerMaruyamaGrid_sub_sq_le_of_eq {L : ℝ} (hL : 0 ≤ L) (hb : ∀ x y, |b x - b y| ≤ L
    * |x - y|) (hσ : ∀ x y, |σ x - σ y| ≤ L * |x - y|) (hτ : MonotoneOn τ (Set.Iic N)) (hW :
    IsFilteredPreBrownianReal ℱ W P) (hξ₁m : StronglyMeasurable[ℱ (τ 0)] ξ₁) (hξ₂m :
    StronglyMeasurable[ℱ (τ 0)] ξ₂) (hξ₁₂ : MemLp ξ₁ 2 P) (hξ₂₂ : MemLp ξ₂ 2 P) (hn : n ≤ N) : ∫ ω,
    (eulerMaruyamaGrid b σ τ W ξ₁ n ω - eulerMaruyamaGrid b σ τ W ξ₂ n ω) ^ 2 ∂P ≤ (∫ ω, (ξ₁ ω - ξ₂
    ω) ^ 2 ∂P) * Real.exp ((1 + 2 * L ^ 2 * (((τ N : ℝ) - τ 0) + 2)) * ((τ n : ℝ) - τ 0)) := by
  obtain ⟨hbm, -⟩ := lipschitz_measurable_and_sq_le hb
  obtain ⟨hσm, -⟩ := lipschitz_measurable_and_sq_le hσ
  simpa using integral_eulerMaruyamaGrid_sub_sq_le hL le_rfl le_rfl hb hσ hbm hσm (fun _ ↦ by simp)
    (fun _ ↦ by simp) hτ hW hξ₁m hξ₂m hξ₁₂ hξ₂₂ hn

private lemma memLp_affine_grid (γ c σ₀ : ℝ) (hτ : MonotoneOn τ (Set.Iic N)) (hW :
    IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ : MemLp ξ 2 P) (hn :
    n ≤ N) : MemLp (eulerMaruyamaGrid (fun x ↦ -γ * x + c) (fun _ ↦ σ₀) τ W ξ n) 2 P :=
  memLp_eulerMaruyamaGrid_of_lipschitz (L := |γ|) (fun x y ↦ by rw [show (-γ * x + c) - (-γ * y + c)
    = (-γ) * (x - y) by ring, abs_mul, abs_neg])
    (fun x y ↦ by rw [sub_self, abs_zero]; exact mul_nonneg (abs_nonneg γ) (abs_nonneg _))
    hτ hW hξm hξ₂ hn

/-- Affine-drift mean recurrence $E[X_{n+1}] = (1 - \gamma h_n)\,E[X_n] + c h_n$. -/
theorem integral_eulerMaruyamaGrid_affine_succ (γ c σ₀ : ℝ) (hτ : MonotoneOn τ (Set.Iic N)) (hW :
    IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ : MemLp ξ 2 P) (hn :
    n < N) : ∫ ω, eulerMaruyamaGrid (fun x ↦ -γ * x + c) (fun _ ↦ σ₀) τ W ξ (n + 1) ω ∂P = (1 - γ *
    ((τ (n + 1) : ℝ) - τ n)) * (∫ ω, eulerMaruyamaGrid (fun x ↦ -γ * x + c) (fun _ ↦ σ₀) τ W ξ n ω
    ∂P) + c * ((τ (n + 1) : ℝ) - τ n) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX₁ := (memLp_affine_grid γ c σ₀ hτ hW hξm hξ₂ hn.le).integrable one_le_two
  rw [integral_eulerMaruyamaGrid_succ (b := fun x ↦ -γ * x + c) (σ := fun _ ↦ σ₀)
    ((measurable_const_mul (-γ)).add_const c) measurable_const hτ hW hξm hn hX₁ ((hX₁.const_mul
    (-γ)).add (integrable_const c)) (memLp_const σ₀), integral_add (f := fun ω ↦ -γ *
    eulerMaruyamaGrid (fun x ↦ -γ * x + c) (fun _ ↦ σ₀) τ W ξ n ω) (g := fun _ ↦ c) (hX₁.const_mul
    (-γ)) (integrable_const c), integral_const_mul, integral_const, probReal_univ, one_smul]; ring

/-- Affine-drift variance recurrence for `eulerMaruyamaGrid` with constant volatility $\sigma_0$. -/
theorem variance_eulerMaruyamaGrid_affine_succ (γ c σ₀ : ℝ) (hτ : MonotoneOn τ (Set.Iic N)) (hW :
    IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ (τ 0)] ξ) (hξ₂ : MemLp ξ 2 P) (hn :
    n < N) : variance (eulerMaruyamaGrid (fun x ↦ -γ * x + c) (fun _ ↦ σ₀) τ W ξ (n + 1)) P = (1 - γ
    * ((τ (n + 1) : ℝ) - τ n)) ^ 2 * variance (eulerMaruyamaGrid (fun x ↦ -γ * x + c) (fun _ ↦ σ₀) τ
    W ξ n) P + σ₀ ^ 2 * ((τ (n + 1) : ℝ) - τ n) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Xn := eulerMaruyamaGrid (fun x ↦ -γ * x + c) (fun _ ↦ σ₀) τ W ξ n
  let dt : ℝ := (τ (n + 1) : ℝ) - τ n
  have hstep : τ n ≤ τ (n + 1) := hτ hn.le hn (Nat.le_succ n)
  have hXm := stronglyMeasurable_eulerMaruyamaGrid (b := fun x ↦ -γ * x + c) (σ := fun _ ↦ σ₀)
    ((measurable_const_mul (-γ)).add_const c) measurable_const hτ hW.adapted hξm hn.le
  have hX₂ := memLp_affine_grid γ c σ₀ hτ hW hξm hξ₂ hn.le
  let A : Ω → ℝ := fun ω ↦ (1 - γ * dt) * Xn ω
  let B : Ω → ℝ := fun ω ↦ σ₀ * (W (τ (n + 1)) ω - W (τ n) ω)
  have hA₂ : MemLp A 2 P := hX₂.const_mul _; have hΔW_law := hW.hasLaw_sub_of_le hstep
  have hB₂ : MemLp B 2 P := (hΔW_law.memLp (memLp_id_gaussianReal 2)).const_mul σ₀
  have hind : IndepFun A B P := (indepFun_past_sub hW hstep (hXm.const_mul _)).comp measurable_id
    (measurable_const_mul σ₀)
  rw [show eulerMaruyamaGrid (fun x ↦ -γ * x + c) (fun _ ↦ σ₀) τ W ξ (n + 1) = fun ω ↦ (A + B) ω + c
    * dt by ext ω; dsimp [A, B, Xn, dt]; simp; ring, variance_add_const (hA₂.add
    hB₂).aestronglyMeasurable (c * dt), hind.variance_add hA₂ hB₂]
  dsimp [A, B]; rw [variance_const_mul, variance_const_mul]
  change (1 - γ * dt) ^ 2 * variance Xn P + σ₀ ^ 2 * variance (W (τ (n + 1)) - W (τ n)) P = (1 - γ *
    dt) ^ 2 * variance Xn P + σ₀ ^ 2 * dt
  rw [hΔW_law.variance_eq, variance_id_gaussianReal, NNReal.coe_sub hstep]

private lemma variance_linear_uniform_succ (γ σ₀ : ℝ) (h : ℝ≥0) (hW : IsFilteredPreBrownianReal ℱ W
    P) (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (k : ℕ) : variance (eulerMaruyamaGrid
    (fun x ↦ -γ * x) (fun _ ↦ σ₀) (fun j ↦ j • h) W ξ (k + 1)) P = (1 - γ * (h : ℝ)) ^ 2 * variance
    (eulerMaruyamaGrid (fun x ↦ -γ * x) (fun _ ↦ σ₀) (fun j ↦ j • h) W ξ k) P + σ₀ ^ 2 * (h : ℝ) :=
    by
  have hrec := variance_eulerMaruyamaGrid_affine_succ (τ := fun j ↦ j • h) γ 0 σ₀
    (fun _ _ _ _ hij ↦ nsmul_le_nsmul_left h.coe_nonneg hij) hW (zero_nsmul h ▸ hξm) hξ₂
    (Nat.lt_succ_self k)
  simp only [add_zero] at hrec; rw [hrec]; push_cast; ring

/-- Closed-form expectation $E[X_n] = (1 - \gamma h)^n\,E[\xi]$ on $\tau_n = n \cdot h$. -/
theorem integral_eulerMaruyamaGrid_linear_uniform (γ σ₀ : ℝ) (h : ℝ≥0) (hW :
    IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) (n : ℕ) :
    ∫ ω, eulerMaruyamaGrid (fun x ↦ -γ * x) (fun _ ↦ σ₀) (fun k ↦ k • h) W ξ n ω ∂P = (1 - γ * (h :
    ℝ)) ^ n * ∫ ω, ξ ω ∂P := by
  induction n with | zero => simp | succ k ih =>
    have hrec := integral_eulerMaruyamaGrid_affine_succ (τ := fun j ↦ j • h) γ 0 σ₀
      (fun _ _ _ _ hij ↦ nsmul_le_nsmul_left h.coe_nonneg hij) hW (zero_nsmul h ▸ hξm) hξ₂
      (Nat.lt_succ_self k)
    simp only [add_zero, zero_mul] at hrec; rw [hrec, ih, pow_succ']; push_cast; ring

/-- Geometric-series variance on $\tau_n = n \cdot h$ ($h > 0$, $\gamma \ne 0, \gamma h \ne 2$). -/
theorem variance_eulerMaruyamaGrid_linear_uniform {γ : ℝ} (σ₀ : ℝ) {h : ℝ≥0} (hh : 0 < h) (hγ : γ ≠
    0) (hγh : γ * (h : ℝ) ≠ 2) (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ 0]
    ξ) (hξ₂ : MemLp ξ 2 P) (n : ℕ) : variance (eulerMaruyamaGrid (fun x ↦ -γ * x) (fun _ ↦ σ₀) (fun
    k ↦ k • h) W ξ n) P = (1 - γ * (h : ℝ)) ^ (2 * n) * variance ξ P + σ₀ ^ 2 * (h : ℝ) * (1 - (1 -
    γ * (h : ℝ)) ^ (2 * n)) / (1 - (1 - γ * (h : ℝ)) ^ 2) := by
  have hden : 1 - (1 - γ * (h : ℝ)) ^ 2 ≠ 0 := fun heq ↦ by
    rcases mul_eq_zero.mp (by linarith : γ * (h : ℝ) * (2 - γ * (h : ℝ)) = 0) with hgh0 | h2
    · exact (mul_eq_zero.mp hgh0).elim hγ (NNReal.coe_pos.mpr hh).ne'
    · exact hγh (by linarith)
  induction n with | zero => simp | succ k ih =>
    rw [variance_linear_uniform_succ γ σ₀ h hW hξm hξ₂ k, ih, Nat.mul_succ, pow_add]
    field_simp [hden]; ring

/-- Limit $\mathrm{Var}(X_n) \to \sigma_0^2 / (2\gamma - \gamma^2 h)$ when $0 < \gamma h < 2$. -/
theorem tendsto_variance_eulerMaruyamaGrid_linear_uniform {γ : ℝ} (σ₀ : ℝ) {h : ℝ≥0} (hh : 0 < h)
    (hgh_pos : 0 < γ * (h : ℝ)) (hgh_lt : γ * (h : ℝ) < 2) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hξm : StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) : Tendsto (fun n ↦ variance
    (eulerMaruyamaGrid (fun x ↦ -γ * x) (fun _ ↦ σ₀) (fun k ↦ k • h) W ξ n) P) atTop (𝓝 (σ₀ ^ 2 / (2
    * γ - γ ^ 2 * (h : ℝ)))) := by
  have hh_real : (0 : ℝ) < h := NNReal.coe_pos.mpr hh
  have hγ : γ ≠ 0 := fun h0 ↦ by simp [h0] at hgh_pos
  rw [show (fun n ↦ variance (eulerMaruyamaGrid (fun x ↦ -γ * x) (fun _ ↦ σ₀) (fun k ↦ k • h) W ξ n)
    P) = fun n ↦ ((1 - γ * (h : ℝ)) ^ 2) ^ n * variance ξ P + σ₀ ^ 2 * (h : ℝ) * (1 - ((1 - γ *
    (h : ℝ)) ^ 2) ^ n) / (1 - (1 - γ * (h : ℝ)) ^ 2) by
    ext n; rw [variance_eulerMaruyamaGrid_linear_uniform σ₀ hh hγ (ne_of_lt hgh_lt) hW hξm hξ₂ n,
      pow_mul]]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (1 - γ * (h : ℝ))) (by nlinarith)
  have hden2 : 2 * γ - γ ^ 2 * (h : ℝ) ≠ 0 := fun hz ↦ by
    have hpos : 0 < (h : ℝ) * (2 * γ - γ ^ 2 * (h : ℝ)) := by nlinarith
    rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos
  rw [show σ₀ ^ 2 / (2 * γ - γ ^ 2 * (h : ℝ)) = 0 * variance ξ P + σ₀ ^ 2 * (h : ℝ) * (1 - 0) / (1 -
    (1 - γ * (h : ℝ)) ^ 2) by
    rw [zero_mul, zero_add, sub_zero, mul_one, show 1 - (1 - γ * (h : ℝ)) ^ 2 = (h : ℝ) * (2 * γ - γ
      ^ 2 * (h : ℝ)) from by ring]
    field_simp [hh_real.ne', hden2]]
  exact (hpow.mul_const (variance ξ P)).add (((tendsto_const_nhds.sub hpow).const_mul (σ₀ ^ 2 * (h :
    ℝ))).div_const _)

/-- When $2 \le \gamma h$ ($h > 0$) and $\sigma_0 \ne 0$, $\mathrm{Var}(X_n) \to +\infty$. -/
theorem tendsto_atTop_variance_eulerMaruyamaGrid_linear_uniform {γ σ₀ : ℝ} {h : ℝ≥0} (hh : 0 < h)
    (hgh : 2 ≤ γ * (h : ℝ)) (hσ₀ : σ₀ ≠ 0) (hW : IsFilteredPreBrownianReal ℱ W P) (hξm :
    StronglyMeasurable[ℱ 0] ξ) (hξ₂ : MemLp ξ 2 P) : Tendsto (fun n ↦ variance (eulerMaruyamaGrid
    (fun x ↦ -γ * x) (fun _ ↦ σ₀) (fun k ↦ k • h) W ξ n) P) atTop atTop := by
  have hc_pos : 0 < σ₀ ^ 2 * (h : ℝ) := mul_pos (sq_pos_of_ne_zero hσ₀) (NNReal.coe_pos.mpr hh)
  have hr_ge_one : 1 ≤ (1 - γ * (h : ℝ)) ^ 2 := by nlinarith
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos)
  induction n with | zero => simp [variance_nonneg] | succ k ih =>
    rw [variance_linear_uniform_succ γ σ₀ h hW hξm hξ₂ k, Nat.cast_succ]
    linarith [ih.trans (le_mul_of_one_le_left (variance_nonneg _ _) hr_ge_one)]

/-- For $\gamma, h > 0, \sigma_0 \ne 0$, $\mathrm{Var}(X_n)$ is bounded iff $0 < \gamma h < 2$. -/
theorem bddAbove_variance_eulerMaruyamaGrid_linear_uniform_iff {γ σ₀ : ℝ} {h : ℝ≥0} (hγ : 0 < γ) (hh
    : 0 < h) (hσ₀ : σ₀ ≠ 0) (hW : IsFilteredPreBrownianReal ℱ W P) (hξm : StronglyMeasurable[ℱ 0] ξ)
    (hξ₂ : MemLp ξ 2 P) : BddAbove (Set.range fun n ↦ variance (eulerMaruyamaGrid (fun x ↦ -γ * x)
    (fun _ ↦ σ₀) (fun k ↦ k • h) W ξ n) P) ↔ 0 < γ * (h : ℝ) ∧ γ * (h : ℝ) < 2 := by
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨mul_pos hγ (NNReal.coe_pos.mpr hh), ?_⟩, fun ⟨hpos, hlt⟩ ↦
    (tendsto_variance_eulerMaruyamaGrid_linear_uniform σ₀ hh hpos hlt hW hξm hξ₂).bddAbove_range⟩
  by_contra hnot; obtain ⟨N, hN⟩ := (tendsto_atTop.mp
    (tendsto_atTop_variance_eulerMaruyamaGrid_linear_uniform hh (le_of_not_gt hnot) hσ₀ hW hξm hξ₂)
    (B + 1)).exists_forall_of_atTop
  linarith [hN N le_rfl, hB ⟨N, rfl⟩]

end GridTheory

section Witnesses

/-- Concrete witness for `eulerMaruyamaGrid` on $\mathbb{R}$ with nonzero drift $b(x) = x$ and
unit volatility $\sigma(x) = 1$ along $\tau_k = k$ and $W_t(\omega) = t\omega$: the two-step
iterate is $X_2(\omega) = 4 + 3\omega$, taking distinct values at $\omega = 0$ and $\omega = 1$. -/
theorem eulerMaruyamaGrid_linear_witness :
    (∀ ω : ℝ, eulerMaruyamaGrid id (fun _ ↦ 1) (fun k ↦ (k : ℝ≥0))
      (fun t (ω : ℝ) ↦ (t : ℝ) * ω) (fun _ ↦ 1) 2 ω = 4 + 3 * ω) ∧
    eulerMaruyamaGrid id (fun _ ↦ 1) (fun k ↦ (k : ℝ≥0))
      (fun t (ω : ℝ) ↦ (t : ℝ) * ω) (fun _ ↦ 1) 2 0 ≠
    eulerMaruyamaGrid id (fun _ ↦ 1) (fun k ↦ (k : ℝ≥0))
      (fun t (ω : ℝ) ↦ (t : ℝ) * ω) (fun _ ↦ 1) 2 1 := by
  have hval : ∀ ω : ℝ, eulerMaruyamaGrid id (fun _ ↦ 1) (fun k ↦ (k : ℝ≥0))
      (fun t (ω : ℝ) ↦ (t : ℝ) * ω) (fun _ ↦ 1) 2 ω = 4 + 3 * ω := fun ω ↦ by
    simp [eulerMaruyamaGrid_succ, eulerMaruyamaStep_apply]
    ring
  refine ⟨hval, ?_⟩
  rw [hval 0, hval 1]
  norm_num

end Witnesses

end ProbabilityTheory

end
