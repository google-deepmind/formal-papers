module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Kepler's Equation and Smooth Eccentric Anomaly Inversion

Global smooth invertibility, quantitative Lipschitz and error bounds, symmetry, and
$2\pi$-quasi-periodicity for Kepler's transcendental equation $M = E - e \sin E$ in the elliptic
eccentricity regime $e \in [0, 1)$, together with failure of injectivity in the hyperbolic-parameter
regime $e > 1$.

## Main declarations

- `Dynamics.keplerMeanAnomaly`, `Dynamics.keplerMeanAnomaly_def`:
  Kepler's mean-anomaly map $M_e(E) = E - e \sin E$.
- `Dynamics.hasDerivAt_keplerMeanAnomaly`, `Dynamics.deriv_keplerMeanAnomaly`,
  `Dynamics.le_one_sub_mul_cos`, `Dynamics.one_sub_mul_cos_le`, `Dynamics.one_sub_mul_cos_pos`,
  `Dynamics.one_sub_mul_cos_ne_zero`, `Dynamics.le_deriv_keplerMeanAnomaly`,
  `Dynamics.deriv_keplerMeanAnomaly_le`, `Dynamics.deriv_keplerMeanAnomaly_pos`,
  `Dynamics.abs_keplerMeanAnomaly_sub_le`, `Dynamics.keplerMeanAnomaly_add_two_pi`,
  `Dynamics.keplerMeanAnomaly_add_int_mul_two_pi`:
  derivative formula and $[1 - e, 1 + e]$ bounds, uniform deviation bound $|M_e(E) - E| \le e$,
  oddness, and $2\pi$-quasi-periodicity.
- `Dynamics.one_sub_mul_sub_le_keplerMeanAnomaly_sub`,
  `Dynamics.keplerMeanAnomaly_sub_le_one_add_mul_sub`,
  `Dynamics.strictMono_keplerMeanAnomaly`, `Dynamics.tendsto_keplerMeanAnomaly_atTop`,
  `Dynamics.tendsto_keplerMeanAnomaly_atBot`, `Dynamics.surjective_keplerMeanAnomaly`,
  `Dynamics.bijective_keplerMeanAnomaly`, `Dynamics.keplerMeanAnomalyOrderIso`,
  `Dynamics.not_injective_keplerMeanAnomaly_of_one_lt`:
  bilateral chord bounds, strict monotonicity, coercivity at $\pm\infty$, global bijectivity and
  bundled order isomorphism for $e \in [0, 1)$, and non-injectivity for $e > 1$.
- `Dynamics.keplerEccentricAnomaly`, `Dynamics.keplerEccentricAnomaly_def`,
  `Dynamics.keplerMeanAnomaly_keplerEccentricAnomaly`,
  `Dynamics.keplerEccentricAnomaly_keplerMeanAnomaly`,
  `Dynamics.keplerEccentricAnomaly_eq_iff`:
  Kepler's eccentric-anomaly inverse $E_e = M_e^{-1}$ for $e \in [0, 1)$ and two-sided inverse
  identities.
- `Dynamics.strictMono_keplerEccentricAnomaly`, `Dynamics.abs_keplerEccentricAnomaly_sub_le_div`,
  `Dynamics.lipschitzWith_keplerEccentricAnomaly`, `Dynamics.continuous_keplerEccentricAnomaly`,
  `Dynamics.keplerEccentricAnomaly_neg`, `Dynamics.abs_keplerEccentricAnomaly_sub_le`,
  `Dynamics.keplerEccentricAnomaly_add_two_pi`,
  `Dynamics.keplerEccentricAnomaly_add_int_mul_two_pi`,
  `Dynamics.hasDerivAt_keplerEccentricAnomaly`, `Dynamics.deriv_keplerEccentricAnomaly`,
  `Dynamics.hasDerivAt_deriv_keplerEccentricAnomaly`,
  `Dynamics.deriv_deriv_keplerEccentricAnomaly`:
  strict monotonicity, $(1 - e)^{-1}$-Lipschitz continuity, oddness, uniform error bound
  $|E_e(M) - M| \le e$, $2\pi$-quasi-periodicity, and first and second derivatives of $E_e$.

## References

* Keziban Saloglu, Ehsan Taheri, *Classification and Feasibility Assessment of Infinitely Many
  Iso-Impulse Three-Dimensional Trajectories*, arXiv:2501.01583 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

/-! ### Kepler's mean-anomaly map and algebraic symmetries -/

/-- Kepler's mean-anomaly map $M_e(E) = E - e \sin E$ for eccentricity parameter $e \in \mathbb{R}$
and eccentric anomaly $E \in \mathbb{R}$. -/
noncomputable def keplerMeanAnomaly (e E : ℝ) : ℝ :=
  E - e * Real.sin E

lemma keplerMeanAnomaly_def (e E : ℝ) : keplerMeanAnomaly e E = E - e * Real.sin E := by
  rfl

@[simp, grind =]
lemma keplerMeanAnomaly_zero_right (e : ℝ) : keplerMeanAnomaly e 0 = 0 := by
  simp [keplerMeanAnomaly_def]

@[simp, grind =]
lemma keplerMeanAnomaly_zero_left (E : ℝ) : keplerMeanAnomaly 0 E = E := by
  simp [keplerMeanAnomaly_def]

@[simp, grind =]
lemma keplerMeanAnomaly_pi (e : ℝ) : keplerMeanAnomaly e Real.pi = Real.pi := by
  simp [keplerMeanAnomaly_def]

@[simp, grind =]
lemma keplerMeanAnomaly_neg (e E : ℝ) : keplerMeanAnomaly e (-E) = -keplerMeanAnomaly e E := by
  simp [keplerMeanAnomaly_def]
  ring

@[simp, grind =]
lemma keplerMeanAnomaly_add_two_pi (e E : ℝ) :
    keplerMeanAnomaly e (E + 2 * Real.pi) = keplerMeanAnomaly e E + 2 * Real.pi := by
  rw [keplerMeanAnomaly_def, Real.sin_add_two_pi, keplerMeanAnomaly_def]
  ring

@[simp, grind =]
lemma keplerMeanAnomaly_sub_two_pi (e E : ℝ) :
    keplerMeanAnomaly e (E - 2 * Real.pi) = keplerMeanAnomaly e E - 2 * Real.pi := by
  rw [keplerMeanAnomaly_def, Real.sin_sub_two_pi, keplerMeanAnomaly_def]
  ring

/-- Quasi-periodicity of Kepler's mean-anomaly map under integer multiples of $2\pi$:
$M_e(E + 2\pi k) = M_e(E) + 2\pi k$ for every $k \in \mathbb{Z}$. -/
@[grind =]
theorem keplerMeanAnomaly_add_int_mul_two_pi (e E : ℝ) (k : ℤ) :
    keplerMeanAnomaly e (E + k * (2 * Real.pi)) = keplerMeanAnomaly e E + k * (2 * Real.pi) := by
  rw [keplerMeanAnomaly_def, Real.sin_add_int_mul_two_pi, keplerMeanAnomaly_def]
  ring

/-! ### Derivative, radial factor bounds, and chord inequalities -/

/-- Kepler's mean-anomaly map $E \mapsto E - e \sin E$ has derivative $1 - e \cos E$ at every
$E \in \mathbb{R}$. -/
theorem hasDerivAt_keplerMeanAnomaly (e E : ℝ) :
    HasDerivAt (keplerMeanAnomaly e) (1 - e * Real.cos E) E := by
  have h : keplerMeanAnomaly e = fun y ↦ y - e * Real.sin y := rfl
  rw [h]
  exact (hasDerivAt_id' E).sub ((Real.hasDerivAt_sin E).const_mul e)

/-- Kepler's mean-anomaly map is differentiable at every $E \in \mathbb{R}$. -/
lemma differentiableAt_keplerMeanAnomaly (e E : ℝ) :
    DifferentiableAt ℝ (keplerMeanAnomaly e) E :=
  (hasDerivAt_keplerMeanAnomaly e E).differentiableAt

/-- Kepler's mean-anomaly map is everywhere differentiable on $\mathbb{R}$. -/
lemma differentiable_keplerMeanAnomaly (e : ℝ) :
    Differentiable ℝ (keplerMeanAnomaly e) :=
  fun E ↦ differentiableAt_keplerMeanAnomaly e E

/-- Kepler's mean-anomaly map is continuous on $\mathbb{R}$. -/
lemma continuous_keplerMeanAnomaly (e : ℝ) :
    Continuous (keplerMeanAnomaly e) :=
  (differentiable_keplerMeanAnomaly e).continuous

/-- The derivative of Kepler's mean-anomaly map is $\frac{d}{dE} M_e(E) = 1 - e \cos E$. -/
@[simp, grind =]
theorem deriv_keplerMeanAnomaly (e E : ℝ) :
    deriv (keplerMeanAnomaly e) E = 1 - e * Real.cos E :=
  (hasDerivAt_keplerMeanAnomaly e E).deriv

/-- Lower bound $1 - e \le 1 - e \cos E$ for every $e \ge 0$ and $E \in \mathbb{R}$. -/
theorem le_one_sub_mul_cos {e : ℝ} (he0 : 0 ≤ e) (E : ℝ) :
    1 - e ≤ 1 - e * Real.cos E := by
  have hcos : Real.cos E ≤ 1 := Real.cos_le_one E
  nlinarith

/-- Upper bound $1 - e \cos E \le 1 + e$ for every $e \ge 0$ and $E \in \mathbb{R}$. -/
theorem one_sub_mul_cos_le {e : ℝ} (he0 : 0 ≤ e) (E : ℝ) :
    1 - e * Real.cos E ≤ 1 + e := by
  have hcos : -1 ≤ Real.cos E := Real.neg_one_le_cos E
  nlinarith

/-- Strict positivity $0 < 1 - e \cos E$ for every $e \in [0, 1)$ and $E \in \mathbb{R}$. -/
theorem one_sub_mul_cos_pos {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    0 < 1 - e * Real.cos E :=
  lt_of_lt_of_le (sub_pos.mpr he1) (le_one_sub_mul_cos he0 E)

/-- Nonvanishing $1 - e \cos E \ne 0$ for every $e \in [0, 1)$ and $E \in \mathbb{R}$. -/
lemma one_sub_mul_cos_ne_zero {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    1 - e * Real.cos E ≠ 0 :=
  (one_sub_mul_cos_pos he0 he1 E).ne'

/-- Lower derivative bound $1 - e \le M_e'(E)$ for every $e \ge 0$ and $E \in \mathbb{R}$. -/
theorem le_deriv_keplerMeanAnomaly {e : ℝ} (he0 : 0 ≤ e) (E : ℝ) :
    1 - e ≤ deriv (keplerMeanAnomaly e) E := by
  rw [deriv_keplerMeanAnomaly]
  exact le_one_sub_mul_cos he0 E

/-- Upper derivative bound $M_e'(E) \le 1 + e$ for every $e \ge 0$ and $E \in \mathbb{R}$. -/
theorem deriv_keplerMeanAnomaly_le {e : ℝ} (he0 : 0 ≤ e) (E : ℝ) :
    deriv (keplerMeanAnomaly e) E ≤ 1 + e := by
  rw [deriv_keplerMeanAnomaly]
  exact one_sub_mul_cos_le he0 E

/-- Strict positivity $0 < M_e'(E)$ of the derivative of Kepler's mean-anomaly map for
$e \in [0, 1)$. -/
theorem deriv_keplerMeanAnomaly_pos {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    0 < deriv (keplerMeanAnomaly e) E := by
  rw [deriv_keplerMeanAnomaly]
  exact one_sub_mul_cos_pos he0 he1 E

/-- Uniform deviation bound $|M_e(E) - E| \le e$ for $e \ge 0$ and $E \in \mathbb{R}$. -/
theorem abs_keplerMeanAnomaly_sub_le {e : ℝ} (he0 : 0 ≤ e) (E : ℝ) :
    |keplerMeanAnomaly e E - E| ≤ e := by
  have hsub : keplerMeanAnomaly e E - E = -(e * Real.sin E) := by
    rw [keplerMeanAnomaly_def]
    ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg he0]
  exact mul_le_of_le_one_right he0 (Real.abs_sin_le_one E)

/-- Lower chord bound $(1 - e)(E_2 - E_1) \le M_e(E_2) - M_e(E_1)$ for $e \ge 0$ and
$E_1 \le E_2$. -/
theorem one_sub_mul_sub_le_keplerMeanAnomaly_sub {e : ℝ} (he0 : 0 ≤ e) {E₁ E₂ : ℝ}
    (hE : E₁ ≤ E₂) :
    (1 - e) * (E₂ - E₁) ≤ keplerMeanAnomaly e E₂ - keplerMeanAnomaly e E₁ := by
  have hsin : Real.sin E₂ - Real.sin E₁ ≤ E₂ - E₁ := by
    have habs := Real.abs_sin_sub_sin_le E₂ E₁
    rw [abs_of_nonneg (sub_nonneg.mpr hE)] at habs
    exact (le_abs_self _).trans habs
  rw [keplerMeanAnomaly_def, keplerMeanAnomaly_def]
  nlinarith

/-- Upper chord bound $M_e(E_2) - M_e(E_1) \le (1 + e)(E_2 - E_1)$ for $e \ge 0$ and
$E_1 \le E_2$. -/
theorem keplerMeanAnomaly_sub_le_one_add_mul_sub {e : ℝ} (he0 : 0 ≤ e) {E₁ E₂ : ℝ}
    (hE : E₁ ≤ E₂) :
    keplerMeanAnomaly e E₂ - keplerMeanAnomaly e E₁ ≤ (1 + e) * (E₂ - E₁) := by
  have hsin : -(E₂ - E₁) ≤ Real.sin E₂ - Real.sin E₁ := by
    have habs := Real.abs_sin_sub_sin_le E₂ E₁
    rw [abs_of_nonneg (sub_nonneg.mpr hE)] at habs
    exact neg_le_of_abs_le habs
  rw [keplerMeanAnomaly_def, keplerMeanAnomaly_def]
  nlinarith

/-! ### Global monotonicity, coercivity, bijectivity, and $e > 1$ non-injectivity -/

/-- For $e \in [0, 1)$, Kepler's mean-anomaly map $M_e$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_keplerMeanAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    StrictMono (keplerMeanAnomaly e) := by
  intro E₁ E₂ hlt
  have hpos : 0 < (1 - e) * (E₂ - E₁) := mul_pos (sub_pos.mpr he1) (sub_pos.mpr hlt)
  have hle := one_sub_mul_sub_le_keplerMeanAnomaly_sub he0 hlt.le
  linarith

private lemma abs_mul_sin_le (e E : ℝ) : |e * Real.sin E| ≤ |e| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg e) (Real.abs_sin_le_one E)

/-- For every eccentricity parameter $e \in \mathbb{R}$, Kepler's mean-anomaly map $M_e(E)$ tends
to $+\infty$ as $E \to +\infty$. -/
theorem tendsto_keplerMeanAnomaly_atTop (e : ℝ) :
    Filter.Tendsto (keplerMeanAnomaly e) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun E ↦ ?_) (Filter.tendsto_atTop_add_const_right _ (-|e|)
    Filter.tendsto_id)
  dsimp only [id]
  have h := le_abs_self (e * Real.sin E)
  have hb := abs_mul_sin_le e E
  rw [keplerMeanAnomaly_def]
  linarith

/-- For every eccentricity parameter $e \in \mathbb{R}$, Kepler's mean-anomaly map $M_e(E)$ tends
to $-\infty$ as $E \to -\infty$. -/
theorem tendsto_keplerMeanAnomaly_atBot (e : ℝ) :
    Filter.Tendsto (keplerMeanAnomaly e) Filter.atBot Filter.atBot := by
  refine Filter.tendsto_atBot_mono (fun E ↦ ?_) (Filter.tendsto_atBot_add_const_right _ |e|
    Filter.tendsto_id)
  dsimp only [id]
  have h := neg_le_abs (e * Real.sin E)
  have hb := abs_mul_sin_le e E
  rw [keplerMeanAnomaly_def]
  linarith

/-- For every eccentricity parameter $e \in \mathbb{R}$, Kepler's mean-anomaly map
$M_e : \mathbb{R} \to \mathbb{R}$ is surjective. -/
theorem surjective_keplerMeanAnomaly (e : ℝ) :
    Function.Surjective (keplerMeanAnomaly e) := by
  intro M
  have hab : M - |e| ≤ M + |e| := by linarith [abs_nonneg e]
  have hlow : keplerMeanAnomaly e (M - |e|) ≤ M := by
    have h := neg_le_abs (e * Real.sin (M - |e|))
    have hb := abs_mul_sin_le e (M - |e|)
    rw [keplerMeanAnomaly_def]
    linarith
  have hhigh : M ≤ keplerMeanAnomaly e (M + |e|) := by
    have h := le_abs_self (e * Real.sin (M + |e|))
    have hb := abs_mul_sin_le e (M + |e|)
    rw [keplerMeanAnomaly_def]
    linarith
  obtain ⟨E, _, hE⟩ := intermediate_value_Icc hab (continuous_keplerMeanAnomaly e).continuousOn
    ⟨hlow, hhigh⟩
  exact ⟨E, hE⟩

/-- For $e \in [0, 1)$, Kepler's mean-anomaly map $M_e : \mathbb{R} \to \mathbb{R}$ is a global
bijection. -/
theorem bijective_keplerMeanAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    Function.Bijective (keplerMeanAnomaly e) :=
  ⟨(strictMono_keplerMeanAnomaly he0 he1).injective, surjective_keplerMeanAnomaly e⟩

/-- Bundled order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ given by Kepler's mean-anomaly map
$M_e$ for $e \in [0, 1)$. -/
noncomputable def keplerMeanAnomalyOrderIso (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) : ℝ ≃o ℝ :=
  (strictMono_keplerMeanAnomaly he0 he1).orderIsoOfSurjective (keplerMeanAnomaly e)
    (surjective_keplerMeanAnomaly e)

@[simp, grind =]
lemma keplerMeanAnomalyOrderIso_apply (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    keplerMeanAnomalyOrderIso e he0 he1 E = keplerMeanAnomaly e E := by
  rfl

/-- Sharpness of the upper bound $e < 1$: for every $e > 1$, Kepler's mean-anomaly map
$M_e(E) = E - e \sin E$ fails to be injective on $\mathbb{R}$. -/
theorem not_injective_keplerMeanAnomaly_of_one_lt {e : ℝ} (he : 1 < e) :
    ¬ Function.Injective (keplerMeanAnomaly e) := by
  intro hinj
  have he0 : 0 < e := lt_trans zero_lt_one he
  let x₁ : ℝ := min 1 ((e - 1) / e)
  have hx₁_pos : 0 < x₁ := lt_min zero_lt_one (div_pos (sub_pos.mpr he) he0)
  have hx₁_le_one : x₁ ≤ 1 := min_le_left _ _
  have hx₁_le_div : x₁ ≤ (e - 1) / e := min_le_right _ _
  have hex₁ : e * x₁ ≤ e - 1 := by
    have := (le_div_iff₀ he0).mp hx₁_le_div
    linarith
  have hsin : x₁ - x₁ ^ 3 / 6 < Real.sin x₁ := Real.sin_gt_sub_cube hx₁_pos
  have hx₁_sq : e * x₁ ^ 2 ≤ e - 1 := by
    calc
      e * x₁ ^ 2 = (e * x₁) * x₁ := by ring
      _ ≤ (e - 1) * 1 := mul_le_mul hex₁ hx₁_le_one hx₁_pos.le (sub_pos.mpr he).le
      _ = e - 1 := mul_one _
  have hM_neg : keplerMeanAnomaly e x₁ < 0 := by
    rw [keplerMeanAnomaly_def]
    have hmul : e * (x₁ - x₁ ^ 3 / 6) < e * Real.sin x₁ := mul_lt_mul_of_pos_left hsin he0
    have hpoly : x₁ - e * (x₁ - x₁ ^ 3 / 6) = x₁ * (-(e - 1) + e * x₁ ^ 2 / 6) := by ring
    have hfac : -(e - 1) + e * x₁ ^ 2 / 6 < 0 := by linarith
    have hprod : x₁ * (-(e - 1) + e * x₁ ^ 2 / 6) < 0 := mul_neg_of_pos_of_neg hx₁_pos hfac
    linarith
  have hx₁_le_pi : x₁ ≤ Real.pi := hx₁_le_one.trans (by linarith [Real.two_le_pi])
  have h0_mem : (0 : ℝ) ∈ Set.Icc (keplerMeanAnomaly e x₁) (keplerMeanAnomaly e Real.pi) := by
    rw [keplerMeanAnomaly_pi]
    exact ⟨hM_neg.le, Real.pi_pos.le⟩
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc hx₁_le_pi
    (continuous_keplerMeanAnomaly e).continuousOn h0_mem
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hx₂_mem.1
  have hx₂_zero : x₂ = 0 := hinj (by rw [hx₂_eq, keplerMeanAnomaly_zero_right])
  exact hx₂_pos.ne' hx₂_zero

/-! ### Smooth eccentric-anomaly inverse $E_e$ for $e \in [0, 1)$ -/

/-- Kepler's eccentric-anomaly inverse $E_e : \mathbb{R} \to \mathbb{R}$ solving
$E_e(M) - e \sin E_e(M) = M$ for $e \in [0, 1)$ (totalized to the identity $M$ outside
$[0, 1)$). -/
noncomputable def keplerEccentricAnomaly (e M : ℝ) : ℝ :=
  if h : 0 ≤ e ∧ e < 1 then (keplerMeanAnomalyOrderIso e h.1 h.2).symm M else M

lemma keplerEccentricAnomaly_def (e M : ℝ) :
    keplerEccentricAnomaly e M =
      if h : 0 ≤ e ∧ e < 1 then (keplerMeanAnomalyOrderIso e h.1 h.2).symm M else M := by
  rfl

lemma keplerEccentricAnomaly_eq_symm {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    keplerEccentricAnomaly e M = (keplerMeanAnomalyOrderIso e he0 he1).symm M := by
  simp only [keplerEccentricAnomaly_def, he0, he1, and_self, ↓reduceDIte]

@[simp, grind =]
lemma keplerMeanAnomalyOrderIso_symm_apply (e : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    (keplerMeanAnomalyOrderIso e he0 he1).symm M = keplerEccentricAnomaly e M :=
  (keplerEccentricAnomaly_eq_symm he0 he1 M).symm

/-- Right-inverse identity $M_e(E_e(M)) = M$ for $e \in [0, 1)$ and $M \in \mathbb{R}$. -/
@[simp, grind =]
theorem keplerMeanAnomaly_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    keplerMeanAnomaly e (keplerEccentricAnomaly e M) = M := by
  rw [keplerEccentricAnomaly_eq_symm he0 he1]
  exact (keplerMeanAnomalyOrderIso e he0 he1).apply_symm_apply M

/-- Left-inverse identity $E_e(M_e(E)) = E$ for $e \in [0, 1)$ and $E \in \mathbb{R}$. -/
@[simp, grind =]
theorem keplerEccentricAnomaly_keplerMeanAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (E : ℝ) :
    keplerEccentricAnomaly e (keplerMeanAnomaly e E) = E := by
  rw [keplerEccentricAnomaly_eq_symm he0 he1]
  exact (keplerMeanAnomalyOrderIso e he0 he1).symm_apply_apply E

/-- Characterization of Kepler's eccentric-anomaly inverse: for $e \in [0, 1)$,
$E_e(M) = E \iff M_e(E) = M$. -/
theorem keplerEccentricAnomaly_eq_iff {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) {M E : ℝ} :
    keplerEccentricAnomaly e M = E ↔ keplerMeanAnomaly e E = M := by
  constructor
  · rintro rfl
    exact keplerMeanAnomaly_keplerEccentricAnomaly he0 he1 M
  · rintro rfl
    exact keplerEccentricAnomaly_keplerMeanAnomaly he0 he1 E

@[simp, grind =]
lemma keplerEccentricAnomaly_zero_left (M : ℝ) : keplerEccentricAnomaly 0 M = M := by
  have h := keplerEccentricAnomaly_keplerMeanAnomaly (le_refl (0 : ℝ)) zero_lt_one M
  simpa using h

@[simp, grind =]
lemma keplerEccentricAnomaly_zero_right (e : ℝ) : keplerEccentricAnomaly e 0 = 0 := by
  by_cases h : 0 ≤ e ∧ e < 1
  · simpa using keplerEccentricAnomaly_keplerMeanAnomaly h.1 h.2 0
  · simp [keplerEccentricAnomaly_def, h]

@[simp, grind =]
lemma keplerEccentricAnomaly_pi (e : ℝ) : keplerEccentricAnomaly e Real.pi = Real.pi := by
  by_cases h : 0 ≤ e ∧ e < 1
  · simpa using keplerEccentricAnomaly_keplerMeanAnomaly h.1 h.2 Real.pi
  · simp [keplerEccentricAnomaly_def, h]

/-- For $e \in [0, 1)$, Kepler's eccentric-anomaly inverse $E_e : \mathbb{R} \to \mathbb{R}$ is
strictly increasing. -/
theorem strictMono_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    StrictMono (keplerEccentricAnomaly e) := by
  intro M₁ M₂ hlt
  rw [keplerEccentricAnomaly_eq_symm he0 he1, keplerEccentricAnomaly_eq_symm he0 he1]
  exact (keplerMeanAnomalyOrderIso e he0 he1).symm.strictMono hlt

/-- For $e \in [0, 1)$, Kepler's eccentric-anomaly inverse $E_e : \mathbb{R} \to \mathbb{R}$ is
bijective. -/
theorem bijective_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    Function.Bijective (keplerEccentricAnomaly e) := by
  have hfun : keplerEccentricAnomaly e = (keplerMeanAnomalyOrderIso e he0 he1).symm :=
    funext (keplerEccentricAnomaly_eq_symm he0 he1)
  rw [hfun]
  exact (keplerMeanAnomalyOrderIso e he0 he1).symm.bijective

/-- Quantitative Lipschitz bound $|E_e(M_2) - E_e(M_1)| \le |M_2 - M_1| / (1 - e)$ for
$e \in [0, 1)$ and $M_1, M_2 \in \mathbb{R}$. -/
theorem abs_keplerEccentricAnomaly_sub_le_div {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M₁ M₂ : ℝ) :
    |keplerEccentricAnomaly e M₂ - keplerEccentricAnomaly e M₁| ≤ |M₂ - M₁| / (1 - e) := by
  set E₁ := keplerEccentricAnomaly e M₁
  set E₂ := keplerEccentricAnomaly e M₂
  rw [le_div_iff₀ (sub_pos.mpr he1), mul_comm]
  rcases le_total E₁ E₂ with hE | hE
  · rw [abs_of_nonneg (sub_nonneg.mpr hE)]
    calc
      (1 - e) * (E₂ - E₁) ≤ keplerMeanAnomaly e E₂ - keplerMeanAnomaly e E₁ :=
        one_sub_mul_sub_le_keplerMeanAnomaly_sub he0 hE
      _ = M₂ - M₁ := by
        simp [E₁, E₂, keplerMeanAnomaly_keplerEccentricAnomaly he0 he1]
      _ ≤ |M₂ - M₁| := le_abs_self _
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hE), abs_sub_comm M₂ M₁]
    calc
      (1 - e) * (E₁ - E₂) ≤ keplerMeanAnomaly e E₁ - keplerMeanAnomaly e E₂ :=
        one_sub_mul_sub_le_keplerMeanAnomaly_sub he0 hE
      _ = M₁ - M₂ := by
        simp [E₁, E₂, keplerMeanAnomaly_keplerEccentricAnomaly he0 he1]
      _ ≤ |M₁ - M₂| := le_abs_self _

/-- For $e \in [0, 1)$, Kepler's eccentric-anomaly inverse $E_e$ is Lipschitz continuous on
$\mathbb{R}$ with Lipschitz constant $(1 - e)^{-1}$. -/
theorem lipschitzWith_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    LipschitzWith (Real.toNNReal ((1 - e)⁻¹)) (keplerEccentricAnomaly e) := by
  refine LipschitzWith.of_dist_le' fun M₁ M₂ ↦ ?_
  simpa only [Real.dist_eq, div_eq_inv_mul] using
    abs_keplerEccentricAnomaly_sub_le_div he0 he1 M₂ M₁

/-- For $e \in [0, 1)$, Kepler's eccentric-anomaly inverse $E_e : \mathbb{R} \to \mathbb{R}$ is
continuous. -/
theorem continuous_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    Continuous (keplerEccentricAnomaly e) :=
  (lipschitzWith_keplerEccentricAnomaly he0 he1).continuous

/-- Oddness $E_e(-M) = -E_e(M)$ of Kepler's eccentric-anomaly inverse for $e \in [0, 1)$. -/
@[grind =]
theorem keplerEccentricAnomaly_neg {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    keplerEccentricAnomaly e (-M) = -keplerEccentricAnomaly e M := by
  apply (strictMono_keplerMeanAnomaly he0 he1).injective
  rw [keplerMeanAnomaly_keplerEccentricAnomaly he0 he1, keplerMeanAnomaly_neg,
    keplerMeanAnomaly_keplerEccentricAnomaly he0 he1]

/-- Uniform error bound $|E_e(M) - M| \le e$ for $e \in [0, 1)$ and $M \in \mathbb{R}$. -/
theorem abs_keplerEccentricAnomaly_sub_le {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    |keplerEccentricAnomaly e M - M| ≤ e := by
  have hM : M = keplerMeanAnomaly e (keplerEccentricAnomaly e M) :=
    (keplerMeanAnomaly_keplerEccentricAnomaly he0 he1 M).symm
  nth_rw 2 [hM]
  rw [abs_sub_comm]
  exact abs_keplerMeanAnomaly_sub_le he0 (keplerEccentricAnomaly e M)

/-- Single-period $2\pi$-quasi-periodicity $E_e(M + 2\pi) = E_e(M) + 2\pi$ of Kepler's
eccentric-anomaly inverse for $e \in [0, 1)$. -/
@[grind =]
theorem keplerEccentricAnomaly_add_two_pi {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    keplerEccentricAnomaly e (M + 2 * Real.pi) = keplerEccentricAnomaly e M + 2 * Real.pi := by
  apply (strictMono_keplerMeanAnomaly he0 he1).injective
  rw [keplerMeanAnomaly_keplerEccentricAnomaly he0 he1, keplerMeanAnomaly_add_two_pi,
    keplerMeanAnomaly_keplerEccentricAnomaly he0 he1]

/-- Single-period negative shift $E_e(M - 2\pi) = E_e(M) - 2\pi$ of Kepler's eccentric-anomaly
inverse for $e \in [0, 1)$. -/
@[grind =]
theorem keplerEccentricAnomaly_sub_two_pi {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    keplerEccentricAnomaly e (M - 2 * Real.pi) = keplerEccentricAnomaly e M - 2 * Real.pi := by
  apply (strictMono_keplerMeanAnomaly he0 he1).injective
  rw [keplerMeanAnomaly_keplerEccentricAnomaly he0 he1, keplerMeanAnomaly_sub_two_pi,
    keplerMeanAnomaly_keplerEccentricAnomaly he0 he1]

/-- Quasi-periodicity $E_e(M + 2\pi k) = E_e(M) + 2\pi k$ of Kepler's eccentric-anomaly inverse
under integer multiples of $2\pi$ for $e \in [0, 1)$ and $k \in \mathbb{Z}$. -/
@[grind =]
theorem keplerEccentricAnomaly_add_int_mul_two_pi {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ)
    (k : ℤ) :
    keplerEccentricAnomaly e (M + k * (2 * Real.pi)) =
      keplerEccentricAnomaly e M + k * (2 * Real.pi) := by
  apply (strictMono_keplerMeanAnomaly he0 he1).injective
  rw [keplerMeanAnomaly_keplerEccentricAnomaly he0 he1, keplerMeanAnomaly_add_int_mul_two_pi,
    keplerMeanAnomaly_keplerEccentricAnomaly he0 he1]

/-! ### First and second derivatives of $E_e$ -/

/-- First derivative of Kepler's eccentric-anomaly inverse for $e \in [0, 1)$:
$E_e'(M) = \frac{1}{1 - e \cos E_e(M)}$. -/
theorem hasDerivAt_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    HasDerivAt (keplerEccentricAnomaly e)
      (1 / (1 - e * Real.cos (keplerEccentricAnomaly e M))) M := by
  rw [one_div]
  exact (hasDerivAt_keplerMeanAnomaly e (keplerEccentricAnomaly e M)).of_local_left_inverse
    (continuous_keplerEccentricAnomaly he0 he1).continuousAt
    (one_sub_mul_cos_ne_zero he0 he1 (keplerEccentricAnomaly e M))
    (Filter.Eventually.of_forall (keplerMeanAnomaly_keplerEccentricAnomaly he0 he1))

/-- For $e \in [0, 1)$, Kepler's eccentric-anomaly inverse $E_e$ is differentiable at every
$M \in \mathbb{R}$. -/
lemma differentiableAt_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    DifferentiableAt ℝ (keplerEccentricAnomaly e) M :=
  (hasDerivAt_keplerEccentricAnomaly he0 he1 M).differentiableAt

/-- For $e \in [0, 1)$, Kepler's eccentric-anomaly inverse $E_e$ is everywhere differentiable on
$\mathbb{R}$. -/
lemma differentiable_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    Differentiable ℝ (keplerEccentricAnomaly e) :=
  fun M ↦ differentiableAt_keplerEccentricAnomaly he0 he1 M

/-- Formula for `deriv (keplerEccentricAnomaly e) M` for $e \in [0, 1)$:
$E_e'(M) = \frac{1}{1 - e \cos E_e(M)}$. -/
theorem deriv_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    deriv (keplerEccentricAnomaly e) M =
      1 / (1 - e * Real.cos (keplerEccentricAnomaly e M)) :=
  (hasDerivAt_keplerEccentricAnomaly he0 he1 M).deriv

/-- Second derivative of Kepler's eccentric-anomaly inverse for $e \in [0, 1)$:
$E_e''(M) = -\frac{e \sin E_e(M)}{(1 - e \cos E_e(M))^3}$. -/
theorem hasDerivAt_deriv_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    HasDerivAt (deriv (keplerEccentricAnomaly e))
      (-(e * Real.sin (keplerEccentricAnomaly e M)) /
        (1 - e * Real.cos (keplerEccentricAnomaly e M)) ^ 3) M := by
  let E := keplerEccentricAnomaly e M
  let d := 1 - e * Real.cos E
  have hd : d ≠ 0 := one_sub_mul_cos_ne_zero he0 he1 E
  have hfun : deriv (keplerEccentricAnomaly e) =
      fun x ↦ (1 - e * Real.cos (keplerEccentricAnomaly e x))⁻¹ := by
    funext x
    rw [deriv_keplerEccentricAnomaly he0 he1 x, one_div]
  rw [hfun]
  have hE : HasDerivAt (keplerEccentricAnomaly e) (1 / d) M :=
    hasDerivAt_keplerEccentricAnomaly he0 he1 M
  have hden : HasDerivAt (fun x ↦ 1 - e * Real.cos (keplerEccentricAnomaly e x))
      (0 - e * (-Real.sin E * (1 / d))) M :=
    (hasDerivAt_const M (1 : ℝ)).sub (hE.cos.const_mul e)
  refine (hden.inv hd).congr_deriv ?_
  change -(0 - e * (-Real.sin E * (1 / d))) / d ^ 2 = -(e * Real.sin E) / d ^ 3
  field_simp [hd]
  ring

/-- Formula for the iterated derivative `deriv (deriv (keplerEccentricAnomaly e)) M` for
$e \in [0, 1)$. -/
theorem deriv_deriv_keplerEccentricAnomaly {e : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) (M : ℝ) :
    deriv (deriv (keplerEccentricAnomaly e)) M =
      -(e * Real.sin (keplerEccentricAnomaly e M)) /
        (1 - e * Real.cos (keplerEccentricAnomaly e M)) ^ 3 :=
  (hasDerivAt_deriv_keplerEccentricAnomaly he0 he1 M).deriv

end Dynamics
