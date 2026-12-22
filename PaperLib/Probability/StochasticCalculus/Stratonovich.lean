module

public import PaperLib.Probability.BrownianMotion.Integrated
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian

import TauCeti.Algebra.BigOperators.Fin

/-!
# $\theta$-Point and Stratonovich Stochastic Integrals

This module develops the $\theta$-point modified Riemann–Stieltjes / stochastic-integral sums
$$\sum_{i=0}^{n-1} \bigl((1 - \theta) g(\tau_i) + \theta g(\tau_{i+1})\bigr)
  (X(\tau_{i+1}) - X(\tau_i)),$$
bridging left-endpoint Itô sums ($\theta = 0$), midpoint Stratonovich sums ($\theta = 1/2$), and
right-endpoint sums ($\theta = 1$) directly on PaperLib's concrete `leftItoSum`, `covariationSum`,
`HasPathwiseQuadVarAlong`, `IsPreBrownianReal`, `IsBrownianReal`, and `integratedBrownian`
carriers:

1. **Deterministic $\theta$-point, right-endpoint, and Stratonovich sum algebra (`thetaItoSum`,
   `rightItoSum`, `stratonovichSum`)**:
   exact decomposition `thetaItoSum θ g X τ = leftItoSum g X τ + θ * covariationSum g X τ`,
   quadratic self-sum identity
   `thetaItoSum θ X X τ = (X (τ_n)² - X (τ_0)²) / 2 + (θ - 1 / 2) * covariationSum X X τ`, and
   exact quadratic telescoping `stratonovichSum X X τ = (X (τ_n)² - X (τ_0)²) / 2`.
2. **General $\theta$-point convergence in probability (`tendstoInMeasure_thetaItoSum`,
   `tendstoInMeasure_rightItoSum`, `tendstoInMeasure_stratonovichSum`)**:
   whenever left Riemann–Itô sums converge in probability to `I` and discrete covariation sums
   converge in probability to `Q`, the $\theta$-point sums converge in probability to
   `I + θ • Q`.
3. **Brownian self-integral in $L^2(P)$ and in probability
   (`IsPreBrownianReal.tendsto_integral_sq_thetaItoSum_self_sub`,
   `IsPreBrownianReal.tendstoInMeasure_thetaItoSum_self`,
   `IsPreBrownianReal.tendstoInMeasure_rightItoSum_self`,
   `IsPreBrownianReal.tendstoInMeasure_stratonovichSum_self`)**:
   exact mean-square and in-probability convergence of `thetaItoSum θ B B` to
   `B T ^ 2 / 2 + (θ - 1 / 2) * T`, separating Itô (`-T / 2`), Stratonovich (`0`), and
   right-endpoint (`+T / 2`) corrections.
4. **Pathwise and Brownian $C^2$ $\theta$-Itô and Stratonovich chain rules
   (`HasPathwiseQuadVarAlong.tendsto_covariationSum_deriv_comp`,
   `HasPathwiseQuadVarAlong.tendsto_thetaItoSum_comp`,
   `HasPathwiseQuadVarAlong.tendsto_stratonovichSum_comp`,
   `IsBrownianReal.tendstoInMeasure_thetaItoSum_comp`,
   `IsBrownianReal.tendstoInMeasure_stratonovichSum_comp`)**:
   proves that for $f \in C^2(\mathbb{R})$, the $\theta$-point Riemann sums of $f'(W_s) dW_s$
   converge in probability to $f(W_T) - f(W_0) + (\theta - 1/2) \int_0^T f''(W_s)\,ds$, which
   reduces at $\theta = 1/2$ to the classical Newton–Leibniz chain rule $f(W_T) - f(W_0)$.
5. **Bounded-variation $\theta$-invariance
   (`tendsto_covariationSum_of_boundedVariationOn_left_continuousOn_right`,
   `tendstoInMeasure_thetaItoSum_of_boundedVariationOn`,
   `IsBrownianReal.ae_tendsto_thetaItoSum_id`,
   `IsBrownianReal.tendstoInMeasure_thetaItoSum_id`)**:
   when the integrand $X$ has almost-surely finite variation on $[0, T]$ and the integrator $Y$ is
   almost-surely continuous, the discrete cross-covariation vanishes almost surely and in
   probability, so every $\theta$-point sum shares the same limit in probability as the Itô sum.
   As a concrete Brownian application, `thetaItoSum θ (fun s ↦ (s : ℝ)) W` converges almost surely
   and in probability to `T * W T - integratedBrownian W T` for every `θ : ℝ`.
6. **Domain-authentic Wiener-space witness (`exists_gluedWiener_stratonovich_witness`)**:
   instantiates the $\theta$-dependent Brownian self-integral separation, the Stratonovich chain
   rule for $f(x) = x^3$, and bounded-variation $\theta$-invariance for $g(s) = s$ on
   `stdWienerInfinitePi` for `gluedWienerProcess`.

## Main declarations

* `ProbabilityTheory.thetaItoSum`, `ProbabilityTheory.thetaItoSum_def`,
  `ProbabilityTheory.thetaItoSum_eq_leftItoSum_add_mul_covariationSum`,
  `ProbabilityTheory.thetaItoSum_self`.
* `ProbabilityTheory.rightItoSum`, `ProbabilityTheory.stratonovichSum`,
  `ProbabilityTheory.stratonovichSum_self`.
* `ProbabilityTheory.tendstoInMeasure_thetaItoSum`,
  `ProbabilityTheory.tendstoInMeasure_rightItoSum`,
  `ProbabilityTheory.tendstoInMeasure_stratonovichSum`.
* `ProbabilityTheory.IsPreBrownianReal.tendsto_integral_sq_thetaItoSum_self_sub`,
  `ProbabilityTheory.IsPreBrownianReal.integral_sq_thetaItoSum_self_uniformGrid`,
  `ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_thetaItoSum_self_Icc`,
  `ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_thetaItoSum_self`,
  `ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_rightItoSum_self`,
  `ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_stratonovichSum_self`.
* `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_covariationSum_deriv_comp`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_thetaItoSum_comp`,
  `ProbabilityTheory.HasPathwiseQuadVarAlong.tendsto_stratonovichSum_comp`,
  `ProbabilityTheory.IsBrownianReal.tendstoInMeasure_thetaItoSum_comp`,
  `ProbabilityTheory.IsBrownianReal.tendstoInMeasure_stratonovichSum_comp`.
* `ProbabilityTheory.tendsto_covariationSum_of_boundedVariationOn_left_continuousOn_right`,
  `ProbabilityTheory.tendsto_covariationSum_of_continuousOn_left_boundedVariationOn_right`,
  `ProbabilityTheory.ae_tendsto_covariationSum_zero_of_boundedVariationOn`,
  `ProbabilityTheory.tendstoInMeasure_covariationSum_zero_of_boundedVariationOn`,
  `ProbabilityTheory.tendstoInMeasure_thetaItoSum_of_boundedVariationOn`,
  `ProbabilityTheory.IsBrownianReal.ae_tendsto_thetaItoSum_id`,
  `ProbabilityTheory.IsBrownianReal.tendstoInMeasure_thetaItoSum_id`.
* `ProbabilityTheory.exists_gluedWiener_stratonovich_witness`.

## References

* Zander W. Blasingame, Chen Liu, *AdjointDEIS: Efficient Gradients for Diffusion Models*,
  arXiv:2405.15020 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Finset
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### $\theta$-point, right-endpoint, and Stratonovich partition sums -/

section ThetaSums

variable {ι : Type*} {n : ℕ}

/-- The $\theta$-point modified Riemann–Stieltjes sum of integrand `g` against `X` along a finite
grid `τ : Fin (n + 1) → ι`, evaluating the integrand at the convex combination
`(1 - θ) * g (τ i) + θ * g (τ (i + 1))`. -/
def thetaItoSum (θ : ℝ) (g X : ι → ℝ) (τ : Fin (n + 1) → ι) : ℝ :=
  ∑ i : Fin n, ((1 - θ) * g (τ i.castSucc) + θ * g (τ i.succ)) *
    (X (τ i.succ) - X (τ i.castSucc))

/-- Definitional expansion of `thetaItoSum θ g X τ`. -/
theorem thetaItoSum_def (θ : ℝ) (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    thetaItoSum θ g X τ =
      ∑ i : Fin n, ((1 - θ) * g (τ i.castSucc) + θ * g (τ i.succ)) *
        (X (τ i.succ) - X (τ i.castSucc)) := by rfl

/-- On a degenerate one-point grid `τ : Fin 1 → ι`, `thetaItoSum θ g X τ` equals `0`. -/
@[simp, grind =]
theorem thetaItoSum_zero_grid (θ : ℝ) (g X : ι → ℝ) (τ : Fin 1 → ι) :
    thetaItoSum θ g X τ = 0 := by
  simp [thetaItoSum_def]

/-- At `θ = 0`, `thetaItoSum` reduces to the left-endpoint Itô sum `leftItoSum`. -/
@[simp, grind =]
theorem thetaItoSum_zero (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    thetaItoSum 0 g X τ = leftItoSum g X τ := by
  rw [thetaItoSum_def, leftItoSum_def]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- `thetaItoSum` is additive in its integrand argument. -/
@[simp]
theorem thetaItoSum_add_left (θ : ℝ) (g₁ g₂ X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    thetaItoSum θ (g₁ + g₂) X τ = thetaItoSum θ g₁ X τ + thetaItoSum θ g₂ X τ := by
  rw [thetaItoSum_def, thetaItoSum_def, thetaItoSum_def, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- `thetaItoSum` is homogeneous under scalar multiplication in its integrand argument. -/
@[simp]
theorem thetaItoSum_smul_left (θ c : ℝ) (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    thetaItoSum θ (c • g) X τ = c * thetaItoSum θ g X τ := by
  rw [thetaItoSum_def, thetaItoSum_def, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `thetaItoSum` distributes over subtraction in its integrand argument. -/
@[simp]
theorem thetaItoSum_sub_left (θ : ℝ) (g₁ g₂ X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    thetaItoSum θ (g₁ - g₂) X τ = thetaItoSum θ g₁ X τ - thetaItoSum θ g₂ X τ := by
  rw [thetaItoSum_def, thetaItoSum_def, thetaItoSum_def, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring

/-- **Fundamental algebraic decomposition**: every $\theta$-point sum equals the left-endpoint Itô
sum plus `θ` times the discrete cross-covariation sum. -/
theorem thetaItoSum_eq_leftItoSum_add_mul_covariationSum (θ : ℝ) (g X : ι → ℝ)
    (τ : Fin (n + 1) → ι) :
    thetaItoSum θ g X τ = leftItoSum g X τ + θ * covariationSum g X τ := by
  rw [thetaItoSum_def, leftItoSum_def, covariationSum_def, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Exact quadratic self-sum identity for `thetaItoSum`:
`thetaItoSum θ X X τ = (X (τ_n)² - X (τ_0)²) / 2 + (θ - 1 / 2) * covariationSum X X τ`. -/
theorem thetaItoSum_self (θ : ℝ) (X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    thetaItoSum θ X X τ =
      (X (τ (Fin.last n)) ^ 2 - X (τ 0) ^ 2) / 2 + (θ - 1 / 2) * covariationSum X X τ := by
  rw [thetaItoSum_eq_leftItoSum_add_mul_covariationSum, leftItoSum_self]
  ring

/-- Right-endpoint Riemann–Stieltjes sum (`θ = 1`) of `g` against `X` along `τ`. -/
def rightItoSum (g X : ι → ℝ) (τ : Fin (n + 1) → ι) : ℝ :=
  ∑ i : Fin n, g (τ i.succ) * (X (τ i.succ) - X (τ i.castSucc))

/-- Definitional expansion of `rightItoSum g X τ`. -/
theorem rightItoSum_def (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    rightItoSum g X τ = ∑ i : Fin n, g (τ i.succ) * (X (τ i.succ) - X (τ i.castSucc)) := by rfl

/-- On a degenerate one-point grid `τ : Fin 1 → ι`, `rightItoSum g X τ` equals `0`. -/
@[simp, grind =]
theorem rightItoSum_zero (g X : ι → ℝ) (τ : Fin 1 → ι) :
    rightItoSum g X τ = 0 := by
  simp [rightItoSum_def]

/-- `rightItoSum` coincides with `thetaItoSum 1`. -/
@[simp, grind =]
theorem rightItoSum_eq_thetaItoSum_one (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    rightItoSum g X τ = thetaItoSum 1 g X τ := by
  rw [rightItoSum_def, thetaItoSum_def]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Decomposition of `rightItoSum` into `leftItoSum` plus `covariationSum`. -/
theorem rightItoSum_eq_leftItoSum_add_covariationSum (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    rightItoSum g X τ = leftItoSum g X τ + covariationSum g X τ := by
  rw [rightItoSum_eq_thetaItoSum_one, thetaItoSum_eq_leftItoSum_add_mul_covariationSum, one_mul]

/-- The **Stratonovich** (midpoint, `θ = 1 / 2`) Riemann–Stieltjes sum of `g` against `X` along
`τ`. -/
noncomputable def stratonovichSum (g X : ι → ℝ) (τ : Fin (n + 1) → ι) : ℝ :=
  thetaItoSum (1 / 2) g X τ

/-- Definitional expansion of `stratonovichSum` as `thetaItoSum (1 / 2)`. -/
theorem stratonovichSum_def (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    stratonovichSum g X τ = thetaItoSum (1 / 2) g X τ := by rfl

/-- Midpoint sum expansion of `stratonovichSum`. -/
theorem stratonovichSum_eq_midpoint (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    stratonovichSum g X τ =
      ∑ i : Fin n, ((g (τ i.castSucc) + g (τ i.succ)) / 2) *
        (X (τ i.succ) - X (τ i.castSucc)) := by
  rw [stratonovichSum_def, thetaItoSum_def]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- On a degenerate one-point grid `τ : Fin 1 → ι`, `stratonovichSum g X τ` equals `0`. -/
@[simp, grind =]
theorem stratonovichSum_zero (g X : ι → ℝ) (τ : Fin 1 → ι) :
    stratonovichSum g X τ = 0 := by
  simp [stratonovichSum_def]

/-- Decomposition of `stratonovichSum` into `leftItoSum` plus half of `covariationSum`. -/
theorem stratonovichSum_eq_leftItoSum_add_half_covariationSum (g X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    stratonovichSum g X τ = leftItoSum g X τ + (1 / 2) * covariationSum g X τ :=
  thetaItoSum_eq_leftItoSum_add_mul_covariationSum (1 / 2) g X τ

/-- Exact quadratic telescoping of the Stratonovich self-sum:
`stratonovichSum X X τ = (X (τ_n)² - X (τ_0)²) / 2`, with zero quadratic-variation correction. -/
@[simp, grind =]
theorem stratonovichSum_self (X : ι → ℝ) (τ : Fin (n + 1) → ι) :
    stratonovichSum X X τ = (X (τ (Fin.last n)) ^ 2 - X (τ 0) ^ 2) / 2 := by
  rw [stratonovichSum_def, thetaItoSum_self]
  ring

end ThetaSums

/-! ### General $\theta$-point limit in probability -/

section ConvergenceInProbability

private lemma tendstoInMeasure_add_const_mul {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter κ} {f q : κ → Ω → ℝ} {I Q : Ω → ℝ} (θ : ℝ)
    (hf : TendstoInMeasure P f l I) (hq : TendstoInMeasure P q l Q) :
    TendstoInMeasure P (fun k ω ↦ f k ω + θ * q k ω) l (fun ω ↦ I ω + θ * Q ω) := by
  by_cases hθ : θ = 0
  · subst hθ
    simpa only [zero_mul, add_zero] using hf
  · rw [tendstoInMeasure_iff_norm] at hf hq ⊢
    intro ε hε
    have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
    have h1 := hf (ε / 2) (half_pos hε)
    have h2 := hq (ε / (2 * |θ|)) (div_pos hε (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h1.add h2) (fun _ ↦ zero_le) fun k ↦ ?_
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri : |(f k ω + θ * q k ω) - (I ω + θ * Q ω)| ≤
        |f k ω - I ω| + |θ| * |q k ω - Q ω| := by
      have hrew : (f k ω + θ * q k ω) - (I ω + θ * Q ω) =
          (f k ω - I ω) + θ * (q k ω - Q ω) := by ring
      rw [hrew, ← abs_mul]
      exact abs_add_le _ _
    have hmul : |θ| * |q k ω - Q ω| < ε / 2 := by
      have h2' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * |θ|)).mp hnot.2
      linarith
    linarith

/-- **General $\theta$-point convergence in probability**: if the left-endpoint Itô sums
`leftItoSum (g · ω) (X · ω) (grid k)` converge in `P`-measure to `I` and the discrete covariation
sums `covariationSum (g · ω) (X · ω) (grid k)` converge in `P`-measure to `Q`, then the
$\theta$-point sums `thetaItoSum θ (g · ω) (X · ω) (grid k)` converge in `P`-measure to
`fun ω ↦ I ω + θ * Q ω`. -/
theorem tendstoInMeasure_thetaItoSum {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter κ} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ι}
    {g X : ι → Ω → ℝ} {I Q : Ω → ℝ} (θ : ℝ)
    (hIto : TendstoInMeasure P (fun k ω ↦ leftItoSum (g · ω) (X · ω) (grid k)) l I)
    (hCov : TendstoInMeasure P (fun k ω ↦ covariationSum (g · ω) (X · ω) (grid k)) l Q) :
    TendstoInMeasure P (fun k ω ↦ thetaItoSum θ (g · ω) (X · ω) (grid k)) l
      (fun ω ↦ I ω + θ * Q ω) := by
  simpa only [thetaItoSum_eq_leftItoSum_add_mul_covariationSum] using
    tendstoInMeasure_add_const_mul θ hIto hCov

/-- Right-endpoint (`θ = 1`) specialization of `tendstoInMeasure_thetaItoSum`. -/
theorem tendstoInMeasure_rightItoSum {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter κ} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ι}
    {g X : ι → Ω → ℝ} {I Q : Ω → ℝ}
    (hIto : TendstoInMeasure P (fun k ω ↦ leftItoSum (g · ω) (X · ω) (grid k)) l I)
    (hCov : TendstoInMeasure P (fun k ω ↦ covariationSum (g · ω) (X · ω) (grid k)) l Q) :
    TendstoInMeasure P (fun k ω ↦ rightItoSum (g · ω) (X · ω) (grid k)) l
      (fun ω ↦ I ω + Q ω) := by
  simpa only [rightItoSum_eq_thetaItoSum_one, one_mul] using
    tendstoInMeasure_thetaItoSum 1 hIto hCov

/-- Stratonovich (`θ = 1 / 2`) specialization of `tendstoInMeasure_thetaItoSum`. -/
theorem tendstoInMeasure_stratonovichSum {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter κ} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ι}
    {g X : ι → Ω → ℝ} {I Q : Ω → ℝ}
    (hIto : TendstoInMeasure P (fun k ω ↦ leftItoSum (g · ω) (X · ω) (grid k)) l I)
    (hCov : TendstoInMeasure P (fun k ω ↦ covariationSum (g · ω) (X · ω) (grid k)) l Q) :
    TendstoInMeasure P (fun k ω ↦ stratonovichSum (g · ω) (X · ω) (grid k)) l
      (fun ω ↦ I ω + (1 / 2) * Q ω) :=
  tendstoInMeasure_thetaItoSum (1 / 2) hIto hCov

end ConvergenceInProbability

/-! ### Brownian self-integral in $L^2(P)$ and in probability -/

section BrownianSelf

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Exact $L^2(P)$ convergence of the Brownian $\theta$-point self-integral**: for any
pre-Brownian motion `IsPreBrownianReal B P` and any vanishing-mesh monotone partition family `grid`
of `[a, b]` along a filter `l`, the mean-square error of `thetaItoSum θ (B · ω) (B · ω) (grid k)`
from `(B b ω ^ 2 - B a ω ^ 2) / 2 + (θ - 1 / 2) * (b - a)` tends to `0`. -/
theorem IsPreBrownianReal.tendsto_integral_sq_thetaItoSum_self_sub
    (hB : IsPreBrownianReal B P) (θ : ℝ)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : κ → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω,
        (thetaItoSum θ (B · ω) (B · ω) (grid k) -
          ((B b ω ^ 2 - B a ω ^ 2) / 2 + (θ - 1 / 2) * ((b : ℝ) - a))) ^ 2 ∂P)
      l (𝓝 0) := by
  have hq := hB.tendsto_integral_sq_quadraticSum_sub ht ha hb hmesh hδ
  have heq (k : κ) :
      (∫ ω, (thetaItoSum θ (B · ω) (B · ω) (grid k) -
        ((B b ω ^ 2 - B a ω ^ 2) / 2 + (θ - 1 / 2) * ((b : ℝ) - a))) ^ 2 ∂P) =
      (θ - 1 / 2) ^ 2 *
        ∫ ω, (TauCeti.Probability.quadraticSum B (grid k) ω - ((b : ℝ) - a)) ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [thetaItoSum_self, hb k, ha k, covariationSum_self_eq_quadraticSum]
    ring
  simp_rw [heq]
  simpa only [mul_zero] using hq.const_mul ((θ - 1 / 2) ^ 2)

private lemma ae_eval_zero_of_isPreBrownianReal
    (hB : IsPreBrownianReal B P) : B 0 =ᵐ[P] 0 := by
  have hlaw := hB.hasLaw_eval 0
  rw [gaussianReal_zero_var] at hlaw
  rw [Filter.EventuallyEq, ae_iff]
  have hset : {ω | ¬ B 0 ω = (0 : Ω → ℝ) ω} = B 0 ⁻¹' ({(0 : ℝ)}ᶜ) := by ext ω; simp
  rw [hset, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0).compl,
    hlaw.map_eq]
  simp

/-- **Exact uniform-grid $L^2(P)$ error for the Brownian $\theta$-point self-integral**: on the
uniform $n$-subinterval grid `i ↦ (i : ℝ≥0) * T / n` of `[0, T]` (`n ≥ 1`), the mean-square error
of `thetaItoSum θ (B · ω) (B · ω)` from `B T ω ^ 2 / 2 + (θ - 1 / 2) * T` equals
`(θ - 1 / 2) ^ 2 * (2 * T ^ 2 / n)`. -/
theorem IsPreBrownianReal.integral_sq_thetaItoSum_self_uniformGrid
    (hB : IsPreBrownianReal B P) (θ : ℝ) (T : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (thetaItoSum θ (B · ω) (B · ω)
        (fun i : Fin (n + 1) ↦ (i : ℝ≥0) * T / (n : ℝ≥0)) -
      (B T ω ^ 2 / 2 + (θ - 1 / 2) * (T : ℝ))) ^ 2 ∂P =
      (θ - 1 / 2) ^ 2 * (2 * (T : ℝ) ^ 2 / (n : ℝ)) := by
  let grid : Fin (n + 1) → ℝ≥0 := fun i ↦ (i : ℝ≥0) * T / (n : ℝ≥0)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmono : Monotone grid := fun i j hij ↦ by
    dsimp only [grid]; gcongr; exact Nat.cast_le.mpr hij
  have h0 : grid 0 = 0 := by simp [grid]
  have hlast : grid (Fin.last n) = T := by
    simp only [grid, Fin.val_last]; exact mul_div_cancel_left₀ T hn0'
  have hstep (i : Fin n) : (grid i.succ : ℝ) - grid i.castSucc = (T : ℝ) / (n : ℝ) := by
    simp only [grid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Fin.val_succ,
      Fin.val_castSucc]
    push_cast; ring
  have heq : ∫ ω, (thetaItoSum θ (B · ω) (B · ω) grid -
      (B T ω ^ 2 / 2 + (θ - 1 / 2) * (T : ℝ))) ^ 2 ∂P =
      (θ - 1 / 2) ^ 2 *
        ∫ ω, (TauCeti.Probability.quadraticSum B grid ω -
          ((grid (Fin.last n) : ℝ) - grid 0)) ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((ae_eval_zero_of_isPreBrownianReal hB).mono fun ω hω ↦ ?_)
    simp only [Pi.zero_apply] at hω
    dsimp only
    rw [thetaItoSum_self, hlast, h0, hω, covariationSum_self_eq_quadraticSum]
    simp only [NNReal.coe_zero, sub_zero]
    ring
  rw [heq, hB.integral_sq_quadraticSum_sub hmono]
  simp_rw [hstep]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- In-probability convergence of the Brownian $\theta$-point self-integral on `[a, b]` along any
vanishing-mesh monotone partition family `grid`. -/
theorem IsPreBrownianReal.tendstoInMeasure_thetaItoSum_self_Icc
    (hB : IsPreBrownianReal B P) (θ : ℝ)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {a b : ℝ≥0} (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (Fin.last (N k)) = b) {δ : κ → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ thetaItoSum θ (B · ω) (B · ω) (grid k)) l
      (fun ω ↦ (B b ω ^ 2 - B a ω ^ 2) / 2 + (θ - 1 / 2) * ((b : ℝ) - a)) := by
  have hconst : TendstoInMeasure P
      (fun (_ : κ) ω ↦ (B b ω ^ 2 - B a ω ^ 2) / 2) l
      (fun ω ↦ (B b ω ^ 2 - B a ω ^ 2) / 2) := by
    intro ε hε
    simpa [edist_self, hε.ne'] using (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
  have hq := hB.tendstoInMeasure_quadraticSum ht ha hb hmesh hδ
  have hcomb := tendstoInMeasure_add_const_mul (θ - 1 / 2) hconst hq
  refine hcomb.congr_left fun k ↦ .of_forall fun ω ↦ ?_
  dsimp only
  rw [thetaItoSum_self, hb k, ha k, covariationSum_self_eq_quadraticSum]

/-- **Brownian $\theta$-point self-integral on `[0, T]`**: along any vanishing-mesh monotone
partition family `grid` of `[0, T]`, `thetaItoSum θ (B · ω) (B · ω) (grid k)` converges in
`P`-probability to `B T ω ^ 2 / 2 + (θ - 1 / 2) * T`. -/
theorem IsPreBrownianReal.tendstoInMeasure_thetaItoSum_self
    (hB : IsPreBrownianReal B P) (θ : ℝ)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {T : ℝ≥0} (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = 0)
    (hb : ∀ k, grid k (Fin.last (N k)) = T) {δ : κ → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ thetaItoSum θ (B · ω) (B · ω) (grid k)) l
      (fun ω ↦ B T ω ^ 2 / 2 + (θ - 1 / 2) * (T : ℝ)) := by
  have hIcc := hB.tendstoInMeasure_thetaItoSum_self_Icc θ ht ha hb hmesh hδ
  refine hIcc.congr_right ?_
  filter_upwards [ae_eval_zero_of_isPreBrownianReal hB] with ω hω
  simp only [Pi.zero_apply] at hω
  simp [hω]

/-- Right-endpoint (`θ = 1`) Brownian self-integral converges in probability to
`B T ^ 2 / 2 + T / 2`. -/
theorem IsPreBrownianReal.tendstoInMeasure_rightItoSum_self
    (hB : IsPreBrownianReal B P)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {T : ℝ≥0} (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = 0)
    (hb : ∀ k, grid k (Fin.last (N k)) = T) {δ : κ → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ rightItoSum (B · ω) (B · ω) (grid k)) l
      (fun ω ↦ B T ω ^ 2 / 2 + (T : ℝ) / 2) := by
  have h := hB.tendstoInMeasure_thetaItoSum_self 1 ht ha hb hmesh hδ
  refine h.congr (fun _ ↦ .of_forall fun _ ↦ (rightItoSum_eq_thetaItoSum_one _ _ _).symm)
    (.of_forall fun _ ↦ by ring)

/-- Stratonovich (`θ = 1 / 2`) Brownian self-integral converges in probability to `B T ^ 2 / 2`. -/
theorem IsPreBrownianReal.tendstoInMeasure_stratonovichSum_self
    (hB : IsPreBrownianReal B P)
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    {T : ℝ≥0} (ht : ∀ k, Monotone (grid k)) (ha : ∀ k, grid k 0 = 0)
    (hb : ∀ k, grid k (Fin.last (N k)) = T) {δ : κ → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P
      (fun k ω ↦ stratonovichSum (B · ω) (B · ω) (grid k)) l
      (fun ω ↦ B T ω ^ 2 / 2) := by
  have h := hB.tendstoInMeasure_thetaItoSum_self (1 / 2) ht ha hb hmesh hδ
  refine h.congr (fun _ ↦ .of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ by ring)

end BrownianSelf

/-! ### Pathwise and Brownian $C^2$ $\theta$-Itô and Stratonovich chain rules -/

section PathwiseAndBrownianChainRule

private lemma contDiff_one_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have heq : deriv f = fun x ↦ fderiv ℝ f x 1 := by
    ext x
    rw [((hf.differentiable two_ne_zero) x).hasDerivAt.hasFDerivAt.fderiv]
    simp
  rw [heq]
  exact (hf.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const

private lemma exists_pos_deriv_inc_bound_on_Icc {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {c d ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |y - x| ≤ η →
      |(deriv f y - deriv f x) * (y - x) - deriv (deriv f) x * (y - x) ^ 2| ≤
        ε * (y - x) ^ 2 := by
  have hf'_c1 : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv_of_two hf
  have hf'_diff : Differentiable ℝ (deriv f) := hf'_c1.differentiable (by norm_num)
  have hf''_cont : Continuous (deriv (deriv f)) := hf'_c1.continuous_deriv (by norm_num)
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf''_cont.continuousOn) ε hε
  refine ⟨η, hη, fun x hx y hy hxy ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (deriv f) hlt
      hf'_diff.continuous.continuousOn hf'_diff.differentiableOn
    have hinc : deriv f y - deriv f x = deriv (deriv f) ξ * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hξ_eq, div_mul_cancel₀ _ hne]
    have hξ_Icc : ξ ∈ Icc c d := ⟨hx.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hy.2⟩
    have hdist : dist ξ x ≤ η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ_mem.1.le)]
      exact (sub_le_sub_right hξ_mem.2.le x).trans
        ((le_abs_self _).trans hxy)
    have hdiff : |deriv (deriv f) ξ - deriv (deriv f) x| ≤ ε := by
      simpa [Real.dist_eq] using hosc ξ hξ_Icc x hx hdist
    have hrew : (deriv f y - deriv f x) * (y - x) - deriv (deriv f) x * (y - x) ^ 2 =
        (deriv (deriv f) ξ - deriv (deriv f) x) * (y - x) ^ 2 := by
      rw [hinc]; ring
    rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg (y - x))]
    exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
  · simp
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (deriv f) hgt
      hf'_diff.continuous.continuousOn hf'_diff.differentiableOn
    have hinc : deriv f y - deriv f x = deriv (deriv f) ξ * (y - x) := by
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have h1 : deriv f x - deriv f y = deriv (deriv f) ξ * (x - y) := by
        rw [hξ_eq, div_mul_cancel₀ _ hne]
      linarith
    have hξ_Icc : ξ ∈ Icc c d := ⟨hy.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hx.2⟩
    have hdist : dist ξ x ≤ η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ_mem.2.le)]
      have h1 : x - ξ ≤ x - y := sub_le_sub_left hξ_mem.1.le x
      have h2 : x - y = |y - x| := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      linarith
    have hdiff : |deriv (deriv f) ξ - deriv (deriv f) x| ≤ ε := by
      simpa [Real.dist_eq] using hosc ξ hξ_Icc x hx hdist
    have hrew : (deriv f y - deriv f x) * (y - x) - deriv (deriv f) x * (y - x) ^ 2 =
        (deriv (deriv f) ξ - deriv (deriv f) x) * (y - x) ^ 2 := by
      rw [hinc]; ring
    rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg (y - x))]
    exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)

/-- **Pathwise covariation of `deriv f ∘ X` with `X`**: along any Föllmer quadratic-variation
partition family `HasPathwiseQuadVarAlong X V a b l τ` (`a ≤ b`) and `f ∈ C²(ℝ)`, the discrete
covariation sums `covariationSum (deriv f ∘ X) X (τ k)` converge along `l` to
`∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure`. -/
theorem HasPathwiseQuadVarAlong.tendsto_covariationSum_deriv_comp
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun k ↦ covariationSum (deriv f ∘ X) X (τ k)) l
      (𝓝 (∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure)) := by
  have htot := hX.tendsto_covariationSum_self hab
  obtain ⟨hX_cont, _, ⟨hτ_mono, hτ_zero, hτ_last⟩, ⟨δ, hmesh, hδ⟩, hqv⟩ :=
    hasPathwiseQuadVarAlong_iff.mp hX
  have hf''_cont : Continuous (deriv (deriv f)) :=
    (contDiff_one_deriv_of_two hf).continuous_deriv (by norm_num)
  have hmain := hqv (fun s ↦ deriv (deriv f) (X s)) (hf''_cont.comp_continuousOn hX_cont)
  have hmem (k : κ) (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hX_cont
  have hX_mem (s : ℝ) (hs : s ∈ Icc a b) : X s ∈ Icc (-R) R :=
    abs_le.mp (by simpa [Real.norm_eq_abs] using hR s hs)
  have herr : Tendsto (fun k ↦
      covariationSum (deriv f ∘ X) X (τ k) -
        ∑ i : Fin (N k), deriv (deriv f) (X (τ k i.castSucc)) *
          (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := V b - V a + 1
    have hM_pos : 0 < M := by linarith [V.mono hab]
    obtain ⟨η, hη, hderiv_bd⟩ := exists_pos_deriv_inc_bound_on_Icc hf (c := -R) (d := R)
      (div_pos hε (by positivity : (0 : ℝ) < 2 * M))
    obtain ⟨ρ, hρ, hX_uc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hX_cont) η hη
    filter_upwards [hδ.eventually (Iio_mem_nhds hρ),
      htot.eventually (Iio_mem_nhds (lt_add_one (V b - V a)))] with k hk_mesh hk_qv
    rw [Real.dist_eq, sub_zero, covariationSum_def, ← sum_sub_distrib]
    have hbound : |∑ i : Fin (N k),
        ((deriv f (X (τ k i.succ)) - deriv f (X (τ k i.castSucc))) *
          (X (τ k i.succ) - X (τ k i.castSucc)) -
          deriv (deriv f) (X (τ k i.castSucc)) *
            (X (τ k i.succ) - X (τ k i.castSucc)) ^ 2)| ≤
        (ε / (2 * M)) * covariationSum X X (τ k) := by
      rw [covariationSum_self, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
      have hdist_t : dist (τ k i.succ) (τ k i.castSucc) ≤ ρ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i)))]
        exact (hmesh k i).trans hk_mesh.le
      have hdist_X : |X (τ k i.succ) - X (τ k i.castSucc)| ≤ η := by
        simpa [Real.dist_eq] using hX_uc _ (hmem k i.succ) _ (hmem k i.castSucc) hdist_t
      exact hderiv_bd _ (hX_mem _ (hmem k i.castSucc)) _ (hX_mem _ (hmem k i.succ)) hdist_X
    refine hbound.trans_lt ?_
    have hmul : (ε / (2 * M)) * covariationSum X X (τ k) ≤ (ε / (2 * M)) * M :=
      mul_le_mul_of_nonneg_left hk_qv.le (by positivity)
    have hhalf : (ε / (2 * M)) * M = ε / 2 := by field_simp
    linarith
  simpa only [sub_add_cancel, zero_add] using herr.add hmain

/-- **Pathwise $\theta$-Itô formula**: for `HasPathwiseQuadVarAlong X V a b l τ` (`a ≤ b`) and
`f ∈ C²(ℝ)`, the $\theta$-point sums `thetaItoSum θ (deriv f ∘ X) X (τ k)` converge along `l` to
`f (X b) - f (X a) + (θ - 1 / 2) * ∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure`. -/
theorem HasPathwiseQuadVarAlong.tendsto_thetaItoSum_comp
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b)
    (θ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun k ↦ thetaItoSum θ (deriv f ∘ X) X (τ k)) l
      (𝓝 (f (X b) - f (X a) +
        (θ - 1 / 2) * ∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure)) := by
  have hIto := hX.tendsto_leftItoSum_comp hab hf
  have hCov := hX.tendsto_covariationSum_deriv_comp hab hf
  have hcomb := hIto.add (hCov.const_mul θ)
  have hlim : (f (X b) - f (X a) - (1 / 2) * ∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure) +
      θ * ∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure =
      f (X b) - f (X a) + (θ - 1 / 2) * ∫ s in Ioc a b, deriv (deriv f) (X s) ∂V.measure := by ring
  rw [hlim] at hcomb
  simpa only [thetaItoSum_eq_leftItoSum_add_mul_covariationSum] using hcomb

/-- **Pathwise Stratonovich chain rule**: at `θ = 1 / 2`, the second-order quadratic-variation
correction cancels identically, yielding
`stratonovichSum (deriv f ∘ X) X (τ k) → f (X b) - f (X a)`. -/
theorem HasPathwiseQuadVarAlong.tendsto_stratonovichSum_comp
    {X : ℝ → ℝ} {V : StieltjesFunction ℝ} {a b : ℝ} {κ : Type*} {l : Filter κ}
    {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X V a b l τ) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Tendsto (fun k ↦ stratonovichSum (deriv f ∘ X) X (τ k)) l
      (𝓝 (f (X b) - f (X a))) := by
  have h := hX.tendsto_thetaItoSum_comp hab (1 / 2) hf
  simpa only [stratonovichSum_def, sub_self, zero_mul, add_zero] using h

/-- **Brownian $\theta$-Itô formula in probability**: for a standard real Brownian motion
`IsBrownianReal W P`, `f ∈ C²(ℝ)`, and any deterministic vanishing-mesh partition sequence `grid`
of `[0, T]`, the $\theta$-point sums `thetaItoSum θ (fun s ↦ deriv f (W s ω)) (W · ω) (grid m)`
converge in `P`-probability to
`f (W T ω) - f (W 0 ω) + (θ - 1 / 2) * ∫ s in (0 : ℝ)..T, deriv (deriv f) (W s.toNNReal ω)`. -/
theorem IsBrownianReal.tendstoInMeasure_thetaItoSum_comp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (θ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ thetaItoSum θ (fun s ↦ deriv f (W s ω)) (W · ω) (grid m)) atTop
      (fun ω ↦ f (W T ω) - f (W 0 ω) +
        (θ - 1 / 2) * ∫ s in (0 : ℝ)..(T : ℝ), deriv (deriv f) (W s.toNNReal ω)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hm_approx (m : ℕ) : AEStronglyMeasurable
      (fun ω ↦ thetaItoSum θ (fun s ↦ deriv f (W s ω)) (W · ω) (grid m)) P := by
    simp_rw [thetaItoSum_def]
    refine Finset.aestronglyMeasurable_fun_sum univ fun _ _ ↦ ?_
    exact (((hf'_cont.comp_aestronglyMeasurable
          (hW.aemeasurable _).aestronglyMeasurable).const_mul (1 - θ)).add
        ((hf'_cont.comp_aestronglyMeasurable
          (hW.aemeasurable _).aestronglyMeasurable).const_mul θ)).mul
      ((hW.aemeasurable _).aestronglyMeasurable.sub (hW.aemeasurable _).aestronglyMeasurable)
  refine (exists_seq_tendstoInMeasure_atTop_iff hm_approx).mpr fun ns hns ↦ ?_
  obtain ⟨φ, hφ, hae⟩ := hW.exists_strictMono_ae_hasPathwiseQuadVarAlong
    (fun m ↦ hgrid_mono (ns m)) (fun m ↦ hgrid_zero (ns m)) (fun m ↦ hgrid_last (ns m))
    (fun m i ↦ hmesh (ns m) i) (hδ.comp hns.tendsto_atTop)
  refine ⟨φ, hφ, hae.mono fun ω hω ↦ ?_⟩
  have hpath := hω.tendsto_thetaItoSum_comp T.coe_nonneg θ hf
  rw [← Real.volume_eq_stieltjes_id, ← intervalIntegral.integral_of_le T.coe_nonneg] at hpath
  simpa only [thetaItoSum_def, Function.comp_apply, Real.toNNReal_coe, Real.toNNReal_zero]
    using hpath

/-- **Brownian Stratonovich chain rule in probability**: for `IsBrownianReal W P` and `f ∈ C²(ℝ)`,
the midpoint Stratonovich sums `stratonovichSum (fun s ↦ deriv f (W s ω)) (W · ω) (grid m)`
converge in `P`-probability to `f (W T ω) - f (W 0 ω)` with no second-order Itô correction. -/
theorem IsBrownianReal.tendstoInMeasure_stratonovichSum_comp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {T : ℝ≥0}
    {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ stratonovichSum (fun s ↦ deriv f (W s ω)) (W · ω) (grid m)) atTop
      (fun ω ↦ f (W T ω) - f (W 0 ω)) := by
  have h := hW.tendstoInMeasure_thetaItoSum_comp (1 / 2) hf
    hgrid_mono hgrid_zero hgrid_last hmesh hδ
  simpa only [stratonovichSum_def, sub_self, zero_mul, add_zero] using h

end PathwiseAndBrownianChainRule

/-! ### Bounded-variation $\theta$-invariance and Brownian integration by parts -/

section BoundedVariationInvariance

/-- **Deterministic vanishing cross-covariation**: if `X` has bounded variation on `[a, b]` (no
continuity required on `X`) and `Y` is continuous on `[a, b]`, then `covariationSum X Y (τ k)`
converges to `0` along every vanishing-mesh monotone partition family `τ` of `[a, b]`. -/
theorem tendsto_covariationSum_of_boundedVariationOn_left_continuousOn_right
    {X Y : ℝ → ℝ} {a b : ℝ}
    (hX_bv : BoundedVariationOn X (Icc a b)) (hY_cont : ContinuousOn Y (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ covariationSum X Y (τ k)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let V : ℝ := (eVariationOn X (Icc a b)).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hY_cont) (ε / (V + 1))
    (div_pos hε (by positivity))
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  have hmem (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have hY_osc (i : Fin (N k)) :
      |Y (τ k i.succ) - Y (τ k i.castSucc)| ≤ ε / (V + 1) := by
    have hdist : dist (τ k i.succ) (τ k i.castSucc) ≤ η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ i)))]
      exact (hmesh k i).trans hk.le
    simpa [Real.dist_eq] using hosc _ (hmem i.succ) _ (hmem i.castSucc) hdist
  have hX_sum : ∑ i : Fin (N k), |X (τ k i.succ) - X (τ k i.castSucc)| ≤ V := by
    let u (m : ℕ) : ℝ := τ k (Fin.ofNat (N k + 1) (min m (N k)))
    have hu_eq (j : Fin (N k + 1)) : u j = τ k j := by
      simp [u, min_eq_left (Nat.le_of_lt_succ j.isLt)]
    have hu_mono : Monotone u := fun m₁ m₂ hm ↦
      hτ_mono k (by
        simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (min_le_right _ _)),
          min_le_min_right (N k) hm])
    have hreal := ENNReal.toReal_mono hX_bv
      (eVariationOn.sum_le (f := X) (s := Icc a b) (n := N k) hu_mono fun _ ↦ hmem _)
    rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _), ← Fin.sum_univ_eq_sum_range] at hreal
    refine (sum_le_sum fun i _ ↦ ?_).trans hreal
    rw [show u (i + 1) = τ k i.succ from hu_eq i.succ,
      show u i = τ k i.castSucc from hu_eq i.castSucc,
      edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [Real.dist_eq, sub_zero, covariationSum_def]
  calc |∑ i : Fin (N k), (X (τ k i.succ) - X (τ k i.castSucc)) *
        (Y (τ k i.succ) - Y (τ k i.castSucc))|
    _ ≤ ∑ i : Fin (N k), |X (τ k i.succ) - X (τ k i.castSucc)| *
          |Y (τ k i.succ) - Y (τ k i.castSucc)| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ i : Fin (N k), |X (τ k i.succ) - X (τ k i.castSucc)| * (ε / (V + 1)) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hY_osc i) (abs_nonneg _)
    _ ≤ V * (ε / (V + 1)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hX_sum (div_nonneg hε.le (by positivity))
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        linarith

/-- Symmetric version of `tendsto_covariationSum_of_boundedVariationOn_left_continuousOn_right`. -/
theorem tendsto_covariationSum_of_continuousOn_left_boundedVariationOn_right
    {X Y : ℝ → ℝ} {a b : ℝ}
    (hX_cont : ContinuousOn X (Icc a b)) (hY_bv : BoundedVariationOn Y (Icc a b))
    {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ covariationSum X Y (τ k)) l (𝓝 0) := by
  simpa only [covariationSum_comm X Y] using
    tendsto_covariationSum_of_boundedVariationOn_left_continuousOn_right hY_bv hX_cont
      hτ_mono hτ_zero hτ_last hmesh hδ

/-- Almost-sure vanishing of discrete cross-covariation when `X` has almost-surely bounded
variation on `[0, T]` and `Y` is almost-surely continuous on `[0, T]`. -/
theorem ae_tendsto_covariationSum_zero_of_boundedVariationOn
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter κ}
    {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {N : κ → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hX_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t : ℝ ↦ X t.toNNReal ω) (Icc 0 (T : ℝ)))
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ ↦ Y t.toNNReal ω) (Icc 0 (T : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ covariationSum (X · ω) (Y · ω) (grid k)) l (𝓝 0) := by
  filter_upwards [hX_bv, hY_cont] with ω hbv hcont
  have h := tendsto_covariationSum_of_boundedVariationOn_left_continuousOn_right
    hbv hcont (τ := fun k i ↦ (grid k i : ℝ))
    (fun k _ _ hij ↦ NNReal.coe_le_coe.mpr (hgrid_mono k hij))
    (fun k ↦ by simp [hgrid_zero k]) (fun k ↦ by simp [hgrid_last k]) hmesh hδ
  simpa only [covariationSum_def, Real.toNNReal_coe] using h

/-- In-probability vanishing of discrete cross-covariation along a vanishing-mesh partition
sequence when `X` has almost-surely bounded variation and `Y` is almost-surely continuous. -/
theorem tendstoInMeasure_covariationSum_zero_of_boundedVariationOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hmeas : ∀ m, AEStronglyMeasurable (fun ω ↦ covariationSum (X · ω) (Y · ω) (grid m)) P)
    (hX_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t : ℝ ↦ X t.toNNReal ω) (Icc 0 (T : ℝ)))
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ ↦ Y t.toNNReal ω) (Icc 0 (T : ℝ))) :
    TendstoInMeasure P (fun m ω ↦ covariationSum (X · ω) (Y · ω) (grid m)) atTop
      (fun _ ↦ (0 : ℝ)) :=
  tendstoInMeasure_of_tendsto_ae hmeas
    (ae_tendsto_covariationSum_zero_of_boundedVariationOn
      hgrid_mono hgrid_zero hgrid_last hmesh hδ hX_bv hY_cont)

/-- **$\theta$-invariance for bounded-variation integrands**: if `X` has almost-surely bounded
variation on `[0, T]`, `Y` is almost-surely continuous on `[0, T]`, and the left-endpoint Itô sums
converge in probability to `I`, then for EVERY `θ : ℝ` the $\theta$-point sums
`thetaItoSum θ (X · ω) (Y · ω) (grid m)` converge in probability to the SAME limit `I`. -/
theorem tendstoInMeasure_thetaItoSum_of_boundedVariationOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} {I : Ω → ℝ} {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hmeas : ∀ m, AEStronglyMeasurable (fun ω ↦ covariationSum (X · ω) (Y · ω) (grid m)) P)
    (hX_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t : ℝ ↦ X t.toNNReal ω) (Icc 0 (T : ℝ)))
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ ↦ Y t.toNNReal ω) (Icc 0 (T : ℝ)))
    (hIto : TendstoInMeasure P (fun m ω ↦ leftItoSum (X · ω) (Y · ω) (grid m)) atTop I)
    (θ : ℝ) :
    TendstoInMeasure P (fun m ω ↦ thetaItoSum θ (X · ω) (Y · ω) (grid m)) atTop I := by
  have hcov := tendstoInMeasure_covariationSum_zero_of_boundedVariationOn
    hgrid_mono hgrid_zero hgrid_last hmesh hδ hmeas hX_bv hY_cont
  simpa only [mul_zero, add_zero] using tendstoInMeasure_thetaItoSum θ hIto hcov

private lemma tendsto_leftRiemannSum_continuous {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {κ : Type*} {l : Filter κ} {N : κ → ℕ}
    {τ : ∀ k, Fin (N k + 1) → ℝ} (hτ_mono : ∀ k, Monotone (τ k)) (hτ_zero : ∀ k, τ k 0 = a)
    (hτ_last : ∀ k, τ k (Fin.last (N k)) = b) {δ : κ → ℝ}
    (hmesh : ∀ k (i : Fin (N k)), τ k i.succ - τ k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ leftItoSum f id (τ k)) l (𝓝 (∫ s in a..b, f s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / (b - a + 1))
    (div_pos hε (by linarith))
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with k hk
  have hmem (j : Fin (N k + 1)) : τ k j ∈ Icc a b :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  have hint_sub (i : Fin (N k)) :
      IntervalIntegrable f volume (τ k i.castSucc) (τ k i.succ) := by
    refine (hf.mono ?_).intervalIntegrable
    rw [uIcc_of_le (hτ_mono k (Fin.castSucc_le_succ i))]
    exact Icc_subset_Icc (hmem i.castSucc).1 (hmem i.succ).2
  have hsplit_int : ∫ s in a..b, f s =
      ∑ i : Fin (N k), ∫ s in τ k i.castSucc..τ k i.succ, f s := by
    have htele := Fin.sum_univ_succ_sub_castSucc (fun j : Fin (N k + 1) ↦ ∫ s in a..τ k j, f s)
    rw [hτ_last k, hτ_zero k, intervalIntegral.integral_same, sub_zero] at htele
    rw [← htele]
    refine sum_congr rfl fun i _ ↦ ?_
    have hint1 : IntervalIntegrable f volume a (τ k i.castSucc) :=
      (hf.mono (by rw [uIcc_of_le (hmem i.castSucc).1]
                   exact Icc_subset_Icc le_rfl (hmem i.castSucc).2)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 (hint_sub i)
    linarith
  rw [Real.dist_eq, leftItoSum_def, hsplit_int, ← sum_sub_distrib]
  have hterm_le (i : Fin (N k)) :
      |f (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc) -
        ∫ s in τ k i.castSucc..τ k i.succ, f s| ≤
      (ε / (b - a + 1)) * (τ k i.succ - τ k i.castSucc) := by
    have hle : τ k i.castSucc ≤ τ k i.succ := hτ_mono k (Fin.castSucc_le_succ i)
    have hconst : f (τ k i.castSucc) * (τ k i.succ - τ k i.castSucc) =
        ∫ _ in τ k i.castSucc..τ k i.succ, f (τ k i.castSucc) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub i),
      ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (b - a + 1))
      (fun s hs ↦ ?_) |>.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hle)])
    rw [uIoc_of_le hle] at hs
    have hs_Icc : s ∈ Icc a b := ⟨(hmem i.castSucc).1.trans hs.1.le, hs.2.trans (hmem i.succ).2⟩
    have hdist : dist (τ k i.castSucc) s ≤ η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
      exact (sub_le_sub_right hs.2 _).trans ((hmesh k i).trans hk.le)
    simpa [Real.norm_eq_abs, Real.dist_eq] using hosc _ (hmem i.castSucc) s hs_Icc hdist
  calc |∑ i : Fin (N k), (f (τ k i.castSucc) * (id (τ k i.succ) - id (τ k i.castSucc)) -
        ∫ s in τ k i.castSucc..τ k i.succ, f s)|
    _ ≤ ∑ i : Fin (N k), (ε / (b - a + 1)) * (τ k i.succ - τ k i.castSucc) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hterm_le i)
    _ = (ε / (b - a + 1)) * (b - a) := by
        rw [← mul_sum, Fin.sum_univ_succ_sub_castSucc (τ k), hτ_last k, hτ_zero k]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        linarith

/-- **Almost-sure Brownian integration by parts with $\theta$-invariance**: for any standard real
Brownian motion `IsBrownianReal W P` and any vanishing-mesh monotone partition family `grid` of
`[0, T]` along a filter `l`, almost surely for EVERY `θ : ℝ` the $\theta$-point sums
`thetaItoSum θ (fun s ↦ (s : ℝ)) (W · ω) (grid k)` converge to
`(T : ℝ) * W T ω - integratedBrownian W T ω` (independent of `θ`). -/
theorem IsBrownianReal.ae_tendsto_thetaItoSum_id
    {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) {T : ℝ≥0} {l : Filter κ} {N : κ → ℕ}
    {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T)
    {δ : κ → ℝ} (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ,
      Tendsto (fun k ↦ thetaItoSum θ (fun s : ℝ≥0 ↦ (s : ℝ)) (W · ω) (grid k)) l
        (𝓝 ((T : ℝ) * W T ω - integratedBrownian W T ω)) := by
  filter_upwards [hW.cont] with ω hcont θ
  have hW_cont : ContinuousOn (fun t : ℝ ↦ W t.toNNReal ω) (Icc 0 (T : ℝ)) :=
    (hcont.comp continuous_real_toNNReal).continuousOn
  have hriem := tendsto_leftRiemannSum_continuous T.coe_nonneg hW_cont
    (τ := fun k i ↦ (grid k i : ℝ))
    (fun k _ _ hij ↦ NNReal.coe_le_coe.mpr (hgrid_mono k hij))
    (fun k ↦ by simp [hgrid_zero k]) (fun k ↦ by simp [hgrid_last k]) hmesh hδ
  have hcov := tendsto_covariationSum_of_boundedVariationOn_left_continuousOn_right
    (BoundedVariationOn.id_Icc 0 (T : ℝ)) hW_cont
    (τ := fun k i ↦ (grid k i : ℝ))
    (fun k _ _ hij ↦ NNReal.coe_le_coe.mpr (hgrid_mono k hij))
    (fun k ↦ by simp [hgrid_zero k]) (fun k ↦ by simp [hgrid_last k]) hmesh hδ
  have hlim : Tendsto (fun k ↦
      (T : ℝ) * W T ω - leftItoSum (fun t : ℝ ↦ W t.toNNReal ω) id (fun i ↦ (grid k i : ℝ)) +
        (θ - 1) * covariationSum id (fun t : ℝ ↦ W t.toNNReal ω) (fun i ↦ (grid k i : ℝ))) l
      (𝓝 ((T : ℝ) * W T ω - integratedBrownian W T ω)) := by
    have h1 := ((tendsto_const_nhds (x := (T : ℝ) * W T ω)).sub hriem).add
      (hcov.const_mul (θ - 1))
    simpa only [mul_zero, add_zero, integratedBrownian_apply] using h1
  refine hlim.congr fun k ↦ ?_
  have hibp := mul_sub_mul_eq_leftItoSum_add_covariationSum
    (fun s : ℝ≥0 ↦ (s : ℝ)) (W · ω) (grid k)
  rw [hgrid_last k, hgrid_zero k, NNReal.coe_zero, zero_mul, sub_zero] at hibp
  have htheta := thetaItoSum_eq_leftItoSum_add_mul_covariationSum θ
    (fun s : ℝ≥0 ↦ (s : ℝ)) (W · ω) (grid k)
  have hriem_eq : leftItoSum (fun t : ℝ ↦ W t.toNNReal ω) id (fun i ↦ (grid k i : ℝ)) =
      leftItoSum (W · ω) (fun s : ℝ≥0 ↦ (s : ℝ)) (grid k) := by
    simp [leftItoSum_def]
  have hcov_eq : covariationSum id (fun t : ℝ ↦ W t.toNNReal ω) (fun i ↦ (grid k i : ℝ)) =
      covariationSum (fun s : ℝ≥0 ↦ (s : ℝ)) (W · ω) (grid k) := by
    simp [covariationSum_def]
  rw [hriem_eq, hcov_eq]
  linarith

/-- **In-probability Brownian integration by parts with $\theta$-invariance**: along any
vanishing-mesh monotone partition sequence `grid` of `[0, T]`, for every `θ : ℝ` the $\theta$-point
sums `thetaItoSum θ (fun s ↦ (s : ℝ)) (W · ω) (grid m)` converge in `P`-probability to
`(T : ℝ) * W T ω - integratedBrownian W T ω`, independent of `θ`. -/
theorem IsBrownianReal.tendstoInMeasure_thetaItoSum_id
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (θ : ℝ) {T : ℝ≥0} {N : ℕ → ℕ}
    {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid_mono : ∀ m, Monotone (grid m)) (hgrid_zero : ∀ m, grid m 0 = 0)
    (hgrid_last : ∀ m, grid m (Fin.last (N m)) = T)
    {δ : ℕ → ℝ} (hmesh : ∀ m (i : Fin (N m)), (grid m i.succ : ℝ) - grid m i.castSucc ≤ δ m)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun m ω ↦ thetaItoSum θ (fun s : ℝ≥0 ↦ (s : ℝ)) (W · ω) (grid m)) atTop
      (fun ω ↦ (T : ℝ) * W T ω - integratedBrownian W T ω) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hm (m : ℕ) : AEStronglyMeasurable
      (fun ω ↦ thetaItoSum θ (fun s : ℝ≥0 ↦ (s : ℝ)) (W · ω) (grid m)) P := by
    simp_rw [thetaItoSum_def]
    exact Finset.aestronglyMeasurable_fun_sum univ fun _ _ ↦
      ((hW.aemeasurable _).aestronglyMeasurable.sub
        (hW.aemeasurable _).aestronglyMeasurable).const_mul _
  exact tendstoInMeasure_of_tendsto_ae hm
    ((hW.ae_tendsto_thetaItoSum_id hgrid_mono hgrid_zero hgrid_last hmesh hδ).mono
      fun _ hω ↦ hω θ)

end BoundedVariationInvariance

/-! ### Domain-authentic Wiener-space witness -/

section Witnesses

/-- **Domain-authentic Wiener-space witness**: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`
for `gluedWienerProcess` along dyadic partitions `g m i = i / 2 ^ m` of `[0, 1]`, we certify:
1. the $\theta$-point Brownian self-integral converges in probability to
   `B 1 ^ 2 / 2 + (θ - 1 / 2)` for every `θ : ℝ` (strictly separating Itô `θ = 0`, Stratonovich
   `θ = 1 / 2`, and right-endpoint `θ = 1`);
2. the Stratonovich chain rule for $f(x) = x^3$ holds in probability with limit `B 1 ^ 3`;
3. for the bounded-variation integrand `g s = (s : ℝ)`, the $\theta$-point sums converge in
   probability to `B 1 - integratedBrownian B 1` independently of `θ : ℝ`. -/
theorem exists_gluedWiener_stratonovich_witness :
    let g : ∀ m : ℕ, Fin (2 ^ m + 1) → ℝ≥0 :=
      fun m i ↦ ⟨uniformGrid 1 m i, by rw [uniformGrid_apply]; positivity⟩
    (∀ θ : ℝ, TendstoInMeasure stdWienerInfinitePi
        (fun m ω ↦ thetaItoSum θ (gluedWienerProcess · ω) (gluedWienerProcess · ω) (g m)) atTop
        (fun ω ↦ gluedWienerProcess 1 ω ^ 2 / 2 + (θ - 1 / 2))) ∧
      TendstoInMeasure stdWienerInfinitePi
        (fun m ω ↦ stratonovichSum (fun s ↦ 3 * gluedWienerProcess s ω ^ 2)
          (gluedWienerProcess · ω) (g m)) atTop
        (fun ω ↦ gluedWienerProcess 1 ω ^ 3) ∧
      (∀ θ : ℝ, TendstoInMeasure stdWienerInfinitePi
        (fun m ω ↦ thetaItoSum θ (fun s : ℝ≥0 ↦ (s : ℝ)) (gluedWienerProcess · ω) (g m)) atTop
        (fun ω ↦ gluedWienerProcess 1 ω - integratedBrownian gluedWienerProcess 1 ω)) := by
  intro g
  have hW := isBrownianReal_gluedWienerProcess
  have hg_mono (m : ℕ) : Monotone (g m) := fun _ _ hij ↦ monotone_uniformGrid zero_le_one m hij
  have hg_zero (m : ℕ) : g m 0 = 0 := NNReal.eq (uniformGrid_zero_index 1 m)
  have hg_last (m : ℕ) : g m (Fin.last (2 ^ m)) = 1 := NNReal.eq (uniformGrid_last 1 m)
  have hg_mesh (m : ℕ) (i : Fin (2 ^ m)) :
      (g m i.succ : ℝ) - g m i.castSucc ≤ (1 / 2 : ℝ) ^ m := by
    change uniformGrid 1 m i.succ - uniformGrid 1 m i.castSucc ≤ (1 / 2 : ℝ) ^ m
    rw [uniformGrid_succ_sub_castSucc]
    exact (one_div_pow (2 : ℝ) m).symm.le
  have hδ : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun θ ↦ ?_, ?_, fun θ ↦ ?_⟩
  · simpa only [NNReal.coe_one, mul_one] using
      hW.toIsPreBrownianReal.tendstoInMeasure_thetaItoSum_self θ
        hg_mono hg_zero hg_last hg_mesh hδ
  · have hf : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 3) := contDiff_id.pow 3
    have hderiv (x : ℝ) : deriv (fun y : ℝ ↦ y ^ 3) x = 3 * x ^ 2 := by
      simp
    have hchain := hW.tendstoInMeasure_stratonovichSum_comp hf hg_mono hg_zero hg_last hg_mesh hδ
    simp_rw [hderiv] at hchain
    refine hchain.congr_right ?_
    filter_upwards [ae_eval_zero_of_isPreBrownianReal hW.toIsPreBrownianReal] with ω hω
    simp only [Pi.zero_apply] at hω
    simp [hω]
  · simpa only [NNReal.coe_one, one_mul] using
      hW.tendstoInMeasure_thetaItoSum_id θ hg_mono hg_zero hg_last hg_mesh hδ

end Witnesses

end ProbabilityTheory

end
