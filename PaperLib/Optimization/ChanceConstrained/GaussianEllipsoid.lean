module

public import PaperLib.Optimization.ChanceConstrained.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Quantile

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Standard Normal Quantile Galois Calculus, Ellipsoidal Sets, and Gaussian Chance Constraints

Exact variational, geometric, and probabilistic equivalence between multivariate Gaussian linear
chance constraints, second-order cone inequalities, and deterministic robust linear inequalities
over affine ellipsoidal uncertainty sets:

- **Standard normal quantile Galois and sign calculus (`ProbabilityTheory.stdNormalQuantile`)**:
  infimum representation $\Phi^{-1}(p) = \inf \{x \in \mathbb{R} \mid p \le \Phi(x)\}$, boundary
  evaluations on $(-\infty, 0]$ and $[1, \infty)$, Galois correspondence on $(0, 1)$, monotonicity
  and order-embedding characterizations on $(0, 1)$, and confidence-level sign trichotomy for
  $\Phi^{-1}(1 - \varepsilon)$.
- **Euclidean ball support functions and ellipsoidal robust counterparts**: unconditional support
  function $\sigma_{\overline{B}_2(0, \rho)}(y) = \rho \|y\|$ and norm-attaining maximizers in real
  inner product spaces, conjugate divergence for $\{1, 0\}$-valued indicators, and affine
  ellipsoidal sets $\mathcal{E}(\mu, D, \rho) = \{\mu + D z \mid \|z\|_2 \le \rho\}$ with their
  convexity, compactness, support function, and second-order cone robust counterpart.
- **Multivariate Gaussian linear chance constraints**: positive semidefiniteness and quadratic form
  of $\Sigma = D D^{\mathsf{T}}$, univariate Gaussian projection of
  $\mathcal{N}(\mu, D D^{\mathsf{T}})$, nondegenerate quantile equivalence across $\varepsilon \in
  (0, 1)$, unconditional high-confidence equivalence ($\varepsilon \in (0, 1/2]$) across all rank
  regimes, bridge to `ChanceConstrained.IsMeasureJCCFeasible`, and sharpness counterexamples for
  $\varepsilon \in (1/2, 1)$.

## Main declarations

- `ProbabilityTheory.stdNormalQuantile_eq_sInf`,
  `ProbabilityTheory.stdNormalQuantile_of_nonpos`,
  `ProbabilityTheory.stdNormalQuantile_of_one_lt`, `ProbabilityTheory.stdNormalQuantile_one`,
  `ProbabilityTheory.stdNormalQuantile_le_iff`, `ProbabilityTheory.lt_stdNormalQuantile_iff`,
  `ProbabilityTheory.monotoneOn_stdNormalQuantile`, `ProbabilityTheory.stdNormalQuantile_lt_iff`,
  `ProbabilityTheory.le_stdNormalQuantile_iff`,
  `ProbabilityTheory.stdNormalQuantile_lt_stdNormalQuantile_iff`,
  `ProbabilityTheory.stdNormalQuantile_le_stdNormalQuantile_iff`,
  `ProbabilityTheory.stdNormalQuantile_one_sub_nonneg_iff`,
  `ProbabilityTheory.stdNormalQuantile_one_sub_pos_iff`,
  `ProbabilityTheory.stdNormalQuantile_one_sub_neg_iff`.
- `Optimization.supportFun_closedBall_of_neg`, `Optimization.supportFun_closedBall`,
  `Optimization.exists_mem_closedBall_inner_eq`, `Optimization.forall_mem_closedBall_inner_le_iff`,
  `Optimization.fenchelConjugate_zeroOneIndicator_eq_top`.
- `Optimization.ellipsoidalSet`, `Optimization.mem_ellipsoidalSet_iff`,
  `Optimization.convex_ellipsoidalSet`, `Optimization.isCompact_ellipsoidalSet`,
  `Optimization.forall_mem_closedBall_inner_add_toEuclideanLin_le_iff`,
  `Optimization.forall_mem_ellipsoidalSet_inner_le_iff`, `Optimization.supportFun_ellipsoidalSet`.
- `Optimization.posSemidef_mul_transpose_self`,
  `Optimization.dotProduct_mul_transpose_self_mulVec`,
  `Optimization.map_inner_multivariateGaussian_mul_transpose_self`,
  `Optimization.gaussian_chance_le_iff_of_norm_ne_zero`, `Optimization.gaussian_chance_le_iff_socp`,
  `Optimization.gaussian_chance_le_iff_forall_closedBall`,
  `Optimization.gaussian_chance_le_iff_forall_ellipsoidalSet`,
  `Optimization.isMeasureJCCFeasible_multivariateGaussian_iff`,
  `Optimization.exists_closedBall_vacuous_not_gaussian_chance_of_half_lt`.

## References

* Baichuan Mo, Haris N. Koutsopoulos, Max Zuo-Jun Shen, Jinhua Zhao, *Robust Path
  Recommendations During Public Transit Disruptions Under Demand Uncertainty*, arXiv:2201.01437
  (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Matrix Set WithLp
open scoped InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### Galois and sign calculus of the standard normal quantile -/

private lemma continuous_cdf_stdNormal : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma strictMono_cdf_stdNormal : StrictMono (cdf (gaussianReal 0 1)) :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Infimum characterization $\Phi^{-1}(p) = \inf \{x \in \mathbb{R} \mid p \le \Phi(x)\}$ of the
standard normal quantile. -/
theorem stdNormalQuantile_eq_sInf (p : ℝ) :
    stdNormalQuantile p = sInf {x : ℝ | p ≤ cdf (gaussianReal 0 1) x} := by
  rw [stdNormalQuantile_eq_quantile, Measure.quantile_def]

/-- At nonpositive levels $p \le 0$, the standard normal quantile takes the real-infimum default
value $0$. -/
@[simp high, grind =]
theorem stdNormalQuantile_of_nonpos {p : ℝ} (hp : p ≤ 0) : stdNormalQuantile p = 0 := by
  rw [stdNormalQuantile_eq_quantile]; exact Measure.quantile_of_nonpos _ hp

/-- Above level $1$, the standard normal quantile takes the empty-set real-infimum default value
$0$. -/
@[simp high, grind =]
theorem stdNormalQuantile_of_one_lt {p : ℝ} (hp : 1 < p) : stdNormalQuantile p = 0 := by
  rw [stdNormalQuantile_eq_quantile]; exact Measure.quantile_of_one_lt _ hp

/-- At level $1$, the standard normal quantile equals $0$ because $\Phi(x) < 1$ for all
$x \in \mathbb{R}$. -/
@[simp high, grind =]
theorem stdNormalQuantile_one : stdNormalQuantile 1 = 0 := by
  rw [stdNormalQuantile_eq_sInf]
  have hempty : {x : ℝ | 1 ≤ cdf (gaussianReal 0 1) x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x).not_ge hx
  rw [hempty, Real.sInf_empty]

/-- **Galois characterization of the standard normal quantile.** For $p \in (0, 1)$ and
$x \in \mathbb{R}$, $\Phi^{-1}(p) \le x$ holds if and only if $p \le \Phi(x)$. -/
private theorem stdNormalQuantile_le_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} :
    stdNormalQuantile p ≤ x ↔ p ≤ cdf (gaussianReal 0 1) x := by
  rw [stdNormalQuantile_eq_quantile]; exact Measure.quantile_le_iff _ hp0 hp1

/-- Contrapositive Galois characterization: for $p \in (0, 1)$ and $x \in \mathbb{R}$,
$x < \Phi^{-1}(p)$ if and only if $\Phi(x) < p$. -/
private theorem lt_stdNormalQuantile_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} :
    x < stdNormalQuantile p ↔ cdf (gaussianReal 0 1) x < p := by
  rw [stdNormalQuantile_eq_quantile]; exact Measure.lt_quantile_iff _ hp0 hp1

/-- Monotonicity of the standard normal quantile on the open unit interval $(0, 1)$. -/
theorem monotoneOn_stdNormalQuantile : MonotoneOn stdNormalQuantile (Ioo 0 1) :=
  strictMonoOn_stdNormalQuantile.monotoneOn

/-- Strict upper-bound characterization: for $p \in (0, 1)$ and $x \in \mathbb{R}$,
$\Phi^{-1}(p) < x$ holds if and only if $p < \Phi(x)$. -/
private theorem stdNormalQuantile_lt_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} :
    stdNormalQuantile p < x ↔ p < cdf (gaussianReal 0 1) x := by
  rw [stdNormalQuantile_eq_quantile]
  exact Measure.quantile_lt_iff _ continuous_cdf_stdNormal
    (strictMono_cdf_stdNormal.strictMonoOn _) hp0 hp1

/-- Lower-bound characterization: for $p \in (0, 1)$ and $x \in \mathbb{R}$,
$x \le \Phi^{-1}(p)$ holds if and only if $\Phi(x) \le p$. -/
private theorem le_stdNormalQuantile_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} :
    x ≤ stdNormalQuantile p ↔ cdf (gaussianReal 0 1) x ≤ p := by
  simpa only [not_lt] using (stdNormalQuantile_lt_iff hp0 hp1 (x := x)).not

/-- Order-embedding strict comparison $\Phi^{-1}(p) < \Phi^{-1}(q) \iff p < q$ for
$p, q \in (0, 1)$. -/
theorem stdNormalQuantile_lt_stdNormalQuantile_iff {p q : ℝ} (hp : p ∈ Ioo 0 1)
    (hq : q ∈ Ioo 0 1) : stdNormalQuantile p < stdNormalQuantile q ↔ p < q :=
  strictMonoOn_stdNormalQuantile.lt_iff_lt hp hq

/-- Order-embedding comparison $\Phi^{-1}(p) \le \Phi^{-1}(q) \iff p \le q$ for
$p, q \in (0, 1)$. -/
theorem stdNormalQuantile_le_stdNormalQuantile_iff {p q : ℝ} (hp : p ∈ Ioo 0 1)
    (hq : q ∈ Ioo 0 1) : stdNormalQuantile p ≤ stdNormalQuantile q ↔ p ≤ q :=
  strictMonoOn_stdNormalQuantile.le_iff_le hp hq

/-- **Confidence-level nonnegativity characterization:** for $\varepsilon \in (0, 1)$,
$0 \le \Phi^{-1}(1 - \varepsilon)$ holds if and only if $\varepsilon \le 1 / 2$. -/
theorem stdNormalQuantile_one_sub_nonneg_iff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 ≤ stdNormalQuantile (1 - ε) ↔ ε ≤ 1 / 2 := by
  rw [← stdNormalQuantile_one_half, stdNormalQuantile_le_stdNormalQuantile_iff
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

/-- **Confidence-level positivity characterization:** for $\varepsilon \in (0, 1)$,
$0 < \Phi^{-1}(1 - \varepsilon)$ holds if and only if $\varepsilon < 1 / 2$. -/
theorem stdNormalQuantile_one_sub_pos_iff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < stdNormalQuantile (1 - ε) ↔ ε < 1 / 2 := by
  rw [← stdNormalQuantile_one_half, stdNormalQuantile_lt_stdNormalQuantile_iff
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

/-- **Confidence-level negativity characterization:** for $\varepsilon \in (0, 1)$,
$\Phi^{-1}(1 - \varepsilon) < 0$ holds if and only if $1 / 2 < \varepsilon$. -/
theorem stdNormalQuantile_one_sub_neg_iff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    stdNormalQuantile (1 - ε) < 0 ↔ 1 / 2 < ε := by
  rw [← stdNormalQuantile_one_half, stdNormalQuantile_lt_stdNormalQuantile_iff
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩]
  constructor <;> intro h <;> linarith

end ProbabilityTheory

namespace Optimization

/-! ### Euclidean ball support functions in real inner product spaces -/

section BallSupportFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When the radius $\rho < 0$, the closed ball $\overline{B}_2(0, \rho)$ in $E$ is empty and its
extended-real support function equals $-\infty$ everywhere. -/
theorem supportFun_closedBall_of_neg {ρ : ℝ} (hρ : ρ < 0) (y : E) :
    VariationalAnalysis.supportFun (innerₗ E) (Metric.closedBall (0 : E) ρ) y = ⊥ := by
  rw [Metric.closedBall_eq_empty.mpr hρ, VariationalAnalysis.supportFun_empty]

/-- For every nonnegative radius $\rho \ge 0$ and every direction $y \in E$, there exists a vector
$z \in \overline{B}_2(0, \rho)$ attaining $\langle z, y \rangle = \rho \|y\|$ (without any
nontriviality assumption on $E$). -/
theorem exists_mem_closedBall_inner_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (y : E) :
    ∃ z ∈ Metric.closedBall (0 : E) ρ, ⟪z, y⟫_ℝ = ρ * ‖y‖ := by
  by_cases hy : y = 0
  · refine ⟨0, Metric.mem_closedBall_self hρ, ?_⟩
    simp [hy]
  · have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    refine ⟨(ρ / ‖y‖) • y, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hρ (norm_nonneg y)), div_mul_cancel₀ ρ hny]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
        div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ ‖y‖ hny]

/-- **Support function of the closed Euclidean ball.** In any real inner product space $E$ and for
any radius $\rho \ge 0$ and direction $y \in E$,
$\sigma_{\overline{B}_2(0, \rho)}(y) = \rho \|y\|$. -/
theorem supportFun_closedBall {ρ : ℝ} (hρ : 0 ≤ ρ) (y : E) :
    VariationalAnalysis.supportFun (innerₗ E) (Metric.closedBall (0 : E) ρ) y =
      ((ρ * ‖y‖ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine (VariationalAnalysis.supportFun_le_iff (innerₗ E)).mpr fun z hz ↦ ?_
    rw [innerₗ_apply_apply, EReal.coe_le_coe_iff]
    exact (real_inner_le_norm z y).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg y))
  · obtain ⟨z, hz, hzy⟩ := exists_mem_closedBall_inner_eq hρ y
    have hle := VariationalAnalysis.le_supportFun (innerₗ E) hz y
    rwa [innerₗ_apply_apply, hzy] at hle

/-- **Closed-ball robust linear inequality.** For any radius $\rho \ge 0$, direction $y \in E$, and
threshold $b \in \mathbb{R}$, $\langle z, y \rangle \le b$ holds for all
$z \in \overline{B}_2(0, \rho)$ if and only if $\rho \|y\| \le b$. -/
theorem forall_mem_closedBall_inner_le_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (y : E) (b : ℝ) :
    (∀ z ∈ Metric.closedBall (0 : E) ρ, ⟪z, y⟫_ℝ ≤ b) ↔ ρ * ‖y‖ ≤ b := by
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨z, hz, hzy⟩ := exists_mem_closedBall_inner_eq hρ y
    exact hzy ▸ h z hz
  · exact ((real_inner_le_norm z y).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) (norm_nonneg y))).trans h

/-- **Divergence of the Legendre--Fenchel conjugate for $\{1, 0\}$-valued indicators.** Replacing
the characteristic indicator $\delta_S : E \to \{0, +\infty\}$ by the $\{1, 0\}$-valued membership
indicator $I^{\{1,0\}}_S(z) \in \{1, 0\} \subseteq \overline{\mathbb{R}}$ yields
$(I^{\{1,0\}}_S)^\star(y) = +\infty$ at every nonzero direction $y \in E$. -/
theorem fenchelConjugate_zeroOneIndicator_eq_top (S : Set E) {y : E} (hy : y ≠ 0) :
    TauCeti.fenchelConjugate (innerₗ E)
      (fun z ↦ by classical exact if z ∈ S then (1 : EReal) else 0) y = ⊤ := by
  set g : E → EReal := fun z ↦ by classical exact if z ∈ S then (1 : EReal) else 0
  have hyy : 0 < ⟪y, y⟫_ℝ := real_inner_self_pos.mpr hy
  have hbound : ∀ r : ℝ, (r : EReal) ≤ TauCeti.fenchelConjugate (innerₗ E) g y := by
    intro r
    let z : E := ((r + 1) / ⟪y, y⟫_ℝ) • y
    have hz_inner : innerₗ E z y = r + 1 := by
      rw [innerₗ_apply_apply, real_inner_smul_left, div_mul_cancel₀ _ hyy.ne']
    have hle : (r : EReal) ≤ (innerₗ E z y : EReal) - g z := by
      rw [hz_inner]
      dsimp only [g]
      split_ifs
      · rw [show ((1 : EReal)) = ((1 : ℝ) : EReal) from rfl, ← EReal.coe_sub, add_sub_cancel_right]
      · rw [sub_zero, EReal.coe_le_coe_iff]
        linarith
    exact hle.trans (TauCeti.sub_le_fenchelConjugate (innerₗ E) g z y)
  generalize hval : TauCeti.fenchelConjugate (innerₗ E) g y = u at hbound
  induction u with
  | bot => exact absurd (hbound 0) (by simp)
  | coe c =>
    have hc := hbound (c + 1)
    rw [EReal.coe_le_coe_iff] at hc
    linarith
  | top => rfl

end BallSupportFun

/-! ### Affine ellipsoidal uncertainty sets and robust counterparts -/

section EllipsoidalSetBasic

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **affine ellipsoidal uncertainty set**
$\mathcal{E}(\mu, D, \rho) := \{\mu + D z \mid z \in \overline{B}_2(0, \rho)\} \subseteq
\mathbb{R}^\kappa$ centered at the nominal vector $\mu$ with perturbation matrix
$D \in \mathbb{R}^{\kappa \times \iota}$ and Euclidean ball radius $\rho \in \mathbb{R}$. -/
noncomputable def ellipsoidalSet (μ : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (ρ : ℝ) :
    Set (EuclideanSpace ℝ κ) :=
  (fun z : EuclideanSpace ℝ ι ↦ μ + Matrix.toEuclideanLin D z) '' Metric.closedBall 0 ρ

/-- Definitional unfolding of `Optimization.ellipsoidalSet`. -/
theorem ellipsoidalSet_def (μ : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (ρ : ℝ) :
    ellipsoidalSet μ D ρ =
      (fun z : EuclideanSpace ℝ ι ↦ μ + Matrix.toEuclideanLin D z) '' Metric.closedBall 0 ρ :=
  (rfl)

/-- Membership characterization for `Optimization.ellipsoidalSet`: $\xi \in \mathcal{E}(\mu, D,
\rho)$ if and only if $\xi = \mu + D z$ for some $z \in \overline{B}_2(0, \rho)$. -/
@[simp, grind =] theorem mem_ellipsoidalSet_iff {μ ξ : EuclideanSpace ℝ κ} {D : Matrix κ ι ℝ}
    {ρ : ℝ} :
    ξ ∈ ellipsoidalSet μ D ρ ↔
      ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ, μ + Matrix.toEuclideanLin D z = ξ := by
  rw [ellipsoidalSet_def, Set.mem_image]

/-- When $\rho < 0$, the affine ellipsoidal uncertainty set $\mathcal{E}(\mu, D, \rho)$ is empty. -/
theorem ellipsoidalSet_of_neg {ρ : ℝ} (hρ : ρ < 0) (μ : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) :
    ellipsoidalSet μ D ρ = ∅ := by
  rw [ellipsoidalSet_def, Metric.closedBall_eq_empty.mpr hρ, Set.image_empty]

/-- At zero radius $\rho = 0$, $\mathcal{E}(\mu, D, 0)$ collapses to the singleton $\{\mu\}$. -/
@[simp] theorem ellipsoidalSet_zero_radius (μ : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) :
    ellipsoidalSet μ D 0 = {μ} := by
  rw [ellipsoidalSet_def, Metric.closedBall_zero, Set.image_singleton, map_zero, add_zero]

/-- For every nonnegative radius $\rho \ge 0$, the nominal center $\mu$ belongs to
$\mathcal{E}(\mu, D, \rho)$. -/
theorem self_mem_ellipsoidalSet_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (μ : EuclideanSpace ℝ κ)
    (D : Matrix κ ι ℝ) : μ ∈ ellipsoidalSet μ D ρ :=
  mem_ellipsoidalSet_iff.mpr ⟨0, Metric.mem_closedBall_self hρ, by simp⟩

/-- The affine ellipsoidal uncertainty set $\mathcal{E}(\mu, D, \rho)$ is nonempty if and only if
$\rho \ge 0$. -/
theorem ellipsoidalSet_nonempty_iff {μ : EuclideanSpace ℝ κ} {D : Matrix κ ι ℝ} {ρ : ℝ} :
    (ellipsoidalSet μ D ρ).Nonempty ↔ 0 ≤ ρ := by
  rw [ellipsoidalSet_def, Set.image_nonempty, Metric.nonempty_closedBall]

/-- Every affine ellipsoidal uncertainty set $\mathcal{E}(\mu, D, \rho)$ is convex. -/
theorem convex_ellipsoidalSet (μ : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (ρ : ℝ) :
    Convex ℝ (ellipsoidalSet μ D ρ) := by
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  refine mem_ellipsoidalSet_iff.mpr
    ⟨a • z₁ + b • z₂, convex_closedBall (0 : EuclideanSpace ℝ ι) ρ hz₁ hz₂ ha hb hab, ?_⟩
  calc μ + Matrix.toEuclideanLin D (a • z₁ + b • z₂)
      = (a + b) • μ + (a • Matrix.toEuclideanLin D z₁ + b • Matrix.toEuclideanLin D z₂) := by
          rw [hab, one_smul, map_add, map_smul, map_smul]
    _ = a • (μ + Matrix.toEuclideanLin D z₁) + b • (μ + Matrix.toEuclideanLin D z₂) := by
          rw [add_smul, smul_add, smul_add]
          abel

/-- Monotonicity of $\mathcal{E}(\mu, D, \rho)$ in the radius parameter $\rho$. -/
theorem ellipsoidalSet_mono {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (μ : EuclideanSpace ℝ κ)
    (D : Matrix κ ι ℝ) : ellipsoidalSet μ D ρ₁ ⊆ ellipsoidalSet μ D ρ₂ := by
  rw [ellipsoidalSet_def, ellipsoidalSet_def]
  exact Set.image_mono (Metric.closedBall_subset_closedBall hρ)

end EllipsoidalSetBasic

section EllipsoidalSetTopology

variable {κ ι : Type*} [Finite κ] [Fintype ι] [DecidableEq ι]

/-- Every affine ellipsoidal uncertainty set $\mathcal{E}(\mu, D, \rho)$ is compact in
$\mathbb{R}^\kappa$. -/
theorem isCompact_ellipsoidalSet (μ : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (ρ : ℝ) :
    IsCompact (ellipsoidalSet μ D ρ) := by
  have := Fintype.ofFinite κ
  rw [ellipsoidalSet_def]
  have hcont : Continuous (fun z : EuclideanSpace ℝ ι ↦ μ + Matrix.toEuclideanLin D z) :=
    continuous_const.add (Matrix.toEuclideanLin D).continuous_of_finiteDimensional
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ ι) ρ).image hcont

/-- Every affine ellipsoidal uncertainty set $\mathcal{E}(\mu, D, \rho)$ is closed in
$\mathbb{R}^\kappa$. -/
theorem isClosed_ellipsoidalSet (μ : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (ρ : ℝ) :
    IsClosed (ellipsoidalSet μ D ρ) :=
  (isCompact_ellipsoidalSet μ D ρ).isClosed

end EllipsoidalSetTopology

section EllipsoidalRobustCounterpart

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_right (D : Matrix κ ι ℝ) (w : EuclideanSpace ℝ κ)
    (z : EuclideanSpace ℝ ι) :
    ⟪w, Matrix.toEuclideanLin D z⟫_ℝ = ⟪z, Matrix.toEuclideanLin Dᵀ w⟫_ℝ := by
  have hadj : Matrix.toEuclideanLin Dᵀ = (Matrix.toEuclideanLin D).adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint D
  rw [← LinearMap.adjoint_inner_left, ← hadj, real_inner_comm]

/-- **Closed-ball affine robust counterpart.** For $\rho \ge 0$, $\mu, w \in \mathbb{R}^\kappa$,
$D \in \mathbb{R}^{\kappa \times \iota}$, and $b \in \mathbb{R}$, the perturbed linear inequality
$\langle w, \mu + D z \rangle \le b$ holds for all $z \in \overline{B}_2(0, \rho)$ if and only if
the second-order cone inequality $\langle w, \mu \rangle + \rho \|D^{\mathsf{T}} w\|_2 \le b$
holds. -/
theorem forall_mem_closedBall_inner_add_toEuclideanLin_le_iff {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μ w : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (b : ℝ) :
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ,
      ⟪w, μ + Matrix.toEuclideanLin D z⟫_ℝ ≤ b) ↔
      ⟪w, μ⟫_ℝ + ρ * ‖Matrix.toEuclideanLin Dᵀ w‖ ≤ b := by
  have hpoint : ∀ z : EuclideanSpace ℝ ι,
      (⟪w, μ + Matrix.toEuclideanLin D z⟫_ℝ ≤ b) ↔
        ⟪z, Matrix.toEuclideanLin Dᵀ w⟫_ℝ ≤ b - ⟪w, μ⟫_ℝ := fun z ↦ by
    rw [inner_add_right, inner_toEuclideanLin_right, ← le_sub_iff_add_le']
  simp_rw [hpoint]
  rw [forall_mem_closedBall_inner_le_iff hρ (Matrix.toEuclideanLin Dᵀ w) (b - ⟪w, μ⟫_ℝ),
    le_sub_iff_add_le']

/-- **Ellipsoidal robust counterpart.** For $\rho \ge 0$, $\mu, w \in \mathbb{R}^\kappa$,
$D \in \mathbb{R}^{\kappa \times \iota}$, and $b \in \mathbb{R}$, the robust linear inequality
$\langle w, \xi \rangle \le b$ holds for all $\xi \in \mathcal{E}(\mu, D, \rho)$ if and only if
$\langle w, \mu \rangle + \rho \|D^{\mathsf{T}} w\|_2 \le b$. -/
theorem forall_mem_ellipsoidalSet_inner_le_iff {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μ w : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (b : ℝ) :
    (∀ ξ ∈ ellipsoidalSet μ D ρ, ⟪w, ξ⟫_ℝ ≤ b) ↔
      ⟪w, μ⟫_ℝ + ρ * ‖Matrix.toEuclideanLin Dᵀ w‖ ≤ b := by
  rw [ellipsoidalSet_def, Set.forall_mem_image]
  exact forall_mem_closedBall_inner_add_toEuclideanLin_le_iff hρ μ w D b

/-- For $\rho \ge 0$, the extended-real support function of $\mathcal{E}(\mu, D, \rho)$ at
$w \in \mathbb{R}^\kappa$ equals $\langle w, \mu \rangle + \rho \|D^{\mathsf{T}} w\|_2$. -/
theorem supportFun_ellipsoidalSet {ρ : ℝ} (hρ : 0 ≤ ρ) (μ w : EuclideanSpace ℝ κ)
    (D : Matrix κ ι ℝ) :
    VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ κ)) (ellipsoidalSet μ D ρ) w =
      ((⟪w, μ⟫_ℝ + ρ * ‖Matrix.toEuclideanLin Dᵀ w‖ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine (VariationalAnalysis.supportFun_le_iff (innerₗ (EuclideanSpace ℝ κ))).mpr fun ξ hξ ↦ ?_
    rw [innerₗ_apply_apply, real_inner_comm, EReal.coe_le_coe_iff]
    exact (forall_mem_ellipsoidalSet_inner_le_iff hρ μ w D _).mpr le_rfl ξ hξ
  · obtain ⟨z, hz, hzw⟩ := exists_mem_closedBall_inner_eq hρ (Matrix.toEuclideanLin Dᵀ w)
    have hmem : μ + Matrix.toEuclideanLin D z ∈ ellipsoidalSet μ D ρ :=
      mem_ellipsoidalSet_iff.mpr ⟨z, hz, rfl⟩
    have hle := VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ κ)) hmem w
    rwa [innerₗ_apply_apply, real_inner_comm, inner_add_right, inner_toEuclideanLin_right, hzw]
      at hle

end EllipsoidalRobustCounterpart

/-- When $\rho < 0$, the support function of $\mathcal{E}(\mu, D, \rho)$ equals $-\infty$. -/
theorem supportFun_ellipsoidalSet_of_neg {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : ρ < 0) (μ w : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) :
    VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ κ)) (ellipsoidalSet μ D ρ) w = ⊥ := by
  rw [ellipsoidalSet_of_neg hρ, VariationalAnalysis.supportFun_empty]

/-! ### Multivariate Gaussian linear chance constraints -/

section FactoredCovariance

variable {κ ι : Type*}

/-- Every factored real matrix $D D^{\mathsf{T}}$ ($D \in \mathbb{R}^{\kappa \times \iota}$) is
symmetric positive semidefinite. -/
theorem posSemidef_mul_transpose_self [Finite κ] [Fintype ι] (D : Matrix κ ι ℝ) :
    (D * Dᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose D

/-- **Factored covariance quadratic form.** For $D \in \mathbb{R}^{\kappa \times \iota}$ and
$w \in \mathbb{R}^\kappa$, $w^{\mathsf{T}} (D D^{\mathsf{T}}) w = \|D^{\mathsf{T}} w\|_2^2$. -/
theorem dotProduct_mul_transpose_self_mulVec [Fintype κ] [DecidableEq κ] [Fintype ι]
    (D : Matrix κ ι ℝ) (w : EuclideanSpace ℝ κ) :
    (ofLp w) ⬝ᵥ (D * Dᵀ) *ᵥ (ofLp w) = ‖Matrix.toEuclideanLin Dᵀ w‖ ^ 2 := by
  have hlin : ofLp (Matrix.toEuclideanLin Dᵀ w) = Dᵀ *ᵥ ofLp w := by
    ext i
    simp [Matrix.toLpLin_apply]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    EuclideanSpace.real_norm_sq_eq, hlin]
  simp [dotProduct, sq]

end FactoredCovariance

section GaussianChance

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ]

/-- **Univariate projection of a multivariate Gaussian measure.** For any positive semidefinite
covariance matrix $S \in \mathbb{R}^{\kappa \times \kappa}$, pushing
$\mathcal{N}(\mu, S)$ forward along $\xi \mapsto \langle w, \xi \rangle$ yields the univariate
Gaussian measure $\mathcal{N}(\langle w, \mu \rangle, w^{\mathsf{T}} S w)$. -/
theorem map_inner_multivariateGaussian {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (μ w : EuclideanSpace ℝ κ) :
    (ProbabilityTheory.multivariateGaussian μ S).map (fun ξ : EuclideanSpace ℝ κ ↦ ⟪w, ξ⟫_ℝ) =
      ProbabilityTheory.gaussianReal ⟪w, μ⟫_ℝ ((ofLp w) ⬝ᵥ S *ᵥ (ofLp w)).toNNReal := by
  let P := ProbabilityTheory.multivariateGaussian μ S
  let L : StrongDual ℝ (EuclideanSpace ℝ κ) := innerSL ℝ w
  have hL : (fun ξ : EuclideanSpace ℝ κ ↦ ⟪w, ξ⟫_ℝ) = L := funext fun ξ ↦
    (innerSL_apply_apply ℝ w ξ).symm
  have hmean : ∫ ξ, L ξ ∂P = ⟪w, μ⟫_ℝ := by
    rw [L.integral_comp_id_comm ProbabilityTheory.IsGaussian.integrable_id,
      ProbabilityTheory.integral_id_multivariateGaussian]
    exact innerSL_apply_apply ℝ w μ
  have hvar : ProbabilityTheory.variance L P = (ofLp w) ⬝ᵥ S *ᵥ (ofLp w) := by
    change ProbabilityTheory.variance (fun ξ : EuclideanSpace ℝ κ ↦ ⟪w, ξ⟫_ℝ) P = _
    rw [← ProbabilityTheory.covarianceBilin_self ProbabilityTheory.IsGaussian.memLp_two_id w,
      ProbabilityTheory.covarianceBilin_multivariateGaussian hS w w]
  rw [hL, ProbabilityTheory.IsGaussian.map_eq_gaussianReal L, hmean, hvar]

section FactoredGaussianChance

variable [Fintype ι]

/-- **Univariate projection for factored covariance $\Sigma = D D^{\mathsf{T}}$.** Pushing
$\mathcal{N}(\mu, D D^{\mathsf{T}})$ forward along $\xi \mapsto \langle w, \xi \rangle$ yields the
univariate Gaussian measure $\mathcal{N}(\langle w, \mu \rangle, \|D^{\mathsf{T}} w\|_2^2)$. -/
theorem map_inner_multivariateGaussian_mul_transpose_self (μ w : EuclideanSpace ℝ κ)
    (D : Matrix κ ι ℝ) :
    (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ)).map
      (fun ξ : EuclideanSpace ℝ κ ↦ ⟪w, ξ⟫_ℝ) =
      ProbabilityTheory.gaussianReal ⟪w, μ⟫_ℝ (‖Matrix.toEuclideanLin Dᵀ w‖ ^ 2).toNNReal := by
  rw [map_inner_multivariateGaussian (posSemidef_mul_transpose_self D) μ w,
    dotProduct_mul_transpose_self_mulVec D w]

/-- Exact evaluation of $\mathbb{P}(\langle w, \xi \rangle \le b)$ under
$\mathbb{P} = \mathcal{N}(\mu, D D^{\mathsf{T}})$ via the univariate Gaussian cdf. -/
theorem multivariateGaussian_real_inner_le_eq_cdf (μ w : EuclideanSpace ℝ κ)
    (D : Matrix κ ι ℝ) (b : ℝ) :
    (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ)).real {ξ | ⟪w, ξ⟫_ℝ ≤ b} =
      ProbabilityTheory.cdf
        (ProbabilityTheory.gaussianReal ⟪w, μ⟫_ℝ (‖Matrix.toEuclideanLin Dᵀ w‖ ^ 2).toNNReal)
        b := by
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ κ ↦ ⟪w, ξ⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  rw [ProbabilityTheory.cdf_eq_real, ← map_inner_multivariateGaussian_mul_transpose_self μ w D,
    map_measureReal_apply hmeas measurableSet_Iic]
  rfl

/-- **Nondegenerate Gaussian linear chance constraint equivalence across all confidence levels.**
Whenever $\|D^{\mathsf{T}} w\|_2 \ne 0$ and $\varepsilon \in (0, 1)$,
$\mathbb{P}(\langle w, \xi \rangle \le b) \ge 1 - \varepsilon$ under
$\mathbb{P} = \mathcal{N}(\mu, D D^{\mathsf{T}})$ holds if and only if
$\langle w, \mu \rangle + \Phi^{-1}(1 - \varepsilon) \|D^{\mathsf{T}} w\|_2 \le b$. -/
theorem gaussian_chance_le_iff_of_norm_ne_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {w : EuclideanSpace ℝ κ} {D : Matrix κ ι ℝ} (hw : ‖Matrix.toEuclideanLin Dᵀ w‖ ≠ 0)
    (μ : EuclideanSpace ℝ κ) (b : ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ)).real {ξ | ⟪w, ξ⟫_ℝ ≤ b} ↔
      ⟪w, μ⟫_ℝ + ProbabilityTheory.stdNormalQuantile (1 - ε) *
        ‖Matrix.toEuclideanLin Dᵀ w‖ ≤ b := by
  set σ : ℝ := ‖Matrix.toEuclideanLin Dᵀ w‖
  have hσ_pos : 0 < σ := lt_of_le_of_ne (norm_nonneg _) hw.symm
  have hv_ne : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ_pos)).ne'
  have hsqrt : √(((σ ^ 2).toNNReal : ℝ)) = σ := by
    rw [Real.coe_toNNReal _ (sq_nonneg σ), Real.sqrt_sq hσ_pos.le]
  rw [multivariateGaussian_real_inner_le_eq_cdf,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hv_ne b, hsqrt,
    ← ProbabilityTheory.stdNormalQuantile_le_iff (by linarith) (by linarith),
    le_div_iff₀ hσ_pos, le_sub_iff_add_le']

/-- **Unconditional high-confidence SOCP equivalence ($\varepsilon \in (0, 1/2]$).** For every
$\varepsilon \in (0, 1/2]$ and arbitrary $\mu, w \in \mathbb{R}^\kappa$,
$D \in \mathbb{R}^{\kappa \times \iota}$, and $b \in \mathbb{R}$ (including $D^{\mathsf{T}} w = 0$),
$\mathbb{P}(\langle w, \xi \rangle \le b) \ge 1 - \varepsilon$ holds if and only if
$\langle w, \mu \rangle + \Phi^{-1}(1 - \varepsilon) \|D^{\mathsf{T}} w\|_2 \le b$. -/
theorem gaussian_chance_le_iff_socp {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (μ w : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (b : ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ)).real {ξ | ⟪w, ξ⟫_ℝ ≤ b} ↔
      ⟪w, μ⟫_ℝ + ProbabilityTheory.stdNormalQuantile (1 - ε) *
        ‖Matrix.toEuclideanLin Dᵀ w‖ ≤ b := by
  have hε1 : ε < 1 := lt_of_le_of_lt hε_half (by norm_num)
  by_cases hw : ‖Matrix.toEuclideanLin Dᵀ w‖ = 0
  · rw [multivariateGaussian_real_inner_le_eq_cdf, hw]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero,
      mul_zero, add_zero, TauCeti.Probability.cdf_gaussianReal_zero]
    by_cases hmb : ⟪w, μ⟫_ℝ ≤ b <;> simp only [hmb, ↓reduceIte, iff_true, iff_false] <;> linarith
  · exact gaussian_chance_le_iff_of_norm_ne_zero hε0 hε1 hw μ b

/-- **Unconditional high-confidence closed-ball robust equivalence ($\varepsilon \in (0, 1/2]$).**
For every $\varepsilon \in (0, 1/2]$ and arbitrary $\mu, w \in \mathbb{R}^\kappa$,
$D \in \mathbb{R}^{\kappa \times \iota}$, and $b \in \mathbb{R}$,
$\mathbb{P}(\langle w, \xi \rangle \le b) \ge 1 - \varepsilon$ holds if and only if
$\forall z \in \overline{B}_2(0, \Phi^{-1}(1 - \varepsilon)),\; \langle w, \mu + D z \rangle \le
b$. -/
theorem gaussian_chance_le_iff_forall_closedBall [DecidableEq ι] {ε : ℝ} (hε0 : 0 < ε)
    (hε_half : ε ≤ 1 / 2) (μ w : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (b : ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ)).real {ξ | ⟪w, ξ⟫_ℝ ≤ b} ↔
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι)
        (ProbabilityTheory.stdNormalQuantile (1 - ε)),
        ⟪w, μ + Matrix.toEuclideanLin D z⟫_ℝ ≤ b := by
  have hρ : 0 ≤ ProbabilityTheory.stdNormalQuantile (1 - ε) :=
    (ProbabilityTheory.stdNormalQuantile_one_sub_nonneg_iff hε0
      (lt_of_le_of_lt hε_half (by norm_num))).mpr hε_half
  rw [gaussian_chance_le_iff_socp hε0 hε_half μ w D b,
    forall_mem_closedBall_inner_add_toEuclideanLin_le_iff hρ μ w D b]

/-- **Unconditional high-confidence ellipsoidal robust equivalence ($\varepsilon \in (0, 1/2]$).**
For every $\varepsilon \in (0, 1/2]$ and arbitrary $\mu, w \in \mathbb{R}^\kappa$,
$D \in \mathbb{R}^{\kappa \times \iota}$, and $b \in \mathbb{R}$,
$\mathbb{P}(\langle w, \xi \rangle \le b) \ge 1 - \varepsilon$ holds if and only if
$\forall \xi \in \mathcal{E}(\mu, D, \Phi^{-1}(1 - \varepsilon)),\; \langle w, \xi \rangle \le
b$. -/
theorem gaussian_chance_le_iff_forall_ellipsoidalSet [DecidableEq ι] {ε : ℝ} (hε0 : 0 < ε)
    (hε_half : ε ≤ 1 / 2) (μ w : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ) (b : ℝ) :
    1 - ε ≤ (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ)).real {ξ | ⟪w, ξ⟫_ℝ ≤ b} ↔
      ∀ ξ ∈ ellipsoidalSet μ D (ProbabilityTheory.stdNormalQuantile (1 - ε)), ⟪w, ξ⟫_ℝ ≤ b := by
  have hρ : 0 ≤ ProbabilityTheory.stdNormalQuantile (1 - ε) :=
    (ProbabilityTheory.stdNormalQuantile_one_sub_nonneg_iff hε0
      (lt_of_le_of_lt hε_half (by norm_num))).mpr hε_half
  rw [gaussian_chance_le_iff_socp hε0 hε_half μ w D b,
    forall_mem_ellipsoidalSet_inner_le_iff hρ μ w D b]

/-- **Bridge from `ChanceConstrained.IsMeasureJCCFeasible` ($m = 1$) to the SOCP inequality.**
For $g_0(x, \xi) = \langle w(x), \xi \rangle - b(x) \le 0$ under
$\mathcal{N}(\mu, D D^{\mathsf{T}})$ with $\varepsilon \in (0, 1/2]$, measure-theoretic JCC
feasibility is equivalent to the deterministic SOCP inequality. -/
theorem isMeasureJCCFeasible_multivariateGaussian_iff {X : Type*} {ε : ℝ} (hε0 : 0 < ε)
    (hε_half : ε ≤ 1 / 2) (μ : EuclideanSpace ℝ κ) (D : Matrix κ ι ℝ)
    (w : X → EuclideanSpace ℝ κ) (b : X → ℝ) (x : X) :
    ChanceConstrained.IsMeasureJCCFeasible
        (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ))
        (fun _ : Fin 1 ↦ fun x ξ ↦ ⟪w x, ξ⟫_ℝ - b x) ε x ↔
      ⟪w x, μ⟫_ℝ + ProbabilityTheory.stdNormalQuantile (1 - ε) *
        ‖Matrix.toEuclideanLin Dᵀ (w x)‖ ≤ b x := by
  rw [ChanceConstrained.isMeasureJCCFeasible_fin_one_iff]
  have hevent : {ξ : EuclideanSpace ℝ κ | ⟪w x, ξ⟫_ℝ - b x ≤ 0} = {ξ | ⟪w x, ξ⟫_ℝ ≤ b x} :=
    Set.ext fun _ ↦ sub_nonpos
  rw [hevent]
  exact gaussian_chance_le_iff_socp hε0 hε_half μ (w x) D (b x)

/-- **Bridge from `ChanceConstrained.IsMeasureJCCFeasible` ($m = 1$) to ellipsoidal robustness.**
For $\varepsilon \in (0, 1/2]$, feasibility of $g_0(x, \xi) = \langle w(x), \xi \rangle - b(x) \le
0$ under $\mathcal{N}(\mu, D D^{\mathsf{T}})$ is equivalent to robust feasibility over
$\mathcal{E}(\mu, D, \Phi^{-1}(1 - \varepsilon))$. -/
theorem isMeasureJCCFeasible_multivariateGaussian_iff_forall_ellipsoidalSet [DecidableEq ι]
    {X : Type*} {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) (μ : EuclideanSpace ℝ κ)
    (D : Matrix κ ι ℝ) (w : X → EuclideanSpace ℝ κ) (b : X → ℝ) (x : X) :
    ChanceConstrained.IsMeasureJCCFeasible
        (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ))
        (fun _ : Fin 1 ↦ fun x ξ ↦ ⟪w x, ξ⟫_ℝ - b x) ε x ↔
      ∀ ξ ∈ ellipsoidalSet μ D (ProbabilityTheory.stdNormalQuantile (1 - ε)),
        ⟪w x, ξ⟫_ℝ ≤ b x := by
  have hρ : 0 ≤ ProbabilityTheory.stdNormalQuantile (1 - ε) :=
    (ProbabilityTheory.stdNormalQuantile_one_sub_nonneg_iff hε0
      (lt_of_le_of_lt hε_half (by norm_num))).mpr hε_half
  rw [isMeasureJCCFeasible_multivariateGaussian_iff hε0 hε_half μ D w b x,
    forall_mem_ellipsoidalSet_inner_le_iff hρ μ (w x) D (b x)]

end FactoredGaussianChance

/-- **Sharpness of $\varepsilon \le 1 / 2$ for the closed-ball robust equivalence.** For every low
confidence level $1 - \varepsilon \in (0, 1/2)$ ($\varepsilon \in (1/2, 1)$) on a nonempty index
set $\kappa$, there exist $\mu, w \in \mathbb{R}^\kappa$, a positive definite perturbation matrix
$D \in \mathbb{R}^{\kappa \times \kappa}$, and $b \in \mathbb{R}$ for which
$\forall z \in \overline{B}_2(0, \Phi^{-1}(1 - \varepsilon)),\; \langle w, \mu + D z \rangle \le b$
holds vacuously while $\mathbb{P}(\langle w, \xi \rangle \le b) \ge 1 - \varepsilon$ fails. -/
theorem exists_closedBall_vacuous_not_gaussian_chance_of_half_lt [Nonempty κ] {ε : ℝ}
    (hε_half : 1 / 2 < ε) (hε1 : ε < 1) :
    ∃ (μ w : EuclideanSpace ℝ κ) (D : Matrix κ κ ℝ) (b : ℝ),
      D.PosDef ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ κ)
        (ProbabilityTheory.stdNormalQuantile (1 - ε)),
        ⟪w, μ + Matrix.toEuclideanLin D z⟫_ℝ ≤ b) ∧
      ¬ (1 - ε ≤ (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ)).real
        {ξ | ⟪w, ξ⟫_ℝ ≤ b}) := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hε0 : 0 < ε := by linarith
  have hq_neg : ProbabilityTheory.stdNormalQuantile (1 - ε) < 0 :=
    (ProbabilityTheory.stdNormalQuantile_one_sub_neg_iff hε0 hε1).mpr hε_half
  let w : EuclideanSpace ℝ κ := EuclideanSpace.basisFun κ ℝ i₀
  have h1w : Matrix.toEuclideanLin (1 : Matrix κ κ ℝ)ᵀ w = w := by rw [Matrix.transpose_one]; simp
  have h1w_norm : ‖Matrix.toEuclideanLin (1 : Matrix κ κ ℝ)ᵀ w‖ = 1 := by
    rw [h1w, (EuclideanSpace.basisFun κ ℝ).orthonormal.1 i₀]
  refine ⟨0, w, 1, ProbabilityTheory.stdNormalQuantile (1 - ε) - 1, Matrix.PosDef.one, ?_, ?_⟩
  · rw [Metric.closedBall_eq_empty.mpr hq_neg]
    exact fun _ hz ↦ False.elim hz
  · rw [gaussian_chance_le_iff_of_norm_ne_zero hε0 hε1 (by rw [h1w_norm]; exact one_ne_zero),
      inner_zero_right, zero_add, h1w_norm, mul_one]
    linarith

/-- **Sharpness of $\varepsilon \le 1 / 2$ for the ellipsoidal robust equivalence.** Whenever
$\varepsilon \in (1/2, 1)$ and $\kappa$ is nonempty, there exist $\mu, w \in \mathbb{R}^\kappa$, a
positive definite matrix $D \in \mathbb{R}^{\kappa \times \kappa}$, and $b \in \mathbb{R}$ such
that $\mathcal{E}(\mu, D, \Phi^{-1}(1 - \varepsilon))$ satisfies $\langle w, \xi \rangle \le b$
vacuously while $\mathbb{P}(\langle w, \xi \rangle \le b) < 1 - \varepsilon$. -/
theorem exists_ellipsoidalSet_vacuous_not_gaussian_chance_of_half_lt [Nonempty κ] {ε : ℝ}
    (hε_half : 1 / 2 < ε) (hε1 : ε < 1) :
    ∃ (μ w : EuclideanSpace ℝ κ) (D : Matrix κ κ ℝ) (b : ℝ),
      D.PosDef ∧
      (∀ ξ ∈ ellipsoidalSet μ D (ProbabilityTheory.stdNormalQuantile (1 - ε)), ⟪w, ξ⟫_ℝ ≤ b) ∧
      ¬ (1 - ε ≤ (ProbabilityTheory.multivariateGaussian μ (D * Dᵀ)).real
        {ξ | ⟪w, ξ⟫_ℝ ≤ b}) := by
  obtain ⟨μ, w, D, b, hD, hball, hnot⟩ :=
    exists_closedBall_vacuous_not_gaussian_chance_of_half_lt (κ := κ) hε_half hε1
  refine ⟨μ, w, D, b, hD, ?_, hnot⟩
  rw [ellipsoidalSet_def, Set.forall_mem_image]
  exact hball

end GaussianChance

end Optimization
