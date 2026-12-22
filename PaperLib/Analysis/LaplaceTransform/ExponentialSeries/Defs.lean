module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Dual

/-!
# Exponential-Linear Dirichlet Series: Summability, Holomorphicity, and Identity Principles

This module introduces Banach-space-valued exponential-linear Dirichlet series with secular modes
$e^{-\mu_k z} (c_k + z \bullet d_k)$ over $\mathbb{C}$ and $\mathbb{R}$, defines half-plane normal
summability (`IsHalfPlaneSummable`), establishes sign-free Weierstrass majorants on bounded
vertical strips, proves right-half-plane complex differentiability, analyticity, and positive
half-line continuity, and derives complex and real Banach-space identity principles from pointwise
or Lebesgue-almost-everywhere vanishing on $(a, b) \subseteq (0, \infty)$.

## Main declarations

- `IsHalfPlaneSummable`: normal summability of
  $(\Vert c_k \Vert + \Vert d_k \Vert) e^{-\delta \mu_k}$ for every $\delta > 0$.
- `expLinearSeriesTerm`, `expLinearSeries`: complexified exponential-linear Dirichlet series
  $\sum_{k=0}^\infty e^{-\mu_k z} (c_k + z \bullet d_k)$.
- `realExpLinearSeriesTerm`, `realExpLinearSeries`: real-variable exponential-linear Dirichlet
  series $\sum_{k=0}^\infty e^{-\mu_k t} (c_k + t \bullet d_k)$.
- `exp_neg_mul_le_add_of_mem_Icc`, `IsHalfPlaneSummable.summable_strip_majorant`: sign-free
  two-endpoint exponential bound and Weierstrass strip majorant summability.
- `IsHalfPlaneSummable.differentiableOn_expLinearSeries`,
  `IsHalfPlaneSummable.analyticOnNhd_expLinearSeries`,
  `IsHalfPlaneSummable.continuousOn_realExpLinearSeries`: right-half-plane holomorphicity and
  analyticity, and continuity on $(0, \infty)$.
- `IsHalfPlaneSummable.expLinearSeries_eq_zero_of_eqOn_Ioo`,
  `IsHalfPlaneSummable.expLinearSeries_eq_zero_of_ae_eq_zero_Ioo`,
  `IsHalfPlaneSummable.realExpLinearSeries_eq_zero_of_eqOn_Ioo`,
  `IsHalfPlaneSummable.realExpLinearSeries_eq_zero_of_ae_eq_zero_Ioo`: complex and real Banach-space
  identity principles from pointwise or Lebesgue-almost-everywhere vanishing on
  $(a, b) \subseteq (0, \infty)$.
-/

@[expose] public section

section ExponentialLinearSeries

/-- The $k$-th complexified exponential-linear mode $e^{-\mu_k z} (c_k + z \bullet d_k)$ in a
module $E$ over $\mathbb{C}$. -/
noncomputable def expLinearSeriesTerm {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) (z : ℂ) : E :=
  Complex.exp (-(μ k : ℂ) * z) • (c k + z • d k)

/-- Function-level unfolding of `expLinearSeriesTerm`. -/
lemma expLinearSeriesTerm_def {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) :
    expLinearSeriesTerm μ c d =
      fun k z ↦ Complex.exp (-(μ k : ℂ) * z) • (c k + z • d k) :=
  (rfl)

/-- Pointwise unfolding of `expLinearSeriesTerm`. -/
@[simp, grind =]
lemma expLinearSeriesTerm_apply {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) (z : ℂ) :
    expLinearSeriesTerm μ c d k z = Complex.exp (-(μ k : ℂ) * z) • (c k + z • d k) :=
  (rfl)

/-- `expLinearSeriesTerm` vanishes for the zero coefficient pair. -/
lemma expLinearSeriesTerm_zero {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (k : ℕ) (z : ℂ) :
    expLinearSeriesTerm μ (0 : ℕ → E) (0 : ℕ → E) k z = 0 := by
  simp

/-- Complex scalar homogeneity of `expLinearSeriesTerm` in the coefficient pair $(c, d)$. -/
lemma expLinearSeriesTerm_smul {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (a : ℂ) (c d : ℕ → E) (k : ℕ) (z : ℂ) :
    expLinearSeriesTerm μ (a • c) (a • d) k z = a • expLinearSeriesTerm μ c d k z := by
  simp only [expLinearSeriesTerm_apply, Pi.smul_apply, ← smul_add, smul_comm _ a]

/-- The complexified exponential-linear Dirichlet series
$\sum_{k=0}^\infty e^{-\mu_k z} (c_k + z \bullet d_k)$ in a topological module $E$ over
$\mathbb{C}$. -/
noncomputable def expLinearSeries {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (z : ℂ) : E :=
  ∑' k : ℕ, expLinearSeriesTerm μ c d k z

/-- Function-level unfolding of `expLinearSeries`. -/
lemma expLinearSeries_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) :
    expLinearSeries μ c d = fun z ↦ ∑' k : ℕ, expLinearSeriesTerm μ c d k z :=
  (rfl)

/-- Pointwise unfolding of `expLinearSeries` as a topological series over `ℕ`. -/
@[simp, grind =]
lemma expLinearSeries_apply {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (z : ℂ) :
    expLinearSeries μ c d z = ∑' k : ℕ, expLinearSeriesTerm μ c d k z :=
  (rfl)

/-- `expLinearSeries` vanishes for the zero coefficient pair. -/
lemma expLinearSeries_zero {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    (μ : ℕ → ℝ) (z : ℂ) :
    expLinearSeries μ (0 : ℕ → E) (0 : ℕ → E) z = 0 := by
  simp

/-- The $k$-th real-variable exponential-linear mode $e^{-\mu_k t} (c_k + t \bullet d_k)$ in a
module $E$ over $\mathbb{R}$. -/
noncomputable def realExpLinearSeriesTerm {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) (t : ℝ) : E :=
  Real.exp (-μ k * t) • (c k + t • d k)

/-- Function-level unfolding of `realExpLinearSeriesTerm`. -/
lemma realExpLinearSeriesTerm_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) :
    realExpLinearSeriesTerm μ c d = fun k t ↦ Real.exp (-μ k * t) • (c k + t • d k) :=
  (rfl)

/-- Pointwise unfolding of `realExpLinearSeriesTerm`. -/
@[simp, grind =]
lemma realExpLinearSeriesTerm_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) (t : ℝ) :
    realExpLinearSeriesTerm μ c d k t = Real.exp (-μ k * t) • (c k + t • d k) :=
  (rfl)

/-- `realExpLinearSeriesTerm` vanishes for the zero coefficient pair. -/
lemma realExpLinearSeriesTerm_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    realExpLinearSeriesTerm μ (0 : ℕ → E) (0 : ℕ → E) k t = 0 := by
  simp

/-- Real scalar homogeneity of `realExpLinearSeriesTerm` in the coefficient pair $(c, d)$. -/
lemma realExpLinearSeriesTerm_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (a : ℝ) (c d : ℕ → E) (k : ℕ) (t : ℝ) :
    realExpLinearSeriesTerm μ (a • c) (a • d) k t =
      a • realExpLinearSeriesTerm μ c d k t := by
  simp only [realExpLinearSeriesTerm_apply, Pi.smul_apply, ← smul_add, smul_comm _ a]

/-- The real-variable exponential-linear Dirichlet series
$\sum_{k=0}^\infty e^{-\mu_k t} (c_k + t \bullet d_k)$ in a topological module $E$ over
$\mathbb{R}$. -/
noncomputable def realExpLinearSeries {E : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (t : ℝ) : E :=
  ∑' k : ℕ, realExpLinearSeriesTerm μ c d k t

/-- Function-level unfolding of `realExpLinearSeries`. -/
lemma realExpLinearSeries_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) :
    realExpLinearSeries μ c d = fun t ↦ ∑' k : ℕ, realExpLinearSeriesTerm μ c d k t :=
  (rfl)

/-- Pointwise unfolding of `realExpLinearSeries` as a topological series over `ℕ`. -/
@[simp, grind =]
lemma realExpLinearSeries_apply {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (t : ℝ) :
    realExpLinearSeries μ c d t = ∑' k : ℕ, realExpLinearSeriesTerm μ c d k t :=
  (rfl)

/-- `realExpLinearSeries` vanishes for the zero coefficient pair. -/
lemma realExpLinearSeries_zero {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (μ : ℕ → ℝ) (t : ℝ) :
    realExpLinearSeries μ (0 : ℕ → E) (0 : ℕ → E) t = 0 := by
  simp

/-- Evaluation of `realExpLinearSeries` when the linear-secular coefficients vanish (`d = 0`). -/
lemma realExpLinearSeries_zero_right {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] (μ : ℕ → ℝ) (c : ℕ → E) (t : ℝ) :
    realExpLinearSeries μ c 0 t = ∑' k : ℕ, Real.exp (-μ k * t) • c k := by
  simp

/-- Applying a continuous linear map term-by-term to `realExpLinearSeriesTerm`. -/
lemma map_realExpLinearSeriesTerm {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace E] [TopologicalSpace F]
    (L : E →L[ℝ] F) (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) (t : ℝ) :
    L (realExpLinearSeriesTerm μ c d k t) =
      realExpLinearSeriesTerm μ (fun j ↦ L (c j)) (fun j ↦ L (d j)) k t := by
  simp only [realExpLinearSeriesTerm_apply, map_smul, map_add]

end ExponentialLinearSeries

section HalfPlaneSummability

/-- Half-plane normal summability of a pair of coefficient sequences $c, d : \mathbb{N} \to E$
with real exponents $\mu : \mathbb{N} \to \mathbb{R}$: for every $\delta > 0$, the weighted norm
series $\sum_{k=0}^\infty (\Vert c_k \Vert + \Vert d_k \Vert) e^{-\delta \mu_k}$ is summable. -/
def IsHalfPlaneSummable {E : Type*} [SeminormedAddCommGroup E]
    (μ : ℕ → ℝ) (c d : ℕ → E) : Prop :=
  ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ (‖c k‖ + ‖d k‖) * Real.exp (-δ * μ k))

/-- Definitional characterization of `IsHalfPlaneSummable` via weighted norm summability for
every $\delta > 0$. -/
@[simp, grind =]
lemma isHalfPlaneSummable_iff {E : Type*} [SeminormedAddCommGroup E]
    {μ : ℕ → ℝ} {c d : ℕ → E} :
    IsHalfPlaneSummable μ c d ↔
      ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ (‖c k‖ + ‖d k‖) * Real.exp (-δ * μ k)) :=
  Iff.rfl

/-- The zero coefficient pair $(0, 0)$ satisfies `IsHalfPlaneSummable` for any exponent
sequence $\mu$. -/
lemma IsHalfPlaneSummable.zero {E : Type*} [SeminormedAddCommGroup E] (μ : ℕ → ℝ) :
    IsHalfPlaneSummable μ (0 : ℕ → E) (0 : ℕ → E) := by
  intro δ _
  simp only [Pi.zero_apply, norm_zero, add_zero, zero_mul]
  exact summable_zero

/-- If $(c, d)$ satisfies `IsHalfPlaneSummable`, then $\sum_k \Vert c_k \Vert e^{-\delta \mu_k}$
is summable for every $\delta > 0$. -/
lemma IsHalfPlaneSummable.summable_norm_left {E : Type*} [SeminormedAddCommGroup E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ ‖c k‖ * Real.exp (-δ * μ k)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun k ↦ mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _))
      (Real.exp_pos _).le) (h δ hδ)

/-- If $(c, d)$ satisfies `IsHalfPlaneSummable`, then $\sum_k \Vert d_k \Vert e^{-\delta \mu_k}$
is summable for every $\delta > 0$. -/
lemma IsHalfPlaneSummable.summable_norm_right {E : Type*} [SeminormedAddCommGroup E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ ‖d k‖ * Real.exp (-δ * μ k)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun k ↦ mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _))
      (Real.exp_pos _).le) (h δ hδ)

/-- Pure-exponential (`d = 0`) specialization: half-plane summability of a single sequence
`c : ℕ → E` with exponents `μ : ℕ → ℝ`. -/
lemma isHalfPlaneSummable_zero_right_iff {E : Type*} [SeminormedAddCommGroup E]
    {μ : ℕ → ℝ} {c : ℕ → E} :
    IsHalfPlaneSummable μ c 0 ↔
      ∀ δ : ℝ, 0 < δ → Summable (fun k : ℕ ↦ ‖c k‖ * Real.exp (-δ * μ k)) := by
  simp [IsHalfPlaneSummable]

/-- Continuous semilinear maps preserve `IsHalfPlaneSummable`. -/
lemma IsHalfPlaneSummable.map_continuousLinearMap {𝕜₁ 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [RingHomIsometric σ] [SeminormedAddCommGroup E] [NormedSpace 𝕜₁ E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) (L : E →SL[σ] F) :
    IsHalfPlaneSummable μ (fun k ↦ L (c k)) (fun k ↦ L (d k)) := by
  intro δ hδ
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le)
    (fun k ↦ ?_) ((h δ hδ).mul_left ‖L‖)
  have h1 : ‖L (c k)‖ + ‖L (d k)‖ ≤ ‖L‖ * (‖c k‖ + ‖d k‖) := by
    linarith [L.le_opNorm (c k), L.le_opNorm (d k)]
  calc
    (‖L (c k)‖ + ‖L (d k)‖) * Real.exp (-δ * μ k) ≤
        (‖L‖ * (‖c k‖ + ‖d k‖)) * Real.exp (-δ * μ k) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ‖L‖ * ((‖c k‖ + ‖d k‖) * Real.exp (-δ * μ k)) := by ring

/-- Positive non-vacuity witness: on the nontrivial complex Banach space $\mathbb{C}$, the strictly
increasing sequence $\mu_k = k$ with nonzero constant secular coefficients $c_k = 1$ and $d_k = i$
satisfies `IsHalfPlaneSummable`. -/
lemma exists_nontrivial_isHalfPlaneSummable :
    ∃ (μ : ℕ → ℝ) (c d : ℕ → ℂ),
      StrictMono μ ∧ c 0 ≠ 0 ∧ d 0 ≠ 0 ∧ IsHalfPlaneSummable μ c d := by
  refine ⟨fun k : ℕ ↦ (k : ℝ), fun _ ↦ (1 : ℂ), fun _ ↦ Complex.I,
    Nat.strictMono_cast, one_ne_zero, Complex.I_ne_zero, ?_⟩
  intro δ hδ
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-δ)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  refine (hgeom.mul_left 2).congr fun k ↦ ?_
  rw [norm_one, Complex.norm_I, one_add_one_eq_two, ← Real.exp_natCast_mul]
  ring_nf

/-- Negative non-tautology witness: constant exponents $\mu_k = 0$ with constant nonzero
coefficients $c_k = 1$ fail `IsHalfPlaneSummable`. -/
lemma exists_not_isHalfPlaneSummable :
    ∃ (μ : ℕ → ℝ) (c d : ℕ → ℝ), ¬ IsHalfPlaneSummable μ c d := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun h ↦ ?_⟩
  have hs := h 1 one_pos
  simp only [mul_zero, Real.exp_zero, mul_one, norm_one, norm_zero, add_zero] at hs
  exact absurd hs (mt Summable.tendsto_atTop_zero (by simp))

end HalfPlaneSummability

section RightHalfPlaneHolomorphicity

open Filter Set

/-- For every real exponent $m \in \mathbb{R}$ (regardless of sign) and every $x \in [r_1, r_2]$,
$e^{-x m} \le e^{-r_1 m} + e^{-r_2 m}$. -/
lemma exp_neg_mul_le_add_of_mem_Icc {r₁ r₂ x : ℝ} (hx₁ : r₁ ≤ x) (hx₂ : x ≤ r₂) (m : ℝ) :
    Real.exp (-x * m) ≤ Real.exp (-r₁ * m) + Real.exp (-r₂ * m) := by
  rcases le_total 0 m with hm | hm
  · have hle : -x * m ≤ -r₁ * m := by nlinarith
    exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hle : -x * m ≤ -r₂ * m := by nlinarith
    exact (Real.exp_le_exp.mpr hle).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Pointwise norm bound $\Vert e^{-\mu_k z}(c_k + z \bullet d_k) \Vert \le
(\Vert c_k \Vert + \Vert z \Vert \Vert d_k \Vert) e^{-(\mathrm{Re}\,z) \mu_k}$. -/
lemma norm_expLinearSeriesTerm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) (z : ℂ) :
    ‖expLinearSeriesTerm μ c d k z‖ ≤
      (‖c k‖ + ‖z‖ * ‖d k‖) * Real.exp (-z.re * μ k) := by
  rw [expLinearSeriesTerm_apply, norm_smul, Complex.norm_exp]
  have hre : (-(μ k : ℂ) * z).re = -z.re * μ k := by
    simp [mul_comm]
  rw [hre, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (norm_add_le _ _).trans (by rw [norm_smul])

/-- Pointwise norm bound $\Vert e^{-\mu_k t}(c_k + t \bullet d_k) \Vert \le
(\Vert c_k \Vert + |t| \Vert d_k \Vert) e^{-t \mu_k}$. -/
lemma norm_realExpLinearSeriesTerm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) (t : ℝ) :
    ‖realExpLinearSeriesTerm μ c d k t‖ ≤
      (‖c k‖ + |t| * ‖d k‖) * Real.exp (-t * μ k) := by
  rw [realExpLinearSeriesTerm_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have harg : -μ k * t = -t * μ k := by ring
  rw [harg, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])

/-- Uniform Weierstrass majorant bound for `expLinearSeriesTerm` on any bounded vertical strip
$\{z \in \mathbb{C} \mid r_1 \le \mathrm{Re}\,z \le r_2 \wedge \Vert z \Vert \le R\}$. -/
lemma norm_expLinearSeriesTerm_le_on_strip {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) {r₁ r₂ R : ℝ} (k : ℕ) {z : ℂ}
    (hz : z ∈ {w : ℂ | r₁ ≤ w.re ∧ w.re ≤ r₂ ∧ ‖w‖ ≤ R}) :
    ‖expLinearSeriesTerm μ c d k z‖ ≤
      (1 + R) * ((‖c k‖ + ‖d k‖) * Real.exp (-r₁ * μ k) +
        (‖c k‖ + ‖d k‖) * Real.exp (-r₂ * μ k)) := by
  rcases hz with ⟨hz₁, hz₂, hzR⟩
  have hR : 0 ≤ R := (norm_nonneg z).trans hzR
  have h1 : ‖c k‖ + ‖z‖ * ‖d k‖ ≤ (1 + R) * (‖c k‖ + ‖d k‖) := by
    have hzk : ‖z‖ * ‖d k‖ ≤ R * ‖d k‖ := mul_le_mul_of_nonneg_right hzR (norm_nonneg _)
    nlinarith [norm_nonneg (c k), norm_nonneg (d k)]
  have h2 := exp_neg_mul_le_add_of_mem_Icc hz₁ hz₂ (μ k)
  calc
    ‖expLinearSeriesTerm μ c d k z‖ ≤
        (‖c k‖ + ‖z‖ * ‖d k‖) * Real.exp (-z.re * μ k) :=
      norm_expLinearSeriesTerm_le μ c d k z
    _ ≤ ((1 + R) * (‖c k‖ + ‖d k‖)) * (Real.exp (-r₁ * μ k) + Real.exp (-r₂ * μ k)) :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = (1 + R) * ((‖c k‖ + ‖d k‖) * Real.exp (-r₁ * μ k) +
        (‖c k‖ + ‖d k‖) * Real.exp (-r₂ * μ k)) := by ring

/-- Under `IsHalfPlaneSummable`, the Weierstrass majorant on a bounded vertical strip
$\{z \in \mathbb{C} \mid r_1 \le \mathrm{Re}\,z \le r_2 \wedge \Vert z \Vert \le R\}$ with
$0 < r_1 \le r_2$ is summable, without any sign restriction on the exponents $\mu_k$. -/
lemma IsHalfPlaneSummable.summable_strip_majorant {E : Type*} [SeminormedAddCommGroup E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (R : ℝ) :
    Summable (fun k : ℕ ↦ (1 + R) * ((‖c k‖ + ‖d k‖) * Real.exp (-r₁ * μ k) +
      (‖c k‖ + ‖d k‖) * Real.exp (-r₂ * μ k))) :=
  ((h r₁ hr₁).add (h r₂ (hr₁.trans_le hr₁₂))).mul_left (1 + R)

/-- Normal norm-summability of `expLinearSeriesTerm μ c d · z` at every point $z \in \mathbb{C}$
with $\mathrm{Re}\,z > 0$. -/
lemma IsHalfPlaneSummable.summable_norm_expLinearSeriesTerm {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ ↦ ‖expLinearSeriesTerm μ c d k z‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_expLinearSeriesTerm_le_on_strip μ c d k ⟨le_rfl, le_rfl, le_rfl⟩)
    (h.summable_strip_majorant hz le_rfl ‖z‖)

/-- Summability of `expLinearSeriesTerm μ c d · z` in a complete complex Banach space at every
$z \in \mathbb{C}$ with $\mathrm{Re}\,z > 0$. -/
lemma IsHalfPlaneSummable.summable_expLinearSeriesTerm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ ↦ expLinearSeriesTerm μ c d k z) :=
  (h.summable_norm_expLinearSeriesTerm hz).of_norm

/-- Normal norm-summability of `realExpLinearSeriesTerm μ c d · t` at every $t > 0$. -/
lemma IsHalfPlaneSummable.summable_norm_realExpLinearSeriesTerm {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ ‖realExpLinearSeriesTerm μ c d k t‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_realExpLinearSeriesTerm_le μ c d k t) ?_
  have hsum : Summable (fun k : ℕ ↦
      ‖c k‖ * Real.exp (-t * μ k) + |t| * (‖d k‖ * Real.exp (-t * μ k))) :=
    (h.summable_norm_left ht).add ((h.summable_norm_right ht).mul_left |t|)
  exact hsum.congr fun k ↦ by ring

/-- Summability of `realExpLinearSeriesTerm μ c d · t` in a complete real Banach space at every
$t > 0$. -/
lemma IsHalfPlaneSummable.summable_realExpLinearSeriesTerm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ realExpLinearSeriesTerm μ c d k t) :=
  (h.summable_norm_realExpLinearSeriesTerm ht).of_norm

/-- Uniform convergence of partial sums of `expLinearSeriesTerm` on every bounded vertical strip
$\{z \in \mathbb{C} \mid r_1 \le \mathrm{Re}\,z \le r_2 \wedge \Vert z \Vert \le R\}$ inside the
open right half-plane ($0 < r_1 \le r_2$, $R \in \mathbb{R}$). -/
theorem IsHalfPlaneSummable.tendstoUniformlyOn_expLinearSeries_strip {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (R : ℝ) :
    TendstoUniformlyOn (fun (s : Finset ℕ) (z : ℂ) ↦ ∑ k ∈ s, expLinearSeriesTerm μ c d k z)
      (expLinearSeries μ c d) atTop {z : ℂ | r₁ ≤ z.re ∧ z.re ≤ r₂ ∧ ‖z‖ ≤ R} :=
  tendstoUniformlyOn_tsum (h.summable_strip_majorant hr₁ hr₁₂ R) fun k _ hz ↦
    norm_expLinearSeriesTerm_le_on_strip μ c d k hz

/-- Each individual complex mode `expLinearSeriesTerm μ c d k` is entire on `ℂ`. -/
lemma differentiable_expLinearSeriesTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) :
    Differentiable ℂ (expLinearSeriesTerm μ c d k) := by
  intro z
  rw [funext (expLinearSeriesTerm_apply μ c d k)]
  fun_prop

/-- Under `IsHalfPlaneSummable`, the complexified exponential-linear Dirichlet series
`expLinearSeries μ c d` is complex differentiable on the open right half-plane
$\{z \in \mathbb{C} \mid \mathrm{Re}\,z > 0\}$. -/
theorem IsHalfPlaneSummable.differentiableOn_expLinearSeries {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) :
    DifferentiableOn ℂ (expLinearSeries μ c d) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  let r₁ : ℝ := z₀.re / 2
  let r₂ : ℝ := z₀.re + 1
  let R : ℝ := ‖z₀‖ + 1
  let U : Set ℂ := {z : ℂ | r₁ < z.re ∧ z.re < r₂ ∧ ‖z‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt continuous_norm continuous_const))
  have hz₀_mem : z₀ ∈ U := ⟨half_lt_self hz₀_re, lt_add_one _, lt_add_one _⟩
  have hU_sub : U ⊆ {z : ℂ | r₁ ≤ z.re ∧ z.re ≤ r₂ ∧ ‖z‖ ≤ R} :=
    fun _ hw ↦ ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
  have hr₁ : 0 < r₁ := half_pos hz₀_re
  have hr₁₂ : r₁ ≤ r₂ := (half_lt_self hz₀_re).le.trans (lt_add_one _).le
  have hdiffU : DifferentiableOn ℂ (expLinearSeries μ c d) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (h.summable_strip_majorant hr₁ hr₁₂ R)
      (fun k ↦ (differentiable_expLinearSeriesTerm μ c d k).differentiableOn)
      hU_open
      (fun k _ hw ↦ norm_expLinearSeriesTerm_le_on_strip μ c d k (hU_sub hw))
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hz₀_mem)).differentiableWithinAt

/-- Under `IsHalfPlaneSummable`, the complexified exponential-linear Dirichlet series
`expLinearSeries μ c d` is complex analytic on neighborhoods across the open right half-plane
$\{z \in \mathbb{C} \mid \mathrm{Re}\,z > 0\}$. -/
theorem IsHalfPlaneSummable.analyticOnNhd_expLinearSeries {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) :
    AnalyticOnNhd ℂ (expLinearSeries μ c d) {z : ℂ | 0 < z.re} :=
  h.differentiableOn_expLinearSeries.analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

/-- Under `IsHalfPlaneSummable`, the real-variable exponential-linear Dirichlet series
`realExpLinearSeries μ c d` is continuous on the positive half-line $(0, \infty)$ in any complete
real Banach space. -/
theorem IsHalfPlaneSummable.continuousOn_realExpLinearSeries {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) :
    ContinuousOn (realExpLinearSeries μ c d) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  let r₁ : ℝ := t₀ / 2
  let r₂ : ℝ := t₀ + 1
  have hr₁ : 0 < r₁ := half_pos ht₀_pos
  have hr₁₂ : r₁ ≤ r₂ := (half_lt_self ht₀_pos).le.trans (lt_add_one _).le
  have hcont_Ioo : ContinuousOn (realExpLinearSeries μ c d) (Ioo r₁ r₂) := by
    refine continuousOn_tsum ?_ (h.summable_strip_majorant hr₁ hr₁₂ r₂) ?_
    · intro k
      rw [funext (realExpLinearSeriesTerm_apply μ c d k)]
      fun_prop
    · intro k t ht
      have ht_pos : 0 < t := hr₁.trans ht.1
      have h1 : ‖c k‖ + |t| * ‖d k‖ ≤ (1 + r₂) * (‖c k‖ + ‖d k‖) := by
        have htk : |t| * ‖d k‖ ≤ r₂ * ‖d k‖ := by
          rw [abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
        nlinarith [norm_nonneg (c k), norm_nonneg (d k)]
      have h2 := exp_neg_mul_le_add_of_mem_Icc ht.1.le ht.2.le (μ k)
      calc
        ‖realExpLinearSeriesTerm μ c d k t‖ ≤
            (‖c k‖ + |t| * ‖d k‖) * Real.exp (-t * μ k) :=
          norm_realExpLinearSeriesTerm_le μ c d k t
        _ ≤ ((1 + r₂) * (‖c k‖ + ‖d k‖)) * (Real.exp (-r₁ * μ k) + Real.exp (-r₂ * μ k)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = (1 + r₂) * ((‖c k‖ + ‖d k‖) * Real.exp (-r₁ * μ k) +
            (‖c k‖ + ‖d k‖) * Real.exp (-r₂ * μ k)) := by ring
  exact (hcont_Ioo.continuousAt
    (isOpen_Ioo.mem_nhds ⟨half_lt_self ht₀_pos, lt_add_one _⟩)).continuousWithinAt

end RightHalfPlaneHolomorphicity

section IdentityPrinciple

open Filter Topology Set MeasureTheory

/-- Real-axis compatibility between `expLinearSeriesTerm` and `realExpLinearSeriesTerm` on a
complex normed space (with its canonical real scalar multiplication). -/
lemma expLinearSeriesTerm_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (k : ℕ) (t : ℝ) :
    expLinearSeriesTerm μ c d k (t : ℂ) = realExpLinearSeriesTerm μ c d k t := by
  rw [expLinearSeriesTerm_apply, realExpLinearSeriesTerm_apply]
  have hexp : Complex.exp (-(μ k : ℂ) * (t : ℂ)) = ((Real.exp (-μ k * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.coe_smul, Complex.coe_smul]

/-- Real-axis compatibility between `expLinearSeries` and `realExpLinearSeries` on a complex
normed space. -/
lemma expLinearSeries_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : ℕ → ℝ) (c d : ℕ → E) (t : ℝ) :
    expLinearSeries μ c d (t : ℂ) = realExpLinearSeries μ c d t := by
  simp only [expLinearSeries_apply, realExpLinearSeries_apply, expLinearSeriesTerm_ofReal]

/-- Embedding a real-valued `realExpLinearSeriesTerm` into `ℂ` via coercion. -/
lemma ofReal_realExpLinearSeriesTerm (μ c d : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    ((realExpLinearSeriesTerm μ c d k t : ℝ) : ℂ) =
      expLinearSeriesTerm μ (fun j ↦ (c j : ℂ)) (fun j ↦ (d j : ℂ)) k (t : ℂ) := by
  rw [realExpLinearSeriesTerm_apply, expLinearSeriesTerm_apply]
  simp only [smul_eq_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring

/-- Embedding a scalar real exponential-linear Dirichlet series into `ℂ` at real arguments. -/
lemma ofReal_realExpLinearSeries (μ c d : ℕ → ℝ) (t : ℝ) :
    ((realExpLinearSeries μ c d t : ℝ) : ℂ) =
      expLinearSeries μ (fun j ↦ (c j : ℂ)) (fun j ↦ (d j : ℂ)) (t : ℂ) := by
  rw [realExpLinearSeries_apply, expLinearSeries_apply, Complex.ofReal_tsum]
  congr 1
  ext k
  exact ofReal_realExpLinearSeriesTerm μ c d k t

/-- Applying a continuous linear map to `realExpLinearSeries` under `IsHalfPlaneSummable` at
$t > 0$. -/
lemma IsHalfPlaneSummable.map_realExpLinearSeries {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) (L : E →L[ℝ] F)
    {t : ℝ} (ht : 0 < t) :
    L (realExpLinearSeries μ c d t) =
      realExpLinearSeries μ (fun j ↦ L (c j)) (fun j ↦ L (d j)) t := by
  rw [realExpLinearSeries_apply, realExpLinearSeries_apply,
    L.map_tsum (h.summable_realExpLinearSeriesTerm ht)]
  congr 1
  ext k
  exact map_realExpLinearSeriesTerm L μ c d k t

/-- If a complex function vanishes at all real points of an open interval $(a, b)$ with $a < b$,
then it vanishes frequently in punctured neighborhoods of the midpoint $\frac{a + b}{2}$. -/
lemma frequently_eq_zero_nhdsWithin_midpoint_of_Ioo {F : Type*} [Zero F] {f : ℂ → F}
    {a b : ℝ} (hab : a < b) (hf : ∀ t ∈ Ioo a b, f (t : ℂ) = 0) :
    ∃ᶠ z in 𝓝[≠] (((a + b) / 2 : ℝ) : ℂ), f z = 0 := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀_gt : a < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt : t₀ < b := by dsimp [t₀]; linarith
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hV_open, hV_mem, hVU⟩ := hU
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open _ hV_mem
  let δ : ℝ := min (r / 2) ((b - t₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr ht₀_lt))
  have hδ_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_b : t₀ + δ < b := by
    have hle : δ ≤ (b - t₀) / 2 := min_le_right _ _
    linarith
  refine ⟨((t₀ + δ : ℝ) : ℂ), hVU ⟨hr_ball ?_, ?_⟩, hf (t₀ + δ) ⟨by linarith, hδ_b⟩⟩
  · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact hδ_r
  · rw [Set.mem_compl_singleton_iff]
    exact fun h ↦ (by dsimp [t₀]; linarith : t₀ + δ ≠ (a + b) / 2) (Complex.ofReal_inj.mp h)

/-- Right-half-plane identity principle for `expLinearSeries` in a complete complex Banach space:
if `expLinearSeries μ c d` vanishes along a nondegenerate real subinterval $(a, b) \subseteq
(0, \infty)$, then it vanishes throughout $\{z \in \mathbb{C} \mid \mathrm{Re}\,z > 0\}$. -/
theorem IsHalfPlaneSummable.expLinearSeries_eq_zero_of_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ t ∈ Ioo a b, expLinearSeries μ c d (t : ℂ) = 0)
    {z : ℂ} (hz : 0 < z.re) :
    expLinearSeries μ c d z = 0 := by
  have hconn : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hmid_mem : (((a + b) / 2 : ℝ) : ℂ) ∈ {w : ℂ | 0 < w.re} := by
    have hpos : 0 < (a + b) / 2 := by linarith
    simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hpos
  exact h.analyticOnNhd_expLinearSeries.eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconn hmid_mem (frequently_eq_zero_nhdsWithin_midpoint_of_Ioo hab hzero) hz

/-- Applying a continuous complex-linear map to `expLinearSeries` under `IsHalfPlaneSummable` at
$z \in \mathbb{C}$ with $\mathrm{Re}\,z > 0$. -/
theorem IsHalfPlaneSummable.map_expLinearSeries {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) (L : E →L[ℂ] F)
    {z : ℂ} (hz : 0 < z.re) :
    L (expLinearSeries μ c d z) =
      expLinearSeries μ (fun j ↦ L (c j)) (fun j ↦ L (d j)) z := by
  rw [expLinearSeries_apply, expLinearSeries_apply,
    L.map_tsum (h.summable_expLinearSeriesTerm hz)]
  congr 1
  ext k
  simp only [expLinearSeriesTerm_apply, map_smul, map_add]

/-- Scalar real identity principle on $(0, \infty)$: if a half-plane summable real
exponential-linear Dirichlet series vanishes on $(a, b) \subseteq (0, \infty)$, then it vanishes
at every $t > 0$. -/
lemma IsHalfPlaneSummable.realExpLinearSeries_real_eq_zero_of_eqOn_Ioo
    {μ c d : ℕ → ℝ} (h : IsHalfPlaneSummable μ c d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ s ∈ Ioo a b, realExpLinearSeries μ c d s = 0)
    {t : ℝ} (ht : 0 < t) :
    realExpLinearSeries μ c d t = 0 := by
  have hC : IsHalfPlaneSummable μ (fun j ↦ (c j : ℂ)) (fun j ↦ (d j : ℂ)) :=
    h.map_continuousLinearMap Complex.ofRealCLM
  have hzeroC : ∀ s ∈ Ioo a b,
      expLinearSeries μ (fun j ↦ (c j : ℂ)) (fun j ↦ (d j : ℂ)) (s : ℂ) = 0 := by
    intro s hs
    rw [← ofReal_realExpLinearSeries, hzero s hs, Complex.ofReal_zero]
  have htC : expLinearSeries μ (fun j ↦ (c j : ℂ)) (fun j ↦ (d j : ℂ)) (t : ℂ) = 0 :=
    hC.expLinearSeries_eq_zero_of_eqOn_Ioo ha hab hzeroC (by simpa using ht)
  exact Complex.ofReal_eq_zero.mp ((ofReal_realExpLinearSeries μ c d t).trans htC)

/-- Banach-space identity principle on $(0, \infty)$ from pointwise vanishing on an open
subinterval $(a, b) \subseteq (0, \infty)$. -/
theorem IsHalfPlaneSummable.realExpLinearSeries_eq_zero_of_eqOn_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ s ∈ Ioo a b, realExpLinearSeries μ c d s = 0)
    {t : ℝ} (ht : 0 < t) :
    realExpLinearSeries μ c d t = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  rw [h.map_realExpLinearSeries ℓ ht]
  refine (h.map_continuousLinearMap ℓ).realExpLinearSeries_real_eq_zero_of_eqOn_Ioo
    ha hab (fun s hs ↦ ?_) ht
  have hs_pos : 0 < s := lt_of_le_of_lt ha hs.1
  rw [← h.map_realExpLinearSeries ℓ hs_pos, hzero s hs, map_zero]

/-- Continuity on $(0, \infty)$ upgrades Lebesgue-almost-everywhere vanishing of
`realExpLinearSeries` on $(a, b) \subseteq (0, \infty)$ to pointwise vanishing on $(a, b)$. -/
lemma IsHalfPlaneSummable.eq_zero_of_mem_Ioo_of_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) {a b : ℝ} (ha : 0 ≤ a)
    (hae : ∀ᵐ s ∂(volume.restrict (Ioo a b)), realExpLinearSeries μ c d s = 0) :
    ∀ s ∈ Ioo a b, realExpLinearSeries μ c d s = 0 :=
  Measure.eqOn_Ioo_of_ae_eq volume hae
    (h.continuousOn_realExpLinearSeries.mono fun _ hs ↦ lt_of_le_of_lt ha hs.1)
    continuousOn_const

/-- Continuous linear maps preserve vanishing of `realExpLinearSeries` at every $\tau > 0$
whenever the original series vanishes on $(a, b) \subseteq (0, \infty)$. -/
lemma IsHalfPlaneSummable.map_realExpLinearSeries_eq_zero_of_eqOn_Ioo {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d) (L : E →L[ℝ] F)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hzero : ∀ s ∈ Ioo a b, realExpLinearSeries μ c d s = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    realExpLinearSeries μ (fun j ↦ L (c j)) (fun j ↦ L (d j)) τ = 0 := by
  rw [← h.map_realExpLinearSeries L hτ,
    h.realExpLinearSeries_eq_zero_of_eqOn_Ioo ha hab hzero hτ, map_zero]

/-- Banach-space identity principle on $(0, \infty)$ from almost-everywhere vanishing on an open
subinterval $(a, b) \subseteq (0, \infty)$ with respect to Lebesgue measure. -/
theorem IsHalfPlaneSummable.realExpLinearSeries_eq_zero_of_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ s ∂(volume.restrict (Ioo a b)), realExpLinearSeries μ c d s = 0)
    {t : ℝ} (ht : 0 < t) :
    realExpLinearSeries μ c d t = 0 :=
  h.realExpLinearSeries_eq_zero_of_eqOn_Ioo ha hab
    (h.eq_zero_of_mem_Ioo_of_ae_eq_zero_Ioo ha hae) ht

/-- Right-half-plane identity principle for `expLinearSeries` in a complete complex Banach space
from almost-everywhere vanishing along $(a, b) \subseteq (0, \infty)$. -/
theorem IsHalfPlaneSummable.expLinearSeries_eq_zero_of_ae_eq_zero_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {μ : ℕ → ℝ} {c d : ℕ → E} (h : IsHalfPlaneSummable μ c d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hae : ∀ᵐ (s : ℝ) ∂(volume.restrict (Ioo a b)), expLinearSeries μ c d (s : ℂ) = 0)
    {z : ℂ} (hz : 0 < z.re) :
    expLinearSeries μ c d z = 0 := by
  have hae_real : ∀ᵐ (s : ℝ) ∂(volume.restrict (Ioo a b)), realExpLinearSeries μ c d s = 0 :=
    hae.mono fun s hs ↦ (expLinearSeries_ofReal μ c d s).symm.trans hs
  refine h.expLinearSeries_eq_zero_of_eqOn_Ioo ha hab (fun s hs ↦ ?_) hz
  rw [expLinearSeries_ofReal]
  exact h.realExpLinearSeries_eq_zero_of_ae_eq_zero_Ioo ha hab hae_real (lt_of_le_of_lt ha hs.1)

end IdentityPrinciple
