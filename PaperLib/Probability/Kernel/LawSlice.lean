module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Law Slice Expectations, Two-Argument Lipschitz Drift, and Time-Randomized Disintegration

This module develops the calculus of law slice expectations, symmetric two-argument Lipschitz drift
bounds, unconditional and conditional expectation disintegration under independence, and uniform
time-randomization integration on $[0, 1]$:
1. Law slice expectations `ProbabilityTheory.lawSliceExpectation`, pushforward-measure and
   identical-distribution invariance (`ProbabilityTheory.lawSliceExpectation_eq_integral_map`,
   `ProbabilityTheory.lawSliceExpectation_eq_of_identDistrib`), and strong measurability
   (`ProbabilityTheory.stronglyMeasurable_lawSliceExpectation`).
2. Symmetric two-argument Lipschitz drifts `ProbabilityTheory.IsTwoArgLipschitz`, linear growth,
   continuity, slice integrability, continuity of `ProbabilityTheory.lawSliceExpectation`, and
   pointwise and $L^2(\Omega)$ second-moment and Lipschitz difference bounds.
3. Disintegration of unconditional and conditional expectations for $\varphi(X, Y)$ when $X$ is
   $m$-measurable and $\sigma(Y)$ is independent of $m$
   (`ProbabilityTheory.IndepFun.integral_comp_prod_eq_integral_lawSliceExpectation`,
   `ProbabilityTheory.condExp_comp_prod_ae_eq_lawSliceExpectation`), together with uniform
   $[0, 1]$ time-randomization integration (`MeasureTheory.pdf.IsUniform`,
   `ProbabilityTheory.isUniform_Icc_zero_one_iff_map_eq_restrict`,
   `MeasureTheory.pdf.IsUniform.smul_integral_comp_mul_eq_intervalIntegral`,
   `ProbabilityTheory.mul_condExp_unif_time_ae_eq_intervalIntegral_lawSliceExpectation`).

## Main declarations

- `ProbabilityTheory.lawSliceExpectation`: slice expectation
  $\Phi_{\varphi, Y}(x) = \int_\Omega \varphi(x, Y(\omega'))\,\mathrm{d}P(\omega')$.
- `ProbabilityTheory.IsTwoArgLipschitz`: symmetric two-argument Lipschitz drift predicate
  $\lVert \mu(x_1, y_1) - \mu(x_2, y_2)\rVert \le
  \frac{L}{2}\lVert x_1 - x_2\rVert + \frac{L}{2}\lVert y_1 - y_2\rVert$.
- `ProbabilityTheory.IsTwoArgLipschitz.sqrt_integral_norm_lawSliceExpectation_sq_le`,
  `ProbabilityTheory.IsTwoArgLipschitz.sqrt_integral_norm_lawSliceExpectation_sub_sq_le`:
  $L^2(\Omega)$ second-moment and difference bounds for slice expectations.
- `ProbabilityTheory.IndepFun.integral_comp_prod_eq_integral_lawSliceExpectation`,
  `ProbabilityTheory.condExp_comp_prod_ae_eq_lawSliceExpectation`:
  unconditional and conditional disintegration of expectations.
- `ProbabilityTheory.isUniform_Icc_zero_one_iff_map_eq_restrict`,
  `MeasureTheory.pdf.IsUniform.smul_integral_comp_mul_eq_intervalIntegral`,
  `ProbabilityTheory.mul_condExp_unif_time_ae_eq_intervalIntegral_lawSliceExpectation`:
  pushforward characterization of `MeasureTheory.pdf.IsUniform` on $[0, 1]$ and
  time-randomization integration and conditional disintegration identities.

## References

* Dimitrios Los, Thomas Sauerwald, *An Improved Drift Theorem for Balanced Allocations*,
  arXiv:2308.11083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section LawSlice

open MeasureTheory Filter

namespace ProbabilityTheory

variable {Ω S₁ S₂ F : Type*} {m₀ : MeasurableSpace Ω}

/-- For a map $\varphi : S_1 \times S_2 \to F$ and a random variable $Y : \Omega \to S_2$ on a
measure space $(\Omega, P)$, the *law slice expectation*
$\Phi_{\varphi, Y}(x) = \int_\Omega \varphi(x, Y(\omega'))\,\mathrm{d}P(\omega')$ integrates out the
second argument against $Y$. -/
noncomputable def lawSliceExpectation [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : S₁ × S₂ → F) (Y : Ω → S₂) (P : Measure Ω := by volume_tac) (x : S₁) : F :=
  ∫ ω', φ (x, Y ω') ∂P

/-- Function-level unfolding of `ProbabilityTheory.lawSliceExpectation`. -/
lemma lawSliceExpectation_def [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : S₁ × S₂ → F) (Y : Ω → S₂) (P : Measure Ω) :
    lawSliceExpectation φ Y P = fun x ↦ ∫ ω', φ (x, Y ω') ∂P :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.lawSliceExpectation`. -/
@[simp, grind =]
lemma lawSliceExpectation_apply [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : S₁ × S₂ → F) (Y : Ω → S₂) (P : Measure Ω) (x : S₁) :
    lawSliceExpectation φ Y P x = ∫ ω', φ (x, Y ω') ∂P :=
  rfl

/-- On a measurable space $S_2$, when $Y$ is a.e.-measurable and $y \mapsto \varphi(x, y)$ is
a.e.-strongly measurable under the pushforward law $P_Y = P \circ Y^{-1}$, the slice expectation
`ProbabilityTheory.lawSliceExpectation` equals the integral
$\int_{S_2} \varphi(x, y)\,\mathrm{d}(P_Y)(y)$ against the law of $Y$. -/
lemma lawSliceExpectation_eq_integral_map [MeasurableSpace S₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : S₁ × S₂ → F} {Y : Ω → S₂} {P : Measure[m₀] Ω} {x : S₁}
    (hY : AEMeasurable Y P)
    (hφ : AEStronglyMeasurable (fun y ↦ φ (x, y)) (P.map Y)) :
    lawSliceExpectation φ Y P x = ∫ y, φ (x, y) ∂(P.map Y) :=
  (integral_map hY hφ).symm

/-- If $Y$ and $Y'$ are identically distributed (`ProbabilityTheory.IdentDistrib`), then their law
slice expectations coincide pointwise whenever $y \mapsto \varphi(x, y)$ is a.e.-strongly
measurable under $P \circ Y^{-1}$. -/
lemma lawSliceExpectation_eq_of_identDistrib {Ω' : Type*} {m₀' : MeasurableSpace Ω'}
    [MeasurableSpace S₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : S₁ × S₂ → F) {Y : Ω → S₂} {Y' : Ω' → S₂} {P : Measure[m₀] Ω} {P' : Measure[m₀'] Ω'}
    (hident : IdentDistrib Y Y' P P') (x : S₁)
    (hφ : AEStronglyMeasurable (fun y ↦ φ (x, y)) (P.map Y)) :
    lawSliceExpectation φ Y P x = lawSliceExpectation φ Y' P' x := by
  have hφ' : AEStronglyMeasurable (fun y ↦ φ (x, y)) (P'.map Y') := by
    rwa [← hident.map_eq]
  rw [lawSliceExpectation_eq_integral_map hident.aemeasurable_fst hφ,
    lawSliceExpectation_eq_integral_map hident.aemeasurable_snd hφ', hident.map_eq]

/-- If $\varphi : S_1 \times S_2 \to F$ is strongly measurable and $Y : \Omega \to S_2$ is
measurable on an $s$-finite measure space $(\Omega, P)$, then
`ProbabilityTheory.lawSliceExpectation` is strongly measurable on $S_1$. -/
lemma stronglyMeasurable_lawSliceExpectation [MeasurableSpace S₁] [MeasurableSpace S₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : S₁ × S₂ → F} {Y : Ω → S₂} {P : Measure[m₀] Ω} [SFinite P]
    (hφ : StronglyMeasurable φ) (hY : Measurable Y) :
    StronglyMeasurable (lawSliceExpectation φ Y P) := by
  have hcomp : StronglyMeasurable (fun p : S₁ × Ω ↦ φ (p.1, Y p.2)) :=
    hφ.comp_measurable (measurable_fst.prodMk (hY.comp measurable_snd))
  exact hcomp.integral_prod_right'

end ProbabilityTheory

end LawSlice

section TwoArgLipschitz

open MeasureTheory Filter

namespace ProbabilityTheory

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}

private lemma sq_integral_le_integral_sq_prob {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  let m := ∫ ω', f ω' ∂P
  have hm_def : m = ∫ ω', f ω' ∂P := rfl
  have h0 : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h_int1 : Integrable (fun ω ↦ f ω ^ 2 - (2 * m) * f ω) P := hf2.sub (hf.const_mul (2 * m))
  have h_eq : ∀ ω, (f ω - m) ^ 2 = (f ω ^ 2 - (2 * m) * f ω) + m ^ 2 := fun ω ↦ by ring
  simp_rw [h_eq] at h0
  rw [integral_add h_int1 (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h0
  nlinarith [hm_def]

/-- Predicate asserting that a two-argument drift map $\mu : E \times E \to E$ satisfies the
symmetric Lipschitz bound
$\bigl\lVert \mu(x_1, y_1) - \mu(x_2, y_2)\bigr\rVert \le
  \frac{L}{2}\lVert x_1 - x_2\rVert + \frac{L}{2}\lVert y_1 - y_2\rVert$
for all $x_1, y_1, x_2, y_2 \in E$. -/
def IsTwoArgLipschitz [SeminormedAddCommGroup E] (μ : E × E → E) (L : ℝ) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : E, ‖μ (x₁, y₁) - μ (x₂, y₂)‖ ≤ (L / 2) * ‖x₁ - x₂‖ + (L / 2) * ‖y₁ - y₂‖

/-- Definitional unfolding of `ProbabilityTheory.IsTwoArgLipschitz`. -/
lemma isTwoArgLipschitz_def [SeminormedAddCommGroup E] (μ : E × E → E) (L : ℝ) :
    IsTwoArgLipschitz μ L =
      ∀ x₁ y₁ x₂ y₂ : E,
        ‖μ (x₁, y₁) - μ (x₂, y₂)‖ ≤ (L / 2) * ‖x₁ - x₂‖ + (L / 2) * ‖y₁ - y₂‖ :=
  rfl

/-- Unfolding characterization of `ProbabilityTheory.IsTwoArgLipschitz`. -/
@[simp, grind =]
lemma isTwoArgLipschitz_iff [SeminormedAddCommGroup E] {μ : E × E → E} {L : ℝ} :
    IsTwoArgLipschitz μ L ↔
      ∀ x₁ y₁ x₂ y₂ : E,
        ‖μ (x₁, y₁) - μ (x₂, y₂)‖ ≤ (L / 2) * ‖x₁ - x₂‖ + (L / 2) * ‖y₁ - y₂‖ :=
  Iff.rfl

/-- Any constant map $\mu(x, y) = c$ satisfies `ProbabilityTheory.IsTwoArgLipschitz` for every
$L \ge 0$. -/
lemma isTwoArgLipschitz_const [SeminormedAddCommGroup E] (c : E) {L : ℝ} (hL : 0 ≤ L) :
    IsTwoArgLipschitz (fun _ : E × E ↦ c) L := by
  intro x₁ y₁ x₂ y₂
  rw [sub_self, norm_zero]
  positivity

/-- If $\mu$ satisfies `ProbabilityTheory.IsTwoArgLipschitz` with constant $L$ on a nontrivial
normed space, then $0 \le L$. -/
lemma IsTwoArgLipschitz.nonneg [NormedAddCommGroup E] [Nontrivial E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L) : 0 ≤ L := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h := hμ x 0 0 0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h_nonneg : 0 ≤ ‖μ (x, 0) - μ (0, 0)‖ := norm_nonneg _
  rw [sub_zero, sub_self, norm_zero, mul_zero, add_zero] at h
  nlinarith

/-- Non-vacuity witness: on a nontrivial normed space $E$, the average map
$\mu(x, y) = \frac{1}{2}x + \frac{1}{2}y$ is non-zero and satisfies
`ProbabilityTheory.IsTwoArgLipschitz` with constant $1$. -/
lemma exists_nontrivial_isTwoArgLipschitz :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Nontrivial E)
      (μ : E × E → E) (x : E) (_ : μ (x, 0) ≠ 0), IsTwoArgLipschitz μ 1 := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance,
    fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + (1 / 2 : ℝ) * p.2, 1, by norm_num, ?_⟩
  intro x₁ y₁ x₂ y₂
  calc
    ‖((1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * y₁) - ((1 / 2 : ℝ) * x₂ + (1 / 2 : ℝ) * y₂)‖ =
        ‖(1 / 2 : ℝ) * (x₁ - x₂) + (1 / 2 : ℝ) * (y₁ - y₂)‖ := by ring_nf
    _ ≤ ‖(1 / 2 : ℝ) * (x₁ - x₂)‖ + ‖(1 / 2 : ℝ) * (y₁ - y₂)‖ := norm_add_le _ _
    _ = (1 / 2) * ‖x₁ - x₂‖ + (1 / 2) * ‖y₁ - y₂‖ := by simp [norm_mul]

/-- Non-tautology witness: on any nontrivial normed space $E$, no map satisfies
`ProbabilityTheory.IsTwoArgLipschitz` with constant $-1$. -/
lemma not_isTwoArgLipschitz_of_neg_const [NormedAddCommGroup E] [Nontrivial E]
    (μ : E × E → E) : ¬ IsTwoArgLipschitz μ (-1) := by
  intro h
  have h0 := h.nonneg
  linarith

/-- Non-tautology witness: the quadratic drift $(x, y) \mapsto x^2$ on
$\mathbb{R} \times \mathbb{R}$ fails `ProbabilityTheory.IsTwoArgLipschitz` for every constant
$L \in \mathbb{R}$. -/
lemma not_isTwoArgLipschitz_sq (L : ℝ) :
    ¬ IsTwoArgLipschitz (fun p : ℝ × ℝ ↦ p.1 ^ 2) L := by
  intro h
  have hL : 0 ≤ L := h.nonneg
  let x : ℝ := L + 1
  have hx : 0 < x := by linarith
  have h1 := h x 0 0 0
  simp only [sub_zero, sub_self, norm_zero, mul_zero, add_zero, zero_pow two_ne_zero,
    Real.norm_eq_abs, abs_of_pos hx, abs_of_pos (sq_pos_of_pos hx)] at h1
  nlinarith

/-- Non-tautology witness: there exists a nontrivial normed space $E$ and a drift map
$\mu : E \times E \to E$ failing `ProbabilityTheory.IsTwoArgLipschitz` for every
$L \in \mathbb{R}$. -/
lemma exists_not_isTwoArgLipschitz :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Nontrivial E)
      (μ : E × E → E), ∀ L : ℝ, ¬ IsTwoArgLipschitz μ L :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, fun p : ℝ × ℝ ↦ p.1 ^ 2,
    not_isTwoArgLipschitz_sq⟩

/-- **Linear growth bound**: if $\mu : E \times E \to E$ satisfies
`ProbabilityTheory.IsTwoArgLipschitz` with constant $L$, then for all $x, y \in E$,
$\lVert \mu(x, y)\rVert \le \lVert \mu(0, 0)\rVert + \frac{L}{2}\lVert x\rVert +
  \frac{L}{2}\lVert y\rVert.$ -/
theorem IsTwoArgLipschitz.norm_apply_le [SeminormedAddCommGroup E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L) (x y : E) :
    ‖μ (x, y)‖ ≤ ‖μ (0, 0)‖ + (L / 2) * ‖x‖ + (L / 2) * ‖y‖ := by
  have h := hμ x y 0 0
  rw [sub_zero, sub_zero] at h
  calc
    ‖μ (x, y)‖ = ‖μ (0, 0) + (μ (x, y) - μ (0, 0))‖ := by abel_nf
    _ ≤ ‖μ (0, 0)‖ + ‖μ (x, y) - μ (0, 0)‖ := norm_add_le _ _
    _ ≤ ‖μ (0, 0)‖ + ((L / 2) * ‖x‖ + (L / 2) * ‖y‖) := by linarith
    _ = ‖μ (0, 0)‖ + (L / 2) * ‖x‖ + (L / 2) * ‖y‖ := by ring

/-- Any two-argument Lipschitz map $\mu : E \times E \to E$ is continuous. -/
theorem IsTwoArgLipschitz.continuous [SeminormedAddCommGroup E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L) : Continuous μ := by
  rw [Metric.continuous_iff]
  intro p₂ ε hε
  let M := max L 0 + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun p₁ hp₁ ↦ ?_⟩
  rw [Prod.dist_eq] at hp₁
  have hx : ‖p₁.1 - p₂.1‖ < ε / M := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_left _ _) hp₁
  have hy : ‖p₁.2 - p₂.2‖ < ε / M := by
    simpa [dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hp₁
  have hL_le : L ≤ max L 0 := le_max_left L 0
  have h1 := hμ p₁.1 p₁.2 p₂.1 p₂.2
  rw [dist_eq_norm]
  have h2 : (L / 2) * ‖p₁.1 - p₂.1‖ + (L / 2) * ‖p₁.2 - p₂.2‖ ≤
      (max L 0 / 2) * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) := by
    have h_sum_nonneg : 0 ≤ ‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖ := by positivity
    nlinarith
  have hM_def : M = max L 0 + 1 := rfl
  have h3 : (max L 0 / 2) * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) < M * (ε / M) := by
    have hmax_nonneg : 0 ≤ max L 0 := le_max_right L 0
    have h_lt : ‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖ < 2 * (ε / M) := by linarith
    have h_le : (max L 0 / 2) * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) ≤
        (max L 0 / 2) * (2 * (ε / M)) := by nlinarith
    have h_div : 0 < ε / M := div_pos hε hM_pos
    nlinarith [hM_def]
  rw [mul_div_cancel₀ ε (ne_of_gt hM_pos)] at h3
  linarith

/-- Under `ProbabilityTheory.IsTwoArgLipschitz`, for any fixed $x \in E$ and any Bochner integrable
random vector $Y : \Omega \to E$ on a finite-measure space, $\omega' \mapsto \mu(x, Y(\omega'))$ is
Bochner integrable. -/
lemma IsTwoArgLipschitz.integrable_comp_right [NormedAddCommGroup E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L)
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] {Y : Ω → E}
    (hY : Integrable Y P) (x : E) :
    Integrable (fun ω' ↦ μ (x, Y ω')) P := by
  have h_cont : Continuous (fun y : E ↦ μ (x, y)) :=
    hμ.continuous.comp (continuous_const.prodMk continuous_id)
  have h_meas : AEStronglyMeasurable (fun ω' ↦ μ (x, Y ω')) P :=
    h_cont.comp_aestronglyMeasurable hY.aestronglyMeasurable
  have h_dom : Integrable (fun ω' ↦ (‖μ (0, 0)‖ + (L / 2) * ‖x‖) + (L / 2) * ‖Y ω'‖) P :=
    (integrable_const _).add (hY.norm.const_mul (L / 2))
  refine h_dom.mono' h_meas (Eventually.of_forall fun ω' ↦ ?_)
  linarith [hμ.norm_apply_le x (Y ω')]

/-- Pointwise $L^1$ norm bound for the slice integral $\Phi_{\mu, Y}(x)$ on a probability space:
$\bigl\lVert \Phi_{\mu, Y}(x)\bigr\rVert \le
  \lVert \mu(0, 0)\rVert + \frac{L}{2}\lVert x\rVert +
  \frac{L}{2}\int_\Omega \lVert Y(\omega')\rVert\,\mathrm{d}P(\omega').$ -/
theorem IsTwoArgLipschitz.norm_lawSliceExpectation_le
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {Y : Ω → E}
    (hY : Integrable Y P) (x : E) :
    ‖lawSliceExpectation μ Y P x‖ ≤
      ‖μ (0, 0)‖ + (L / 2) * ‖x‖ + (L / 2) * ∫ ω', ‖Y ω'‖ ∂P := by
  have h_int_rhs : Integrable (fun ω' ↦ (‖μ (0, 0)‖ + (L / 2) * ‖x‖) + (L / 2) * ‖Y ω'‖) P :=
    (integrable_const (‖μ (0, 0)‖ + (L / 2) * ‖x‖)).add (hY.norm.const_mul (L / 2))
  have hμ_int : Integrable (fun ω' ↦ ‖μ (x, Y ω')‖) P := (hμ.integrable_comp_right hY x).norm
  calc
    ‖lawSliceExpectation μ Y P x‖ = ‖∫ ω', μ (x, Y ω') ∂P‖ := rfl
    _ ≤ ∫ ω', ‖μ (x, Y ω')‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω', ((‖μ (0, 0)‖ + (L / 2) * ‖x‖) + (L / 2) * ‖Y ω'‖) ∂P :=
      integral_mono hμ_int h_int_rhs (fun ω' ↦ hμ.norm_apply_le x (Y ω'))
    _ = ‖μ (0, 0)‖ + (L / 2) * ‖x‖ + (L / 2) * ∫ ω', ‖Y ω'‖ ∂P := by
      rw [integral_add (integrable_const (‖μ (0, 0)‖ + (L / 2) * ‖x‖)) (hY.norm.const_mul (L / 2)),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]

/-- Pointwise $L^2$ norm bound for the slice integral $\Phi_{\mu, Y}(x)$ on a probability space:
$\bigl\lVert \Phi_{\mu, Y}(x)\bigr\rVert \le
  \lVert \mu(0, 0)\rVert + \frac{L}{2}\lVert x\rVert +
  \frac{L}{2}\bigl(\mathbb{E}[\lVert Y\rVert^2]\bigr)^{1/2}.$ -/
theorem IsTwoArgLipschitz.norm_lawSliceExpectation_le_sqrt_integral_sq
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L) (hL : 0 ≤ L)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {Y : Ω → E}
    (hY : MemLp Y 2 P) (x : E) :
    ‖lawSliceExpectation μ Y P x‖ ≤
      ‖μ (0, 0)‖ + (L / 2) * ‖x‖ + (L / 2) * √(∫ ω', ‖Y ω'‖ ^ 2 ∂P) := by
  have hY_int : Integrable Y P := hY.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.integrable_norm_pow (by norm_num)
  calc
    ‖lawSliceExpectation μ Y P x‖ ≤
        ‖μ (0, 0)‖ + (L / 2) * ‖x‖ + (L / 2) * ∫ ω', ‖Y ω'‖ ∂P :=
        hμ.norm_lawSliceExpectation_le hY_int x
    _ ≤ ‖μ (0, 0)‖ + (L / 2) * ‖x‖ + (L / 2) * √(∫ ω', ‖Y ω'‖ ^ 2 ∂P) := by
      gcongr
      exact Real.le_sqrt_of_sq_le (sq_integral_le_integral_sq_prob hY_int.norm hY2)

/-- Pointwise Lipschitz difference bound for `ProbabilityTheory.lawSliceExpectation`:
$\bigl\lVert \Phi_{\mu, Y_1}(x_1) - \Phi_{\mu, Y_2}(x_2)\bigr\rVert \le
  \frac{L}{2}\lVert x_1 - x_2\rVert +
  \frac{L}{2}\bigl(\mathbb{E}[\lVert Y_1 - Y_2\rVert^2]\bigr)^{1/2}.$ -/
theorem IsTwoArgLipschitz.norm_lawSliceExpectation_sub_le
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L) (hL : 0 ≤ L)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → E}
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) (x₁ x₂ : E) :
    ‖lawSliceExpectation μ Y₁ P x₁ - lawSliceExpectation μ Y₂ P x₂‖ ≤
      (L / 2) * ‖x₁ - x₂‖ + (L / 2) * √(∫ ω', ‖Y₁ ω' - Y₂ ω'‖ ^ 2 ∂P) := by
  have hY₁_int : Integrable Y₁ P := hY₁.integrable one_le_two
  have hY₂_int : Integrable Y₂ P := hY₂.integrable one_le_two
  have h_int1 := hμ.integrable_comp_right hY₁_int x₁
  have h_int2 := hμ.integrable_comp_right hY₂_int x₂
  have hY_sub : Integrable (fun ω ↦ ‖Y₁ ω - Y₂ ω‖) P := (hY₁_int.sub hY₂_int).norm
  have hY_sub2 : Integrable (fun ω ↦ ‖Y₁ ω - Y₂ ω‖ ^ 2) P :=
    (hY₁.sub hY₂).integrable_norm_pow (by norm_num)
  have h_rhs_int : Integrable (fun ω' ↦ (L / 2) * ‖x₁ - x₂‖ + (L / 2) * ‖Y₁ ω' - Y₂ ω'‖) P :=
    (integrable_const _).add (hY_sub.const_mul (L / 2))
  calc
    ‖lawSliceExpectation μ Y₁ P x₁ - lawSliceExpectation μ Y₂ P x₂‖ =
        ‖∫ ω', (μ (x₁, Y₁ ω') - μ (x₂, Y₂ ω')) ∂P‖ := by
        rw [lawSliceExpectation, lawSliceExpectation, integral_sub h_int1 h_int2]
    _ ≤ ∫ ω', ‖μ (x₁, Y₁ ω') - μ (x₂, Y₂ ω')‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω', ((L / 2) * ‖x₁ - x₂‖ + (L / 2) * ‖Y₁ ω' - Y₂ ω'‖) ∂P :=
        integral_mono (h_int1.sub h_int2).norm h_rhs_int (fun ω' ↦ hμ x₁ (Y₁ ω') x₂ (Y₂ ω'))
    _ = (L / 2) * ‖x₁ - x₂‖ + (L / 2) * ∫ ω', ‖Y₁ ω' - Y₂ ω'‖ ∂P := by
        rw [integral_add (integrable_const _) (hY_sub.const_mul (L / 2)),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    _ ≤ (L / 2) * ‖x₁ - x₂‖ + (L / 2) * √(∫ ω', ‖Y₁ ω' - Y₂ ω'‖ ^ 2 ∂P) := by
        gcongr
        exact Real.le_sqrt_of_sq_le (sq_integral_le_integral_sq_prob hY_sub hY_sub2)

/-- Under `ProbabilityTheory.IsTwoArgLipschitz`, the slice expectation map
$\Phi_{\mu, Y} : E \to E$ is continuous for any Bochner integrable $Y : \Omega \to E$ on a
probability space. -/
theorem IsTwoArgLipschitz.continuous_lawSliceExpectation
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {Y : Ω → E}
    (hY : Integrable Y P) :
    Continuous (lawSliceExpectation μ Y P) := by
  rw [Metric.continuous_iff]
  intro x₂ ε hε
  let M := max L 0 + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun x₁ hx₁ ↦ ?_⟩
  rw [dist_eq_norm] at hx₁ ⊢
  have h_int1 := hμ.integrable_comp_right hY x₁
  have h_int2 := hμ.integrable_comp_right hY x₂
  have h_diff : ‖lawSliceExpectation μ Y P x₁ - lawSliceExpectation μ Y P x₂‖ ≤
      (L / 2) * ‖x₁ - x₂‖ := by
    calc
      ‖lawSliceExpectation μ Y P x₁ - lawSliceExpectation μ Y P x₂‖ =
          ‖∫ ω', (μ (x₁, Y ω') - μ (x₂, Y ω')) ∂P‖ := by
          rw [lawSliceExpectation, lawSliceExpectation, integral_sub h_int1 h_int2]
      _ ≤ ∫ ω', ‖μ (x₁, Y ω') - μ (x₂, Y ω')‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω', (L / 2) * ‖x₁ - x₂‖ ∂P := by
          refine integral_mono (h_int1.sub h_int2).norm (integrable_const _) (fun ω' ↦ ?_)
          have h := hμ x₁ (Y ω') x₂ (Y ω')
          simpa [sub_self] using h
      _ = (L / 2) * ‖x₁ - x₂‖ := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hL_le : L ≤ max L 0 := le_max_left L 0
  have hM_def : M = max L 0 + 1 := rfl
  have h_div : 0 < ε / M := div_pos hε hM_pos
  have h2 : (L / 2) * ‖x₁ - x₂‖ < M * (ε / M) := by
    nlinarith [norm_nonneg (x₁ - x₂), le_max_right L 0, hM_def]
  rw [mul_div_cancel₀ ε (ne_of_gt hM_pos)] at h2
  linarith

/-- Quadratic domination and $L^2(P)$ Minkowski bound: if $g^2$ is a.e. strongly measurable and
bounded pointwise by $(C + a \lVert Z(\omega)\rVert)^2$ for $C, a \ge 0$ and
$Z \in \mathcal{L}^2(P; E)$ on a probability space, then
$\sqrt{\int g^2\,\mathrm{d}P} \le C + a \sqrt{\int \lVert Z\rVert^2\,\mathrm{d}P}$. -/
lemma sqrt_integral_sq_le_add_mul_sqrt_norm_sq [NormedAddCommGroup E]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {g : Ω → ℝ} {Z : Ω → E} {C a : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hg_meas : AEStronglyMeasurable (fun ω ↦ g ω ^ 2) P)
    (hZ : MemLp Z 2 P) (h_pt : ∀ ω, g ω ^ 2 ≤ (C + a * ‖Z ω‖) ^ 2) :
    √(∫ ω, g ω ^ 2 ∂P) ≤ C + a * √(∫ ω, ‖Z ω‖ ^ 2 ∂P) := by
  have hZ1 : Integrable (fun ω ↦ ‖Z ω‖) P := (hZ.integrable one_le_two).norm
  have hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := hZ.integrable_norm_pow (by norm_num)
  have h_int12 : Integrable (fun ω ↦ C ^ 2 + a ^ 2 * ‖Z ω‖ ^ 2) P :=
    (integrable_const (C ^ 2)).add (hZ2.const_mul (a ^ 2))
  have h_eq : ∀ ω, (C + a * ‖Z ω‖) ^ 2 =
      (C ^ 2 + a ^ 2 * ‖Z ω‖ ^ 2) + (2 * C * a) * ‖Z ω‖ := fun ω ↦ by ring
  have h_rhs_int : Integrable (fun ω ↦ (C + a * ‖Z ω‖) ^ 2) P := by
    simp_rw [h_eq]
    exact h_int12.add (hZ1.const_mul (2 * C * a))
  have h_lhs_int : Integrable (fun ω ↦ g ω ^ 2) P :=
    h_rhs_int.mono' hg_meas (Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (h_pt ω))
  have h_mono : ∫ ω, g ω ^ 2 ∂P ≤ ∫ ω, (C + a * ‖Z ω‖) ^ 2 ∂P :=
    integral_mono h_lhs_int h_rhs_int h_pt
  have h_expand : ∫ ω, (C + a * ‖Z ω‖) ^ 2 ∂P =
      C ^ 2 + a ^ 2 * (∫ ω, ‖Z ω‖ ^ 2 ∂P) + (2 * C * a) * ∫ ω, ‖Z ω‖ ∂P := by
    simp_rw [h_eq]
    rw [integral_add h_int12 (hZ1.const_mul (2 * C * a)),
      integral_add (integrable_const (C ^ 2)) (hZ2.const_mul (a ^ 2)),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul]
  have h_cs : ∫ ω, ‖Z ω‖ ∂P ≤ √(∫ ω, ‖Z ω‖ ^ 2 ∂P) :=
    Real.le_sqrt_of_sq_le (sq_integral_le_integral_sq_prob hZ1 hZ2)
  have hZ2_nn : 0 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [h_mono, h_expand, h_cs, Real.sq_sqrt hZ2_nn, mul_nonneg hC ha]

/-- **Second-moment bound for the slice expectation**: for square-integrable random vectors
$X, Y \in \mathcal{L}^2(P; E)$ on a probability space $(\Omega, P)$ and
`ProbabilityTheory.IsTwoArgLipschitz` ($L \ge 0$),
$\left(\mathbb{E}\!\left[\bigl\lVert \Phi_{\mu, Y}(X(\omega))\bigr\rVert^2\right]\right)^{1/2}
  \le \lVert \mu(0, 0)\rVert + \frac{L}{2}\bigl(\mathbb{E}[\lVert X\rVert^2]\bigr)^{1/2} +
    \frac{L}{2}\bigl(\mathbb{E}[\lVert Y\rVert^2]\bigr)^{1/2}.$ -/
theorem IsTwoArgLipschitz.sqrt_integral_norm_lawSliceExpectation_sq_le
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L) (hL : 0 ≤ L)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    √(∫ ω, ‖lawSliceExpectation μ Y P (X ω)‖ ^ 2 ∂P) ≤
      ‖μ (0, 0)‖ + (L / 2) * √(∫ ω, ‖X ω‖ ^ 2 ∂P) + (L / 2) * √(∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
  let C := ‖μ (0, 0)‖ + (L / 2) * √(∫ ω, ‖Y ω‖ ^ 2 ∂P)
  have hC_def : C = ‖μ (0, 0)‖ + (L / 2) * √(∫ ω, ‖Y ω‖ ^ 2 ∂P) := rfl
  have h_meas : AEStronglyMeasurable (fun ω ↦ ‖lawSliceExpectation μ Y P (X ω)‖ ^ 2) P :=
    (((hμ.continuous_lawSliceExpectation (hY.integrable one_le_two)).comp_aestronglyMeasurable
      hX.aestronglyMeasurable).norm).pow 2
  have h_bound := sqrt_integral_sq_le_add_mul_sqrt_norm_sq (Z := X) (C := C) (a := L / 2)
    (by positivity) (by positivity) h_meas hX fun ω ↦ by
      have h1 := hμ.norm_lawSliceExpectation_le_sqrt_integral_sq hL hY (X ω)
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [h1, hC_def]) 2
  linarith [h_bound, hC_def]

/-- **Self-interaction second-moment bound**:
$\left(\mathbb{E}\!\left[\bigl\lVert \Phi_{\mu, X}(X(\omega))\bigr\rVert^2\right]\right)^{1/2}
  \le \lVert \mu(0, 0)\rVert + L\bigl(\mathbb{E}[\lVert X\rVert^2]\bigr)^{1/2}.$ -/
theorem IsTwoArgLipschitz.sqrt_integral_norm_lawSliceExpectation_self_sq_le
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L) (hL : 0 ≤ L)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : MemLp X 2 P) :
    √(∫ ω, ‖lawSliceExpectation μ X P (X ω)‖ ^ 2 ∂P) ≤
      ‖μ (0, 0)‖ + L * √(∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  calc
    √(∫ ω, ‖lawSliceExpectation μ X P (X ω)‖ ^ 2 ∂P) ≤
        ‖μ (0, 0)‖ + (L / 2) * √(∫ ω, ‖X ω‖ ^ 2 ∂P) + (L / 2) * √(∫ ω, ‖X ω‖ ^ 2 ∂P) :=
      hμ.sqrt_integral_norm_lawSliceExpectation_sq_le hL hX hX
    _ = ‖μ (0, 0)‖ + L * √(∫ ω, ‖X ω‖ ^ 2 ∂P) := by ring

/-- Single-time $L^2(\Omega)$ difference bound for the slice expectation:
$\left(\mathbb{E}\!\left[\bigl\lVert \Phi_{\mu, Y_1}(X_1) -
  \Phi_{\mu, Y_2}(X_2)\bigr\rVert^2\right]\right)^{1/2} \le
  \frac{L}{2}\bigl(\mathbb{E}[\lVert X_1 - X_2\rVert^2]\bigr)^{1/2} +
  \frac{L}{2}\bigl(\mathbb{E}[\lVert Y_1 - Y_2\rVert^2]\bigr)^{1/2}.$ -/
theorem IsTwoArgLipschitz.sqrt_integral_norm_lawSliceExpectation_sub_sq_le
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E × E → E} {L : ℝ} (hμ : IsTwoArgLipschitz μ L) (hL : 0 ≤ L)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X₁ X₂ Y₁ Y₂ : Ω → E}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P)
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) :
    √(∫ ω, ‖lawSliceExpectation μ Y₁ P (X₁ ω) - lawSliceExpectation μ Y₂ P (X₂ ω)‖ ^ 2 ∂P) ≤
      (L / 2) * √(∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂P) + (L / 2) * √(∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P) := by
  let C := (L / 2) * √(∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P)
  have hC_def : C = (L / 2) * √(∫ ω, ‖Y₁ ω - Y₂ ω‖ ^ 2 ∂P) := rfl
  have h_meas1 : AEStronglyMeasurable (fun ω ↦ lawSliceExpectation μ Y₁ P (X₁ ω)) P :=
    (hμ.continuous_lawSliceExpectation (hY₁.integrable one_le_two)).comp_aestronglyMeasurable
      hX₁.aestronglyMeasurable
  have h_meas2 : AEStronglyMeasurable (fun ω ↦ lawSliceExpectation μ Y₂ P (X₂ ω)) P :=
    (hμ.continuous_lawSliceExpectation (hY₂.integrable one_le_two)).comp_aestronglyMeasurable
      hX₂.aestronglyMeasurable
  have h_bound := sqrt_integral_sq_le_add_mul_sqrt_norm_sq
    (g := fun ω ↦ ‖lawSliceExpectation μ Y₁ P (X₁ ω) - lawSliceExpectation μ Y₂ P (X₂ ω)‖)
    (Z := X₁ - X₂) (C := C) (a := L / 2)
    (by positivity) (by positivity) ((h_meas1.sub h_meas2).norm.pow 2) (hX₁.sub hX₂) fun ω ↦ by
      have h1 := hμ.norm_lawSliceExpectation_sub_le hL hY₁ hY₂ (X₁ ω) (X₂ ω)
      simp only [Pi.sub_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [h1, hC_def]) 2
  simp only [Pi.sub_apply] at h_bound
  linarith [h_bound, hC_def]

end ProbabilityTheory

end TwoArgLipschitz

section DisintegrationAndUnifTime

open MeasureTheory Filter Set

namespace ProbabilityTheory

variable {Ω S₁ S₂ E : Type*} {m m₀ : MeasurableSpace Ω}

private lemma indepFun_integrable_prod [MeasurableSpace S₁] [MeasurableSpace S₂]
    [NormedAddCommGroup E] {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X : Ω → S₁} {Y : Ω → S₂}
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {φ : S₁ × S₂ → E} (hφ : StronglyMeasurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    Integrable φ ((P.map X).prod (P.map Y)) := by
  have h_map_prod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY
  rw [← h_map_prod]
  exact (integrable_map_measure hφ.aestronglyMeasurable (hX.prodMk hY)).mpr hφ_int

/-- If $X : \Omega \to S_1$ and $Y : \Omega \to S_2$ are independent on $(\Omega, P)$ and
$\varphi : S_1 \times S_2 \to E$ is strongly measurable with $\omega \mapsto \varphi(X(\omega),
Y(\omega))$ integrable, then $\omega \mapsto \Phi_{\varphi, Y}(X(\omega))$ is Bochner integrable. -/
theorem IndepFun.integrable_lawSliceExpectation [MeasurableSpace S₁] [MeasurableSpace S₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {X : Ω → S₁} {Y : Ω → S₂} (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {φ : S₁ × S₂ → E} (hφ : StronglyMeasurable φ) (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    Integrable (fun ω ↦ lawSliceExpectation φ Y P (X ω)) P := by
  have hφ_prod := indepFun_integrable_prod hXY hX hY hφ hφ_int
  have h_prod_int : Integrable (fun x : S₁ ↦ ∫ y, φ (x, y) ∂(P.map Y)) (P.map X) :=
    hφ_prod.integral_prod_left
  have h_int_comp : Integrable (fun ω ↦ ∫ y, φ (X ω, y) ∂(P.map Y)) P :=
    (integrable_map_measure h_prod_int.aestronglyMeasurable hX).mp h_prod_int
  refine h_int_comp.congr (Eventually.of_forall fun ω ↦ ?_)
  exact (lawSliceExpectation_eq_integral_map hY
    (hφ.comp_measurable measurable_prodMk_left).aestronglyMeasurable).symm

/-- **Unconditional disintegration of expectation**: if $X : \Omega \to S_1$ and $Y : \Omega \to
S_2$ are independent on $(\Omega, P)$ and $\varphi : S_1 \times S_2 \to E$ is strongly measurable
and integrable on $(X, Y)$,
$\int_\Omega \varphi(X(\omega), Y(\omega))\,\mathrm{d}P(\omega) =
\int_\Omega (\int_\Omega \varphi(X(\omega), Y(\omega'))\,\mathrm{d}P(\omega'))\,
\mathrm{d}P(\omega)$. -/
theorem IndepFun.integral_comp_prod_eq_integral_lawSliceExpectation
    [MeasurableSpace S₁] [MeasurableSpace S₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X : Ω → S₁} {Y : Ω → S₂} (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {φ : S₁ × S₂ → E} (hφ : StronglyMeasurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    ∫ ω, φ (X ω, Y ω) ∂P = ∫ ω, lawSliceExpectation φ Y P (X ω) ∂P := by
  have hφ_prod := indepFun_integrable_prod hXY hX hY hφ hφ_int
  have h1 : ∫ ω, φ (X ω, Y ω) ∂P = ∫ z, φ z ∂((P.map X).prod (P.map Y)) := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hXY,
      integral_map (hX.prodMk hY) hφ.aestronglyMeasurable]
  have h2 : ∫ z, φ z ∂((P.map X).prod (P.map Y)) =
      ∫ x, (∫ y, φ (x, y) ∂(P.map Y)) ∂(P.map X) := integral_prod φ hφ_prod
  have h3 : ∫ x, (∫ y, φ (x, y) ∂(P.map Y)) ∂(P.map X) =
      ∫ ω, (∫ y, φ (X ω, y) ∂(P.map Y)) ∂P :=
    integral_map hX hφ_prod.integral_prod_left.aestronglyMeasurable
  have h4 : (fun ω ↦ ∫ y, φ (X ω, y) ∂(P.map Y)) = fun ω ↦ lawSliceExpectation φ Y P (X ω) := by
    ext ω
    exact (lawSliceExpectation_eq_integral_map hY
      (hφ.comp_measurable measurable_prodMk_left).aestronglyMeasurable).symm
  rw [h1, h2, h3, h4]

/-- **Unconditional disintegration of expectation under identical distribution**: if $X : \Omega \to
S_1$ and $Y : \Omega \to S_2$ are independent on $(\Omega, P)$, $Y$ and $Y'$ satisfy
`ProbabilityTheory.IdentDistrib` under $P$, and $\varphi : S_1 \times S_2 \to E$ is strongly
measurable and integrable on $(X, Y)$, then
$\int_\Omega \varphi(X(\omega), Y(\omega))\,\mathrm{d}P(\omega) =
\int_\Omega (\int_\Omega \varphi(X(\omega), Y'(\omega'))\,\mathrm{d}P(\omega'))\,
\mathrm{d}P(\omega)$. -/
theorem IndepFun.integral_comp_prod_eq_integral_lawSliceExpectation_of_identDistrib
    [MeasurableSpace S₁] [MeasurableSpace S₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X : Ω → S₁} {Y Y' : Ω → S₂}
    (hXY : IndepFun X Y P) (hident : IdentDistrib Y Y' P P) (hX : AEMeasurable X P)
    {φ : S₁ × S₂ → E} (hφ : StronglyMeasurable φ) (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    ∫ ω, φ (X ω, Y ω) ∂P = ∫ ω, lawSliceExpectation φ Y' P (X ω) ∂P := by
  rw [hXY.integral_comp_prod_eq_integral_lawSliceExpectation hX hident.aemeasurable_fst hφ hφ_int]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact lawSliceExpectation_eq_of_identDistrib φ hident (X ω)
    (hφ.comp_measurable measurable_prodMk_left).aestronglyMeasurable

/-- **Disintegration of conditional expectation**: if $X : \Omega \to S_1$ is $m$-measurable,
$Y : \Omega \to S_2$ is measurable with $\sigma(Y)$ independent of $m$, and
$\varphi : S_1 \times S_2 \to E$ is strongly measurable with $\omega \mapsto \varphi(X(\omega),
Y(\omega))$ integrable, then
$\mathbb{E}[\omega \mapsto \varphi(X(\omega), Y(\omega)) \mid m](\omega) =^{\text{a.e.}}
\int_\Omega \varphi(X(\omega), Y(\omega'))\,\mathrm{d}P(\omega')$. -/
theorem condExp_comp_prod_ae_eq_lawSliceExpectation [MeasurableSpace S₁] [MeasurableSpace S₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (hm : m ≤ m₀)
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P] {X : Ω → S₁} {Y : Ω → S₂}
    (hX : Measurable[m] X) (hY : Measurable Y) (hindep : Indep m (MeasurableSpace.comap Y ‹_›) P)
    {φ : S₁ × S₂ → E} (hφ : StronglyMeasurable φ) (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    P[fun ω ↦ φ (X ω, Y ω) | m] =ᵐ[P] fun ω ↦ lawSliceExpectation φ Y P (X ω) := by
  have hX₀ : Measurable X := hX.mono hm le_rfl
  have hXY : IndepFun X Y P := indep_of_indep_of_le_left hindep (Measurable.comap_le hX)
  have hg_int : Integrable (fun ω ↦ lawSliceExpectation φ Y P (X ω)) P :=
    IndepFun.integrable_lawSliceExpectation hXY hX₀.aemeasurable hY.aemeasurable hφ hφ_int
  have hg_meas : StronglyMeasurable[m] (fun ω ↦ lawSliceExpectation φ Y P (X ω)) :=
    (stronglyMeasurable_lawSliceExpectation hφ hY).comp_measurable hX
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hφ_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_meas.aestronglyMeasurable
  have hs₀ : MeasurableSet s := hm s hs
  let X' : Ω → ℝ × S₁ := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, X ω)
  let ψ : (ℝ × S₁) × S₂ → E := fun p ↦ p.1.1 • φ (p.1.2, p.2)
  have hX'_m : Measurable[m] X' := (measurable_const.indicator hs).prodMk hX
  have hX'₀ : Measurable X' := hX'_m.mono hm le_rfl
  have hX'Y : IndepFun X' Y P := indep_of_indep_of_le_left hindep (Measurable.comap_le hX'_m)
  have hψ : StronglyMeasurable ψ :=
    (measurable_fst.fst).stronglyMeasurable.smul
      (hφ.comp_measurable (measurable_fst.snd.prodMk measurable_snd))
  have hψ_eq : (fun ω ↦ ψ (X' ω, Y ω)) = s.indicator (fun ω ↦ φ (X ω, Y ω)) := by
    ext ω
    by_cases hω : ω ∈ s
    · simp [X', ψ, hω]
    · simp [X', ψ, hω]
  have hψ_int : Integrable (fun ω ↦ ψ (X' ω, Y ω)) P := by
    rw [hψ_eq]
    exact hφ_int.indicator hs₀
  have h_slice_eq : (fun ω ↦ lawSliceExpectation ψ Y P (X' ω)) =
      s.indicator (fun ω ↦ lawSliceExpectation φ Y P (X ω)) := by
    ext ω
    by_cases hω : ω ∈ s
    · simp [X', ψ, lawSliceExpectation, hω]
    · simp [X', ψ, lawSliceExpectation, hω]
  rw [← integral_indicator hs₀, ← integral_indicator hs₀, ← h_slice_eq, ← hψ_eq]
  exact (IndepFun.integral_comp_prod_eq_integral_lawSliceExpectation
    hX'Y hX'₀.aemeasurable hY.aemeasurable hψ hψ_int).symm

/-- **Disintegration of conditional expectation under identical distribution**: if $X : \Omega \to
S_1$ is $m$-measurable, $Y : \Omega \to S_2$ is measurable with $\sigma(Y)$ independent of $m$, $Y$
and $Y'$ satisfy `ProbabilityTheory.IdentDistrib` under $P$, and $\varphi : S_1 \times S_2 \to E$ is
strongly measurable with $\omega \mapsto \varphi(X(\omega), Y(\omega))$ integrable, then
$\mathbb{E}[\omega \mapsto \varphi(X(\omega), Y(\omega)) \mid m](\omega) =^{\text{a.e.}}
\int_\Omega \varphi(X(\omega), Y'(\omega'))\,\mathrm{d}P(\omega')$. -/
theorem condExp_comp_prod_ae_eq_lawSliceExpectation_of_identDistrib
    [MeasurableSpace S₁] [MeasurableSpace S₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {X : Ω → S₁} {Y Y' : Ω → S₂} (hX : Measurable[m] X) (hY : Measurable Y)
    (hindep : Indep m (MeasurableSpace.comap Y ‹_›) P) (hident : IdentDistrib Y Y' P P)
    {φ : S₁ × S₂ → E} (hφ : StronglyMeasurable φ) (hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) P) :
    P[fun ω ↦ φ (X ω, Y ω) | m] =ᵐ[P] fun ω ↦ lawSliceExpectation φ Y' P (X ω) := by
  filter_upwards [condExp_comp_prod_ae_eq_lawSliceExpectation hm hX hY hindep hφ hφ_int] with ω hω
  rw [hω]
  exact lawSliceExpectation_eq_of_identDistrib φ hident (X ω)
    (hφ.comp_measurable measurable_prodMk_left).aestronglyMeasurable

/-- Pushforward characterization of `MeasureTheory.pdf.IsUniform` on $[0, 1]$: a map
$U : \Omega \to \mathbb{R}$ is uniformly distributed on $[0, 1]$ under $P$ if and only if its
pushforward law $P \circ U^{-1}$ equals Lebesgue measure restricted to $[0, 1]$. -/
@[grind =]
theorem isUniform_Icc_zero_one_iff_map_eq_restrict {U : Ω → ℝ} {P : Measure[m₀] Ω} :
    pdf.IsUniform U (Icc 0 1) P ↔ P.map U = volume.restrict (Icc 0 1) := by
  have hcond : cond (volume : Measure ℝ) (Icc 0 1) = volume.restrict (Icc 0 1) := by
    rw [cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  refine ⟨fun h ↦ h.map_eq.trans hcond, fun h ↦ ⟨?_, h.trans hcond.symm⟩⟩
  by_contra hmeas
  rcases eq_or_ne P 0 with rfl | hP
  · exact hmeas aemeasurable_zero_measure
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hmeas hP] at h
    have h1 : (Measure.dirac Classical.ofNonempty) {Classical.ofNonempty} =
        (volume.restrict (Icc (0 : ℝ) 1)) {Classical.ofNonempty} :=
      congrArg (fun μ : Measure ℝ ↦ μ {Classical.ofNonempty}) h
    simp at h1

/-- Non-vacuity witness: the identity map on $\mathbb{R}$ is uniformly distributed on $[0, 1]$ under
Lebesgue measure restricted to $[0, 1]$. -/
lemma isUniform_id_Icc_zero_one_restrict :
    pdf.IsUniform (id : ℝ → ℝ) (Icc 0 1) (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [isUniform_Icc_zero_one_iff_map_eq_restrict, Measure.map_id]

/-- Existential non-vacuity witness for `MeasureTheory.pdf.IsUniform` on $[0, 1]$ on a nontrivial
probability space with a non-almost-everywhere-zero random variable. -/
theorem exists_nontrivial_isUniform_Icc_zero_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (U : Ω → ℝ) (_ : ¬ (U =ᵐ[P] 0)),
      pdf.IsUniform U (Icc 0 1) P := by
  let P₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, Real.volume_Icc]⟩
  refine ⟨ℝ, inferInstance, inferInstance, P₀, hP₀, id, ?_, isUniform_id_Icc_zero_one_restrict⟩
  intro h_ae
  have h_sub : Icc (1 / 2 : ℝ) 1 ⊆ {x : ℝ | (id : ℝ → ℝ) x ≠ 0} := fun x hx ↦ by
    simp only [mem_ofPred_eq, id_eq]
    linarith [hx.1]
  have h_null : P₀ (Icc (1 / 2 : ℝ) 1) = 0 := measure_mono_null h_sub h_ae
  have h_inter : Icc (1 / 2 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = Icc (1 / 2 : ℝ) 1 :=
    inter_eq_left.mpr (Icc_subset_Icc_left (by norm_num))
  rw [Measure.restrict_apply measurableSet_Icc, h_inter, Real.volume_Icc] at h_null
  norm_num at h_null

/-- Non-tautology witness: no constant random variable on a probability space is uniformly
distributed on $[0, 1]$. -/
lemma not_isUniform_const_Icc_zero_one {P : Measure[m₀] Ω} [IsProbabilityMeasure P] (c : ℝ) :
    ¬ pdf.IsUniform (fun _ : Ω ↦ c) (Icc 0 1) P := by
  rw [isUniform_Icc_zero_one_iff_map_eq_restrict]
  intro h
  rw [Measure.map_const, measure_univ, one_smul] at h
  have h1 : (Measure.dirac c) {c} = (volume.restrict (Icc (0 : ℝ) 1)) {c} :=
    congrArg (fun μ : Measure ℝ ↦ μ {c}) h
  simp at h1

/-- **Uniform time-randomization integration**: if $U : \Omega \to \mathbb{R}$ is uniformly
distributed on $[0, 1]$ (`MeasureTheory.pdf.IsUniform`), $0 \le t$, and $h : \mathbb{R} \to E$ is
strongly measurable, then
$t \bullet \int_\Omega h(t\,U(\omega))\,\mathrm{d}P(\omega) = \int_0^t h(s)\,\mathrm{d}s$. -/
theorem _root_.MeasureTheory.pdf.IsUniform.smul_integral_comp_mul_eq_intervalIntegral
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Ω → ℝ} {P : Measure[m₀] Ω}
    (hU : pdf.IsUniform U (Icc 0 1) P) {h : ℝ → E}
    (hh : StronglyMeasurable h) {t : ℝ} (ht : 0 ≤ t) :
    t • ∫ ω, h (t * U ω) ∂P = ∫ s in 0..t, h s := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have h_comp_meas : AEStronglyMeasurable (fun u : ℝ ↦ h (t * u)) (P.map U) :=
      (hh.comp_measurable (measurable_const.mul measurable_id)).aestronglyMeasurable
    rw [← integral_map hU.aemeasurable h_comp_meas,
      isUniform_Icc_zero_one_iff_map_eq_restrict.mp hU, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_mul_left (fun s ↦ h s) (ne_of_gt ht_pos),
      mul_zero, mul_one, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]

/-- **Uniform time-randomization integration** for real-valued functions: if
$U : \Omega \to \mathbb{R}$ is uniformly distributed on $[0, 1]$ (`MeasureTheory.pdf.IsUniform`),
$0 \le t$, and $h : \mathbb{R} \to \mathbb{R}$ is strongly measurable,
$t \int_\Omega h(t\,U(\omega))\,\mathrm{d}P(\omega) = \int_0^t h(s)\,\mathrm{d}s$. -/
theorem _root_.MeasureTheory.pdf.IsUniform.mul_integral_comp_mul_eq_intervalIntegral
    {U : Ω → ℝ} {P : Measure[m₀] Ω} (hU : pdf.IsUniform U (Icc 0 1) P)
    {h : ℝ → ℝ} (hh : StronglyMeasurable h) {t : ℝ} (ht : 0 ≤ t) :
    t * ∫ ω, h (t * U ω) ∂P = ∫ s in 0..t, h s :=
  hU.smul_integral_comp_mul_eq_intervalIntegral hh ht

/-- **Uniform time-randomization identity for slice expectations**: for $0 \le t$ and
$U \sim \mathrm{Unif}([0, 1])$,
$t \bullet \int_\Omega \Phi_{\mu, Y_{t U(u)}}(X_{t U(u)}(\omega))\,\mathrm{d}P(u) =
\int_0^t \Phi_{\mu, Y_s}(X_s(\omega))\,\mathrm{d}s$. -/
theorem _root_.MeasureTheory.pdf.IsUniform.smul_integral_lawSliceExpectation_eq_intervalIntegral
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : E × E → E} {P : Measure[m₀] Ω}
    {U : Ω → ℝ} (hU : pdf.IsUniform U (Icc 0 1) P)
    {X Y : ℝ → Ω → E} {t : ℝ} (ht : 0 ≤ t) (ω : Ω)
    (h_slice_meas : StronglyMeasurable (fun s ↦ lawSliceExpectation μ (Y s) P (X s ω))) :
    t • ∫ u, lawSliceExpectation μ (Y (t * U u)) P (X (t * U u) ω) ∂P =
      ∫ s in 0..t, lawSliceExpectation μ (Y s) P (X s ω) :=
  hU.smul_integral_comp_mul_eq_intervalIntegral h_slice_meas ht

/-- **Time-randomized conditional expectation disintegration identity**: if $X : \Omega \to S_1$
is $m$-measurable, $Y : \Omega \to S_2$ and $U : \Omega \to \mathbb{R}$ are measurable with
$U \sim \mathrm{Unif}([0, 1])$ independent of $Y$ and $\sigma(U, Y)$ independent of $m$, and
$\varphi : \mathbb{R} \to S_1 \times S_2 \to E$ is jointly strongly measurable with
$\omega \mapsto \varphi(t\,U(\omega), (X(\omega), Y(\omega)))$ integrable, then for $0 \le t$,
$t \bullet \mathbb{E}[\omega' \mapsto
\varphi(t\,U(\omega'), (X(\omega'), Y(\omega'))) \mid m](\omega)
=^{\text{a.e.}} \int_0^t \Phi_{\varphi(s), Y}(X(\omega))\,\mathrm{d}s$. -/
theorem mul_condExp_unif_time_ae_eq_intervalIntegral_lawSliceExpectation
    [MeasurableSpace S₁] [MeasurableSpace S₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hm : m ≤ m₀) {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {X : Ω → S₁} {Y : Ω → S₂} {U : Ω → ℝ} (hX : Measurable[m] X) (hY : Measurable Y)
    (hU_meas : Measurable U) (hU : pdf.IsUniform U (Icc 0 1) P) (hUY : IndepFun U Y P)
    (hindep : Indep m (MeasurableSpace.comap (fun ω ↦ (U ω, Y ω)) inferInstance) P)
    {φ : ℝ → S₁ × S₂ → E} (hφ : StronglyMeasurable (fun p : ℝ × S₁ × S₂ ↦ φ p.1 p.2))
    {t : ℝ} (ht : 0 ≤ t) (hφ_int : Integrable (fun ω ↦ φ (t * U ω) (X ω, Y ω)) P) :
    (fun ω ↦ t • P[fun ω' ↦ φ (t * U ω') (X ω', Y ω') | m] ω) =ᵐ[P]
      fun ω ↦ ∫ s in 0..t, lawSliceExpectation (φ s) Y P (X ω) := by
  let ψ : S₁ × (ℝ × S₂) → E := fun q ↦ φ (t * q.2.1) (q.1, q.2.2)
  have hψ : StronglyMeasurable ψ :=
    hφ.comp_measurable ((measurable_const.mul measurable_snd.fst).prodMk
      (measurable_fst.prodMk measurable_snd.snd))
  have h_ce := condExp_comp_prod_ae_eq_lawSliceExpectation hm hX (hU_meas.prodMk hY)
    hindep hψ hφ_int
  have hX₀ : Measurable X := hX.mono hm le_rfl
  have hψ_prod : Integrable ψ ((P.map X).prod (P.map (fun ω ↦ (U ω, Y ω)))) :=
    indepFun_integrable_prod
      (indep_of_indep_of_le_left hindep (Measurable.comap_le hX))
      hX₀.aemeasurable (hU_meas.prodMk hY).aemeasurable hψ hφ_int
  have h_ae_int : ∀ᵐ ω ∂P, Integrable (fun ω' ↦ φ (t * U ω') (X ω, Y ω')) P := by
    refine (ae_of_ae_map hX₀.aemeasurable hψ_prod.prod_right_ae).mono fun ω hω ↦ ?_
    have hψ_x : StronglyMeasurable (fun z : ℝ × S₂ ↦ ψ (X ω, z)) :=
      hψ.comp_measurable (measurable_const.prodMk measurable_id)
    exact (integrable_map_measure hψ_x.aestronglyMeasurable (hU_meas.prodMk hY).aemeasurable).mp hω
  filter_upwards [h_ce, h_ae_int] with ω hω_ce hω_int
  rw [hω_ce]
  have h_slice_meas : StronglyMeasurable (fun s : ℝ ↦ lawSliceExpectation (φ s) Y P (X ω)) :=
    stronglyMeasurable_lawSliceExpectation
      (hφ.comp_measurable (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) hY
  have h_fub : lawSliceExpectation ψ (fun ω' ↦ (U ω', Y ω')) P (X ω) =
      ∫ u, lawSliceExpectation (φ (t * U u)) Y P (X ω) ∂P :=
    hUY.integral_comp_prod_eq_integral_lawSliceExpectation hU.aemeasurable hY.aemeasurable
      (hφ.comp_measurable
        ((measurable_const.mul measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
      hω_int
  rw [h_fub]
  exact hU.smul_integral_comp_mul_eq_intervalIntegral h_slice_meas ht

end ProbabilityTheory

end DisintegrationAndUnifTime
