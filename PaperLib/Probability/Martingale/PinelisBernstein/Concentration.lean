module

public import PaperLib.Probability.Martingale.PinelisBernstein.CoshIncrement
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Probability.Martingale.MatrixFreedman
import PaperLib.Probability.Martingale.Transform.Isometry
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Dimension-Free Pinelis–Bernstein and Localized Pinelis–Bernstein Concentration

This module develops Pinelis's (1994) and Tarrès–Yao's (2014) dimension-free concentration
inequalities for discrete-time martingales taking values in an arbitrary complete real inner
product space $H$ (with no finite-dimensionality or separability assumption on $H$ and no standard
Borel assumption on the underlying probability space $\Omega$):

1. **Conditional hyperbolic-cosine step and Pinelis supermartingale
   (`MeasureTheory.pinelisProcess`, `MeasureTheory.Martingale.condExp_cosh_mul_norm_le`,
   `MeasureTheory.Martingale.integral_pinelisProcess_le_one`,
   `MeasureTheory.Martingale.supermartingale_pinelisProcess`,
   `MeasureTheory.Martingale.integral_cosh_mul_norm_le`)**: combining
   `InnerProductSpace.cosh_mul_norm_add_le_freedmanCumulant` with Bochner bilinear conditional
   expectation yields the one-step conditional bound
   $$\mathbb{E}_\mu[\cosh(\lambda \|M_{k+1}\|) \mid \mathcal{F}_k]
     \le \exp\bigl(\psi_R(\lambda) \, \mathbb{E}_\mu[\|M_{k+1} - M_k\|^2 \mid \mathcal{F}_k]\bigr)
       \cosh(\lambda \|M_k\|)$$
   and the global moment estimate $\int_\Omega \cosh(\lambda \|M_T\|) \, \mathrm{d}\mu \le
   \exp(\psi_R(\lambda) V)$ under $\langle M \rangle_T \le V$ a.s.
2. **Standard Pinelis–Bernstein inequalities
   (`MeasureTheory.Martingale.measureReal_norm_ge_le_pinelisBernstein`,
   `MeasureTheory.Martingale.measureReal_norm_gt_quantile_le_pinelisBernstein`,
   `MeasureTheory.Martingale.measureReal_norm_ge_quantile_le_pinelisBernstein`)**: exponential tail
   bound $2 \exp(-\varepsilon^2 / (2(V + R \varepsilon / 3)))$ ($V > 0$, $\varepsilon \ge 0$) and
   explicit quantile bound $\sqrt{2 V \log(2 / \delta)} + \frac{2}{3} R \log(2 / \delta)$ for all
   $V \ge 0$, $R \ge 0$, and $\delta \in (0, 1)$ (handling $V = 0$ and $R = 0$ cleanly).
3. **Localized Pinelis–Bernstein inequalities and difference-sum / confidence-envelope corollaries
   (`MeasureTheory.Martingale.measureReal_norm_gt_and_predictableQuadVariation_le`,
   `MeasureTheory.Martingale.measureReal_norm_ge_and_predictableQuadVariation_le`,
   `MeasureTheory.Martingale.measureReal_exists_norm_ge_and_predictableQuadVariation_le`,
   `MeasureTheory.Martingale.measureReal_norm_gt_le_add_measureReal_quadVar_gt`,
   `MeasureTheory.Martingale.measureReal_norm_gt_le_of_measureReal_quadVar_gt_le`,
   `MeasureTheory.martingale_sum_range_of_condExp_eq_zero`,
   `MeasureTheory.measureReal_norm_sum_gt_and_quadVar_le_pinelisBernstein`,
   `MeasureTheory.measureReal_norm_sum_gt_quantile_le_pinelisBernstein`,
   `MeasureTheory.measureReal_norm_sum_ge_and_quadVar_le_pinelisBernstein`)**: predictable
   truncation by $\mathbf{1}_{\{\langle M \rangle_{k+1} \le V\}}$ eliminates the global a.s.
   quadratic-variation hypothesis.
4. **Infinite-dimensional realizability and hypothesis-sharpness witnesses
   (`MeasureTheory.exists_infiniteDimensional_martingale_pinelisBernstein`,
   `MeasureTheory.exists_adapted_violating_pinelisBernstein_without_martingale`,
   `MeasureTheory.exists_martingale_violating_pinelisBernstein_without_quadVar_le`)** on
   $\ell^2(\mathbb{N}; \mathbb{R})$ and the fair-coin probability space over `Bool`.

## Main declarations

* `MeasureTheory.pinelisProcess`, `MeasureTheory.pinelisProcess_def`,
  `MeasureTheory.StronglyAdapted.pinelisProcess`,
  `MeasureTheory.ae_norm_le_mul_of_increment_le`.
* `MeasureTheory.Martingale.condExp_cosh_mul_norm_le`,
  `MeasureTheory.Martingale.condExp_pinelisProcess_le`,
  `MeasureTheory.Martingale.integral_pinelisProcess_le_one`,
  `MeasureTheory.Martingale.supermartingale_pinelisProcess`,
  `MeasureTheory.Martingale.integral_cosh_mul_norm_le`.
* `MeasureTheory.Martingale.measureReal_norm_ge_le_pinelisBernstein`,
  `MeasureTheory.Martingale.measureReal_norm_gt_quantile_le_pinelisBernstein`,
  `MeasureTheory.Martingale.measureReal_norm_ge_quantile_le_pinelisBernstein`.
* `MeasureTheory.Martingale.measureReal_norm_gt_and_predictableQuadVariation_le`,
  `MeasureTheory.Martingale.measureReal_norm_ge_and_predictableQuadVariation_le`,
  `MeasureTheory.Martingale.measureReal_exists_norm_ge_and_predictableQuadVariation_le`,
  `MeasureTheory.Martingale.measureReal_norm_gt_le_add_measureReal_quadVar_gt`,
  `MeasureTheory.Martingale.measureReal_norm_gt_le_of_measureReal_quadVar_gt_le`.
* `MeasureTheory.martingale_sum_range_of_condExp_eq_zero`,
  `MeasureTheory.measureReal_norm_sum_gt_and_quadVar_le_pinelisBernstein`,
  `MeasureTheory.measureReal_norm_sum_gt_quantile_le_pinelisBernstein`,
  `MeasureTheory.measureReal_norm_sum_ge_and_quadVar_le_pinelisBernstein`.
* `MeasureTheory.exists_infiniteDimensional_martingale_pinelisBernstein`,
  `MeasureTheory.exists_adapted_violating_pinelisBernstein_without_martingale`,
  `MeasureTheory.exists_martingale_violating_pinelisBernstein_without_quadVar_le`.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace lp

namespace MeasureTheory

/-! ### 1. Compensated hyperbolic-cosine process and conditional step -/

section ConditionalStep

/-- Pinelis's compensated hyperbolic-cosine process
$Z_n^{(\lambda)}(\omega) = \exp(-\psi_R(\lambda) \langle M \rangle_n(\omega))
\cosh(\lambda \|M_n(\omega)\|)$ associated with a discrete-time normed-space process `M`,
filtration `ℱ`, measure `μ`, increment bound `R`, and tilt `lam`. -/
def pinelisProcess {Ω H : Type*} [SeminormedAddCommGroup H] {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (R lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-freedmanCumulant R lam * predictableQuadVariation M ℱ μ n ω) *
    Real.cosh (lam * ‖M n ω‖)

/-- Definitional equation for `MeasureTheory.pinelisProcess`. -/
theorem pinelisProcess_def {Ω H : Type*} [SeminormedAddCommGroup H] {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (R lam : ℝ) (n : ℕ) (ω : Ω) :
    pinelisProcess M ℱ μ R lam n ω =
      Real.exp (-freedmanCumulant R lam * predictableQuadVariation M ℱ μ n ω) *
        Real.cosh (lam * ‖M n ω‖) :=
  (rfl)

@[simp, grind =]
theorem pinelisProcess_zero_lam {Ω H : Type*} [SeminormedAddCommGroup H]
    {m0 : MeasurableSpace Ω} (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (R : ℝ) (n : ℕ) (ω : Ω) :
    pinelisProcess M ℱ μ R 0 n ω = 1 := by
  simp [pinelisProcess_def]

theorem pinelisProcess_pos {Ω H : Type*} [SeminormedAddCommGroup H] {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (R lam : ℝ) (n : ℕ) (ω : Ω) :
    0 < pinelisProcess M ℱ μ R lam n ω :=
  mul_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem pinelisProcess_nonneg {Ω H : Type*} [SeminormedAddCommGroup H] {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (R lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ pinelisProcess M ℱ μ R lam n ω :=
  (pinelisProcess_pos M ℱ μ R lam n ω).le

@[simp]
theorem pinelisProcess_zero_of_eq_zero {Ω H : Type*} [SeminormedAddCommGroup H]
    {m0 : MeasurableSpace Ω} {M : ℕ → Ω → H} (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (R lam : ℝ) {ω : Ω} (hM0 : M 0 ω = 0) :
    pinelisProcess M ℱ μ R lam 0 ω = 1 := by
  simp [pinelisProcess_def, hM0]

/-- Strong adaptedness of `MeasureTheory.pinelisProcess` for any strongly adapted process `M`. -/
theorem StronglyAdapted.pinelisProcess {Ω H : Type*} [SeminormedAddCommGroup H]
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {M : ℕ → Ω → H}
    (hM : StronglyAdapted ℱ M) (μ : Measure Ω) (R lam : ℝ) :
    StronglyAdapted ℱ (MeasureTheory.pinelisProcess M ℱ μ R lam) := fun n ↦
  (Real.continuous_exp.comp_stronglyMeasurable
    ((stronglyAdapted_predictableQuadVariation M ℱ μ n).const_mul (-freedmanCumulant R lam))).mul
    (Real.continuous_cosh.comp_stronglyMeasurable ((hM n).norm.const_mul lam))

/-- Horizon norm bound from bounded increments: if `M 0 =ᵐ[μ] 0` and
`‖M (k + 1) - M k‖ ≤ R` almost everywhere for every `k < T`, then `‖M k‖ ≤ k * R` almost everywhere
for every `k ≤ T`. -/
theorem ae_norm_le_mul_of_increment_le {Ω H : Type*} [SeminormedAddCommGroup H]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} {M : ℕ → Ω → H} (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R : ℝ} (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    {k : ℕ} (hk : k ≤ T) :
    ∀ᵐ ω ∂μ, ‖M k ω‖ ≤ k * R := by
  induction k with
  | zero =>
    filter_upwards [hM0] with ω hω
    simp [hω]
  | succ m ih =>
    have hmT : m < T := Nat.lt_of_succ_le hk
    filter_upwards [ih hmT.le, hbdd m hmT] with ω h1 h2
    have htri : ‖M (m + 1) ω‖ ≤ ‖M m ω‖ + ‖M (m + 1) ω - M m ω‖ := by
      simpa only [add_sub_cancel] using norm_add_le (M m ω) (M (m + 1) ω - M m ω)
    push_cast
    linarith

section SeminormedStepHelpers

private lemma cosh_le_cosh_of_nonneg_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.cosh u ≤ Real.cosh v := by
  have he1 : Real.exp u ≤ Real.exp v := Real.exp_le_exp.mpr huv
  have he2 : 1 ≤ Real.exp (u + v) := Real.one_le_exp (by linarith)
  have hid : Real.cosh v - Real.cosh u =
      (Real.exp v - Real.exp u) * (Real.exp (u + v) - 1) / (2 * Real.exp (u + v)) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, Real.exp_neg, Real.exp_neg]
    have hne1 : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hne2 : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
    field_simp; ring
  have hnonneg : 0 ≤ (Real.exp v - Real.exp u) * (Real.exp (u + v) - 1) /
      (2 * Real.exp (u + v)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr he2)) (by positivity)
  linarith

variable {Ω H : Type*} [SeminormedAddCommGroup H] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m0}

private lemma integrable_cosh_mul_norm_of_le [IsProbabilityMeasure μ]
    {M : ℕ → Ω → H} (hM : StronglyAdapted ℱ M) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R : ℝ} (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) (hk : k ≤ T) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖M k ω‖)) μ := by
  have hmeas : StronglyMeasurable (fun ω ↦ Real.cosh (lam * ‖M k ω‖)) :=
    Real.continuous_cosh.comp_stronglyMeasurable (((hM k).mono (ℱ.le k)).norm.const_mul lam)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.cosh (lam * (k * R))) ?_
  filter_upwards [ae_norm_le_mul_of_increment_le hM0 hbdd hk] with ω hω
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
  exact cosh_le_cosh_of_nonneg_le (mul_nonneg hlam (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hω hlam)

private lemma integrable_pinelisProcess_of_le [IsProbabilityMeasure μ]
    {M : ℕ → Ω → H} (hM : StronglyAdapted ℱ M) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R lam : ℝ}
    (hbdd : ∀ j < T, ∀ᵐ ω ∂μ, ‖M (j + 1) ω - M j ω‖ ≤ R)
    (hlam : 0 ≤ lam) (hlamR : lam * R < 3) (n : ℕ) (hn : n ≤ T) :
    Integrable (pinelisProcess M ℱ μ R lam n) μ := by
  have hadp := (hM.pinelisProcess μ R lam n).mono (ℱ.le n)
  have hψ : 0 ≤ freedmanCumulant R lam := freedmanCumulant_nonneg hlamR
  refine Integrable.of_bound hadp.aestronglyMeasurable (Real.cosh (lam * (n * R))) ?_
  filter_upwards [ae_norm_le_mul_of_increment_le hM0 hbdd hn,
    ae_nonneg_predictableQuadVariation M ℱ μ] with ω hMn hQn
  rw [Real.norm_of_nonneg (pinelisProcess_nonneg M ℱ μ R lam n ω), pinelisProcess_def]
  have hexp1 : Real.exp (-freedmanCumulant R lam * predictableQuadVariation M ℱ μ n ω) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]; nlinarith [hQn n]
  have hcosh : Real.cosh (lam * ‖M n ω‖) ≤ Real.cosh (lam * (n * R)) :=
    cosh_le_cosh_of_nonneg_le (mul_nonneg hlam (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hMn hlam)
  calc Real.exp (-freedmanCumulant R lam * predictableQuadVariation M ℱ μ n ω) *
        Real.cosh (lam * ‖M n ω‖)
      ≤ 1 * Real.cosh (lam * (n * R)) :=
        mul_le_mul hexp1 hcosh (Real.cosh_pos _).le zero_le_one
    _ = Real.cosh (lam * (n * R)) := one_mul _

end SeminormedStepHelpers

section HilbertConditional

variable {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℕ m0}

private lemma condExp_increment_eq_zero' [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (k : ℕ) :
    μ[M (k + 1) - M k | ℱ k] =ᵐ[μ] 0 := by
  refine (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)).trans ?_
  filter_upwards [hM.condExp_ae_eq (Nat.le_succ k),
    (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k)
      (hM.integrable k)).eventuallyEq] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply, h1, h2, sub_self]

/-- **One-step conditional Pinelis–Bernstein inequality**: for an $H$-valued martingale $M$ on a
probability space with $M_0 = 0$ a.s. and $\|M_{j+1} - M_j\| \le R$ a.s. for $j < T$ ($0 \le R$),
every $k < T$ and $0 \le \lambda$ with $\lambda R < 3$ satisfy
$$\mathbb{E}_\mu[\cosh(\lambda \|M_{k+1}\|) \mid \mathcal{F}_k] \le
  \exp\bigl(\psi_R(\lambda) \, \mathbb{E}_\mu[\|M_{k+1} - M_k\|^2 \mid \mathcal{F}_k]\bigr)
  \cosh(\lambda \|M_k\|) \quad \mu\text{-a.e.}$$ -/
theorem Martingale.condExp_cosh_mul_norm_le [IsProbabilityMeasure μ]
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R lam : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ j < T, ∀ᵐ ω ∂μ, ‖M (j + 1) ω - M j ω‖ ≤ R)
    (hlam : 0 ≤ lam) (hlamR : lam * R < 3) {k : ℕ} (hk : k < T) :
    μ[fun ω ↦ Real.cosh (lam * ‖M (k + 1) ω‖) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ Real.exp (freedmanCumulant R lam *
        μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω) *
        Real.cosh (lam * ‖M k ω‖) := by
  let Ck : Ω → ℝ := fun ω ↦ Real.cosh (lam * ‖M k ω‖)
  let Ck1 : Ω → ℝ := fun ω ↦ Real.cosh (lam * ‖M (k + 1) ω‖)
  let Δ : Ω → H := fun ω ↦ M (k + 1) ω - M k ω
  let U : Ω → H := fun ω ↦ (lam ^ 2 * Real.sincosh (lam * ‖M k ω‖)) • M k ω
  let ψ : ℝ := freedmanCumulant R lam
  let v : Ω → ℝ := μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k]
  have hCk_meas : StronglyMeasurable[ℱ k] Ck :=
    Real.continuous_cosh.comp_stronglyMeasurable ((hM.stronglyMeasurable k).norm.const_mul lam)
  have hCk_int : Integrable Ck μ :=
    integrable_cosh_mul_norm_of_le hM.stronglyAdapted hM0 hbdd hlam k hk.le
  have hCk1_int : Integrable Ck1 μ :=
    integrable_cosh_mul_norm_of_le hM.stronglyAdapted hM0 hbdd hlam (k + 1)
      (Nat.succ_le_of_lt hk)
  have hU_meas : StronglyMeasurable[ℱ k] U :=
    ((Real.continuous_sincosh.comp_stronglyMeasurable
      ((hM.stronglyMeasurable k).norm.const_mul lam)).const_mul (lam ^ 2)).smul
      (hM.stronglyMeasurable k)
  have hΔ_meas : StronglyMeasurable Δ :=
    ((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hM.stronglyMeasurable k).mono (ℱ.le k))
  have hinner_int : Integrable (fun ω ↦ ⟪U ω, Δ ω⟫_ℝ) μ := by
    have hmeas : StronglyMeasurable (fun ω ↦ ⟪U ω, Δ ω⟫_ℝ) :=
      (hU_meas.mono (ℱ.le k)).inner hΔ_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (lam ^ 2 * Real.cosh (lam * (k * R)) * (k * R) * R) ?_
    filter_upwards [ae_norm_le_mul_of_increment_le hM0 hbdd hk.le, hbdd k hk] with ω hMk hΔk
    rw [Real.norm_eq_abs]
    have hU_le : ‖U ω‖ ≤ lam ^ 2 * Real.cosh (lam * (k * R)) * (k * R) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg lam) (Real.sincosh_nonneg _))]
      have hsinc : Real.sincosh (lam * ‖M k ω‖) ≤ Real.cosh (lam * (k * R)) :=
        (Real.sincosh_le_cosh _).trans (cosh_le_cosh_of_nonneg_le
          (mul_nonneg hlam (norm_nonneg _)) (mul_le_mul_of_nonneg_left hMk hlam))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsinc (sq_nonneg lam)) hMk (norm_nonneg _)
        (by positivity)
    exact (abs_real_inner_le_norm (U ω) (Δ ω)).trans
      (mul_le_mul hU_le hΔk (norm_nonneg _) (by positivity))
  have hcond_inner : μ[fun ω ↦ ⟪U ω, Δ ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
    have hpull : μ[fun ω ↦ ⟪U ω, Δ ω⟫_ℝ | ℱ k] =ᵐ[μ]
        fun ω ↦ ⟪U ω, μ[M (k + 1) - M k | ℱ k] ω⟫_ℝ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hU_meas hinner_int
        ((hM.integrable (k + 1)).sub (hM.integrable k))
    filter_upwards [hpull, condExp_increment_eq_zero' hM k] with ω hp hz
    rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]
  have hΔ2_int : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) μ := by
    refine Integrable.of_bound (hΔ_meas.norm.pow 2).aestronglyMeasurable (R ^ 2) ?_
    filter_upwards [hbdd k hk] with ω hΔk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hΔk 2
  have hrem_int : Integrable (fun ω ↦ Ck ω * (ψ * ‖Δ ω‖ ^ 2)) μ := by
    have hmeas : StronglyMeasurable (fun ω ↦ Ck ω * (ψ * ‖Δ ω‖ ^ 2)) :=
      (hCk_meas.mono (ℱ.le k)).mul ((hΔ_meas.norm.pow 2).const_mul ψ)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.cosh (lam * (k * R)) * (|ψ| * R ^ 2)) ?_
    filter_upwards [ae_norm_le_mul_of_increment_le hM0 hbdd hk.le, hbdd k hk] with ω hMk hΔk
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.cosh_pos _).le,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul
      (cosh_le_cosh_of_nonneg_le (mul_nonneg hlam (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hMk hlam))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔk 2) (abs_nonneg ψ))
      (by positivity) (by positivity)
  have hcond_rem : μ[fun ω ↦ Ck ω * (ψ * ‖Δ ω‖ ^ 2) | ℱ k] =ᵐ[μ]
      fun ω ↦ Ck ω * (ψ * v ω) := by
    have hp1 := condExp_mul_of_stronglyMeasurable_left hCk_meas hrem_int (hΔ2_int.const_mul ψ)
    have hp2 : μ[fun ω ↦ ψ * ‖Δ ω‖ ^ 2 | ℱ k] =ᵐ[μ] ψ • v := condExp_smul ψ _ (ℱ k)
    filter_upwards [hp1, hp2] with ω h1 h2
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    change μ[(Ck * fun ω ↦ ψ * ‖Δ ω‖ ^ 2) | ℱ k] ω = Ck ω * (ψ * v ω)
    rw [h1, h2]
  let RHS : Ω → ℝ := (Ck + fun ω ↦ ⟪U ω, Δ ω⟫_ℝ) + fun ω ↦ Ck ω * (ψ * ‖Δ ω‖ ^ 2)
  have hRHS_int : Integrable RHS μ := (hCk_int.add hinner_int).add hrem_int
  have hpt : Ck1 ≤ᵐ[μ] RHS := by
    filter_upwards [hbdd k hk] with ω hΔk
    have hadd : M (k + 1) ω = M k ω + Δ ω := (add_sub_cancel (M k ω) (M (k + 1) ω)).symm
    have hpin := cosh_mul_norm_add_le_freedmanCumulant hR hlam hlamR (M k ω) hΔk
    rw [← hadd] at hpin
    have hU_eq : ⟪U ω, Δ ω⟫_ℝ = lam ^ 2 * Real.sincosh (lam * ‖M k ω‖) * ⟪M k ω, Δ ω⟫_ℝ := by
      simp only [U, inner_smul_left, RCLike.conj_to_real]
    dsimp only [Ck1, RHS, Ck, ψ, Pi.add_apply]
    linarith
  have hcond_le := condExp_mono (m := ℱ k) hCk1_int hRHS_int hpt
  have hcond_Ck : μ[Ck | ℱ k] = Ck := condExp_of_stronglyMeasurable (ℱ.le k) hCk_meas hCk_int
  have ha1 := condExp_add (hCk_int.add hinner_int) hrem_int (ℱ k)
  have ha2 := condExp_add hCk_int hinner_int (ℱ k)
  filter_upwards [hcond_le, ha1, ha2, hcond_inner, hcond_rem] with ω hle h_a1 h_a2 h_in h_rm
  have hrhs_eval : μ[RHS | ℱ k] ω = (1 + ψ * v ω) * Ck ω := by
    dsimp only [RHS]
    rw [h_a1, Pi.add_apply, h_a2, Pi.add_apply, hcond_Ck, h_in, Pi.zero_apply, h_rm]
    ring
  have hexp_le : (1 + ψ * v ω) * Ck ω ≤ Real.exp (ψ * v ω) * Ck ω :=
    mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (ψ * v ω)]) (Real.cosh_pos _).le
  exact (hle.trans_eq hrhs_eval).trans hexp_le

/-- One-step conditional supermartingale inequality for `MeasureTheory.pinelisProcess` on horizon
`k < T`. -/
theorem Martingale.condExp_pinelisProcess_le [IsProbabilityMeasure μ]
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R lam : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ j < T, ∀ᵐ ω ∂μ, ‖M (j + 1) ω - M j ω‖ ≤ R)
    (hlam : 0 ≤ lam) (hlamR : lam * R < 3) {k : ℕ} (hk : k < T) :
    μ[pinelisProcess M ℱ μ R lam (k + 1) | ℱ k] ≤ᵐ[μ] pinelisProcess M ℱ μ R lam k := by
  let W : Ω → ℝ := fun ω ↦
    Real.exp (-freedmanCumulant R lam * predictableQuadVariation M ℱ μ (k + 1) ω)
  let Ck1 : Ω → ℝ := fun ω ↦ Real.cosh (lam * ‖M (k + 1) ω‖)
  have hW_meas : StronglyMeasurable[ℱ k] W :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyAdapted_predictableQuadVariation_add_one M ℱ μ k).const_mul
        (-freedmanCumulant R lam))
  have hZ_eq : pinelisProcess M ℱ μ R lam (k + 1) = W * Ck1 := rfl
  have hZ_int : Integrable (W * Ck1) μ :=
    integrable_pinelisProcess_of_le hM.stronglyAdapted hM0 hbdd hlam hlamR (k + 1)
      (Nat.succ_le_of_lt hk)
  have hCk1_int : Integrable Ck1 μ :=
    integrable_cosh_mul_norm_of_le hM.stronglyAdapted hM0 hbdd hlam (k + 1)
      (Nat.succ_le_of_lt hk)
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hW_meas hZ_int hCk1_int,
    hM.condExp_cosh_mul_norm_le hM0 hR hbdd hlam hlamR hk] with ω hpull hstep
  rw [hZ_eq, hpull, Pi.mul_apply]
  have hW_nonneg : 0 ≤ W ω := (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hstep hW_nonneg).trans_eq ?_
  simp only [W, pinelisProcess_def, predictableQuadVariation_succ]
  rw [← mul_assoc, ← Real.exp_add]
  congr 1; congr 1; ring

/-- Horizon expectation bound $\int_\Omega Z_T^{(\lambda)} \, \mathrm{d}\mu \le 1$ for
`MeasureTheory.pinelisProcess`. -/
theorem Martingale.integral_pinelisProcess_le_one [IsProbabilityMeasure μ]
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R lam : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ j < T, ∀ᵐ ω ∂μ, ‖M (j + 1) ω - M j ω‖ ≤ R)
    (hlam : 0 ≤ lam) (hlamR : lam * R < 3) :
    ∫ ω, pinelisProcess M ℱ μ R lam T ω ∂μ ≤ 1 := by
  suffices ∀ n ≤ T, ∫ ω, pinelisProcess M ℱ μ R lam n ω ∂μ ≤ 1 from this T le_rfl
  intro n hn
  induction n with
  | zero =>
    have h0 : pinelisProcess M ℱ μ R lam 0 =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hM0] with ω hω
      exact pinelisProcess_zero_of_eq_zero ℱ μ R lam hω
    rw [integral_congr_ae h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
  | succ k ih =>
    have hk : k < T := Nat.lt_of_succ_le hn
    have hZk_int :=
      integrable_pinelisProcess_of_le hM.stronglyAdapted hM0 hbdd hlam hlamR k hk.le
    have hle : ∫ ω, pinelisProcess M ℱ μ R lam (k + 1) ω ∂μ ≤
        ∫ ω, pinelisProcess M ℱ μ R lam k ω ∂μ := by
      rw [← integral_condExp (ℱ.le k)]
      exact integral_mono_ae integrable_condExp hZk_int
        (hM.condExp_pinelisProcess_le hM0 hR hbdd hlam hlamR hk)
    exact hle.trans (ih hk.le)

/-- When increments are globally bounded across all times (`∀ k, ‖M (k + 1) - M k‖ ≤ᵐ R`),
`MeasureTheory.pinelisProcess M ℱ μ R lam` is a nonnegative `Supermartingale`. -/
theorem Martingale.supermartingale_pinelisProcess [IsProbabilityMeasure μ]
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {R lam : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hlam : 0 ≤ lam) (hlamR : lam * R < 3) :
    Supermartingale (pinelisProcess M ℱ μ R lam) ℱ μ :=
  supermartingale_nat (hM.stronglyAdapted.pinelisProcess μ R lam)
    (fun n ↦ integrable_pinelisProcess_of_le hM.stronglyAdapted hM0
      (fun j _ ↦ hbdd j) hlam hlamR n le_rfl)
    (fun k ↦ hM.condExp_pinelisProcess_le hM0 hR (fun j _ ↦ hbdd j) hlam hlamR (Nat.lt_succ_self k))

/-- **Global hyperbolic-cosine moment bound**: under $\langle M \rangle_T \le V$ almost surely,
$0 \le R$, $0 \le \lambda$, and $\lambda R < 3$,
$$\int_\Omega \cosh(\lambda \|M_T(\omega)\|) \, \mathrm{d}\mu(\omega) \le
  \exp\bigl(\mathrm{freedmanCumulant}(R, \lambda) \, V\bigr).$$ -/
theorem Martingale.integral_cosh_mul_norm_le [IsProbabilityMeasure μ]
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V lam : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hV : predictableQuadVariation M ℱ μ T ≤ᵐ[μ] fun _ ↦ V)
    (hlam : 0 ≤ lam) (hlamR : lam * R < 3) :
    ∫ ω, Real.cosh (lam * ‖M T ω‖) ∂μ ≤ Real.exp (freedmanCumulant R lam * V) := by
  let ψ : ℝ := freedmanCumulant R lam
  have hψ : 0 ≤ ψ := freedmanCumulant_nonneg hlamR
  have hC_int : Integrable (fun ω ↦ Real.cosh (lam * ‖M T ω‖)) μ :=
    integrable_cosh_mul_norm_of_le hM.stronglyAdapted hM0 hbdd hlam T le_rfl
  have hZ_int : Integrable (pinelisProcess M ℱ μ R lam T) μ :=
    integrable_pinelisProcess_of_le hM.stronglyAdapted hM0 hbdd hlam hlamR T le_rfl
  have hpt : (fun ω ↦ Real.exp (-ψ * V) * Real.cosh (lam * ‖M T ω‖)) ≤ᵐ[μ]
      pinelisProcess M ℱ μ R lam T := by
    filter_upwards [hV] with ω hω
    rw [pinelisProcess_def]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
    linarith [mul_le_mul_of_nonneg_left hω hψ]
  have hint_le : Real.exp (-ψ * V) * ∫ ω, Real.cosh (lam * ‖M T ω‖) ∂μ ≤ 1 := by
    rw [← integral_const_mul]
    exact (integral_mono_ae (hC_int.const_mul _) hZ_int hpt).trans
      (hM.integral_pinelisProcess_le_one hM0 hR hbdd hlam hlamR)
  calc ∫ ω, Real.cosh (lam * ‖M T ω‖) ∂μ
      = Real.exp (ψ * V) * (Real.exp (-ψ * V) * ∫ ω, Real.cosh (lam * ‖M T ω‖) ∂μ) := by
        rw [← mul_assoc, ← Real.exp_add, show ψ * V + -ψ * V = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (ψ * V) * 1 := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = Real.exp (ψ * V) := mul_one _

end HilbertConditional

end ConditionalStep

/-! ### 2. Standard Pinelis–Bernstein concentration inequalities -/

section StandardPinelisBernstein

private lemma cosh_sub_one_eq (u : ℝ) :
    Real.cosh u - 1 = (Real.exp u - 1) ^ 2 / (2 * Real.exp u) := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  field_simp
  ring

private lemma half_exp_le_cosh (u : ℝ) : Real.exp u / 2 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-u)]

variable {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℕ m0}

private lemma ae_norm_eq_zero_of_predictableQuadVariation_nonpos
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hV0 : predictableQuadVariation M ℱ μ T ≤ᵐ[μ] fun _ ↦ (0 : ℝ)) :
    ∀ᵐ ω ∂μ, ‖M T ω‖ = 0 := by
  let lam : ℝ := 1 / (R + 1)
  have hR1 : 0 < R + 1 := by linarith
  have hlam_pos : 0 < lam := div_pos zero_lt_one hR1
  have hlamR : lam * R < 3 := by
    rw [show lam * R = R / (R + 1) from one_div_mul_eq_div (R + 1) R, div_lt_iff₀ hR1]
    linarith
  have hmom := hM.integral_cosh_mul_norm_le hM0 hR hbdd hV0 hlam_pos.le hlamR
  rw [mul_zero, Real.exp_zero] at hmom
  have hC_int : Integrable (fun ω ↦ Real.cosh (lam * ‖M T ω‖)) μ :=
    integrable_cosh_mul_norm_of_le hM.stronglyAdapted hM0 hbdd hlam_pos.le T le_rfl
  let f : Ω → ℝ := fun ω ↦ Real.cosh (lam * ‖M T ω‖) - 1
  have hf_int : Integrable f μ := hC_int.sub (integrable_const 1)
  have hf_nonneg : 0 ≤ f := fun ω ↦ by
    dsimp only [f]; rw [cosh_sub_one_eq]; positivity
  have hf_zero : ∫ ω, f ω ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg hf_nonneg)
    rw [integral_sub hC_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf_nonneg hf_int).mp hf_zero] with ω hω
  dsimp only [f] at hω
  rw [Pi.zero_apply, cosh_sub_one_eq, div_eq_zero_iff] at hω
  have hsq0 : (Real.exp (lam * ‖M T ω‖) - 1) ^ 2 = 0 := hω.resolve_right (by positivity)
  have hexp1 : Real.exp (lam * ‖M T ω‖) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hmul0 : lam * ‖M T ω‖ = 0 := by
    simpa only [Real.log_exp, Real.log_one] using congrArg Real.log hexp1
  exact (mul_eq_zero.mp hmul0).resolve_left hlam_pos.ne'

/-- **Standard Pinelis–Bernstein inequality (exponential tail form)**: for an $H$-valued martingale
$M$ on a probability space with $M_0 = 0$ a.s., $\|M_{k+1} - M_k\| \le R$ a.s. for $k < T$
($0 \le R$), and $\langle M \rangle_T \le V$ a.s. ($0 < V$), every $\varepsilon \ge 0$ satisfies
$$\mu.\mathrm{real}\{\omega \mid \varepsilon \le \|M_T(\omega)\|\} \le
  2 \exp\biggl(-\frac{\varepsilon^2}{2 (V + R \varepsilon / 3)}\biggr).$$ -/
theorem Martingale.measureReal_norm_ge_le_pinelisBernstein
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V ε : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hV_ae : predictableQuadVariation M ℱ μ T ≤ᵐ[μ] fun _ ↦ V)
    (hε : 0 ≤ ε) (hV : 0 < V) :
    μ.real {ω | ε ≤ ‖M T ω‖} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (V + R * ε / 3))) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans one_le_two
  let D : ℝ := V + R * ε / 3
  have hD : 0 < D := by positivity
  let lam : ℝ := ε / D
  have hlam : 0 ≤ lam := div_nonneg hε_pos.le hD.le
  have hlamR : lam * R < 3 := by
    rw [show lam * R = ε * R / D from div_mul_eq_mul_div ε D R, div_lt_iff₀ hD]
    dsimp only [D]; linarith
  have hexp_id : -lam * ε + freedmanCumulant R lam * V = -ε ^ 2 / (2 * D) := by
    have h1 : 1 - lam * R / 3 = V / D := by dsimp only [lam, D]; field_simp; ring
    rw [freedmanCumulant_def, h1]; dsimp only [lam]; field_simp; ring
  let E : Set Ω := {ω | ε ≤ ‖M T ω‖}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const ((hM.stronglyMeasurable T).mono (ℱ.le T)).norm.measurable
  have hC_int : Integrable (fun ω ↦ Real.cosh (lam * ‖M T ω‖)) μ :=
    integrable_cosh_mul_norm_of_le hM.stronglyAdapted hM0 hbdd hlam T le_rfl
  have hind_int : Integrable (E.indicator fun _ ↦ Real.exp (lam * ε) / 2) μ :=
    (integrable_const _).indicator hE_meas
  have hpt : ∀ ω, E.indicator (fun _ ↦ Real.exp (lam * ε) / 2) ω ≤
      Real.cosh (lam * ‖M T ω‖) := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hω hlam)) zero_le_two).trans (half_exp_le_cosh _)
    · rw [Set.indicator_of_notMem hω]
      exact (Real.cosh_pos _).le
  have hmarkov : (Real.exp (lam * ε) / 2) * μ.real E ≤
      Real.exp (freedmanCumulant R lam * V) := by
    have hle := (integral_mono hind_int hC_int hpt).trans
      (hM.integral_cosh_mul_norm_le hM0 hR hbdd hV_ae hlam hlamR)
    rwa [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle
  calc μ.real E
      = 2 * Real.exp (-lam * ε) * ((Real.exp (lam * ε) / 2) * μ.real E) := by
        rw [show 2 * Real.exp (-lam * ε) * ((Real.exp (lam * ε) / 2) * μ.real E) =
          (Real.exp (-lam * ε) * Real.exp (lam * ε)) * μ.real E by ring,
          ← Real.exp_add, show -lam * ε + lam * ε = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ 2 * Real.exp (-lam * ε) * Real.exp (freedmanCumulant R lam * V) :=
        mul_le_mul_of_nonneg_left hmarkov (by positivity)
    _ = 2 * Real.exp (-ε ^ 2 / (2 * D)) := by
        rw [mul_assoc, ← Real.exp_add, hexp_id]

/-- **Standard Pinelis–Bernstein inequality (non-strict quantile form for $V > 0$)**: under
$\langle M \rangle_T \le V$ a.s. with $0 < V$, $0 \le R$, and $0 < \delta < 1$,
$$\mu.\mathrm{real}\biggl\{\omega \;\Big|\;
  \sqrt{2 V \log(2 / \delta)} + \frac{2 R \log(2 / \delta)}{3} \le \|M_T(\omega)\|\biggr\}
  \le \delta.$$ -/
theorem Martingale.measureReal_norm_ge_quantile_le_pinelisBernstein
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V δ : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hV_ae : predictableQuadVariation M ℱ μ T ≤ᵐ[μ] fun _ ↦ V)
    (hV : 0 < V) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (2 * V * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 ≤ ‖M T ω‖} ≤ δ := by
  let Λ : ℝ := Real.log (2 / δ)
  have h2δ : 1 < 2 / δ := by rw [one_lt_div hδ0]; linarith
  have hΛ : 0 ≤ Λ := (Real.log_pos h2δ).le
  let q : ℝ := Real.sqrt (2 * V * Λ) + 2 * R * Λ / 3
  have hq_eq : q = Real.sqrt (2 * V * Λ) + (2 / 3) * R * Λ := by dsimp only [q]; ring
  have hq_nonneg : 0 ≤ q := by positivity
  have htail := hM.measureReal_norm_ge_le_pinelisBernstein hM0 hR hbdd hV_ae hq_nonneg hV
  have hquant : Λ ≤ (q ^ 2 / 2) / (V + R * q / 3) := by
    rw [hq_eq]
    exact freedman_quantile_le hR hV hΛ
  have hexp_le : Real.exp (-q ^ 2 / (2 * (V + R * q / 3))) ≤ δ / 2 := by
    have hD_pos : 0 < V + R * q / 3 := by positivity
    have hrew : -q ^ 2 / (2 * (V + R * q / 3)) = -((q ^ 2 / 2) / (V + R * q / 3)) := by
      field_simp
    rw [hrew]
    calc Real.exp (-((q ^ 2 / 2) / (V + R * q / 3)))
        ≤ Real.exp (-Λ) := Real.exp_le_exp.mpr (neg_le_neg hquant)
      _ = (Real.exp Λ)⁻¹ := Real.exp_neg Λ
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = δ / 2 := inv_div 2 δ
  exact htail.trans (by linarith)

/-- **Standard Pinelis–Bernstein inequality (quantile form)**: for an $H$-valued martingale $M$ on
a probability space with $M_0 = 0$ a.s., $\|M_{k+1} - M_k\| \le R$ a.s. for $k < T$ ($0 \le R$),
and $\langle M \rangle_T \le V$ a.s. ($0 \le V$), every $\delta \in (0, 1)$ satisfies
$$\mu.\mathrm{real}\biggl\{\omega \;\Big|\;
  \sqrt{2 V \log(2 / \delta)} + \frac{2 R \log(2 / \delta)}{3} < \|M_T(\omega)\|\biggr\}
  \le \delta.$$ -/
theorem Martingale.measureReal_norm_gt_quantile_le_pinelisBernstein
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V δ : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hV_ae : predictableQuadVariation M ℱ μ T ≤ᵐ[μ] fun _ ↦ V)
    (hV : 0 ≤ V) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (2 * V * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 < ‖M T ω‖} ≤ δ := by
  rcases eq_or_lt_of_le hV with rfl | hV_pos
  · have h2δ : 1 < 2 / δ := by rw [one_lt_div hδ0]; linarith
    have hΛ : 0 ≤ Real.log (2 / δ) := (Real.log_pos h2δ).le
    have hq_nonneg : 0 ≤ Real.sqrt (2 * 0 * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 := by positivity
    have hzero : ({ω | Real.sqrt (2 * 0 * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 < ‖M T ω‖} : Set Ω) =ᵐ[μ] (∅ : Set Ω) := by
      filter_upwards [ae_norm_eq_zero_of_predictableQuadVariation_nonpos
        hM hM0 hR hbdd hV_ae] with ω hω
      exact ⟨fun hlt ↦ absurd (hω ▸ hlt) (not_lt_of_ge hq_nonneg), False.elim⟩
    rw [measureReal_congr hzero, measureReal_empty]
    exact hδ0.le
  · have hsub : {ω | Real.sqrt (2 * V * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 < ‖M T ω‖} ⊆
        {ω | Real.sqrt (2 * V * Real.log (2 / δ)) +
          2 * R * Real.log (2 / δ) / 3 ≤ ‖M T ω‖} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    exact (measureReal_mono hsub).trans
      (hM.measureReal_norm_ge_quantile_le_pinelisBernstein hM0 hR hbdd hV_ae hV_pos hδ0 hδ1)

end StandardPinelisBernstein

/-! ### 3. Localized Pinelis–Bernstein inequalities via predictable truncation -/

section LocalizedPinelisBernstein

section TruncHelpers

private lemma sum_indicator_le_of_monotone {q : ℕ → ℝ} (hq0 : q 0 = 0) (hmono : Monotone q)
    {V : ℝ} (hV : 0 ≤ V) (n : ℕ) :
    ∑ k ∈ Finset.range n, (if q (k + 1) ≤ V then q (k + 1) - q k else 0) ≤ V := by
  induction n with
  | zero => simp [hV]
  | succ m ih =>
    by_cases hm : q (m + 1) ≤ V
    · have hall : ∀ k ∈ Finset.range (m + 1),
          (if q (k + 1) ≤ V then q (k + 1) - q k else 0) = q (k + 1) - q k := by
        intro k hk
        have hk_le : q (k + 1) ≤ V :=
          (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans hm
        simp only [hk_le, ↓reduceIte]
      rw [Finset.sum_congr rfl hall, Finset.sum_range_sub (fun i ↦ q i), hq0, sub_zero]
      exact hm
    · rw [Finset.sum_range_succ]
      simp only [hm, ↓reduceIte, add_zero]
      exact ih

variable {Ω H : Type*} [SeminormedAddCommGroup H] {m0 : MeasurableSpace Ω}

private def quadVarTruncMultiplier (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (V : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => {ω' | predictableQuadVariation M ℱ μ (k + 1) ω' ≤ V}.indicator 1 ω

private lemma stronglyMeasurable_quadVarTruncMultiplier_succ
    (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (V : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (quadVarTruncMultiplier M ℱ μ V (k + 1)) :=
  stronglyMeasurable_const.indicator
    (measurableSet_le (stronglyAdapted_predictableQuadVariation_add_one M ℱ μ k).measurable
      measurable_const)

private lemma abs_quadVarTruncMultiplier_succ_le_one
    (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (V : ℝ) (k : ℕ) (ω : Ω) :
    |quadVarTruncMultiplier M ℱ μ V (k + 1) ω| ≤ 1 := by
  dsimp only [quadVarTruncMultiplier]
  by_cases h : predictableQuadVariation M ℱ μ (k + 1) ω ≤ V
  · rw [Set.indicator_of_mem h, Pi.one_apply, abs_one]
  · rw [Set.indicator_of_notMem h, abs_zero]; exact zero_le_one

private lemma sq_quadVarTruncMultiplier_succ
    (M : ℕ → Ω → H) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (V : ℝ) (k : ℕ) (ω : Ω) :
    quadVarTruncMultiplier M ℱ μ V (k + 1) ω ^ 2 = quadVarTruncMultiplier M ℱ μ V (k + 1) ω := by
  dsimp only [quadVarTruncMultiplier]
  by_cases h : predictableQuadVariation M ℱ μ (k + 1) ω ≤ V
  · rw [Set.indicator_of_mem h, Pi.one_apply, one_pow]
  · rw [Set.indicator_of_notMem h]; norm_num

private lemma trunc_eq_self_on_predictableQuadVariation_le [NormedSpace ℝ H]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {M : ℕ → Ω → H}
    (hM0 : M 0 =ᵐ[μ] 0) (T : ℕ) (V : ℝ) :
    ∀ᵐ ω ∂μ, predictableQuadVariation M ℱ μ T ω ≤ V →
      MeasureTheory.martingaleTransform (quadVarTruncMultiplier M ℱ μ V) M T ω = M T ω := by
  filter_upwards [hM0, ae_monotone_predictableQuadVariation M ℱ μ] with ω h0 hmono hQT
  rw [martingaleTransform_def]
  have hall : ∀ k ∈ Finset.range T,
      quadVarTruncMultiplier M ℱ μ V (k + 1) ω • (M (k + 1) ω - M k ω) =
        M (k + 1) ω - M k ω := by
    intro k hk
    have hk_le : predictableQuadVariation M ℱ μ (k + 1) ω ≤ V :=
      (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans hQT
    dsimp only [quadVarTruncMultiplier]
    rw [Set.indicator_of_mem hk_le, Pi.one_apply, one_smul]
  rw [Finset.sum_congr rfl hall, Finset.sum_range_sub (fun i ↦ M i ω), h0, Pi.zero_apply, sub_zero]

end TruncHelpers

section TruncHilbert

variable {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℕ m0}

private lemma exists_trunc_martingale
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V : ℝ} (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R) (hV : 0 ≤ V) :
    ∃ M_tilde : ℕ → Ω → H,
      Martingale M_tilde ℱ μ ∧
      M_tilde 0 =ᵐ[μ] 0 ∧
      (∀ k < T, ∀ᵐ ω ∂μ, ‖M_tilde (k + 1) ω - M_tilde k ω‖ ≤ R) ∧
      predictableQuadVariation M_tilde ℱ μ T ≤ᵐ[μ] (fun _ ↦ V) ∧
      (∀ᵐ ω ∂μ, predictableQuadVariation M ℱ μ T ω ≤ V → M_tilde T ω = M T ω) := by
  let HV := quadVarTruncMultiplier M ℱ μ V
  let M_tilde := MeasureTheory.martingaleTransform HV M
  have hM_tilde : Martingale M_tilde ℱ μ :=
    hM.martingaleTransform_of_bdd (R := fun _ ↦ 1)
      (stronglyMeasurable_quadVarTruncMultiplier_succ M ℱ μ V)
      (fun k ↦ ae_of_all _ (abs_quadVarTruncMultiplier_succ_le_one M ℱ μ V k))
  have hM_tilde_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M_tilde (k + 1) ω - M_tilde k ω‖ ≤ R := fun k hk ↦ by
    filter_upwards [hbdd k hk] with ω hω
    rw [martingaleTransform_sub_prev, norm_smul, Real.norm_eq_abs]
    calc |HV (k + 1) ω| * ‖M (k + 1) ω - M k ω‖
        ≤ 1 * R := mul_le_mul (abs_quadVarTruncMultiplier_succ_le_one M ℱ μ V k ω) hω
          (norm_nonneg _) zero_le_one
      _ = R := one_mul R
  have hterm : ∀ k ∈ Finset.range T,
      μ[fun ω' ↦ ‖M_tilde (k + 1) ω' - M_tilde k ω'‖ ^ 2 | ℱ k] =ᵐ[μ]
        fun ω ↦ HV (k + 1) ω * μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω := by
    intro k hk
    have hkT : k < T := Finset.mem_range.mp hk
    have hpt : (fun ω' ↦ ‖M_tilde (k + 1) ω' - M_tilde k ω'‖ ^ 2) =
        HV (k + 1) * fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 := by
      ext ω'
      rw [martingaleTransform_sub_prev, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        sq_quadVarTruncMultiplier_succ, Pi.mul_apply]
    have hinc_meas : StronglyMeasurable (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) :=
      (((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.stronglyMeasurable k).mono (ℱ.le k))).norm.pow 2
    have hinc_int : Integrable (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) μ := by
      refine Integrable.of_bound hinc_meas.aestronglyMeasurable (R ^ 2) ?_
      filter_upwards [hbdd k hkT] with ω' hω'
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω' 2
    have hprod_int : Integrable (HV (k + 1) * fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) μ := by
      refine Integrable.of_bound
        (((stronglyMeasurable_quadVarTruncMultiplier_succ M ℱ μ V k).mono (ℱ.le k)).mul
          hinc_meas).aestronglyMeasurable (R ^ 2) ?_
      filter_upwards [hbdd k hkT] with ω' hω'
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      calc |HV (k + 1) ω'| * ‖M (k + 1) ω' - M k ω'‖ ^ 2
          ≤ 1 * R ^ 2 := mul_le_mul (abs_quadVarTruncMultiplier_succ_le_one M ℱ μ V k ω')
            (pow_le_pow_left₀ (norm_nonneg _) hω' 2) (sq_nonneg _) zero_le_one
        _ = R ^ 2 := one_mul _
    rw [hpt]
    exact condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_quadVarTruncMultiplier_succ M ℱ μ V k) hprod_int hinc_int
  have hQV_le : predictableQuadVariation M_tilde ℱ μ T ≤ᵐ[μ] fun _ ↦ V := by
    filter_upwards [(ae_ball_iff (Finset.range T).countable_toSet).mpr hterm,
      ae_monotone_predictableQuadVariation M ℱ μ] with ω hω hmono
    rw [predictableQuadVariation_def]
    have hsum_eq : (∑ k ∈ Finset.range T,
        μ[fun ω' ↦ ‖M_tilde (k + 1) ω' - M_tilde k ω'‖ ^ 2 | ℱ k] ω) =
        ∑ k ∈ Finset.range T,
          (if predictableQuadVariation M ℱ μ (k + 1) ω ≤ V then
            predictableQuadVariation M ℱ μ (k + 1) ω - predictableQuadVariation M ℱ μ k ω
          else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hω k hk]
      have hdiff : μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω =
          predictableQuadVariation M ℱ μ (k + 1) ω - predictableQuadVariation M ℱ μ k ω := by
        rw [predictableQuadVariation_succ, add_sub_cancel_left]
      rw [hdiff]
      dsimp only [HV, quadVarTruncMultiplier]
      by_cases hle : predictableQuadVariation M ℱ μ (k + 1) ω ≤ V
      · rw [Set.indicator_of_mem hle, Pi.one_apply, one_mul]; simp only [hle, ↓reduceIte]
      · rw [Set.indicator_of_notMem hle, zero_mul]; simp only [hle, ↓reduceIte]
    rw [hsum_eq]
    exact sum_indicator_le_of_monotone (predictableQuadVariation_zero M ℱ μ ω) hmono hV T
  exact ⟨M_tilde, hM_tilde, ae_of_all _ fun ω ↦ martingaleTransform_zero HV M ω, hM_tilde_bdd,
    hQV_le, trunc_eq_self_on_predictableQuadVariation_le hM0 T V⟩

private lemma measureReal_mono_ae' {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-- **Localized Pinelis–Bernstein inequality (quantile form)**: for an $H$-valued martingale $M$ on
a probability space with $M_0 = 0$ a.s. and $\|M_{k+1} - M_k\| \le R$ a.s. for $k < T$ ($0 \le R$),
every $V \ge 0$ and $\delta \in (0, 1)$ satisfy
$$\mu.\mathrm{real}\biggl\{\omega \;\Big|\;
  \sqrt{2 V \log(2 / \delta)} + \frac{2 R \log(2 / \delta)}{3} < \|M_T(\omega)\| \;\land\;
  \langle M \rangle_T(\omega) \le V\biggr\} \le \delta.$$ -/
theorem Martingale.measureReal_norm_gt_and_predictableQuadVariation_le
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V δ : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hV : 0 ≤ V) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (2 * V * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 < ‖M T ω‖ ∧
        predictableQuadVariation M ℱ μ T ω ≤ V} ≤ δ := by
  obtain ⟨M_tilde, hM_tilde, hM_tilde0, hM_tilde_bdd, hQV_le, h_eq⟩ :=
    exists_trunc_martingale hM hM0 hbdd hV
  let q : ℝ := Real.sqrt (2 * V * Real.log (2 / δ)) + 2 * R * Real.log (2 / δ) / 3
  have hsub : ({ω | q < ‖M T ω‖ ∧ predictableQuadVariation M ℱ μ T ω ≤ V} : Set Ω) ≤ᵐ[μ]
      {ω | q < ‖M_tilde T ω‖} := by
    filter_upwards [h_eq] with ω heq hmem
    rw [heq hmem.2]
    exact hmem.1
  exact (measureReal_mono_ae' hsub).trans
    (hM_tilde.measureReal_norm_gt_quantile_le_pinelisBernstein
      hM_tilde0 hR hM_tilde_bdd hQV_le hV hδ0 hδ1)

/-- **Localized Pinelis–Bernstein inequality (exponential tail form)**: for an $H$-valued martingale
$M$ on a probability space with $M_0 = 0$ a.s. and $\|M_{k+1} - M_k\| \le R$ a.s. for $k < T$
($0 \le R$), every $\varepsilon \ge 0$ and $V > 0$ satisfy
$$\mu.\mathrm{real}\{\omega \mid \varepsilon \le \|M_T(\omega)\| \;\land\;
  \langle M \rangle_T(\omega) \le V\} \le
  2 \exp\biggl(-\frac{\varepsilon^2}{2 (V + R \varepsilon / 3)}\biggr).$$ -/
theorem Martingale.measureReal_norm_ge_and_predictableQuadVariation_le
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V ε : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hε : 0 ≤ ε) (hV : 0 < V) :
    μ.real {ω | ε ≤ ‖M T ω‖ ∧ predictableQuadVariation M ℱ μ T ω ≤ V} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (V + R * ε / 3))) := by
  obtain ⟨M_tilde, hM_tilde, hM_tilde0, hM_tilde_bdd, hQV_le, h_eq⟩ :=
    exists_trunc_martingale hM hM0 hbdd hV.le
  have hsub : ({ω | ε ≤ ‖M T ω‖ ∧ predictableQuadVariation M ℱ μ T ω ≤ V} : Set Ω) ≤ᵐ[μ]
      {ω | ε ≤ ‖M_tilde T ω‖} := by
    filter_upwards [h_eq] with ω heq hmem
    rw [heq hmem.2]
    exact hmem.1
  exact (measureReal_mono_ae' hsub).trans
    (hM_tilde.measureReal_norm_ge_le_pinelisBernstein hM_tilde0 hR hM_tilde_bdd hQV_le hε hV)

/-- **Anytime maximal localized Pinelis–Bernstein inequality**: when increments are globally bounded
(`∀ k, ‖M (k + 1) - M k‖ ≤ᵐ R`), Ville's maximal inequality applied to `pinelisProcess` gives, for
every $\varepsilon \ge 0$ and $V > 0$,
$$\mu.\mathrm{real}\{\omega \mid \exists n \in \mathbb{N},\;
  \varepsilon \le \|M_n(\omega)\| \;\land\; \langle M \rangle_n(\omega) \le V\} \le
  2 \exp\biggl(-\frac{\varepsilon^2}{2 (V + R \varepsilon / 3)}\biggr).$$ -/
theorem Martingale.measureReal_exists_norm_ge_and_predictableQuadVariation_le
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {R V ε : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hε : 0 ≤ ε) (hV : 0 < V) :
    μ.real {ω | ∃ n : ℕ, ε ≤ ‖M n ω‖ ∧ predictableQuadVariation M ℱ μ n ω ≤ V} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (V + R * ε / 3))) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans one_le_two
  let D : ℝ := V + R * ε / 3
  have hD : 0 < D := by positivity
  let lam : ℝ := ε / D
  have hlam : 0 ≤ lam := div_nonneg hε_pos.le hD.le
  have hlamR : lam * R < 3 := by
    rw [show lam * R = ε * R / D from div_mul_eq_mul_div ε D R, div_lt_iff₀ hD]
    dsimp only [D]; linarith
  let ψ : ℝ := freedmanCumulant R lam
  have hψ : 0 ≤ ψ := freedmanCumulant_nonneg hlamR
  have hexp_id : lam * ε - ψ * V = ε ^ 2 / (2 * D) := by
    have h1 : 1 - lam * R / 3 = V / D := by dsimp only [lam, D]; field_simp; ring
    dsimp only [ψ]; rw [freedmanCumulant_def, h1]; dsimp only [lam]; field_simp; ring
  let l : ℝ := Real.exp (ε ^ 2 / (2 * D)) / 2
  have hl : 0 < l := by positivity
  have hZ := hM.supermartingale_pinelisProcess hM0 hR hbdd hlam hlamR
  have hZ0 : ∫ ω, pinelisProcess M ℱ μ R lam 0 ω ∂μ ≤ 1 :=
    hM.integral_pinelisProcess_le_one hM0 hR (fun j _ ↦ hbdd j) hlam hlamR
  have hsub : {ω | ∃ n : ℕ, ε ≤ ‖M n ω‖ ∧ predictableQuadVariation M ℱ μ n ω ≤ V} ⊆
      {ω | ∃ n : ℕ, l ≤ pinelisProcess M ℱ μ R lam n ω} := by
    rintro ω ⟨n, hMn, hVn⟩
    refine ⟨n, ?_⟩
    rw [pinelisProcess_def]
    have h1 : Real.exp (-ψ * V) ≤ Real.exp (-ψ * predictableQuadVariation M ℱ μ n ω) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hVn hψ])
    have h2 : Real.exp (lam * ε) / 2 ≤ Real.cosh (lam * ‖M n ω‖) :=
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMn hlam))
        zero_le_two).trans (half_exp_le_cosh _)
    calc l = Real.exp (-ψ * V) * (Real.exp (lam * ε) / 2) := by
            dsimp only [l]
            rw [← hexp_id, mul_div_assoc', ← Real.exp_add]
            congr 2; ring
      _ ≤ Real.exp (-ψ * predictableQuadVariation M ℱ μ n ω) * Real.cosh (lam * ‖M n ω‖) :=
            mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  calc μ.real {ω | ∃ n : ℕ, ε ≤ ‖M n ω‖ ∧ predictableQuadVariation M ℱ μ n ω ≤ V}
      ≤ μ.real {ω | ∃ n : ℕ, l ≤ pinelisProcess M ℱ μ R lam n ω} := measureReal_mono hsub
    _ ≤ 1 / l :=
        hZ.measureReal_exists_ge_le_inv
          (fun n ↦ ae_of_all _ (pinelisProcess_nonneg M ℱ μ R lam n)) hZ0 hl
    _ = 2 * Real.exp (-ε ^ 2 / (2 * D)) := by
        dsimp only [l]
        rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_div']

/-- **Confidence-envelope decomposition for Localized Pinelis–Bernstein**: for every $V \ge 0$ and
$\delta \in (0, 1)$,
$$\mu.\mathrm{real}\biggl\{\omega \;\Big|\;
  \sqrt{2 V \log(2 / \delta)} + \frac{2 R \log(2 / \delta)}{3} < \|M_T(\omega)\|\biggr\} \le
  \delta + \mu.\mathrm{real}\{\omega \mid V < \langle M \rangle_T(\omega)\}.$$ -/
theorem Martingale.measureReal_norm_gt_le_add_measureReal_quadVar_gt
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V δ : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hV : 0 ≤ V) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (2 * V * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 < ‖M T ω‖} ≤
      δ + μ.real {ω | V < predictableQuadVariation M ℱ μ T ω} := by
  let q : ℝ := Real.sqrt (2 * V * Real.log (2 / δ)) + 2 * R * Real.log (2 / δ) / 3
  have hsub : {ω | q < ‖M T ω‖} ⊆
      {ω | q < ‖M T ω‖ ∧ predictableQuadVariation M ℱ μ T ω ≤ V} ∪
        {ω | V < predictableQuadVariation M ℱ μ T ω} := fun ω hω ↦ by
    rcases le_or_gt (predictableQuadVariation M ℱ μ T ω) V with hle | hgt
    · exact Or.inl ⟨hω, hle⟩
    · exact Or.inr hgt
  have hloc := hM.measureReal_norm_gt_and_predictableQuadVariation_le hM0 hR hbdd hV hδ0 hδ1
  have hunion := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith

/-- **Balanced confidence-envelope corollary ($\delta / 2 + \delta / 2$)**: if
$\mu.\mathrm{real}\{\omega \mid V < \langle M \rangle_T(\omega)\} \le \delta / 2$ with $V \ge 0$
and $\delta \in (0, 2)$, then
$$\mu.\mathrm{real}\biggl\{\omega \;\Big|\;
  \sqrt{2 V \log(4 / \delta)} + \frac{2 R \log(4 / \delta)}{3} < \|M_T(\omega)\|\biggr\}
  \le \delta.$$ -/
theorem Martingale.measureReal_norm_gt_le_of_measureReal_quadVar_gt_le
    {M : ℕ → Ω → H} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {T : ℕ} {R V δ : ℝ} (hR : 0 ≤ R)
    (hbdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R)
    (hV : 0 ≤ V) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hV_tail : μ.real {ω | V < predictableQuadVariation M ℱ μ T ω} ≤ δ / 2) :
    μ.real {ω | Real.sqrt (2 * V * Real.log (4 / δ)) +
        2 * R * Real.log (4 / δ) / 3 < ‖M T ω‖} ≤ δ := by
  have h24 : (4 : ℝ) / δ = 2 / (δ / 2) := by ring
  rw [h24]
  have hstep := hM.measureReal_norm_gt_le_add_measureReal_quadVar_gt
    hM0 hR hbdd hV (by linarith : 0 < δ / 2) (by linarith : δ / 2 < 1)
  linarith

end TruncHilbert

end LocalizedPinelisBernstein

/-! ### 4. Martingale-difference sum convenience wrappers -/

section DifferenceSumWrappers

/-- Partial sums $M_n(\omega) = \sum_{k=0}^{n-1} d_k(\omega)$ of an integrable Banach-space
martingale-difference sequence $(d_k)_{k \in \mathbb{N}}$ form a `Martingale`. -/
theorem martingale_sum_range_of_condExp_eq_zero
    {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {d : ℕ → Ω → E}
    (hd_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hd_int : ∀ k, Integrable (d k) μ)
    (hd_mean : ∀ k, μ[d k | ℱ k] =ᵐ[μ] 0) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, d k ω) ℱ μ := by
  let M : ℕ → Ω → E := fun n ω ↦ ∑ k ∈ Finset.range n, d k ω
  have hM_eq : ∀ n, M n = ∑ k ∈ Finset.range n, d k := fun n ↦ by
    ext ω; simp only [M, Finset.sum_apply]
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    rw [hM_eq n]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hd_meas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hint : ∀ n, Integrable (M n) μ := fun n ↦ by
    rw [hM_eq n]
    exact integrable_finsetSum' _ fun k _ ↦ hd_int k
  refine ⟨hadp, fun {s t} hst ↦ ?_⟩
  induction t, hst using Nat.le_induction with
  | base => exact (condExp_of_stronglyMeasurable (ℱ.le s) (hadp s) (hint s)).eventuallyEq
  | succ k hsk ih =>
    have hsucc : M (k + 1) = M k + d k := by
      ext ω; simp only [M, Pi.add_apply, Finset.sum_range_succ]
    change μ[M (k + 1) | ℱ s] =ᵐ[μ] M s
    rw [hsucc]
    have htower : μ[d k | ℱ s] =ᵐ[μ] 0 :=
      (ℱ.condExp_condExp (d k) hsk).symm.trans
        ((condExp_congr_ae (hd_mean k)).trans (by simp only [condExp_zero]; rfl))
    filter_upwards [condExp_add (hint k) (hd_int k) (ℱ s), ih, htower] with ω hadd h1 h2
    simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2
    rw [hadd, h1, h2, add_zero]

section HilbertDiffSums

variable {Ω H : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℕ m0}

private lemma exists_martingale_extending_diff_range {T : ℕ} {R : ℝ} {d : ℕ → Ω → H}
    (hd_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (d k)) (hR : 0 ≤ R)
    (hd_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ R)
    (hd_mean : ∀ k < T, μ[d k | ℱ k] =ᵐ[μ] 0) :
    ∃ M : ℕ → Ω → H,
      Martingale M ℱ μ ∧
      (∀ ω, M 0 ω = 0) ∧
      (∀ ω, M T ω = ∑ k ∈ Finset.range T, d k ω) ∧
      (∀ k < T, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ R) ∧
      (∀ ω, predictableQuadVariation M ℱ μ T ω =
        ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω) := by
  let d' : ℕ → Ω → H := fun k ω ↦ if k < T then d k ω else 0
  have hd'_eq : ∀ k, d' k = if k < T then d k else 0 := fun k ↦ by
    ext ω; dsimp only [d']; split_ifs <;> rfl
  have hd'_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d' k) := fun k ↦ by
    rw [hd'_eq k]; split_ifs with hk
    · exact hd_meas k hk
    · exact stronglyMeasurable_zero
  have hd'_bdd : ∀ k, ∀ᵐ ω ∂μ, ‖d' k ω‖ ≤ R := fun k ↦ by
    rw [hd'_eq k]; split_ifs with hk
    · exact hd_bdd k hk
    · exact ae_of_all _ fun _ ↦ by simp [hR]
  have hd'_int : ∀ k, Integrable (d' k) μ := fun k ↦
    Integrable.of_bound ((hd'_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable R (hd'_bdd k)
  have hd'_mean : ∀ k, μ[d' k | ℱ k] =ᵐ[μ] 0 := fun k ↦ by
    rw [hd'_eq k]; split_ifs with hk
    · exact hd_mean k hk
    · simp only [condExp_zero]; rfl
  let M : ℕ → Ω → H := fun n ω ↦ ∑ k ∈ Finset.range n, d' k ω
  have hsub_prev : ∀ k ω, M (k + 1) ω - M k ω = d' k ω := fun k ω ↦ by
    simp only [M, Finset.sum_range_succ, add_sub_cancel_left]
  refine ⟨M, martingale_sum_range_of_condExp_eq_zero hd'_meas hd'_int hd'_mean,
    fun _ ↦ by simp [M],
    fun ω ↦ Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [d']; simp only [Finset.mem_range.mp hk, ↓reduceIte],
    fun k _ ↦ by simpa only [hsub_prev] using hd'_bdd k,
    fun ω ↦ ?_⟩
  rw [predictableQuadVariation_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkT : k < T := Finset.mem_range.mp hk
  have hfn : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) = fun ω' ↦ ‖d k ω'‖ ^ 2 := by
    ext ω'; rw [hsub_prev]; dsimp only [d']; simp only [hkT, ↓reduceIte]
  rw [hfn]

/-- **Localized Pinelis–Bernstein inequality for martingale-difference sums (quantile form)**:
if `d 0, ..., d (T - 1) : Ω → H` satisfy `StronglyMeasurable[ℱ (k + 1)] (d k)`, `‖d k‖ ≤ᵐ R`
(`0 ≤ R`), and `μ[d k | ℱ k] =ᵐ 0` for all `k < T`, then for every `0 ≤ V` and `0 < δ < 1`,
$$\mu.\mathrm{real}\biggl\{\omega \;\Big|\;
  \sqrt{2 V \log(2 / \delta)} + \frac{2 R \log(2 / \delta)}{3} <
  \biggl\|\sum_{k=0}^{T-1} d_k(\omega)\biggr\| \;\land\;
  \sum_{k=0}^{T-1} \mathbb{E}_\mu[\|d_k\|^2 \mid \mathcal{F}_k](\omega) \le V\biggr\} \le \delta.$$
-/
theorem measureReal_norm_sum_gt_and_quadVar_le_pinelisBernstein
    {T : ℕ} {R V δ : ℝ} {d : ℕ → Ω → H}
    (hd_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (d k)) (hR : 0 ≤ R)
    (hd_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ R)
    (hd_mean : ∀ k < T, μ[d k | ℱ k] =ᵐ[μ] 0)
    (hV : 0 ≤ V) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (2 * V * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 < ‖∑ k ∈ Finset.range T, d k ω‖ ∧
        ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω ≤ V} ≤ δ := by
  obtain ⟨M, hM, hM0, hMT, hMbdd, hMQV⟩ :=
    exists_martingale_extending_diff_range hd_meas hR hd_bdd hd_mean
  simpa only [hMT, hMQV] using
    hM.measureReal_norm_gt_and_predictableQuadVariation_le
      (ae_of_all _ hM0) hR hMbdd hV hδ0 hδ1

/-- **Standard Pinelis–Bernstein inequality for martingale-difference sums (quantile form)**:
under an almost-sure bound `∑ k < T, μ[‖d k‖ ^ 2 | ℱ k] ≤ᵐ V` (`0 ≤ V`), every `0 < δ < 1`
satisfies
$$\mu.\mathrm{real}\biggl\{\omega \;\Big|\;
  \sqrt{2 V \log(2 / \delta)} + \frac{2 R \log(2 / \delta)}{3} <
  \biggl\|\sum_{k=0}^{T-1} d_k(\omega)\biggr\|\biggr\} \le \delta.$$ -/
theorem measureReal_norm_sum_gt_quantile_le_pinelisBernstein
    {T : ℕ} {R V δ : ℝ} {d : ℕ → Ω → H}
    (hd_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (d k)) (hR : 0 ≤ R)
    (hd_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ R)
    (hd_mean : ∀ k < T, μ[d k | ℱ k] =ᵐ[μ] 0)
    (hV_ae : (fun ω ↦ ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω) ≤ᵐ[μ]
      fun _ ↦ V)
    (hV : 0 ≤ V) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | Real.sqrt (2 * V * Real.log (2 / δ)) +
        2 * R * Real.log (2 / δ) / 3 < ‖∑ k ∈ Finset.range T, d k ω‖} ≤ δ := by
  obtain ⟨M, hM, hM0, hMT, hMbdd, hMQV⟩ :=
    exists_martingale_extending_diff_range hd_meas hR hd_bdd hd_mean
  have hMQV_ae : predictableQuadVariation M ℱ μ T ≤ᵐ[μ] fun _ ↦ V := by
    filter_upwards [hV_ae] with ω hω; rwa [hMQV ω]
  simpa only [hMT] using
    hM.measureReal_norm_gt_quantile_le_pinelisBernstein
      (ae_of_all _ hM0) hR hMbdd hMQV_ae hV hδ0 hδ1

/-- **Localized Pinelis–Bernstein inequality for martingale-difference sums (exponential tail
form)**: for every `0 ≤ ε` and `0 < V`,
$$\mu.\mathrm{real}\biggl\{\omega \;\Big|\;
  \varepsilon \le \biggl\|\sum_{k=0}^{T-1} d_k(\omega)\biggr\| \;\land\;
  \sum_{k=0}^{T-1} \mathbb{E}_\mu[\|d_k\|^2 \mid \mathcal{F}_k](\omega) \le V\biggr\} \le
  2 \exp\biggl(-\frac{\varepsilon^2}{2 (V + R \varepsilon / 3)}\biggr).$$ -/
theorem measureReal_norm_sum_ge_and_quadVar_le_pinelisBernstein
    {T : ℕ} {R V ε : ℝ} {d : ℕ → Ω → H}
    (hd_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (d k)) (hR : 0 ≤ R)
    (hd_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ R)
    (hd_mean : ∀ k < T, μ[d k | ℱ k] =ᵐ[μ] 0)
    (hε : 0 ≤ ε) (hV : 0 < V) :
    μ.real {ω | ε ≤ ‖∑ k ∈ Finset.range T, d k ω‖ ∧
        ∑ k ∈ Finset.range T, μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω ≤ V} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (V + R * ε / 3))) := by
  obtain ⟨M, hM, hM0, hMT, hMbdd, hMQV⟩ :=
    exists_martingale_extending_diff_range hd_meas hR hd_bdd hd_mean
  simpa only [hMT, hMQV] using
    hM.measureReal_norm_ge_and_predictableQuadVariation_le
      (ae_of_all _ hM0) hR hMbdd hε hV

end HilbertDiffSums

end DifferenceSumWrappers

/-! ### 5. Infinite-dimensional realizability and hypothesis-sharpness witnesses -/

section Witnesses

private abbrev l2Nat : Type := lp (fun _ : ℕ ↦ ℝ) 2

private lemma not_finiteDimensional_l2Nat : ¬ FiniteDimensional ℝ l2Nat := by
  intro hfin
  let b : HilbertBasis ℕ ℝ l2Nat := default
  have : Finite ℕ := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

private def l2UnitBasis0 : l2Nat := (default : HilbertBasis ℕ ℝ l2Nat) 0

private lemma norm_l2UnitBasis0 : ‖l2UnitBasis0‖ = 1 :=
  (default : HilbertBasis ℕ ℝ l2Nat).orthonormal.1 0

private abbrev fairCoinProb : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private def fairCoinHilbertWalk : ℕ → Bool → l2Nat :=
  fun n ω ↦ fairCoinWalk n ω • l2UnitBasis0

private lemma martingale_fairCoinHilbertWalk :
    Martingale fairCoinHilbertWalk fairCoinFiltration fairCoinProb := by
  let L : ℝ →L[ℝ] l2Nat := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) l2UnitBasis0
  have hadp : StronglyAdapted fairCoinFiltration fairCoinHilbertWalk := fun n ↦
    (martingale_fairCoinWalk.stronglyAdapted n).smul stronglyMeasurable_const
  refine ⟨hadp, fun {s t} hst ↦ ?_⟩
  have hcomm := (L.comp_condExp_comm (martingale_fairCoinWalk.integrable t)
    (m := fairCoinFiltration s)).symm
  filter_upwards [hcomm, martingale_fairCoinWalk.condExp_ae_eq hst] with ω hc hmg
  change fairCoinProb[L ∘ fairCoinWalk t | fairCoinFiltration s] ω = L (fairCoinWalk s ω)
  rw [hc, Function.comp_apply, hmg]

private lemma norm_fairCoinHilbertWalk_inc_le_one (k : ℕ) (ω : Bool) :
    ‖fairCoinHilbertWalk (k + 1) ω - fairCoinHilbertWalk k ω‖ ≤ 1 := by
  cases k with
  | zero =>
    simp only [fairCoinHilbertWalk, fairCoinWalk_zero, zero_smul, sub_zero, norm_smul,
      norm_l2UnitBasis0, mul_one, Real.norm_eq_abs]
    cases ω <;> simp
  | succ _ =>
    simp [fairCoinHilbertWalk]

private lemma quadVar_fairCoinHilbertWalk_one (ω : Bool) :
    predictableQuadVariation fairCoinHilbertWalk fairCoinFiltration fairCoinProb 1 ω = 1 := by
  rw [predictableQuadVariation_succ, predictableQuadVariation_zero, zero_add]
  have hsq : (fun ω' : Bool ↦ ‖fairCoinHilbertWalk 1 ω' - fairCoinHilbertWalk 0 ω'‖ ^ 2) =
      fun _ ↦ (1 : ℝ) := by
    ext ω'
    simp only [fairCoinHilbertWalk, fairCoinWalk_zero, zero_smul, sub_zero, norm_smul,
      norm_l2UnitBasis0, mul_one, Real.norm_eq_abs]
    cases ω' <;> simp
  rw [hsq, condExp_const (fairCoinFiltration.le 0) (1 : ℝ)]

/-- **Infinite-dimensional realizability witness**: on the genuinely infinite-dimensional Hilbert
space $\ell^2(\mathbb{N}; \mathbb{R})$ (`¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`), there
exist a probability space, a filtration, and a non-constant martingale satisfying all hypotheses of
the Pinelis–Bernstein inequality with strictly positive tail probability and active exponential
bound. -/
theorem exists_infiniteDimensional_martingale_pinelisBernstein :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → lp (fun _ : ℕ ↦ ℝ) 2),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      M 0 = 0 ∧
      M 1 true ≠ M 1 false ∧
      (∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ 1) ∧
      (∀ ω, predictableQuadVariation M ℱ μ 1 ω = 1) ∧
      0 < μ.real {ω | 1 ≤ ‖M 1 ω‖} ∧
      μ.real {ω | 1 ≤ ‖M 1 ω‖} ≤ 2 * Real.exp (-1 ^ 2 / (2 * (1 + 1 * 1 / 3))) := by
  refine ⟨not_finiteDimensional_l2Nat, fairCoinProb, fairCoinFiltration, fairCoinHilbertWalk,
    inferInstance, martingale_fairCoinHilbertWalk, by ext ω; simp [fairCoinHilbertWalk], ?_,
    fun k ↦ ae_of_all _ (norm_fairCoinHilbertWalk_inc_le_one k),
    quadVar_fairCoinHilbertWalk_one, ?_, ?_⟩
  · intro h
    have hnorm : ‖fairCoinHilbertWalk 1 true - fairCoinHilbertWalk 1 false‖ = 0 := by
      rw [h, sub_self, norm_zero]
    have htwo : ‖fairCoinHilbertWalk 1 true - fairCoinHilbertWalk 1 false‖ = 2 := by
      simp only [fairCoinHilbertWalk, fairCoinWalk_succ, ↓reduceIte, Bool.false_eq_true]
      rw [← sub_smul, norm_smul, norm_l2UnitBasis0, mul_one, Real.norm_eq_abs]
      norm_num
    linarith
  · have huniv : {ω : Bool | 1 ≤ ‖fairCoinHilbertWalk 1 ω‖} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, fairCoinHilbertWalk, norm_smul,
        norm_l2UnitBasis0, mul_one, Real.norm_eq_abs]
      cases ω <;> simp
    rw [huniv, probReal_univ]
    exact zero_lt_one
  · exact martingale_fairCoinHilbertWalk.measureReal_norm_ge_le_pinelisBernstein
      (ae_of_all _ fun _ ↦ by simp [fairCoinHilbertWalk]) zero_le_one
      (fun k _ ↦ ae_of_all _ (norm_fairCoinHilbertWalk_inc_le_one k))
      (ae_of_all _ fun ω ↦ (quadVar_fairCoinHilbertWalk_one ω).le) zero_le_one zero_lt_one

/-- **Sharpness of the martingale zero-conditional-mean hypothesis**: without `Martingale M ℱ μ`,
an adapted process in $\ell^2(\mathbb{N}; \mathbb{R})$ with $M_0 = 0$, unit increment norm
$\|M_{k+1} - M_k\| = 1$, and predictable quadratic variation $\langle M \rangle_{16} = 16 \le 16$
violates the Localized Pinelis–Bernstein quantile bound at $T = 16$, $V = 16$, $R = 1$,
$\delta = 1 / 2$. -/
theorem exists_adapted_violating_pinelisBernstein_without_martingale :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → lp (fun _ : ℕ ↦ ℝ) 2),
      IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ X ∧
      X 0 = 0 ∧
      (∀ k ω, ‖X (k + 1) ω - X k ω‖ ≤ 1) ∧
      (∀ ω, predictableQuadVariation X ℱ μ 16 ω ≤ 16) ∧
      ¬ (μ.real {ω | Real.sqrt (2 * 16 * Real.log (2 / (1 / 2))) +
            2 * 1 * Real.log (2 / (1 / 2)) / 3 < ‖X 16 ω‖ ∧
            predictableQuadVariation X ℱ μ 16 ω ≤ 16} ≤ 1 / 2) := by
  let X : ℕ → Bool → l2Nat := fun n _ ↦ (n : ℝ) • l2UnitBasis0
  have hinc : ∀ k ω, ‖X (k + 1) ω - X k ω‖ = 1 := fun k ω ↦ by
    dsimp only [X]
    rw [← sub_smul, Nat.cast_succ, add_sub_cancel_left, one_smul, norm_l2UnitBasis0]
  have hQV16 : ∀ ω, predictableQuadVariation X fairCoinFiltration fairCoinProb 16 ω = 16 := by
    intro ω
    rw [predictableQuadVariation_def]
    have hterm : ∀ k ∈ Finset.range 16,
        fairCoinProb[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | fairCoinFiltration k] ω = 1 := by
      intro k _
      have hfn : (fun ω' : Bool ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext ω'; rw [hinc k ω', one_pow]
      rw [hfn, condExp_const (fairCoinFiltration.le k) (1 : ℝ)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
    norm_num
  refine ⟨fairCoinProb, fairCoinFiltration, X, inferInstance, fun _ ↦ stronglyMeasurable_const,
    by ext ω; simp [X], fun k ω ↦ (hinc k ω).le, fun ω ↦ (hQV16 ω).le, ?_⟩
  have hlog4_lt : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
    rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
  have hsqrt_le : Real.sqrt (2 * 16 * Real.log (2 / (1 / 2))) ≤ 8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have huniv : {ω : Bool | Real.sqrt (2 * 16 * Real.log (2 / (1 / 2))) +
      2 * 1 * Real.log (2 / (1 / 2)) / 3 < ‖X 16 ω‖ ∧
      predictableQuadVariation X fairCoinFiltration fairCoinProb 16 ω ≤ 16} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨?_, (hQV16 ω).le⟩
    have hnorm16 : ‖X 16 ω‖ = 16 := by
      dsimp only [X]
      rw [norm_smul, norm_l2UnitBasis0, mul_one, Real.norm_of_nonneg (by norm_num)]
      norm_num
    rw [hnorm16]; linarith
  rw [huniv, probReal_univ]; norm_num

/-- **Sharpness of the predictable-quadratic-variation localization**: for a genuine martingale in
$\ell^2(\mathbb{N}; \mathbb{R})$ with $M_0 = 0$ and $\|M_{k+1} - M_k\| \le 1$, omitting the
localization clause `predictableQuadVariation M ℱ μ T ω ≤ V` at $T = 1$, $R = 1$, $V = 0$, and
$\delta = 7 / 8$ makes the tail probability equal to $1 > 7 / 8$. -/
theorem exists_martingale_violating_pinelisBernstein_without_quadVar_le :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → lp (fun _ : ℕ ↦ ℝ) 2),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      M 0 = 0 ∧
      (∀ k, ∀ᵐ ω ∂μ, ‖M (k + 1) ω - M k ω‖ ≤ 1) ∧
      ¬ (μ.real {ω | Real.sqrt (2 * 0 * Real.log (2 / (7 / 8))) +
            2 * 1 * Real.log (2 / (7 / 8)) / 3 < ‖M 1 ω‖} ≤ 7 / 8) := by
  refine ⟨fairCoinProb, fairCoinFiltration, fairCoinHilbertWalk, inferInstance,
    martingale_fairCoinHilbertWalk, by ext ω; simp [fairCoinHilbertWalk],
    fun k ↦ ae_of_all _ (norm_fairCoinHilbertWalk_inc_le_one k), ?_⟩
  have hlog_lt : Real.log (2 / (7 / 8 : ℝ)) < 1 := by
    rw [show (2 : ℝ) / (7 / 8) = 16 / 7 by norm_num]
    have hexp1 : (16 / 7 : ℝ) < Real.exp 1 := by
      have hq := Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp1
  have huniv : {ω : Bool | Real.sqrt (2 * 0 * Real.log (2 / (7 / 8))) +
      2 * 1 * Real.log (2 / (7 / 8)) / 3 < ‖fairCoinHilbertWalk 1 ω‖} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, mul_zero, zero_mul, Real.sqrt_zero,
      zero_add]
    have hnorm1 : ‖fairCoinHilbertWalk 1 ω‖ = 1 := by
      simp only [fairCoinHilbertWalk, norm_smul, norm_l2UnitBasis0, mul_one, Real.norm_eq_abs]
      cases ω <;> simp
    rw [hnorm1]; linarith
  rw [huniv, probReal_univ]; norm_num

end Witnesses

end MeasureTheory

end
