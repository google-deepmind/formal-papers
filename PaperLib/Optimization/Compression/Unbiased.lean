/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.Independence.Integration

/-!
# Unbiased Stochastic Compression Operators

Reusable theory of unbiased $\alpha$-variance-bounded stochastic compression operators
$C : \Xi \to H \to H$ on real inner product and Hilbert spaces $H$, including elementary
instances, product-measure lifting over random vectors, independent $n$-worker variance
reduction, and nontrivial positive and sharpness witnesses:

- Definition and basic Hilbert-space calculus (`Optimization.IsUnbiasedCompressor`): $L^2(\mu)$
  membership, unbiasedness $\int C(\xi, u)\,d\mu(\xi) = u$, relative variance bound
  $\int \|C(\xi, u) - u\|^2\,d\mu(\xi) \le \alpha \|u\|^2$, orthogonality of compression error
  $\int \langle v, C(\xi, u) - u\rangle\,d\mu(\xi) = 0$, second-moment identity
  $\int \|C(\xi, u)\|^2\,d\mu(\xi) = \|u\|^2 + \int \|C(\xi, u) - u\|^2\,d\mu(\xi)$, and
  second-moment bound $\le (1 + \alpha)\|u\|^2$.
- Elementary compressors: the zero-variance identity compressor
  (`Optimization.isUnbiasedCompressor_id`), the fair-coin probability measure on `Bool`
  (`Optimization.fairCoinMeasure`), and the Rademacher scaling compressor
  (`Optimization.rademacherCompressor`) with exact variance parameter $\alpha = 1$.
- Product-measure lifting (`IsUnbiasedCompressor.memLp_prod_comp`,
  `IsUnbiasedCompressor.integral_prod_comp_eq`,
  `IsUnbiasedCompressor.integral_prod_inner_comp_sub_eq_zero`,
  `IsUnbiasedCompressor.integral_prod_norm_comp_sub_sq_le`) for jointly strongly measurable
  compressors applied to $L^2(P_0)$ random vectors on $P_0 \otimes \mu$.
- Independent $n$-worker (`Fin n`) variance reduction on $P_{\mathrm{workers}} = \mu^{\otimes n}$
  for both deterministic inputs and $L^2(P_0)$ random inputs
  (`IsUnbiasedCompressor.integral_pi_norm_avg_sub_sq_le`,
  `IsUnbiasedCompressor.memLp_prod_pi_add_avg`,
  `IsUnbiasedCompressor.memLp_prod_pi_add_avg_sub`,
  `IsUnbiasedCompressor.integral_prod_pi_inner_avg_sub_eq_zero`,
  `IsUnbiasedCompressor.integral_prod_pi_norm_add_avg_sub_sq_le`).
- Nontrivial positive variance-reduction and biased-compressor separation witnesses
  (`Optimization.exists_nontrivial_unbiasedCompressor_variance_reduction`,
  `Optimization.exists_biased_compressor_not_unbiased`).

## Main declarations

- **Unbiased compressor definition & basic API**: `Optimization.IsUnbiasedCompressor`,
  `Optimization.isUnbiasedCompressor_def`, `Optimization.isUnbiasedCompressor_iff`,
  `Optimization.IsUnbiasedCompressor.memLp_apply`,
  `Optimization.IsUnbiasedCompressor.aestronglyMeasurable`,
  `Optimization.IsUnbiasedCompressor.integrable`,
  `Optimization.IsUnbiasedCompressor.integral_eq`,
  `Optimization.IsUnbiasedCompressor.integral_norm_sub_sq_le`,
  `Optimization.IsUnbiasedCompressor.memLp_sub`,
  `Optimization.IsUnbiasedCompressor.integrable_sub`,
  `Optimization.IsUnbiasedCompressor.integral_sub_eq_zero`,
  `Optimization.IsUnbiasedCompressor.integral_inner_sub_eq_zero`,
  `Optimization.IsUnbiasedCompressor.integral_norm_sq_eq`,
  `Optimization.IsUnbiasedCompressor.integral_norm_sq_le`,
  `Optimization.IsUnbiasedCompressor.mono`,
  `Optimization.IsUnbiasedCompressor.nonneg`.
- **Elementary compressors**: `Optimization.isUnbiasedCompressor_id`,
  `Optimization.fairCoinMeasure`, `Optimization.fairCoinMeasure_def`,
  `Optimization.instIsProbabilityMeasureFairCoinMeasure`,
  `Optimization.integral_fairCoinMeasure`, `Optimization.rademacherCompressor`,
  `Optimization.rademacherCompressor_def`, `Optimization.rademacherCompressor_true`,
  `Optimization.rademacherCompressor_false`,
  `Optimization.stronglyMeasurable_rademacherCompressor`,
  `Optimization.stronglyMeasurable_uncurry_rademacherCompressor`,
  `Optimization.integral_norm_rademacherCompressor_sub_sq`,
  `Optimization.isUnbiasedCompressor_rademacherCompressor`,
  `Optimization.not_isUnbiasedCompressor_rademacherCompressor_of_lt`.
- **Product-measure lifting**: `Optimization.IsUnbiasedCompressor.memLp_prod_comp`,
  `Optimization.IsUnbiasedCompressor.memLp_prod_comp_sub`,
  `Optimization.IsUnbiasedCompressor.integral_prod_comp_eq`,
  `Optimization.IsUnbiasedCompressor.integral_prod_inner_comp_sub_eq_zero`,
  `Optimization.IsUnbiasedCompressor.integral_prod_norm_comp_sub_sq_le`.
- **Independent multi-worker variance reduction**:
  `Optimization.IsUnbiasedCompressor.memLp_pi_worker_error`,
  `Optimization.IsUnbiasedCompressor.integral_pi_worker_error_eq_zero`,
  `Optimization.IsUnbiasedCompressor.integral_pi_inner_worker_error_eq_zero`,
  `Optimization.IsUnbiasedCompressor.integral_pi_norm_avg_sub_sq_eq`,
  `Optimization.IsUnbiasedCompressor.integral_pi_norm_avg_sub_sq_le`,
  `Optimization.IsUnbiasedCompressor.memLp_prod_pi_avg_sub`,
  `Optimization.IsUnbiasedCompressor.memLp_prod_pi_add_avg`,
  `Optimization.IsUnbiasedCompressor.memLp_prod_pi_add_avg_sub`,
  `Optimization.IsUnbiasedCompressor.integral_prod_pi_inner_avg_sub_eq_zero`,
  `Optimization.IsUnbiasedCompressor.integral_prod_pi_norm_add_avg_sub_sq_le`.
- **Witnesses**:
  `Optimization.exists_nontrivial_unbiasedCompressor_variance_reduction`,
  `Optimization.exists_biased_compressor_not_unbiased`.

## References

* Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov, *Effective Method with Compression for
  Distributed and Federated Cocoercive Variational Inequalities*, arXiv:2412.14935 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Optimization

/-! ### Unbiased stochastic compression operators -/

section UnbiasedDef

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $C : \Xi \to H \to H$ is an unbiased $\alpha$-compressor with respect to a
measure $\mu$ on $\Xi$ if $C(\cdot, u) \in L^2(\mu)$, $\int C(\xi, u)\,d\mu(\xi) = u$, and
$\int \|C(\xi, u) - u\|^2\,d\mu(\xi) \le \alpha \|u\|^2$ for every $u \in H$. -/
def IsUnbiasedCompressor (C : Ξ → H → H) (μ : Measure Ξ) (α : ℝ) : Prop :=
  (∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
    (∀ u : H, ∫ ξ, C ξ u ∂μ = u) ∧
    (∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ α * ‖u‖ ^ 2)

/-- Definitional unfolding of `Optimization.IsUnbiasedCompressor`. -/
theorem isUnbiasedCompressor_def (C : Ξ → H → H) (μ : Measure Ξ) (α : ℝ) :
    IsUnbiasedCompressor C μ α =
      ((∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
        (∀ u : H, ∫ ξ, C ξ u ∂μ = u) ∧
        (∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ α * ‖u‖ ^ 2)) :=
  rfl

/-- Characterization of `Optimization.IsUnbiasedCompressor` as a conjunction of second-moment,
unbiasedness, and relative variance bounds. -/
@[simp, grind =]
theorem isUnbiasedCompressor_iff {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ} :
    IsUnbiasedCompressor C μ α ↔
      (∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
        (∀ u : H, ∫ ξ, C ξ u ∂μ = u) ∧
        (∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ α * ‖u‖ ^ 2) :=
  Iff.rfl

variable {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ}

/-- Every evaluation $u \mapsto C(\cdot, u)$ of an unbiased compressor lies in $L^2(\mu)$. -/
theorem IsUnbiasedCompressor.memLp_apply (hC : IsUnbiasedCompressor C μ α) (u : H) :
    MemLp (fun ξ ↦ C ξ u) 2 μ :=
  hC.1 u

/-- Every evaluation $\xi \mapsto C(\xi, u)$ of an unbiased compressor is
a.e. strongly measurable with respect to $\mu$. -/
theorem IsUnbiasedCompressor.aestronglyMeasurable (hC : IsUnbiasedCompressor C μ α) (u : H) :
    AEStronglyMeasurable (fun ξ ↦ C ξ u) μ :=
  (hC.memLp_apply u).aestronglyMeasurable

/-- On a finite measure space, every evaluation $\xi \mapsto C(\xi, u)$ of an unbiased
compressor is Bochner integrable. -/
theorem IsUnbiasedCompressor.integrable [IsFiniteMeasure μ]
    (hC : IsUnbiasedCompressor C μ α) (u : H) :
    Integrable (fun ξ ↦ C ξ u) μ :=
  (hC.memLp_apply u).integrable one_le_two

/-- Every unbiased compressor preserves expectation: $\int C(\xi, u)\,d\mu(\xi) = u$. -/
theorem IsUnbiasedCompressor.integral_eq (hC : IsUnbiasedCompressor C μ α) (u : H) :
    ∫ ξ, C ξ u ∂μ = u :=
  hC.2.1 u

/-- Relative variance bound of an unbiased $\alpha$-compressor:
$\int \|C(\xi, u) - u\|^2\,d\mu(\xi) \le \alpha \|u\|^2$. -/
theorem IsUnbiasedCompressor.integral_norm_sub_sq_le (hC : IsUnbiasedCompressor C μ α) (u : H) :
    ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ α * ‖u‖ ^ 2 :=
  hC.2.2 u

/-- Monotonicity of `IsUnbiasedCompressor` in the variance parameter $\alpha$. -/
theorem IsUnbiasedCompressor.mono {β : ℝ} (hC : IsUnbiasedCompressor C μ α) (hαβ : α ≤ β) :
    IsUnbiasedCompressor C μ β := by
  refine ⟨hC.memLp_apply, hC.integral_eq, fun u ↦ ?_⟩
  exact (hC.integral_norm_sub_sq_le u).trans (mul_le_mul_of_nonneg_right hαβ (sq_nonneg ‖u‖))

/-- On a nontrivial space, the variance parameter $\alpha$ of an unbiased compressor is
nonnegative. -/
theorem IsUnbiasedCompressor.nonneg [Nontrivial H] (hC : IsUnbiasedCompressor C μ α) :
    0 ≤ α := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have h0 : 0 ≤ α * ‖u‖ ^ 2 :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hC.integral_norm_sub_sq_le u)
  exact nonneg_of_mul_nonneg_left h0 hnorm_pos

/-- On a finite measure space, the compression error $\xi \mapsto C(\xi, u) - u$ lies in
$L^2(\mu)$. -/
theorem IsUnbiasedCompressor.memLp_sub [IsFiniteMeasure μ]
    (hC : IsUnbiasedCompressor C μ α) (u : H) :
    MemLp (fun ξ ↦ C ξ u - u) 2 μ :=
  (hC.memLp_apply u).sub (memLp_const u)

/-- On a finite measure space, the compression error $\xi \mapsto C(\xi, u) - u$ is Bochner
integrable. -/
theorem IsUnbiasedCompressor.integrable_sub [IsFiniteMeasure μ]
    (hC : IsUnbiasedCompressor C μ α) (u : H) :
    Integrable (fun ξ ↦ C ξ u - u) μ :=
  (hC.memLp_sub u).integrable one_le_two

/-- On a probability space, the compression error has zero mean:
$\int (C(\xi, u) - u)\,d\mu(\xi) = 0$. -/
theorem IsUnbiasedCompressor.integral_sub_eq_zero [IsProbabilityMeasure μ]
    (hC : IsUnbiasedCompressor C μ α) (u : H) :
    ∫ ξ, (C ξ u - u) ∂μ = 0 := by
  by_cases hH : CompleteSpace H
  · rw [integral_sub (hC.integrable u) (integrable_const u), hC.integral_eq u,
      integral_const, probReal_univ, one_smul, sub_self]
  · exact integral_of_not_completeSpace hH

/-- On a probability space over a real Hilbert space, the compression error is weakly orthogonal
to every vector $v \in H$: $\int \langle v, C(\xi, u) - u\rangle\,d\mu(\xi) = 0$. -/
theorem IsUnbiasedCompressor.integral_inner_sub_eq_zero [IsProbabilityMeasure μ]
    [CompleteSpace H] (hC : IsUnbiasedCompressor C μ α) (v u : H) :
    ∫ ξ, ⟪v, C ξ u - u⟫_ℝ ∂μ = 0 := by
  rw [integral_inner (hC.integrable_sub u) v, hC.integral_sub_eq_zero u, inner_zero_right]

/-- Exact second-moment identity for an unbiased compressor on a probability space over a real
Hilbert space: $\int \|C(\xi, u)\|^2\,d\mu(\xi) = \|u\|^2 + \int \|C(\xi, u) - u\|^2\,d\mu(\xi)$. -/
theorem IsUnbiasedCompressor.integral_norm_sq_eq [IsProbabilityMeasure μ] [CompleteSpace H]
    (hC : IsUnbiasedCompressor C μ α) (u : H) :
    ∫ ξ, ‖C ξ u‖ ^ 2 ∂μ = ‖u‖ ^ 2 + ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ := by
  have hsub_mem := hC.memLp_sub u
  have h_expand : ∀ ξ, ‖C ξ u‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * ⟪u, C ξ u - u⟫_ℝ + ‖C ξ u - u‖ ^ 2 := by
    intro ξ
    have hnorm := norm_add_sq_real u (C ξ u - u)
    rwa [add_sub_cancel] at hnorm
  have hint1 : Integrable (fun _ : Ξ ↦ ‖u‖ ^ 2) μ := integrable_const _
  have hint2 : Integrable (fun ξ ↦ 2 * ⟪u, C ξ u - u⟫_ℝ) μ :=
    ((hC.integrable_sub u).const_inner u).const_mul 2
  have hint3 : Integrable (fun ξ ↦ ‖C ξ u - u‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  simp_rw [h_expand]
  rw [integral_add (f := fun ξ ↦ ‖u‖ ^ 2 + 2 * ⟪u, C ξ u - u⟫_ℝ)
    (g := fun ξ ↦ ‖C ξ u - u‖ ^ 2) (hint1.add hint2) hint3,
    integral_add hint1 hint2, integral_const, probReal_univ, one_smul, integral_const_mul,
    hC.integral_inner_sub_eq_zero u u, mul_zero, add_zero]

/-- Second-moment upper bound for an unbiased $\alpha$-compressor on a probability space over a
real Hilbert space: $\int \|C(\xi, u)\|^2\,d\mu(\xi) \le (1 + \alpha)\|u\|^2$. -/
theorem IsUnbiasedCompressor.integral_norm_sq_le [IsProbabilityMeasure μ] [CompleteSpace H]
    (hC : IsUnbiasedCompressor C μ α) (u : H) :
    ∫ ξ, ‖C ξ u‖ ^ 2 ∂μ ≤ (1 + α) * ‖u‖ ^ 2 := by
  rw [hC.integral_norm_sq_eq u]
  linarith [hC.integral_norm_sub_sq_le u]

end UnbiasedDef

/-! ### Elementary unbiased compressors -/

section ElementaryCompressors

/-- On any probability space over a real Hilbert space, the identity map is an unbiased compressor
with variance parameter $\alpha = 0$. -/
theorem isUnbiasedCompressor_id {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (μ : Measure Ξ) [IsProbabilityMeasure μ] :
    IsUnbiasedCompressor (fun (_ : Ξ) (u : H) ↦ u) μ 0 := by
  refine ⟨fun u ↦ memLp_const u, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [integral_const, probReal_univ, one_smul]
  · simp

/-- The fair-coin probability measure on `Bool`, assigning mass $1/2$ to `true` and $1/2$ to
`false`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `Optimization.fairCoinMeasure`. -/
theorem fairCoinMeasure_def :
    fairCoinMeasure = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `Optimization.fairCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Integration against `Optimization.fairCoinMeasure` averages the values at `true` and
`false`. -/
@[simp, grind =]
theorem integral_fairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂fairCoinMeasure = (2⁻¹ : ℝ) • f true + (2⁻¹ : ℝ) • f false := by
  have hint_dirac (b : Bool) : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [fairCoinMeasure_def, integral_add_measure (hint_dirac true) (hint_dirac false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

/-- Rademacher scaling compressor on `Bool`: returns $2u$ when `b = true` and $0$ when
`b = false`. -/
def rademacherCompressor {H : Type*} [Zero H] [SMul ℝ H] (b : Bool) (u : H) : H :=
  if b then (2 : ℝ) • u else 0

/-- Definitional unfolding of `Optimization.rademacherCompressor`. -/
theorem rademacherCompressor_def {H : Type*} [Zero H] [SMul ℝ H] (b : Bool) (u : H) :
    rademacherCompressor b u = if b then (2 : ℝ) • u else 0 :=
  rfl

/-- Evaluating `Optimization.rademacherCompressor` at `true` gives $2u$. -/
@[simp, grind =]
theorem rademacherCompressor_true {H : Type*} [Zero H] [SMul ℝ H] (u : H) :
    rademacherCompressor true u = (2 : ℝ) • u :=
  rfl

/-- Evaluating `Optimization.rademacherCompressor` at `false` gives $0$. -/
@[simp, grind =]
theorem rademacherCompressor_false {H : Type*} [Zero H] [SMul ℝ H] (u : H) :
    rademacherCompressor false u = 0 :=
  rfl

/-- For every fixed vector $u$, `fun b ↦ rademacherCompressor b u` is strongly measurable on
`Bool`. -/
theorem stronglyMeasurable_rademacherCompressor {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (u : H) :
    StronglyMeasurable (fun b : Bool ↦ rademacherCompressor b u) :=
  StronglyMeasurable.of_discrete

/-- On a second-countable Borel normed space, the uncurried Rademacher compressor
`Bool × H → H` is strongly measurable. -/
theorem stronglyMeasurable_uncurry_rademacherCompressor {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] :
    StronglyMeasurable (Function.uncurry (rademacherCompressor (H := H))) := by
  refine stronglyMeasurable_uncurry_of_countable fun b ↦ ?_
  cases b
  · change StronglyMeasurable (fun _ : H ↦ (0 : H))
    exact stronglyMeasurable_const
  · exact (continuous_const_smul (2 : ℝ)).stronglyMeasurable

/-- Exact compression error variance of `Optimization.rademacherCompressor` under
`Optimization.fairCoinMeasure`: $\int \|C(b, u) - u\|^2\,d\mu(b) = \|u\|^2$. -/
theorem integral_norm_rademacherCompressor_sub_sq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (u : H) :
    ∫ b, ‖rademacherCompressor b u - u‖ ^ 2 ∂fairCoinMeasure = ‖u‖ ^ 2 := by
  rw [integral_fairCoinMeasure]
  simp only [rademacherCompressor_true, rademacherCompressor_false, zero_sub, norm_neg,
    two_smul, add_sub_cancel_right, smul_eq_mul]
  ring

/-- `Optimization.rademacherCompressor` is an unbiased compressor under
`Optimization.fairCoinMeasure` with variance parameter $\alpha = 1$. -/
theorem isUnbiasedCompressor_rademacherCompressor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsUnbiasedCompressor (rademacherCompressor (H := H)) fairCoinMeasure 1 := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · refine MemLp.of_bound (stronglyMeasurable_rademacherCompressor u).aestronglyMeasurable
      (2 * ‖u‖) (ae_of_all _ fun b ↦ ?_)
    cases b
    · simp [norm_nonneg]
    · simp [norm_smul]
  · rw [integral_fairCoinMeasure]
    simp only [rademacherCompressor_true, rademacherCompressor_false, smul_zero, add_zero,
      smul_smul]
    norm_num
  · rw [integral_norm_rademacherCompressor_sub_sq, one_mul]

/-- Sharpness of $\alpha = 1$: on a nontrivial space, `Optimization.rademacherCompressor` is not
an unbiased $\alpha$-compressor for any $\alpha < 1$. -/
theorem not_isUnbiasedCompressor_rademacherCompressor_of_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {α : ℝ} (hα : α < 1) :
    ¬ IsUnbiasedCompressor (rademacherCompressor (H := H)) fairCoinMeasure α := by
  intro hC
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hle := hC.integral_norm_sub_sq_le u
  rw [integral_norm_rademacherCompressor_sub_sq] at hle
  linarith [mul_lt_mul_of_pos_right hα hnorm_pos]

end ElementaryCompressors

/-! ### Product-measure lifting -/

private lemma aestronglyMeasurable_prod_comp {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω₀] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀}
    (hC_meas : StronglyMeasurable (Function.uncurry C))
    {u : Ω₀ → H} (hu : AEStronglyMeasurable u P₀) :
    AEStronglyMeasurable (fun p : Ω₀ × Ξ ↦ C p.2 (u p.1)) (P₀.prod μ) := by
  refine ⟨fun p : Ω₀ × Ξ ↦ C p.2 (hu.mk u p.1), ?_, ?_⟩
  · exact hC_meas.comp_measurable
      (measurable_snd.prodMk (hu.stronglyMeasurable_mk.measurable.comp measurable_fst))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hu.ae_eq_mk]
      with p hp
    simp only [hp]

private lemma integrable_inner_two {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ν : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) ν :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hf hg)

section ProductLifting

variable {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}

/-- Product-measure $L^2$-lifting for a jointly strongly measurable unbiased compressor applied
to an $L^2(P_0)$ random vector $u : \Omega_0 \to H$. -/
theorem IsUnbiasedCompressor.memLp_prod_comp [IsProbabilityMeasure μ]
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {u : Ω₀ → H} (hu : MemLp u 2 P₀) :
    MemLp (fun p : Ω₀ × Ξ ↦ C p.2 (u p.1)) 2 (P₀.prod μ) := by
  have hae : AEStronglyMeasurable (fun p : Ω₀ × Ξ ↦ C p.2 (u p.1)) (P₀.prod μ) :=
    aestronglyMeasurable_prod_comp hC_meas hu.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
  have hsq_ae : AEStronglyMeasurable (fun p : Ω₀ × Ξ ↦ ‖C p.2 (u p.1)‖ ^ 2) (P₀.prod μ) :=
    (hae.norm).pow 2
  refine (integrable_prod_iff hsq_ae).mpr ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
  · have hmem := hC.memLp_apply (u ω)
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  · have hu_sq : Integrable (fun ω ↦ (1 + α) * ‖u ω‖ ^ 2) P₀ :=
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).const_mul (1 + α)
    refine hu_sq.mono' hsq_ae.norm.integral_prod_right' (ae_of_all _ fun ω ↦ ?_)
    simp_rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hC.integral_norm_sq_le (u ω)

/-- Product-measure $L^2$-membership of the compression error $(C(\xi, u(\omega)) - u(\omega))$
on $P_0 \otimes \mu$. -/
theorem IsUnbiasedCompressor.memLp_prod_comp_sub [IsProbabilityMeasure μ]
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {u : Ω₀ → H} (hu : MemLp u 2 P₀) :
    MemLp (fun p : Ω₀ × Ξ ↦ C p.2 (u p.1) - u p.1) 2 (P₀.prod μ) :=
  (hC.memLp_prod_comp hC_meas hu).sub (hu.comp_fst μ)

/-- Unbiasedness on product spaces:
$\int_{\Omega_0 \times \Xi} C(\xi, u(\omega))\,d(P_0 \otimes \mu)(\omega, \xi) =
\int_{\Omega_0} u(\omega)\,dP_0(\omega)$. -/
theorem IsUnbiasedCompressor.integral_prod_comp_eq [IsProbabilityMeasure μ] [IsFiniteMeasure P₀]
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {u : Ω₀ → H} (hu : MemLp u 2 P₀) :
    ∫ p : Ω₀ × Ξ, C p.2 (u p.1) ∂(P₀.prod μ) = ∫ ω, u ω ∂P₀ := by
  have hint : Integrable (fun p : Ω₀ × Ξ ↦ C p.2 (u p.1)) (P₀.prod μ) :=
    (hC.memLp_prod_comp hC_meas hu).integrable one_le_two
  rw [integral_prod _ hint]
  simp_rw [hC.integral_eq]

/-- Orthogonality of lifted compression error on product spaces:
$\int_{\Omega_0 \times \Xi} \langle w(\omega), C(\xi, u(\omega)) - u(\omega)\rangle\,
d(P_0 \otimes \mu)(\omega, \xi) = 0$. -/
theorem IsUnbiasedCompressor.integral_prod_inner_comp_sub_eq_zero [IsProbabilityMeasure μ]
    [SFinite P₀] (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C))
    {u w : Ω₀ → H} (hu : MemLp u 2 P₀) (hw : MemLp w 2 P₀) :
    ∫ p : Ω₀ × Ξ, ⟪w p.1, C p.2 (u p.1) - u p.1⟫_ℝ ∂(P₀.prod μ) = 0 := by
  have hint : Integrable (fun p : Ω₀ × Ξ ↦ ⟪w p.1, C p.2 (u p.1) - u p.1⟫_ℝ) (P₀.prod μ) :=
    integrable_inner_two (hw.comp_fst μ) (hC.memLp_prod_comp_sub hC_meas hu)
  rw [integral_prod _ hint]
  simp_rw [hC.integral_inner_sub_eq_zero, integral_zero]

/-- Lifted second-moment error bound on product spaces:
$\int_{\Omega_0 \times \Xi} \|C(\xi, u(\omega)) - u(\omega)\|^2\,
d(P_0 \otimes \mu)(\omega, \xi) \le \alpha \int_{\Omega_0} \|u(\omega)\|^2\,dP_0(\omega)$. -/
theorem IsUnbiasedCompressor.integral_prod_norm_comp_sub_sq_le [IsProbabilityMeasure μ]
    [SFinite P₀] (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C))
    {u : Ω₀ → H} (hu : MemLp u 2 P₀) :
    ∫ p : Ω₀ × Ξ, ‖C p.2 (u p.1) - u p.1‖ ^ 2 ∂(P₀.prod μ) ≤ α * ∫ ω, ‖u ω‖ ^ 2 ∂P₀ := by
  have hsub_mem := hC.memLp_prod_comp_sub hC_meas hu
  have hint : Integrable (fun p : Ω₀ × Ξ ↦ ‖C p.2 (u p.1) - u p.1‖ ^ 2) (P₀.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  rw [integral_prod _ hint, ← integral_const_mul]
  exact integral_mono hint.integral_prod_left (hu_sq.const_mul α)
    fun ω ↦ hC.integral_norm_sub_sq_le (u ω)

end ProductLifting

/-! ### Independent multi-worker variance reduction -/

section WorkerVarianceReduction

section DeterministicWorkers

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ} [IsProbabilityMeasure μ] {n : ℕ}

/-- On the $n$-worker product space $\mu^{\otimes n}$, each worker's compression error
$\xi \mapsto C(\xi_i, u) - u$ lies in $L^2(\mu^{\otimes n})$. -/
theorem IsUnbiasedCompressor.memLp_pi_worker_error (hC : IsUnbiasedCompressor C μ α)
    (i : Fin n) (u : H) :
    MemLp (fun ξ : Fin n → Ξ ↦ C (ξ i) u - u) 2 (Measure.pi fun _ : Fin n ↦ μ) :=
  (hC.memLp_sub u).comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)

/-- On the $n$-worker product space $\mu^{\otimes n}$, each worker's compression error has
zero mean. -/
theorem IsUnbiasedCompressor.integral_pi_worker_error_eq_zero (hC : IsUnbiasedCompressor C μ α)
    (i : Fin n) (u : H) :
    ∫ ξ : Fin n → Ξ, (C (ξ i) u - u) ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 :=
  (integral_comp_eval (X := fun _ : Fin n ↦ Ξ) (f := fun x ↦ C x u - u)
    (hC.memLp_sub u).aestronglyMeasurable).trans (hC.integral_sub_eq_zero u)

/-- Cross-worker orthogonality under the product measure $\mu^{\otimes n}$: for distinct
workers $i \neq j$, $\int \langle C(\xi_i, u_1) - u_1, C(\xi_j, u_2) - u_2\rangle\,
d\mu^{\otimes n}(\xi) = 0$. -/
theorem IsUnbiasedCompressor.integral_pi_inner_worker_error_eq_zero [CompleteSpace H]
    (hC : IsUnbiasedCompressor C μ α) {i j : Fin n} (hij : i ≠ j) (u₁ u₂ : H) :
    ∫ ξ : Fin n → Ξ, ⟪C (ξ i) u₁ - u₁, C (ξ j) u₂ - u₂⟫_ℝ
      ∂(Measure.pi fun _ : Fin n ↦ μ) = 0 := by
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μ
  have hind : (fun ξ : Fin n → Ξ ↦ ξ i) ⟂ᵢ[P_workers] (fun ξ ↦ ξ j) :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun hij
  have hint_eval (u : H) (k : Fin n) :
      Integrable (fun x ↦ C x u - u) (P_workers.map (Function.eval k)) := by
    rw [(measurePreserving_eval (fun _ : Fin n ↦ μ) k).map_eq]
    exact hC.integrable_sub u
  have hbilin := hind.integral_bilin_comp_comp
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    (hint_eval u₁ i) (hint_eval u₂ j) (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
  dsimp only [P_workers] at hbilin
  simp only [innerSL_apply_apply ℝ] at hbilin
  rw [hbilin, hC.integral_pi_worker_error_eq_zero i u₁,
    hC.integral_pi_worker_error_eq_zero j u₂, inner_zero_left]

/-- Exact $n$-worker variance decomposition for the average compression error on
$\mu^{\otimes n}$:
$\int \left\|\frac{1}{n} \sum_i (C(\xi_i, v_i) - v_i)\right\|^2\,d\mu^{\otimes n}(\xi) =
n^{-2} \sum_i \int \|C(\xi, v_i) - v_i\|^2\,d\mu(\xi)$. -/
theorem IsUnbiasedCompressor.integral_pi_norm_avg_sub_sq_eq [CompleteSpace H]
    (hC : IsUnbiasedCompressor C μ α) (v : Fin n → H) :
    ∫ ξ : Fin n → Ξ, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (C (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∫ ξ, ‖C ξ (v i) - v i‖ ^ 2 ∂μ := by
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μ
  have herr_mem : ∀ i : Fin n, MemLp (fun ξ : Fin n → Ξ ↦ C (ξ i) (v i) - v i) 2 P_workers :=
    fun i ↦ hC.memLp_pi_worker_error i (v i)
  have hinner_int : ∀ i j : Fin n,
      Integrable (fun ξ : Fin n → Ξ ↦ ⟪C (ξ i) (v i) - v i, C (ξ j) (v j) - v j⟫_ℝ)
        P_workers :=
    fun i j ↦ memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (herr_mem i) (herr_mem j))
  have hnorm_smul : ∀ ξ : Fin n → Ξ,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (C (ξ i) (v i) - v i)‖ ^ 2 =
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          ⟪C (ξ i) (v i) - v i, C (ξ j) (v j) - v j⟫_ℝ := by
    intro ξ
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
  have hsum_inner :
      ∫ ξ, (∑ i : Fin n, ∑ j : Fin n, ⟪C (ξ i) (v i) - v i, C (ξ j) (v j) - v j⟫_ℝ) ∂P_workers =
        ∑ i : Fin n, ∫ ξ, ‖C ξ (v i) - v i‖ ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hinner_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hinner_int i j,
      Finset.sum_eq_single i (fun j _ hji ↦ hC.integral_pi_inner_worker_error_eq_zero hji.symm
        (v i) (v j)) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp_rw [real_inner_self_eq_norm_sq]
    exact integral_comp_eval (X := fun _ : Fin n ↦ Ξ) (f := fun x ↦ ‖C x (v i) - v i‖ ^ 2)
      ((hC.memLp_sub (v i)).aestronglyMeasurable.norm.pow 2)
  simp_rw [hnorm_smul]
  rw [integral_const_mul, hsum_inner]

/-- Independent $n$-worker variance reduction bound on $\mu^{\otimes n}$:
$\int \left\|\frac{1}{n} \sum_i (C(\xi_i, v_i) - v_i)\right\|^2\,d\mu^{\otimes n}(\xi) \le
\frac{\alpha}{n^2} \sum_i \|v_i\|^2$. -/
theorem IsUnbiasedCompressor.integral_pi_norm_avg_sub_sq_le [CompleteSpace H]
    (hC : IsUnbiasedCompressor C μ α) (v : Fin n → H) :
    ∫ ξ : Fin n → Ξ, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (C (ξ i) (v i) - v i)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      (α / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [hC.integral_pi_norm_avg_sub_sq_eq v]
  calc
    ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∫ ξ, ‖C ξ (v i) - v i‖ ^ 2 ∂μ
      ≤ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, α * ‖v i‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
        exact Finset.sum_le_sum fun i _ ↦ hC.integral_norm_sub_sq_le (v i)
    _ = (α / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

end DeterministicWorkers

section RandomWorkers

variable {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}
  [IsProbabilityMeasure μ] {n : ℕ}

/-- Product-$L^2$ membership of the $n$-worker average compression error on
$P_0 \otimes \mu^{\otimes n}$. -/
theorem IsUnbiasedCompressor.memLp_prod_pi_avg_sub (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    {v : Fin n → Ω₀ → H} (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦
        (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.2 i) (v i p.1) - v i p.1))
      2 (P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μ
  have hterm : ∀ i : Fin n,
      MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦ C (p.2 i) (v i p.1) - v i p.1) 2
        (P₀.prod P_workers) := by
    intro i
    have hmp : MeasurePreserving (Prod.map id (Function.eval i))
        (P₀.prod P_workers) (P₀.prod μ) :=
      (MeasurePreserving.id P₀).prod (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
    exact (hC.memLp_prod_comp_sub hC_meas (hv i)).comp_measurePreserving hmp
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hterm i).const_smul (n : ℝ)⁻¹

/-- Product-$L^2$ membership of $u(\omega) + \frac{1}{n} \sum_i C(\xi_i, v_i(\omega))$ on
$P_0 \otimes \mu^{\otimes n}$. -/
theorem IsUnbiasedCompressor.memLp_prod_pi_add_avg (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    {u : Ω₀ → H} {v : Fin n → Ω₀ → H}
    (hu : MemLp u 2 P₀) (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦
        u p.1 + (n : ℝ)⁻¹ • ∑ i : Fin n, C (p.2 i) (v i p.1))
      2 (P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μ
  have hterm : ∀ i : Fin n,
      MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦ C (p.2 i) (v i p.1)) 2 (P₀.prod P_workers) := by
    intro i
    have hmp : MeasurePreserving (Prod.map id (Function.eval i))
        (P₀.prod P_workers) (P₀.prod μ) :=
      (MeasurePreserving.id P₀).prod (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
    exact (hC.memLp_prod_comp hC_meas (hv i)).comp_measurePreserving hmp
  exact (hu.comp_fst P_workers).add
    ((memLp_finsetSum Finset.univ fun i _ ↦ hterm i).const_smul (n : ℝ)⁻¹)

/-- Product-$L^2$ membership of $u(\omega) + \frac{1}{n} \sum_i (C(\xi_i, v_i(\omega)) -
v_i(\omega))$ on $P_0 \otimes \mu^{\otimes n}$. -/
theorem IsUnbiasedCompressor.memLp_prod_pi_add_avg_sub (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    {u : Ω₀ → H} {v : Fin n → Ω₀ → H}
    (hu : MemLp u 2 P₀) (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦
        u p.1 + (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.2 i) (v i p.1) - v i p.1))
      2 (P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
  (hu.comp_fst _).add (hC.memLp_prod_pi_avg_sub hC_meas hv)

/-- Orthogonality of any $L^2(P_0)$ vector $w(\omega)$ against the $n$-worker average
compression error on $P_0 \otimes \mu^{\otimes n}$. -/
theorem IsUnbiasedCompressor.integral_prod_pi_inner_avg_sub_eq_zero
    (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    {w : Ω₀ → H} {v : Fin n → Ω₀ → H}
    (hw : MemLp w 2 P₀) (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (Fin n → Ξ),
        ⟪w p.1, (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.2 i) (v i p.1) - v i p.1)⟫_ℝ
      ∂(P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) = 0 := by
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μ
  have havg_mem := hC.memLp_prod_pi_avg_sub hC_meas hv
  have hint : Integrable (fun p : Ω₀ × (Fin n → Ξ) ↦
      ⟪w p.1, (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.2 i) (v i p.1) - v i p.1)⟫_ℝ)
      (P₀.prod P_workers) :=
    integrable_inner_two (hw.comp_fst P_workers) havg_mem
  rw [integral_prod _ hint]
  have hinner_zero : ∀ ω : Ω₀,
      ∫ ξ : Fin n → Ξ,
          ⟪w ω, (n : ℝ)⁻¹ • ∑ i : Fin n, (C (ξ i) (v i ω) - v i ω)⟫_ℝ ∂P_workers = 0 := by
    intro ω
    have hξ_int : Integrable
        (fun ξ : Fin n → Ξ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (C (ξ i) (v i ω) - v i ω))
        P_workers :=
      ((integrable_finsetSum Finset.univ fun i _ ↦
        (hC.memLp_pi_worker_error i (v i ω)).integrable one_le_two).smul (n : ℝ)⁻¹)
    rw [integral_inner hξ_int (w ω), integral_smul,
      integral_finsetSum Finset.univ fun i _ ↦
        (hC.memLp_pi_worker_error i (v i ω)).integrable one_le_two]
    simp only [hC.integral_pi_worker_error_eq_zero, Finset.sum_const_zero, smul_zero,
      inner_zero_right]
  simp_rw [hinner_zero, integral_zero]

/-- Random-vector independent $n$-worker variance reduction bound on
$P_0 \otimes \mu^{\otimes n}$:
$\int \|u(\omega) + \frac{1}{n} \sum_i (C(\xi_i, v_i(\omega)) - v_i(\omega))\|^2\,
d(P_0 \otimes \mu^{\otimes n})(\omega, \xi) \le
\int \|u(\omega)\|^2\,dP_0(\omega) +
\frac{\alpha}{n^2} \sum_i \int \|v_i(\omega)\|^2\,dP_0(\omega)$. -/
theorem IsUnbiasedCompressor.integral_prod_pi_norm_add_avg_sub_sq_le
    (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) [SFinite P₀]
    {u : Ω₀ → H} {v : Fin n → Ω₀ → H}
    (hu : MemLp u 2 P₀) (hv : ∀ i : Fin n, MemLp (v i) 2 P₀) :
    ∫ p : Ω₀ × (Fin n → Ξ),
        ‖u p.1 + (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.2 i) (v i p.1) - v i p.1)‖ ^ 2
      ∂(P₀.prod (Measure.pi fun _ : Fin n ↦ μ)) ≤
      ∫ ω, ‖u ω‖ ^ 2 ∂P₀ + (α / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖v i ω‖ ^ 2 ∂P₀ := by
  let P_workers : Measure (Fin n → Ξ) := Measure.pi fun _ : Fin n ↦ μ
  let Δ : Ω₀ × (Fin n → Ξ) → H :=
    fun p ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (C (p.2 i) (v i p.1) - v i p.1)
  have hu_fst_mem : MemLp (fun p : Ω₀ × (Fin n → Ξ) ↦ u p.1) 2 (P₀.prod P_workers) :=
    hu.comp_fst P_workers
  have hΔ_mem : MemLp Δ 2 (P₀.prod P_workers) := hC.memLp_prod_pi_avg_sub hC_meas hv
  have hint1 : Integrable (fun p : Ω₀ × (Fin n → Ξ) ↦ ‖u p.1‖ ^ 2) (P₀.prod P_workers) :=
    (memLp_two_iff_integrable_sq_norm hu_fst_mem.aestronglyMeasurable).mp hu_fst_mem
  have hint2 : Integrable (fun p : Ω₀ × (Fin n → Ξ) ↦ 2 * ⟪u p.1, Δ p⟫_ℝ) (P₀.prod P_workers) :=
    (integrable_inner_two hu_fst_mem hΔ_mem).const_mul 2
  have hint3 : Integrable (fun p : Ω₀ × (Fin n → Ξ) ↦ ‖Δ p‖ ^ 2) (P₀.prod P_workers) :=
    (memLp_two_iff_integrable_sq_norm hΔ_mem.aestronglyMeasurable).mp hΔ_mem
  have hexpand : ∀ p : Ω₀ × (Fin n → Ξ),
      ‖u p.1 + Δ p‖ ^ 2 = ‖u p.1‖ ^ 2 + 2 * ⟪u p.1, Δ p⟫_ℝ + ‖Δ p‖ ^ 2 :=
    fun p ↦ norm_add_sq_real (u p.1) (Δ p)
  have hu_eq : ∫ p : Ω₀ × (Fin n → Ξ), ‖u p.1‖ ^ 2 ∂(P₀.prod P_workers) = ∫ ω, ‖u ω‖ ^ 2 ∂P₀ := by
    rw [integral_fun_fst (fun ω ↦ ‖u ω‖ ^ 2), probReal_univ, one_smul]
  have hcross_eq : ∫ p : Ω₀ × (Fin n → Ξ), 2 * ⟪u p.1, Δ p⟫_ℝ ∂(P₀.prod P_workers) = 0 := by
    rw [integral_const_mul, hC.integral_prod_pi_inner_avg_sub_eq_zero hC_meas hu hv, mul_zero]
  have hv_sq : ∀ i : Fin n, Integrable (fun ω ↦ ‖v i ω‖ ^ 2) P₀ := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hv i).aestronglyMeasurable).mp (hv i)
  have hbound_int : Integrable (fun ω ↦ (α / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖v i ω‖ ^ 2) P₀ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hv_sq i).const_mul (α / (n : ℝ) ^ 2)
  have hvar_le :
      ∫ p : Ω₀ × (Fin n → Ξ), ‖Δ p‖ ^ 2 ∂(P₀.prod P_workers) ≤
        (α / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖v i ω‖ ^ 2 ∂P₀ := by
    rw [integral_prod _ hint3]
    calc
      ∫ ω, (∫ ξ : Fin n → Ξ, ‖Δ (ω, ξ)‖ ^ 2 ∂P_workers) ∂P₀
        ≤ ∫ ω, ((α / (n : ℝ) ^ 2) * ∑ i : Fin n, ‖v i ω‖ ^ 2) ∂P₀ :=
          integral_mono hint3.integral_prod_left hbound_int fun ω ↦
            hC.integral_pi_norm_avg_sub_sq_le (fun i ↦ v i ω)
      _ = (α / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ‖v i ω‖ ^ 2 ∂P₀ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hv_sq i]
  change ∫ p, ‖u p.1 + Δ p‖ ^ 2 ∂(P₀.prod P_workers) ≤ _
  simp_rw [hexpand]
  rw [integral_add (f := fun p ↦ ‖u p.1‖ ^ 2 + 2 * ⟪u p.1, Δ p⟫_ℝ)
    (g := fun p ↦ ‖Δ p‖ ^ 2) (hint1.add hint2) hint3,
    integral_add hint1 hint2, hu_eq, hcross_eq, add_zero]
  linarith

end RandomWorkers

end WorkerVarianceReduction

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Nontrivial positive witness for unbiased compression and multi-worker variance reduction:
on $H = \mathbb{R}^2$ with Euclidean norm and the Rademacher compressor under
`Optimization.fairCoinMeasure`, $C$ is a jointly strongly measurable unbiased $1$-compressor
whose single-worker error variance on a nonzero unit vector equals $1$, while averaging across
$n = 2$ independent workers strictly reduces the variance below the single-worker variance. -/
theorem exists_nontrivial_unbiasedCompressor_variance_reduction :
    ∃ (Ξ H : Type) (_ : MeasurableSpace Ξ) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : CompleteSpace H) (μ : Measure Ξ) (C : Ξ → H → H) (u : H) (n : ℕ),
      Nontrivial Ξ ∧ Nontrivial H ∧ IsProbabilityMeasure μ ∧ 2 ≤ n ∧ u ≠ 0 ∧
        IsUnbiasedCompressor C μ 1 ∧ StronglyMeasurable (Function.uncurry C) ∧
        (∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ = ‖u‖ ^ 2) ∧
        ∫ ξ : Fin n → Ξ, ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (C (ξ i) u - u)‖ ^ 2
          ∂(Measure.pi fun _ : Fin n ↦ μ) < ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu_norm : ‖u‖ = 1 := by
    simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm0 : ‖u‖ = 0 := by rw [h0, norm_zero]
    linarith [hu_norm, hnorm0]
  have hC :
      IsUnbiasedCompressor (rademacherCompressor (H := EuclideanSpace ℝ (Fin 2)))
        fairCoinMeasure 1 :=
    isUnbiasedCompressor_rademacherCompressor
  have hC_meas :
      StronglyMeasurable
        (Function.uncurry (rademacherCompressor (H := EuclideanSpace ℝ (Fin 2)))) :=
    stronglyMeasurable_uncurry_rademacherCompressor
  have hsingle : ∫ ξ, ‖rademacherCompressor ξ u - u‖ ^ 2 ∂fairCoinMeasure = ‖u‖ ^ 2 :=
    integral_norm_rademacherCompressor_sub_sq u
  have hworkers := hC.integral_pi_norm_avg_sub_sq_le (n := 2) (fun _ : Fin 2 ↦ u)
  have hlt :
      ∫ ξ : Fin 2 → Bool,
          ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, (rademacherCompressor (ξ i) u - u)‖ ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure) <
        ∫ ξ, ‖rademacherCompressor ξ u - u‖ ^ 2 ∂fairCoinMeasure := by
    rw [hsingle, hu_norm, one_pow]
    calc
      ∫ ξ : Fin 2 → Bool,
          ‖((2 : ℕ) : ℝ)⁻¹ • ∑ i : Fin 2, (rademacherCompressor (ξ i) u - u)‖ ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure)
        ≤ ((1 : ℝ) / ((2 : ℕ) : ℝ) ^ 2) * ∑ _ : Fin 2, ‖u‖ ^ 2 := hworkers
      _ = 2⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hu_norm]
        norm_num
      _ < 1 := by norm_num
  exact ⟨Bool, EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fairCoinMeasure, rademacherCompressor, u, 2, inferInstance,
    inferInstance, inferInstance, le_rfl, hu_ne, hC, hC_meas, hsingle, hlt⟩

/-- Negative sharpness witness: the unscaled Bernoulli sparsifier $C(b, u) = \mathbf{1}_b u$
under `Optimization.fairCoinMeasure` on $H = \mathbb{R}^2$ lies in $L^2(\mu)$ and is a
contractive compressor with $\int \|C(b, u) - u\|^2\,d\mu(b) = \frac{1}{2}\|u\|^2$, yet fails
`Optimization.IsUnbiasedCompressor` for every variance parameter $\alpha \in \mathbb{R}$. -/
theorem exists_biased_compressor_not_unbiased :
    ∃ (Ξ H : Type) (_ : MeasurableSpace Ξ) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (μ : Measure Ξ) (C : Ξ → H → H),
      Nontrivial Ξ ∧ Nontrivial H ∧ IsProbabilityMeasure μ ∧
        (∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
        (∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ = (2⁻¹ : ℝ) * ‖u‖ ^ 2) ∧
        ∀ α : ℝ, ¬ IsUnbiasedCompressor C μ α := by
  let C : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun b u ↦ if b then u else 0
  have hmem : ∀ u : EuclideanSpace ℝ (Fin 2), MemLp (fun b ↦ C b u) 2 fairCoinMeasure := by
    intro u
    refine MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖u‖
      (ae_of_all _ fun b ↦ ?_)
    cases b <;> simp [C, norm_nonneg]
  have hvar : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫ b, ‖C b u - u‖ ^ 2 ∂fairCoinMeasure = (2⁻¹ : ℝ) * ‖u‖ ^ 2 := by
    intro u
    rw [integral_fairCoinMeasure]
    simp only [C, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Bool.false_eq_true, zero_sub, norm_neg, smul_eq_mul]
    ring
  have hnot : ∀ α : ℝ, ¬ IsUnbiasedCompressor C fairCoinMeasure α := by
    intro α hC
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hu_ne : u ≠ 0 := by
      intro h0
      have hnorm : ‖u‖ = 1 := by simp [u]
      have hnorm0 : ‖u‖ = 0 := by rw [h0, norm_zero]
      linarith
    have hint := hC.integral_eq u
    rw [integral_fairCoinMeasure] at hint
    simp only [C, ↓reduceIte, Bool.false_eq_true, smul_zero, add_zero] at hint
    have hsmul : (2⁻¹ : ℝ) • u + -u = (-(2⁻¹ : ℝ)) • u := by
      rw [← neg_one_smul ℝ u, ← add_smul]
      congr 1
      norm_num
    have hzero : (-(2⁻¹ : ℝ)) • u = 0 := by
      rw [← hsmul, ← sub_eq_add_neg, hint, sub_self]
    rcases smul_eq_zero.mp hzero with hcoeff | hvec
    · norm_num at hcoeff
    · exact hu_ne hvec
  exact ⟨Bool, EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    fairCoinMeasure, C, inferInstance, inferInstance, inferInstance, hmem, hvar, hnot⟩

end Witnesses

end Optimization
