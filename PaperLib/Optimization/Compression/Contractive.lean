/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.RandK
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Notation
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Contractive Compression Operators

Reusable theory of deterministic, stochastic, and conditional $\alpha$-contractive compression
operators $\mathbb{C}(\alpha)$ on real normed, inner product, and Hilbert spaces $H$, including
three-point contraction (3PC) inequalities, bridges from unbiased compressors and Rand-$K$
sparsification, product-measure lifting, conditional contractive compressors on filtrations and
infinite product spaces, and positive and sharpness witnesses:

- **Deterministic contractive compressors (`Optimization.IsDetContractiveCompressor`)**:
  pointwise contraction $\|C(u) - u\|^2 \le (1 - \alpha)\|u\|^2$, parameter monotonicity, upper
  bound $\alpha \le 1$ on nontrivial spaces, identity ($\alpha = 1$) and zero ($\alpha = 0$)
  compressors, block-diagonal product compression on `PiLp 2 H` with minimum contraction parameter
  `Finset.univ.inf' Finset.univ_nonempty α` (and `⨅ i, α i`), and the deterministic three-point
  contraction (3PC) inequality (`IsDetContractiveCompressor.three_point_bound`).
- **Stochastic contractive compressors (`Optimization.IsContractiveCompressor`)**:
  $L^2(\mu)$ membership and expected squared-error contraction
  $\int \|C(\xi, u) - u\|^2\,d\mu(\xi) \le (1 - \alpha)\|u\|^2$, second-moment bound
  $\int \|C(\xi, u)\|^2\,d\mu(\xi) \le 2(2 - \alpha)\|u\|^2$, parameter monotonicity, upper bound
  $\alpha \le 1$ on nontrivial spaces, identity and deterministic liftings.
- **Bridges from unbiased compressors**: scaling an unbiased $\omega$-compressor by
  $(\omega + 1)^{-1}$ yields a contractive $(\omega + 1)^{-1}$-compressor
  (`IsUnbiasedCompressor.isContractiveCompressor_smul`), specializing to unscaled Rand-$K$
  coordinate projection with parameter $k / d$
  (`Optimization.isContractiveCompressor_unscaled_randK`).
- **Product-measure lifting and conditional contractive compressors
  (`Optimization.IsCondContractiveCompressor`)**: $L^2(P_0 \otimes \mu)$ lifting for jointly
  strongly measurable compressors over $L^2(P_0)$ random vectors, conditional contractive
  compressors with respect to a sub-$\sigma$-algebra $\mathcal{G}$, the conditional three-point
  contraction inequality (`IsCondContractiveCompressor.condExp_three_point_bound`), state-adaptive
  measurable deterministic compressors (`Optimization.isCondContractiveCompressor_of_det`),
  independent product-space lifting (`IsContractiveCompressor.isCondContractiveCompressor_prod`),
  and infinite-product filtration lifting with respect to `MeasureTheory.Filtration.piFinset`
  (`IsContractiveCompressor.isCondContractiveCompressor_infinitePi`).
- **Positive and sharpness witnesses**: the unscaled fair-coin Bernoulli sparsifier on
  `EuclideanSpace ℝ (Fin 2)` with $\alpha = 1 / 2$
  (`Optimization.exists_nontrivial_contractiveCompressor_witness`), failure of contraction for
  $\alpha > 1 / 2$ (`Optimization.not_isContractiveCompressor_of_gt`) and $\alpha > 1$
  (`Optimization.not_isContractiveCompressor_of_one_lt`), and a conditional witness on
  `Measure.infinitePi`.

## Main declarations

- **Deterministic contractive compressors**: `Optimization.IsDetContractiveCompressor`,
  `Optimization.isDetContractiveCompressor_def`, `Optimization.isDetContractiveCompressor_iff`,
  `Optimization.IsDetContractiveCompressor.apply`, `Optimization.IsDetContractiveCompressor.mono`,
  `Optimization.IsDetContractiveCompressor.le_one`, `Optimization.isDetContractiveCompressor_id`,
  `Optimization.isDetContractiveCompressor_zero`, `Optimization.isDetContractiveCompressor_piLp`,
  `Optimization.isDetContractiveCompressor_piLp_ciInf`,
  `Optimization.IsDetContractiveCompressor.three_point_bound`.
- **Stochastic contractive compressors**: `Optimization.IsContractiveCompressor`,
  `Optimization.isContractiveCompressor_def`, `Optimization.isContractiveCompressor_iff`,
  `Optimization.IsContractiveCompressor.memLp_apply`,
  `Optimization.IsContractiveCompressor.aestronglyMeasurable`,
  `Optimization.IsContractiveCompressor.integrable`,
  `Optimization.IsContractiveCompressor.integral_norm_sub_sq_le`,
  `Optimization.IsContractiveCompressor.memLp_sub`,
  `Optimization.IsContractiveCompressor.integrable_sub`,
  `Optimization.IsContractiveCompressor.integral_norm_sq_le`,
  `Optimization.IsContractiveCompressor.mono`, `Optimization.IsContractiveCompressor.le_one`,
  `Optimization.isContractiveCompressor_id`,
  `Optimization.IsDetContractiveCompressor.isContractiveCompressor`,
  `Optimization.isContractiveCompressor_of_det`.
- **Bridges from unbiased compressors**:
  `Optimization.IsUnbiasedCompressor.isContractiveCompressor_smul`,
  `Optimization.isContractiveCompressor_unscaled_randK`,
  `Optimization.unscaled_randKApply_eq`.
- **Product-measure lifting**: `Optimization.IsContractiveCompressor.memLp_prod_comp`,
  `Optimization.IsContractiveCompressor.memLp_prod_comp_sub`,
  `Optimization.IsContractiveCompressor.integral_prod_norm_comp_sub_sq_le`.
- **Conditional contractive compressors**: `Optimization.IsCondContractiveCompressor`,
  `Optimization.isCondContractiveCompressor_def`, `Optimization.isCondContractiveCompressor_iff`,
  `Optimization.IsCondContractiveCompressor.memLp_comp`,
  `Optimization.IsCondContractiveCompressor.memLp_comp_sub`,
  `Optimization.IsCondContractiveCompressor.condExp_norm_sub_sq_ae_le`,
  `Optimization.IsCondContractiveCompressor.mono`,
  `Optimization.IsCondContractiveCompressor.integral_norm_sub_sq_le`,
  `Optimization.IsCondContractiveCompressor.condExp_three_point_bound`,
  `Optimization.isCondContractiveCompressor_of_det`,
  `Optimization.IsContractiveCompressor.isCondContractiveCompressor_prod`,
  `Optimization.IsContractiveCompressor.isCondContractiveCompressor_infinitePi`.
- **Witnesses**: `Optimization.bernoulliSparsifier`, `Optimization.bernoulliSparsifier_def`,
  `Optimization.bernoulliSparsifier_true`, `Optimization.bernoulliSparsifier_false`,
  `Optimization.stronglyMeasurable_bernoulliSparsifier`,
  `Optimization.stronglyMeasurable_uncurry_bernoulliSparsifier`,
  `Optimization.integral_norm_bernoulliSparsifier_sub_sq`,
  `Optimization.isContractiveCompressor_bernoulliSparsifier`,
  `Optimization.exists_nontrivial_contractiveCompressor_witness`,
  `Optimization.not_isContractiveCompressor_of_gt`,
  `Optimization.not_isContractiveCompressor_of_one_lt`,
  `Optimization.not_isDetContractiveCompressor_of_one_lt`,
  `Optimization.exists_nontrivial_condContractiveCompressor_witness`.

## References

* Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco Canini, Peter Richtárik, *Kimad: Adaptive Gradient
  Compression with Bandwidth Awareness*, arXiv:2312.08053 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace MeasureTheory

namespace Optimization

/-! ### Deterministic contractive compression operators -/

section DeterministicContractive

variable {H : Type*} [NormedAddCommGroup H]

/-- A deterministic operator $C : H \to H$ is an $\alpha$-contractive compressor if
$\|C(u) - u\|^2 \le (1 - \alpha) \|u\|^2$ for every $u \in H$. -/
def IsDetContractiveCompressor (C : H → H) (α : ℝ) : Prop :=
  ∀ u : H, ‖C u - u‖ ^ 2 ≤ (1 - α) * ‖u‖ ^ 2

/-- Definitional unfolding of `Optimization.IsDetContractiveCompressor`. -/
theorem isDetContractiveCompressor_def (C : H → H) (α : ℝ) :
    IsDetContractiveCompressor C α = (∀ u : H, ‖C u - u‖ ^ 2 ≤ (1 - α) * ‖u‖ ^ 2) :=
  rfl

/-- Characterization of `Optimization.IsDetContractiveCompressor` by the pointwise squared-error
contraction inequality. -/
@[simp, grind =]
theorem isDetContractiveCompressor_iff {C : H → H} {α : ℝ} :
    IsDetContractiveCompressor C α ↔ ∀ u : H, ‖C u - u‖ ^ 2 ≤ (1 - α) * ‖u‖ ^ 2 :=
  Iff.rfl

variable {C : H → H} {α : ℝ}

/-- Pointwise squared-error contraction bound of a deterministic $\alpha$-contractive compressor:
$\|C(u) - u\|^2 \le (1 - \alpha) \|u\|^2$. -/
theorem IsDetContractiveCompressor.apply (hC : IsDetContractiveCompressor C α) (u : H) :
    ‖C u - u‖ ^ 2 ≤ (1 - α) * ‖u‖ ^ 2 :=
  hC u

/-- Monotonicity of `IsDetContractiveCompressor` in the contraction parameter $\alpha$: smaller
$\alpha' \le \alpha$ gives a weaker contraction bound. -/
theorem IsDetContractiveCompressor.mono {α' : ℝ}
    (hC : IsDetContractiveCompressor C α) (hα : α' ≤ α) :
    IsDetContractiveCompressor C α' := by
  intro u
  exact (hC.apply u).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖u‖))

/-- On a nontrivial normed space, the contraction parameter $\alpha$ of any deterministic
contractive compressor satisfies $\alpha \le 1$. -/
theorem IsDetContractiveCompressor.le_one [Nontrivial H]
    (hC : IsDetContractiveCompressor C α) :
    α ≤ 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have h0 : 0 ≤ (1 - α) * ‖u‖ ^ 2 := (sq_nonneg _).trans (hC.apply u)
  linarith [nonneg_of_mul_nonneg_left h0 hnorm_pos]

/-- The identity map is a deterministic contractive compressor with parameter $\alpha = 1$. -/
theorem isDetContractiveCompressor_id :
    IsDetContractiveCompressor (fun u : H ↦ u) 1 := by
  intro u
  simp

/-- The zero map is a deterministic contractive compressor with parameter $\alpha = 0$. -/
theorem isDetContractiveCompressor_zero :
    IsDetContractiveCompressor (fun _ : H ↦ (0 : H)) 0 := by
  intro u
  simp

private lemma norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E]
    {ζ : ℝ} (hζ : 0 < ζ) (x y : E) :
    ‖x + y‖ ^ 2 ≤ (1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2 := by
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hdiff : 0 ≤ ζ * ((1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2 - (‖x‖ + ‖y‖) ^ 2) := by
    calc
      ζ * ((1 + ζ) * ‖x‖ ^ 2 + (1 + ζ⁻¹) * ‖y‖ ^ 2 - (‖x‖ + ‖y‖) ^ 2)
        = (ζ * ‖x‖ - ‖y‖) ^ 2 + (ζ * ζ⁻¹ - 1) * ‖y‖ ^ 2 := by ring
      _ = (ζ * ‖x‖ - ‖y‖) ^ 2 := by rw [mul_inv_cancel₀ hζ.ne']; ring
      _ ≥ 0 := sq_nonneg _
  linarith [nonneg_of_mul_nonneg_right hdiff hζ]

/-- Deterministic three-point contraction (3PC) inequality: for $\alpha \le 1$, $\zeta > 0$,
$\theta = 1 - (1 - \alpha)(1 + \zeta)$, and $\beta = (1 - \alpha)(1 + \zeta^{-1})$, every
deterministic $\alpha$-contractive compressor satisfies
$\|u + C(g_{\mathrm{next}} - u) - g_{\mathrm{next}}\|^2 \le
(1 - \theta)\|u - g\|^2 + \beta\|g_{\mathrm{next}} - g\|^2$. -/
theorem IsDetContractiveCompressor.three_point_bound
    (hC : IsDetContractiveCompressor C α) (hα : α ≤ 1) {ζ : ℝ} (hζ : 0 < ζ)
    (u g g_next : H) :
    let θ := 1 - (1 - α) * (1 + ζ)
    let β := (1 - α) * (1 + ζ⁻¹)
    ‖u + C (g_next - u) - g_next‖ ^ 2 ≤ (1 - θ) * ‖u - g‖ ^ 2 + β * ‖g_next - g‖ ^ 2 := by
  dsimp only
  have heq : u + C (g_next - u) - g_next = C (g_next - u) - (g_next - u) := by abel
  have hsplit : g_next - u = (g - u) + (g_next - g) := by abel
  have hyoung : ‖g_next - u‖ ^ 2 ≤ (1 + ζ) * ‖u - g‖ ^ 2 + (1 + ζ⁻¹) * ‖g_next - g‖ ^ 2 := by
    rw [hsplit]
    simpa only [norm_sub_rev g u] using norm_add_sq_le_young hζ (g - u) (g_next - g)
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
  rw [heq]
  calc
    ‖C (g_next - u) - (g_next - u)‖ ^ 2 ≤ (1 - α) * ‖g_next - u‖ ^ 2 := hC.apply (g_next - u)
    _ ≤ (1 - α) * ((1 + ζ) * ‖u - g‖ ^ 2 + (1 + ζ⁻¹) * ‖g_next - g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hyoung h1α
    _ = (1 - (1 - (1 - α) * (1 + ζ))) * ‖u - g‖ ^ 2 + ((1 - α) * (1 + ζ⁻¹)) * ‖g_next - g‖ ^ 2 := by
      ring

end DeterministicContractive

section PiLpContractive

/-- Block-diagonal product of deterministic contractive compressors on `PiLp 2 H`: if each block
$C_i : H_i \to H_i$ is $\alpha_i$-contractive over a nonempty finite index type `ι`, then the
block-diagonal map is contractive with parameter $\min_i \alpha_i$. -/
theorem isDetContractiveCompressor_piLp {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    {C : ∀ i, H i → H i} {α : ι → ℝ}
    (hC : ∀ i, IsDetContractiveCompressor (C i) (α i)) :
    IsDetContractiveCompressor (fun u : PiLp 2 H ↦ WithLp.toLp 2 fun i ↦ C i (u i))
      (Finset.univ.inf' Finset.univ_nonempty α) := by
  intro u
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : Finset.univ.inf' Finset.univ_nonempty α ≤ α i :=
    Finset.inf'_le α (Finset.mem_univ i)
  calc
    ‖(WithLp.toLp 2 (fun j ↦ C j (u j)) - u) i‖ ^ 2
      = ‖C i (u i) - u i‖ ^ 2 := rfl
    _ ≤ (1 - α i) * ‖u i‖ ^ 2 := (hC i).apply (u i)
    _ ≤ (1 - Finset.univ.inf' Finset.univ_nonempty α) * ‖u i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖u i‖)

/-- Infimum-parameter form of `Optimization.isDetContractiveCompressor_piLp` using `⨅ i, α i`. -/
theorem isDetContractiveCompressor_piLp_ciInf {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    {C : ∀ i, H i → H i} {α : ι → ℝ}
    (hC : ∀ i, IsDetContractiveCompressor (C i) (α i)) :
    IsDetContractiveCompressor (fun u : PiLp 2 H ↦ WithLp.toLp 2 fun i ↦ C i (u i))
      (⨅ i, α i) := by
  refine (isDetContractiveCompressor_piLp hC).mono ?_
  rw [Finset.le_inf'_iff]
  exact fun i _ ↦ ciInf_le (Set.Finite.bddBelow (Set.finite_range α)) i

end PiLpContractive

/-! ### Stochastic contractive compression operators -/

section StochasticContractive

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H]

/-- An operator $C : \Xi \to H \to H$ is a stochastic $\alpha$-contractive compressor with respect
to a measure $\mu$ on $\Xi$ if $C(\cdot, u) \in L^2(\mu)$ and
$\int \|C(\xi, u) - u\|^2\,d\mu(\xi) \le (1 - \alpha) \|u\|^2$ for every $u \in H$. -/
def IsContractiveCompressor (C : Ξ → H → H) (μ : Measure Ξ) (α : ℝ) : Prop :=
  (∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
    (∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ (1 - α) * ‖u‖ ^ 2)

/-- Definitional unfolding of `Optimization.IsContractiveCompressor`. -/
theorem isContractiveCompressor_def (C : Ξ → H → H) (μ : Measure Ξ) (α : ℝ) :
    IsContractiveCompressor C μ α =
      ((∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
        (∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ (1 - α) * ‖u‖ ^ 2)) :=
  rfl

/-- Characterization of `Optimization.IsContractiveCompressor` as a conjunction of $L^2(\mu)$
membership and expected squared-error contraction. -/
@[simp, grind =]
theorem isContractiveCompressor_iff {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ} :
    IsContractiveCompressor C μ α ↔
      (∀ u : H, MemLp (fun ξ ↦ C ξ u) 2 μ) ∧
        (∀ u : H, ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ (1 - α) * ‖u‖ ^ 2) :=
  Iff.rfl

variable {C : Ξ → H → H} {μ : Measure Ξ} {α : ℝ}

/-- Every evaluation $\xi \mapsto C(\xi, u)$ of a contractive compressor lies in $L^2(\mu)$. -/
theorem IsContractiveCompressor.memLp_apply (hC : IsContractiveCompressor C μ α) (u : H) :
    MemLp (fun ξ ↦ C ξ u) 2 μ :=
  hC.1 u

/-- Every evaluation $\xi \mapsto C(\xi, u)$ of a contractive compressor is a.e. strongly
measurable with respect to $\mu$. -/
theorem IsContractiveCompressor.aestronglyMeasurable
    (hC : IsContractiveCompressor C μ α) (u : H) :
    AEStronglyMeasurable (fun ξ ↦ C ξ u) μ :=
  (hC.memLp_apply u).aestronglyMeasurable

/-- On a finite measure space, every evaluation $\xi \mapsto C(\xi, u)$ of a contractive
compressor is Bochner integrable. -/
theorem IsContractiveCompressor.integrable [IsFiniteMeasure μ]
    (hC : IsContractiveCompressor C μ α) (u : H) :
    Integrable (fun ξ ↦ C ξ u) μ :=
  (hC.memLp_apply u).integrable one_le_two

/-- Expected squared-error contraction bound of a stochastic $\alpha$-contractive compressor:
$\int \|C(\xi, u) - u\|^2\,d\mu(\xi) \le (1 - \alpha) \|u\|^2$. -/
theorem IsContractiveCompressor.integral_norm_sub_sq_le
    (hC : IsContractiveCompressor C μ α) (u : H) :
    ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ ≤ (1 - α) * ‖u‖ ^ 2 :=
  hC.2 u

/-- On a finite measure space, the compression error $\xi \mapsto C(\xi, u) - u$ lies in
$L^2(\mu)$. -/
theorem IsContractiveCompressor.memLp_sub [IsFiniteMeasure μ]
    (hC : IsContractiveCompressor C μ α) (u : H) :
    MemLp (fun ξ ↦ C ξ u - u) 2 μ :=
  (hC.memLp_apply u).sub (memLp_const u)

/-- On a finite measure space, the compression error $\xi \mapsto C(\xi, u) - u$ is Bochner
integrable. -/
theorem IsContractiveCompressor.integrable_sub [IsFiniteMeasure μ]
    (hC : IsContractiveCompressor C μ α) (u : H) :
    Integrable (fun ξ ↦ C ξ u - u) μ :=
  (hC.memLp_sub u).integrable one_le_two

private lemma norm_sq_le_two_mul_sub_sq_add_two_mul_sq {E : Type*} [NormedAddCommGroup E]
    (x y : E) :
    ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa [sub_add_cancel] using norm_add_le (x - y) y
  have hsq : ‖x‖ ^ 2 ≤ (‖x - y‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖x - y‖ - ‖y‖)]

/-- Second-moment upper bound for a stochastic $\alpha$-contractive compressor on a probability
space: $\int \|C(\xi, u)\|^2\,d\mu(\xi) \le 2(2 - \alpha)\|u\|^2$. -/
theorem IsContractiveCompressor.integral_norm_sq_le [IsProbabilityMeasure μ]
    (hC : IsContractiveCompressor C μ α) (u : H) :
    ∫ ξ, ‖C ξ u‖ ^ 2 ∂μ ≤ 2 * (2 - α) * ‖u‖ ^ 2 := by
  have hint_c : Integrable (fun ξ ↦ ‖C ξ u‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hC.aestronglyMeasurable u)).mp (hC.memLp_apply u)
  have hint_sub : Integrable (fun ξ ↦ ‖C ξ u - u‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hC.memLp_sub u).aestronglyMeasurable).mp (hC.memLp_sub u)
  have hint_rhs : Integrable (fun _ : Ξ ↦ 2 * ‖u‖ ^ 2) μ := integrable_const _
  calc
    ∫ ξ, ‖C ξ u‖ ^ 2 ∂μ
      ≤ ∫ ξ, (2 * ‖C ξ u - u‖ ^ 2 + 2 * ‖u‖ ^ 2) ∂μ :=
        integral_mono hint_c ((hint_sub.const_mul 2).add hint_rhs)
          fun ξ ↦ norm_sq_le_two_mul_sub_sq_add_two_mul_sq (C ξ u) u
    _ = 2 * ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ + 2 * ‖u‖ ^ 2 := by
        rw [integral_add (hint_sub.const_mul 2) hint_rhs, integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 * ((1 - α) * ‖u‖ ^ 2) + 2 * ‖u‖ ^ 2 := by
        linarith [hC.integral_norm_sub_sq_le u]
    _ = 2 * (2 - α) * ‖u‖ ^ 2 := by ring

/-- Monotonicity of `IsContractiveCompressor` in the contraction parameter $\alpha$. -/
theorem IsContractiveCompressor.mono {α' : ℝ}
    (hC : IsContractiveCompressor C μ α) (hα : α' ≤ α) :
    IsContractiveCompressor C μ α' := by
  refine ⟨hC.memLp_apply, fun u ↦ ?_⟩
  exact (hC.integral_norm_sub_sq_le u).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖u‖))

/-- On a nontrivial normed space, the contraction parameter $\alpha$ of any stochastic contractive
compressor satisfies $\alpha \le 1$. -/
theorem IsContractiveCompressor.le_one [Nontrivial H]
    (hC : IsContractiveCompressor C μ α) :
    α ≤ 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have h0 : 0 ≤ (1 - α) * ‖u‖ ^ 2 :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hC.integral_norm_sub_sq_le u)
  linarith [nonneg_of_mul_nonneg_left h0 hnorm_pos]

/-- On any finite measure space, the identity operator is a stochastic contractive compressor with
parameter $\alpha = 1$. -/
theorem isContractiveCompressor_id (μ : Measure Ξ) [IsFiniteMeasure μ] :
    IsContractiveCompressor (fun (_ : Ξ) (u : H) ↦ u) μ 1 := by
  refine ⟨fun u ↦ memLp_const u, fun u ↦ ?_⟩
  simp

/-- Any deterministic $\alpha$-contractive compressor $C : H \to H$ induces a constant stochastic
$\alpha$-contractive compressor on every probability space. -/
theorem IsDetContractiveCompressor.isContractiveCompressor {C : H → H}
    (hC : IsDetContractiveCompressor C α) (μ : Measure Ξ) [IsProbabilityMeasure μ] :
    IsContractiveCompressor (fun (_ : Ξ) (u : H) ↦ C u) μ α := by
  refine ⟨fun u ↦ memLp_const (C u), fun u ↦ ?_⟩
  rw [integral_const, probReal_univ, one_smul]
  exact hC.apply u

/-- Any measurable family of deterministic $\alpha$-contractive compressors $C : \Xi \to H \to H$
is a stochastic $\alpha$-contractive compressor on every probability space. -/
theorem isContractiveCompressor_of_det [IsProbabilityMeasure μ]
    (hC_meas : ∀ u : H, StronglyMeasurable (fun ξ ↦ C ξ u))
    (hC_det : ∀ ξ : Ξ, IsDetContractiveCompressor (C ξ) α) :
    IsContractiveCompressor C μ α := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · refine (memLp_two_iff_integrable_sq_norm (hC_meas u).aestronglyMeasurable).mpr ?_
    refine (integrable_const (2 * (2 - α) * ‖u‖ ^ 2)).mono'
      ((hC_meas u).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := norm_sq_le_two_mul_sub_sq_add_two_mul_sq (C ξ u) u
    have h2 := (hC_det ξ).apply u
    linarith
  · calc
      ∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ
        ≤ ∫ _, (1 - α) * ‖u‖ ^ 2 ∂μ := by
          refine integral_mono ?_ (integrable_const _) fun ξ ↦ (hC_det ξ).apply u
          have hsub_meas : StronglyMeasurable (fun ξ ↦ C ξ u - u) :=
            (hC_meas u).sub stronglyMeasurable_const
          refine (integrable_const ((1 - α) * ‖u‖ ^ 2)).mono'
            (hsub_meas.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (hC_det ξ).apply u
      _ = (1 - α) * ‖u‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]

end StochasticContractive

/-! ### Bridges from unbiased compressors and Rand-K -/

section UnbiasedBridge

/-- Scaling an unbiased $\omega$-compressor ($\omega \ge 0$) on a probability space over a real
Hilbert space by $(\omega + 1)^{-1}$ yields a contractive $(\omega + 1)^{-1}$-compressor. -/
theorem IsUnbiasedCompressor.isContractiveCompressor_smul
    {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Ξ → H → H} {μ : Measure Ξ} [IsProbabilityMeasure μ] {ω : ℝ}
    (hC : IsUnbiasedCompressor C μ ω) (hω : 0 ≤ ω) :
    IsContractiveCompressor (fun ξ u ↦ (ω + 1)⁻¹ • C ξ u) μ ((ω + 1)⁻¹) := by
  refine ⟨fun u ↦ (hC.memLp_apply u).const_smul (ω + 1)⁻¹, fun u ↦ ?_⟩
  set c : ℝ := (ω + 1)⁻¹
  have hω1_ne : ω + 1 ≠ 0 := by linarith
  have hexpand : ∀ ξ, ‖c • C ξ u - u‖ ^ 2 =
      c ^ 2 * ‖C ξ u‖ ^ 2 - 2 * c * ⟪u, C ξ u⟫_ℝ + ‖u‖ ^ 2 := by
    intro ξ
    rw [norm_sub_sq_real (c • C ξ u) u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm (C ξ u) u]
    ring
  have hint1 : Integrable (fun ξ ↦ c ^ 2 * ‖C ξ u‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm (hC.aestronglyMeasurable u)).mp
      (hC.memLp_apply u)).const_mul (c ^ 2)
  have hint2 : Integrable (fun ξ ↦ 2 * c * ⟪u, C ξ u⟫_ℝ) μ :=
    ((hC.integrable u).const_inner u).const_mul (2 * c)
  have hint3 : Integrable (fun _ : Ξ ↦ ‖u‖ ^ 2) μ := integrable_const _
  simp_rw [hexpand]
  rw [integral_add (f := fun ξ ↦ c ^ 2 * ‖C ξ u‖ ^ 2 - 2 * c * ⟪u, C ξ u⟫_ℝ)
    (g := fun _ ↦ ‖u‖ ^ 2) (hint1.sub hint2) hint3, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul, integral_inner (hC.integrable u) u,
    hC.integral_eq u, real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul]
  have hsq_le : c ^ 2 * ∫ ξ, ‖C ξ u‖ ^ 2 ∂μ ≤ c ^ 2 * ((1 + ω) * ‖u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hC.integral_norm_sq_le u) (sq_nonneg c)
  have hcoeff : c ^ 2 * (1 + ω) - 2 * c + 1 = 1 - c := by
    have hmul : c * (ω + 1) = 1 := inv_mul_cancel₀ hω1_ne
    calc
      c ^ 2 * (1 + ω) - 2 * c + 1 = c * (c * (ω + 1)) - 2 * c + 1 := by ring
      _ = c * 1 - 2 * c + 1 := by rw [hmul]
      _ = 1 - c := by ring
  calc
    c ^ 2 * ∫ ξ, ‖C ξ u‖ ^ 2 ∂μ - 2 * c * ‖u‖ ^ 2 + ‖u‖ ^ 2
      ≤ c ^ 2 * ((1 + ω) * ‖u‖ ^ 2) - 2 * c * ‖u‖ ^ 2 + ‖u‖ ^ 2 := by linarith [hsq_le]
    _ = (c ^ 2 * (1 + ω) - 2 * c + 1) * ‖u‖ ^ 2 := by ring
    _ = (1 - c) * ‖u‖ ^ 2 := by rw [hcoeff]

/-- Unscaled Rand-$K$ coordinate sparsification: for `1 ≤ k ≤ Fintype.card ι`, scaling
`Optimization.randKApply` by $k / d$ yields a contractive $(k / d)$-compressor under
`Optimization.randKMeasure`. -/
theorem isContractiveCompressor_unscaled_randK {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    IsContractiveCompressor
      (fun (S : Finset ι) (u : EuclideanSpace ℝ ι) ↦
        ((k : ℝ) / (Fintype.card ι : ℝ)) • randKApply ι k S u)
      (randKMeasure ι hk) ((k : ℝ) / (Fintype.card ι : ℝ)) := by
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_le_real : (k : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
  have hω_nonneg : 0 ≤ (Fintype.card ι : ℝ) / (k : ℝ) - 1 :=
    sub_nonneg.mpr ((one_le_div hk_real_pos).mpr hk_le_real)
  have hinv : ((Fintype.card ι : ℝ) / (k : ℝ) - 1 + 1)⁻¹ =
      (k : ℝ) / (Fintype.card ι : ℝ) := by
    rw [sub_add_cancel, inv_div]
  have hsmul := (isUnbiasedCompressor_randK hk_pos hk).isContractiveCompressor_smul hω_nonneg
  simp_rw [← hinv]
  exact hsmul

/-- For `1 ≤ k ≤ Fintype.card ι`, scaling `Optimization.randKApply` by $k / d$ coincides with
the unscaled coordinate projection onto `S`. -/
theorem unscaled_randKApply_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card ι) (S : Finset ι) (u : EuclideanSpace ℝ ι) :
    ((k : ℝ) / (Fintype.card ι : ℝ)) • randKApply ι k S u =
      WithLp.toLp 2 fun j ↦ if j ∈ S then u j else 0 := by
  ext j
  rw [PiLp.smul_apply, smul_eq_mul, randKApply_apply]
  change ((k : ℝ) / (Fintype.card ι : ℝ)) * (if j ∈ S then _ else _) =
    if j ∈ S then u j else 0
  split_ifs
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne, hd_ne]
  · ring

end UnbiasedBridge

/-! ### Product-measure lifting -/

private lemma aestronglyMeasurable_prod_comp {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω₀] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀}
    (hC_meas : StronglyMeasurable (Function.uncurry C))
    {v : Ω₀ → H} (hv : AEStronglyMeasurable v P₀) :
    AEStronglyMeasurable (fun p : Ω₀ × Ξ ↦ C p.2 (v p.1)) (P₀.prod μ) := by
  refine ⟨fun p : Ω₀ × Ξ ↦ C p.2 (hv.mk v p.1), ?_, ?_⟩
  · exact hC_meas.comp_measurable
      (measurable_snd.prodMk (hv.stronglyMeasurable_mk.measurable.comp measurable_fst))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hv.ae_eq_mk]
      with p hp
    simp only [hp]

section ProductLifting

variable {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
  [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}

/-- Product-measure $L^2$-lifting for a jointly strongly measurable contractive compressor applied
to an $L^2(P_0)$ random vector $v : \Omega_0 \to H$. -/
theorem IsContractiveCompressor.memLp_prod_comp [IsProbabilityMeasure μ]
    (hC : IsContractiveCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {v : Ω₀ → H} (hv : MemLp v 2 P₀) :
    MemLp (fun p : Ω₀ × Ξ ↦ C p.2 (v p.1)) 2 (P₀.prod μ) := by
  have hae : AEStronglyMeasurable (fun p : Ω₀ × Ξ ↦ C p.2 (v p.1)) (P₀.prod μ) :=
    aestronglyMeasurable_prod_comp hC_meas hv.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hae).mpr ?_
  have hsq_ae : AEStronglyMeasurable (fun p : Ω₀ × Ξ ↦ ‖C p.2 (v p.1)‖ ^ 2) (P₀.prod μ) :=
    hae.norm.pow 2
  refine (integrable_prod_iff hsq_ae).mpr ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
  · have hmem := hC.memLp_apply (v ω)
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  · have hv_sq : Integrable (fun ω ↦ 2 * (2 - α) * ‖v ω‖ ^ 2) P₀ :=
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul (2 * (2 - α))
    refine hv_sq.mono' hsq_ae.norm.integral_prod_right' (ae_of_all _ fun ω ↦ ?_)
    simp_rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hC.integral_norm_sq_le (v ω)

/-- Product-measure $L^2$-membership of the compression error $C(\xi, v(\omega)) - v(\omega)$ on
$P_0 \otimes \mu$. -/
theorem IsContractiveCompressor.memLp_prod_comp_sub [IsProbabilityMeasure μ]
    (hC : IsContractiveCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {v : Ω₀ → H} (hv : MemLp v 2 P₀) :
    MemLp (fun p : Ω₀ × Ξ ↦ C p.2 (v p.1) - v p.1) 2 (P₀.prod μ) :=
  (hC.memLp_prod_comp hC_meas hv).sub (hv.comp_fst μ)

/-- Lifted expected squared-error contraction bound on product spaces:
$\int_{\Omega_0 \times \Xi} \|C(\xi, v(\omega)) - v(\omega)\|^2\,
d(P_0 \otimes \mu)(\omega, \xi) \le (1 - \alpha) \int_{\Omega_0} \|v(\omega)\|^2\,dP_0(\omega)$. -/
theorem IsContractiveCompressor.integral_prod_norm_comp_sub_sq_le [IsProbabilityMeasure μ]
    [SFinite P₀] (hC : IsContractiveCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C))
    {v : Ω₀ → H} (hv : MemLp v 2 P₀) :
    ∫ p : Ω₀ × Ξ, ‖C p.2 (v p.1) - v p.1‖ ^ 2 ∂(P₀.prod μ) ≤
      (1 - α) * ∫ ω, ‖v ω‖ ^ 2 ∂P₀ := by
  have hsub_mem := hC.memLp_prod_comp_sub hC_meas hv
  have hint : Integrable (fun p : Ω₀ × Ξ ↦ ‖C p.2 (v p.1) - v p.1‖ ^ 2) (P₀.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P₀ :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  rw [integral_prod _ hint, ← integral_const_mul]
  exact integral_mono hint.integral_prod_left (hv_sq.const_mul (1 - α))
    fun ω ↦ hC.integral_norm_sub_sq_le (v ω)

end ProductLifting

private lemma setIntegral_prod_norm_comp_sub_sq_le {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω₀] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {C : Ξ → H → H} {μ : Measure Ξ} {P₀ : Measure Ω₀} {α : ℝ}
    [IsProbabilityMeasure μ] [SFinite P₀]
    (hC : IsContractiveCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    {v₀ : Ω₀ → H} (hv₀ : MemLp v₀ 2 P₀) (B : Set Ω₀) :
    ∫ p in B ×ˢ (Set.univ : Set Ξ), ‖C p.2 (v₀ p.1) - v₀ p.1‖ ^ 2 ∂(P₀.prod μ) ≤
      ∫ p in B ×ˢ (Set.univ : Set Ξ), (1 - α) * ‖v₀ p.1‖ ^ 2 ∂(P₀.prod μ) := by
  rw [← Measure.restrict_prod_eq_prod_univ B]
  have hv₀_res : MemLp v₀ 2 (P₀.restrict B) := hv₀.mono_measure Measure.restrict_le_self
  have hbound := hC.integral_prod_norm_comp_sub_sq_le hC_meas hv₀_res
  have hrhs :
      ∫ p : Ω₀ × Ξ, (1 - α) * ‖v₀ p.1‖ ^ 2 ∂((P₀.restrict B).prod μ) =
        (1 - α) * ∫ ω, ‖v₀ ω‖ ^ 2 ∂(P₀.restrict B) := by
    rw [integral_const_mul, integral_fun_fst (fun ω ↦ ‖v₀ ω‖ ^ 2), probReal_univ, one_smul]
  exact hbound.trans_eq hrhs.symm

/-! ### Conditional contractive compression operators -/

section ConditionalDef

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}

/-- A random operator $C : \Omega \to H \to H$ is a conditional $\alpha$-contractive compressor
with respect to a sub-$\sigma$-algebra $\mathcal{G}$ on $(\Omega, \mathbb{P})$ if for every
$\mathcal{G}$-strongly measurable $v \in L^2(\mathbb{P}; H)$, $\omega \mapsto C(\omega, v(\omega))$
belongs to $L^2(\mathbb{P}; H)$ and
$\mathbb{E}[\|C(\omega, v(\omega)) - v(\omega)\|^2 \mid \mathcal{G}] \le
(1 - \alpha) \|v(\omega)\|^2$ $\mathbb{P}$-almost surely. -/
def IsCondContractiveCompressor (𝒢 : MeasurableSpace Ω) (ℙ : Measure[mΩ] Ω)
    [NormedAddCommGroup H] (C : Ω → H → H) (α : ℝ) : Prop :=
  ∀ v : Ω → H, StronglyMeasurable[𝒢] v → MemLp v 2 ℙ →
    MemLp (fun ω ↦ C ω (v ω)) 2 ℙ ∧
      (ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ (1 - α) * ‖v ω‖ ^ 2)

/-- Definitional unfolding of `Optimization.IsCondContractiveCompressor`. -/
theorem isCondContractiveCompressor_def (𝒢 : MeasurableSpace Ω) (ℙ : Measure[mΩ] Ω)
    [NormedAddCommGroup H] (C : Ω → H → H) (α : ℝ) :
    IsCondContractiveCompressor 𝒢 ℙ C α =
      (∀ v : Ω → H, StronglyMeasurable[𝒢] v → MemLp v 2 ℙ →
        MemLp (fun ω ↦ C ω (v ω)) 2 ℙ ∧
          (ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ (1 - α) * ‖v ω‖ ^ 2)) :=
  rfl

/-- Characterization of `Optimization.IsCondContractiveCompressor` by conditional $L^2$ stability
and conditional squared-error contraction. -/
@[simp, grind =]
theorem isCondContractiveCompressor_iff {𝒢 : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
    [NormedAddCommGroup H] {C : Ω → H → H} {α : ℝ} :
    IsCondContractiveCompressor 𝒢 ℙ C α ↔
      ∀ v : Ω → H, StronglyMeasurable[𝒢] v → MemLp v 2 ℙ →
        MemLp (fun ω ↦ C ω (v ω)) 2 ℙ ∧
          (ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ (1 - α) * ‖v ω‖ ^ 2) :=
  Iff.rfl

variable [NormedAddCommGroup H] {𝒢 : MeasurableSpace Ω} {ℙ : Measure[mΩ] Ω}
  {C : Ω → H → H} {α : ℝ}

/-- Applying a conditional contractive compressor to a $\mathcal{G}$-strongly measurable
$L^2(\mathbb{P})$ vector yields an $L^2(\mathbb{P})$ random vector. -/
theorem IsCondContractiveCompressor.memLp_comp
    (hC : IsCondContractiveCompressor 𝒢 ℙ C α)
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    MemLp (fun ω ↦ C ω (v ω)) 2 ℙ :=
  (hC v hv_sm hv_mem).1

/-- Applying a conditional contractive compressor to a $\mathcal{G}$-strongly measurable
$L^2(\mathbb{P})$ vector produces an $L^2(\mathbb{P})$ compression error. -/
theorem IsCondContractiveCompressor.memLp_comp_sub
    (hC : IsCondContractiveCompressor 𝒢 ℙ C α)
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    MemLp (fun ω ↦ C ω (v ω) - v ω) 2 ℙ :=
  (hC.memLp_comp hv_sm hv_mem).sub hv_mem

/-- Conditional squared-error contraction bound for $\mathcal{G}$-strongly measurable
$L^2(\mathbb{P})$ inputs:
$\mathbb{E}[\|C(\omega, v(\omega)) - v(\omega)\|^2 \mid \mathcal{G}] \le
(1 - \alpha) \|v(\omega)\|^2$ $\mathbb{P}$-almost surely. -/
theorem IsCondContractiveCompressor.condExp_norm_sub_sq_ae_le
    (hC : IsCondContractiveCompressor 𝒢 ℙ C α)
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ] fun ω ↦ (1 - α) * ‖v ω‖ ^ 2 :=
  (hC v hv_sm hv_mem).2

/-- Monotonicity of `IsCondContractiveCompressor` in the contraction parameter $\alpha$. -/
theorem IsCondContractiveCompressor.mono {α' : ℝ}
    (hC : IsCondContractiveCompressor 𝒢 ℙ C α) (hα : α' ≤ α) :
    IsCondContractiveCompressor 𝒢 ℙ C α' := by
  intro v hv_sm hv_mem
  refine ⟨hC.memLp_comp hv_sm hv_mem, ?_⟩
  refine (hC.condExp_norm_sub_sq_ae_le hv_sm hv_mem).trans (ae_of_all _ fun ω ↦ ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖v ω‖)

/-- Unconditional expected squared-error contraction implied by conditioning on $\mathcal{G}$. -/
theorem IsCondContractiveCompressor.integral_norm_sub_sq_le
    (hC : IsCondContractiveCompressor 𝒢 ℙ C α) (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure ℙ]
    {v : Ω → H} (hv_sm : StronglyMeasurable[𝒢] v) (hv_mem : MemLp v 2 ℙ) :
    ∫ ω, ‖C ω (v ω) - v ω‖ ^ 2 ∂ℙ ≤ (1 - α) * ∫ ω, ‖v ω‖ ^ 2 ∂ℙ := by
  have hint_ce : Integrable (ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢]) ℙ := integrable_condExp
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  rw [← integral_condExp h𝒢, ← integral_const_mul]
  exact integral_mono_ae hint_ce (hv_sq.const_mul (1 - α))
    (hC.condExp_norm_sub_sq_ae_le hv_sm hv_mem)

/-- Conditional three-point contraction (3PC) inequality: for $\mathcal{G} \le m_\Omega$,
$\alpha \le 1$, $\zeta > 0$, $\theta = 1 - (1 - \alpha)(1 + \zeta)$,
$\beta = (1 - \alpha)(1 + \zeta^{-1})$, and $\mathcal{G}$-strongly measurable $L^2(\mathbb{P})$
processes $u, g, g_{\mathrm{next}}$,
$\mathbb{E}[\|u + C(g_{\mathrm{next}} - u) - g_{\mathrm{next}}\|^2 \mid \mathcal{G}] \le
(1 - \theta)\|u - g\|^2 + \beta\|g_{\mathrm{next}} - g\|^2$ $\mathbb{P}$-almost surely. -/
theorem IsCondContractiveCompressor.condExp_three_point_bound
    (hC : IsCondContractiveCompressor 𝒢 ℙ C α) (h𝒢 : 𝒢 ≤ mΩ) [IsProbabilityMeasure ℙ]
    (hα : α ≤ 1) {ζ : ℝ} (hζ : 0 < ζ)
    {u g g_next : Ω → H}
    (hu_sm : StronglyMeasurable[𝒢] u) (hu_mem : MemLp u 2 ℙ)
    (hg_sm : StronglyMeasurable[𝒢] g) (hg_mem : MemLp g 2 ℙ)
    (hg_next_sm : StronglyMeasurable[𝒢] g_next) (hg_next_mem : MemLp g_next 2 ℙ) :
    let θ := 1 - (1 - α) * (1 + ζ)
    let β := (1 - α) * (1 + ζ⁻¹)
    ℙ[fun ω ↦ ‖u ω + C ω (g_next ω - u ω) - g_next ω‖ ^ 2 | 𝒢] ≤ᵐ[ℙ]
      fun ω ↦ (1 - θ) * ‖u ω - g ω‖ ^ 2 + β * ‖g_next ω - g ω‖ ^ 2 := by
  dsimp only
  have hd_sm : StronglyMeasurable[𝒢] (fun ω ↦ g_next ω - u ω) := hg_next_sm.sub hu_sm
  have hd_mem : MemLp (fun ω ↦ g_next ω - u ω) 2 ℙ := hg_next_mem.sub hu_mem
  have hug_sm : StronglyMeasurable[𝒢] (fun ω ↦ u ω - g ω) := hu_sm.sub hg_sm
  have hug_mem : MemLp (fun ω ↦ u ω - g ω) 2 ℙ := hu_mem.sub hg_mem
  have hgg_sm : StronglyMeasurable[𝒢] (fun ω ↦ g_next ω - g ω) := hg_next_sm.sub hg_sm
  have hgg_mem : MemLp (fun ω ↦ g_next ω - g ω) 2 ℙ := hg_next_mem.sub hg_mem
  have heq :
      (fun ω ↦ ‖u ω + C ω (g_next ω - u ω) - g_next ω‖ ^ 2) =
        fun ω ↦ ‖C ω (g_next ω - u ω) - (g_next ω - u ω)‖ ^ 2 := by
    funext ω
    congr 2
    abel
  have hg1_sm : StronglyMeasurable[𝒢] (fun ω ↦ (1 - α) * ‖g_next ω - u ω‖ ^ 2) :=
    (hd_sm.norm.pow 2).const_mul (1 - α)
  have hg1_int : Integrable (fun ω ↦ (1 - α) * ‖g_next ω - u ω‖ ^ 2) ℙ :=
    ((memLp_two_iff_integrable_sq_norm hd_mem.aestronglyMeasurable).mp hd_mem).const_mul (1 - α)
  have hg2_sm :
      StronglyMeasurable[𝒢]
        (fun ω ↦ (1 - (1 - (1 - α) * (1 + ζ))) * ‖u ω - g ω‖ ^ 2 +
          ((1 - α) * (1 + ζ⁻¹)) * ‖g_next ω - g ω‖ ^ 2) :=
    ((hug_sm.norm.pow 2).const_mul _).add ((hgg_sm.norm.pow 2).const_mul _)
  have hg2_int :
      Integrable
        (fun ω ↦ (1 - (1 - (1 - α) * (1 + ζ))) * ‖u ω - g ω‖ ^ 2 +
          ((1 - α) * (1 + ζ⁻¹)) * ‖g_next ω - g ω‖ ^ 2) ℙ :=
    (((memLp_two_iff_integrable_sq_norm hug_mem.aestronglyMeasurable).mp hug_mem).const_mul
      _).add (((memLp_two_iff_integrable_sq_norm hgg_mem.aestronglyMeasurable).mp
      hgg_mem).const_mul _)
  have hpt :
      (fun ω ↦ (1 - α) * ‖g_next ω - u ω‖ ^ 2) ≤ᵐ[ℙ]
        fun ω ↦ (1 - (1 - (1 - α) * (1 + ζ))) * ‖u ω - g ω‖ ^ 2 +
          ((1 - α) * (1 + ζ⁻¹)) * ‖g_next ω - g ω‖ ^ 2 := by
    refine ae_of_all _ fun ω ↦ ?_
    have hsplit : g_next ω - u ω = (g ω - u ω) + (g_next ω - g ω) := by abel
    have hyoung :
        ‖g_next ω - u ω‖ ^ 2 ≤
          (1 + ζ) * ‖u ω - g ω‖ ^ 2 + (1 + ζ⁻¹) * ‖g_next ω - g ω‖ ^ 2 := by
      rw [hsplit]
      simpa only [norm_sub_rev (g ω) (u ω)] using
        norm_add_sq_le_young hζ (g ω - u ω) (g_next ω - g ω)
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
    calc
      (1 - α) * ‖g_next ω - u ω‖ ^ 2
        ≤ (1 - α) * ((1 + ζ) * ‖u ω - g ω‖ ^ 2 + (1 + ζ⁻¹) * ‖g_next ω - g ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hyoung h1α
      _ = (1 - (1 - (1 - α) * (1 + ζ))) * ‖u ω - g ω‖ ^ 2 +
            ((1 - α) * (1 + ζ⁻¹)) * ‖g_next ω - g ω‖ ^ 2 := by ring
  rw [heq]
  calc
    ℙ[fun ω ↦ ‖C ω (g_next ω - u ω) - (g_next ω - u ω)‖ ^ 2 | 𝒢]
      ≤ᵐ[ℙ] fun ω ↦ (1 - α) * ‖g_next ω - u ω‖ ^ 2 :=
        hC.condExp_norm_sub_sq_ae_le hd_sm hd_mem
    _ = ℙ[fun ω ↦ (1 - α) * ‖g_next ω - u ω‖ ^ 2 | 𝒢] :=
        (condExp_of_stronglyMeasurable h𝒢 hg1_sm hg1_int).symm
    _ ≤ᵐ[ℙ] ℙ[fun ω ↦ (1 - (1 - (1 - α) * (1 + ζ))) * ‖u ω - g ω‖ ^ 2 +
        ((1 - α) * (1 + ζ⁻¹)) * ‖g_next ω - g ω‖ ^ 2 | 𝒢] :=
        condExp_mono hg1_int hg2_int hpt
    _ = fun ω ↦ (1 - (1 - (1 - α) * (1 + ζ))) * ‖u ω - g ω‖ ^ 2 +
        ((1 - α) * (1 + ζ⁻¹)) * ‖g_next ω - g ω‖ ^ 2 :=
        condExp_of_stronglyMeasurable h𝒢 hg2_sm hg2_int

end ConditionalDef

/-! ### Conditional compressor constructions -/

private lemma condExp_ae_le_of_forall_setIntegral_le {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} (h𝒢 : 𝒢 ≤ mΩ) [IsProbabilityMeasure ℙ]
    {f g : Ω → ℝ} (hf : Integrable f ℙ) (hg_sm : StronglyMeasurable[𝒢] g) (hg : Integrable g ℙ)
    (hset : ∀ A : Set Ω, MeasurableSet[𝒢] A → ∫ ω in A, f ω ∂ℙ ≤ ∫ ω in A, g ω ∂ℙ) :
    ℙ[f | 𝒢] ≤ᵐ[ℙ] g := by
  let h : Ω → ℝ := ℙ[f | 𝒢]
  have hh_sm : StronglyMeasurable[𝒢] h := stronglyMeasurable_condExp
  have hh_int : Integrable h ℙ := integrable_condExp
  have hdiff_sm : StronglyMeasurable[𝒢] (g - h) := hg_sm.sub hh_sm
  have hdiff_int : Integrable (g - h) (ℙ.trim h𝒢) :=
    Integrable.trim h𝒢 (hg.sub hh_int) hdiff_sm
  have hnonneg_trim : 0 ≤ᵐ[ℙ.trim h𝒢] g - h := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hdiff_int fun A hA _ ↦ ?_
    rw [restrict_trim h𝒢 ℙ hA, ← integral_trim h𝒢 hdiff_sm]
    rw [Pi.sub_def, integral_sub hg.integrableOn hh_int.integrableOn, sub_nonneg]
    exact (setIntegral_condExp h𝒢 hf hA).trans_le (hset A hA)
  have hzero_sm : StronglyMeasurable[𝒢] (fun _ : Ω ↦ (0 : ℝ)) :=
    @stronglyMeasurable_const Ω ℝ 𝒢 _ 0
  have hS : MeasurableSet[𝒢] {ω | ¬ (0 ≤ (g - h) ω)} :=
    (hzero_sm.measurableSet_le hdiff_sm).compl
  have hnull : ℙ {ω | ¬ (0 ≤ (g - h) ω)} = 0 := by
    rw [← trim_measurableSet_eq h𝒢 hS]
    exact hnonneg_trim
  change ℙ {ω | ¬ (h ω ≤ g ω)} = 0
  have heq : {ω | ¬ (h ω ≤ g ω)} = {ω | ¬ (0 ≤ (g - h) ω)} := by
    ext ω
    simp [sub_nonneg]
  rwa [heq]

private lemma memLp_of_comp_measurePreserving {α β E : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
    {f : α → β} {g : β → E} {p : ℝ≥0∞}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) (hgf : MemLp (g ∘ f) p μ) :
    MemLp g p ν := by
  have hmap := hf.map_eq
  rw [← hmap] at hg ⊢
  exact (memLp_map_measure_iff hg hf.aemeasurable).mpr hgf

private lemma MeasurePreserving.integral_comp_aestronglyMeasurable {α β E : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → E}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hmap := hf.map_eq
  rw [← hmap] at hg ⊢
  exact (integral_map hf.aemeasurable hg).symm

section ConditionalConstructions

/-- A state-adaptive deterministic compressor $C : \Omega \to H \to H$ that is jointly
$(\mathcal{G} \otimes \mathcal{B}(H))$-strongly measurable and satisfies
$\|C(\omega, u) - u\|^2 \le (1 - \alpha)\|u\|^2$ for all $\omega, u$ is a conditional
$\alpha$-contractive compressor with respect to $\mathcal{G}$. -/
theorem isCondContractiveCompressor_of_det
    {Ω H : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {ℙ : Measure[mΩ] Ω} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {C : Ω → H → H} {α : ℝ}
    (h𝒢 : 𝒢 ≤ mΩ) [IsProbabilityMeasure ℙ]
    (hC_meas : StronglyMeasurable[𝒢.prod inferInstance] (Function.uncurry C))
    (hC_det : ∀ ω u, ‖C ω u - u‖ ^ 2 ≤ (1 - α) * ‖u‖ ^ 2) :
    IsCondContractiveCompressor 𝒢 ℙ C α := by
  intro v hv_sm hv_mem
  have hcomp_sm_𝒢 : StronglyMeasurable[𝒢] (fun ω ↦ C ω (v ω)) :=
    hC_meas.comp_measurable ((@measurable_id Ω 𝒢).prodMk hv_sm.measurable)
  have hcomp_sm : StronglyMeasurable (fun ω ↦ C ω (v ω)) :=
    hcomp_sm_𝒢.mono (m' := 𝒢) (m := mΩ) h𝒢
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem
  have hcomp_mem : MemLp (fun ω ↦ C ω (v ω)) 2 ℙ := by
    refine (memLp_two_iff_integrable_sq_norm hcomp_sm.aestronglyMeasurable).mpr ?_
    refine (hv_sq.const_mul (2 * (2 - α))).mono'
      (hcomp_sm.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := norm_sq_le_two_mul_sub_sq_add_two_mul_sq (C ω (v ω)) (v ω)
    have h2 := hC_det ω (v ω)
    linarith
  refine ⟨hcomp_mem, ?_⟩
  have hsub_mem : MemLp (fun ω ↦ C ω (v ω) - v ω) 2 ℙ := hcomp_mem.sub hv_mem
  have hsub_int : Integrable (fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hrhs_sm : StronglyMeasurable[𝒢] (fun ω ↦ (1 - α) * ‖v ω‖ ^ 2) :=
    (hv_sm.norm.pow 2).const_mul (1 - α)
  have hrhs_int : Integrable (fun ω ↦ (1 - α) * ‖v ω‖ ^ 2) ℙ := hv_sq.const_mul (1 - α)
  calc
    ℙ[fun ω ↦ ‖C ω (v ω) - v ω‖ ^ 2 | 𝒢]
      ≤ᵐ[ℙ] ℙ[fun ω ↦ (1 - α) * ‖v ω‖ ^ 2 | 𝒢] :=
        condExp_mono hsub_int hrhs_int (ae_of_all _ fun ω ↦ hC_det ω (v ω))
    _ = fun ω ↦ (1 - α) * ‖v ω‖ ^ 2 :=
        condExp_of_stronglyMeasurable h𝒢 hrhs_sm hrhs_int

/-- Product-space conditional contractive compressor: on $P_0 \otimes \mu$ with
$\mathcal{G}_0 \le m_{\Omega_0}$, applying a jointly strongly measurable $\alpha$-contractive
compressor $C$ to the independent second coordinate yields a conditional $\alpha$-contractive
compressor with respect to $\mathcal{G}_0 \circ \mathrm{fst}^{-1}$. -/
theorem IsContractiveCompressor.isCondContractiveCompressor_prod
    {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] {𝒢₀ mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure[mΩ₀] Ω₀} {μ : Measure Ξ}
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {C : Ξ → H → H} {α : ℝ}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure μ] (h𝒢₀ : 𝒢₀ ≤ mΩ₀)
    (hC : IsContractiveCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) :
    IsCondContractiveCompressor (𝒢₀.comap Prod.fst) (P₀.prod μ) (fun p u ↦ C p.2 u) α := by
  intro v hv_sm hv_mem
  obtain ⟨v₀, hv₀_sm, rfl⟩ := hv_sm.exists_eq_measurable_comp (mY := 𝒢₀)
  have hv₀_sm_amb : StronglyMeasurable v₀ := hv₀_sm.mono (m' := 𝒢₀) (m := mΩ₀) h𝒢₀
  have hv₀_mem : MemLp v₀ 2 P₀ :=
    memLp_of_comp_measurePreserving measurePreserving_fst hv₀_sm_amb.aestronglyMeasurable hv_mem
  refine ⟨hC.memLp_prod_comp hC_meas hv₀_mem, ?_⟩
  have h𝒢 : 𝒢₀.comap Prod.fst ≤ mΩ₀.prod inferInstance :=
    (MeasurableSpace.comap_mono h𝒢₀).trans (@measurable_fst Ω₀ Ξ mΩ₀ _).comap_le
  have hsub_mem := hC.memLp_prod_comp_sub hC_meas hv₀_mem
  have hf_int : Integrable (fun p : Ω₀ × Ξ ↦ ‖C p.2 (v₀ p.1) - v₀ p.1‖ ^ 2) (P₀.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hg_sm : StronglyMeasurable[𝒢₀.comap Prod.fst] (fun p : Ω₀ × Ξ ↦ (1 - α) * ‖v₀ p.1‖ ^ 2) :=
    ((hv₀_sm.norm.pow 2).const_mul (1 - α)).comp_measurable
      (@comap_measurable (Ω₀ × Ξ) Ω₀ 𝒢₀ Prod.fst)
  have hg_int : Integrable (fun p : Ω₀ × Ξ ↦ (1 - α) * ‖v₀ p.1‖ ^ 2) (P₀.prod μ) :=
    ((memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem).const_mul (1 - α)
  refine condExp_ae_le_of_forall_setIntegral_le h𝒢 hf_int hg_sm hg_int fun A hA ↦ ?_
  rcases (id hA : ∃ B : Set Ω₀, MeasurableSet[𝒢₀] B ∧ Prod.fst ⁻¹' B = A) with ⟨B, -, rfl⟩
  have hpre : (Prod.fst ⁻¹' B : Set (Ω₀ × Ξ)) = B ×ˢ Set.univ := by
    ext p
    simp
  rw [hpre]
  exact setIntegral_prod_norm_comp_sub_sq_le hC hC_meas hv₀_mem B

private lemma measurePreserving_restrict_prod_eval {ι Ξ : Type*}
    [MeasurableSpace Ξ] (μ : ι → Measure Ξ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {j : ι} (hj : j ∉ s) :
    MeasurePreserving (fun ω : ι → Ξ ↦ (s.restrict ω, ω j))
      (Measure.infinitePi μ) ((Measure.pi fun i : s ↦ μ i).prod (μ j)) := by
  classical
  have hdj : Disjoint s {j} := Finset.disjoint_singleton_right.mpr hj
  have h1 :
      MeasurePreserving (s ∪ {j}).restrict (Measure.infinitePi μ)
        (Measure.pi fun i : ↥(s ∪ {j}) ↦ μ i) := by
    refine ⟨(s ∪ {j}).measurable_restrict, ?_⟩
    exact Measure.infinitePi_map_restrict μ
  let e := MeasurableEquiv.piFinsetUnion (fun _ : ι ↦ Ξ) hdj
  have h2 :
      MeasurePreserving e.symm
        (Measure.pi fun i : ↥(s ∪ {j}) ↦ μ i)
        ((Measure.pi fun i : s ↦ μ i).prod (Measure.pi fun i : ({j} : Finset ι) ↦ μ i)) :=
    (measurePreserving_piFinsetUnion hdj μ).symm
  have hdef : (default : ({j} : Finset ι)).val = j :=
    Finset.mem_singleton.mp (default : ({j} : Finset ι)).property
  have huniq :
      MeasurePreserving (MeasurableEquiv.piUnique (fun _ : ({j} : Finset ι) ↦ Ξ))
        (Measure.pi fun i : ({j} : Finset ι) ↦ μ i) (μ j) := by
    have hmp := measurePreserving_piUnique (fun i : ({j} : Finset ι) ↦ μ i)
    rwa [hdef] at hmp
  have h3 :
      MeasurePreserving
        (Prod.map id (MeasurableEquiv.piUnique (fun _ : ({j} : Finset ι) ↦ Ξ)))
        ((Measure.pi fun i : s ↦ μ i).prod (Measure.pi fun i : ({j} : Finset ι) ↦ μ i))
        ((Measure.pi fun i : s ↦ μ i).prod (μ j)) :=
    (MeasurePreserving.id _).prod huniq
  have hcomp_eq :
      (Prod.map id (MeasurableEquiv.piUnique (fun _ : ({j} : Finset ι) ↦ Ξ))) ∘
        e.symm ∘ (s ∪ {j}).restrict =
        fun ω : ι → Ξ ↦ (s.restrict ω, ω j) := by
    ext ω : 1
    have he :
        e (s.restrict ω, fun _ : ({j} : Finset ι) ↦ ω j) = (s ∪ {j}).restrict ω := by
      ext ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with his | hij
      · exact Equiv.piFinsetUnion_left (fun _ : ι ↦ Ξ) hdj his hi
      · rw [Finset.mem_singleton] at hij
        subst hij
        exact Equiv.piFinsetUnion_right (fun _ : ι ↦ Ξ) hdj
          (Finset.mem_singleton_self i) hi
    have he_symm :
        e.symm ((s ∪ {j}).restrict ω) = (s.restrict ω, fun _ : ({j} : Finset ι) ↦ ω j) :=
      e.symm_apply_eq.mpr he.symm
    simp only [Function.comp_apply, Prod.map_apply, id_eq,
      MeasurableEquiv.piUnique_apply, he_symm]
  rw [← hcomp_eq]
  exact h3.comp (h2.comp h1)

private lemma setIntegral_preimage_restrict_prod_eval {ι Ξ : Type*}
    [MeasurableSpace Ξ] (μ : ι → Measure Ξ) [∀ i, IsProbabilityMeasure (μ i)]
    (s : Finset ι) {j : ι} (hj : j ∉ s) {B : Set (s → Ξ)} (hB : MeasurableSet B)
    {g : (s → Ξ) × Ξ → ℝ}
    (hg : AEStronglyMeasurable g ((Measure.pi fun i : s ↦ μ i).prod (μ j))) :
    ∫ ω in s.restrict ⁻¹' B, g (s.restrict ω, ω j) ∂(Measure.infinitePi μ) =
      ∫ p in B ×ˢ (Set.univ : Set Ξ), g p ∂((Measure.pi fun i : s ↦ μ i).prod (μ j)) := by
  have hpre :
      (s.restrict ⁻¹' B : Set (ι → Ξ)) =
        (fun ω : ι → Ξ ↦ (s.restrict ω, ω j)) ⁻¹' (B ×ˢ Set.univ) := by
    ext ω
    simp
  rw [← integral_indicator (hB.preimage s.measurable_restrict),
    ← integral_indicator (hB.prod MeasurableSet.univ), hpre]
  exact MeasurePreserving.integral_comp_aestronglyMeasurable
    (measurePreserving_restrict_prod_eval μ s hj) (hg.indicator (hB.prod MeasurableSet.univ))

/-- Infinite-product filtration conditional contractive compressor: on `(ι → Ξ)` equipped with
`Measure.infinitePi μ`, applying a jointly strongly measurable $\alpha$-contractive compressor $C$
at any coordinate $j \notin s$ yields a conditional $\alpha$-contractive compressor with respect
to `MeasureTheory.Filtration.piFinset s`. -/
theorem IsContractiveCompressor.isCondContractiveCompressor_infinitePi
    {ι Ξ H : Type*} [MeasurableSpace Ξ]
    {μ : ι → Measure Ξ} [∀ i, IsProbabilityMeasure (μ i)]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    {C : Ξ → H → H} {j : ι} {α : ℝ}
    (hC : IsContractiveCompressor C (μ j) α)
    (hC_meas : StronglyMeasurable (Function.uncurry C))
    (s : Finset ι) (hj : j ∉ s) :
    IsCondContractiveCompressor (MeasureTheory.Filtration.piFinset s)
      (Measure.infinitePi μ) (fun ω u ↦ C (ω j) u) α := by
  let P_inf : Measure (ι → Ξ) := Measure.infinitePi μ
  let P_s : Measure (s → Ξ) := Measure.pi (fun i : s ↦ μ i)
  have hΦ : MeasurePreserving (fun ω : ι → Ξ ↦ (s.restrict ω, ω j)) P_inf (P_s.prod (μ j)) :=
    measurePreserving_restrict_prod_eval μ s hj
  have hs_mp : MeasurePreserving s.restrict P_inf P_s := by
    refine ⟨s.measurable_restrict, ?_⟩
    exact Measure.infinitePi_map_restrict μ
  intro v hv_sm hv_mem
  have hv_sm_comap :
      StronglyMeasurable[MeasurableSpace.pi.comap (s.restrict (π := fun _ : ι ↦ Ξ))] v := hv_sm
  obtain ⟨v₀, hv₀_sm, rfl⟩ := hv_sm_comap.exists_eq_measurable_comp
  have hv₀_mem : MemLp v₀ 2 P_s :=
    memLp_of_comp_measurePreserving hs_mp hv₀_sm.aestronglyMeasurable hv_mem
  have hprod_mem := hC.memLp_prod_comp hC_meas hv₀_mem
  have hcomp_mem : MemLp (fun ω : ι → Ξ ↦ C (ω j) (v₀ (s.restrict ω))) 2 P_inf :=
    hprod_mem.comp_measurePreserving hΦ
  refine ⟨hcomp_mem, ?_⟩
  have h𝒢 : MeasureTheory.Filtration.piFinset (X := fun _ : ι ↦ Ξ) s ≤ MeasurableSpace.pi :=
    MeasureTheory.Filtration.le _ s
  have hsub_mem :
      MemLp (fun ω : ι → Ξ ↦ C (ω j) (v₀ (s.restrict ω)) - v₀ (s.restrict ω)) 2 P_inf :=
    hcomp_mem.sub hv_mem
  have hf_int :
      Integrable (fun ω : ι → Ξ ↦ ‖C (ω j) (v₀ (s.restrict ω)) - v₀ (s.restrict ω)‖ ^ 2) P_inf :=
    (memLp_two_iff_integrable_sq_norm hsub_mem.aestronglyMeasurable).mp hsub_mem
  have hg_sm :
      StronglyMeasurable[MeasureTheory.Filtration.piFinset s]
        (fun ω : ι → Ξ ↦ (1 - α) * ‖v₀ (s.restrict ω)‖ ^ 2) :=
    ((hv₀_sm.norm.pow 2).const_mul (1 - α)).comp_measurable
      (@comap_measurable (ι → Ξ) (s → Ξ) MeasurableSpace.pi (s.restrict (π := fun _ : ι ↦ Ξ)))
  have hg_int : Integrable (fun ω : ι → Ξ ↦ (1 - α) * ‖v₀ (s.restrict ω)‖ ^ 2) P_inf :=
    ((memLp_two_iff_integrable_sq_norm hv_mem.aestronglyMeasurable).mp hv_mem).const_mul (1 - α)
  refine condExp_ae_le_of_forall_setIntegral_le h𝒢 hf_int hg_sm hg_int fun A hA ↦ ?_
  obtain ⟨B, hB, rfl⟩ := hA
  have hprod_sub_mem := hC.memLp_prod_comp_sub hC_meas hv₀_mem
  have hprod_f_ae :
      AEStronglyMeasurable (fun p : (s → Ξ) × Ξ ↦ ‖C p.2 (v₀ p.1) - v₀ p.1‖ ^ 2)
        (P_s.prod (μ j)) :=
    hprod_sub_mem.aestronglyMeasurable.norm.pow 2
  have hprod_g_ae :
      AEStronglyMeasurable (fun p : (s → Ξ) × Ξ ↦ (1 - α) * ‖v₀ p.1‖ ^ 2)
        (P_s.prod (μ j)) :=
    (((hv₀_sm.norm.pow 2).const_mul (1 - α)).comp_measurable
      measurable_fst).aestronglyMeasurable
  change ∫ ω in s.restrict ⁻¹' B,
      ‖C (ω j) (v₀ (s.restrict ω)) - v₀ (s.restrict ω)‖ ^ 2 ∂P_inf ≤
    ∫ ω in s.restrict ⁻¹' B, (1 - α) * ‖v₀ (s.restrict ω)‖ ^ 2 ∂P_inf
  rw [setIntegral_preimage_restrict_prod_eval μ s hj hB hprod_f_ae,
    setIntegral_preimage_restrict_prod_eval μ s hj hB hprod_g_ae]
  exact setIntegral_prod_norm_comp_sub_sq_le hC hC_meas hv₀_mem B

end ConditionalConstructions

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Unscaled Bernoulli coordinate sparsifier on `Bool`: returns $u$ when `b = true` and $0$ when
`b = false`. -/
def bernoulliSparsifier {H : Type*} [Zero H] (b : Bool) (u : H) : H :=
  if b then u else 0

/-- Definitional unfolding of `Optimization.bernoulliSparsifier`. -/
theorem bernoulliSparsifier_def {H : Type*} [Zero H] (b : Bool) (u : H) :
    bernoulliSparsifier b u = if b then u else 0 :=
  rfl

/-- Evaluating `Optimization.bernoulliSparsifier` at `true` returns $u$. -/
@[simp, grind =]
theorem bernoulliSparsifier_true {H : Type*} [Zero H] (u : H) :
    bernoulliSparsifier true u = u :=
  rfl

/-- Evaluating `Optimization.bernoulliSparsifier` at `false` returns $0$. -/
@[simp, grind =]
theorem bernoulliSparsifier_false {H : Type*} [Zero H] (u : H) :
    bernoulliSparsifier false u = 0 :=
  rfl

/-- For every fixed vector $u$, `fun b ↦ bernoulliSparsifier b u` is strongly measurable on
`Bool`. -/
theorem stronglyMeasurable_bernoulliSparsifier {H : Type*} [NormedAddCommGroup H] (u : H) :
    StronglyMeasurable (fun b : Bool ↦ bernoulliSparsifier b u) :=
  StronglyMeasurable.of_discrete

/-- On a second-countable Borel normed space, the uncurried Bernoulli sparsifier `Bool × H → H`
is strongly measurable. -/
theorem stronglyMeasurable_uncurry_bernoulliSparsifier {H : Type*} [NormedAddCommGroup H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] :
    StronglyMeasurable (Function.uncurry (bernoulliSparsifier (H := H))) := by
  have hs : MeasurableSet {p : Bool × H | p.1 = true} :=
    (measurableSet_singleton true).preimage measurable_fst
  exact StronglyMeasurable.ite hs continuous_snd.stronglyMeasurable stronglyMeasurable_const

/-- Exact expected squared compression error of `Optimization.bernoulliSparsifier` under
`Optimization.fairCoinMeasure`: $\int \|C(b, u) - u\|^2\,d\mu(b) = \frac{1}{2}\|u\|^2$. -/
theorem integral_norm_bernoulliSparsifier_sub_sq {H : Type*} [NormedAddCommGroup H]
    (u : H) :
    ∫ b, ‖bernoulliSparsifier b u - u‖ ^ 2 ∂fairCoinMeasure = (2⁻¹ : ℝ) * ‖u‖ ^ 2 := by
  rw [integral_fairCoinMeasure]
  simp only [bernoulliSparsifier_true, bernoulliSparsifier_false, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, norm_neg, smul_eq_mul]
  ring

/-- `Optimization.bernoulliSparsifier` is a stochastic $(1 / 2)$-contractive compressor under
`Optimization.fairCoinMeasure` on any real normed space. -/
theorem isContractiveCompressor_bernoulliSparsifier {H : Type*} [NormedAddCommGroup H] :
    IsContractiveCompressor (bernoulliSparsifier (H := H)) fairCoinMeasure (2⁻¹ : ℝ) := by
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · refine MemLp.of_bound (stronglyMeasurable_bernoulliSparsifier u).aestronglyMeasurable
      ‖u‖ (ae_of_all _ fun b ↦ ?_)
    cases b <;> simp [norm_nonneg]
  · rw [integral_norm_bernoulliSparsifier_sub_sq]
    linarith

/-- Nontrivial positive witness for contractive compression: on $H = \mathbb{R}^2$ with Euclidean
norm and the unscaled fair-coin sparsifier `Optimization.bernoulliSparsifier` under
`Optimization.fairCoinMeasure`, $C$ is a jointly strongly measurable $(1 / 2)$-contractive
compressor attaining exact error $(1 - 1 / 2)\|u\|^2$ on a nonzero vector while failing
unbiasedness for every $\omega \in \mathbb{R}$. -/
theorem exists_nontrivial_contractiveCompressor_witness :
    ∃ (Ξ H : Type) (_ : MeasurableSpace Ξ) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : CompleteSpace H) (μ : Measure Ξ) (C : Ξ → H → H) (u : H),
      Nontrivial Ξ ∧ Nontrivial H ∧ IsProbabilityMeasure μ ∧ u ≠ 0 ∧
        IsContractiveCompressor C μ (2⁻¹ : ℝ) ∧
        StronglyMeasurable (Function.uncurry C) ∧
        (∫ ξ, ‖C ξ u - u‖ ^ 2 ∂μ = (1 - (2⁻¹ : ℝ)) * ‖u‖ ^ 2) ∧
        (∀ ω : ℝ, ¬ IsUnbiasedCompressor C μ ω) := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm0 : ‖u‖ = 0 := by rw [h0, norm_zero]
    linarith [hu_norm, hnorm0]
  have hC :
      IsContractiveCompressor (bernoulliSparsifier (H := EuclideanSpace ℝ (Fin 2)))
        fairCoinMeasure (2⁻¹ : ℝ) :=
    isContractiveCompressor_bernoulliSparsifier
  have hC_meas :
      StronglyMeasurable
        (Function.uncurry (bernoulliSparsifier (H := EuclideanSpace ℝ (Fin 2)))) :=
    stronglyMeasurable_uncurry_bernoulliSparsifier
  have herr :
      ∫ b, ‖bernoulliSparsifier b u - u‖ ^ 2 ∂fairCoinMeasure = (1 - (2⁻¹ : ℝ)) * ‖u‖ ^ 2 := by
    rw [integral_norm_bernoulliSparsifier_sub_sq]
    ring
  have hnot_unb :
      ∀ ω : ℝ, ¬ IsUnbiasedCompressor (bernoulliSparsifier (H := EuclideanSpace ℝ (Fin 2)))
        fairCoinMeasure ω := by
    intro ω hUnb
    have hint := hUnb.integral_eq u
    rw [integral_fairCoinMeasure] at hint
    simp only [bernoulliSparsifier_true, bernoulliSparsifier_false, smul_zero, add_zero] at hint
    have hzero : (-(2⁻¹ : ℝ)) • u = 0 := by
      calc
        (-(2⁻¹ : ℝ)) • u = (2⁻¹ : ℝ) • u - u := by module
        _ = u - u := by rw [hint]
        _ = 0 := sub_self u
    rcases smul_eq_zero.mp hzero with hcoeff | hvec
    · norm_num at hcoeff
    · exact hu_ne hvec
  exact ⟨Bool, EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fairCoinMeasure, bernoulliSparsifier, u, inferInstance,
    inferInstance, inferInstance, hu_ne, hC, hC_meas, herr, hnot_unb⟩

/-- Sharpness of $\alpha = 1 / 2$ for the unscaled fair-coin sparsifier: on any nontrivial real
normed space, `Optimization.bernoulliSparsifier` fails `Optimization.IsContractiveCompressor`
under `Optimization.fairCoinMeasure` for every $\alpha > 1 / 2$. -/
theorem not_isContractiveCompressor_of_gt {H : Type*} [NormedAddCommGroup H]
    [Nontrivial H] {α : ℝ} (hα : (2⁻¹ : ℝ) < α) :
    ¬ IsContractiveCompressor (bernoulliSparsifier (H := H)) fairCoinMeasure α := by
  intro hC
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hle := hC.integral_norm_sub_sq_le u
  rw [integral_norm_bernoulliSparsifier_sub_sq] at hle
  have hlt : (1 - α) * ‖u‖ ^ 2 < (2⁻¹ : ℝ) * ‖u‖ ^ 2 :=
    mul_lt_mul_of_pos_right (by linarith) hnorm_pos
  linarith

/-- No stochastic contractive compressor exists on a nontrivial normed space for $\alpha > 1$. -/
theorem not_isContractiveCompressor_of_one_lt {Ξ H : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [Nontrivial H] (C : Ξ → H → H) (μ : Measure Ξ) {α : ℝ}
    (hα : 1 < α) :
    ¬ IsContractiveCompressor C μ α :=
  fun hC ↦ not_le_of_gt hα hC.le_one

/-- No deterministic contractive compressor exists on a nontrivial normed space for $\alpha > 1$. -/
theorem not_isDetContractiveCompressor_of_one_lt {H : Type*} [NormedAddCommGroup H]
    [Nontrivial H] (C : H → H) {α : ℝ} (hα : 1 < α) :
    ¬ IsDetContractiveCompressor C α :=
  fun hC ↦ not_le_of_gt hα hC.le_one

/-- Nontrivial infinite-product conditional contractive compressor witness: on $\mathbb{N} \to
\mathrm{Bool}$ equipped with the infinite product of fair-coin measures and the finite-coordinate
filtration `MeasureTheory.Filtration.piFinset (Finset.range k)`, applying
`Optimization.bernoulliSparsifier` at coordinate $k$ on `EuclideanSpace ℝ (Fin 2)` yields a
conditional $(1 / 2)$-contractive compressor. -/
theorem exists_nontrivial_condContractiveCompressor_witness (k : ℕ) :
    IsCondContractiveCompressor
      (MeasureTheory.Filtration.piFinset (X := fun _ : ℕ ↦ Bool) (Finset.range k))
      (Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure))
      (fun (ω : ℕ → Bool) (u : EuclideanSpace ℝ (Fin 2)) ↦ bernoulliSparsifier (ω k) u)
      (2⁻¹ : ℝ) :=
  IsContractiveCompressor.isCondContractiveCompressor_infinitePi
    (μ := fun _ : ℕ ↦ fairCoinMeasure)
    isContractiveCompressor_bernoulliSparsifier
    stronglyMeasurable_uncurry_bernoulliSparsifier (Finset.range k) Finset.notMem_range_self

end Witnesses

end Optimization
