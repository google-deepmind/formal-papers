module

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.StochasticApproximation.AsynchronousContraction
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Asynchronous Contraction Stochastic Approximation

This module develops scalar random-step Robbins–Monro convergence without initial integrability
hypotheses, one-sided asynchronous `ℓ^∞` pseudo-contractions, and coordinate-filtration
almost-sure convergence for asynchronous stochastic approximation:

1. **Deterministic unit-interval product damping and affine recursions**
   (`ProbabilityTheory.tendsto_prod_range_one_sub_zero`,
   `ProbabilityTheory.tendsto_of_affine_damped_recursion`,
   `ProbabilityTheory.tendsto_of_perturbed_affine_damped_recursion`): decay to `0` of
   `∏ k ∈ Finset.range n, (1 - θ k)` for `θ k ∈ [0, 1]` with `¬ Summable θ`, and
   convergence to `c` of affine and perturbed affine damped recursions
   `y (k + 1) = (1 - θ k) * y k + θ k * e k` when `e k → c`.
2. **Scalar random-step Robbins–Monro convergence without `L^2` initial condition**
   (`ProbabilityTheory.ae_tendsto_of_perturbed_random_robbinsMonro_on_event`,
   `ProbabilityTheory.ae_tendsto_zero_of_random_robbinsMonro_on_event`,
   `ProbabilityTheory.ae_tendsto_zero_of_random_robbinsMonro`,
   `ProbabilityTheory.ae_tendsto_of_perturbed_random_robbinsMonro`,
   `ProbabilityTheory.ae_tendsto_zero_of_pointwise_random_robbinsMonro`,
   `ProbabilityTheory.stronglyAdapted_and_ae_tendsto_zero_of_random_robbinsMonro`,
   `ProbabilityTheory.ae_tendsto_of_pointwise_perturbed_random_robbinsMonro`):
   almost-everywhere convergence of
   `Z (k + 1) = (1 - θ k) * Z k + θ k * (e k + ζ (k + 1))` under adapted random step sizes
   `θ k ∈ [0, 1]` and conditionally centered `L^2` noise `ζ (k + 1)` with uniformly bounded
   conditional second moments, requiring neither `L^2` nor `L^1` integrability on `Z 0`.
3. **One-sided asynchronous pseudo-contractions and iterate sequences**
   (`ProbabilityTheory.IsOneSidedAsyncContraction`,
   `ProbabilityTheory.isOneSidedAsyncContraction_iff`,
   `ProbabilityTheory.IsOneSidedAsyncContraction.apply_zero_self`,
   `ProbabilityTheory.IsOneSidedAsyncContraction.mono`,
   `ProbabilityTheory.asyncContractionIter`): operators
   `ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)` on a finite index type `Y` satisfying
   coordinatewise dominance `ℳ η f y ≤ fStar y` and the asymmetric `ℓ^∞`
   pseudo-contraction bound
   `‖fStar - ℳ η f‖ ≤ ρ * ‖fStar - f‖ + β * ‖(f - fStar)⁺‖ + β * ‖η‖`
   with `0 ≤ ρ < 1` and `0 ≤ β` (allowing arbitrarily large `β ≥ 0`, including
   `ρ + β ≥ 1` and `ρ = 0`).
4. **Deterministic pathwise core and coordinate-filtration asynchronous convergence**
   (`ProbabilityTheory.tendsto_of_isOneSidedAsyncContraction_pathwise`,
   `ProbabilityTheory.tendsto_coord_of_isOneSidedAsyncContraction_pathwise`,
   `ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction`,
   `ProbabilityTheory.ae_tendsto_coord_of_isOneSidedAsyncContraction`,
   `ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction_crossFiltration`,
   `ProbabilityTheory.stronglyMeasurable_of_crossFiltration_recursion`): deterministic six-step
   damping envelope proof and its stochastic synthesis across coordinate-indexed filtrations
   `ℐ : Y → Filtration ℕ m0` as well as cross-coordinate `σ`-algebra families
   `ℐ : ℕ → Y → MeasurableSpace Ω` satisfying `ℐ k y ≤ ℐ (k + 1) y'`, without
   requiring measurability of `ℳ` or integrability of the initial iterate.
5. **Non-vacuity and sharpness witnesses on `Bool`**
   (`ProbabilityTheory.exists_isOneSidedAsyncContraction_ae_tendsto_bool`,
   `ProbabilityTheory.exists_not_isOneSidedAsyncContraction_rho_one_not_tendsto`,
   `ProbabilityTheory.exists_summable_step_random_robbinsMonro_not_tendsto_zero`,
   `ProbabilityTheory.exists_isOneSidedAsyncContraction_and_not_isOneSidedAsyncContraction`).

## Main declarations

* `ProbabilityTheory.tendsto_prod_range_one_sub_zero`,
  `ProbabilityTheory.tendsto_of_affine_damped_recursion`,
  `ProbabilityTheory.tendsto_of_perturbed_affine_damped_recursion`: deterministic unit-interval
  product damping and affine recursion convergence.
* `ProbabilityTheory.ae_tendsto_of_perturbed_random_robbinsMonro_on_event`,
  `ProbabilityTheory.ae_tendsto_zero_of_random_robbinsMonro_on_event`,
  `ProbabilityTheory.ae_tendsto_zero_of_random_robbinsMonro`,
  `ProbabilityTheory.ae_tendsto_of_perturbed_random_robbinsMonro`,
  `ProbabilityTheory.ae_tendsto_zero_of_pointwise_random_robbinsMonro`,
  `ProbabilityTheory.stronglyAdapted_and_ae_tendsto_zero_of_random_robbinsMonro`,
  `ProbabilityTheory.ae_tendsto_of_pointwise_perturbed_random_robbinsMonro`: scalar random-step
  Robbins–Monro convergence without initial integrability assumptions.
* `ProbabilityTheory.IsOneSidedAsyncContraction`,
  `ProbabilityTheory.isOneSidedAsyncContraction_iff`,
  `ProbabilityTheory.IsOneSidedAsyncContraction.one_sub_ρ_pos`,
  `ProbabilityTheory.IsOneSidedAsyncContraction.sub_apply_nonneg`,
  `ProbabilityTheory.IsOneSidedAsyncContraction.sub_apply_le`,
  `ProbabilityTheory.IsOneSidedAsyncContraction.apply_zero_self`,
  `ProbabilityTheory.IsOneSidedAsyncContraction.mono`: one-sided asynchronous pseudo-contraction
  predicate and API.
* `ProbabilityTheory.asyncContractionIter`,
  `ProbabilityTheory.asyncContractionIter_def`,
  `ProbabilityTheory.asyncContractionIter_zero`,
  `ProbabilityTheory.asyncContractionIter_succ`,
  `ProbabilityTheory.asyncContractionIter_succ_apply`: asynchronous contraction iterate sequence.
* `ProbabilityTheory.tendsto_of_isOneSidedAsyncContraction_pathwise`,
  `ProbabilityTheory.tendsto_coord_of_isOneSidedAsyncContraction_pathwise`,
  `ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction`,
  `ProbabilityTheory.ae_tendsto_coord_of_isOneSidedAsyncContraction`,
  `ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction_crossFiltration`,
  `ProbabilityTheory.stronglyMeasurable_of_crossFiltration_recursion`: pathwise and
  coordinate-filtration asynchronous stochastic approximation convergence theorems.
* `ProbabilityTheory.exists_isOneSidedAsyncContraction_ae_tendsto_bool`,
  `ProbabilityTheory.exists_not_isOneSidedAsyncContraction_rho_one_not_tendsto`,
  `ProbabilityTheory.exists_summable_step_random_robbinsMonro_not_tendsto_zero`,
  `ProbabilityTheory.exists_isOneSidedAsyncContraction_and_not_isOneSidedAsyncContraction`:
  positive and negative witnesses on `Bool`.

## References

* Sylvain Delattre, Nicolas Fournier, *Markov Decision Processes: On the Convergence of the
  Monte-Carlo First-Visit Algorithm*, arXiv:2501.08800 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Deterministic unit-interval product damping and affine recursions -/

section DeterministicDamping

/-- If `θ : ℕ → ℝ` takes values in `[0, 1]` and is not summable, then the cumulative damping
product `∏ k ∈ Finset.range n, (1 - θ k)` converges to `0` as `n → ∞`. -/
theorem tendsto_prod_range_one_sub_zero {θ : ℕ → ℝ}
    (hθ : ∀ k, θ k ∈ Set.Icc 0 1) (hns : ¬ Summable θ) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - θ k)) atTop (𝓝 0) := by
  have h := tendsto_prod_one_sub_mul_zero (fun k ↦ (hθ k).1) hns one_pos (m := 0)
    (fun k _ ↦ by simpa only [one_mul] using (hθ k).2)
  simpa only [Nat.Ico_zero_eq_range, one_mul] using h

/-- If `θ : ℕ → ℝ` takes values in `[0, 1]` and is not summable, then any sequence
`y : ℕ → ℝ` satisfying the affine damped recursion `y (k + 1) = (1 - θ k) * y k + c * θ k`
converges to `c` as `k → ∞`. -/
theorem tendsto_of_affine_damped_recursion {y θ : ℕ → ℝ} {c : ℝ}
    (hθ : ∀ k, θ k ∈ Set.Icc 0 1) (hns : ¬ Summable θ)
    (hrec : ∀ k, y (k + 1) = (1 - θ k) * y k + c * θ k) :
    Tendsto y atTop (𝓝 c) := by
  have hprod : ∀ n, y n - c = (y 0 - c) * ∏ k ∈ Finset.range n, (1 - θ k) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [hrec k, Finset.prod_range_succ]
      calc (1 - θ k) * y k + c * θ k - c
          = (1 - θ k) * (y k - c) := by ring
        _ = (1 - θ k) * ((y 0 - c) * ∏ i ∈ Finset.range k, (1 - θ i)) := by rw [ih]
        _ = (y 0 - c) * ((∏ i ∈ Finset.range k, (1 - θ i)) * (1 - θ k)) := by ring
  have hsub : Tendsto (fun n ↦ y n - c) atTop (𝓝 0) := by
    have hmul := (tendsto_prod_range_one_sub_zero hθ hns).const_mul (y 0 - c)
    rw [mul_zero] at hmul
    exact hmul.congr fun n ↦ (hprod n).symm
  simpa only [add_zero, add_sub_cancel] using tendsto_const_nhds (x := c) |>.add hsub

/-- If `θ : ℕ → ℝ` takes values in `[0, 1]` and is not summable, and `e : ℕ → ℝ`
converges to `c`, then any sequence `y : ℕ → ℝ` satisfying
`y (k + 1) = (1 - θ k) * y k + θ k * e k` converges to `c` as `k → ∞`. -/
theorem tendsto_of_perturbed_affine_damped_recursion {y θ e : ℕ → ℝ} {c : ℝ}
    (hθ : ∀ k, θ k ∈ Set.Icc 0 1) (hns : ¬ Summable θ)
    (he : Tendsto e atTop (𝓝 c))
    (hrec : ∀ k, y (k + 1) = (1 - θ k) * y k + θ k * e k) :
    Tendsto y atTop (𝓝 c) := by
  let u : ℕ → ℝ := fun k ↦ |y k - c|
  let β : ℕ → ℝ := fun k ↦ |e k - c|
  have hβ : Tendsto β atTop (𝓝 0) := by
    simpa only [β, sub_self, abs_zero] using (he.sub_const c).abs
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    refine tendsto_zero_of_contraction_perturbation (fun k ↦ abs_nonneg _)
      (fun k ↦ (hθ k).1) (fun _ ↦ le_rfl) hns (Eventually.of_forall fun k ↦ (hθ k).2)
      hβ summable_zero (Eventually.of_forall fun k ↦ ?_)
    have hdiff : y (k + 1) - c = (1 - θ k) * (y k - c) + θ k * (e k - c) := by
      rw [hrec k]; ring
    have h1θ : 0 ≤ 1 - θ k := sub_nonneg.mpr (hθ k).2
    calc u (k + 1) = |(1 - θ k) * (y k - c) + θ k * (e k - c)| := by dsimp [u]; rw [hdiff]
      _ ≤ |(1 - θ k) * (y k - c)| + |θ k * (e k - c)| := abs_add_le _ _
      _ = (1 - θ k) * u k + θ k * β k + 0 := by
          dsimp [u, β]
          rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg (hθ k).1, add_zero]
  have hsub : Tendsto (fun k ↦ y k - c) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hu_zero
  simpa only [add_zero, add_sub_cancel] using tendsto_const_nhds (x := c) |>.add hsub

end DeterministicDamping

/-! ### Scalar random-step Robbins–Monro convergence without `L^2` initial condition -/

section RandomStepRobbinsMonroHelpers

private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc 0 1 :=
  ⟨le_max_left 0 (min 1 t), max_le zero_le_one (min_le_left 1 t)⟩

private lemma clampUnit_eq_of_mem {t : ℝ} (ht : t ∈ Set.Icc 0 1) : clampUnit t = t := by
  rw [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private def zeroInitNoiseIter {Ω : Type*} (θ' ζ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => 0
  | k + 1 => fun ω ↦ (1 - θ' k ω) * zeroInitNoiseIter θ' ζ k ω + θ' k ω * ζ (k + 1) ω

end RandomStepRobbinsMonroHelpers

section RandomStepRobbinsMonro

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Perturbed scalar random-step Robbins–Monro convergence (eventwise form)** without any
integrability or measurability assumption on the initial condition `Z 0` or drift perturbation `e`:
if `θ` is strongly adapted with `θ k ω ∈ [0, 1]` a.e., `ζ (k + 1) ∈ L^2(μ)` is strongly
`𝒢 (k + 1)`-measurable with `μ[ζ (k + 1) | 𝒢 k] = 0` a.e. and
`μ[ζ (k + 1)^2 | 𝒢 k] ≤ C` a.e., and
`Z (k + 1) = (1 - θ k) * Z k + θ k * e k + θ k * ζ (k + 1)` a.e., then for `μ`-almost every
`ω` with `¬ Summable (θ · ω)`, `Summable ((θ · ω)^2)`, and `e k ω → c ω`, we have
`Z k ω → c ω`. -/
theorem ae_tendsto_of_perturbed_random_robbinsMonro_on_event
    {𝒢 : Filtration ℕ m0} {Z θ ζ e : ℕ → Ω → ℝ} {c : Ω → ℝ}
    (hθ_adp : StronglyAdapted 𝒢 θ) (hθ_mem : ∀ k, ∀ᵐ ω ∂μ, θ k ω ∈ Set.Icc 0 1)
    (hζ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ζ (k + 1)))
    (hζ_L2 : ∀ k, MemLp (ζ (k + 1)) 2 μ)
    (hζ_zero : ∀ k, μ[ζ (k + 1) | 𝒢 k] =ᵐ[μ] 0)
    (hζ_sq : ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ζ (k + 1) ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ C)
    (hZ_rec : ∀ k, Z (k + 1) =ᵐ[μ]
      fun ω ↦ (1 - θ k ω) * Z k ω + θ k ω * e k ω + θ k ω * ζ (k + 1) ω) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ θ k ω) → Summable (fun k ↦ (θ k ω) ^ 2) →
      Tendsto (fun k ↦ e k ω) atTop (𝓝 (c ω)) →
      Tendsto (fun k ↦ Z k ω) atTop (𝓝 (c ω)) := by
  obtain ⟨C, hC⟩ := hζ_sq
  let θ' : ℕ → Ω → ℝ := fun k ω ↦ clampUnit (θ k ω)
  have hθ'_adp : StronglyAdapted 𝒢 θ' :=
    fun k ↦ continuous_clampUnit.comp_stronglyMeasurable (hθ_adp k)
  have hθ'_mem : ∀ k ω, θ' k ω ∈ Set.Icc 0 1 := fun k ω ↦ clampUnit_mem_Icc (θ k ω)
  have hθ'_eq : ∀ k, θ' k =ᵐ[μ] θ k := fun k ↦ by
    filter_upwards [hθ_mem k] with ω hω using clampUnit_eq_of_mem hω
  let Y : ℕ → Ω → ℝ := fun k ω ↦
    Nat.recOn k (Z 0 ω) fun m ym ↦ (1 - θ' m ω) * ym + θ' m ω * e m ω
  have hY_succ : ∀ k ω,
      Y (k + 1) ω = (1 - θ' k ω) * Y k ω + θ' k ω * e k ω := fun _ _ ↦ rfl
  have hZ_decomp : ∀ k,
      Z k =ᵐ[μ] fun ω ↦ Y k ω + zeroInitNoiseIter θ' ζ k ω := fun k ↦ by
    induction k with
    | zero => exact ae_of_all _ fun _ ↦ by simp [Y, zeroInitNoiseIter]
    | succ k ih =>
      filter_upwards [hZ_rec k, ih, hθ'_eq k] with ω hZk h_ih hθk
      rw [hZk, h_ih, ← hθk, hY_succ]
      change _ = _ +
        ((1 - θ' k ω) * zeroInitNoiseIter θ' ζ k ω + θ' k ω * ζ (k + 1) ω)
      ring
  have hacc := ae_tendsto_zero_noise_accumulator_on_event (ℱ := 𝒢) (μ := μ)
    (W := zeroInitNoiseIter θ' ζ) (C := max C 0) (le_max_right C 0) hθ'_adp
    (fun k ↦ ae_of_all _ (hθ'_mem k)) hζ_meas hζ_L2 hζ_zero
    (fun k ↦ (hC k).mono fun _ h ↦ h.trans (le_max_left C 0))
    stronglyMeasurable_zero MemLp.zero (fun _ ↦ EventuallyEq.rfl)
  filter_upwards [hacc, ae_all_iff.mpr hθ'_eq, ae_all_iff.mpr hZ_decomp]
    with ω hMω hθω hZω hns hsq he
  have hθ'_ns : ¬ Summable (fun k ↦ θ' k ω) := by simpa only [hθω] using hns
  have hθ'_sq : Summable (fun k ↦ (θ' k ω) ^ 2) := by simpa only [hθω] using hsq
  have hY_lim := tendsto_of_perturbed_affine_damped_recursion (y := fun k ↦ Y k ω)
    (fun k ↦ hθ'_mem k ω) hθ'_ns he (fun k ↦ hY_succ k ω)
  have hsum : Tendsto (fun k ↦ Y k ω + zeroInitNoiseIter θ' ζ k ω) atTop (𝓝 (c ω)) := by
    simpa only [add_zero] using hY_lim.add (hMω hθ'_ns hθ'_sq)
  exact hsum.congr fun k ↦ (hZω k).symm

/-- **Scalar random-step Robbins–Monro convergence (eventwise form)** without `L^2` or `L^1`
integrability on `Z 0`: on the event where `¬ Summable (θ · ω)` and `Summable ((θ · ω)^2)`,
the iterate `Z (k + 1) = (1 - θ k) * Z k + θ k * ζ (k + 1)` converges `μ`-a.e. to `0`. -/
theorem ae_tendsto_zero_of_random_robbinsMonro_on_event
    {𝒢 : Filtration ℕ m0} {Z θ ζ : ℕ → Ω → ℝ}
    (hθ_adp : StronglyAdapted 𝒢 θ) (hθ_mem : ∀ k, ∀ᵐ ω ∂μ, θ k ω ∈ Set.Icc 0 1)
    (hζ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ζ (k + 1)))
    (hζ_L2 : ∀ k, MemLp (ζ (k + 1)) 2 μ)
    (hζ_zero : ∀ k, μ[ζ (k + 1) | 𝒢 k] =ᵐ[μ] 0)
    (hζ_sq : ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ζ (k + 1) ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ C)
    (hZ_rec : ∀ k,
      Z (k + 1) =ᵐ[μ] fun ω ↦ (1 - θ k ω) * Z k ω + θ k ω * ζ (k + 1) ω) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ θ k ω) → Summable (fun k ↦ (θ k ω) ^ 2) →
      Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_of_perturbed_random_robbinsMonro_on_event (e := 0) (c := fun _ ↦ 0)
    hθ_adp hθ_mem hζ_meas hζ_L2 hζ_zero hζ_sq
    (fun k ↦ (hZ_rec k).trans (ae_of_all _ fun _ ↦ by simp))] with ω hω hns hsq
  exact hω hns hsq tendsto_const_nhds

/-- **Scalar random-step Robbins–Monro convergence theorem** without `L^2` or `L^1`
integrability on `Z 0`: if `θ` is strongly adapted with `θ k ω ∈ [0, 1]` a.e.,
`¬ Summable (θ · ω)` a.e., `Summable ((θ · ω)^2)` a.e., `ζ (k + 1) ∈ L^2(μ)` is strongly
`𝒢 (k + 1)`-measurable with `μ[ζ (k + 1) | 𝒢 k] = 0` a.e. and
`μ[ζ (k + 1)^2 | 𝒢 k] ≤ C` a.e., and `Z (k + 1) = (1 - θ k) * Z k + θ k * ζ (k + 1)`
a.e., then `Z k ω → 0` for `μ`-almost every `ω`. -/
theorem ae_tendsto_zero_of_random_robbinsMonro
    {𝒢 : Filtration ℕ m0} {Z θ ζ : ℕ → Ω → ℝ}
    (hθ_adp : StronglyAdapted 𝒢 θ) (hθ_mem : ∀ k, ∀ᵐ ω ∂μ, θ k ω ∈ Set.Icc 0 1)
    (hθ_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ θ k ω))
    (hθ_sq : ∀ᵐ ω ∂μ, Summable (fun k ↦ (θ k ω) ^ 2))
    (hζ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ζ (k + 1)))
    (hζ_L2 : ∀ k, MemLp (ζ (k + 1)) 2 μ)
    (hζ_zero : ∀ k, μ[ζ (k + 1) | 𝒢 k] =ᵐ[μ] 0)
    (hζ_sq : ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ζ (k + 1) ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ C)
    (hZ_rec : ∀ k,
      Z (k + 1) =ᵐ[μ] fun ω ↦ (1 - θ k ω) * Z k ω + θ k ω * ζ (k + 1) ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_zero_of_random_robbinsMonro_on_event hθ_adp hθ_mem hζ_meas hζ_L2
      hζ_zero hζ_sq hZ_rec, hθ_ns, hθ_sq] with ω hω hns hsq using hω hns hsq

/-- **Perturbed scalar random-step Robbins–Monro convergence theorem** without `L^2` or `L^1`
integrability on `Z 0`: if `e k ω → c` a.e. and
`Z (k + 1) = (1 - θ k) * Z k + θ k * e k + θ k * ζ (k + 1)` a.e. under the random-step
Robbins–Monro conditions, then `Z k ω → c` for `μ`-almost every `ω`. -/
theorem ae_tendsto_of_perturbed_random_robbinsMonro
    {𝒢 : Filtration ℕ m0} {Z θ ζ e : ℕ → Ω → ℝ} {c : ℝ}
    (hθ_adp : StronglyAdapted 𝒢 θ) (hθ_mem : ∀ k, ∀ᵐ ω ∂μ, θ k ω ∈ Set.Icc 0 1)
    (hθ_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ θ k ω))
    (hθ_sq : ∀ᵐ ω ∂μ, Summable (fun k ↦ (θ k ω) ^ 2))
    (hζ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ζ (k + 1)))
    (hζ_L2 : ∀ k, MemLp (ζ (k + 1)) 2 μ)
    (hζ_zero : ∀ k, μ[ζ (k + 1) | 𝒢 k] =ᵐ[μ] 0)
    (hζ_sq : ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ζ (k + 1) ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ C)
    (he : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ e k ω) atTop (𝓝 c))
    (hZ_rec : ∀ k, Z (k + 1) =ᵐ[μ]
      fun ω ↦ (1 - θ k ω) * Z k ω + θ k ω * e k ω + θ k ω * ζ (k + 1) ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω) atTop (𝓝 c) := by
  filter_upwards [ae_tendsto_of_perturbed_random_robbinsMonro_on_event (c := fun _ ↦ c)
      hθ_adp hθ_mem hζ_meas hζ_L2 hζ_zero hζ_sq hZ_rec,
      hθ_ns, hθ_sq, he] with ω hω hns hsq heω
    using hω hns hsq heω

/-- Pointwise-recursion corollary for scalar random-step Robbins–Monro convergence without `L^2`
initial condition. -/
theorem ae_tendsto_zero_of_pointwise_random_robbinsMonro
    {𝒢 : Filtration ℕ m0} {Z θ ζ : ℕ → Ω → ℝ}
    (hθ_adp : StronglyAdapted 𝒢 θ) (hθ_mem : ∀ k ω, θ k ω ∈ Set.Icc 0 1)
    (hθ_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ θ k ω))
    (hθ_sq : ∀ᵐ ω ∂μ, Summable (fun k ↦ (θ k ω) ^ 2))
    (hζ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ζ (k + 1)))
    (hζ_L2 : ∀ k, MemLp (ζ (k + 1)) 2 μ)
    (hζ_zero : ∀ k, μ[ζ (k + 1) | 𝒢 k] =ᵐ[μ] 0)
    (hζ_sq : ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ζ (k + 1) ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ C)
    (hZ_rec : ∀ k ω, Z (k + 1) ω = (1 - θ k ω) * Z k ω + θ k ω * ζ (k + 1) ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) :=
  ae_tendsto_zero_of_random_robbinsMonro hθ_adp (fun k ↦ ae_of_all _ (hθ_mem k))
    hθ_ns hθ_sq hζ_meas hζ_L2 hζ_zero hζ_sq (fun k ↦ ae_of_all _ (hZ_rec k))

/-- Under `StronglyMeasurable[𝒢 0] (Z 0)` and pointwise recursion
`Z (k + 1) ω = (1 - θ k ω) * Z k ω + θ k ω * ζ (k + 1) ω` (with no `L^1` or `L^2`
integrability hypothesis on `Z 0`), `Z` is strongly adapted to `𝒢` and converges `μ`-almost
everywhere to `0`. -/
theorem stronglyAdapted_and_ae_tendsto_zero_of_random_robbinsMonro
    {𝒢 : Filtration ℕ m0} {Z θ ζ : ℕ → Ω → ℝ}
    (hZ0 : StronglyMeasurable[𝒢 0] (Z 0))
    (hθ_adp : StronglyAdapted 𝒢 θ) (hθ_mem : ∀ k ω, θ k ω ∈ Set.Icc 0 1)
    (hθ_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ θ k ω))
    (hθ_sq : ∀ᵐ ω ∂μ, Summable (fun k ↦ (θ k ω) ^ 2))
    (hζ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ζ (k + 1)))
    (hζ_L2 : ∀ k, MemLp (ζ (k + 1)) 2 μ)
    (hζ_zero : ∀ k, μ[ζ (k + 1) | 𝒢 k] =ᵐ[μ] 0)
    (hζ_sq : ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ζ (k + 1) ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ C)
    (hZ_rec : ∀ k ω, Z (k + 1) ω = (1 - θ k ω) * Z k ω + θ k ω * ζ (k + 1) ω) :
    StronglyAdapted 𝒢 Z ∧ ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) := by
  refine ⟨fun k ↦ ?_, ae_tendsto_zero_of_pointwise_random_robbinsMonro hθ_adp hθ_mem
    hθ_ns hθ_sq hζ_meas hζ_L2 hζ_zero hζ_sq hZ_rec⟩
  induction k with
  | zero => exact hZ0
  | succ k ih =>
    rw [funext (hZ_rec k)]
    exact (((stronglyMeasurable_const.sub (hθ_adp k)).mono (𝒢.mono k.le_succ)).mul
      (ih.mono (𝒢.mono k.le_succ))).add
      (((hθ_adp k).mono (𝒢.mono k.le_succ)).mul (hζ_meas k))

/-- Pointwise-recursion corollary for perturbed scalar random-step Robbins–Monro convergence
without `L^2` initial condition. -/
theorem ae_tendsto_of_pointwise_perturbed_random_robbinsMonro
    {𝒢 : Filtration ℕ m0} {Z θ ζ e : ℕ → Ω → ℝ} {c : ℝ}
    (hθ_adp : StronglyAdapted 𝒢 θ) (hθ_mem : ∀ k ω, θ k ω ∈ Set.Icc 0 1)
    (hθ_ns : ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ θ k ω))
    (hθ_sq : ∀ᵐ ω ∂μ, Summable (fun k ↦ (θ k ω) ^ 2))
    (hζ_meas : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (ζ (k + 1)))
    (hζ_L2 : ∀ k, MemLp (ζ (k + 1)) 2 μ)
    (hζ_zero : ∀ k, μ[ζ (k + 1) | 𝒢 k] =ᵐ[μ] 0)
    (hζ_sq : ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ζ (k + 1) ω) ^ 2 | 𝒢 k] ≤ᵐ[μ] fun _ ↦ C)
    (he : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ e k ω) atTop (𝓝 c))
    (hZ_rec : ∀ k ω, Z (k + 1) ω =
      (1 - θ k ω) * Z k ω + θ k ω * e k ω + θ k ω * ζ (k + 1) ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω) atTop (𝓝 c) :=
  ae_tendsto_of_perturbed_random_robbinsMonro hθ_adp (fun k ↦ ae_of_all _ (hθ_mem k))
    hθ_ns hθ_sq hζ_meas hζ_L2 hζ_zero hζ_sq he (fun k ↦ ae_of_all _ (hZ_rec k))

end RandomStepRobbinsMonro

/-! ### One-sided asynchronous pseudo-contractions and iterate sequences -/

section OneSidedAsyncContraction

/-- A perturbed operator `ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)` on a finite index
type `Y` is a *one-sided asynchronous pseudo-contraction* toward `fStar : Y → ℝ` with
contraction factor `ρ` and perturbation gain `β` if `0 ≤ ρ < 1`, `0 ≤ β`,
`ℳ η f y ≤ fStar y` for every `η : Y → ℝ` valued in `[0, 1]` and every `f : Y → ℝ` and
`y : Y`, and
`‖fStar - ℳ η f‖ ≤ ρ * ‖fStar - f‖ + β * ‖(f - fStar)⁺‖ + β * ‖η‖` in the
canonical `ℓ^∞` supremum norm on `Y → ℝ`. -/
structure IsOneSidedAsyncContraction {Y : Type*} [Fintype Y]
    (ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ))
    (fStar : Y → ℝ) (ρ β : ℝ) : Prop where
  /-- The contraction factor `ρ` is nonnegative. -/
  ρ_nonneg : 0 ≤ ρ
  /-- The contraction factor `ρ` is strictly less than `1`. -/
  ρ_lt_one : ρ < 1
  /-- The perturbation gain `β` is nonnegative. -/
  β_nonneg : 0 ≤ β
  /-- Coordinatewise upper bound: `ℳ η f` never exceeds `fStar` when `η` takes values in
  `[0, 1]`. -/
  le_target : ∀ η f, (∀ y, η y ∈ Set.Icc 0 1) → ∀ y, ℳ η f y ≤ fStar y
  /-- Asymmetric `ℓ^∞` pseudo-contraction bound with positive-part overshoot `(f - fStar)⁺`
  and control perturbation `η`. -/
  norm_sub_le : ∀ η f, (∀ y, η y ∈ Set.Icc 0 1) →
    ‖fStar - ℳ η f‖ ≤ ρ * ‖fStar - f‖ + β * ‖(f - fStar)⁺‖ + β * ‖η‖

/-- Characterization of `ProbabilityTheory.IsOneSidedAsyncContraction` in terms of its five
defining conditions. -/
theorem isOneSidedAsyncContraction_iff {Y : Type*} [Fintype Y]
    {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {fStar : Y → ℝ} {ρ β : ℝ} :
    IsOneSidedAsyncContraction ℳ fStar ρ β ↔
      0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ β ∧
        (∀ η f, (∀ y, η y ∈ Set.Icc 0 1) → ∀ y, ℳ η f y ≤ fStar y) ∧
        (∀ η f, (∀ y, η y ∈ Set.Icc 0 1) →
          ‖fStar - ℳ η f‖ ≤
            ρ * ‖fStar - f‖ + β * ‖(f - fStar)⁺‖ + β * ‖η‖) :=
  ⟨fun h ↦ ⟨h.ρ_nonneg, h.ρ_lt_one, h.β_nonneg, h.le_target, h.norm_sub_le⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsOneSidedAsyncContraction

variable {Y : Type*} [Fintype Y] {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
  {fStar : Y → ℝ} {ρ β : ℝ}

/-- The residual contraction gap `1 - ρ` is strictly positive. -/
theorem one_sub_ρ_pos (h : IsOneSidedAsyncContraction ℳ fStar ρ β) : 0 < 1 - ρ :=
  sub_pos.mpr h.ρ_lt_one

/-- For `η` valued in `[0, 1]`, the target residual `fStar y - ℳ η f y` is nonnegative at every
coordinate `y : Y`. -/
theorem sub_apply_nonneg (h : IsOneSidedAsyncContraction ℳ fStar ρ β)
    {η f : Y → ℝ} (hη : ∀ y, η y ∈ Set.Icc 0 1) (y : Y) :
    0 ≤ fStar y - ℳ η f y :=
  sub_nonneg.mpr (h.le_target η f hη y)

/-- Coordinatewise bound
`fStar y - ℳ η f y ≤ ρ * ‖f - fStar‖ + β * ‖(f - fStar)⁺‖ + β * ‖η‖`
for any `η` valued in `[0, 1]` and `y : Y`. -/
theorem sub_apply_le (h : IsOneSidedAsyncContraction ℳ fStar ρ β)
    {η f : Y → ℝ} (hη : ∀ y, η y ∈ Set.Icc 0 1) (y : Y) :
    fStar y - ℳ η f y ≤ ρ * ‖f - fStar‖ + β * ‖(f - fStar)⁺‖ + β * ‖η‖ := by
  calc fStar y - ℳ η f y ≤ |fStar y - ℳ η f y| := le_abs_self _
    _ = ‖(fStar - ℳ η f) y‖ := rfl
    _ ≤ ‖fStar - ℳ η f‖ := norm_le_pi_norm (fStar - ℳ η f) y
    _ ≤ ρ * ‖fStar - f‖ + β * ‖(f - fStar)⁺‖ + β * ‖η‖ := h.norm_sub_le η f hη
    _ = ρ * ‖f - fStar‖ + β * ‖(f - fStar)⁺‖ + β * ‖η‖ := by
        rw [norm_sub_rev fStar f]

/-- At zero perturbation `η = 0`, `fStar` is an exact fixed point of `ℳ 0`. -/
theorem apply_zero_self (h : IsOneSidedAsyncContraction ℳ fStar ρ β) :
    ℳ 0 fStar = fStar := by
  have h0 : ∀ y : Y, (0 : Y → ℝ) y ∈ Set.Icc 0 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hle := h.norm_sub_le 0 fStar h0
  simp only [sub_self, norm_zero, mul_zero, add_zero, posPart_zero] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

/-- Monotonicity of `IsOneSidedAsyncContraction` in the contraction factor `ρ` and perturbation
gain `β`. -/
theorem mono (h : IsOneSidedAsyncContraction ℳ fStar ρ β) {ρ' β' : ℝ}
    (hρ : ρ ≤ ρ') (hρ1 : ρ' < 1) (hβ : β ≤ β') :
    IsOneSidedAsyncContraction ℳ fStar ρ' β' :=
  ⟨h.ρ_nonneg.trans hρ, hρ1, h.β_nonneg.trans hβ, h.le_target, fun η f hη ↦
    (h.norm_sub_le η f hη).trans <| add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hβ (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))⟩

end IsOneSidedAsyncContraction

/-- Coordinatewise asynchronous stochastic approximation iterate sequence generated by an
operator `ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)`, exploration perturbations
`η : ℕ → Y → ℝ`, additive noise `ξ : ℕ → Y → ℝ`, coordinate step sizes
`lam : ℕ → Y → ℝ`, and initial function `f₀ : Y → ℝ`. -/
def asyncContractionIter {Y : Type*} (ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ))
    (η ξ lam : ℕ → Y → ℝ) (f₀ : Y → ℝ) : ℕ → Y → ℝ
  | 0 => f₀
  | k + 1 => fun y ↦
      let fk := asyncContractionIter ℳ η ξ lam f₀ k
      fk y + lam k y * (ℳ (η k) fk y - fk y + ξ (k + 1) y)

/-- Structural recursion equation for `ProbabilityTheory.asyncContractionIter`. -/
lemma asyncContractionIter_def {Y : Type*} (ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ))
    (η ξ lam : ℕ → Y → ℝ) (f₀ : Y → ℝ) (n : ℕ) :
    asyncContractionIter ℳ η ξ lam f₀ n =
      match n with
      | 0 => f₀
      | k + 1 => fun y ↦
          let fk := asyncContractionIter ℳ η ξ lam f₀ k
          fk y + lam k y * (ℳ (η k) fk y - fk y + ξ (k + 1) y) := by
  cases n <;> simp [asyncContractionIter]

/-- At step `0`, `ProbabilityTheory.asyncContractionIter` equals the initial function `f₀`. -/
@[simp, grind =]
lemma asyncContractionIter_zero {Y : Type*} (ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ))
    (η ξ lam : ℕ → Y → ℝ) (f₀ : Y → ℝ) :
    asyncContractionIter ℳ η ξ lam f₀ 0 = f₀ := by
  simp [asyncContractionIter]

/-- One-step function-level recursion for `ProbabilityTheory.asyncContractionIter`. -/
lemma asyncContractionIter_succ {Y : Type*} (ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ))
    (η ξ lam : ℕ → Y → ℝ) (f₀ : Y → ℝ) (k : ℕ) :
    asyncContractionIter ℳ η ξ lam f₀ (k + 1) = fun y ↦
      asyncContractionIter ℳ η ξ lam f₀ k y + lam k y *
        (ℳ (η k) (asyncContractionIter ℳ η ξ lam f₀ k) y -
          asyncContractionIter ℳ η ξ lam f₀ k y + ξ (k + 1) y) := by
  simp [asyncContractionIter]

/-- Coordinatewise one-step recursion for `ProbabilityTheory.asyncContractionIter`. -/
@[simp, grind =]
lemma asyncContractionIter_succ_apply {Y : Type*}
    (ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ))
    (η ξ lam : ℕ → Y → ℝ) (f₀ : Y → ℝ) (k : ℕ) (y : Y) :
    asyncContractionIter ℳ η ξ lam f₀ (k + 1) y =
      asyncContractionIter ℳ η ξ lam f₀ k y + lam k y *
        (ℳ (η k) (asyncContractionIter ℳ η ξ lam f₀ k) y -
          asyncContractionIter ℳ η ξ lam f₀ k y + ξ (k + 1) y) := by
  simp [asyncContractionIter]

end OneSidedAsyncContraction

/-! ### Deterministic pathwise core and coordinate-filtration asynchronous convergence -/

section AsyncConvergence

/-- Tail-supremum contraction lemma: if a bounded nonnegative sequence `u : ℕ → ℝ` satisfies
the eventual envelope bound
`∀ k₀, ∃ m₁, ∀ m ≥ m₁, u (k₀ + m) ≤ w k₀ + ⨆ k ≥ k₀, (ρ * u k + r k)`
with `0 ≤ ρ < 1`, `w k → 0`, and `r k → 0`, then `u k → 0`. -/
private lemma tendsto_zero_of_tail_envelope {u w r : ℕ → ℝ} {ρ Mu : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hu_nn : ∀ k, 0 ≤ u k) (hu_bdd : ∀ k, u k ≤ Mu)
    (hw_zero : Tendsto w atTop (𝓝 0)) (hr_zero : Tendsto r atTop (𝓝 0))
    (henv : ∀ k₀ ε, 0 < ε → ∃ m₁ : ℕ, ∀ m ≥ m₁,
      u (k₀ + m) ≤ w k₀ + (⨆ k : {k // k₀ ≤ k}, (ρ * u k.val + r k.val)) + ε) :
    Tendsto u atTop (𝓝 0) := by
  have hu_tail_bdd : ∀ n : ℕ, BddAbove (Set.range fun k : {k // n ≤ k} ↦ u k.val) :=
    fun _ ↦ ⟨Mu, by rintro _ ⟨k, rfl⟩; exact hu_bdd k.val⟩
  let S : ℕ → ℝ := fun n ↦ ⨆ k : {k // n ≤ k}, u k.val
  have hS_nn : ∀ n, 0 ≤ S n := fun n ↦ by
    have : Nonempty {k // n ≤ k} := ⟨⟨n, le_rfl⟩⟩
    exact (hu_nn n).trans (le_ciSup (hu_tail_bdd n) ⟨n, le_rfl⟩)
  have hS_anti : Antitone S := fun n₁ n₂ hn ↦ by
    have : Nonempty {k // n₂ ≤ k} := ⟨⟨n₂, le_rfl⟩⟩
    have : Nonempty {k // n₁ ≤ k} := ⟨⟨n₁, le_rfl⟩⟩
    exact ciSup_le fun k ↦ le_ciSup (hu_tail_bdd n₁) ⟨k.val, hn.trans k.property⟩
  have hS_bddBelow : BddBelow (Set.range S) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hS_nn n⟩
  let L : ℝ := ⨅ n, S n
  have hS_tendsto : Tendsto S atTop (𝓝 L) := tendsto_atTop_ciInf hS_anti hS_bddBelow
  have hL_nn : 0 ≤ L := le_ciInf hS_nn
  have hL_le_E :
      ∀ k₀, L ≤ w k₀ + ⨆ k : {k // k₀ ≤ k}, (ρ * u k.val + r k.val) := fun k₀ ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m₁, hm₁⟩ := henv k₀ ε hε
    have hS_le :
        S (k₀ + m₁) ≤ w k₀ + (⨆ k : {k // k₀ ≤ k}, (ρ * u k.val + r k.val)) + ε := by
      have : Nonempty {k // k₀ + m₁ ≤ k} := ⟨⟨k₀ + m₁, le_rfl⟩⟩
      refine ciSup_le fun k ↦ ?_
      have hk_eq : k.val = k₀ + (k.val - k₀) :=
        (Nat.add_sub_of_le ((Nat.le_add_right k₀ m₁).trans k.property)).symm
      rw [hk_eq]
      exact hm₁ (k.val - k₀) (Nat.le_sub_of_add_le' k.property)
    exact (ciInf_le hS_bddBelow (k₀ + m₁)).trans hS_le
  have hL_le_ρL : L ≤ ρ * L := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hδ3 : 0 < δ / 3 := by linarith
    have h1 : ∀ᶠ k in atTop, w k ≤ δ / 3 :=
      hw_zero.eventually (gt_mem_nhds hδ3) |>.mono fun _ hk ↦ hk.le
    have h2 : ∀ᶠ k in atTop, r k ≤ δ / 3 :=
      hr_zero.eventually (gt_mem_nhds hδ3) |>.mono fun _ hk ↦ hk.le
    have h3 : ∀ᶠ k in atTop, ρ * S k ≤ ρ * L + δ / 3 :=
      (hS_tendsto.const_mul ρ).eventually (gt_mem_nhds (by linarith)) |>.mono fun _ hk ↦ hk.le
    obtain ⟨k₀, hk₀⟩ := (h1.and (h2.and h3)).exists_forall_of_atTop
    have hsup_le : (⨆ k : {k // k₀ ≤ k}, (ρ * u k.val + r k.val)) ≤ ρ * L + 2 * δ / 3 := by
      have : Nonempty {k // k₀ ≤ k} := ⟨⟨k₀, le_rfl⟩⟩
      refine ciSup_le fun k ↦ ?_
      have hu_le : ρ * u k.val ≤ ρ * S k₀ :=
        mul_le_mul_of_nonneg_left (le_ciSup (hu_tail_bdd k₀) k) hρ0
      linarith [(hk₀ k.val k.property).2.1, (hk₀ k₀ le_rfl).2.2]
    linarith [hL_le_E k₀, (hk₀ k₀ le_rfl).1]
  have hL_zero : L = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr hρ1)) hL_nn
  rw [hL_zero] at hS_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS_tendsto hu_nn fun k ↦ by
    have : Nonempty {j // k ≤ j} := ⟨⟨k, le_rfl⟩⟩
    exact le_ciSup (hu_tail_bdd k) ⟨k, le_rfl⟩

/-- **Deterministic pathwise convergence for one-sided asynchronous pseudo-contractions**:
if `ℳ` satisfies `IsOneSidedAsyncContraction ℳ fStar ρ β` on a finite type `Y`, the
perturbations `η k y` and step sizes `lam k y` lie in `[0, 1]`, the auxiliary damped noise
trajectory `W` satisfies `W 0 y = fHat 0 y - fStar y`,
`W (k + 1) y = (1 - lam k y) * W k y + lam k y * ξ (k + 1) y`, and `W k y → 0`, while
`η k y → 0` and `¬ Summable (fun k ↦ lam k y)` for every `y : Y`, then the asynchronous
iterates
`fHat (k + 1) y = fHat k y + lam k y * (ℳ (η k) (fHat k) y - fHat k y + ξ (k + 1) y)`
converge to `fStar` in `Y → ℝ`. -/
theorem tendsto_of_isOneSidedAsyncContraction_pathwise {Y : Type*} [Fintype Y]
    {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {fStar : Y → ℝ} {ρ β : ℝ}
    (hℳ : IsOneSidedAsyncContraction ℳ fStar ρ β)
    {fHat η ξ lam W : ℕ → Y → ℝ}
    (hη_mem : ∀ k y, η k y ∈ Set.Icc 0 1) (hlam_mem : ∀ k y, lam k y ∈ Set.Icc 0 1)
    (hW0 : ∀ y, W 0 y = fHat 0 y - fStar y)
    (hW_rec : ∀ k y, W (k + 1) y = (1 - lam k y) * W k y + lam k y * ξ (k + 1) y)
    (hf_rec : ∀ k y,
      fHat (k + 1) y = fHat k y + lam k y * (ℳ (η k) (fHat k) y - fHat k y + ξ (k + 1) y))
    (hW_zero : ∀ y, Tendsto (fun k ↦ W k y) atTop (𝓝 0))
    (hη_zero : ∀ y, Tendsto (fun k ↦ η k y) atTop (𝓝 0))
    (hlam_ns : ∀ y, ¬ Summable (fun k ↦ lam k y)) :
    Tendsto fHat atTop (𝓝 fStar) := by
  by_cases hY : Nonempty Y
  · let φ : ℕ → Y → ℝ := fun k ↦ fHat k - fStar
    let Δ : ℕ → Y → ℝ := fun k ↦ W k - φ k
    have hW_norm_zero : Tendsto (fun k ↦ ‖W k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_pi_nhds.mpr hW_zero)
    have hη_norm_zero : Tendsto (fun k ↦ ‖η k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_pi_nhds.mpr hη_zero)
    have hΔ_zero : Δ 0 = 0 := funext fun y ↦ by
      change W 0 y - (fHat 0 y - fStar y) = 0; rw [hW0 y, sub_self]
    have hΔ_rec : ∀ k y,
        Δ (k + 1) y = (1 - lam k y) * Δ k y + lam k y * (fStar y - ℳ (η k) (fHat k) y) :=
      fun k y ↦ by
        change W (k + 1) y - (fHat (k + 1) y - fStar y) =
          (1 - lam k y) * (W k y - (fHat k y - fStar y)) +
            lam k y * (fStar y - ℳ (η k) (fHat k) y)
        rw [hW_rec k y, hf_rec k y]; ring
    have hΔ_nonneg : ∀ k y, 0 ≤ Δ k y := fun k ↦ by
      induction k with
      | zero => exact fun y ↦ by rw [hΔ_zero]; rfl
      | succ k ih =>
        intro y; rw [hΔ_rec k y]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hlam_mem k y).2) (ih y))
          (mul_nonneg (hlam_mem k y).1 (hℳ.sub_apply_nonneg (hη_mem k) y))
    have hφ_pos_le : ∀ k, ‖(φ k)⁺‖ ≤ ‖W k‖ := fun k ↦ by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (W k))).mpr fun y ↦ ?_
      have hpos_eq : ((φ k)⁺) y = max (φ k y) 0 := rfl
      have hpos_nn : 0 ≤ ((φ k)⁺) y := by rw [hpos_eq]; exact le_max_right _ _
      rw [Real.norm_of_nonneg hpos_nn, hpos_eq]
      exact max_le ((sub_nonneg.mp (hΔ_nonneg k y)).trans
        ((le_abs_self (W k y)).trans (norm_le_pi_norm (W k) y))) (norm_nonneg (W k))
    have hφ_pos_zero : Tendsto (fun k ↦ ‖(φ k)⁺‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW_norm_zero
        (fun _ ↦ norm_nonneg _) hφ_pos_le
    let r : ℕ → ℝ := fun k ↦ β * ‖(φ k)⁺‖ + β * ‖η k‖
    let g : ℕ → ℝ := fun k ↦ ρ * ‖φ k‖ + r k
    have hr_zero : Tendsto r atTop (𝓝 0) := by
      simpa only [r, mul_zero, add_zero] using
        (hφ_pos_zero.const_mul β).add (hη_norm_zero.const_mul β)
    have hΔ_step_le :
        ∀ k y, Δ (k + 1) y ≤ (1 - lam k y) * Δ k y + lam k y * g k := fun k y ↦ by
      rw [hΔ_rec k y]
      have hle : fStar y - ℳ (η k) (fHat k) y ≤ g k := by
        simpa only [φ, g, r, add_assoc] using hℳ.sub_apply_le (hη_mem k) y
      exact add_le_add_right (mul_le_mul_of_nonneg_left hle (hlam_mem k y).1) _
    have hH_zero : Tendsto (fun k ↦ ρ * ‖W k‖ + r k) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hW_norm_zero.const_mul ρ).add hr_zero
    obtain ⟨K₀, hK₀⟩ := hH_zero.bddAbove_range
    let K : ℝ := max K₀ 0
    have hK_nn : 0 ≤ K := le_max_right K₀ 0
    have h1ρ : 0 < 1 - ρ := hℳ.one_sub_ρ_pos
    have hφ_le_add : ∀ k, ‖φ k‖ ≤ ‖W k‖ + ‖Δ k‖ := fun k ↦ by
      rw [show φ k = W k - Δ k by dsimp [Δ]; abel]
      exact norm_sub_le (W k) (Δ k)
    have hΔ_norm_bdd : ∀ k, ‖Δ k‖ ≤ K / (1 - ρ) := fun k ↦ by
      induction k with
      | zero => rw [hΔ_zero, norm_zero]; exact div_nonneg hK_nn h1ρ.le
      | succ k ih =>
        refine (pi_norm_le_iff_of_nonneg (div_nonneg hK_nn h1ρ.le)).mpr fun y ↦ ?_
        rw [Real.norm_of_nonneg (hΔ_nonneg (k + 1) y)]
        have hΔy : Δ k y ≤ ‖Δ k‖ := (le_abs_self _).trans (norm_le_pi_norm (Δ k) y)
        have hg_le : g k ≤ ρ * ‖Δ k‖ + K := by
          have h1 := mul_le_mul_of_nonneg_left (hφ_le_add k) hℳ.ρ_nonneg
          have h2 : ρ * ‖W k‖ + r k ≤ K :=
            (hK₀ (Set.mem_range_self k)).trans (le_max_left K₀ 0)
          dsimp [g] at *; linarith
        have h1ρlam : 0 ≤ 1 - (1 - ρ) * lam k y := by
          have hmul := mul_le_mul_of_nonneg_left (hlam_mem k y).2 h1ρ.le
          linarith [hℳ.ρ_nonneg, (hlam_mem k y).1]
        calc Δ (k + 1) y ≤ (1 - lam k y) * Δ k y + lam k y * g k := hΔ_step_le k y
          _ ≤ (1 - lam k y) * ‖Δ k‖ + lam k y * (ρ * ‖Δ k‖ + K) :=
              add_le_add (mul_le_mul_of_nonneg_left hΔy (sub_nonneg.mpr (hlam_mem k y).2))
                (mul_le_mul_of_nonneg_left hg_le (hlam_mem k y).1)
          _ = (1 - (1 - ρ) * lam k y) * ‖Δ k‖ + ((1 - ρ) * lam k y) * (K / (1 - ρ)) := by
              field_simp [h1ρ.ne']; ring
          _ ≤ (1 - (1 - ρ) * lam k y) * (K / (1 - ρ)) +
                ((1 - ρ) * lam k y) * (K / (1 - ρ)) :=
              add_le_add_left (mul_le_mul_of_nonneg_left ih h1ρlam) _
          _ = K / (1 - ρ) := by ring
    obtain ⟨MW₀, hMW₀⟩ := hW_norm_zero.bddAbove_range
    obtain ⟨Mr₀, hMr₀⟩ := hr_zero.bddAbove_range
    let Mφ : ℝ := max MW₀ 0 + K / (1 - ρ)
    let Mr : ℝ := max Mr₀ 0
    have hφ_bdd : ∀ k, ‖φ k‖ ≤ Mφ := fun k ↦
      (hφ_le_add k).trans (add_le_add
        ((hMW₀ (Set.mem_range_self k)).trans (le_max_left MW₀ 0)) (hΔ_norm_bdd k))
    have hr_bdd : ∀ k, r k ≤ Mr := fun k ↦
      (hMr₀ (Set.mem_range_self k)).trans (le_max_left Mr₀ 0)
    have hg_tail_bdd : ∀ k₀ : ℕ, BddAbove (Set.range fun k : {k // k₀ ≤ k} ↦ g k.val) :=
      fun _ ↦ ⟨ρ * Mφ + Mr, by
        rintro _ ⟨k, rfl⟩
        exact add_le_add (mul_le_mul_of_nonneg_left (hφ_bdd k.val) hℳ.ρ_nonneg) (hr_bdd k.val)⟩
    let E : ℕ → ℝ := fun k₀ ↦ ρ * ‖W k₀‖ + ⨆ k : {k // k₀ ≤ k}, g k.val
    have hg_le_E : ∀ k₀ m, g (k₀ + m) ≤ E k₀ := fun k₀ m ↦ by
      have : Nonempty {k // k₀ ≤ k} := ⟨⟨k₀, le_rfl⟩⟩
      have hsup := le_ciSup (hg_tail_bdd k₀) ⟨k₀ + m, Nat.le_add_right k₀ m⟩
      dsimp [E]; linarith [mul_nonneg hℳ.ρ_nonneg (norm_nonneg (W k₀))]
    have hE_nn : ∀ k₀, 0 ≤ E k₀ := fun k₀ ↦ by
      have hg0 : 0 ≤ g k₀ := by dsimp [g, r]; positivity [hℳ.ρ_nonneg, hℳ.β_nonneg]
      simpa only [Nat.add_zero] using hg0.trans (hg_le_E k₀ 0)
    let Y_seq : ℕ → Y → ℕ → ℝ := fun k₀ y m ↦
      Nat.recOn m (‖W k₀‖ + ‖φ k₀‖) fun n yn ↦
        (1 - lam (k₀ + n) y) * yn + E k₀ * lam (k₀ + n) y
    have hY_tendsto : ∀ k₀ y, Tendsto (Y_seq k₀ y) atTop (𝓝 (E k₀)) := fun k₀ y ↦ by
      have hns : ¬ Summable (fun m ↦ lam (k₀ + m) y) := by
        rw [show (fun m ↦ lam (k₀ + m) y) = fun m ↦ lam (m + k₀) y from
          funext fun m ↦ by rw [add_comm]]
        exact mt (summable_nat_add_iff (f := fun k ↦ lam k y) k₀).mp (hlam_ns y)
      exact tendsto_of_affine_damped_recursion (fun m ↦ hlam_mem (k₀ + m) y) hns (fun _ ↦ rfl)
    have hΔ_le_Y : ∀ k₀ y m, Δ (k₀ + m) y ≤ Y_seq k₀ y m := fun k₀ y m ↦ by
      induction m with
      | zero =>
        simp only [Nat.add_zero, Y_seq]
        change W k₀ y - φ k₀ y ≤ ‖W k₀‖ + ‖φ k₀‖
        exact ((le_abs_self _).trans (abs_sub (W k₀ y) (φ k₀ y))).trans
          (add_le_add (norm_le_pi_norm (W k₀) y) (norm_le_pi_norm (φ k₀) y))
      | succ m ih =>
        rw [Nat.add_succ]
        calc Δ (k₀ + m + 1) y
            ≤ (1 - lam (k₀ + m) y) * Δ (k₀ + m) y + lam (k₀ + m) y * g (k₀ + m) :=
              hΔ_step_le (k₀ + m) y
          _ ≤ (1 - lam (k₀ + m) y) * Y_seq k₀ y m + lam (k₀ + m) y * E k₀ :=
              add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hlam_mem (k₀ + m) y).2))
                (mul_le_mul_of_nonneg_left (hg_le_E k₀ m) (hlam_mem (k₀ + m) y).1)
          _ = Y_seq k₀ y (m + 1) := by dsimp [Y_seq]; ring
    have hφ_norm_zero : Tendsto (fun k ↦ ‖φ k‖) atTop (𝓝 0) := by
      refine tendsto_zero_of_tail_envelope hℳ.ρ_nonneg hℳ.ρ_lt_one (fun _ ↦ norm_nonneg _)
        hφ_bdd (by simpa only [mul_zero] using hW_norm_zero.const_mul ρ)
        hr_zero fun k₀ ε hε ↦ ?_
      have hY_ev : ∀ᶠ m in atTop, ∀ y : Y, Y_seq k₀ y m ≤ E k₀ + ε / 2 := by
        rw [eventually_all]; intro y
        exact (hY_tendsto k₀ y).eventually (gt_mem_nhds (by linarith [half_pos hε])) |>.mono
          fun _ hm ↦ hm.le
      have hW_ev : ∀ᶠ m in atTop, ‖W (k₀ + m)‖ ≤ ε / 2 := by
        have ht : Tendsto (fun m ↦ ‖W (k₀ + m)‖) atTop (𝓝 0) := by
          simpa only [Function.comp_def, add_comm] using
            hW_norm_zero.comp (tendsto_add_atTop_nat k₀)
        exact ht.eventually (gt_mem_nhds (half_pos hε)) |>.mono fun _ hm ↦ hm.le
      obtain ⟨m₁, hm₁⟩ := (hY_ev.and hW_ev).exists_forall_of_atTop
      refine ⟨m₁, fun m hm ↦ ?_⟩
      obtain ⟨hYm, hWm⟩ := hm₁ m hm
      have hΔm : ‖Δ (k₀ + m)‖ ≤ E k₀ + ε / 2 := by
        refine (pi_norm_le_iff_of_nonneg (by linarith [hE_nn k₀, half_pos hε])).mpr fun y ↦ ?_
        rw [Real.norm_of_nonneg (hΔ_nonneg (k₀ + m) y)]
        exact (hΔ_le_Y k₀ y m).trans (hYm y)
      linarith [hφ_le_add (k₀ + m)]
    have hφ_zero : Tendsto φ atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hφ_norm_zero
    simpa only [φ, zero_add, sub_add_cancel] using hφ_zero.add_const fStar
  · have : IsEmpty Y := not_nonempty_iff.mp hY
    exact tendsto_pi_nhds.mpr fun y ↦ (IsEmpty.false y).elim

/-- Coordinatewise reformulation of
`ProbabilityTheory.tendsto_of_isOneSidedAsyncContraction_pathwise`. -/
theorem tendsto_coord_of_isOneSidedAsyncContraction_pathwise {Y : Type*} [Fintype Y]
    {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {fStar : Y → ℝ} {ρ β : ℝ}
    (hℳ : IsOneSidedAsyncContraction ℳ fStar ρ β)
    {fHat η ξ lam W : ℕ → Y → ℝ}
    (hη_mem : ∀ k y, η k y ∈ Set.Icc 0 1) (hlam_mem : ∀ k y, lam k y ∈ Set.Icc 0 1)
    (hW0 : ∀ y, W 0 y = fHat 0 y - fStar y)
    (hW_rec : ∀ k y, W (k + 1) y = (1 - lam k y) * W k y + lam k y * ξ (k + 1) y)
    (hf_rec : ∀ k y,
      fHat (k + 1) y = fHat k y + lam k y * (ℳ (η k) (fHat k) y - fHat k y + ξ (k + 1) y))
    (hW_zero : ∀ y, Tendsto (fun k ↦ W k y) atTop (𝓝 0))
    (hη_zero : ∀ y, Tendsto (fun k ↦ η k y) atTop (𝓝 0))
    (hlam_ns : ∀ y, ¬ Summable (fun k ↦ lam k y)) (y : Y) :
    Tendsto (fun k ↦ fHat k y) atTop (𝓝 (fStar y)) :=
  tendsto_pi_nhds.mp (tendsto_of_isOneSidedAsyncContraction_pathwise hℳ hη_mem hlam_mem hW0
    hW_rec hf_rec hW_zero hη_zero hlam_ns) y

/-- **Coordinate-filtration asynchronous contraction convergence theorem**:
let `ℐ : Y → Filtration ℕ m0` be a family of filtrations indexed by a finite type `Y` on a
finite measure space `(Ω, m0, μ)` (in particular any probability space), and let `ℳ` satisfy
`IsOneSidedAsyncContraction ℳ fStar ρ β`. Suppose for each coordinate `y : Y` and step
`k : ℕ`:
- `η k ω y ∈ [0, 1]` `μ`-a.e., and `η k ω y → 0` `μ`-a.e.;
- `lam · · y` is strongly adapted to `ℐ y`, `lam k ω y ∈ [0, 1]` `μ`-a.e.,
  `¬ Summable (lam · ω y)` `μ`-a.e., and `Summable ((lam · ω y)^2)` `μ`-a.e.;
- `ξ (k + 1) · y ∈ L^2(μ)` is strongly `(ℐ y) (k + 1)`-measurable with
  `μ[ξ (k + 1) · y | (ℐ y) k] = 0` `μ`-a.e. and
  `μ[(ξ (k + 1) · y)^2 | (ℐ y) k] ≤ C_y` `μ`-a.e.;
- `fHat (k + 1) ω y` satisfies
  `fHat k ω y + lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y)`
  `μ`-a.e.
Then `fHat k ω → fStar` in `Y → ℝ` as `k → ∞` for `μ`-almost every `ω` (without
requiring measurability of `ℳ`, `fHat 0`, or `η`, or integrability of `fHat 0`). -/
theorem ae_tendsto_of_isOneSidedAsyncContraction
    {Ω Y : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype Y]
    {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {fStar : Y → ℝ} {ρ β : ℝ}
    (hℳ : IsOneSidedAsyncContraction ℳ fStar ρ β)
    (ℐ : Y → Filtration ℕ m0) {fHat η ξ lam : ℕ → Ω → Y → ℝ}
    (hη_mem : ∀ k y, ∀ᵐ ω ∂μ, η k ω y ∈ Set.Icc 0 1)
    (hη_zero : ∀ y, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ η k ω y) atTop (𝓝 0))
    (hlam_adp : ∀ y, StronglyAdapted (ℐ y) (fun k ω ↦ lam k ω y))
    (hlam_mem : ∀ k y, ∀ᵐ ω ∂μ, lam k ω y ∈ Set.Icc 0 1)
    (hlam_ns : ∀ y, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ lam k ω y))
    (hlam_sq : ∀ y, ∀ᵐ ω ∂μ, Summable (fun k ↦ (lam k ω y) ^ 2))
    (hξ_meas : ∀ k y, StronglyMeasurable[(ℐ y) (k + 1)] (fun ω ↦ ξ (k + 1) ω y))
    (hξ_L2 : ∀ k y, MemLp (fun ω ↦ ξ (k + 1) ω y) 2 μ)
    (hξ_zero : ∀ k y, μ[fun ω ↦ ξ (k + 1) ω y | (ℐ y) k] =ᵐ[μ] 0)
    (hξ_sq : ∀ y, ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ξ (k + 1) ω y) ^ 2 | (ℐ y) k] ≤ᵐ[μ] fun _ ↦ C)
    (hf_rec : ∀ k y, (fun ω ↦ fHat (k + 1) ω y) =ᵐ[μ] fun ω ↦
      fHat k ω y + lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ fHat k ω) atTop (𝓝 fStar) := by
  let W : ℕ → Ω → Y → ℝ := fun k ω y ↦
    Nat.recOn k (fHat 0 ω y - fStar y) fun m wm ↦
      (1 - lam m ω y) * wm + lam m ω y * ξ (m + 1) ω y
  have hW_ae_zero : ∀ y, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ W k ω y) atTop (𝓝 0) := fun y ↦
    ae_tendsto_zero_of_random_robbinsMonro (Z := fun k ω ↦ W k ω y)
      (θ := fun k ω ↦ lam k ω y) (ζ := fun k ω ↦ ξ k ω y)
      (hlam_adp y) (fun k ↦ hlam_mem k y) (hlam_ns y) (hlam_sq y)
      (fun k ↦ hξ_meas k y) (fun k ↦ hξ_L2 k y) (fun k ↦ hξ_zero k y) (hξ_sq y)
      (fun _ ↦ EventuallyEq.rfl)
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun y ↦ hη_mem k y,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun y ↦ hlam_mem k y,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun y ↦ hf_rec k y,
    ae_all_iff.mpr hW_ae_zero, ae_all_iff.mpr hη_zero, ae_all_iff.mpr hlam_ns] with ω
    hηm hlamm hfr hWz hηz hlamn
  exact tendsto_of_isOneSidedAsyncContraction_pathwise hℳ
    (fHat := fun k ↦ fHat k ω) (η := fun k ↦ η k ω) (ξ := fun k ↦ ξ k ω)
    (lam := fun k ↦ lam k ω) (W := fun k ↦ W k ω)
    hηm hlamm (fun _ ↦ rfl) (fun _ _ ↦ rfl) hfr hWz hηz hlamn

/-- Coordinatewise conclusion
`∀ᵐ ω ∂μ, ∀ y, Tendsto (fun k ↦ fHat k ω y) atTop (𝓝 (fStar y))` for
`ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction`. -/
theorem ae_tendsto_coord_of_isOneSidedAsyncContraction
    {Ω Y : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype Y]
    {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {fStar : Y → ℝ} {ρ β : ℝ}
    (hℳ : IsOneSidedAsyncContraction ℳ fStar ρ β)
    (ℐ : Y → Filtration ℕ m0) {fHat η ξ lam : ℕ → Ω → Y → ℝ}
    (hη_mem : ∀ k y, ∀ᵐ ω ∂μ, η k ω y ∈ Set.Icc 0 1)
    (hη_zero : ∀ y, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ η k ω y) atTop (𝓝 0))
    (hlam_adp : ∀ y, StronglyAdapted (ℐ y) (fun k ω ↦ lam k ω y))
    (hlam_mem : ∀ k y, ∀ᵐ ω ∂μ, lam k ω y ∈ Set.Icc 0 1)
    (hlam_ns : ∀ y, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ lam k ω y))
    (hlam_sq : ∀ y, ∀ᵐ ω ∂μ, Summable (fun k ↦ (lam k ω y) ^ 2))
    (hξ_meas : ∀ k y, StronglyMeasurable[(ℐ y) (k + 1)] (fun ω ↦ ξ (k + 1) ω y))
    (hξ_L2 : ∀ k y, MemLp (fun ω ↦ ξ (k + 1) ω y) 2 μ)
    (hξ_zero : ∀ k y, μ[fun ω ↦ ξ (k + 1) ω y | (ℐ y) k] =ᵐ[μ] 0)
    (hξ_sq : ∀ y, ∃ C : ℝ,
      ∀ k, μ[fun ω ↦ (ξ (k + 1) ω y) ^ 2 | (ℐ y) k] ≤ᵐ[μ] fun _ ↦ C)
    (hf_rec : ∀ k y, (fun ω ↦ fHat (k + 1) ω y) =ᵐ[μ] fun ω ↦
      fHat k ω y + lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y)) :
    ∀ᵐ ω ∂μ, ∀ y, Tendsto (fun k ↦ fHat k ω y) atTop (𝓝 (fStar y)) := by
  filter_upwards [ae_tendsto_of_isOneSidedAsyncContraction hℳ ℐ hη_mem hη_zero hlam_adp
    hlam_mem hlam_ns hlam_sq hξ_meas hξ_L2 hξ_zero hξ_sq hf_rec] with ω hω using
    tendsto_pi_nhds.mp hω

/-- **Cross-coordinate filtration asynchronous contraction convergence theorem**:
specialization of `ProbabilityTheory.ae_tendsto_coord_of_isOneSidedAsyncContraction` to a
doubly indexed family of sub-`σ`-algebras `ℐ : ℕ → Y → MeasurableSpace Ω` satisfying
`ℐ k y ≤ m0` and `ℐ k y ≤ ℐ (k + 1) y'` for all `k : ℕ` and `y, y' : Y`, with a uniform
conditional second-moment constant `C`. -/
theorem ae_tendsto_of_isOneSidedAsyncContraction_crossFiltration
    {Ω Y : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype Y]
    {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)} {fStar : Y → ℝ} {ρ β : ℝ}
    (hℳ : IsOneSidedAsyncContraction ℳ fStar ρ β)
    (ℐ : ℕ → Y → MeasurableSpace Ω)
    (hℐ_le : ∀ k y, ℐ k y ≤ m0) (hℐ_step : ∀ k y y', ℐ k y ≤ ℐ (k + 1) y')
    {fHat η ξ lam : ℕ → Ω → Y → ℝ}
    (hη_mem : ∀ k y, ∀ᵐ ω ∂μ, η k ω y ∈ Set.Icc 0 1)
    (hη_zero : ∀ y, ∀ᵐ ω ∂μ, Tendsto (fun k ↦ η k ω y) atTop (𝓝 0))
    (hlam_meas : ∀ k y, StronglyMeasurable[ℐ k y] (fun ω ↦ lam k ω y))
    (hlam_mem : ∀ k y, ∀ᵐ ω ∂μ, lam k ω y ∈ Set.Icc 0 1)
    (hlam_ns : ∀ y, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ lam k ω y))
    (hlam_sq : ∀ y, ∀ᵐ ω ∂μ, Summable (fun k ↦ (lam k ω y) ^ 2))
    (hξ_meas : ∀ k y, StronglyMeasurable[ℐ (k + 1) y] (fun ω ↦ ξ (k + 1) ω y))
    (hξ_L2 : ∀ k y, MemLp (fun ω ↦ ξ (k + 1) ω y) 2 μ)
    (hξ_zero : ∀ k y, μ[fun ω ↦ ξ (k + 1) ω y | ℐ k y] =ᵐ[μ] 0)
    (hξ_sq : ∃ C : ℝ,
      ∀ k y, μ[fun ω ↦ (ξ (k + 1) ω y) ^ 2 | ℐ k y] ≤ᵐ[μ] fun _ ↦ C)
    (hf_rec : ∀ k y, (fun ω ↦ fHat (k + 1) ω y) =ᵐ[μ] fun ω ↦
      fHat k ω y + lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y)) :
    ∀ᵐ ω ∂μ, ∀ y, Tendsto (fun k ↦ fHat k ω y) atTop (𝓝 (fStar y)) := by
  let 𝒢 : Y → Filtration ℕ m0 := fun y ↦
    { seq := fun k ↦ ℐ k y
      mono' := monotone_nat_of_le_succ fun k ↦ hℐ_step k y y
      le' := fun k ↦ hℐ_le k y }
  obtain ⟨C, hC⟩ := hξ_sq
  exact ae_tendsto_coord_of_isOneSidedAsyncContraction hℳ 𝒢 hη_mem hη_zero
    (fun y k ↦ hlam_meas k y) hlam_mem hlam_ns hlam_sq
    (fun k y ↦ hξ_meas k y) hξ_L2 (fun k y ↦ hξ_zero k y)
    (fun y ↦ ⟨C, fun k ↦ hC k y⟩) hf_rec

/-- Under the cross-coordinate `σ`-algebra monotonicity `ℐ k y' ≤ ℐ (k + 1) y` and
coordinatewise measurability of `ℳ`, `fHat 0`, `η`, `lam`, and `ξ`, every iterate
`ω ↦ fHat k ω y` of the pointwise asynchronous recursion is strongly `ℐ k y`-measurable. -/
theorem stronglyMeasurable_of_crossFiltration_recursion
    {Ω Y : Type*} {ℳ : (Y → ℝ) → (Y → ℝ) → (Y → ℝ)}
    (ℐ : ℕ → Y → MeasurableSpace Ω) (hℐ_step : ∀ k y' y, ℐ k y' ≤ ℐ (k + 1) y)
    (hℳ_meas : ∀ y, Measurable (fun p : (Y → ℝ) × (Y → ℝ) ↦ ℳ p.1 p.2 y))
    {fHat η ξ lam : ℕ → Ω → Y → ℝ}
    (hf0 : ∀ y, StronglyMeasurable[ℐ 0 y] (fun ω ↦ fHat 0 ω y))
    (hη : ∀ k y, StronglyMeasurable[ℐ k y] (fun ω ↦ η k ω y))
    (hlam : ∀ k y, StronglyMeasurable[ℐ k y] (fun ω ↦ lam k ω y))
    (hξ : ∀ k y, StronglyMeasurable[ℐ (k + 1) y] (fun ω ↦ ξ (k + 1) ω y))
    (hf_rec : ∀ k ω y,
      fHat (k + 1) ω y = fHat k ω y +
        lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y)) :
    ∀ k y, StronglyMeasurable[ℐ k y] (fun ω ↦ fHat k ω y) := by
  intro k
  induction k with
  | zero => exact hf0
  | succ k ih =>
    intro y
    have hη_pi : @Measurable Ω (Y → ℝ) (ℐ (k + 1) y) _ (fun ω ↦ η k ω) :=
      @measurable_pi_iff Ω Y (fun _ ↦ ℝ) (ℐ (k + 1) y) _ _ |>.mpr fun y' ↦
        ((hη k y').mono (hℐ_step k y' y)).measurable
    have hf_pi : @Measurable Ω (Y → ℝ) (ℐ (k + 1) y) _ (fun ω ↦ fHat k ω) :=
      @measurable_pi_iff Ω Y (fun _ ↦ ℝ) (ℐ (k + 1) y) _ _ |>.mpr fun y' ↦
        ((ih y').mono (hℐ_step k y' y)).measurable
    have hℳ_coord : StronglyMeasurable[ℐ (k + 1) y] (fun ω ↦ ℳ (η k ω) (fHat k ω) y) :=
      (@Measurable.comp Ω ((Y → ℝ) × (Y → ℝ)) ℝ (ℐ (k + 1) y) _ _ _ _
        (hℳ_meas y) (hη_pi.prodMk hf_pi)).stronglyMeasurable
    have hfk_y : StronglyMeasurable[ℐ (k + 1) y] (fun ω ↦ fHat k ω y) :=
      (ih y).mono (hℐ_step k y y)
    have hlam_y : StronglyMeasurable[ℐ (k + 1) y] (fun ω ↦ lam k ω y) :=
      (hlam k y).mono (hℐ_step k y y)
    rw [show (fun ω ↦ fHat (k + 1) ω y) = fun ω ↦
      fHat k ω y + lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y) from
      funext fun ω ↦ hf_rec k ω y]
    exact hfk_y.add (hlam_y.mul ((hℳ_coord.sub hfk_y).add (hξ k y)))

end AsyncConvergence

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable def witnessFairCoin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private instance isProbabilityMeasure_witnessFairCoin :
    IsProbabilityMeasure witnessFairCoin := by
  unfold witnessFairCoin
  infer_instance

private noncomputable def witnessFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private def witnessTarget : Bool → ℝ := fun b ↦ if b then 2 else -1

private noncomputable def witnessAsyncOp (η f : Bool → ℝ) (y : Bool) : ℝ :=
  witnessTarget y - ((1 / 2 : ℝ) * |witnessTarget y - f y| +
    2 * ((f - witnessTarget)⁺) y + 2 * η y)

private lemma isOneSidedAsyncContraction_witnessAsyncOp :
    IsOneSidedAsyncContraction witnessAsyncOp witnessTarget (1 / 2) 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun η f hη y ↦ ?_, fun η f hη ↦ ?_⟩
  · dsimp [witnessAsyncOp]
    linarith [abs_nonneg (witnessTarget y - f y), posPart_nonneg (f y - witnessTarget y), (hη y).1]
  · have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * ‖witnessTarget - f‖ +
        2 * ‖(f - witnessTarget)⁺‖ + 2 * ‖η‖ := by positivity
    refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun y ↦ ?_
    have hpos : 0 ≤ ((f - witnessTarget)⁺) y := posPart_nonneg _
    have hval : (witnessTarget - witnessAsyncOp η f) y =
        (1 / 2 : ℝ) * |witnessTarget y - f y| + 2 * ((f - witnessTarget)⁺) y + 2 * η y := by
      change witnessTarget y - witnessAsyncOp η f y = _
      dsimp only [witnessAsyncOp]; ring
    have hval_nn : 0 ≤ (witnessTarget - witnessAsyncOp η f) y := by
      rw [hval]; linarith [abs_nonneg (witnessTarget y - f y), (hη y).1]
    rw [Real.norm_of_nonneg hval_nn, hval]
    have h1 : |witnessTarget y - f y| ≤ ‖witnessTarget - f‖ :=
      norm_le_pi_norm (witnessTarget - f) y
    have h2 : ((f - witnessTarget)⁺) y ≤ ‖(f - witnessTarget)⁺‖ :=
      (le_abs_self _).trans (norm_le_pi_norm (f - witnessTarget)⁺ y)
    have h3 : η y ≤ ‖η‖ := (le_abs_self _).trans (norm_le_pi_norm η y)
    linarith

private def witnessNoise : ℕ → Bool → Bool → ℝ
  | 1, ω, _ => if ω then 1 else -1
  | _, _, _ => 0

/-- **Active non-vacuity witness on `Bool` (`bernoulliMeasure` fair coin)**:
there exist a probability measure `μ` on `Bool`, a coordinate filtration family `ℐ` on `Bool`,
an operator `ℳ` satisfying `IsOneSidedAsyncContraction ℳ fStar (1 / 2) 2`
(with `ρ + β = 5 / 2 > 1`, so `ℳ` is not a standard `ℓ^∞` contraction), genuinely random
centered noise `ξ` (`ξ 1 true ≠ ξ 1 false`), harmonic step sizes `lam`, and vanishing
perturbations `η` such that the asynchronous iterates `asyncContractionIter` converge
`μ`-almost everywhere to `fStar`. -/
theorem exists_isOneSidedAsyncContraction_ae_tendsto_bool :
    ∃ (μ : Measure Bool) (ℐ : Bool → Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ℳ : (Bool → ℝ) → (Bool → ℝ) → (Bool → ℝ)) (fStar : Bool → ℝ)
      (fHat η ξ lam : ℕ → Bool → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      IsOneSidedAsyncContraction ℳ fStar (1 / 2) 2 ∧
      fStar true ≠ fStar false ∧
      ξ 1 true true ≠ ξ 1 false true ∧
      (∀ y, StronglyAdapted (ℐ y) (fun k ω ↦ lam k ω y)) ∧
      (∀ k y, μ[fun ω ↦ ξ (k + 1) ω y | (ℐ y) k] =ᵐ[μ] 0) ∧
      (∀ k ω y, fHat (k + 1) ω y =
        fHat k ω y +
          lam k ω y * (ℳ (η k ω) (fHat k ω) y - fHat k ω y + ξ (k + 1) ω y)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ fHat k ω) atTop (𝓝 fStar) := by
  let η : ℕ → Bool → Bool → ℝ := fun k _ _ ↦ 1 / ((k : ℝ) + 1)
  let lam : ℕ → Bool → Bool → ℝ := fun k _ _ ↦ 1 / ((k : ℝ) + 1)
  let fHat : ℕ → Bool → Bool → ℝ := fun k ω ↦
    asyncContractionIter witnessAsyncOp (fun n ↦ η n ω) (fun n ↦ witnessNoise n ω)
      (fun n ↦ lam n ω) (fun _ ↦ 3) k
  have hrm := isRobbinsMonroStepSize_one_div_succ
  have h1_mem : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
  have hf_rec : ∀ k ω y, fHat (k + 1) ω y = fHat k ω y +
      lam k ω y *
        (witnessAsyncOp (η k ω) (fHat k ω) y - fHat k ω y + witnessNoise (k + 1) ω y) :=
    fun k ω y ↦ asyncContractionIter_succ_apply _ _ _ _ _ k y
  have hξ_zero : ∀ k y,
      witnessFairCoin[fun ω ↦ witnessNoise (k + 1) ω y | witnessFiltration k] =ᵐ[
        witnessFairCoin] 0 := by
    intro k y
    cases k with
    | zero =>
      change witnessFairCoin[fun ω ↦ witnessNoise 1 ω y | ⊥] =ᵐ[witnessFairCoin] 0
      rw [condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      unfold witnessFairCoin
      rw [integral_bernoulliMeasure]
      norm_num [witnessNoise]
    | succ m =>
      have hz : (fun ω : Bool ↦ witnessNoise (m + 2) ω y) = 0 := rfl
      rw [hz, condExp_zero]
  refine ⟨witnessFairCoin, fun _ ↦ witnessFiltration, witnessAsyncOp, witnessTarget,
    fHat, η, witnessNoise, lam, inferInstance, isOneSidedAsyncContraction_witnessAsyncOp,
    by norm_num [witnessTarget], by norm_num [witnessNoise],
    fun _ _ ↦ stronglyMeasurable_const, hξ_zero, hf_rec, ?_⟩
  refine ae_tendsto_of_isOneSidedAsyncContraction isOneSidedAsyncContraction_witnessAsyncOp
    (fun _ ↦ witnessFiltration) (fHat := fHat) (η := η) (ξ := witnessNoise) (lam := lam)
    (fun k _ ↦ ae_of_all _ fun _ ↦ h1_mem k)
    (fun _ ↦ ae_of_all _ fun _ ↦ hrm.tendsto_zero)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun k _ ↦ ae_of_all _ fun _ ↦ h1_mem k)
    (fun _ ↦ ae_of_all _ fun _ ↦ hrm.not_summable)
    (fun _ ↦ ae_of_all _ fun _ ↦ hrm.summable_sq)
    (fun _ _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable)
    (fun _ _ ↦ ?_)
    hξ_zero
    (fun y ↦ ⟨1, fun k ↦ ?_⟩)
    (fun k y ↦ ae_of_all _ fun ω ↦ hf_rec k ω y)
  · rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
    exact Integrable.of_finite
  · have hle1 : ∀ ω : Bool, (witnessNoise (k + 1) ω y) ^ 2 ≤ 1 := fun ω ↦ by
      cases k with
      | zero => cases ω <;> norm_num [witnessNoise]
      | succ m => norm_num [witnessNoise]
    have hconst : witnessFairCoin[fun _ : Bool ↦ (1 : ℝ) | witnessFiltration k] = fun _ ↦ 1 :=
      condExp_const (witnessFiltration.le k) (1 : ℝ)
    rw [← hconst]
    exact condExp_mono Integrable.of_finite (integrable_const (1 : ℝ)) (ae_of_all _ hle1)

/-- **Negative sharpness witness (`ρ = 1`) on `Bool`**:
the non-expansive one-sided clamping operator `ℳ η f y = min (f y) 0` on `Bool` satisfies
`ℳ η f y ≤ 0` and
`‖0 - ℳ η f‖ ≤ 1 * ‖0 - f‖ + 0 * ‖(f - 0)⁺‖ + 0 * ‖η‖`, yet
fails `IsOneSidedAsyncContraction ℳ 0 ρ β` for all `ρ, β : ℝ`, and its deterministic
harmonic-step iterates starting from `f₀ = -1` remain identically `-1` and fail to converge
to `0`. -/
theorem exists_not_isOneSidedAsyncContraction_rho_one_not_tendsto :
    ∃ (ℳ : (Bool → ℝ) → (Bool → ℝ) → (Bool → ℝ)) (f₀ : Bool → ℝ)
      (lam : ℕ → Bool → ℝ),
      (∀ η f, (∀ y, η y ∈ Set.Icc 0 1) → ∀ y, ℳ η f y ≤ (0 : Bool → ℝ) y) ∧
      (∀ η f, (∀ y, η y ∈ Set.Icc 0 1) →
        ‖(0 : Bool → ℝ) - ℳ η f‖ ≤
          1 * ‖(0 : Bool → ℝ) - f‖ + 0 * ‖(f - 0)⁺‖ + 0 * ‖η‖) ∧
      (∀ ρ β, ¬ IsOneSidedAsyncContraction ℳ 0 ρ β) ∧
      (∀ k y, lam k y ∈ Set.Icc 0 1) ∧
      (∀ y, ¬ Summable (fun k ↦ lam k y)) ∧
      (∀ y, Summable (fun k ↦ (lam k y) ^ 2)) ∧
      (∀ k, asyncContractionIter ℳ 0 0 lam f₀ k = f₀) ∧
      ¬ Tendsto (asyncContractionIter ℳ 0 0 lam f₀) atTop (𝓝 0) := by
  let ℳ : (Bool → ℝ) → (Bool → ℝ) → (Bool → ℝ) := fun _ f y ↦ min (f y) 0
  let f₀ : Bool → ℝ := fun _ ↦ -1
  let lam : ℕ → Bool → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1)
  have h1_mem : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
  have hconst_iter : ∀ k, asyncContractionIter ℳ 0 0 lam f₀ k = f₀ := fun k ↦ by
    induction k with
    | zero => exact asyncContractionIter_zero _ _ _ _ _
    | succ k ih => ext y; rw [asyncContractionIter_succ_apply, ih]; simp [ℳ, f₀]
  refine ⟨ℳ, f₀, lam, fun _ _ _ _ ↦ min_le_right _ _, ?_, ?_,
    fun k _ ↦ h1_mem k, fun _ ↦ isRobbinsMonroStepSize_one_div_succ.not_summable,
    fun _ ↦ isRobbinsMonroStepSize_one_div_succ.summable_sq, hconst_iter, ?_⟩
  · intro η f _
    simp only [one_mul, zero_mul, add_zero, zero_sub]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg (-f))).mpr fun y ↦ ?_
    have hle : |-min (f y) 0| ≤ |-f y| := by
      rcases le_total (f y) 0 with hfy | hfy
      · rw [min_eq_left hfy]
      · rw [min_eq_right hfy]; simp
    exact hle.trans (norm_le_pi_norm (-f) y)
  · intro ρ β h
    have h0 : ∀ y : Bool, (0 : Bool → ℝ) y ∈ Set.Icc 0 1 :=
      fun _ ↦ ⟨le_rfl, zero_le_one⟩
    have hpos0 : (f₀ - 0)⁺ = 0 := by ext y; change max (f₀ y - 0) 0 = 0; simp [f₀]
    have hnorm_f0 : ‖(0 : Bool → ℝ) - f₀‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [f₀]) ?_
      calc (1 : ℝ) = ‖((0 : Bool → ℝ) - f₀) true‖ := by simp [f₀]
        _ ≤ ‖(0 : Bool → ℝ) - f₀‖ := norm_le_pi_norm _ true
    have hnorm_lhs : ‖(0 : Bool → ℝ) - ℳ 0 f₀‖ = 1 := by
      rw [show ℳ 0 f₀ = f₀ by ext y; simp [ℳ, f₀], hnorm_f0]
    have hle := h.norm_sub_le 0 f₀ h0
    rw [hpos0, norm_zero, mul_zero, add_zero, add_zero, hnorm_f0, hnorm_lhs, mul_one] at hle
    linarith [h.ρ_lt_one]
  · intro htend
    have htrue := tendsto_pi_nhds.mp htend true
    simp only [hconst_iter, f₀, Pi.zero_apply] at htrue
    have heq : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htrue
    norm_num at heq

/-- **Negative sharpness witness (summable step sizes) on `Bool`**:
for the summable geometric step-size sequence `θ k ω = (1 / 2) ^ (k + 1)` (which satisfies
`θ k ω ∈ [0, 1]` and `Summable ((θ · ω)^2)` with zero noise `ζ = 0`), the damped recursion
`Z (k + 1) = (1 - θ k) * Z k` starting from `Z 0 = 1` satisfies `1 / 4 ≤ Z k ω` for all `k` and
`ω`, and therefore fails to converge to `0` on `Bool`. -/
theorem exists_summable_step_random_robbinsMonro_not_tendsto_zero :
    ∃ (μ : Measure Bool) (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z θ : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      StronglyMeasurable[𝒢 0] (Z 0) ∧
      StronglyAdapted 𝒢 θ ∧
      (∀ k ω, θ k ω = (1 / 2 : ℝ) ^ (k + 1)) ∧
      (∀ k ω, θ k ω ∈ Set.Icc 0 1) ∧
      (∀ ω, Summable (fun k ↦ θ k ω)) ∧
      (∀ ω, Summable (fun k ↦ (θ k ω) ^ 2)) ∧
      (∀ k ω, Z (k + 1) ω =
        (1 - θ k ω) * Z k ω + θ k ω * (0 : ℕ → Bool → ℝ) (k + 1) ω) ∧
      (∀ k ω, (1 / 4 : ℝ) ≤ Z k ω) ∧
      ¬ ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω) atTop (𝓝 0) := by
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    Filtration.const ℕ ⊤ le_rfl
  let θ : ℕ → Bool → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ (k + 1)
  let Z : ℕ → Bool → ℝ := fun k _ ↦
    Nat.recOn k (1 : ℝ) fun m zm ↦ (1 - (1 / 2 : ℝ) ^ (m + 1)) * zm
  have hθ_mem : ∀ k ω, θ k ω ∈ Set.Icc 0 1 := fun k _ ↦
    ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hθ_sum : ∀ ω : Bool, Summable (fun k ↦ θ k ω) := fun ω ↦ by
    have heq : (fun k : ℕ ↦ θ k ω) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
      funext fun k ↦ by dsimp [θ]; ring
    rw [heq]
    exact summable_geometric_two.mul_left _
  have hθ_sq : ∀ ω : Bool, Summable (fun k ↦ (θ k ω) ^ 2) := fun ω ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hθ_sum ω)
    nlinarith [(hθ_mem k ω).1, (hθ_mem k ω).2]
  have hZ_succ_lb : ∀ m ω, (1 / 4 : ℝ) + (1 / 2 : ℝ) ^ (m + 2) ≤ Z (m + 1) ω :=
    fun m ω ↦ by
    induction m with
    | zero =>
      change (1 / 4 : ℝ) + (1 / 2 : ℝ) ^ 2 ≤ (1 - (1 / 2 : ℝ) ^ 1) * 1; norm_num
    | succ m ih =>
      change (1 / 4 : ℝ) + (1 / 2 : ℝ) ^ (m + 3) ≤
        (1 - (1 / 2 : ℝ) ^ (m + 2)) * Z (m + 1) ω
      set x : ℝ := (1 / 2 : ℝ) ^ (m + 2)
      have hx0 : 0 ≤ x := by positivity
      have hx4 : x ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ (m + 2)
            ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      have hmul : (1 - x) * ((1 / 4 : ℝ) + x) ≤ (1 - x) * Z (m + 1) ω :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      rw [show (1 / 2 : ℝ) ^ (m + 3) = (1 / 2 : ℝ) * x by dsimp [x]; ring]
      nlinarith
  have hZ_lb : ∀ k ω, (1 / 4 : ℝ) ≤ Z k ω := fun k ω ↦ by
    cases k with
    | zero => change (1 / 4 : ℝ) ≤ 1; norm_num
    | succ m => linarith [hZ_succ_lb m ω, (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 2))]
  refine ⟨witnessFairCoin, 𝒢, Z, θ, inferInstance, stronglyMeasurable_const,
    fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ rfl, hθ_mem, hθ_sum, hθ_sq,
    fun k ω ↦ by simp [Z, θ], hZ_lb, ?_⟩
  intro hae
  have hfalse : ∀ᵐ _ ∂witnessFairCoin, False := by
    filter_upwards [hae] with ω hω
    have hle : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto' hω (fun k ↦ hZ_lb k ω)
    norm_num at hle
  exact NeZero.ne witnessFairCoin (by simpa using hfalse)

/-- Non-vacuity and non-tautology separation for `ProbabilityTheory.IsOneSidedAsyncContraction` on
the nontrivial finite type `Bool`. -/
theorem exists_isOneSidedAsyncContraction_and_not_isOneSidedAsyncContraction :
    (∃ (ℳ : (Bool → ℝ) → (Bool → ℝ) → (Bool → ℝ))
      (fStar : Bool → ℝ) (ρ β : ℝ), IsOneSidedAsyncContraction ℳ fStar ρ β) ∧
    (∃ (ℳ' : (Bool → ℝ) → (Bool → ℝ) → (Bool → ℝ))
      (fStar' : Bool → ℝ) (ρ' β' : ℝ), ¬ IsOneSidedAsyncContraction ℳ' fStar' ρ' β') :=
  ⟨⟨witnessAsyncOp, witnessTarget, 1 / 2, 2, isOneSidedAsyncContraction_witnessAsyncOp⟩,
    ⟨fun _ f y ↦ min (f y) 0, 0, 1, 0, fun h ↦ by linarith [h.ρ_lt_one]⟩⟩

end Witnesses

end ProbabilityTheory
