module

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Composition.MapComap

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Roberts–Rosenthal De-Initializing Reduction and Exact Affine Weighted Geometric Ergodicity

This module extends `PaperLib.Probability.MarkovProcess.WeightedErgodicity` with two reusable
tools for deterministic-scan Gibbs samplers and multi-block Markov kernels:

1. **Exact Hairer–Mattingly affine-weight convergence**
   (`ProbabilityTheory.weightedTVDist_pow_invariant_one_add_mul_le`): for a Markov kernel `κ`
   satisfying Foster–Lyapunov drift `∫ V ∂(κ x) ≤ γ * V x + K` (`γ ∈ [0, 1)`, `K ≥ 0`) and
   small-set Doeblin minorization `IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν`
   (`R > 2 * K / (1 - γ)`, `α > 0`), any `κ`-invariant probability measure `π` is unique, has
   `Integrable V π` with `∫ V ∂π ≤ K / (1 - γ)`, and satisfies the exact Hairer–Mattingly bound
   $$\mathrm{weightedTVDist}(1 + M_0 V, \kappa^t(x, \cdot), \pi)
     \le \left(2 + M_0 V(x) + M_0 \int V \, d\pi\right) \rho^t$$
   together with total-variation exponential convergence `tvDist ((κ ^ t) x) π ≤ ...` and
   pointwise integrable observable bounds `|∫ φ d((κ ^ t) x) - ∫ φ dπ| ≤ ...`.
2. **Roberts–Rosenthal de-initializing reduction** (Roberts–Rosenthal 2001, Example 3.6):
   for a product-space Markov kernel `κ = P₀.comap Prod.fst measurable_fst` whose transition law
   depends only on the first coordinate `S₁`, `(κ ^ (t + 1)) (x, σ) = (P₀ ∘ₖ (P₀.fst ^ t)) x`, and
   drift plus small-set minorization on `(P₀, V₀)` lift directly to `κ` on `S₁ × S₂` with an
   `S₂`-independent prefactor `2 + M₀ * V₀ x + M₀ * ∫ (V₀ ∘ Prod.fst) dπ`.

## Main declarations

* `ProbabilityTheory.weightedTVDist_pow_invariant_one_add_mul_le`: exact Hairer–Mattingly
  `(1 + M₀ * V)`-weighted geometric ergodicity, `tvDist` bound, and stationary uniqueness.
* `ProbabilityTheory.Kernel.pow_comap_fst_succ`: Roberts–Rosenthal iterate factorization
  `((P₀.comap Prod.fst measurable_fst) ^ (t + 1)) (x, σ) = (P₀ ∘ₖ (P₀.fst ^ t)) x`.
* `ProbabilityTheory.IsSmallSetDoeblinMinorized.comap_fst`: pullback of small-set Doeblin
  minorization along `Prod.fst`.
* `ProbabilityTheory.deinitializing_geometric_ergodicity_of_comap_fst`: Roberts–Rosenthal
  de-initializing Hairer–Mattingly geometric ergodicity theorem on `S₁ × S₂`.

## References

* Austin Brown, *Geometric ergodicity of Gibbs samplers for Bayesian error-in-variable
  regression*, arXiv:2209.08301 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

/-! ### 1. Exact Affine-Weight Hairer–Mattingly Geometric Ergodicity -/

section ExactAffineWeight

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_pow_of_drift {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K) :
    ∀ (t : ℕ) (x : S), Integrable V ((κ ^ t) x)
  | 0, x => by
      have h0 : (κ ^ 0 : Kernel S S) x = Measure.dirac x := by
        simp [Kernel.one_def, Kernel.id_apply]
      rw [h0]
      exact integrable_dirac' hV.stronglyMeasurable (by simp)
  | t + 1, x => by
      have hstep : (κ ^ (t + 1) : Kernel S S) x = κ ∘ₘ ((κ ^ t) x) := by
        rw [pow_succ']
        exact Kernel.comp_apply κ (κ ^ t) x
      rw [hstep]
      have ih := integrable_pow_of_drift hV hV0 hdrift t x
      refine (Measure.integrable_comp_iff hV.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun y ↦ (hdrift y).1, ?_⟩
      have hsm : AEStronglyMeasurable (fun y ↦ ∫ z, ‖V z‖ ∂κ y) ((κ ^ t) x) :=
        hV.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      refine ((ih.const_mul γ).add (integrable_const K)).mono' hsm (ae_of_all _ fun y ↦ ?_)
      have hnorm_eq : (∫ z, ‖V z‖ ∂κ y) = ∫ z, V z ∂κ y :=
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hV0 z)])
      rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg (integral_nonneg hV0)]
      exact (hdrift y).2

private lemma weightedTVDist_pow_le_of_contraction {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K β₀ ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hcontr : ∀ (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable V μ₁ → Integrable V μ₂ →
      weightedTVDist (fun y ↦ 1 + β₀ * V y) (μ₁.bind κ) (μ₂.bind κ) ≤
        ρ * weightedTVDist (fun y ↦ 1 + β₀ * V y) μ₁ μ₂)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hVπ : Integrable V π) :
    ∀ (t : ℕ) (x : S),
      weightedTVDist (fun y ↦ 1 + β₀ * V y) ((κ ^ t) x) π ≤
        ρ ^ t * weightedTVDist (fun y ↦ 1 + β₀ * V y) (Measure.dirac x) π
  | 0, x => by
      have h0 : (κ ^ 0 : Kernel S S) x = Measure.dirac x := by
        simp [Kernel.one_def, Kernel.id_apply]
      rw [h0, pow_zero, one_mul]
  | t + 1, x => by
      have ih := weightedTVDist_pow_le_of_contraction hV hV0 hρ0 hdrift hcontr hπ hVπ t x
      have hVt : Integrable V ((κ ^ t) x) := integrable_pow_of_drift hV hV0 hdrift t x
      have hstep_x : ((κ ^ t) x).bind κ = (κ ^ (t + 1)) x := by
        rw [pow_succ']
        exact (Kernel.comp_apply κ (κ ^ t) x).symm
      have hstep_π : π.bind κ = π := hπ.def
      have h1 := hcontr ((κ ^ t) x) π hVt hVπ
      rw [hstep_x, hstep_π] at h1
      calc weightedTVDist (fun y ↦ 1 + β₀ * V y) ((κ ^ (t + 1)) x) π
          ≤ ρ * weightedTVDist (fun y ↦ 1 + β₀ * V y) ((κ ^ t) x) π := h1
        _ ≤ ρ * (ρ ^ t * weightedTVDist (fun y ↦ 1 + β₀ * V y) (Measure.dirac x) π) :=
            mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (t + 1) * weightedTVDist (fun y ↦ 1 + β₀ * V y) (Measure.dirac x) π := by
            rw [pow_succ', mul_assoc]

/-- **Exact affine-weight Hairer–Mattingly geometric ergodicity**: under Foster–Lyapunov drift
`∫ V ∂(κ x) ≤ γ * V x + K` (`γ ∈ [0, 1)`, `K ≥ 0`) and small-set Doeblin minorization on
`{x | V x ≤ R}` (`R > 2 * K / (1 - γ)`, `α > 0`), any `κ`-invariant probability measure `π` has
`Integrable V π` with `∫ V ∂π ≤ K / (1 - γ)`, is the unique `κ`-invariant probability measure, and
admits `M₀ > 0` and `ρ ∈ (0, 1)` such that `weightedTVDist (1 + M₀ * V) ((κ ^ t) x) π`,
`tvDist ((κ ^ t) x) π`, and `|∫ φ d((κ ^ t) x) - ∫ φ dπ|` (for measurable `|φ| ≤ 1 + M₀ * V`) are
all bounded by `(2 + M₀ * V x + M₀ * ∫ V ∂π) * ρ ^ t`. -/
theorem weightedTVDist_pow_invariant_one_add_mul_le {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Integrable V π ∧
      ∫ z, V z ∂π ≤ K / (1 - γ) ∧
      (∀ (π' : Measure S) [IsProbabilityMeasure π'], κ.Invariant π' → π' = π) ∧
      ∃ M₀ > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (t : ℕ) (x : S),
        weightedTVDist (fun y ↦ 1 + M₀ * V y) ((κ ^ t) x) π ≤
          (2 + M₀ * V x + M₀ * ∫ z, V z ∂π) * ρ ^ t ∧
        tvDist ((κ ^ t) x) π ≤
          (2 + M₀ * V x + M₀ * ∫ z, V z ∂π) * ρ ^ t ∧
        ∀ (φ : S → ℝ), Measurable φ → (∀ u, |φ u| ≤ 1 + M₀ * V u) →
          Integrable φ ((κ ^ t) x) ∧ Integrable φ π ∧
            |∫ u, φ u ∂((κ ^ t) x) - ∫ v, φ v ∂π| ≤
              (2 + M₀ * V x + M₀ * ∫ z, V z ∂π) * ρ ^ t := by
  obtain ⟨hVπ, hVπ_le⟩ :=
    integrable_and_integral_le_of_drift_invariant hV hV0 hγ1 hK0 hdrift hπ
  have hne : Nonempty S := nonempty_of_isProbabilityMeasure π
  obtain ⟨π₀, -, hπ₀_uniq⟩ :=
    existsUnique_invariant_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  have huniq : ∀ (π' : Measure S) [IsProbabilityMeasure π'], κ.Invariant π' → π' = π :=
    fun π' hprob' hinv' ↦
      (hπ₀_uniq π' ⟨hprob', hinv'⟩).trans (hπ₀_uniq π ⟨inferInstance, hπ⟩).symm
  obtain ⟨M₀, hM₀, ρ, ⟨hρ0, hρ1⟩, hcontr⟩ :=
    weightedTVDist_comp_contraction_of_drift_minorization hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  refine ⟨hVπ, hVπ_le, huniq, M₀, hM₀, ρ, ⟨hρ0, hρ1⟩, fun t x ↦ ?_⟩
  let W : S → ℝ := fun y ↦ 1 + M₀ * V y
  have hW1 : ∀ y, 1 ≤ W y := fun y ↦ by dsimp [W]; linarith [mul_nonneg hM₀.le (hV0 y)]
  have hW0 : ∀ y, 0 ≤ W y := fun y ↦ zero_le_one.trans (hW1 y)
  have hVt : Integrable V ((κ ^ t) x) := integrable_pow_of_drift hV hV0 hdrift t x
  have hWt : Integrable W ((κ ^ t) x) := (integrable_const 1).add (hVt.const_mul M₀)
  have hWπ : Integrable W π := (integrable_const 1).add (hVπ.const_mul M₀)
  have hVdir : Integrable V (Measure.dirac x) :=
    integrable_dirac' hV.stronglyMeasurable (by simp)
  have hWdir : Integrable W (Measure.dirac x) := (integrable_const 1).add (hVdir.const_mul M₀)
  have hinit : weightedTVDist W (Measure.dirac x) π ≤ 2 + M₀ * V x + M₀ * ∫ z, V z ∂π := by
    refine (weightedTVDist_le_add_integral hW0 hWdir hWπ).trans_eq ?_
    have hWsm : StronglyMeasurable W :=
      (measurable_const.add (hV.const_mul M₀)).stronglyMeasurable
    rw [integral_dirac' W x hWsm,
      show ∫ y, W y ∂π = ∫ y, (1 + M₀ * V y) ∂π from rfl,
      integral_add (integrable_const 1) (hVπ.const_mul M₀),
      integral_const, integral_const_mul, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul]
    dsimp [W]
    ring
  have hpow := weightedTVDist_pow_le_of_contraction hV hV0 hρ0.le hdrift hcontr hπ hVπ t x
  have hw_le : weightedTVDist W ((κ ^ t) x) π ≤
      (2 + M₀ * V x + M₀ * ∫ z, V z ∂π) * ρ ^ t := by
    calc weightedTVDist W ((κ ^ t) x) π
        ≤ ρ ^ t * weightedTVDist W (Measure.dirac x) π := hpow
      _ ≤ ρ ^ t * (2 + M₀ * V x + M₀ * ∫ z, V z ∂π) :=
          mul_le_mul_of_nonneg_left hinit (pow_nonneg hρ0.le t)
      _ = (2 + M₀ * V x + M₀ * ∫ z, V z ∂π) * ρ ^ t := mul_comm _ _
  have htv_le : tvDist ((κ ^ t) x) π ≤ (2 + M₀ * V x + M₀ * ∫ z, V z ∂π) * ρ ^ t :=
    (tvDist_le_weightedTVDist hW1 hWt hWπ).trans hw_le
  refine ⟨hw_le, htv_le, fun φ hφm hφb ↦ ?_⟩
  have hφt : Integrable φ ((κ ^ t) x) :=
    hWt.mono' hφm.aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]; exact hφb u)
  have hφπ : Integrable φ π :=
    hWπ.mono' hφm.aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]; exact hφb u)
  exact ⟨hφt, hφπ, (abs_integral_sub_le_weightedTVDist hWt hWπ hφm hφb).trans hw_le⟩

end ExactAffineWeight

/-! ### 2. Roberts–Rosenthal De-Initializing Reduction -/

section DeinitializingReduction

variable {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]

/-- **Roberts–Rosenthal iterate factorization**: if `κ = P₀.comap Prod.fst measurable_fst` depends
only on the first coordinate `S₁`, then for every `t : ℕ` and `(x, σ) : S₁ × S₂`,
`(κ ^ (t + 1)) (x, σ) = (P₀ ∘ₖ (P₀.fst ^ t)) x`. -/
theorem Kernel.pow_comap_fst_succ (P₀ : Kernel S₁ (S₁ × S₂)) (t : ℕ)
    (x : S₁) (σ : S₂) :
    ((P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst) ^ (t + 1)) (x, σ) =
      (P₀ ∘ₖ (P₀.fst ^ t)) x := by
  let P : Kernel (S₁ × S₂) (S₁ × S₂) := P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst
  induction t generalizing x σ with
  | zero =>
    simp [Kernel.one_def, Kernel.comap_apply]
  | succ t ih =>
    have hpowP : (P ^ (t + 2) : Kernel (S₁ × S₂) (S₁ × S₂)) = (P ^ (t + 1)) ∘ₖ P := by
      simpa only [pow_one] using Kernel.pow_add P (t + 1) 1
    have hpowFst : (P₀.fst ^ (t + 1) : Kernel S₁ S₁) = (P₀.fst ^ t) ∘ₖ P₀.fst := by
      simpa only [pow_one] using Kernel.pow_add P₀.fst t 1
    ext A hA
    rw [hpowP, Kernel.comp_apply' _ _ _ hA]
    have hinner : ∀ z : S₁ × S₂, (P ^ (t + 1)) z A = (P₀ ∘ₖ (P₀.fst ^ t)) z.1 A := fun z ↦ by
      rw [ih z.1 z.2]
    have hP_eq : P (x, σ) = P₀ x := Kernel.comap_apply P₀ measurable_fst (x, σ)
    rw [hP_eq]
    simp_rw [hinner]
    rw [← Kernel.lintegral_fst P₀ x (Kernel.measurable_coe _ hA), hpowFst, ← Kernel.comp_assoc,
      Kernel.comp_apply' _ _ _ hA]

/-- Pulling back small-set Doeblin minorization along `Prod.fst` from a first-coordinate kernel
`P₀ : Kernel S₁ (S₁ × S₂)`. -/
theorem IsSmallSetDoeblinMinorized.comap_fst {P₀ : Kernel S₁ (S₁ × S₂)} {C : Set S₁} {α : ℝ}
    {ν : Measure (S₁ × S₂)} (hmin : IsSmallSetDoeblinMinorized P₀ C α ν) :
    IsSmallSetDoeblinMinorized (P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst)
      {z : S₁ × S₂ | z.1 ∈ C} α ν :=
  isSmallSetDoeblinMinorized_iff.mpr ⟨hmin.eps_nonneg, hmin.isProbabilityMeasure, fun z hz _ hB ↦ by
    simpa only [Kernel.comap_apply] using hmin.le_apply hz hB⟩

/-- **Roberts–Rosenthal de-initializing Hairer–Mattingly theorem**: given a Markov kernel
`P₀ : Kernel S₁ (S₁ × S₂)` whose lifted kernel `P = P₀.comap Prod.fst measurable_fst` admits a
stationary probability measure `π`, first-coordinate Foster–Lyapunov drift
`∫ z, V₀ z.1 ∂(P₀ x) ≤ γ * V₀ x + K` (`γ ∈ [0, 1)`, `K ≥ 0`), and small-set Doeblin minorization
on `{x | V₀ x ≤ R}` (`R > 2 * K / (1 - γ)`, `α > 0`), `V₀ ∘ Prod.fst` is `π`-integrable with
`∫ z, V₀ z.1 ∂π ≤ K / (1 - γ)`, `π` is the unique `P`-invariant probability measure, and `(P ^ t)
(x, σ)` converges to `π` in `weightedTVDist (1 + M₀ * (V₀ ∘ Prod.fst))`, in `tvDist`, and on all
measurable observables `|φ| ≤ 1 + M₀ * (V₀ ∘ Prod.fst)` at geometric rate `ρ ∈ (0, 1)` with an
`σ`-independent prefactor `2 + M₀ * V₀ x + M₀ * ∫ z, V₀ z.1 ∂π`. -/
theorem deinitializing_geometric_ergodicity_of_comap_fst {P₀ : Kernel S₁ (S₁ × S₂)}
    [IsMarkovKernel P₀] {V₀ : S₁ → ℝ} {γ K R α : ℝ} {ν : Measure (S₁ × S₂)}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hV₀_meas : Measurable V₀) (hV₀_nn : ∀ x, 0 ≤ V₀ x)
    (hdrift : ∀ x, Integrable (fun z : S₁ × S₂ ↦ V₀ z.1) (P₀ x) ∧
      ∫ z : S₁ × S₂, V₀ z.1 ∂(P₀ x) ≤ γ * V₀ x + K)
    (hα0 : 0 < α) (hR : 2 * K / (1 - γ) < R)
    (hmin : IsSmallSetDoeblinMinorized P₀ {x | V₀ x ≤ R} α ν)
    {π : Measure (S₁ × S₂)} [IsProbabilityMeasure π]
    (hπ : (P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst).Invariant π) :
    Integrable (fun z : S₁ × S₂ ↦ V₀ z.1) π ∧
      ∫ z : S₁ × S₂, V₀ z.1 ∂π ≤ K / (1 - γ) ∧
      (∀ (π' : Measure (S₁ × S₂)) [IsProbabilityMeasure π'],
        (P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst).Invariant π' → π' = π) ∧
      ∃ M₀ > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (t : ℕ) (x : S₁) (σ : S₂),
        weightedTVDist (fun u : S₁ × S₂ ↦ 1 + M₀ * V₀ u.1)
            (((P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst) ^ t) (x, σ)) π ≤
          (2 + M₀ * V₀ x + M₀ * ∫ z, V₀ z.1 ∂π) * ρ ^ t ∧
        tvDist (((P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst) ^ t) (x, σ)) π ≤
          (2 + M₀ * V₀ x + M₀ * ∫ z, V₀ z.1 ∂π) * ρ ^ t ∧
        ∀ (φ : S₁ × S₂ → ℝ), Measurable φ → (∀ u, |φ u| ≤ 1 + M₀ * V₀ u.1) →
          Integrable φ (((P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst) ^ t) (x, σ)) ∧
            Integrable φ π ∧
            |∫ u, φ u ∂(((P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst) ^ t) (x, σ)) -
                ∫ v, φ v ∂π| ≤
              (2 + M₀ * V₀ x + M₀ * ∫ z, V₀ z.1 ∂π) * ρ ^ t := by
  let P : Kernel (S₁ × S₂) (S₁ × S₂) := P₀.comap (Prod.fst : S₁ × S₂ → S₁) measurable_fst
  have hdrift' : ∀ z : S₁ × S₂, Integrable (fun u : S₁ × S₂ ↦ V₀ u.1) (P z) ∧
      ∫ u : S₁ × S₂, V₀ u.1 ∂(P z) ≤ γ * V₀ z.1 + K := fun z ↦ by
    simpa only [P, Kernel.comap_apply] using hdrift z.1
  have hmin' : IsSmallSetDoeblinMinorized P {z : S₁ × S₂ | V₀ z.1 ≤ R} α ν := hmin.comap_fst
  obtain ⟨hint, hbd, huniq, M₀, hM₀, ρ, hρ, hconv⟩ :=
    weightedTVDist_pow_invariant_one_add_mul_le (hV₀_meas.comp measurable_fst)
      (fun z ↦ hV₀_nn z.1) hγ0 hγ1 hK0 hR hα0 hdrift' hmin' hπ
  exact ⟨hint, hbd, huniq, M₀, hM₀, ρ, hρ, fun t x σ ↦ hconv t (x, σ)⟩

end DeinitializingReduction

end ProbabilityTheory
