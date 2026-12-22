module

public import PaperLib.Probability.Coupling.PseudoMinorization
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.MonteCarlo.Ergodicity
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Density-Minorized Markov Kernels, Discrete Poisson Equation, and Doeblin CLT

Uniform geometric ergodicity, stationary density balance equations, the discrete Poisson equation
via Neumann series, asymptotic variance and its coboundary characterization, and the Central Limit
Theorem for multi-step Doeblin-minorized Markov kernels on arbitrary measurable spaces `(E, ℰ)`.

## Main declarations

1. **Density-minorized Markov kernels**: iterated densities `iteratedDensity`, global `n₀`-step
   minorization `IsDoeblinMinorized (κ ^ n₀)`, unique invariant probability measure `π`, canonical
   densities `invariantDensityENNReal` and `invariantDensity` (balance equation and uniform lower
   bound `ε ≤ ψ`), and uniform exponential TV convergence.
2. **Real Markov operator and discrete Poisson equation**: `Kernel.integralOp`, geometric decay of
   centered iterates, and the Neumann-series `Kernel.poissonSolution` solving
   `g - κ.integralOp g = f - ∫ f dπ`.
3. **Asymptotic variance and Markov chain CLT**: `Kernel.asymptoticVariance`, coboundary
   characterization, strict positivity
   (`Kernel.asymptoticVariance_pos_of_oneStep_density_minorized`,
   `Kernel.asymptoticVariance_pos_indicator_of_density_minorized`), `L¹` Cesàro LLN, and
   `TendstoInDistribution` to `gaussianReal 0 v` (`Finset.range n` and `Finset.Icc 1 n`).
4. **Non-vacuity and sharpness witnesses on `Bool`**: `witness_doeblinCLT_pos_bool` and
   `witness_doeblinCLT_neg_swap_bool`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Density-Minorized Markov Kernels, Stationary Densities, and Exponential Mixing -/

section DensityMinorization

variable {E : Type*} [MeasurableSpace E]

/-- **Iterated transition density** of a nonnegative measurable kernel density `k : E → E → ℝ≥0∞`
with respect to a reference measure `μ`: index `m` gives the `(m + 1)`-step transition density. -/
def iteratedDensity (μ : Measure E) (k : E → E → ℝ≥0∞) : ℕ → E → E → ℝ≥0∞
  | 0, x, y => k x y
  | m + 1, x, y => ∫⁻ z, iteratedDensity μ k m x z * k z y ∂μ

@[simp, grind =]
theorem iteratedDensity_zero (μ : Measure E) (k : E → E → ℝ≥0∞) (x y : E) :
    iteratedDensity μ k 0 x y = k x y := by rfl

@[simp, grind =]
theorem iteratedDensity_succ (μ : Measure E) (k : E → E → ℝ≥0∞) (m : ℕ) (x y : E) :
    iteratedDensity μ k (m + 1) x y = ∫⁻ z, iteratedDensity μ k m x z * k z y ∂μ := by rfl

/-- Product measurability of every iterated transition density `iteratedDensity μ k m`. -/
theorem measurable_iteratedDensity {μ : Measure E} [SFinite μ] {k : E → E → ℝ≥0∞}
    (hk : Measurable (Function.uncurry k)) (m : ℕ) :
    Measurable (Function.uncurry (iteratedDensity μ k m)) := by
  induction m with
  | zero => exact hk
  | succ m ih =>
    have hprod : Measurable (fun p : (E × E) × E ↦
        iteratedDensity μ k m p.1.1 p.2 * k p.2 p.1.2) :=
      (ih.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hk.comp (measurable_snd.prodMk measurable_fst.snd))
    exact hprod.lintegral_prod_right'

/-- If `κ x = μ.withDensity (k x)` for every `x`, then `(κ ^ (m + 1)) x` has density
`iteratedDensity μ k m x` with respect to `μ`. -/
theorem pow_succ_eq_withDensity_iteratedDensity {μ : Measure E} [SFinite μ] {κ : Kernel E E}
    {k : E → E → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    (hκ : ∀ x, κ x = μ.withDensity (k x)) (m : ℕ) (x : E) :
    (κ ^ (m + 1)) x = μ.withDensity (iteratedDensity μ k m x) := by
  induction m with
  | zero =>
    have h0 : iteratedDensity μ k 0 x = k x := funext fun y ↦ iteratedDensity_zero μ k x y
    rw [zero_add, pow_one, h0, hκ x]
  | succ m ih =>
    ext B hB
    have hm := measurable_iteratedDensity (μ := μ) hk m
    have hmx : Measurable (iteratedDensity μ k m x) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have hpow : (κ ^ (m + 2) : Kernel E E) = κ ∘ₖ (κ ^ (m + 1)) := by
      rw [show m + 2 = 1 + (m + 1) by omega, Kernel.pow_add, pow_one]
    rw [hpow, Kernel.comp_apply' _ _ _ hB, ih,
      lintegral_withDensity_eq_lintegral_mul _ hmx (κ.measurable_coe hB),
      withDensity_apply _ hB]
    have hrew : ∀ z, iteratedDensity μ k m x z * κ z B =
        ∫⁻ y in B, iteratedDensity μ k m x z * k z y ∂μ := fun z ↦ by
      have hkz : Measurable (k z) := hk.comp (measurable_const.prodMk measurable_id)
      rw [hκ z, withDensity_apply _ hB, ← lintegral_const_mul _ hkz]
    simp_rw [Pi.mul_apply, hrew]
    exact (lintegral_lintegral_swap
      ((hm.comp (measurable_const.prodMk measurable_fst)).mul hk).aemeasurable).trans
      (setLIntegral_congr_fun hB fun y _ ↦ (iteratedDensity_succ μ k m x y).symm)

/-- **Density minorization implies global Doeblin minorization**: if `μ` is finite nonzero and
`(κ ^ n₀) x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y))` with `ε ≤ K x y` everywhere
(`0 ≤ ε`), then `κ ^ n₀` satisfies global Doeblin minorization with weight
`ε * (μ Set.univ).toReal` and normalized reference measure `(μ Set.univ)⁻¹ • μ`. -/
theorem isDoeblinMinorized_of_density_lower_bound {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {κ : Kernel E E} {n₀ : ℕ} {K : E → E → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hκ : ∀ x, (κ ^ n₀) x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y)))
    (hK_ge : ∀ x y, ε ≤ K x y) :
    IsDoeblinMinorized (κ ^ n₀) (ε * (μ Set.univ).toReal) ((μ Set.univ)⁻¹ • μ) := by
  have hμ_pos : μ Set.univ ≠ 0 := by rwa [ne_eq, Measure.measure_univ_eq_zero]
  have hμ_top : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  have hprob : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_pos hμ_top]⟩
  refine isDoeblinMinorized_iff.mpr ⟨mul_nonneg hε ENNReal.toReal_nonneg, hprob, fun x B hB ↦ ?_⟩
  rw [hκ x, withDensity_apply _ hB, _root_.smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul hε, ENNReal.ofReal_toReal hμ_top, mul_assoc, ← mul_assoc (μ Set.univ),
    ENNReal.mul_inv_cancel hμ_pos hμ_top, one_mul, ← setLIntegral_const]
  exact setLIntegral_mono' hB fun y _ ↦ ENNReal.ofReal_le_ofReal (hK_ge x y)

/-- **Existence and uniqueness of invariant probability measure under density minorization**. -/
theorem existsUnique_invariant_of_density_lower_bound {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {κ : Kernel E E} [IsMarkovKernel κ] {n₀ : ℕ} {K : E → E → ℝ} {ε : ℝ}
    (hn₀ : 0 < n₀) (hε : 0 < ε)
    (hκ : ∀ x, (κ ^ n₀) x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y)))
    (hK_ge : ∀ x y, ε ≤ K x y) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ κ.Invariant π := by
  have hμ_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (by rwa [ne_eq, Measure.measure_univ_eq_zero]) (measure_ne_top μ Set.univ)
  have : Nonempty E := by
    by_contra h; rw [not_nonempty_iff] at h; exact hμ (Measure.eq_zero_of_isEmpty μ)
  exact (isDoeblinMinorized_of_density_lower_bound hμ hε.le hκ hK_ge).existsUnique_invariant_pow
    hn₀ (mul_pos hε hμ_pos)

/-- **Canonical `ℝ≥0∞`-valued invariant density** `ψ(x) = ∫⁻ y, ENNReal.ofReal (K y x) ∂π`. -/
def invariantDensityENNReal (π : Measure E) (K : E → E → ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (K y x) ∂π

theorem invariantDensityENNReal_def (π : Measure E) (K : E → E → ℝ) :
    invariantDensityENNReal π K = fun x ↦ ∫⁻ y, ENNReal.ofReal (K y x) ∂π := by rfl

@[simp, grind =] theorem invariantDensityENNReal_apply (π : Measure E) (K : E → E → ℝ) (x : E) :
    invariantDensityENNReal π K x = ∫⁻ y, ENNReal.ofReal (K y x) ∂π := by rfl

/-- **Canonical real-valued invariant density** `(invariantDensityENNReal π K x).toReal`. -/
def invariantDensity (π : Measure E) (K : E → E → ℝ) (x : E) : ℝ :=
  (invariantDensityENNReal π K x).toReal

theorem invariantDensity_def (π : Measure E) (K : E → E → ℝ) :
    invariantDensity π K = fun x ↦ (invariantDensityENNReal π K x).toReal := by rfl

@[simp, grind =] theorem invariantDensity_apply (π : Measure E) (K : E → E → ℝ) (x : E) :
    invariantDensity π K x = (invariantDensityENNReal π K x).toReal := by rfl

theorem invariantDensity_nonneg (π : Measure E) (K : E → E → ℝ) (x : E) :
    0 ≤ invariantDensity π K x := ENNReal.toReal_nonneg

@[fun_prop] theorem measurable_invariantDensityENNReal (π : Measure E) [SFinite π] {K : E → E → ℝ}
    (hK : Measurable (Function.uncurry K)) : Measurable (invariantDensityENNReal π K) :=
  hK.ennreal_ofReal.lintegral_prod_left'

@[fun_prop] theorem measurable_invariantDensity (π : Measure E) [SFinite π] {K : E → E → ℝ}
    (hK : Measurable (Function.uncurry K)) : Measurable (invariantDensity π K) :=
  (measurable_invariantDensityENNReal π hK).ennreal_toReal

/-- If `π` is `κ`-invariant and `κ` has transition density `K` with respect to `μ`, then
`π = μ.withDensity (invariantDensityENNReal π K)`. -/
theorem eq_withDensity_invariantDensityENNReal {μ π : Measure E} [SFinite μ] [SFinite π]
    {κ : Kernel E E} {K : E → E → ℝ} (hπ : κ.Invariant π)
    (hK : Measurable (Function.uncurry K))
    (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y))) :
    π = μ.withDensity (invariantDensityENNReal π K) := by
  ext B hB; conv_lhs => rw [← hπ.def]
  rw [Measure.bind_apply hB κ.aemeasurable, withDensity_apply _ hB]
  simp_rw [show ∀ y, κ y B = ∫⁻ x in B, ENNReal.ofReal (K y x) ∂μ from
    fun y ↦ by rw [hκ y, withDensity_apply _ hB], invariantDensityENNReal_apply]
  exact lintegral_lintegral_swap hK.ennreal_ofReal.aemeasurable

/-- **Everywhere `ℝ≥0∞` stationary balance equation**:
`invariantDensityENNReal π K x = ∫⁻ y, invariantDensityENNReal π K y * ENNReal.ofReal (K y x) ∂μ`.
-/
theorem invariantDensityENNReal_balance {μ π : Measure E} [SFinite μ] [SFinite π]
    {κ : Kernel E E} {K : E → E → ℝ} (hπ : κ.Invariant π) (hK : Measurable (Function.uncurry K))
    (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y))) (x : E) :
    invariantDensityENNReal π K x =
      ∫⁻ y, invariantDensityENNReal π K y * ENNReal.ofReal (K y x) ∂μ := by
  have hKx : Measurable (fun y ↦ ENNReal.ofReal (K y x)) :=
    hK.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
  conv_lhs => rw [invariantDensityENNReal_apply, eq_withDensity_invariantDensityENNReal hπ hK hκ]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_invariantDensityENNReal π hK) hKx

/-- **Everywhere `ℝ≥0∞` lower bound on `invariantDensityENNReal`** from an `(m + 1)`-step iterated
density lower bound. -/
theorem ofReal_le_invariantDensityENNReal_of_iterated {μ π : Measure E} [SFinite μ]
    [IsProbabilityMeasure π] {κ : Kernel E E} {K : E → E → ℝ} {m : ℕ} {ε : ℝ} (hπ : κ.Invariant π)
    (hK : Measurable (Function.uncurry K))
    (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y)))
    (hge : ∀ y x, ENNReal.ofReal ε ≤
      iteratedDensity μ (fun a b ↦ ENNReal.ofReal (K a b)) m y x) (x : E) :
    ENNReal.ofReal ε ≤ invariantDensityENNReal π K x := by
  have hiter : ∀ k x, ∫⁻ y, iteratedDensity μ (fun a b ↦ ENNReal.ofReal (K a b)) k y x ∂π =
      invariantDensityENNReal π K x := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x; simp_rw [iteratedDensity_succ]
      have hm := measurable_iteratedDensity (μ := μ) (k := fun a b ↦ ENNReal.ofReal (K a b))
        hK.ennreal_ofReal k
      rw [lintegral_lintegral_swap (hm.mul
        (hK.ennreal_ofReal.comp (measurable_snd.prodMk measurable_const))).aemeasurable]
      have hc (z : E) : ∫⁻ y, iteratedDensity μ (fun a b ↦ ENNReal.ofReal (K a b)) k y z *
          ENNReal.ofReal (K z x) ∂π = invariantDensityENNReal π K z * ENNReal.ofReal (K z x) := by
        have hmz : Measurable fun y ↦
            iteratedDensity μ (fun a b ↦ ENNReal.ofReal (K a b)) k y z :=
          hm.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_mul_const _ hmz, ih z]
      simp_rw [hc]; exact (invariantDensityENNReal_balance hπ hK hκ x).symm
  rw [← hiter m x]
  exact (by simp : ENNReal.ofReal ε = ∫⁻ _ : E, ENNReal.ofReal ε ∂π).le.trans
    (lintegral_mono fun y ↦ hge y x)

/-- For a probability invariant measure `π`, `invariantDensityENNReal π K` is `μ`-a.e. finite. -/
theorem ae_invariantDensityENNReal_ne_top {μ π : Measure E} [SFinite μ] [IsProbabilityMeasure π]
    {κ : Kernel E E} {K : E → E → ℝ} (hπ : κ.Invariant π) (hK : Measurable (Function.uncurry K))
    (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y))) :
    ∀ᵐ x ∂μ, invariantDensityENNReal π K x ≠ ∞ := by
  have hint : ∫⁻ x, invariantDensityENNReal π K x ∂μ = 1 := by
    have h1 := congrArg (· Set.univ) (eq_withDensity_invariantDensityENNReal hπ hK hκ)
    simpa [withDensity_apply _ .univ] using h1.symm
  exact (ae_lt_top (measurable_invariantDensityENNReal π hK)
    (by rw [hint]; exact ENNReal.one_ne_top)).mono fun _ hx ↦ hx.ne

/-- Representation of `π` using the real-valued density `invariantDensity π K`. -/
theorem eq_withDensity_invariantDensity {μ π : Measure E} [SFinite μ] [IsProbabilityMeasure π]
    {κ : Kernel E E} {K : E → E → ℝ} (hπ : κ.Invariant π) (hK : Measurable (Function.uncurry K))
    (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y))) :
    π = μ.withDensity (fun x ↦ ENNReal.ofReal (invariantDensity π K x)) := by
  conv_lhs => rw [eq_withDensity_invariantDensityENNReal hπ hK hκ]
  exact withDensity_congr_ae <| (ae_invariantDensityENNReal_ne_top hπ hK hκ).mono fun x hx ↦
    (ENNReal.ofReal_toReal hx).symm

/-- `μ`-a.e. lower bound `ε ≤ invariantDensity π K x` under an `(m + 1)`-step iterated density
lower bound. -/
theorem ae_le_invariantDensity_of_iterated {μ π : Measure E} [SFinite μ] [IsProbabilityMeasure π]
    {κ : Kernel E E} {K : E → E → ℝ} {m : ℕ} {ε : ℝ} (hπ : κ.Invariant π)
    (hK : Measurable (Function.uncurry K))
    (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y)))
    (hge : ∀ y x, ENNReal.ofReal ε ≤
      iteratedDensity μ (fun a b ↦ ENNReal.ofReal (K a b)) m y x) :
    ∀ᵐ x ∂μ, ε ≤ invariantDensity π K x := by
  filter_upwards [ae_invariantDensityENNReal_ne_top hπ hK hκ] with x hx
  have h1 := ENNReal.toReal_mono hx (ofReal_le_invariantDensityENNReal_of_iterated hπ hK hκ hge x)
  by_cases hε : 0 ≤ ε
  · rwa [ENNReal.toReal_ofReal hε] at h1
  · linarith [invariantDensity_nonneg π K x]

/-- Pointwise Bochner balance equation at every `x` with `invariantDensityENNReal π K x ≠ ∞`. -/
theorem invariantDensity_balance_of_ne_top {μ π : Measure E} [SFinite μ] [IsProbabilityMeasure π]
    {κ : Kernel E E} {K : E → E → ℝ} (hπ : κ.Invariant π) (hK : Measurable (Function.uncurry K))
    (hK_nn : ∀ y x, 0 ≤ K y x) (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y)))
    {x : E} (hx : invariantDensityENNReal π K x ≠ ∞) :
    invariantDensity π K x = ∫ y, invariantDensity π K y * K y x ∂μ := by
  have hae : ∀ᵐ y ∂μ, ENNReal.ofReal (invariantDensity π K y * K y x) =
      invariantDensityENNReal π K y * ENNReal.ofReal (K y x) :=
    (ae_invariantDensityENNReal_ne_top hπ hK hκ).mono fun y hy ↦ by
      rw [ENNReal.ofReal_mul (invariantDensity_nonneg π K y), invariantDensity_apply,
        ENNReal.ofReal_toReal hy]
  have hlint : ∫⁻ y, ENNReal.ofReal (invariantDensity π K y * K y x) ∂μ =
      invariantDensityENNReal π K x := by
    rw [lintegral_congr_ae hae, ← invariantDensityENNReal_balance hπ hK hκ x]
  have hnn (y : E) : 0 ≤ invariantDensity π K y * K y x :=
    mul_nonneg (invariantDensity_nonneg π K y) (hK_nn y x)
  have hint : Integrable (fun y ↦ invariantDensity π K y * K y x) μ :=
    ⟨((measurable_invariantDensity π hK).mul
        (hK.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_ofReal (.of_forall hnn), hlint]; exact lt_top_iff_ne_top.mpr hx⟩
  have hto := congrArg ENNReal.toReal
    (hlint ▸ ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn))
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn)] at hto; exact hto.symm

/-- `μ`-a.e. Bochner stationary balance equation
`invariantDensity π K x = ∫ y, invariantDensity π K y * K y x ∂μ`. -/
theorem ae_invariantDensity_balance {μ π : Measure E} [SFinite μ] [IsProbabilityMeasure π]
    {κ : Kernel E E} {K : E → E → ℝ} (hπ : κ.Invariant π) (hK : Measurable (Function.uncurry K))
    (hK_nn : ∀ y x, 0 ≤ K y x) (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y))) :
    ∀ᵐ x ∂μ, invariantDensity π K x = ∫ y, invariantDensity π K y * K y x ∂μ :=
  (ae_invariantDensityENNReal_ne_top hπ hK hκ).mono fun _ hx ↦
    invariantDensity_balance_of_ne_top hπ hK hK_nn hκ hx

/-- **Uniform exponential total-variation convergence** under `n₀`-step global Doeblin
minorization: there exist `β₀ > 0` and `β₁ > 0` such that
`tvDist ((κ ^ n) ∘ₘ μ₀) π ≤ β₀ * Real.exp (-β₁ * n)` for all `n : ℕ` and probability measures `μ₀`.
-/
theorem IsDoeblinMinorized.exists_exp_tvDist_pow_comp_invariant_le {κ : Kernel E E}
    [IsMarkovKernel κ] {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π) :
    ∃ β₀ > 0, ∃ β₁ > 0, ∀ (n : ℕ) (μ₀ : Measure E) [IsProbabilityMeasure μ₀],
      tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π ≤ β₀ * Real.exp (-β₁ * n) := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure π
  rcases eq_or_lt_of_le hD.eps_le_one with rfl | hε_lt
  · refine ⟨2 * Real.exp (n₀ : ℝ), by positivity, 1, zero_lt_one, fun n μ₀ _ ↦ ?_⟩
    have htv := hD.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := μ₀) hπ n; rw [sub_self] at htv
    by_cases hn : n₀ ≤ n
    · rw [zero_pow (Nat.div_pos hn hn₀).ne'] at htv
      exact (show tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π ≤ 0 by linarith).trans (by positivity)
    · have hlt : (n : ℝ) < (n₀ : ℝ) := by exact_mod_cast not_le.mp hn
      rw [Nat.div_eq_of_lt (not_le.mp hn), pow_zero] at htv
      have hexp : (1 : ℝ) ≤ Real.exp (n₀ : ℝ) * Real.exp (-1 * (n : ℝ)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      nlinarith
  · have hr_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
    have hlog_neg : Real.log (1 - ε) < 0 := Real.log_neg hr_pos (sub_lt_self 1 hε)
    have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
    refine ⟨2 / (1 - ε), by positivity, -Real.log (1 - ε) / (n₀ : ℝ),
      div_pos (neg_pos.mpr hlog_neg) hn₀_pos, fun n μ₀ _ ↦ ?_⟩
    have htv := hD.tvDist_div_two_pow_comp_invariant_le_of_pow (μ := μ₀) hπ n
    have hdiv_ge : (n : ℝ) / (n₀ : ℝ) - 1 ≤ (n / n₀ : ℕ) := by
      have hreal : (n : ℝ) < (n₀ : ℝ) * ((n / n₀ : ℕ) + 1) := by
        exact_mod_cast (show n < n₀ * (n / n₀ + 1) by
          have := Nat.mod_lt n hn₀; have := Nat.div_add_mod n n₀; linarith)
      rw [sub_le_iff_le_add, div_le_iff₀ hn₀_pos]; linarith
    have hexp_le : (1 - ε) ^ (n / n₀) ≤
        (1 - ε)⁻¹ * Real.exp (-(-Real.log (1 - ε) / n₀) * n) := by
      rw [← Real.rpow_natCast (1 - ε) (n / n₀), Real.rpow_def_of_pos hr_pos,
        show (1 - ε)⁻¹ = Real.exp (-Real.log (1 - ε)) by rw [Real.exp_neg, Real.exp_log hr_pos],
        ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonpos_left hdiv_ge hlog_neg.le
      nlinarith [show -Real.log (1 - ε) + -(-Real.log (1 - ε) / (n₀ : ℝ)) * (n : ℝ) =
        Real.log (1 - ε) * ((n : ℝ) / (n₀ : ℝ) - 1) by ring]
    calc tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₀) π ≤ 2 * (1 - ε) ^ (n / n₀) := by linarith
      _ ≤ 2 * ((1 - ε)⁻¹ * Real.exp (-(-Real.log (1 - ε) / (n₀ : ℝ)) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le zero_le_two
      _ = 2 / (1 - ε) * Real.exp (-(-Real.log (1 - ε) / (n₀ : ℝ)) * (n : ℝ)) := by ring

/-- **Uniform exponential total-variation convergence from every starting state `x : E`**. -/
theorem IsDoeblinMinorized.exists_exp_tvDist_pow_apply_invariant_le {κ : Kernel E E}
    [IsMarkovKernel κ] {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π) :
    ∃ β₀ > 0, ∃ β₁ > 0, ∀ (n : ℕ) (x : E),
      tvDist ((κ ^ n) x) π ≤ β₀ * Real.exp (-β₁ * n) := by
  obtain ⟨β₀, hβ₀, β₁, hβ₁, hbound⟩ := hD.exists_exp_tvDist_pow_comp_invariant_le hn₀ hε hπ
  exact ⟨β₀, hβ₀, β₁, hβ₁, fun n x ↦ by
    simpa only [Measure.dirac_bind (κ ^ n).measurable] using hbound n (Measure.dirac x)⟩

end DensityMinorization

/-! ### 2. Real Markov Integral Operator and Discrete Poisson Equation -/

namespace Kernel

section IntegralOp

variable {E : Type*} [MeasurableSpace E]

/-- **Real Markov transition integral operator** `(κ.integralOp f) x = ∫ y, f y ∂(κ x)`. -/
def integralOp (κ : Kernel E E) (f : E → ℝ) (x : E) : ℝ := ∫ y, f y ∂(κ x)

theorem integralOp_def (κ : Kernel E E) (f : E → ℝ) :
    κ.integralOp f = fun x ↦ ∫ y, f y ∂(κ x) := by rfl

@[simp, grind =] theorem integralOp_apply (κ : Kernel E E) (f : E → ℝ) (x : E) :
    κ.integralOp f x = ∫ y, f y ∂(κ x) := by rfl

@[simp] theorem integralOp_zero (κ : Kernel E E) : κ.integralOp 0 = 0 := by
  ext x; simp [integralOp_apply]

@[simp] theorem integralOp_const (κ : Kernel E E) [IsMarkovKernel κ] (c : ℝ) :
    κ.integralOp (fun _ ↦ c) = fun _ ↦ c := by ext x; simp [integralOp_apply, probReal_univ]

theorem integralOp_const_mul (κ : Kernel E E) (c : ℝ) (f : E → ℝ) (x : E) :
    κ.integralOp (fun y ↦ c * f y) x = c * κ.integralOp f x := integral_const_mul c f

theorem integralOp_add {κ : Kernel E E} {f g : E → ℝ} {x : E}
    (hf : Integrable f (κ x)) (hg : Integrable g (κ x)) :
    κ.integralOp (fun y ↦ f y + g y) x = κ.integralOp f x + κ.integralOp g x := integral_add hf hg

theorem integralOp_sub {κ : Kernel E E} {f g : E → ℝ} {x : E}
    (hf : Integrable f (κ x)) (hg : Integrable g (κ x)) :
    κ.integralOp (fun y ↦ f y - g y) x = κ.integralOp f x - κ.integralOp g x := integral_sub hf hg

@[fun_prop] theorem measurable_integralOp (κ : Kernel E E) {f : E → ℝ}
    (hf : Measurable f) : Measurable (κ.integralOp f) :=
  hf.stronglyMeasurable.integral_kernel.measurable

/-- Uniform `L^∞` contraction of `κ.integralOp` for a Markov kernel `κ`. -/
theorem abs_integralOp_le (κ : Kernel E E) [IsMarkovKernel κ] {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ y, |f y| ≤ M) (x : E) : |κ.integralOp f x| ≤ M := by
  by_cases hint : Integrable f (κ x)
  · calc |∫ y, f y ∂(κ x)| ≤ ∫ y, |f y| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : E, M ∂(κ x) := integral_mono hint.abs (integrable_const M) hf_bdd
      _ = M := by simp [probReal_univ]
  · rw [integralOp_apply, integral_undef hint, abs_zero]; exact hM

private lemma integrable_of_bounded {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} {M : ℝ}
    (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bdd y)

/-- Composition law `((η ∘ₖ κ).integralOp f) x = κ.integralOp (η.integralOp f) x`. -/
theorem integralOp_comp (η κ : Kernel E E) [IsMarkovKernel η] [IsMarkovKernel κ] {f : E → ℝ}
    {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (x : E) :
    (η ∘ₖ κ).integralOp f x = κ.integralOp (η.integralOp f) x :=
  Kernel.integral_comp (integrable_of_bounded hf hf_bdd)

theorem integralOp_pow_zero (κ : Kernel E E) {f : E → ℝ} (hf : Measurable f) (x : E) :
    (κ ^ 0).integralOp f x = f x := by
  rw [pow_zero, Kernel.one_def, integralOp_apply, Kernel.id_apply,
    integral_dirac' f x hf.stronglyMeasurable]

/-- Semigroup step for `integralOp` on powers of a Markov kernel. -/
theorem integralOp_pow_succ (κ : Kernel E E) [IsMarkovKernel κ] {f : E → ℝ} {M : ℝ}
    (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (n : ℕ) (x : E) :
    (κ ^ (n + 1)).integralOp f x = κ.integralOp ((κ ^ n).integralOp f) x := by
  rw [show (κ ^ (n + 1) : Kernel E E) = (κ ^ n) ∘ₖ κ by rw [Kernel.pow_add, pow_one]]
  exact integralOp_comp (κ ^ n) κ hf hf_bdd x

/-- Invariance of `π` gives `∫ x, κ.integralOp f x ∂π = ∫ y, f y ∂π` for bounded measurable `f`. -/
theorem integral_integralOp_eq_of_invariant {κ : Kernel E E} {π : Measure E}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {f : E → ℝ} {M : ℝ} (hf : Measurable f)
    (hf_bdd : ∀ y, |f y| ≤ M) : ∫ x, κ.integralOp f x ∂π = ∫ y, f y ∂π := by
  have hbind := Measure.integral_bind (μ := π) (K := κ) κ.aemeasurable
    (by rw [hπ.def]; exact integrable_of_bounded hf hf_bdd)
  simpa only [hπ.def, integralOp_apply] using hbind.symm

end IntegralOp

section PoissonEquation

variable {E : Type*} [MeasurableSpace E]

/-- **Geometric decay of centered Markov iterates** under `n₀`-step global Doeblin minorization. -/
theorem exists_geom_bound_integralOp_pow_sub_integral {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    ∃ C ≥ 0, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ n x, |(κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x| ≤ C * r ^ n := by
  obtain ⟨β₀, hβ₀, β₁, hβ₁, htv⟩ := hD.exists_exp_tvDist_pow_apply_invariant_le hn₀ hε hπ
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  refine ⟨max M 0 * β₀, by positivity, Real.exp (-β₁), (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ₁), fun n x ↦ ?_⟩
  have hsub : (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x =
      ∫ y, f y ∂((κ ^ n) x) - ∫ z, f z ∂π := by
    rw [integralOp_apply, integral_sub (integrable_of_bounded hf hf_bdd) (integrable_const _)]
    simp [probReal_univ]
  rw [hsub, ← Real.exp_natCast_mul, mul_comm (n : ℝ), mul_assoc]
  exact (abs_integral_sub_integral_le_mul_tvDist hf fun y ↦ (hf_bdd y).trans
    (le_max_left M 0)).trans (mul_le_mul_of_nonneg_left (htv n x) hM0)

/-- **Neumann-series solution of the discrete Poisson equation**:
`g(x) = ∑' n : ℕ, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x`. -/
def poissonSolution (κ : Kernel E E) (π : Measure E) (f : E → ℝ) (x : E) : ℝ :=
  ∑' n : ℕ, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x

theorem poissonSolution_def (κ : Kernel E E) (π : Measure E) (f : E → ℝ) :
    κ.poissonSolution π f =
      fun x ↦ ∑' n : ℕ, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x := by rfl

@[simp, grind =] theorem poissonSolution_apply (κ : Kernel E E) (π : Measure E) (f : E → ℝ)
    (x : E) : κ.poissonSolution π f x =
      ∑' n : ℕ, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x := by rfl

/-- Summability of the Neumann series defining `poissonSolution` at every state `x : E`. -/
theorem summable_integralOp_pow_sub_integral {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (x : E) :
    Summable fun n : ℕ ↦ (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x := by
  obtain ⟨C, _, r, hr0, hr1, hbound⟩ :=
    exists_geom_bound_integralOp_pow_sub_integral hD hn₀ hε hπ hf hf_bdd
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
    fun n ↦ by simpa only [Real.norm_eq_abs] using hbound n x

/-- Measurability of `κ.poissonSolution π f` under `n₀`-step Doeblin minorization. -/
theorem measurable_poissonSolution {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    Measurable (κ.poissonSolution π f) :=
  measurable_of_tendsto_metrizable (f := fun N x ↦
      ∑ n ∈ Finset.range N, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x)
    (fun _ ↦ Finset.measurable_sum _ fun n _ ↦
      (κ ^ n).measurable_integralOp (hf.sub measurable_const))
    (tendsto_pi_nhds.mpr fun x ↦
      (summable_integralOp_pow_sub_integral hD hn₀ hε hπ hf hf_bdd x).hasSum.tendsto_sum_nat)

/-- Uniform boundedness of `κ.poissonSolution π f` under `n₀`-step Doeblin minorization. -/
theorem exists_abs_poissonSolution_le {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    ∃ B ≥ 0, ∀ x, |κ.poissonSolution π f x| ≤ B := by
  obtain ⟨C, hC0, r, hr0, hr1, hbound⟩ :=
    exists_geom_bound_integralOp_pow_sub_integral hD hn₀ hε hπ hf hf_bdd
  refine ⟨C / (1 - r), div_nonneg hC0 (sub_pos.mpr hr1).le, fun x ↦ ?_⟩
  have hnorm := (summable_integralOp_pow_sub_integral hD hn₀ hε hπ hf hf_bdd x).norm
  calc |κ.poissonSolution π f x|
      = ‖∑' n : ℕ, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x‖ := by
        rw [poissonSolution_apply, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖(κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, C * r ^ n := hnorm.tsum_le_tsum
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hbound n x)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
    _ = C / (1 - r) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- Interchanging Bochner integration against any probability measure with the Neumann series. -/
private lemma integral_poissonSolution_eq_tsum {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π ρ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    ∫ x, κ.poissonSolution π f x ∂ρ =
      ∑' n : ℕ, ∫ x, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x ∂ρ := by
  obtain ⟨C, _, r, hr0, hr1, hbound⟩ :=
    exists_geom_bound_integralOp_pow_sub_integral hD hn₀ hε hπ hf hf_bdd
  have hf₀_meas : Measurable (fun y ↦ f y - ∫ z, f z ∂π) := hf.sub measurable_const
  have hint_n (n : ℕ) : Integrable (fun x ↦ (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x) ρ :=
    integrable_of_bounded ((κ ^ n).measurable_integralOp hf₀_meas) (hbound n)
  have hsum_int : Summable fun n ↦
      ∫ x, ‖(κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x‖ ∂ρ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
      (integral_mono (hint_n n).norm (integrable_const _) fun x ↦ by
        simpa only [Real.norm_eq_abs] using hbound n x).trans_eq (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
  rw [poissonSolution_def]
  exact integral_tsum (fun n ↦ (hint_n n).aestronglyMeasurable) (by
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_n _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_int]
    exact ENNReal.ofReal_ne_top)

/-- The Poisson solution `κ.poissonSolution π f` has zero `π`-expectation. -/
theorem integral_poissonSolution_eq_zero {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    ∫ x, κ.poissonSolution π f x ∂π = 0 := by
  rw [integral_poissonSolution_eq_tsum hD hn₀ hε hπ hf hf_bdd]
  have hf₀_meas : Measurable (fun y ↦ f y - ∫ z, f z ∂π) := hf.sub measurable_const
  have hzero (n : ℕ) : ∫ x, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x ∂π = 0 := by
    rw [integral_integralOp_eq_of_invariant (hπ.pow n) hf₀_meas
      (M := max M 0 + |∫ z, f z ∂π|) (fun y ↦ (abs_sub _ _).trans
        (add_le_add ((hf_bdd y).trans (le_max_left M 0)) le_rfl)),
      integral_sub (integrable_of_bounded hf hf_bdd) (integrable_const _)]
    simp [probReal_univ]
  simp_rw [hzero, tsum_zero]

/-- **Discrete Poisson equation**: for every state `x : E`,
`κ.poissonSolution π f x - κ.integralOp (κ.poissonSolution π f) x = f x - ∫ y, f y ∂π`. -/
theorem poissonSolution_sub_integralOp {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (x : E) :
    κ.poissonSolution π f x - κ.integralOp (κ.poissonSolution π f) x = f x - ∫ y, f y ∂π := by
  have hf₀_meas : Measurable (fun y ↦ f y - ∫ z, f z ∂π) := hf.sub measurable_const
  have hf₀_bdd (y : E) : |f y - ∫ z, f z ∂π| ≤ max M 0 + |∫ z, f z ∂π| :=
    (abs_sub _ _).trans (add_le_add ((hf_bdd y).trans (le_max_left M 0)) le_rfl)
  have hPg : κ.integralOp (κ.poissonSolution π f) x =
      ∑' n : ℕ, (κ ^ (n + 1)).integralOp (fun y ↦ f y - ∫ z, f z ∂π) x := by
    rw [integralOp_apply, integral_poissonSolution_eq_tsum (ρ := κ x) hD hn₀ hε hπ hf hf_bdd]
    exact tsum_congr fun n ↦ (integralOp_pow_succ κ hf₀_meas hf₀_bdd n x).symm
  rw [poissonSolution_apply,
    (summable_integralOp_pow_sub_integral hD hn₀ hε hπ hf hf_bdd x).tsum_eq_zero_add, hPg,
    integralOp_pow_zero κ hf₀_meas x]
  ring

end PoissonEquation

/-! ### 3. Asymptotic Variance, Strict Positivity, and Markov Chain CLT -/

section AsymptoticVarianceAndCLT

variable {E : Type*} [MeasurableSpace E]

/-- **Asymptotic variance** of an observable `f : E → ℝ` for a Markov kernel `κ` with invariant
measure `π`, defined via the one-step conditional variance of `g = κ.poissonSolution π f`:
`σ²(f) = ∫ x, (∫ y, (g y - (κ.integralOp g) x)^2 ∂(κ x)) ∂π`. -/
def asymptoticVariance (κ : Kernel E E) (π : Measure E) (f : E → ℝ) : ℝ :=
  ∫ x, (∫ y, (κ.poissonSolution π f y - κ.integralOp (κ.poissonSolution π f) x) ^ 2 ∂(κ x)) ∂π

theorem asymptoticVariance_def (κ : Kernel E E) (π : Measure E) (f : E → ℝ) :
    κ.asymptoticVariance π f =
      ∫ x, (∫ y, (κ.poissonSolution π f y - κ.integralOp (κ.poissonSolution π f) x) ^ 2
        ∂(κ x)) ∂π := by rfl

/-- The asymptotic variance is always nonnegative. -/
theorem asymptoticVariance_nonneg (κ : Kernel E E) (π : Measure E) (f : E → ℝ) :
    0 ≤ κ.asymptoticVariance π f :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma abs_sq_le_sq {x B : ℝ} (h : |x| ≤ B) : |x ^ 2| ≤ B ^ 2 := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- One-step conditional variance identity `∫ (g y - Pg x)^2 d(κ x) = P(g^2) x - (Pg x)^2`. -/
private lemma integral_sq_sub_integralOp (κ : Kernel E E) [IsMarkovKernel κ] {g : E → ℝ} {B : ℝ}
    (hg : Measurable g) (hg_bdd : ∀ y, |g y| ≤ B) (x : E) :
    ∫ y, (g y - κ.integralOp g x) ^ 2 ∂(κ x) =
      κ.integralOp (fun y ↦ g y ^ 2) x - κ.integralOp g x ^ 2 := by
  have hg_int : Integrable g (κ x) := integrable_of_bounded hg hg_bdd
  have hgsq_int : Integrable (fun y ↦ g y ^ 2) (κ x) :=
    integrable_of_bounded (hg.pow_const 2) fun y ↦ abs_sq_le_sq (hg_bdd y)
  have hsub_int : Integrable (fun y ↦ g y ^ 2 - (2 * κ.integralOp g x) * g y) (κ x) :=
    hgsq_int.sub (hg_int.const_mul _)
  rw [show (fun y ↦ (g y - κ.integralOp g x) ^ 2) =
      fun y ↦ (g y ^ 2 - (2 * κ.integralOp g x) * g y) + κ.integralOp g x ^ 2 by ext y; ring,
    integral_add hsub_int (integrable_const _), integral_sub hgsq_int (hg_int.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, integralOp_apply, integralOp_apply]
  ring

/-- **Second-moment expansion of `asymptoticVariance`**:
`κ.asymptoticVariance π f = ∫ x, g x ^ 2 ∂π - ∫ x, κ.integralOp g x ^ 2 ∂π`
where `g = κ.poissonSolution π f`. -/
theorem asymptoticVariance_eq_sub {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    κ.asymptoticVariance π f =
      ∫ x, κ.poissonSolution π f x ^ 2 ∂π - ∫ x, κ.integralOp (κ.poissonSolution π f) x ^ 2 ∂π := by
  have hg := measurable_poissonSolution hD hn₀ hε hπ hf hf_bdd
  obtain ⟨B, hB0, hg_bdd⟩ := exists_abs_poissonSolution_le hD hn₀ hε hπ hf hf_bdd
  have hgsq (y : E) : |κ.poissonSolution π f y ^ 2| ≤ B ^ 2 := abs_sq_le_sq (hg_bdd y)
  have hPg (x : E) : |κ.integralOp (κ.poissonSolution π f) x ^ 2| ≤ B ^ 2 :=
    abs_sq_le_sq (κ.abs_integralOp_le hB0 hg_bdd x)
  rw [asymptoticVariance_def]; simp_rw [integral_sq_sub_integralOp κ hg hg_bdd]
  rw [integral_sub (integrable_of_bounded (κ.measurable_integralOp (hg.pow_const 2))
      (κ.abs_integralOp_le (sq_nonneg B) hgsq))
      (integrable_of_bounded ((κ.measurable_integralOp hg).pow_const 2) hPg),
    integral_integralOp_eq_of_invariant hπ (hg.pow_const 2) hgsq]

/-- **Coboundary characterization of zero asymptotic variance**: `κ.asymptoticVariance π f = 0` iff
`g y = κ.integralOp g x` for `π`-a.e. `x` and `κ x`-a.e. `y`. -/
theorem asymptoticVariance_eq_zero_iff {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π : Measure E} [IsProbabilityMeasure π]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) :
    κ.asymptoticVariance π f = 0 ↔
      ∀ᵐ x ∂π, ∀ᵐ y ∂(κ x), κ.poissonSolution π f y = κ.integralOp (κ.poissonSolution π f) x := by
  have hg := measurable_poissonSolution hD hn₀ hε hπ hf hf_bdd
  obtain ⟨B, hB0, hg_bdd⟩ := exists_abs_poissonSolution_le hD hn₀ hε hπ hf hf_bdd
  set g := κ.poissonSolution π f
  have hv_int : Integrable (fun x ↦ ∫ y, (g y - κ.integralOp g x) ^ 2 ∂(κ x)) π := by
    have h1 := integrable_of_bounded (μ := π) (κ.measurable_integralOp (hg.pow_const 2))
      (κ.abs_integralOp_le (sq_nonneg B) fun y ↦ abs_sq_le_sq (hg_bdd y))
    have h2 := integrable_of_bounded (μ := π) ((κ.measurable_integralOp hg).pow_const 2) fun x ↦
      abs_sq_le_sq (κ.abs_integralOp_le hB0 hg_bdd x)
    exact (h1.sub h2).congr (.of_forall fun x ↦ (integral_sq_sub_integralOp κ hg hg_bdd x).symm)
  rw [asymptoticVariance_def, integral_eq_zero_iff_of_nonneg
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hv_int]
  refine eventually_congr (.of_forall fun x ↦ ?_)
  have hin : Integrable (fun y ↦ (g y - κ.integralOp g x) ^ 2) (κ x) :=
    integrable_of_bounded (M := (2 * B) ^ 2) ((hg.sub measurable_const).pow_const 2) fun y ↦
      abs_sq_le_sq ((abs_sub _ _).trans (by linarith [hg_bdd y, κ.abs_integralOp_le hB0 hg_bdd x]))
  rw [Pi.zero_apply, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hin]
  exact eventually_congr (.of_forall fun y ↦ by simp [sub_eq_zero])

/-- Auxiliary absolute continuity from a positive lower density bound. -/
private lemma ac_of_withDensity_ge {μ : Measure E} {w : E → ℝ≥0∞} {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ y, ENNReal.ofReal ε ≤ w y) : μ ≪ μ.withDensity w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have hle : ENNReal.ofReal ε * μ s ≤ μ.withDensity w s :=
    (MeasureTheory.setLIntegral_const s _).symm.trans_le <|
      (setLIntegral_mono' hs fun y _ ↦ hw y).trans_eq (withDensity_apply _ hs).symm
  rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left (ENNReal.ofReal_pos.mpr hε).ne'

/-- **Strict positivity of asymptotic variance under 1-step density minorization**: if `κ` has
1-step transition density `K(x, y) ≥ ε > 0` with respect to a finite nonzero measure `μ`, then
`0 < κ.asymptoticVariance π f` for every bounded measurable observable `f` that is not
`π`-almost everywhere constant. -/
theorem asymptoticVariance_pos_of_oneStep_density_minorized {μ π : Measure E} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) [IsProbabilityMeasure π] {κ : Kernel E E} [IsMarkovKernel κ]
    {K : E → E → ℝ} {ε : ℝ} (hε : 0 < ε) (hK : Measurable (Function.uncurry K))
    (hκ : ∀ x, κ x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y)))
    (hK_ge : ∀ x y, ε ≤ K x y) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (hnc : ¬ ∃ c : ℝ, f =ᵐ[π] fun _ ↦ c) :
    0 < κ.asymptoticVariance π f := by
  have hμ_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (by rwa [ne_eq, Measure.measure_univ_eq_zero]) (measure_ne_top μ Set.univ)
  have hD : IsDoeblinMinorized (κ ^ 1) (ε * (μ Set.univ).toReal) ((μ Set.univ)⁻¹ • μ) :=
    isDoeblinMinorized_of_density_lower_bound hμ hε.le (by simpa only [pow_one] using hκ) hK_ge
  refine lt_of_le_of_ne (κ.asymptoticVariance_nonneg π f) fun h0 ↦ ?_
  obtain ⟨x₀, hx₀⟩ := ((asymptoticVariance_eq_zero_iff hD zero_lt_one (mul_pos hε hμ_pos)
    hπ hf hf_bdd).mp h0.symm).exists
  set c := κ.integralOp (κ.poissonSolution π f) x₀
  have hπμ : π ≪ μ := by
    rw [eq_withDensity_invariantDensityENNReal hπ hK hκ]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hμκ : μ ≪ κ x₀ := by
    rw [hκ x₀]; exact ac_of_withDensity_ge hε fun y ↦ ENNReal.ofReal_le_ofReal (hK_ge x₀ y)
  have hg_const : ∀ᵐ y ∂π, κ.poissonSolution π f y = c := hπμ (hμκ hx₀)
  have hPg_const : ∀ᵐ x ∂π, κ.integralOp (κ.poissonSolution π f) x = c :=
    (Measure.ae_ae_of_ae_comp (by rwa [hπ.def] : ∀ᵐ y ∂(κ ∘ₘ π), κ.poissonSolution π f y = c)).mono
      fun x hx ↦ by
        rw [integralOp_apply, integral_congr_ae hx, integral_const, probReal_univ, one_smul]
  refine hnc ⟨∫ z, f z ∂π, ?_⟩
  filter_upwards [hg_const, hPg_const] with x hx1 hx2
  linarith [poissonSolution_sub_integralOp hD zero_lt_one (mul_pos hε hμ_pos) hπ hf hf_bdd x]

/-- **Strict positivity of asymptotic variance for indicator observables under `n₀`-step density
minorization**: if `κ ^ n₀` (`n₀ ≥ 1`) has transition density `K(x, y) ≥ ε > 0` with respect to a
finite nonzero measure `μ`, then `0 < κ.asymptoticVariance π (Set.indicator A 1)` for every
measurable set `A` with `0 < μ A` and `μ A < μ Set.univ`. -/
theorem asymptoticVariance_pos_indicator_of_density_minorized {μ π : Measure E} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) [IsProbabilityMeasure π] {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {K : E → E → ℝ} {ε : ℝ} (hn₀ : 0 < n₀) (hε : 0 < ε)
    (hK : Measurable (Function.uncurry K))
    (hκ : ∀ x, (κ ^ n₀) x = μ.withDensity (fun y ↦ ENNReal.ofReal (K x y)))
    (hK_ge : ∀ x y, ε ≤ K x y) (hπ : κ.Invariant π)
    {A : Set E} (hA : MeasurableSet A) (hA_pos : 0 < μ A) (hA_lt : μ A < μ Set.univ) :
    0 < κ.asymptoticVariance π (A.indicator 1) := by
  have hμ_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (by rwa [ne_eq, Measure.measure_univ_eq_zero]) (measure_ne_top μ Set.univ)
  have hD := isDoeblinMinorized_of_density_lower_bound hμ hε.le hκ hK_ge
  have hεμ : 0 < ε * (μ Set.univ).toReal := mul_pos hε hμ_pos
  set f : E → ℝ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hf_bdd (y : E) : |f y| ≤ 1 := by by_cases hy : y ∈ A <;> simp [f, hy]
  have hπ_wd := eq_withDensity_invariantDensityENNReal (hπ.pow n₀) hK hκ
  have hπμ : π ≪ μ := by rw [hπ_wd]; exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hμπ : μ ≪ π := by
    rw [hπ_wd]
    exact ac_of_withDensity_ge hε fun x ↦ by
      rw [invariantDensityENNReal_apply]
      exact (by simp : ENNReal.ofReal ε = ∫⁻ _ : E, ENNReal.ofReal ε ∂π).le.trans
        (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hK_ge y x))
  have hπA_pos : 0 < π A := pos_iff_ne_zero.mpr fun h ↦ hA_pos.ne' (hμπ h)
  have hπAc_pos : 0 < π Aᶜ :=
    pos_iff_ne_zero.mpr fun h ↦
      ((by rw [measure_compl hA (measure_ne_top μ A)]; exact tsub_pos_of_lt hA_lt : 0 < μ Aᶜ)).ne'
        (hμπ h)
  have hp_pos : 0 < π.real A := ENNReal.toReal_pos hπA_pos.ne' (measure_ne_top π A)
  have hp_lt : π.real A < 1 := by
    have h1 : π.real A + π.real Aᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, probReal_univ]
    have h2 : 0 < π.real Aᶜ := ENNReal.toReal_pos hπAc_pos.ne' (measure_ne_top π Aᶜ)
    linarith
  have hf_int : ∫ z, f z ∂π = π.real A := by simp [f, integral_indicator_one hA]
  refine lt_of_le_of_ne (κ.asymptoticVariance_nonneg π f) fun h0 ↦ ?_
  have hae := (asymptoticVariance_eq_zero_iff hD hn₀ hεμ hπ hf hf_bdd).mp h0.symm
  have hg := measurable_poissonSolution hD hn₀ hεμ hπ hf hf_bdd
  set g := κ.poissonSolution π f
  set u : E → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (π.real A : ℂ))
  have hu_meas : Measurable u := Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hg))
  have hstep1 : ∀ᵐ x ∂π, ∀ᵐ y ∂(κ x), u y = u x * ζ := by
    filter_upwards [hae] with x hx; filter_upwards [hx] with y hy
    have hp := poissonSolution_sub_integralOp hD hn₀ hεμ hπ hf hf_bdd x; rw [hf_int] at hp
    have hexp_f : Complex.exp (-(2 * Real.pi * Complex.I * (f x : ℂ))) = 1 := by
      by_cases hxA : x ∈ A <;> simp [f, hxA, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    dsimp only [u, ζ]
    rw [show g y = g x + π.real A - f x by linarith, ← Complex.exp_add]
    calc Complex.exp (2 * ↑Real.pi * Complex.I * ↑(g x + π.real A - f x))
        = Complex.exp (2 * ↑Real.pi * Complex.I * ↑(g x) +
            2 * ↑Real.pi * Complex.I * ↑(π.real A)) *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑(f x))) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = _ := by rw [hexp_f, mul_one]
  have hiter : ∀ m : ℕ, ∀ᵐ x ∂π, ∀ᵐ y ∂((κ ^ m) x), u y = u x * ζ ^ m := by
    intro m; induction m with
    | zero =>
      refine .of_forall fun x ↦ ?_
      rw [show (κ ^ 0 : Kernel E E) x = Measure.dirac x by rw [pow_zero, Kernel.one_def,
        Kernel.id_apply], ae_dirac_iff (measurableSet_eq_fun hu_meas measurable_const)]; simp
    | succ m ih =>
      filter_upwards [hstep1, Measure.ae_ae_of_ae_comp (by rwa [hπ.def] :
        ∀ᵐ z ∂(κ ∘ₘ π), ∀ᵐ y ∂((κ ^ m) z), u y = u z * ζ ^ m)] with x hx1 hx2
      rw [show (κ ^ (m + 1)) x = (κ ^ m) ∘ₘ (κ x) by
        rw [show (κ ^ (m + 1) : Kernel E E) = (κ ^ m) ∘ₖ κ by rw [Kernel.pow_add, pow_one],
          Kernel.comp_apply]]
      refine Measure.ae_comp_of_ae_ae (measurableSet_eq_fun hu_meas measurable_const) ?_
      filter_upwards [hx1, hx2] with z hz1 hz2
      exact hz2.mono fun y hy ↦ by rw [hy, hz1, mul_assoc, pow_succ']
  obtain ⟨x₀, hx₀⟩ := (hiter n₀).exists
  have hμκ : μ ≪ (κ ^ n₀) x₀ := by
    rw [hκ x₀]; exact ac_of_withDensity_ge hε fun y ↦ ENNReal.ofReal_le_ofReal (hK_ge x₀ y)
  set c : ℂ := u x₀ * ζ ^ n₀
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero n₀ (Complex.exp_ne_zero _))
  have hu_const : ∀ᵐ y ∂π, u y = c := hπμ (hμκ hx₀)
  have hu_next : ∀ᵐ x ∂π, ∀ᵐ y ∂(κ x), u y = c := Measure.ae_ae_of_ae_comp (by rwa [hπ.def])
  obtain ⟨x, hx_u, hx_step, hx_next⟩ := (hu_const.and (hstep1.and hu_next)).exists
  obtain ⟨y, hy1, hy2⟩ := (hx_step.and hx_next).exists
  have hζ : ζ = 1 := mul_left_cancel₀ hc_ne <|
    calc c * ζ = u x * ζ := by rw [hx_u]
      _ = u y := hy1.symm
      _ = c * 1 := by rw [hy2, mul_one]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hζ
  have hp_int : (π.real A : ℂ) = (k : ℂ) :=
    mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      (2 * Real.pi * Complex.I : ℂ) ≠ 0) (by rw [hk]; ring)
  have hp_eq : π.real A = (k : ℝ) := by exact_mod_cast hp_int
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast (hp_eq ▸ hp_pos : (0 : ℝ) < (k : ℝ))
  have hk_lt : k < 1 := by exact_mod_cast (hp_eq ▸ hp_lt : (k : ℝ) < (1 : ℝ))
  omega

/-- Conditional expectation of `ψ (ω (j + m))` given `Filtration.piLE j` under `markovChainLaw`. -/
private lemma condExp_eval_add_markovChainLaw {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (κ : Kernel E E) [IsMarkovKernel κ] {ψ : E → ℝ} {B : ℝ} (hψ : Measurable ψ)
    (hψ_bdd : ∀ x, |ψ x| ≤ B) (j m : ℕ) :
    (markovChainLaw μ₀ κ)[fun ω ↦ ψ (ω (j + m)) | Filtration.piLE j] =ᵐ[markovChainLaw μ₀ κ]
      fun ω ↦ (κ ^ m).integralOp ψ (ω j) := by
  have hint : Integrable (fun y : ℕ → E ↦ ψ (y m))
      (markovChainLaw ((κ ^ j : Kernel E E) ∘ₘ μ₀) κ) :=
    Integrable.of_bound (hψ.comp (measurable_pi_apply m)).aestronglyMeasurable B
      (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd (y m))
  have hce := Measure.condExp_shift_iterate_markovChainLaw μ₀ κ j hint
  rw [show (fun x : ℕ → E ↦ ψ (((shift E)^[j] x) m)) = fun ω ↦ ψ (ω (j + m)) by
    ext ω; rw [shift_iterate_apply, Nat.add_comm]] at hce
  refine hce.trans (.of_forall fun ω ↦ ?_); dsimp only
  have hmap := Measure.markovChainLaw_map_eval (Measure.dirac (ω j)) κ m
  rw [Measure.dirac_bind (κ ^ m).measurable] at hmap
  rw [integralOp_apply, ← hmap, integral_map (measurable_pi_apply m).aemeasurable
    hψ.aestronglyMeasurable]

/-- Product-expectation Markov property `∫ ψ₁(ω j) * ψ₂(ω (j + m)) = ∫ ψ₁(ω j) * (κ^m ψ₂)(ω j)`. -/
private lemma integral_mul_eval_add_markovChainLaw {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (κ : Kernel E E) [IsMarkovKernel κ] {ψ₁ ψ₂ : E → ℝ} {B₁ B₂ : ℝ} (hψ₁ : Measurable ψ₁)
    (hψ₁_bdd : ∀ x, |ψ₁ x| ≤ B₁) (hψ₂ : Measurable ψ₂) (hψ₂_bdd : ∀ x, |ψ₂ x| ≤ B₂) (j m : ℕ) :
    ∫ ω, ψ₁ (ω j) * ψ₂ (ω (j + m)) ∂markovChainLaw μ₀ κ =
      ∫ ω, ψ₁ (ω j) * (κ ^ m).integralOp ψ₂ (ω j) ∂markovChainLaw μ₀ κ := by
  set Q := markovChainLaw μ₀ κ
  have hsm₁ : StronglyMeasurable[Filtration.piLE j] (fun ω : ℕ → E ↦ ψ₁ (ω j)) :=
    hψ₁.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE j)
  have hint₂ : Integrable (fun ω : ℕ → E ↦ ψ₂ (ω (j + m))) Q :=
    Integrable.of_bound (hψ₂.comp (measurable_pi_apply _)).aestronglyMeasurable B₂
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hψ₂_bdd _)
  have hpull : Q[fun ω ↦ ψ₁ (ω j) * ψ₂ (ω (j + m)) | Filtration.piLE j] =ᵐ[Q]
      fun ω ↦ ψ₁ (ω j) * (Q[fun ω' ↦ ψ₂ (ω' (j + m)) | Filtration.piLE j]) ω :=
    condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (Filtration.le _ j) hsm₁ hint₂ B₁
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hψ₁_bdd _)
  rw [← integral_condExp (μ := Q) (Filtration.le Filtration.piLE j)]
  refine integral_congr_ae (hpull.trans ?_)
  filter_upwards [condExp_eval_add_markovChainLaw κ hψ₂ hψ₂_bdd j m] with ω hω; rw [hω]

/-- Bounded measurable evaluation at time `k` is integrable under `markovChainLaw`. -/
private lemma integrable_eval_of_bounded {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (κ : Kernel E E) [IsMarkovKernel κ] {ψ : E → ℝ} {B : ℝ} (hψ : Measurable ψ)
    (hψ_bdd : ∀ x, |ψ x| ≤ B) (k : ℕ) :
    Integrable (fun ω : ℕ → E ↦ ψ (ω k)) (markovChainLaw μ₀ κ) :=
  Integrable.of_bound (hψ.comp (measurable_pi_apply k)).aestronglyMeasurable B
    (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd (ω k))

private lemma tendsto_sqrt_inv_mul (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹).sqrt * c) atTop (𝓝 0) := by
  have h := ((Real.continuous_sqrt.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const c
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using h

/-- Geometric double-sum bound `∑ k < n, r ^ (max j k - min j k) ≤ 2 * (1 - r)⁻¹`. -/
private lemma sum_pow_dist_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {n j : ℕ} (hj : j < n) :
    ∑ k ∈ Finset.range n, r ^ (max j k - min j k) ≤ 2 * (1 - r)⁻¹ := by
  have hgeom : ∑ m ∈ Finset.range n, r ^ m ≤ (1 - r)⁻¹ :=
    ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range n)
      (fun _ _ ↦ pow_nonneg hr0 _)).trans_eq (tsum_geometric_of_lt_one hr0 hr1)
  have hside (S : Finset ℕ) (φ : ℕ → ℕ) (himg : S.image φ ⊆ Finset.range n)
      (hinj : Set.InjOn φ S) (heq : ∀ k ∈ S, max j k - min j k = φ k) :
      ∑ k ∈ S, r ^ (max j k - min j k) ≤ ∑ m ∈ Finset.range n, r ^ m := by
    calc ∑ k ∈ S, r ^ (max j k - min j k) = ∑ k ∈ S, r ^ (φ k) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [heq k hk]
      _ = ∑ m ∈ S.image φ, r ^ m := (Finset.sum_image hinj).symm
      _ ≤ ∑ m ∈ Finset.range n, r ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ pow_nonneg hr0 _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ j ≤ k)]
  have h1 := hside ((Finset.range n).filter (fun k ↦ j ≤ k)) (fun k ↦ k - j)
    (fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (by omega))
    (fun a ha b hb hab ↦ by
      dsimp only at hab
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
    (fun k hk ↦ by have h := (Finset.mem_filter.mp hk).2; rw [max_eq_right h, min_eq_left h])
  have h2 := hside ((Finset.range n).filter (fun k ↦ ¬ j ≤ k)) (fun k ↦ j - k)
    (fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩; exact Finset.mem_range.mpr (by omega))
    (fun a ha b hb hab ↦ by
      dsimp only at hab
      have := not_le.mp (Finset.mem_filter.mp ha).2
      have := not_le.mp (Finset.mem_filter.mp hb).2; omega)
    (fun k hk ↦ by
      have h := (not_le.mp (Finset.mem_filter.mp hk).2).le; rw [max_eq_left h, min_eq_right h])
  linarith

/-- **`L¹` Cesàro Law of Large Numbers for Doeblin-minorized Markov chains** from any initial
probability measure `μ₀`: for every bounded measurable observable `φ : E → ℝ`,
`∫ ω, |(n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, φ (ω k)) - ∫ x, φ x ∂π| ∂markovChainLaw μ₀ κ → 0`. -/
theorem tendsto_integral_abs_cesaro_of_isDoeblinMinorized {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {φ : E → ℝ} {B : ℝ} (hφ : Measurable φ) (hφ_bdd : ∀ x, |φ x| ≤ B) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, φ (ω k)) - ∫ x, φ x ∂π| ∂markovChainLaw μ₀ κ)
      atTop (𝓝 0) := by
  set Q := markovChainLaw μ₀ κ
  set φ₀ : E → ℝ := fun x ↦ φ x - ∫ y, φ y ∂π
  have hφ₀_meas : Measurable φ₀ := hφ.sub measurable_const
  set B₀ : ℝ := max B 0 + |∫ y, φ y ∂π|
  have hB₀_nn : 0 ≤ B₀ := add_nonneg (le_max_right B 0) (abs_nonneg _)
  have hφ₀_bdd : ∀ x, |φ₀ x| ≤ B₀ := fun x ↦
    (abs_sub _ _).trans (add_le_add ((hφ_bdd x).trans (le_max_left B 0)) le_rfl)
  obtain ⟨C, hC0, r, hr0, hr1, hgeom⟩ :=
    exists_geom_bound_integralOp_pow_sub_integral hD hn₀ hε hπ hφ hφ_bdd
  have hcov : ∀ j k : ℕ, |∫ ω, φ₀ (ω j) * φ₀ (ω k) ∂Q| ≤ B₀ * C * r ^ (max j k - min j k) := by
    intro j k
    wlog hjk : j ≤ k generalizing j k
    · have h := this k j (le_of_not_ge hjk); rw [max_comm, min_comm] at h
      exact (congrArg (|·|) (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))).trans_le h
    rw [max_eq_right hjk, min_eq_left hjk,
      show (fun ω : ℕ → E ↦ φ₀ (ω j) * φ₀ (ω k)) = fun ω ↦ φ₀ (ω j) * φ₀ (ω (j + (k - j))) by
        ext ω; rw [Nat.add_sub_of_le hjk],
      integral_mul_eval_add_markovChainLaw κ hφ₀_meas hφ₀_bdd hφ₀_meas hφ₀_bdd j (k - j)]
    have hint : Integrable (fun ω : ℕ → E ↦ φ₀ (ω j) * (κ ^ (k - j)).integralOp φ₀ (ω j)) Q :=
      integrable_eval_of_bounded κ (hφ₀_meas.mul ((κ ^ (k - j)).measurable_integralOp hφ₀_meas))
        (fun x ↦ by
          rw [Pi.mul_apply, abs_mul]
          exact mul_le_mul (hφ₀_bdd _) (hgeom (k - j) _) (abs_nonneg _) hB₀_nn) j
    calc |∫ ω, φ₀ (ω j) * (κ ^ (k - j)).integralOp φ₀ (ω j) ∂Q|
        ≤ ∫ ω, |φ₀ (ω j) * (κ ^ (k - j)).integralOp φ₀ (ω j)| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℕ → E, B₀ * C * r ^ (k - j) ∂Q := integral_mono hint.abs (integrable_const _)
          fun ω ↦ by
            dsimp only; rw [abs_mul, mul_assoc]
            exact mul_le_mul (hφ₀_bdd _) (hgeom (k - j) _) (abs_nonneg _) hB₀_nn
      _ = B₀ * C * r ^ (k - j) := by simp [probReal_univ]
  set K : ℝ := 2 * B₀ * C * (1 - r)⁻¹
  have hL2 : ∀ n : ℕ, 0 < n →
      ∫ ω, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ₀ (ω k)) ^ 2 ∂Q ≤ K / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hprod_int (j k : ℕ) : Integrable (fun ω : ℕ → E ↦ φ₀ (ω j) * φ₀ (ω k)) Q :=
      Integrable.of_bound ((hφ₀_meas.comp (measurable_pi_apply j)).mul
        (hφ₀_meas.comp (measurable_pi_apply k))).aestronglyMeasurable (B₀ * B₀)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hφ₀_bdd _) (hφ₀_bdd _) (abs_nonneg _) hB₀_nn)
    have hsq : ∫ ω, (∑ k ∈ Finset.range n, φ₀ (ω k)) ^ 2 ∂Q ≤ (n : ℝ) * K := by
      have hexp : (fun ω : ℕ → E ↦ (∑ k ∈ Finset.range n, φ₀ (ω k)) ^ 2) =
          fun ω ↦ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, φ₀ (ω j) * φ₀ (ω k) := by
        ext ω; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      rw [hexp, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k]
      simp_rw [integral_finsetSum _ fun k _ ↦ hprod_int _ k]
      refine (Finset.sum_le_sum (g := fun _ ↦ K) fun j hj ↦ ?_).trans_eq (by simp)
      calc ∑ k ∈ Finset.range n, ∫ ω, φ₀ (ω j) * φ₀ (ω k) ∂Q
          ≤ B₀ * C * ∑ k ∈ Finset.range n, r ^ (max j k - min j k) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans (hcov j k)
        _ ≤ B₀ * C * (2 * (1 - r)⁻¹) :=
            mul_le_mul_of_nonneg_left (sum_pow_dist_le hr0 hr1 (Finset.mem_range.mp hj))
              (mul_nonneg hB₀_nn hC0)
        _ = K := by dsimp only [K]; ring
    rw [show (fun ω : ℕ → E ↦ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ₀ (ω k)) ^ 2) =
        fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * (∑ k ∈ Finset.range n, φ₀ (ω k)) ^ 2 by
      ext ω; rw [mul_pow, inv_pow], integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg _))).trans_eq
      (by field_simp [hn_pos.ne'])
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (δ ^ 2))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hn)
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hrew (ω : ℕ → E) : (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, φ (ω k)) - ∫ x, φ x ∂π =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ₀ (ω k) := by
    simp only [φ₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hnR_pos.ne', one_mul]
  simp_rw [hrew]; rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  set X : (ℕ → E) → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ₀ (ω k)
  have hX_meas : Measurable X :=
    measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hφ₀_meas.comp (measurable_pi_apply k))
  have hX_bdd (ω : ℕ → E) : |X ω| ≤ B₀ := by
    dsimp only [X]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hnR_pos.le)]
    calc (n : ℝ)⁻¹ * |∑ k ∈ Finset.range n, φ₀ (ω k)|
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |φ₀ (ω k)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hnR_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ ∈ Finset.range n, B₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hφ₀_bdd _)
            (inv_nonneg.mpr hnR_pos.le)
      _ = B₀ := by simp [hnR_pos.ne']
  have hX_int : Integrable (fun ω ↦ |X ω|) Q :=
    (Integrable.of_bound hX_meas.aestronglyMeasurable B₀
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hX_bdd ω)).abs
  have hXsq_int : Integrable (fun ω ↦ X ω ^ 2) Q :=
    Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable (B₀ ^ 2)
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_sq_le_sq (hX_bdd ω))
  have hAMGM (ω : ℕ → E) : |X ω| ≤ δ / 2 + (2 * δ)⁻¹ * X ω ^ 2 := by
    rw [← div_eq_inv_mul, ← sub_nonneg,
      show δ / 2 + X ω ^ 2 / (2 * δ) - |X ω| = (δ - |X ω|) ^ 2 / (2 * δ) by
        rw [← sq_abs (X ω)]; field_simp [hδ.ne']; ring]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hbound := integral_mono hX_int ((integrable_const (δ / 2)).add (hXsq_int.const_mul _)) hAMGM
  rw [integral_add' (integrable_const _) (hXsq_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul] at hbound
  have hKn : K / (n : ℝ) < δ ^ 2 := by
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    rw [div_lt_iff₀ hnR_pos]; nlinarith [(div_lt_iff₀ (sq_pos_of_pos hδ)).mp hN]
  have h2 : (2 * δ)⁻¹ * (K / (n : ℝ)) < δ / 2 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)]; nlinarith
  linarith [hbound, mul_le_mul_of_nonneg_left (hL2 n hn_pos)
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * δ))]

/-- Conditional variance identity for the Poisson martingale increment `g(ω(j+1)) - (κg)(ω j)`. -/
private lemma condExp_sq_diff_markovChainLaw {μ₀ : Measure E} [IsProbabilityMeasure μ₀]
    (κ : Kernel E E) [IsMarkovKernel κ] {g : E → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hg_meas : Measurable g) (hg_bdd : ∀ y, |g y| ≤ B) (j : ℕ) :
    (markovChainLaw μ₀ κ)[fun ω ↦ (g (ω (j + 1)) - κ.integralOp g (ω j)) ^ 2 |
        Filtration.piLE j] =ᵐ[markovChainLaw μ₀ κ]
      fun ω ↦ κ.integralOp (fun y ↦ g y ^ 2) (ω j) - κ.integralOp g (ω j) ^ 2 := by
  set Q := markovChainLaw μ₀ κ
  set h := κ.integralOp g
  have hh_meas : Measurable h := κ.measurable_integralOp hg_meas
  have hh_bdd : ∀ x, |h x| ≤ B := κ.abs_integralOp_le hB0 hg_bdd
  have hsm0 : StronglyMeasurable[Filtration.piLE j] (fun ω : ℕ → E ↦ h (ω j)) :=
    hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE j)
  have hint_g := integrable_eval_of_bounded (μ₀ := μ₀) κ hg_meas hg_bdd (j + 1)
  have hint_gsq := integrable_eval_of_bounded (μ₀ := μ₀) κ (hg_meas.pow_const 2)
    (fun y ↦ abs_sq_le_sq (hg_bdd y)) (j + 1)
  have hint_hsq := integrable_eval_of_bounded (μ₀ := μ₀) κ (hh_meas.pow_const 2)
    (fun x ↦ abs_sq_le_sq (hh_bdd x)) j
  have hint_cross : Integrable (fun ω : ℕ → E ↦ (2 * h (ω j)) * g (ω (j + 1))) Q :=
    Integrable.of_bound (((measurable_const.mul hh_meas).comp (measurable_pi_apply _)).mul
      (hg_meas.comp (measurable_pi_apply _))).aestronglyMeasurable (2 * B * B)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hh_bdd _) zero_le_two) (hg_bdd _)
          (abs_nonneg _) (by positivity))
  have hce_gsq : Q[fun ω ↦ g (ω (j + 1)) ^ 2 | Filtration.piLE j] =ᵐ[Q]
      fun ω ↦ κ.integralOp (fun y ↦ g y ^ 2) (ω j) := by
    simpa only [pow_one] using condExp_eval_add_markovChainLaw (μ₀ := μ₀) κ
      (hg_meas.pow_const 2) (fun y ↦ abs_sq_le_sq (hg_bdd y)) j 1
  have hce_cross : Q[fun ω ↦ (2 * h (ω j)) * g (ω (j + 1)) | Filtration.piLE j] =ᵐ[Q]
      fun ω ↦ (2 * h (ω j)) * h (ω j) := by
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (.mul ℝ ℝ) (Filtration.le _ j)
      (hsm0.const_mul 2) hint_g (2 * B) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_left (hh_bdd _) zero_le_two)
    simp only [ContinuousLinearMap.mul_apply'] at hpull
    have hce_g : Q[fun ω ↦ g (ω (j + 1)) | Filtration.piLE j] =ᵐ[Q] fun ω ↦ h (ω j) := by
      simpa only [pow_one] using condExp_eval_add_markovChainLaw (μ₀ := μ₀) κ hg_meas hg_bdd j 1
    filter_upwards [hpull, hce_g] with ω h1 h2; rw [h1, h2]
  have hce_hsq : Q[fun ω ↦ h (ω j) ^ 2 | Filtration.piLE j] =ᵐ[Q] fun ω ↦ h (ω j) ^ 2 :=
    .of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (Filtration.le _ j)
      (hsm0.pow 2) hint_hsq) ω
  rw [show (fun ω : ℕ → E ↦ (g (ω (j + 1)) - h (ω j)) ^ 2) =
      ((fun ω ↦ g (ω (j + 1)) ^ 2) - fun ω ↦ (2 * h (ω j)) * g (ω (j + 1))) +
        fun ω ↦ h (ω j) ^ 2 by ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring]
  filter_upwards [condExp_add (hint_gsq.sub hint_cross) hint_hsq (Filtration.piLE j),
    condExp_sub hint_gsq hint_cross (Filtration.piLE j), hce_gsq, hce_cross, hce_hsq]
    with ω hadd hsub h1 h2 h3
  simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, h1, h2, h3]; ring

/-- **Markov Chain Central Limit Theorem (0-indexed Birkhoff sums)** under `n₀`-step global
Doeblin minorization: from ANY initial probability measure `μ₀` and for any bounded measurable
observable `f : E → ℝ`, the normalized Birkhoff sums
`((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π)` converge in distribution
under `markovChainLaw μ₀ κ` to `gaussianReal 0 ⟨κ.asymptoticVariance π f, ...⟩`. -/
theorem tendstoInDistribution_cesaro_of_isDoeblinMinorized {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨κ.asymptoticVariance π f, κ.asymptoticVariance_nonneg π f⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π))
      atTop Z (fun _ ↦ markovChainLaw μ₀ κ) P' := by
  set Q := markovChainLaw μ₀ κ
  set g := κ.poissonSolution π f
  set h := κ.integralOp g
  have hg_meas : Measurable g := measurable_poissonSolution hD hn₀ hε hπ hf hf_bdd
  obtain ⟨B, hB0, hg_bdd⟩ := exists_abs_poissonSolution_le hD hn₀ hε hπ hf hf_bdd
  change ∀ x, |g x| ≤ B at hg_bdd
  have hh_meas : Measurable h := κ.measurable_integralOp hg_meas
  have hh_bdd : ∀ x, |h x| ≤ B := κ.abs_integralOp_le hB0 hg_bdd
  set ξ : ℕ → ℕ → (ℕ → E) → ℝ := fun n j ω ↦ ((n : ℝ)⁻¹).sqrt * (g (ω (j + 1)) - h (ω j))
  set ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) := fun _ ↦ Filtration.piLE
  have hD_bdd (j : ℕ) (ω : ℕ → E) : |g (ω (j + 1)) - h (ω j)| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hg_bdd (ω (j + 1)), hh_bdd (ω j)])
  have hξ_mda : IsMartingaleDiffArray ξ ℱ id (fun _ ↦ Q) := by
    rw [isMartingaleDiffArray_iff]; intro n j _
    have hsm1 : StronglyMeasurable[Filtration.piLE (j + 1)] (fun ω : ℕ → E ↦ g (ω (j + 1))) :=
      hg_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE (j + 1))
    have hsm0 : StronglyMeasurable[Filtration.piLE j] (fun ω : ℕ → E ↦ h (ω j)) :=
      hh_meas.stronglyMeasurable.comp_measurable (Filtration.adapted_piLE j)
    have hsm : StronglyMeasurable[Filtration.piLE (j + 1)] (ξ n j) :=
      stronglyMeasurable_const.mul (hsm1.sub (hsm0.mono (Filtration.piLE.mono (Nat.le_succ j))))
    have hmem : MemLp (ξ n j) 2 Q :=
      MemLp.of_bound (hsm.mono (Filtration.le _ (j + 1))).aestronglyMeasurable
        (((n : ℝ)⁻¹).sqrt * (2 * B)) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hD_bdd j ω) (Real.sqrt_nonneg _))
    have hint_g := integrable_eval_of_bounded (μ₀ := μ₀) κ hg_meas hg_bdd (j + 1)
    have hint_h := integrable_eval_of_bounded (μ₀ := μ₀) κ hh_meas hh_bdd j
    have hce_g : Q[fun ω ↦ g (ω (j + 1)) | Filtration.piLE j] =ᵐ[Q] fun ω ↦ h (ω j) := by
      simpa only [pow_one] using condExp_eval_add_markovChainLaw (μ₀ := μ₀) κ hg_meas hg_bdd j 1
    have hce_h : Q[fun ω ↦ h (ω j) | Filtration.piLE j] =ᵐ[Q] fun ω ↦ h (ω j) :=
      .of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (Filtration.le _ j) hsm0 hint_h) ω
    have hce0 : Q[ξ n j | Filtration.piLE j] =ᵐ[Q] 0 := by
      have hsmul : Q[ξ n j | Filtration.piLE j] =ᵐ[Q]
          ((n : ℝ)⁻¹).sqrt • Q[fun ω ↦ g (ω (j + 1)) - h (ω j) | Filtration.piLE j] :=
        condExp_smul (((n : ℝ)⁻¹).sqrt) (fun ω : ℕ → E ↦ g (ω (j + 1)) - h (ω j))
          (Filtration.piLE j)
      filter_upwards [hsmul, condExp_sub hint_g hint_h (Filtration.piLE j), hce_g, hce_h]
        with ω hsmul' hsub hg1 hh1
      change Q[fun ω ↦ g (ω (j + 1)) - h (ω j) | Filtration.piLE j] ω =
        Q[fun ω ↦ g (ω (j + 1)) | Filtration.piLE j] ω -
          Q[fun ω ↦ h (ω j) | Filtration.piLE j] ω at hsub
      rw [hsmul', Pi.smul_apply, smul_eq_mul, hsub, hg1, hh1, sub_self, mul_zero]; rfl
    exact ⟨hsm, hmem, hmem.integrable one_le_two, hce0⟩
  have hM_tendsto := tendsto_sqrt_inv_mul (2 * B)
  have hξ_bdd : ∀ n, ∀ j < n, ∀ᵐ ω ∂Q, |ξ n j ω| ≤ ((n : ℝ)⁻¹).sqrt * (2 * B) := fun n j _ ↦
    .of_forall fun ω ↦ by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hD_bdd j ω) (Real.sqrt_nonneg _)
  set ψ_var : E → ℝ := fun x ↦ κ.integralOp (fun y ↦ g y ^ 2) x - h x ^ 2
  have hψ_meas : Measurable ψ_var :=
    (κ.measurable_integralOp (hg_meas.pow_const 2)).sub (hh_meas.pow_const 2)
  have hψ_bdd (x : E) : |ψ_var x| ≤ 2 * B ^ 2 := (abs_sub _ _).trans <| by
    linarith [κ.abs_integralOp_le (sq_nonneg B) (fun y ↦ abs_sq_le_sq (hg_bdd y)) x,
      abs_sq_le_sq (hh_bdd x)]
  set σ2 : NNReal := ⟨κ.asymptoticVariance π f, κ.asymptoticVariance_nonneg π f⟩
  have hV_l1 : Tendsto (fun n ↦
      ∫ ω, |rowPredictableQuadVar ξ ℱ id (fun _ ↦ Q) n ω - (σ2 : ℝ)| ∂Q) atTop (𝓝 0) := by
    have hlln := tendsto_integral_abs_cesaro_of_isDoeblinMinorized (μ₀ := μ₀) hD hn₀ hε hπ
      hψ_meas hψ_bdd
    rw [show ∫ x, ψ_var x ∂π = (σ2 : ℝ) from by
      change ∫ x, ψ_var x ∂π = κ.asymptoticVariance π f; rw [asymptoticVariance_def]
      exact integral_congr_ae (.of_forall fun x ↦
        (integral_sq_sub_integralOp κ hg_meas hg_bdd x).symm)] at hlln
    refine hlln.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ integral_congr_ae ?_⟩)
    have hsq_inv : ((n : ℝ)⁻¹).sqrt ^ 2 = (n : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
    have hterm : ∀ j ∈ Finset.range n,
        Q[fun ω' ↦ ξ n j ω' ^ 2 | Filtration.piLE j] =ᵐ[Q] fun ω ↦ (n : ℝ)⁻¹ * ψ_var (ω j) := by
      intro j _
      rw [show (fun ω' : ℕ → E ↦ ξ n j ω' ^ 2) =
          ((n : ℝ)⁻¹) • fun ω' ↦ (g (ω' (j + 1)) - h (ω' j)) ^ 2 by
        ext ω'; dsimp only [ξ, Pi.smul_apply, smul_eq_mul]; rw [mul_pow, hsq_inv]]
      filter_upwards [condExp_smul ((n : ℝ)⁻¹)
          (fun ω' : ℕ → E ↦ (g (ω' (j + 1)) - h (ω' j)) ^ 2) (Filtration.piLE j),
        condExp_sq_diff_markovChainLaw (μ₀ := μ₀) κ hB0 hg_meas hg_bdd j] with ω hsmul' hω
      change Q[fun ω' ↦ (g (ω' (j + 1)) - h (ω' j)) ^ 2 | Filtration.piLE j] ω = ψ_var (ω j) at hω
      rw [hsmul', Pi.smul_apply, smul_eq_mul, hω]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hterm] with ω hω
    rw [rowPredictableQuadVar_def, id_eq, Finset.sum_congr rfl hω, ← Finset.mul_sum]
  have hclt_mart := hξ_mda.tendstoInDistribution_sum_of_tendsto_l1 hM_tendsto hξ_bdd hV_l1 hZ
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_mart
    (fun n ↦ (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (hf.sub measurable_const).comp (measurable_pi_apply k))).aemeasurable) fun δ hδ ↦ ?_
  have htele (n : ℕ) (ω : ℕ → E) : (∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π)) -
      ∑ j ∈ Finset.range n, (g (ω (j + 1)) - h (ω j)) = g (ω 0) - g (ω n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hp := poissonSolution_sub_integralOp hD hn₀ hε hπ hf hf_bdd (ω n)
      dsimp only [g, h] at ih ⊢; linarith
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ ω : ℕ → E,
      dist (((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π))
        (∑ j ∈ Finset.range n, ξ n j ω) < δ := by
    filter_upwards [(tendsto_order.mp hM_tendsto).2 δ hδ] with n hn ω
    rw [Real.dist_eq, show ∑ j ∈ Finset.range n, ξ n j ω =
        ((n : ℝ)⁻¹).sqrt * ∑ j ∈ Finset.range n, (g (ω (j + 1)) - h (ω j)) by
      dsimp only [ξ]; rw [Finset.mul_sum], ← mul_sub, htele n ω, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hbd : |g (ω 0) - g (ω n)| ≤ 2 * B :=
      (abs_sub _ _).trans (by linarith [hg_bdd (ω 0), hg_bdd (ω n)])
    exact (mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _)).trans_lt hn
  exact tendsto_const_nhds.congr' <| hsmall.mono fun n hn ↦ by
    dsimp only [id_eq]
    rw [show {ω : ℕ → E | δ ≤ dist (((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n,
        (f (ω k) - ∫ y, f y ∂π)) (∑ j ∈ Finset.range n, ξ n j ω)} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun ω hge ↦ not_lt_of_ge hge (hn ω), measureReal_empty]

/-- **Markov Chain Central Limit Theorem (1-indexed Birkhoff sums `Finset.Icc 1 n`)** under
`n₀`-step global Doeblin minorization. -/
theorem tendstoInDistribution_Icc_of_isDoeblinMinorized {κ : Kernel E E} [IsMarkovKernel κ]
    {n₀ : ℕ} {ε : ℝ} {ν π μ₀ : Measure E} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀]
    (hD : IsDoeblinMinorized (κ ^ n₀) ε ν) (hn₀ : 0 < n₀) (hε : 0 < ε) (hπ : κ.Invariant π)
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨κ.asymptoticVariance π f, κ.asymptoticVariance_nonneg π f⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → E) ↦
        ((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π))
      atTop Z (fun _ ↦ markovChainLaw μ₀ κ) P' := by
  have h0 :=
    tendstoInDistribution_cesaro_of_isDoeblinMinorized (μ₀ := μ₀) hD hn₀ hε hπ hf hf_bdd hZ
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h0
    (fun n ↦ (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      (hf.sub measurable_const).comp (measurable_pi_apply k))).aemeasurable) fun δ hδ ↦ ?_
  set C₀ : ℝ := 2 * (max M 0 + |∫ y, f y ∂π|)
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ ω : ℕ → E,
      dist (((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π))
        (((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π)) < δ := by
    filter_upwards [(tendsto_order.mp (tendsto_sqrt_inv_mul C₀)).2 δ hδ, eventually_ge_atTop 1]
      with n hn hn1 ω
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum_diff : (∑ k ∈ Finset.Icc 1 n, (f (ω k) - ∫ y, f y ∂π)) -
        ∑ k ∈ Finset.range n, (f (ω k) - ∫ y, f y ∂π) =
        (f (ω n) - ∫ y, f y ∂π) - (f (ω 0) - ∫ y, f y ∂π) := by
      have h1 : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have h2 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
    rw [hsum_diff]
    have hbd (x : E) : |f x - ∫ y, f y ∂π| ≤ max M 0 + |∫ y, f y ∂π| :=
      (abs_sub _ _).trans (add_le_add ((hf_bdd x).trans (le_max_left M 0)) le_rfl)
    exact (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hbd (ω n), hbd (ω 0)])) (Real.sqrt_nonneg _)).trans_lt hn
  exact tendsto_const_nhds.congr' <| hsmall.mono fun n hn ↦ by
    dsimp only
    rw [show {ω : ℕ → E | δ ≤ dist (((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.Icc 1 n,
        (f (ω k) - ∫ y, f y ∂π)) (((n : ℝ)⁻¹).sqrt * ∑ k ∈ Finset.range n,
          (f (ω k) - ∫ y, f y ∂π))} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun ω hge ↦ not_lt_of_ge hge (hn ω), measureReal_empty]

end AsymptoticVarianceAndCLT

end Kernel

section BoolWitnesses

private lemma isProbabilityMeasure_half_count_bool :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) :=
  ⟨by
    simp only [_root_.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma integral_half_count_bool (φ : Bool → ℝ) :
    ∫ b, φ b ∂((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) = 2⁻¹ * φ true + 2⁻¹ * φ false := by
  have := isProbabilityMeasure_half_count_bool
  rw [integral_fintype .of_finite, Fintype.sum_bool]; simp [Measure.real]

private lemma withDensity_count_bool_singleton (w : Bool → ℝ≥0∞) (y : Bool) :
    (Measure.count : Measure Bool).withDensity w {y} = w y := by
  rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, lintegral_dirac]

/-- **Positive `[Nontrivial]` Doeblin CLT witness on `Bool`**: the lazy symmetric 2-state chain
`κ = resetMixtureKernel (1 / 2) ((2 : ℝ≥0∞)⁻¹ • Measure.count)` has transition density
`K x y = if x = y then 3 / 4 else 1 / 4 ≥ 1 / 4` wrt `Measure.count`, satisfies Doeblin
minorization with unique invariant measure `π₀ = (2 : ℝ≥0∞)⁻¹ • Measure.count`, and for
`f = {true}.indicator 1` has `poissonSolution = ±1` and `asymptoticVariance = 3 / 4 > 0`. -/
theorem witness_doeblinCLT_pos_bool :
    let π₀ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let κ : Kernel Bool Bool := resetMixtureKernel (1 / 2) π₀
    let f : Bool → ℝ := ({true} : Set Bool).indicator 1
    IsMarkovKernel κ ∧ IsProbabilityMeasure π₀ ∧ κ.Invariant π₀ ∧
      IsDoeblinMinorized κ (1 / 2) π₀ ∧
      (∀ x, κ x = Measure.count.withDensity
        (fun y ↦ ENNReal.ofReal (if x = y then (3 / 4 : ℝ) else 1 / 4))) ∧
      (∀ b, κ.poissonSolution π₀ f b = if b then 1 else -1) ∧
      κ.asymptoticVariance π₀ f = 3 / 4 ∧ 0 < κ.asymptoticVariance π₀ f := by
  intro π₀ κ f
  have hπ₀ : IsProbabilityMeasure π₀ := isProbabilityMeasure_half_count_bool
  have hκ : IsMarkovKernel κ := isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) π₀
  have hinv : κ.Invariant π₀ := invariant_resetMixtureKernel (by norm_num) (by norm_num) π₀
  have hD : IsDoeblinMinorized κ (1 / 2) π₀ :=
    isDoeblinMinorized_resetMixtureKernel (by norm_num) π₀
  have hdens : ∀ x, κ x = Measure.count.withDensity
      (fun y ↦ ENNReal.ofReal (if x = y then (3 / 4 : ℝ) else 1 / 4)) := fun x ↦ by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [resetMixtureKernel_apply', withDensity_count_bool_singleton]
    have hπy : π₀ {y} = ENNReal.ofReal (1 / 2) := by
      simp [π₀, _root_.smul_apply, ENNReal.ofReal_inv_of_pos]
    cases x <;> cases y <;> simp only [Measure.dirac_apply, Set.mem_singleton_iff,
      Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply, hπy, mul_one, mul_zero,
      zero_add, reduceCtorEq, not_false_eq_true, ite_true, ite_false]
    all_goals
      rw [← ENNReal.ofReal_mul (by norm_num)]
      try rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num
  have hint_f : ∫ z, f z ∂π₀ = 1 / 2 := by rw [integral_half_count_bool]; norm_num [f]
  have h34 : (ENNReal.ofReal (3 / 4)).toReal = 3 / 4 := ENNReal.toReal_ofReal (by norm_num)
  have hop (φ : Bool → ℝ) (b : Bool) :
      κ.integralOp φ b = (3 / 4 : ℝ) * φ b + (1 / 4 : ℝ) * φ (!b) := by
    rw [Kernel.integralOp_apply, integral_fintype .of_finite, Fintype.sum_bool, hdens b]
    simp_rw [Measure.real, withDensity_count_bool_singleton]
    cases b
    · simp [h34]; ring
    · simp [h34]
  have hpow : ∀ n b, (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π₀) b =
      (1 / 2 : ℝ) ^ n * (if b then 1 / 2 else -1 / 2) := fun n ↦ by
    induction n with
    | zero =>
      intro b; rw [Kernel.integralOp_pow_zero κ (measurable_of_countable _), pow_zero, one_mul,
        hint_f]; cases b <;> norm_num [f]
    | succ n ih =>
      intro b; rw [Kernel.integralOp_pow_succ κ (measurable_of_countable _)
        (M := 2) (fun y ↦ by rw [hint_f]; cases y <;> norm_num [f]), hop]
      simp_rw [ih]; cases b <;> (simp; ring)
  have hpois (b : Bool) : κ.poissonSolution π₀ f b = if b then 1 else -1 := by
    rw [Kernel.poissonSolution_apply]; simp_rw [hpow]
    rw [tsum_mul_right, tsum_geometric_two]; cases b <;> norm_num
  have hvar : κ.asymptoticVariance π₀ f = 3 / 4 := by
    rw [Kernel.asymptoticVariance_def, integral_half_count_bool]
    have hstep (x : Bool) : ∫ y, (κ.poissonSolution π₀ f y -
        κ.integralOp (κ.poissonSolution π₀ f) x) ^ 2 ∂(κ x) = 3 / 4 := by
      rw [integral_fintype .of_finite, Fintype.sum_bool, hdens x]
      simp_rw [hpois, hop, hpois, Measure.real, withDensity_count_bool_singleton]
      cases x <;> (simp [h34]; norm_num)
    rw [hstep true, hstep false]; norm_num
  exact ⟨hκ, hπ₀, hinv, hD, hdens, hpois, hvar, by linarith⟩

/-- **Negative `[Nontrivial]` witness (periodic deterministic swap on `Bool`)**: the swap kernel
`κ = Kernel.deterministic Bool.not _` has unique invariant probability measure
`π₀ = (2 : ℝ≥0∞)⁻¹ • Measure.count`, yet fails `n₀`-step Doeblin minorization for every `n₀ : ℕ`
and `ε > 0`, satisfies `tvDist ((κ ^ n) ∘ₘ Measure.dirac true) π₀ = 1`, has divergent Neumann
series for `f = {true}.indicator 1`, and its exact Poisson solution `g b = ±(1 / 4)` has
conditional variance `0`. -/
theorem witness_doeblinCLT_neg_swap_bool :
    let π₀ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let κ : Kernel Bool Bool := Kernel.deterministic Bool.not (measurable_of_countable _)
    let f : Bool → ℝ := ({true} : Set Bool).indicator 1
    let g : Bool → ℝ := fun b ↦ if b then 1 / 4 else -(1 / 4)
    κ.Invariant π₀ ∧ (∀ π : Measure Bool, [IsProbabilityMeasure π] → κ.Invariant π → π = π₀) ∧
      (∀ (n₀ : ℕ) (ε : ℝ) (ν : Measure Bool), 0 < ε → ¬ IsDoeblinMinorized (κ ^ n₀) ε ν) ∧
      (∀ n : ℕ, tvDist ((κ ^ n) ∘ₘ Measure.dirac true) π₀ = 1) ∧
      (¬ Summable fun n : ℕ ↦ (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π₀) true) ∧
      (∀ b, g b - κ.integralOp g b = f b - ∫ z, f z ∂π₀) ∧
      (∫ x, (∫ y, (g y - κ.integralOp g x) ^ 2 ∂(κ x)) ∂π₀ = 0) := by
  intro π₀ κ f g
  have hπ₀ : IsProbabilityMeasure π₀ := isProbabilityMeasure_half_count_bool
  have hcomp_app (μ : Measure Bool) (b : Bool) : (κ ∘ₘ μ) {b} = μ {!b} := by
    rw [Measure.bind_apply (measurableSet_singleton b) κ.aemeasurable]
    simp only [κ, Kernel.deterministic_apply, Measure.dirac_apply]
    rw [lintegral_fintype, Fintype.sum_bool]; cases b <;> simp
  have hinv : κ.Invariant π₀ := Measure.ext_of_singleton fun b ↦ by
    rw [hcomp_app]; simp [π₀, _root_.smul_apply]
  have huniq : ∀ π : Measure Bool, [IsProbabilityMeasure π] → κ.Invariant π → π = π₀ := by
    intro π _ hπ
    have htf : π {true} = π {false} := by
      simpa [hcomp_app] using (congrArg (fun m : Measure Bool ↦ m {true}) hπ.def).symm
    have hsum : π {true} + π {false} = 1 := by
      rw [← measure_union (by simp) (measurableSet_singleton false),
        show ({true} ∪ {false} : Set Bool) = Set.univ by ext b; cases b <;> simp, measure_univ]
    have hhalf : π {true} = (2 : ℝ≥0∞)⁻¹ := by
      rw [← htf, ← two_mul] at hsum
      calc π {true} = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * π {true}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        _ = (2 : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
    exact Measure.ext_of_singleton fun b ↦ by cases b <;> simp [π₀, _root_.smul_apply, ← htf, hhalf]
  have hpow_dirac (n : ℕ) (b : Bool) : (κ ^ n) b = Measure.dirac (Bool.not^[n] b) := by
    induction n generalizing b with
    | zero => rw [pow_zero, Kernel.one_def, Kernel.id_apply]; rfl
    | succ n ih =>
      rw [show (κ ^ (n + 1) : Kernel Bool Bool) = κ ∘ₖ (κ ^ n) by
        rw [show n + 1 = 1 + n by omega, Kernel.pow_add, pow_one],
        Kernel.comp_apply, ih, Measure.dirac_bind κ.measurable]
      simp [κ, Kernel.deterministic_apply, Function.iterate_succ_apply']
  have hnotD : ∀ n₀ ε ν, 0 < ε → ¬ IsDoeblinMinorized (κ ^ n₀) ε ν := fun n₀ ε ν hε hD ↦ by
    have := (isDoeblinMinorized_iff.mp hD).2.1
    set b₀ := Bool.not^[n₀] true
    have hnot_inj : Function.Injective Bool.not := fun a b h ↦ by cases a <;> cases b <;> simp_all
    have hne : Bool.not^[n₀] false ≠ b₀ := (hnot_inj.iterate n₀).ne (by decide)
    have hkill (x y : Bool) (hxy : Bool.not^[n₀] x ≠ y) : ν {y} = 0 := by
      have h := hD.le_apply x (measurableSet_singleton y)
      rw [hpow_dirac, Measure.dirac_apply' _ (measurableSet_singleton y),
        Set.indicator_of_notMem (by simp [hxy]), nonpos_iff_eq_zero, mul_eq_zero] at h
      exact h.resolve_left (ENNReal.ofReal_pos.mpr hε).ne'
    have huniv : ν Set.univ = 0 := by
      rw [show (Set.univ : Set Bool) = {b₀} ∪ {!b₀} by ext x; cases x <;> cases b₀ <;> simp,
        measure_union (by cases b₀ <;> simp) (measurableSet_singleton _),
        hkill false b₀ hne, hkill true (!b₀) (by simp [b₀]), add_zero]
    exact absurd (huniv.symm.trans (measure_univ (μ := ν))) (by norm_num)
  have htv (n : ℕ) : tvDist ((κ ^ n) ∘ₘ Measure.dirac true) π₀ = 1 := by
    rw [Measure.dirac_bind (κ ^ n).measurable, hpow_dirac, tvDist_dirac_left]
    simp [π₀, Measure.real, _root_.smul_apply]; norm_num
  have hint_f : ∫ z, f z ∂π₀ = 1 / 2 := by rw [integral_half_count_bool]; norm_num [f]
  have hnsum : ¬ Summable fun n : ℕ ↦ (κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π₀) true := by
    intro hs; have h0 := hs.tendsto_atTop_zero.abs
    have habs (n : ℕ) : |(κ ^ n).integralOp (fun y ↦ f y - ∫ z, f z ∂π₀) true| = 1 / 2 := by
      rw [Kernel.integralOp_apply, hpow_dirac, integral_dirac, hint_f]
      cases (Bool.not^[n] true) <;> norm_num [f]
    simp_rw [habs] at h0; have heq := tendsto_nhds_unique h0 tendsto_const_nhds; norm_num at heq
  have hpois (b : Bool) : g b - κ.integralOp g b = f b - ∫ z, f z ∂π₀ := by
    rw [Kernel.integralOp_apply, hint_f]; simp only [κ, Kernel.deterministic_apply, integral_dirac]
    cases b <;> norm_num [f, g]
  have hvar0 : ∫ x, (∫ y, (g y - κ.integralOp g x) ^ 2 ∂(κ x)) ∂π₀ = 0 := by
    have h0 (x : Bool) : ∫ y, (g y - κ.integralOp g x) ^ 2 ∂(κ x) = 0 := by
      rw [Kernel.integralOp_apply]; simp [κ, Kernel.deterministic_apply, integral_dirac]
    simp_rw [h0]; simp
  exact ⟨hinv, huniq, hnotD, htv, hnsum, hpois, hvar0⟩

end BoolWitnesses
end ProbabilityTheory
