module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Kernel.Composition.Power
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Geometric Ergodicity and Geometric Convergence Rate of Markov Kernels

This module defines geometric ergodicity and the geometric convergence rate $\rho_* \in [0, 1]$
for a Markov transition kernel $\kappa : \mathrm{Kernel}\ E\ E$ with respect to a stationary
probability distribution $\pi : \mathrm{Measure}\ E$.

Following Nummelin (1984) and Tierney (1994), $\kappa$ is geometrically ergodic with respect to
$\pi$ if there exist a measurable extended-real-valued function
$M : E \to \mathbb{R}_{\ge 0}^\infty$ with $\int_E M(u)\, \pi(\mathrm{d}u) < \infty$ and
$\rho \in [0, 1)$ such that
$$\|\kappa^n(u, \cdot) - \pi(\cdot)\|_{\mathrm{TV}} \le M(u)\,\rho^n$$
for all $n \in \mathbb{N}$ and $u \in E$. The geometric convergence rate $\rho_*$ is the infimum
over all $\rho \in [0, 1]$ admitting such an integrable envelope $M$.

## Main declarations

- `ProbabilityTheory.Kernel.IsGeometricallyErgodic`: $\pi$-integrable geometric ergodicity.
- `ProbabilityTheory.Kernel.geometricRateSet`: candidate geometric decay bases $\rho \in [0, 1]$.
- `ProbabilityTheory.Kernel.geometricConvergenceRate`: infimum geometric convergence rate $\rho_*$.
- `ProbabilityTheory.Kernel.IsAEFiniteGeometricallyErgodic`: $\pi$-a.e.-finite geometric
  ergodicity.
- `ProbabilityTheory.Kernel.isGeometricallyErgodic_iff_geometricConvergenceRate_lt_one`:
  equivalence between geometric ergodicity and $\rho_* < 1$.
- `ProbabilityTheory.Kernel.isGeometricallyErgodic_of_tvDist`: bridge from real-valued total
  variation bounds.
- `ProbabilityTheory.Kernel.isGeometricallyErgodic_of_isDoeblinMinorized`: bridge from uniform
  Doeblin minorization.
- `ProbabilityTheory.Kernel.geometricConvergenceRate_const` and
  `ProbabilityTheory.Kernel.not_isGeometricallyErgodic_id_bool`: base-case and sharpness examples.

## Source correspondence

- Esa Nummelin, *General Irreducible Markov Chains and Non-negative Operators*, Cambridge
  University Press, 1984.
- Luke Tierney, "Markov chains for exploring posterior distributions", *Annals of Statistics* 22
  (1994), 1701–1728.
- Gareth O. Roberts and Jeffrey S. Rosenthal, "Geometric ergodicity and hybrid Markov chains",
  *Electronic Communications in Probability* 2 (1997), 13–25, Proposition 2.1.

## References

* Zhumengmeng Jin, James P. Hobert, *On the convergence rate of the "out-of-order" block Gibbs
  sampler*, arXiv:2110.14611 (2021) (source licensed under CC BY 4.0).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace ProbabilityTheory.Kernel

section Definitions

variable {E : Type*} [MeasurableSpace E]

/-- A Markov kernel `κ` is geometrically ergodic with respect to `π` if there exist a measurable
extended-real-valued function `M : E → ℝ≥0∞` with `∫⁻ u, M u ∂π < ∞` and a base `ρ ∈ [0, 1)` such
that `etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)` for all `n : ℕ` and `u : E`. -/
@[expose] def IsGeometricallyErgodic (κ : Kernel E E) (π : Measure E) : Prop :=
  ∃ (M : E → ℝ≥0∞) (ρ : ℝ), Measurable M ∧ ∫⁻ u, M u ∂π < ∞ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)

/-- Unfolding lemma for `IsGeometricallyErgodic`. -/
theorem isGeometricallyErgodic_def (κ : Kernel E E) (π : Measure E) :
    κ.IsGeometricallyErgodic π =
      (∃ (M : E → ℝ≥0∞) (ρ : ℝ), Measurable M ∧ ∫⁻ u, M u ∂π < ∞ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)) := rfl

/-- Characterization of `IsGeometricallyErgodic`. -/
@[simp, grind =]
theorem isGeometricallyErgodic_iff {κ : Kernel E E} {π : Measure E} :
    κ.IsGeometricallyErgodic π ↔
      ∃ (M : E → ℝ≥0∞) (ρ : ℝ), Measurable M ∧ ∫⁻ u, M u ∂π < ∞ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n) := Iff.rfl

/-- The set of candidate geometric decay bases `ρ ∈ [0, 1]` for which `κ` admits a measurable
`π`-integrable envelope `M : E → ℝ≥0∞` satisfying
`etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)` for all `n : ℕ` and `u : E`. -/
@[expose] def geometricRateSet (κ : Kernel E E) (π : Measure E) : Set ℝ :=
  {ρ : ℝ | 0 ≤ ρ ∧ ρ ≤ 1 ∧ ∃ M : E → ℝ≥0∞, Measurable M ∧ ∫⁻ u, M u ∂π < ∞ ∧
    ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)}

/-- Unfolding lemma for `geometricRateSet`. -/
theorem geometricRateSet_def (κ : Kernel E E) (π : Measure E) :
    κ.geometricRateSet π =
      {ρ : ℝ | 0 ≤ ρ ∧ ρ ≤ 1 ∧ ∃ M : E → ℝ≥0∞, Measurable M ∧ ∫⁻ u, M u ∂π < ∞ ∧
        ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)} := rfl

/-- Membership characterization for `geometricRateSet`. -/
@[simp, grind =]
theorem mem_geometricRateSet_iff {κ : Kernel E E} {π : Measure E} {ρ : ℝ} :
    ρ ∈ κ.geometricRateSet π ↔
      0 ≤ ρ ∧ ρ ≤ 1 ∧ ∃ M : E → ℝ≥0∞, Measurable M ∧ ∫⁻ u, M u ∂π < ∞ ∧
        ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n) := Iff.rfl

/-- The geometric convergence rate `ρ_*` of a Markov kernel `κ` with respect to `π`, defined as
the infimum over `ρ ∈ [0, 1]` admitting a `π`-integrable envelope `M : E → ℝ≥0∞` such that
`etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)` for all `n : ℕ` and `u : E`. -/
@[expose] noncomputable def geometricConvergenceRate (κ : Kernel E E) (π : Measure E) : ℝ :=
  sInf (κ.geometricRateSet π)

/-- Unfolding lemma for `geometricConvergenceRate`. -/
theorem geometricConvergenceRate_def (κ : Kernel E E) (π : Measure E) :
    κ.geometricConvergenceRate π = sInf (κ.geometricRateSet π) := rfl

/-- Alternative geometric ergodicity condition in which the envelope `M : E → ℝ≥0∞` is assumed
finite `π`-almost everywhere rather than `π`-integrable. -/
@[expose] def IsAEFiniteGeometricallyErgodic (κ : Kernel E E) (π : Measure E) : Prop :=
  ∃ (M : E → ℝ≥0∞) (ρ : ℝ), Measurable M ∧ (∀ᵐ u ∂π, M u < ∞) ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)

/-- Unfolding lemma for `IsAEFiniteGeometricallyErgodic`. -/
theorem isAEFiniteGeometricallyErgodic_def (κ : Kernel E E) (π : Measure E) :
    κ.IsAEFiniteGeometricallyErgodic π =
      (∃ (M : E → ℝ≥0∞) (ρ : ℝ), Measurable M ∧ (∀ᵐ u ∂π, M u < ∞) ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n)) := rfl

/-- Characterization of `IsAEFiniteGeometricallyErgodic`. -/
@[simp, grind =]
theorem isAEFiniteGeometricallyErgodic_iff {κ : Kernel E E} {π : Measure E} :
    κ.IsAEFiniteGeometricallyErgodic π ↔
      ∃ (M : E → ℝ≥0∞) (ρ : ℝ), Measurable M ∧ (∀ᵐ u ∂π, M u < ∞) ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (n : ℕ) (u : E), etvDist ((κ ^ n) u) π ≤ M u * ENNReal.ofReal (ρ ^ n) := Iff.rfl

/-- `π`-integrable geometric ergodicity implies `π`-a.e.-finite geometric ergodicity. -/
theorem IsGeometricallyErgodic.isAEFiniteGeometricallyErgodic {κ : Kernel E E} {π : Measure E}
    (h : κ.IsGeometricallyErgodic π) : κ.IsAEFiniteGeometricallyErgodic π := by
  rcases h with ⟨M, ρ, hM, hMint, hρ0, hρ1, hbound⟩
  exact ⟨M, ρ, hM, ae_lt_top hM hMint.ne, hρ0, hρ1, hbound⟩

end Definitions

section RateProperties

variable {E : Type*} [MeasurableSpace E]

/-- The trivial decay base `ρ = 1` always belongs to `geometricRateSet κ π` for any Markov
kernel `κ` and probability measure `π`, via the constant envelope `M ≡ 2`. -/
theorem one_mem_geometricRateSet (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E)
    [IsProbabilityMeasure π] : (1 : ℝ) ∈ κ.geometricRateSet π := by
  refine ⟨zero_le_one, le_rfl, fun _ ↦ 2, measurable_const, ?_, ?_⟩
  · simp [measure_univ]
  · intro n u
    calc etvDist ((κ ^ n) u) π
        ≤ ((κ ^ n) u) Set.univ + π Set.univ := etvDist_le_add
      _ = 2 := by simp [measure_univ]; norm_num
      _ = 2 * ENNReal.ofReal ((1 : ℝ) ^ n) := by simp

/-- For a Markov kernel `κ` and probability measure `π`, `geometricRateSet κ π` is nonempty. -/
theorem geometricRateSet_nonempty (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E)
    [IsProbabilityMeasure π] : (κ.geometricRateSet π).Nonempty :=
  ⟨1, one_mem_geometricRateSet κ π⟩

/-- `geometricRateSet κ π` is always bounded below by `0`. -/
theorem geometricRateSet_bddBelow (κ : Kernel E E) (π : Measure E) :
    BddBelow (κ.geometricRateSet π) :=
  ⟨0, fun _ hρ ↦ hρ.1⟩

/-- The geometric convergence rate is always non-negative. -/
theorem geometricConvergenceRate_nonneg (κ : Kernel E E) (π : Measure E) :
    0 ≤ κ.geometricConvergenceRate π :=
  Real.sInf_nonneg fun _ hρ ↦ hρ.1

/-- The geometric convergence rate of a Markov kernel with respect to a probability measure is
at most `1`. -/
theorem geometricConvergenceRate_le_one (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E)
    [IsProbabilityMeasure π] : κ.geometricConvergenceRate π ≤ 1 :=
  csInf_le (geometricRateSet_bddBelow κ π) (one_mem_geometricRateSet κ π)

/-- A Markov kernel `κ` is geometrically ergodic with respect to a probability measure `π` if and
only if its geometric convergence rate is strictly less than `1`. -/
theorem isGeometricallyErgodic_iff_geometricConvergenceRate_lt_one (κ : Kernel E E)
    [IsMarkovKernel κ] (π : Measure E) [IsProbabilityMeasure π] :
    κ.IsGeometricallyErgodic π ↔ κ.geometricConvergenceRate π < 1 := by
  constructor
  · rintro ⟨M, ρ, hM, hMint, hρ0, hρ1, hbound⟩
    have hmem : ρ ∈ κ.geometricRateSet π := ⟨hρ0, hρ1.le, M, hM, hMint, hbound⟩
    exact (csInf_le (geometricRateSet_bddBelow κ π) hmem).trans_lt hρ1
  · intro hlt
    obtain ⟨ρ, hmem, hρ1⟩ := (csInf_lt_iff (geometricRateSet_bddBelow κ π)
      (geometricRateSet_nonempty κ π)).mp hlt
    rcases hmem with ⟨hρ0, _, M, hM, hMint, hbound⟩
    exact ⟨M, ρ, hM, hMint, hρ0, hρ1, hbound⟩

/-- Two Markov chains sharing the exact same set of candidate geometric decay bases have equal
geometric convergence rates. -/
theorem geometricConvergenceRate_eq_of_geometricRateSet_eq {E₁ E₂ : Type*}
    [MeasurableSpace E₁] [MeasurableSpace E₂] {κ₁ : Kernel E₁ E₁} {π₁ : Measure E₁}
    {κ₂ : Kernel E₂ E₂} {π₂ : Measure E₂}
    (h : κ₁.geometricRateSet π₁ = κ₂.geometricRateSet π₂) :
    κ₁.geometricConvergenceRate π₁ = κ₂.geometricConvergenceRate π₂ := by
  simp only [geometricConvergenceRate_def, h]

/-- Bridge from real-valued total variation decay `tvDist ((κ ^ n) u) π ≤ M u * ρ ^ n` with a
non-negative measurable `π`-integrable envelope `M : E → ℝ` to `IsGeometricallyErgodic`. -/
theorem isGeometricallyErgodic_of_tvDist (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E)
    [IsProbabilityMeasure π] {M : E → ℝ} (hM : Measurable M) (hM0 : ∀ u, 0 ≤ M u)
    (hMint : Integrable M π) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hbound : ∀ (n : ℕ) (u : E), tvDist ((κ ^ n) u) π ≤ M u * ρ ^ n) :
    κ.IsGeometricallyErgodic π := by
  refine ⟨fun u ↦ ENNReal.ofReal (M u), ρ, hM.ennreal_ofReal, ?_, hρ0, hρ1, ?_⟩
  · simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hM0 _)] using
      hMint.hasFiniteIntegral.lt_top
  · intro n u
    rw [← ofReal_tvDist ((κ ^ n) u) π, ← ENNReal.ofReal_mul (hM0 u)]
    exact ENNReal.ofReal_le_ofReal (hbound n u)

/-- Uniform Doeblin minorization with `0 < ε` implies geometric ergodicity with respect to any
stationary probability measure `π`. -/
theorem isGeometricallyErgodic_of_isDoeblinMinorized {κ : Kernel E E} [IsMarkovKernel κ]
    {ε : ℝ} {ν : Measure E} (hmin : IsDoeblinMinorized κ ε ν) (hε : 0 < ε)
    {π : Measure E} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    κ.IsGeometricallyErgodic π := by
  by_cases hE : Nonempty E
  · have hε1 : ε ≤ 1 := hmin.eps_le_one
    refine ⟨fun _ ↦ 2, 1 - ε, measurable_const, by simp [measure_univ],
      sub_nonneg.mpr hε1, sub_lt_self 1 hε, fun n u ↦ ?_⟩
    have hu : (κ ^ n) u = ((κ ^ n : Kernel E E) ∘ₘ Measure.dirac u) := by
      rw [Measure.dirac_bind (Kernel.measurable _)]
    have hπn : ((κ ^ n : Kernel E E) ∘ₘ π) = π := hπ.pow_comp n
    rw [hu, ← hπn, ENNReal.ofReal_pow (sub_nonneg.mpr hε1) n]
    exact hmin.etvDist_pow_comp_le (μ := Measure.dirac u) (μ' := π) n
  · refine ⟨fun _ ↦ 2, 0, measurable_const, by simp [measure_univ],
      le_rfl, zero_lt_one, fun _ u ↦ False.elim (hE ⟨u⟩)⟩

end RateProperties

section Examples

/-- The constant Markov kernel `Kernel.const E π` is geometrically ergodic with respect to `π`
and has geometric convergence rate `0`. -/
theorem geometricConvergenceRate_const {E : Type*} [MeasurableSpace E] (π : Measure E)
    [IsProbabilityMeasure π] : (Kernel.const E π).geometricConvergenceRate π = 0 := by
  have h0 : (0 : ℝ) ∈ (Kernel.const E π).geometricRateSet π := by
    refine ⟨le_rfl, zero_le_one, fun _ ↦ 2, measurable_const, by simp [measure_univ], fun n u ↦ ?_⟩
    cases n with
    | zero =>
      simp only [pow_zero, Kernel.one_def, Kernel.id_apply, ENNReal.ofReal_one, mul_one]
      calc etvDist (Measure.dirac u) π
          ≤ (Measure.dirac u) Set.univ + π Set.univ := etvDist_le_add
        _ = 2 := by simp [measure_univ]; norm_num
    | succ m =>
      have hconst : ((Kernel.const E π) ^ (m + 1)) u = π := by
        induction m with
        | zero => simp
        | succ k _ =>
          rw [pow_succ']
          change ((Kernel.const E π) ∘ₖ ((Kernel.const E π) ^ (k + 1))) u = π
          rw [Kernel.const_comp', Kernel.const_apply]
      simp [hconst]
  exact le_antisymm (csInf_le (geometricRateSet_bddBelow _ _) h0)
    (geometricConvergenceRate_nonneg _ _)

/-- The identity kernel `Kernel.id` on `Bool` is not geometrically ergodic with respect to the
fair Bernoulli measure `π = (1/2) δ_false + (1/2) δ_true` (sharpness example at `ρ_* = 1`). -/
theorem not_isGeometricallyErgodic_id_bool :
    let π : Measure Bool :=
      ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
    ¬ (Kernel.id : Kernel Bool Bool).IsGeometricallyErgodic π := by
  intro π hge
  have hπ : IsProbabilityMeasure π := by
    constructor
    simp only [π, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rcases hge with ⟨M, ρ, hM, hMint, hρ0, hρ1, hbound⟩
  have hpos_dist : 0 < etvDist (Measure.dirac false) π := by
    refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
    have heq : Measure.dirac false = π := etvDist_eq_zero_iff.mp hzero
    have h0 := congrArg (fun μ : Measure Bool ↦ μ {true}) heq
    simp [π] at h0
    exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top h0.symm
  have hpow : ∀ n : ℕ, ((Kernel.id : Kernel Bool Bool) ^ n) false = Measure.dirac false := by
    intro n
    rw [← Kernel.one_def, one_pow, Kernel.one_def, Kernel.id_apply]
  have hMfalse_ne_top : M false ≠ ∞ := by
    have hle : M false * π {false} ≤ ∫⁻ u, M u ∂π :=
      (mul_le_mul_right (measure_mono (Set.singleton_subset_iff.mpr (le_refl (M false)))) _).trans
        (mul_meas_ge_le_lintegral₀ (μ := π) hM.aemeasurable (M false))
    intro htop
    rw [htop, ENNReal.top_mul] at hle
    · exact not_top_lt (hle.trans_lt hMint)
    · simp [π]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ M false * ENNReal.ofReal (ρ ^ n))
      Filter.atTop (nhds 0) := by
    have hρ_tendsto : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (ρ ^ n))
        Filter.atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hρ_tendsto (Or.inr hMfalse_ne_top)
  have hle0 : etvDist (Measure.dirac false) π ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun n ↦ by simpa [hpow n] using hbound n false)
  exact not_lt_of_ge hle0 hpos_dist

end Examples

end ProbabilityTheory.Kernel
