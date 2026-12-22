module

public import PaperLib.Probability.BranchingProcess.CountableSubstitution
public import PaperLib.Probability.BranchingProcess.MultitypeLimit
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Martingale.Convergence

/-!
# Countable-Offspring Kesten–Stigum Martingale, Extinction Multiplicativity, and Limit Positivity

Extends `PaperLib.Probability.BranchingProcess.MultitypeLimit` and
`PaperLib.Probability.BranchingProcess.CountableSubstitution` to multitype stochastic
substitution processes with arbitrary countable offspring choice spaces `[∀ i, Countable (κ i)]`:

1. **`L log L` moment dominance and multi-step shift covariance**:
   `summable_mul_cast_of_summable_mul_log`, `substLimit_shift_add`, and
   `isStochasticSubstitutionProcess_shift_add`.
2. **Countable Kesten–Stigum martingale, Doob `L^1` a.s. convergence, `L^2` mean preservation,
   and subcritical extinction**: `substMartingale_martingale_countable`,
   `integral_substMartingale_eq_countable`, `integral_sum_le_pow_countable`,
   `ae_tendsto_substLimit_countable`, `tendsto_eLpNorm_substLimit_countable`,
   `integral_substLimit_eq_countable`, and `ae_substLimit_eq_zero_of_lt_one_countable`.
3. **Canonical path-law equivalence and extinction multiplicativity**:
   `map_process_eq_canonicalSubstProcess_countable`, `substLimit_comp_eq_canonical_countable`, and
   `canonical_extinction_eq_prod_countable`.
4. **Canonical zero-limit probabilities and Lévy upward positivity on non-extinction**:
   `canonicalZeroLimitProb`, `canonicalZeroLimitProb_eq_tsum`,
   `canonicalZeroLimitProb_lt_one_of_integral_pos`,
   `canonicalZeroLimitProb_lt_one_forall_of_isPrimitive`, and
   `ae_substLimit_pos_of_prob_eq_zero_lt_one_countable`.
5. **Infinite-support supercritical and subcritical sharpness witnesses**:
   `exists_fin2_countable_substLimit_pos_witness` and
   `exists_fin1_countable_subcritical_substLimit_eq_zero_witness`.

Every theorem in this module is proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.summable_mul_cast_of_summable_mul_log`,
  `ProbabilityTheory.substLimit_shift_add`,
  `ProbabilityTheory.isStochasticSubstitutionProcess_shift_add`
* `ProbabilityTheory.substMartingale_martingale_countable`,
  `ProbabilityTheory.integral_substMartingale_eq_countable`,
  `ProbabilityTheory.integral_sum_le_pow_countable`,
  `ProbabilityTheory.ae_tendsto_substLimit_countable`
* `ProbabilityTheory.memLp_substMartingale_two_countable`,
  `ProbabilityTheory.tendsto_eLpNorm_substLimit_countable`,
  `ProbabilityTheory.integral_substLimit_eq_countable`,
  `ProbabilityTheory.ae_substLimit_eq_zero_of_lt_one_countable`
* `ProbabilityTheory.map_process_eq_canonicalSubstProcess_countable`,
  `ProbabilityTheory.substLimit_comp_eq_canonical_countable`,
  `ProbabilityTheory.canonical_extinction_eq_prod_countable`
* `ProbabilityTheory.canonicalZeroLimitProb`,
  `ProbabilityTheory.canonicalZeroLimitProb_eq_measureReal`,
  `ProbabilityTheory.canonicalZeroLimitProb_eq_tsum`,
  `ProbabilityTheory.canonicalZeroLimitProb_lt_one_of_process_integral_pos`,
  `ProbabilityTheory.canonicalZeroLimitProb_lt_one_of_integral_pos`,
  `ProbabilityTheory.canonicalZeroLimitProb_lt_one_forall_of_isPrimitive`,
  `ProbabilityTheory.ae_substLimit_pos_of_prob_eq_zero_lt_one_countable`
* `ProbabilityTheory.exists_fin2_countable_substLimit_pos_witness`,
  `ProbabilityTheory.exists_fin1_countable_subcritical_substLimit_eq_zero_witness`

## References

* Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai, Yu-Liang Wu, *Projected Spread Models*,
  arXiv:2501.01091 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. `L log L` moment dominance and multi-step shift covariance -/

section MomentAndShift

private lemma nat_cast_mul_log_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hn))

private lemma nat_cast_le_two_add_mul_log (n : ℕ) :
    (n : ℝ) ≤ 2 + (n : ℝ) * Real.log (n : ℝ) := by
  by_cases hn : n ≤ 2
  · linarith [show (n : ℝ) ≤ 2 by exact_mod_cast hn, nat_cast_mul_log_nonneg n]
  · have hn3 : 3 ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
    have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hn3
    have hlog : 1 < Real.log (n : ℝ) := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp
    linarith [mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg n)]

private lemma tsum_pmf_toReal_eq_one {α : Type*} (μ : PMF α) : ∑' a : α, (μ a).toReal = 1 := by
  have h := ENNReal.tsum_toReal_eq (fun a ↦ μ.apply_ne_top a)
  rw [μ.tsum_coe, ENNReal.toReal_one] at h; exact h.symm

private lemma isProbabilityMeasure_cond_of_ne_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {A : Set Ω} (hA : μ A ≠ 0) :
    IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) :=
  ⟨by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply .univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hA (measure_ne_top μ A)⟩

/-- For any discrete probability mass function `μ : PMF α` and `ℕ`-valued observable `f : α → ℕ`,
summability of the `L log L` series `∑' a, (μ a).toReal * (f a * log (f a))` implies summability
of the first-moment series `∑' a, (μ a).toReal * f a`. -/
theorem summable_mul_cast_of_summable_mul_log {α : Type*} (μ : PMF α) (f : α → ℕ)
    (h : Summable fun a ↦ (μ a).toReal * ((f a : ℝ) * Real.log (f a : ℝ))) :
    Summable fun a ↦ (μ a).toReal * (f a : ℝ) := by
  have hpmf : Summable fun a : α ↦ (μ a).toReal := ENNReal.summable_toReal μ.tsum_coe_ne_top
  refine Summable.of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    (fun a ↦ ?_) ((hpmf.mul_right 2).add h)
  calc (μ a).toReal * (f a : ℝ)
      ≤ (μ a).toReal * (2 + (f a : ℝ) * Real.log (f a : ℝ)) :=
        mul_le_mul_of_nonneg_left (nat_cast_le_two_add_mul_log (f a)) ENNReal.toReal_nonneg
    _ = (μ a).toReal * 2 + (μ a).toReal * ((f a : ℝ) * Real.log (f a : ℝ)) := mul_add _ _ _

/-- Multi-step time-shift scaling identity for the Kesten–Stigum limit: shifting `α` forward by `t`
generations multiplies `substLimit` by `ρ ^ t` whenever `ρ ≠ 0`. -/
theorem substLimit_shift_add {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) (r : ι → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℕ) (ω : Ω) :
    substLimit (fun s ↦ α (s + t)) r ρ ω = ρ ^ t * substLimit α r ρ ω := by
  induction t with
  | zero => simp
  | succ t ih =>
    have heq : (fun s ↦ α (s + (t + 1))) = fun s ↦ (fun k ↦ α (k + t)) (s + 1) := by
      ext s ω' j; exact congrArg (fun u ↦ α u ω' j) (by omega)
    rw [heq, substLimit_shift (fun k ↦ α (k + t)) r hρ ω, ih, pow_succ', mul_assoc]

/-- Shifting time forward by `k` generations in both filtration and process preserves
`IsStochasticSubstitutionProcess`. -/
theorem isStochasticSubstitutionProcess_shift_add {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) (k : ℕ) :
    let ℱ' : Filtration ℕ m0 :=
      ⟨fun t ↦ ℱ (t + k), fun _ _ h ↦ ℱ.mono (Nat.add_le_add_right h k), fun t ↦ ℱ.le (t + k)⟩
    IsStochasticSubstitutionProcess ℱ' μ p offspring (fun t ↦ α (t + k)) :=
  ⟨fun t ↦ hproc.adapted (t + k),
    fun t B hB n y ↦ by
      simpa only [Nat.add_right_comm t 1 k] using hproc.branch_law (t + k) B hB n y⟩

end MomentAndShift

/-! ### 2. Countable-offspring Kesten–Stigum martingale and convergence -/

section CountableKestenStigum

/-- Under first-moment summability of the offspring laws, the normalized scalar projection
`substMartingale α r ρ` is an `ℱ`-martingale whenever
`countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r`, `0 < ρ`, and `∑ i, α 0 · i` is
integrable. -/
theorem substMartingale_martingale_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) :
    Martingale (substMartingale α r ρ) ℱ μ := by
  have hfun (t : ℕ) : substMartingale α r ρ t = fun ω ↦ (∑ i, (α t ω i : ℝ) * r i) / ρ ^ t := by
    ext ω; exact substMartingale_def α r ρ t ω
  have hadapt : StronglyAdapted ℱ (substMartingale α r ρ) := fun t ↦ by
    rw [hfun t]; exact ((Finset.measurable_sum _ fun i _ ↦ (measurable_from_top.comp
      ((measurable_pi_apply i).comp (hproc.adapted t))).mul_const _).div_const _).stronglyMeasurable
  have hint (t : ℕ) : Integrable (substMartingale α r ρ t) μ := by
    rw [hfun t]; exact (integrable_dotProduct_of_integrable_sum hproc.adapted
      (integrable_sum_of_integrable_zero_countable hsumm hproc h0 t) r).div_const _
  refine martingale_of_setIntegral_eq_succ hadapt hint fun t B hB ↦ ?_
  have hdot_int (s : ℕ) : Integrable (fun ω ↦ ∑ j, (α s ω j : ℝ) * r j) μ :=
    integrable_dotProduct_of_integrable_sum hproc.adapted
      (integrable_sum_of_integrable_zero_countable hsumm hproc h0 s) r
  have hmul_eq (ω : Ω) :
      ∑' y : ι → ℕ, (branchStepPMF p offspring (α t ω) y).toReal * ∑ j, (y j : ℝ) * r j =
        ρ * ∑ i, (α t ω i : ℝ) * r i := by
    rw [tsum_branchStepPMF_mul_dotProduct_eq_mulVec_countable p offspring hsumm, hM]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcond := setIntegral_comp_succ_eq_countable hproc hB (fun y ↦ ∑ j, (y j : ℝ) * r j)
    (hdot_int (t + 1)) (by simp_rw [hmul_eq]; exact (hdot_int t).const_mul ρ)
  simp_rw [hmul_eq, integral_const_mul] at hcond
  simp_rw [substMartingale_def, div_eq_inv_mul, integral_const_mul, hcond, pow_succ', mul_inv]
  field_simp [hρ.ne']

/-- Constant expectation of `substMartingale α r ρ t` across generations `t` under first-moment
summability of the offspring laws. -/
theorem integral_substMartingale_eq_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) (t : ℕ) :
    ∫ ω, substMartingale α r ρ t ω ∂μ = ∫ ω, substMartingale α r ρ 0 ω ∂μ := by
  simpa using ((substMartingale_martingale_countable hsumm hproc hρ hM h0).setIntegral_eq
    (Nat.zero_le t) MeasurableSet.univ).symm

/-- Expected total population bound `𝔼[∑ i, α t · i] ≤ (min_i r i)⁻¹ * ρ^t * 𝔼[W_0]` under
first-moment summability when `countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r` with
`∀ i, 0 < r i` and `0 < ρ`. -/
theorem integral_sum_le_pow_countable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) (t : ℕ) :
    ∫ ω, ∑ i, (α t ω i : ℝ) ∂μ ≤
      (Finset.univ.inf' Finset.univ_nonempty r)⁻¹ * ρ ^ t *
        ∫ ω, substMartingale α r ρ 0 ω ∂μ := by
  set rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i
  have hpt (ω : Ω) : ∑ i, (α t ω i : ℝ) ≤ rmin⁻¹ * ∑ i, (α t ω i : ℝ) * r i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hri : 1 ≤ rmin⁻¹ * r i := by
      rw [← div_eq_inv_mul, one_le_div hrmin_pos]; exact Finset.inf'_le _ (Finset.mem_univ i)
    calc (α t ω i : ℝ) = (α t ω i : ℝ) * 1 := (mul_one _).symm
      _ ≤ (α t ω i : ℝ) * (rmin⁻¹ * r i) := mul_le_mul_of_nonneg_left hri (Nat.cast_nonneg _)
      _ = rmin⁻¹ * ((α t ω i : ℝ) * r i) := by ring
  refine (integral_mono (integrable_sum_of_integrable_zero_countable hsumm hproc h0 t)
    ((integrable_dotProduct_of_integrable_sum hproc.adapted
      (integrable_sum_of_integrable_zero_countable hsumm hproc h0 t) r).const_mul _)
    hpt).trans_eq ?_
  rw [integral_const_mul, ← integral_substMartingale_eq_countable hsumm hproc hρ hM h0 t]
  simp_rw [substMartingale_def, div_eq_inv_mul, integral_const_mul]
  rw [← mul_assoc, mul_assoc rmin⁻¹ (ρ ^ t), mul_inv_cancel₀ (pow_ne_zero t hρ.ne'), mul_one]

private lemma ae_tendsto_substLimit_of_integrable_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 (substLimit α r ρ ω)) := by
  have hm := substMartingale_martingale_countable hsumm hproc hρ hM h0
  let R : ℝ≥0 := Real.toNNReal (∫ ω, substMartingale α r ρ 0 ω ∂μ)
  have hbdd (t : ℕ) : eLpNorm (substMartingale α r ρ t) 1 μ ≤ R := by
    have hint := hm.integrable t
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      show (fun ω ↦ ‖substMartingale α r ρ t ω‖) = substMartingale α r ρ t by
        ext ω; exact Real.norm_of_nonneg (substMartingale_nonneg α hr hρ.le t ω),
      integral_substMartingale_eq_countable hsumm hproc hρ hM h0 t]
    exact le_rfl
  filter_upwards [hm.submartingale.ae_tendsto_limitProcess
    ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)] with ω hω
  rwa [substLimit_eq_of_tendsto hω]

/-- Almost-sure convergence of `substMartingale α r ρ` to `substLimit α r ρ` under first-moment
summability alone, with `∀ i, 0 ≤ r i` and `0 < ρ` and without any moment assumption on the initial
population `α 0`. -/
theorem ae_tendsto_substLimit_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 (substLimit α r ρ ω)) := by
  refine ae_of_forall_init_eq (hproc.adapted 0) fun n hn ↦ ?_
  let A : Set Ω := {ω | α 0 ω = n}
  let μn : Measure Ω := (μ A)⁻¹ • μ.restrict A
  have hAm0 : MeasurableSet[ℱ 0] A := measurableSet_eq_const_of_measurable (hproc.adapted 0) n
  have : IsProbabilityMeasure μn := isProbabilityMeasure_cond_of_ne_zero μ hn
  have h0_n : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μn :=
    (integrable_const (∑ i, (n i : ℝ))).congr (by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (t := Aᶜ)
        (fun ω hω hA ↦ hω (by simp only [A, Set.mem_ofPred_eq] at hA; rw [hA]))
        (by simp [μn, Measure.restrict_apply' (ℱ.le 0 A hAm0)]))
  exact ae_tendsto_substLimit_of_integrable_countable hsumm
    (isStochasticSubstitutionProcess_cond hproc hAm0) hr hρ hM h0_n

/-- Under second-moment summability of the offspring laws, `substMartingale α r ρ t` belongs to
`L^2(μ)` whenever the initial total population belongs to `L^2(μ)`. -/
theorem memLp_substMartingale_two_countable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} {ρ : ℝ}
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) (t : ℕ) :
    MemLp (substMartingale α r ρ t) 2 μ := by
  rw [show substMartingale α r ρ t = fun ω ↦ (ρ ^ t)⁻¹ * ∑ i, (α t ω i : ℝ) * r i by
    ext ω; rw [substMartingale_def, div_eq_inv_mul]]
  exact (memLp_dotProduct_of_memLp_sum hproc.adapted
    (memLp_two_sum_of_memLp_zero_countable hsumm2 hproc hL2 t) r).const_mul (ρ ^ t)⁻¹

private lemma summable_one_of_summable_sq_pmf {α : Type*} (μ : PMF α) {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (h2 : Summable fun a ↦ (μ a).toReal * (f a) ^ 2) :
    Summable fun a ↦ (μ a).toReal * f a := by
  refine Summable.of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hf a))
    (fun a ↦ ?_) ((ENNReal.summable_toReal μ.tsum_coe_ne_top).add h2)
  have hsq : f a ≤ 1 + (f a) ^ 2 := by nlinarith [sq_nonneg (f a - 1), hf a]
  exact (mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg).trans_eq (by ring)

private lemma integral_sq_substMartingale_le_countable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ∫ ω, (substMartingale α r ρ t ω) ^ 2 ∂μ ≤ C := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hsumm1 (i j : ι) :=
    summable_one_of_summable_sq_pmf (p i) (fun _ ↦ Nat.cast_nonneg _) (hsumm2 i j)
  have h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ :=
    (memLp_two_sum_of_memLp_zero_countable hsumm2 hproc hL2 0).integrable one_le_two
  have hm := substMartingale_martingale_countable hsumm1 hproc hρ0 hM h0
  let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  let gvar : ι → ℝ := fun i ↦ ∑' k, (p i k).toReal *
    ((∑ j, (offspring i k j : ℝ) * r j) -
      ∑' k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * r j) ^ 2
  let Cvar : ℝ := Finset.univ.sup' Finset.univ_nonempty gvar
  have hCvar_nn : 0 ≤ Cvar := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (Finset.le_sup' gvar (Finset.mem_univ i₀))
  have hW_memLp (t : ℕ) : MemLp (substMartingale α r ρ t) 2 μ :=
    memLp_substMartingale_two_countable hsumm2 hproc hL2 t
  have hdiff_step (t : ℕ) :
      ∫ ω, (substMartingale α r ρ (t + 1) ω) ^ 2 ∂μ =
        ∫ ω, (substMartingale α r ρ t ω) ^ 2 ∂μ +
          ∫ ω, (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2 ∂μ := by
    have hdiff_int : Integrable (fun ω ↦
        (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2) μ :=
      ((hW_memLp (t + 1)).sub (hW_memLp t)).integrable_sq
    have h2 : Integrable (fun ω ↦ (substMartingale α r ρ t ω) ^ 2) μ :=
      (hW_memLp t).integrable_sq
    have h2mul := (hW_memLp t).integrable_mul (hW_memLp t)
    have hcross2 : Integrable (fun ω ↦ 2 * (substMartingale α r ρ t ω *
        (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω))) μ :=
      ((hW_memLp t).integrable_mul ((hW_memLp (t + 1)).sub (hW_memLp t))).const_mul 2
    have h2_cross2 : Integrable (fun ω ↦ (substMartingale α r ρ t ω) ^ 2 +
        2 * (substMartingale α r ρ t ω *
          (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω))) μ := h2.add hcross2
    have hcross : ∫ ω, substMartingale α r ρ t ω *
        (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ∂μ = 0 := by
      have hW_sm := hm.stronglyAdapted t
      have h1' := condExp_mul_of_aestronglyMeasurable_left hW_sm.aestronglyMeasurable
        ((hW_memLp t).integrable_mul (hW_memLp (t + 1))) (hm.integrable (t + 1))
      have h2' : μ[substMartingale α r ρ t * substMartingale α r ρ t | ℱ t]
          =ᵐ[μ] substMartingale α r ρ t * substMartingale α r ρ t :=
        Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) (hW_sm.mul hW_sm) h2mul)
      have hce_mul : μ[fun ω ↦ substMartingale α r ρ t ω *
          (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) | ℱ t] =ᵐ[μ] 0 := by
        rw [show (fun ω ↦ substMartingale α r ρ t ω *
            (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω)) =
          substMartingale α r ρ t * substMartingale α r ρ (t + 1) -
            substMartingale α r ρ t * substMartingale α r ρ t by ext ω; simp; ring]
        filter_upwards [condExp_sub ((hW_memLp t).integrable_mul (hW_memLp (t + 1))) h2mul (ℱ t),
          h1', h2', hm.condExp_ae_eq (Nat.le_succ t)] with ω hsubω h1ω h2ω hceω
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at hsubω h1ω h2ω ⊢
        rw [hsubω, h1ω, h2ω, hceω, sub_self]
      rw [← integral_condExp (ℱ.le t), integral_congr_ae hce_mul]; simp
    simp_rw [show ∀ ω, (substMartingale α r ρ (t + 1) ω) ^ 2 =
      ((substMartingale α r ρ t ω) ^ 2 + 2 * (substMartingale α r ρ t ω *
        (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω))) +
        (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2 from fun _ ↦ by ring]
    rw [integral_add h2_cross2 hdiff_int, integral_add h2 hcross2, integral_const_mul,
      hcross, mul_zero, add_zero]
  have hsum_le_dot := integral_sum_le_pow_countable hsumm1 hproc hr hρ0 hM h0
  have hinc_bound (t : ℕ) :
      ∫ ω, (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2 ∂μ ≤
        (Cvar * rmin⁻¹ * ∫ ω, substMartingale α r ρ 0 ω ∂μ) * ρ⁻¹ ^ (t + 2) := by
    have hrew (ω : Ω) : (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2 =
        (ρ ^ (t + 1))⁻¹ ^ 2 * ((∑ j, (α (t + 1) ω j : ℝ) * r j) -
          ∑ i, (α t ω i : ℝ) * ((countableOffspringMeanMatrix p offspring) *ᵥ r) i) ^ 2 := by
      rw [hM]; simp only [substMartingale_def, pow_succ', Pi.smul_apply, smul_eq_mul]
      have hmul : ∑ i, (α t ω i : ℝ) * (ρ * r i) = ρ * ∑ i, (α t ω i : ℝ) * r i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul]; field_simp [hρ0.ne']
    simp_rw [hrew, integral_const_mul]
    calc (ρ ^ (t + 1))⁻¹ ^ 2 * ∫ ω, ((∑ j, (α (t + 1) ω j : ℝ) * r j) -
          ∑ i, (α t ω i : ℝ) * ((countableOffspringMeanMatrix p offspring) *ᵥ r) i) ^ 2 ∂μ
        ≤ (ρ ^ (t + 1))⁻¹ ^ 2 * (Cvar * ∫ ω, ∑ i, (α t ω i : ℝ) ∂μ) :=
          mul_le_mul_of_nonneg_left
            (integral_sq_dotProduct_succ_sub_mulVec_le_countable hsumm2 hproc hL2 t r) (sq_nonneg _)
      _ ≤ (ρ ^ (t + 1))⁻¹ ^ 2 *
            (Cvar * (rmin⁻¹ * ρ ^ t * ∫ ω, substMartingale α r ρ 0 ω ∂μ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsum_le_dot t) hCvar_nn)
            (sq_nonneg _)
      _ = (Cvar * rmin⁻¹ * ∫ ω, substMartingale α r ρ 0 ω ∂μ) * ρ⁻¹ ^ (t + 2) := by
          have hp : (ρ ^ (t + 1))⁻¹ ^ 2 * ρ ^ t = ρ⁻¹ ^ (t + 2) := by
            simp only [inv_pow, pow_succ]; field_simp [hρ0.ne']
          rw [show (ρ ^ (t + 1))⁻¹ ^ 2 * (Cvar * (rmin⁻¹ * ρ ^ t *
            ∫ ω, substMartingale α r ρ 0 ω ∂μ)) =
            (Cvar * rmin⁻¹ * ∫ ω, substMartingale α r ρ 0 ω ∂μ) *
              ((ρ ^ (t + 1))⁻¹ ^ 2 * ρ ^ t) by ring, hp]
  set K : ℝ := Cvar * rmin⁻¹ * ∫ ω, substMartingale α r ρ 0 ω ∂μ
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg hCvar_nn (inv_nonneg.mpr
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i).le))
    (integral_nonneg fun ω ↦ substMartingale_nonneg α (fun i ↦ (hr i).le) hρ0.le 0 ω)
  refine ⟨∫ ω, (substMartingale α r ρ 0 ω) ^ 2 ∂μ + K / (ρ * (ρ - 1)),
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (div_nonneg hK_nn (mul_nonneg hρ0.le (sub_nonneg.mpr hρ.le))), fun t ↦ ?_⟩
  have htele : ∫ ω, (substMartingale α r ρ t ω) ^ 2 ∂μ =
      ∫ ω, (substMartingale α r ρ 0 ω) ^ 2 ∂μ +
        ∑ s ∈ Finset.range t,
          ∫ ω, (substMartingale α r ρ (s + 1) ω - substMartingale α r ρ s ω) ^ 2 ∂μ := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, hdiff_step t]
  rw [htele]; refine add_le_add_right ?_ _
  have hr1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  calc ∑ s ∈ Finset.range t,
        ∫ ω, (substMartingale α r ρ (s + 1) ω - substMartingale α r ρ s ω) ^ 2 ∂μ
      ≤ ∑ s ∈ Finset.range t, K * ρ⁻¹ ^ (s + 2) := Finset.sum_le_sum fun s _ ↦ hinc_bound s
    _ = K * ρ⁻¹ ^ 2 * ∑ s ∈ Finset.range t, ρ⁻¹ ^ s := by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [pow_add]; ring
    _ ≤ K * ρ⁻¹ ^ 2 * (1 - ρ⁻¹)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg hK_nn (pow_nonneg (inv_nonneg.mpr hρ0.le) 2))
        rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
          (sub_le_self _ (pow_nonneg (inv_nonneg.mpr hρ0.le) _))
    _ = K / (ρ * (ρ - 1)) := by
        rw [show 1 - ρ⁻¹ = (ρ - 1) / ρ by field_simp [hρ0.ne'], inv_div, div_eq_mul_inv]
        field_simp [hρ0.ne', (sub_pos.mpr hρ).ne']

private lemma eLpNorm_substMartingale_bdd_countable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    ∃ R : ℝ≥0, ∀ t : ℕ, eLpNorm (substMartingale α r ρ t) 2 μ ≤ R := by
  obtain ⟨C, hC, hsq⟩ := integral_sq_substMartingale_le_countable hsumm2 hproc hr hρ hM hL2
  refine ⟨Real.toNNReal (Real.sqrt C), fun t ↦ ?_⟩
  have hf := memLp_substMartingale_two_countable (r := r) (ρ := ρ) hsumm2 hproc hL2 t
  have hpow_le : (eLpNorm (substMartingale α r ρ t) 2 μ) ^ (2 : ℝ) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
      lintegral_congr fun ω ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← eNorm_pow,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)],
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hsq t)
  calc eLpNorm (substMartingale α r ρ t) 2 μ
      = ((eLpNorm (substMartingale α r ρ t) 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal C) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hpow_le (by norm_num)
    _ = ((Real.toNNReal (Real.sqrt C) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.sqrt_eq_rpow]; rfl

/-- Under second-moment summability of the offspring laws and finite second moment of the initial
population, `substMartingale α r ρ` converges in `L^2(μ)` to `substLimit α r ρ` whenever `1 < ρ`
and `∀ i, 0 < r i`. -/
theorem tendsto_eLpNorm_substLimit_countable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    Tendsto (fun t ↦ eLpNorm (substMartingale α r ρ t - substLimit α r ρ) 2 μ) atTop (𝓝 0) := by
  have hsumm1 (i j : ι) :=
    summable_one_of_summable_sq_pmf (p i) (fun _ ↦ Nat.cast_nonneg _) (hsumm2 i j)
  have hm := substMartingale_martingale_countable hsumm1 hproc (zero_lt_one.trans hρ) hM
    ((memLp_two_sum_of_memLp_zero_countable hsumm2 hproc hL2 0).integrable one_le_two)
  obtain ⟨R, hR⟩ := eLpNorm_substMartingale_bdd_countable hsumm2 hproc hr hρ hM hL2
  have hlim : substLimit α r ρ =ᵐ[μ] ℱ.limitProcess (substMartingale α r ρ) μ :=
    (hm.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hR).mono
      fun _ hω ↦ substLimit_eq_of_tendsto hω
  exact (hm.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd (by norm_num) (by norm_num) hR).congr
    fun t ↦ eLpNorm_congr_ae (hlim.mono fun _ hω ↦ by simp [hω])

/-- Under second-moment summability of the offspring laws and finite second moment of the initial
population, the Kesten–Stigum limit preserves expectation when `1 < ρ` and `∀ i, 0 < r i`:
`∫ ω, substLimit α r ρ ω ∂μ = ∫ ω, substMartingale α r ρ 0 ω ∂μ`. -/
theorem integral_substLimit_eq_countable {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm2 : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2)
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    ∫ ω, substLimit α r ρ ω ∂μ = ∫ ω, substMartingale α r ρ 0 ω ∂μ := by
  have hsumm1 (i j : ι) :=
    summable_one_of_summable_sq_pmf (p i) (fun _ ↦ Nat.cast_nonneg _) (hsumm2 i j)
  have hm := substMartingale_martingale_countable hsumm1 hproc (zero_lt_one.trans hρ) hM
    ((memLp_two_sum_of_memLp_zero_countable hsumm2 hproc hL2 0).integrable one_le_two)
  obtain ⟨R, hR⟩ := eLpNorm_substMartingale_bdd_countable hsumm2 hproc hr hρ hM hL2
  have hlim : substLimit α r ρ =ᵐ[μ] ℱ.limitProcess (substMartingale α r ρ) μ :=
    (hm.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hR).mono
      fun _ hω ↦ substLimit_eq_of_tendsto hω
  have hce := hm.ae_eq_condExp_limitProcess_of_eLpNorm_bdd (by norm_num) (by norm_num) hR 0
  rw [integral_congr_ae hlim, ← integral_condExp (ℱ.le 0), ← integral_congr_ae hce]

/-- Subcritical extinction: when `0 < ρ < 1` and `∀ i, 0 < r i`, any countable-offspring stochastic
substitution process becomes identically zero at a finite random time and satisfies
`substLimit α r ρ = 0` almost surely. -/
theorem ae_substLimit_eq_zero_of_lt_one_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) :
    ∀ᵐ ω ∂μ, (∃ T : ℕ, ∀ t ≥ T, α t ω = 0) ∧ substLimit α r ρ ω = 0 := by
  filter_upwards [ae_tendsto_substLimit_countable hsumm hproc (fun i ↦ (hr i).le) hρ0 hM]
    with ω hω
  have hsum_zero : Tendsto (fun t ↦ ∑ j, (α t ω j : ℝ) * r j) atTop (𝓝 0) := by
    have hmul := hω.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
    rw [mul_zero] at hmul
    exact hmul.congr fun t ↦ by rw [substMartingale_def, div_mul_cancel₀ _ (pow_ne_zero t hρ0.ne')]
  have hcoord_ev : ∀ i : ι, ∀ᶠ t in atTop, α t ω i = 0 := fun i ↦ by
    have hci : Tendsto (fun t ↦ (α t ω i : ℝ) * r i) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
        (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr i).le)
        (fun t ↦ Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr j).le)
          (Finset.mem_univ i))
    have hcast : Tendsto (fun t ↦ (α t ω i : ℝ)) atTop (𝓝 0) := by
      simpa [mul_assoc, mul_inv_cancel₀ (hr i).ne'] using hci.mul_const (r i)⁻¹
    filter_upwards [(tendsto_order.mp hcast).2 1 zero_lt_one] with t ht
    exact Nat.lt_one_iff.mp (by exact_mod_cast ht)
  rcases Filter.eventually_atTop.mp ((Filter.eventually_all.mpr hcoord_ev).mono fun t ht ↦
    funext ht) with ⟨T, hT⟩
  refine ⟨⟨T, hT⟩, ?_⟩
  have hev0 : (fun t ↦ substMartingale α r ρ t ω) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    simp [substMartingale_def, hT t ht]
  exact tendsto_nhds_unique hω (tendsto_const_nhds.congr' hev0.symm)

end CountableKestenStigum

/-! ### 3. Canonical path-law equivalence and extinction multiplicativity -/

section CountableCanonical

/-- Joint path-law uniqueness for countable offspring choice spaces: any stochastic substitution
process starting a.s. at `α₀` has the same joint trajectory law as
`canonicalSubstProcess offspring α₀` under `canonicalSubstMeasure p`. -/
theorem map_process_eq_canonicalSubstProcess_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Countable (κ i)]
    [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {α₀ : ι → ℕ} (hinit : ∀ᵐ ω ∂μ, α 0 ω = α₀) :
    μ.map (fun ω t ↦ α t ω) =
      (canonicalSubstMeasure p).map (fun ω t ↦ canonicalSubstProcess offspring α₀ t ω) := by
  classical
  let β := canonicalSubstProcess offspring α₀
  let ν := canonicalSubstMeasure p
  let ℱc := canonicalSubstFiltration κ
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring α₀
  have hmα : Measurable (fun ω t ↦ α t ω) :=
    Measurable.of_eval fun t ↦ (hproc.adapted t).mono (ℱ.le t) le_rfl
  have hmβ : Measurable (fun ω t ↦ β t ω) :=
    Measurable.of_eval fun t ↦ (hcan.adapted t).mono (ℱc.le t) le_rfl
  let cyl (T : ℕ) (v : ℕ → (ι → ℕ)) : Set (ℕ → (ι → ℕ)) := {x | ∀ t ≤ T, x t = v t}
  let 𝒞 : Set (Set (ℕ → (ι → ℕ))) := {S | S = ∅ ∨ ∃ T v, S = cyl T v}
  have hpi : IsPiSystem 𝒞 := by
    rintro S₁ (rfl | ⟨T₁, v₁, rfl⟩) S₂ (rfl | ⟨T₂, v₂, rfl⟩) _
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.inter_empty _)
    · by_cases hagree : ∀ t ≤ min T₁ T₂, v₁ t = v₂ t
      · refine Or.inr ⟨max T₁ T₂, fun t ↦ if t ≤ T₁ then v₁ t else v₂ t, ?_⟩
        ext x; simp only [cyl, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨h1, h2⟩ t ht ↦ ?_,
          fun h ↦ ⟨fun t ht ↦ by simpa [ht] using h t (ht.trans (le_max_left _ _)), fun t ht ↦ ?_⟩⟩
        · split_ifs with ht1; exacts [h1 t ht1, h2 t (by omega)]
        have h' := h t (ht.trans (le_max_right _ _))
        split_ifs at h' with ht1; exacts [h'.trans (hagree t (le_min ht1 ht)), h']
      · push Not at hagree; rcases hagree with ⟨t, ht, hne⟩
        exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ ↦
          hne ((h1 t (ht.trans (min_le_left _ _))).symm.trans
            (h2 t (ht.trans (min_le_right _ _)))))
  have hgen : (inferInstance : MeasurableSpace (ℕ → (ι → ℕ))) = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun t₀ ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s _ ↦ ?_
      change MeasurableSet[MeasurableSpace.generateFrom 𝒞] ((fun x : ℕ → (ι → ℕ) ↦ x t₀) ⁻¹' s)
      rw [show (fun x : ℕ → (ι → ℕ) ↦ x t₀) ⁻¹' s =
          ⋃ (v : Fin (t₀ + 1) → (ι → ℕ)) (_ : v ⟨t₀, Nat.lt_succ_self t₀⟩ ∈ s),
            cyl t₀ (fun t ↦ if h : t ≤ t₀ then v ⟨t, Nat.lt_succ_of_le h⟩ else 0) by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion, cyl, Set.mem_ofPred_eq, exists_prop]
        refine ⟨fun hx ↦ ⟨fun i ↦ x i.val, by simpa using hx, fun t ht ↦ by simp [ht]⟩, ?_⟩
        rintro ⟨v, hv, hx⟩
        have h0 := hx t₀ le_rfl; simp only [le_refl, ↓reduceDIte] at h0; exact h0.symm ▸ hv]
      exact MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨t₀, _, rfl⟩)
    · rintro S (rfl | ⟨T, v, rfl⟩)
      · exact MeasurableSet.empty
      · rw [show cyl T v = ⋂ t ≤ T, (fun x : ℕ → (ι → ℕ) ↦ x t) ⁻¹' {v t} by ext x; simp [cyl]]
        exact MeasurableSet.biInter (Set.to_countable _) fun t _ ↦
          (measurable_pi_apply t) (measurableSet_singleton_pi_nat (v t))
  have hcyl_eq (T : ℕ) (v : ℕ → (ι → ℕ)) :
      μ.map (fun ω t ↦ α t ω) (cyl T v) = ν.map (fun ω t ↦ β t ω) (cyl T v) := by
    have hmcyl (k : ℕ) : MeasurableSet (cyl k v) := by
      have hmem : MeasurableSet[MeasurableSpace.generateFrom 𝒞] (cyl k v) :=
        MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨k, v, rfl⟩)
      rwa [← hgen] at hmem
    have hℱα (k : ℕ) : MeasurableSet[ℱ k] ((fun ω t ↦ α t ω) ⁻¹' cyl k v) := by
      rw [show (fun ω t ↦ α t ω) ⁻¹' cyl k v = ⋂ t ≤ k, {ω | α t ω = v t} by ext ω; simp [cyl]]
      exact MeasurableSet.biInter (Set.to_countable _) fun t ht ↦
        ℱ.mono ht _ (measurableSet_eq_const_of_measurable (hproc.adapted t) (v t))
    have hℱβ (k : ℕ) : MeasurableSet[ℱc k] ((fun ω t ↦ β t ω) ⁻¹' cyl k v) := by
      rw [show (fun ω t ↦ β t ω) ⁻¹' cyl k v = ⋂ t ≤ k, {ω | β t ω = v t} by ext ω; simp [cyl]]
      exact MeasurableSet.biInter (Set.to_countable _) fun t ht ↦
        ℱc.mono ht _ (measurableSet_eq_const_of_measurable (hcan.adapted t) (v t))
    induction T with
    | zero =>
      rw [Measure.map_apply hmα (hmcyl 0), Measure.map_apply hmβ (hmcyl 0)]
      have hpreα : (fun ω t ↦ α t ω) ⁻¹' cyl 0 v = {ω | α 0 ω = v 0} := by ext ω; simp [cyl]
      have hpreβ : (fun ω t ↦ β t ω) ⁻¹' cyl 0 v = {ω | β 0 ω = v 0} := by ext ω; simp [cyl]
      rw [hpreα, hpreβ]
      by_cases hv : v 0 = α₀
      · have hs : ({ω | α 0 ω = α₀} : Set Ω) =ᵐ[μ] Set.univ :=
          hinit.mono fun ω hω ↦ by simp [hω]
        rw [hv, measure_congr hs, measure_univ]; simp [β, canonicalSubstProcess_zero]
      · have h1 : μ {ω | α 0 ω = v 0} = 0 :=
          measure_mono_null (fun ω (hω : α 0 ω = v 0) ↦ show ¬ α 0 ω = α₀ from
            fun h0 ↦ hv (hω.symm.trans h0)) (ae_iff.mp hinit)
        have h2 : ν {ω | β 0 ω = v 0} = 0 := by
          rw [show {ω | β 0 ω = v 0} = ∅ by ext ω; simp [β, canonicalSubstProcess_zero, Ne.symm hv],
            measure_empty]
        rw [h1, h2]
    | succ T ih =>
      rw [Measure.map_apply hmα (hmcyl (T + 1)), Measure.map_apply hmβ (hmcyl (T + 1))]
      rw [Measure.map_apply hmα (hmcyl T), Measure.map_apply hmβ (hmcyl T)] at ih
      have hsplitα : (fun ω t ↦ α t ω) ⁻¹' cyl (T + 1) v =
          ((fun ω t ↦ α t ω) ⁻¹' cyl T v) ∩ {ω | α T ω = v T} ∩ {ω | α (T + 1) ω = v (T + 1)} := by
        ext ω; simp only [cyl, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨⟨fun t ht ↦ h t (by omega), h T (by omega)⟩, h (T + 1) le_rfl⟩,
          fun ⟨⟨hT, _⟩, hS⟩ t ht ↦ by
            rcases eq_or_lt_of_le ht with rfl | hlt; exacts [hS, hT t (by omega)]⟩
      have hsplitβ : (fun ω t ↦ β t ω) ⁻¹' cyl (T + 1) v =
          ((fun ω t ↦ β t ω) ⁻¹' cyl T v) ∩ {ω | β T ω = v T} ∩ {ω | β (T + 1) ω = v (T + 1)} := by
        ext ω; simp only [cyl, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨⟨fun t ht ↦ h t (by omega), h T (by omega)⟩, h (T + 1) le_rfl⟩,
          fun ⟨⟨hT, _⟩, hS⟩ t ht ↦ by
            rcases eq_or_lt_of_le ht with rfl | hlt; exacts [hS, hT t (by omega)]⟩
      have hsubα : ((fun ω t ↦ α t ω) ⁻¹' cyl T v) ∩ {ω | α T ω = v T} =
          (fun ω t ↦ α t ω) ⁻¹' cyl T v := Set.inter_eq_left.mpr fun ω h ↦ h T le_rfl
      have hsubβ : ((fun ω t ↦ β t ω) ⁻¹' cyl T v) ∩ {ω | β T ω = v T} =
          (fun ω t ↦ β t ω) ⁻¹' cyl T v := Set.inter_eq_left.mpr fun ω h ↦ h T le_rfl
      rw [hsplitα, hproc.branch_law T _ (hℱα T) (v T) (v (T + 1)), hsubα, ih,
        hsplitβ, hcan.branch_law T _ (hℱβ T) (v T) (v (T + 1)), hsubβ]
  refine MeasureTheory.ext_of_generate_finite 𝒞 hgen hpi ?_ (by simp)
  rintro S (rfl | ⟨T, v, rfl⟩); exacts [by simp, hcyl_eq T v]

/-- Law invariance of `substLimit` for countable offspring choice spaces: when `α 0 = α₀` a.s.,
the law of `substLimit α r ρ` under `μ` coincides with the law of
`substLimit (canonicalSubstProcess offspring α₀) r ρ` under `canonicalSubstMeasure p`. -/
theorem substLimit_comp_eq_canonical_countable {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Countable (κ i)]
    [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {α₀ : ι → ℕ} (hinit : ∀ᵐ ω ∂μ, α 0 ω = α₀) (r : ι → ℝ) (ρ : ℝ) :
    μ.map (substLimit α r ρ) =
      (canonicalSubstMeasure p).map (substLimit (canonicalSubstProcess offspring α₀) r ρ) := by
  let β := canonicalSubstProcess offspring α₀
  let F : (ℕ → (ι → ℕ)) → ℝ := substLimit (fun t (x : ℕ → (ι → ℕ)) ↦ x t) r ρ
  have hmF : Measurable F := measurable_substLimit (fun t ↦ measurable_pi_apply t) r ρ
  have hmα : Measurable (fun ω t ↦ α t ω) :=
    Measurable.of_eval fun t ↦ (hproc.adapted t).mono (ℱ.le t) le_rfl
  have hmβ : Measurable (fun ω t ↦ β t ω) :=
    Measurable.of_eval fun t ↦
      ((isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring α₀).adapted
        t).mono ((canonicalSubstFiltration κ).le t) le_rfl
  change μ.map (F ∘ fun ω t ↦ α t ω) = (canonicalSubstMeasure p).map (F ∘ fun ω t ↦ β t ω)
  rw [← Measure.map_map hmF hmα, ← Measure.map_map hmF hmβ,
    map_process_eq_canonicalSubstProcess_countable hproc hinit]

private lemma canonical_extinction_mul_countable {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) (m₁ m₂ : ι → ℕ) :
    (canonicalSubstMeasure p)
        {ω | substLimit (canonicalSubstProcess offspring (m₁ + m₂)) r ρ ω = 0} =
      (canonicalSubstMeasure p)
          {ω | substLimit (canonicalSubstProcess offspring m₁) r ρ ω = 0} *
        (canonicalSubstMeasure p)
          {ω | substLimit (canonicalSubstProcess offspring m₂) r ρ ω = 0} := by
  classical
  let ν := canonicalSubstMeasure p
  let β₁ := canonicalSubstProcess offspring m₁
  let β₂ := canonicalSubstProcess offspring m₂
  let β := canonicalSubstProcess offspring (m₁ + m₂)
  let ℱc := canonicalSubstFiltration κ
  have hcan₁ := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring m₁
  have hcan₂ := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring m₂
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring (m₁ + m₂)
  have hsum := sum_isStochasticSubstitutionProcess hcan₁ hcan₂
  let α := fun t (ω : CanonicalSubstSample ι κ × CanonicalSubstSample ι κ) ↦ β₁ t ω.1 + β₂ t ω.2
  have hinit : ∀ᵐ ω ∂(ν.prod ν), α 0 ω = m₁ + m₂ :=
    Filter.Eventually.of_forall fun ω ↦ by simp [α, β₁, β₂, canonicalSubstProcess_zero]
  have hmap := substLimit_comp_eq_canonical_countable hsum hinit r ρ
  have hmα_lim : Measurable (substLimit α r ρ) :=
    measurable_substLimit (fun t ↦ (hsum.adapted t).mono
      (MeasurableSpace.prod_mono (ℱc.le t) (ℱc.le t)) le_rfl) r ρ
  have hmβ_lim : Measurable (substLimit β r ρ) :=
    measurable_substLimit (fun t ↦ (hcan.adapted t).mono (ℱc.le t) le_rfl) r ρ
  have hLHS := congrArg (fun m : Measure ℝ ↦ m {0}) hmap
  rw [Measure.map_apply hmα_lim (measurableSet_singleton 0),
    Measure.map_apply hmβ_lim (measurableSet_singleton 0)] at hLHS
  have hae_sum : ∀ᵐ ω ∂(ν.prod ν),
      substLimit α r ρ ω = substLimit β₁ r ρ ω.1 + substLimit β₂ r ρ ω.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae
        (ae_tendsto_substLimit_countable hsumm hcan₁ hr hρ hM),
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae
        (ae_tendsto_substLimit_countable hsumm hcan₂ hr hρ hM)] with ω hω₁ hω₂
    have hadd_t (t : ℕ) :
        substMartingale α r ρ t ω =
          substMartingale β₁ r ρ t ω.1 + substMartingale β₂ r ρ t ω.2 := by
      simp [substMartingale_def, α, add_mul, Finset.sum_add_distrib, add_div]
    exact substLimit_eq_of_tendsto (by simpa only [hadd_t] using hω₁.add hω₂)
  have hset_eq : (substLimit α r ρ ⁻¹' {0}) =ᵐ[ν.prod ν]
      ({ω₁ | substLimit β₁ r ρ ω₁ = 0} ×ˢ {ω₂ | substLimit β₂ r ρ ω₂ = 0}) := by
    filter_upwards [hae_sum] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_ofPred_eq, hω]
    have hnn₁ := substLimit_nonneg β₁ hr hρ.le ω.1
    have hnn₂ := substLimit_nonneg β₂ hr hρ.le ω.2
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
  rw [show {ω | substLimit (canonicalSubstProcess offspring (m₁ + m₂)) r ρ ω = 0} =
      substLimit β r ρ ⁻¹' {0} from rfl, ← hLHS, measure_congr hset_eq, Measure.prod_prod]

/-- Branching multiplicativity of zero-limit probabilities for countable offspring choice spaces:
under first-moment summability, `∀ i, 0 ≤ r i`, and `0 < ρ`, the probability that
`substLimit (canonicalSubstProcess offspring m) r ρ = 0` factors as the product over types `i` of
the `m i`-th powers of the single-ancestor zero-limit probabilities. -/
theorem canonical_extinction_eq_prod_countable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Countable (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) (m : ι → ℕ) :
    (canonicalSubstMeasure p)
        {ω | substLimit (canonicalSubstProcess offspring m) r ρ ω = 0} =
      ∏ i : ι, ((canonicalSubstMeasure p)
        {ω | substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω = 0}) ^ (m i) := by
  let q (n : ι → ℕ) : ℝ≥0∞ :=
    (canonicalSubstMeasure p) {ω | substLimit (canonicalSubstProcess offspring n) r ρ ω = 0}
  change q m = ∏ i, q (Pi.single i 1) ^ (m i)
  have hq0 : q 0 = 1 := by
    have h0 (t : ℕ) (ω : CanonicalSubstSample ι κ) : canonicalSubstProcess offspring 0 t ω = 0 := by
      induction t with
      | zero => simp [canonicalSubstProcess_zero]
      | succ t ih => ext j; simp [canonicalSubstProcess_succ, canonicalSubstStep_apply, ih]
    simp [q, fun ω ↦ substLimit_eq_of_tendsto (by simp [substMartingale_def, h0] :
      Tendsto (fun t ↦ substMartingale (canonicalSubstProcess offspring 0) r ρ t ω) atTop (𝓝 0))]
  have hqadd (m₁ m₂ : ι → ℕ) : q (m₁ + m₂) = q m₁ * q m₂ :=
    canonical_extinction_mul_countable p offspring hsumm hr hρ hM m₁ m₂
  have hq_nsmul (k : ℕ) (n : ι → ℕ) : q (k • n) = q n ^ k := by
    induction k with
    | zero => simp [hq0]
    | succ k ih => rw [add_nsmul, one_nsmul, hqadd, ih, pow_succ]
  have hfold (s : Finset ι) :
      q (∑ i ∈ s, m i • Pi.single i 1) = ∏ i ∈ s, q (Pi.single i 1) ^ (m i) := by
    induction s using Finset.induction_on with
    | empty => simp [hq0]
    | insert a s ha ih => rw [Finset.sum_insert ha, hqadd, hq_nsmul, ih, Finset.prod_insert ha]
  have hf := hfold Finset.univ
  rwa [← (show m = ∑ i : ι, m i • Pi.single i 1 by ext j; simp [Pi.single_apply])] at hf

end CountableCanonical

/-! ### 4. Canonical zero-limit probabilities and positivity on non-extinction -/

section CountablePositivity

/-- Single-ancestor zero-limit probability `q*_i = ℙ(W_∞^{(e_i)} = 0)` of the canonical
substitution process started from `Pi.single i 1`, evaluated using the discrete measurable space
`⊤` on each offspring choice space `κ j` so no ambient measurable-space structure on `κ` is
required. -/
def canonicalZeroLimitProb {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) (ρ : ℝ) (i : ι) : ℝ :=
  let _ : ∀ j, MeasurableSpace (κ j) := fun _ ↦ ⊤
  (canonicalSubstMeasure p).real
    {ω | substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω = 0}

theorem canonicalZeroLimitProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) (ρ : ℝ) :
    canonicalZeroLimitProb p offspring r ρ = fun i ↦
      let _ : ∀ j, MeasurableSpace (κ j) := fun _ ↦ ⊤
      (canonicalSubstMeasure p).real
        {ω | substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω = 0} := by
  rfl

theorem canonicalZeroLimitProb_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) (ρ : ℝ) (i : ι) :
    canonicalZeroLimitProb p offspring r ρ i =
      (let _ : ∀ j, MeasurableSpace (κ j) := fun _ ↦ ⊤
      (canonicalSubstMeasure p).real
        {ω | substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω = 0}) := by
  rfl

/-- Nonnegativity `0 ≤ canonicalZeroLimitProb p offspring r ρ i`. -/
theorem canonicalZeroLimitProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) (ρ : ℝ) (i : ι) :
    0 ≤ canonicalZeroLimitProb p offspring r ρ i := by
  rw [canonicalZeroLimitProb_apply]; exact ENNReal.toReal_nonneg

/-- Upper bound `canonicalZeroLimitProb p offspring r ρ i ≤ 1`. -/
theorem canonicalZeroLimitProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) (ρ : ℝ) (i : ι) :
    canonicalZeroLimitProb p offspring r ρ i ≤ 1 := by
  rw [canonicalZeroLimitProb_apply]
  let _ : ∀ j, MeasurableSpace (κ j) := fun _ ↦ ⊤
  exact measureReal_le_one

/-- On any countable measurable-singleton choice family `κ`, `canonicalZeroLimitProb` agrees with
`(canonicalSubstMeasure p).real {substLimit = 0}` computed under the given `MeasurableSpace (κ j)`
instances. -/
theorem canonicalZeroLimitProb_eq_measureReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ j, Countable (κ j)] [m : ∀ j, MeasurableSpace (κ j)]
    [hsing : ∀ j, MeasurableSingletonClass (κ j)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) (ρ : ℝ) (i : ι) :
    canonicalZeroLimitProb p offspring r ρ i =
      (canonicalSubstMeasure p).real
        {ω | substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω = 0} := by
  have hm : m = (fun _ ↦ ⊤) := by
    funext j; ext s; simp only [MeasurableSpace.measurableSet_top, iff_true]
    exact Set.Countable.measurableSet (Set.to_countable s)
  revert hsing; subst hm; intro _; rfl

private lemma canonical_extinction_step_ennreal_countable {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ j, Countable (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (m : ι → ℕ) :
    (canonicalSubstMeasure p)
        {ω | substLimit (canonicalSubstProcess offspring m) r ρ ω = 0} =
      ∑' y : ι → ℕ, branchStepPMF p offspring m y *
        (canonicalSubstMeasure p)
          {ω | substLimit (canonicalSubstProcess offspring y) r ρ ω = 0} := by
  let ν := canonicalSubstMeasure p
  let βm := canonicalSubstProcess offspring m
  have hcanm := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring m
  let E : Set (CanonicalSubstSample ι κ) := {ω | substLimit βm r ρ ω = 0}
  have hmE : MeasurableSet E :=
    (measurable_substLimit (fun s ↦ (hcanm.adapted s).mono
      ((canonicalSubstFiltration κ).le s) le_rfl) r ρ) (measurableSet_singleton 0)
  have hpart : E = ⋃ y : ι → ℕ, ({ω | βm 1 ω = y} ∩ E) := by ext ω; simp [E, Set.mem_iUnion]
  have hdisj : Pairwise (Function.onFun Disjoint fun y : ι → ℕ ↦ {ω | βm 1 ω = y} ∩ E) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hm_piece (y : ι → ℕ) : MeasurableSet ({ω | βm 1 ω = y} ∩ E) :=
    (measurableSet_eq_const_of_measurable
      ((hcanm.adapted 1).mono ((canonicalSubstFiltration κ).le 1) le_rfl) y).inter hmE
  change ν E = _; rw [hpart, measure_iUnion hdisj hm_piece]
  refine tsum_congr fun y ↦ ?_
  have hb : ν {ω | βm 1 ω = y} = branchStepPMF p offspring m y := by
    simpa [βm, canonicalSubstProcess_zero] using hcanm.branch_law 0 Set.univ .univ m y
  by_cases hy0 : branchStepPMF p offspring m y = 0
  · rw [hy0, zero_mul]; exact measure_mono_null Set.inter_subset_left (by rwa [hb])
  · let A : Set (CanonicalSubstSample ι κ) := {ω | βm 1 ω = y}
    have hAm1 : MeasurableSet[(canonicalSubstFiltration κ) 1] A :=
      measurableSet_eq_const_of_measurable (hcanm.adapted 1) y
    have hAm : MeasurableSet A := (canonicalSubstFiltration κ).le 1 A hAm1
    have hshift_cond :=
      isStochasticSubstitutionProcess_cond (isStochasticSubstitutionProcess_shift hcanm) hAm1
    let νy := (ν A)⁻¹ • ν.restrict A
    have : IsProbabilityMeasure νy := isProbabilityMeasure_cond_of_ne_zero ν (by rwa [hb])
    have hinit_y : ∀ᵐ ω ∂νy, βm (0 + 1) ω = y := by
      rw [ae_iff]
      have hsub : {a | ¬βm 1 a = y} ∩ A = ∅ := by ext ω; simp [A]
      simp [νy, Measure.restrict_apply' hAm, hsub]
    have hmap_y := substLimit_comp_eq_canonical_countable hshift_cond hinit_y r ρ
    have hm_eq := congrArg (fun m0 : Measure ℝ ↦ m0 {0}) hmap_y
    have hmβ_y : Measurable (substLimit (canonicalSubstProcess offspring y) r ρ) :=
      measurable_substLimit (fun s ↦
        ((isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring y).adapted
          s).mono ((canonicalSubstFiltration κ).le s) le_rfl) r ρ
    have hmβ_s : Measurable (substLimit (fun s ↦ βm (s + 1)) r ρ) :=
      measurable_substLimit (fun s ↦ (hcanm.adapted (s + 1)).mono
        ((canonicalSubstFiltration κ).le (s + 1)) le_rfl) r ρ
    rw [Measure.map_apply hmβ_s (measurableSet_singleton 0),
      Measure.map_apply hmβ_y (measurableSet_singleton 0)] at hm_eq
    have hset_shift : substLimit (fun s ↦ βm (s + 1)) r ρ ⁻¹' {0} = E := by
      ext ω; simp [E, substLimit_shift βm r hρ, hρ]
    rw [hset_shift] at hm_eq
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' hAm, Set.inter_comm E A] at hm_eq
    have hmul := congrArg (ν A * ·) hm_eq
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (by rwa [hb]) (measure_ne_top ν A), one_mul,
      hb] at hmul

/-- Generating-function fixed-point equation for `canonicalZeroLimitProb`: under first-moment
summability, `∀ j, 0 ≤ r j`, and `0 < ρ`,
`q*_i = ∑' k, (p i k).toReal * ∏ j, (q*_j) ^ (offspring i k j)`. -/
theorem canonicalZeroLimitProb_eq_tsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ j, Countable (κ j)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r) (i : ι) :
    canonicalZeroLimitProb p offspring r ρ i =
      ∑' k : κ i, (p i k).toReal *
        ∏ j : ι, (canonicalZeroLimitProb p offspring r ρ j) ^ (offspring i k j) := by
  let _ : ∀ j, MeasurableSpace (κ j) := fun _ ↦ ⊤
  have _ : ∀ j, MeasurableSingletonClass (κ j) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let q := canonicalZeroLimitProb p offspring r ρ
  have hstep := canonical_extinction_step_ennreal_countable p offspring r hρ.ne' (Pi.single i 1)
  have hreal := congrArg ENNReal.toReal hstep
  rw [ENNReal.tsum_toReal_eq (fun y ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ y)
    (measure_ne_top _ _))] at hreal
  have hLHS : ((canonicalSubstMeasure p)
      {ω | substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω = 0}).toReal = q i :=
    canonicalZeroLimitProb_apply p offspring r ρ i |>.symm
  rw [hLHS] at hreal
  have hterm (y : ι → ℕ) :
      (branchStepPMF p offspring (Pi.single i 1) y *
        (canonicalSubstMeasure p)
          {ω | substLimit (canonicalSubstProcess offspring y) r ρ ω = 0}).toReal =
        (branchStepPMF p offspring (Pi.single i 1) y).toReal * ∏ j : ι, (q j) ^ (y j) := by
    rw [ENNReal.toReal_mul, canonical_extinction_eq_prod_countable p offspring hsumm hr hρ hM y,
      ENNReal.toReal_prod]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_pow]
    exact congrArg (· ^ y j) (canonicalZeroLimitProb_apply p offspring r ρ j).symm
  simp_rw [hterm] at hreal
  change q i = _
  rw [hreal, tsum_branchStepPMF_prod_pow_countable p offspring (Pi.single i 1)
    (fun j ↦ canonicalZeroLimitProb_nonneg p offspring r ρ j)
    (fun j ↦ canonicalZeroLimitProb_le_one p offspring r ρ j)]
  rw [Finset.prod_eq_single i (fun l _ hli ↦ by simp [hli]) fun hi ↦ (hi (Finset.mem_univ i)).elim]
  simp

/-- If a countable-offspring stochastic substitution process starting a.s. at `Pi.single i 1` has
strictly positive expected Kesten–Stigum limit `0 < ∫ ω, substLimit α r ρ ω ∂μ`, then
`canonicalZeroLimitProb p offspring r ρ i < 1`. -/
theorem canonicalZeroLimitProb_lt_one_of_process_integral_pos {Ω ι : Type*} [Fintype ι]
    [DecidableEq ι] {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ j, Countable (κ j)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) {i : ι}
    (hinit : ∀ᵐ ω ∂μ, α 0 ω = Pi.single i 1) (r : ι → ℝ) (ρ : ℝ)
    (hpos : 0 < ∫ ω, substLimit α r ρ ω ∂μ) :
    canonicalZeroLimitProb p offspring r ρ i < 1 := by
  let _ : ∀ j, MeasurableSpace (κ j) := fun _ ↦ ⊤
  have _ : ∀ j, MeasurableSingletonClass (κ j) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let ν := canonicalSubstMeasure p
  let β := canonicalSubstProcess offspring (Pi.single i 1)
  have hmap := substLimit_comp_eq_canonical_countable hproc hinit r ρ
  have hmα : Measurable (substLimit α r ρ) :=
    measurable_substLimit (fun t ↦ (hproc.adapted t).mono (ℱ.le t) le_rfl) r ρ
  have hmβ : Measurable (substLimit β r ρ) :=
    measurable_substLimit (fun t ↦
      ((isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring
        (Pi.single i 1)).adapted t).mono ((canonicalSubstFiltration κ).le t) le_rfl) r ρ
  have h0eq := congrArg (fun m : Measure ℝ ↦ m {0}) hmap
  rw [Measure.map_apply hmα (measurableSet_singleton 0),
    Measure.map_apply hmβ (measurableSet_singleton 0)] at h0eq
  by_contra hge; push Not at hge
  have hreal1 : canonicalZeroLimitProb p offspring r ρ i = 1 :=
    le_antisymm (canonicalZeroLimitProb_le_one p offspring r ρ i) hge
  have heq1 : ν {ω | substLimit β r ρ ω = 0} = 1 := by
    have heq_of := congrArg ENNReal.ofReal hreal1
    simpa [canonicalZeroLimitProb_apply, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ν _)] using heq_of
  have hμ1 : μ {ω | substLimit α r ρ ω = 0} = 1 := h0eq.trans heq1
  have hae0 : ∀ᵐ ω ∂μ, substLimit α r ρ ω = 0 := by
    have hm0_set : MeasurableSet {ω | substLimit α r ρ ω = 0} := hmα (measurableSet_singleton 0)
    rw [ae_iff]; change μ ({ω | substLimit α r ρ ω = 0}ᶜ) = 0
    rw [measure_compl hm0_set (measure_ne_top μ _), hμ1, measure_univ, tsub_self]
  have hzero : ∫ ω, substLimit α r ρ ω ∂μ = 0 := by rw [integral_congr_ae hae0]; simp
  linarith

/-- If the canonical substitution process started from `Pi.single i 1` has strictly positive
expected Kesten–Stigum limit, then `canonicalZeroLimitProb p offspring r ρ i < 1`. -/
theorem canonicalZeroLimitProb_lt_one_of_integral_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ j, Countable (κ j)] [∀ j, MeasurableSpace (κ j)]
    [∀ j, MeasurableSingletonClass (κ j)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ)) (r : ι → ℝ) (ρ : ℝ) (i : ι)
    (hpos : 0 < ∫ ω, substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω
      ∂(canonicalSubstMeasure p)) :
    canonicalZeroLimitProb p offspring r ρ i < 1 :=
  canonicalZeroLimitProb_lt_one_of_process_integral_pos
    (isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring (Pi.single i 1))
    (.of_forall fun ω ↦ canonicalSubstProcess_zero offspring (Pi.single i 1) ω) r ρ hpos

private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : ∀ m : ℕ, ∀ i j : ι, 0 ≤ (M ^ m) i j
  | 0, i, j => by by_cases hij : i = j <;> simp [hij]
  | m + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (matrix_pow_nonneg hM m i l) (hM l j)

/-- Primitivity propagation of strict sub-extinction: if `countableOffspringMeanMatrix p offspring`
is primitive and `canonicalZeroLimitProb p offspring r ρ i₀ < 1` for at least one type `i₀`, then
`canonicalZeroLimitProb p offspring r ρ i < 1` for every type `i`. -/
theorem canonicalZeroLimitProb_lt_one_forall_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ j, Countable (κ j)]
    (p : ∀ i, PMF (κ i)) (offspring : ∀ i, κ i → (ι → ℕ))
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hex : ∃ i₀, canonicalZeroLimitProb p offspring r ρ i₀ < 1) :
    ∀ i, canonicalZeroLimitProb p offspring r ρ i < 1 := by
  let M := countableOffspringMeanMatrix p offspring
  let q := canonicalZeroLimitProb p offspring r ρ
  have hq0 (j : ι) : 0 ≤ q j := canonicalZeroLimitProb_nonneg p offspring r ρ j
  have hq1 (j : ι) : q j ≤ 1 := canonicalZeroLimitProb_le_one p offspring r ρ j
  have hstep1 (a b : ι) (ha : q a = 1) (hab : 0 < M a b) : q b = 1 := by
    have hprod_le (k : κ a) : ∏ l : ι, (q l) ^ (offspring a k l) ≤ 1 :=
      Finset.prod_le_one₀ (fun l _ ↦ pow_nonneg (hq0 l) _) fun l _ ↦ pow_le_one₀ (hq0 l) (hq1 l)
    have hpmf_s : Summable fun k : κ a ↦ (p a k).toReal :=
      ENNReal.summable_toReal (p a).tsum_coe_ne_top
    have hprod_s : Summable fun k : κ a ↦
        (p a k).toReal * ∏ l : ι, (q l) ^ (offspring a k l) :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg ENNReal.toReal_nonneg
          (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hq0 l) _))
        (fun k ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hprod_le k)) hpmf_s
    have hdiff_s : Summable fun k : κ a ↦
        (p a k).toReal * (1 - ∏ l : ι, (q l) ^ (offspring a k l)) :=
      (hpmf_s.sub hprod_s).congr fun k ↦ by ring
    have hdiff_zero : ∑' k : κ a,
        (p a k).toReal * (1 - ∏ l : ι, (q l) ^ (offspring a k l)) = 0 := by
      have hcongr : ∑' k : κ a, (p a k).toReal * (1 - ∏ l : ι, (q l) ^ (offspring a k l)) =
          (∑' k : κ a, (p a k).toReal) -
            ∑' k : κ a, (p a k).toReal * ∏ l : ι, (q l) ^ (offspring a k l) := by
        rw [← hpmf_s.tsum_sub hprod_s]; exact tsum_congr fun k ↦ by ring
      rw [hcongr, tsum_pmf_toReal_eq_one (p a),
        ← canonicalZeroLimitProb_eq_tsum p offspring hsumm hr hρ hM a,
        show canonicalZeroLimitProb p offspring r ρ a = q a from rfl, ha, sub_self]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : κ a, 0 < (p a k₀).toReal * (offspring a k₀ b : ℝ) := by
      by_contra hall; push Not at hall
      have hle0 : M a b ≤ 0 := by
        rw [show M a b = ∑' k : κ a, (p a k).toReal * (offspring a k b : ℝ) from
          countableOffspringMeanMatrix_apply p offspring a b]
        have hzero : (fun k : κ a ↦ (p a k).toReal * (offspring a k b : ℝ)) = fun _ ↦ 0 := by
          ext k; exact le_antisymm (hall k) (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        simp [hzero]
      linarith
    have hp_pos : 0 < (p a k₀).toReal := pos_of_mul_pos_left hk₀ (Nat.cast_nonneg _)
    have hoff_pos : 0 < offspring a k₀ b := by
      exact_mod_cast (pos_of_mul_pos_right hk₀ ENNReal.toReal_nonneg : 0 < (offspring a k₀ b : ℝ))
    have hterm0 : (p a k₀).toReal * (1 - ∏ l : ι, (q l) ^ (offspring a k₀ l)) = 0 := by
      refine le_antisymm ?_ (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hprod_le k₀)))
      rw [← hdiff_zero]
      exact hdiff_s.le_tsum k₀ fun k _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hprod_le k))
    have hprod_eq1 : ∏ l : ι, (q l) ^ (offspring a k₀ l) = 1 := by
      rcases mul_eq_zero.mp hterm0 with hp0 | hsub0 <;> linarith
    have hle_qb : ∏ l : ι, (q l) ^ (offspring a k₀ l) ≤ q b := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (q l) ^ (offspring a k₀ l))
        (Finset.mem_univ b)]
      have herase : ∏ l ∈ Finset.univ.erase b, (q l) ^ (offspring a k₀ l) ≤ 1 :=
        Finset.prod_le_one₀ (fun l _ ↦ pow_nonneg (hq0 l) _) fun l _ ↦ pow_le_one₀ (hq0 l) (hq1 l)
      calc (q b) ^ (offspring a k₀ b) * ∏ l ∈ Finset.univ.erase b, (q l) ^ (offspring a k₀ l)
          ≤ (q b) ^ (offspring a k₀ b) * 1 :=
            mul_le_mul_of_nonneg_left herase (pow_nonneg (hq0 b) _)
        _ = (q b) ^ (offspring a k₀ b) := mul_one _
        _ ≤ (q b) ^ 1 := pow_le_pow_of_le_one (hq0 b) (hq1 b) hoff_pos
        _ = q b := pow_one _
    exact le_antisymm (hq1 b) (hprod_eq1 ▸ hle_qb)
  have hpow_step : ∀ (m : ℕ) (a b : ι), q a = 1 → 0 < (M ^ m) a b → q b = 1 := by
    intro m; induction m with
    | zero =>
      intro a b ha hpos
      by_cases hab : a = b
      · exact hab ▸ ha
      · simp [hab] at hpos
    | succ m ih =>
      intro a b ha hpos
      rw [pow_succ, Matrix.mul_apply] at hpos
      obtain ⟨l, _, hl⟩ : ∃ l ∈ Finset.univ, 0 < (M ^ m) a l * M l b := by
        by_contra hall; push Not at hall; exact hpos.not_ge (Finset.sum_nonpos hall)
      have hMl : 0 ≤ M l b := countableOffspringMeanMatrix_nonneg p offspring l b
      have hMpow : 0 ≤ (M ^ m) a l :=
        matrix_pow_nonneg (countableOffspringMeanMatrix_nonneg p offspring) m a l
      have hpos1 : 0 < (M ^ m) a l := by
        rcases eq_or_lt_of_le hMpow with heq | hlt
        · rw [← heq, zero_mul] at hl; exact (lt_irrefl 0 hl).elim
        · exact hlt
      have hpos2 : 0 < M l b := by
        rcases eq_or_lt_of_le hMl with heq | hlt
        · rw [← heq, mul_zero] at hl; exact (lt_irrefl 0 hl).elim
        · exact hlt
      exact hstep1 l b (ih a l ha hpos1) hpos2
  rcases hex with ⟨i₀, hi₀⟩
  obtain ⟨k, _, hk⟩ := hprim.exists_pos_pow
  intro i; by_contra hge; push Not at hge
  exact hi₀.ne (hpow_step k i i₀ (le_antisymm (hq1 i) hge) (hk i i₀))

/-- Almost-sure positivity of `substLimit α r ρ` on the non-extinction event
`{ω | ∀ t, ∃ j, 0 < α t ω j}` whenever every single-ancestor zero-limit probability satisfies
`canonicalZeroLimitProb p offspring r ρ i < 1`, proved via Lévy's upward theorem applied to
`1_{substLimit = 0}`. -/
theorem ae_substLimit_pos_of_prob_eq_zero_lt_one_countable {Ω ι : Type*} [Fintype ι]
    [DecidableEq ι] {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ j, Countable (κ j)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hq : ∀ i, canonicalZeroLimitProb p offspring r ρ i < 1) :
    ∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < α t ω j) → 0 < substLimit α r ρ ω := by
  let _ : ∀ j, MeasurableSpace (κ j) := fun _ ↦ ⊤
  have _ : ∀ j, MeasurableSingletonClass (κ j) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let q := canonicalZeroLimitProb p offspring r ρ
  have hq0 (j : ι) : 0 ≤ q j := canonicalZeroLimitProb_nonneg p offspring r ρ j
  have hq1 (j : ι) : q j ≤ 1 := canonicalZeroLimitProb_le_one p offspring r ρ j
  let E₀ : Set Ω := {ω | substLimit α r ρ ω = 0}
  let g : Ω → ℝ := E₀.indicator fun _ ↦ (1 : ℝ)
  have hm_sup_lim : @Measurable Ω ℝ (⨆ s, ℱ s) _ (substLimit α r ρ) :=
    @measurable_substLimit Ω ι _ (⨆ s, ℱ s) α
      (fun t ↦ (hproc.adapted t).mono (le_iSup (fun s ↦ ℱ s) t) le_rfl) r ρ
  have hm_sup_E₀ : MeasurableSet[⨆ s, ℱ s] E₀ := hm_sup_lim (measurableSet_singleton 0)
  have hgmeas : StronglyMeasurable[⨆ s, ℱ s] g := stronglyMeasurable_const.indicator hm_sup_E₀
  have hm_E₀ : MeasurableSet E₀ := (iSup_le ℱ.le) E₀ hm_sup_E₀
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hm_E₀
  let h : ℕ → Ω → ℝ := fun t ω ↦ ∏ j : ι, (q j) ^ (α t ω j)
  have hh_le_one (t : ℕ) (ω : Ω) : h t ω ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hq0 j) _) fun j _ ↦ pow_le_one₀ (hq0 j) (hq1 j)
  have hh_nn (t : ℕ) (ω : Ω) : 0 ≤ h t ω := Finset.prod_nonneg fun j _ ↦ pow_nonneg (hq0 j) _
  have hh_meas (t : ℕ) : StronglyMeasurable[ℱ t] (h t) :=
    (Finset.measurable_prod _ fun j _ ↦
      (measurable_of_countable fun k : ℕ ↦ (q j) ^ k).comp
        ((measurable_pi_apply j).comp (hproc.adapted t))).stronglyMeasurable
  have hh_int (t : ℕ) : Integrable (h t) μ :=
    Integrable.of_bound ((hh_meas t).mono (ℱ.le t)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hh_nn t ω)]; exact hh_le_one t ω)
  have hcond_eq (t : ℕ) : h t =ᵐ[μ] μ[g | ℱ t] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hg_int
      (fun _ _ _ ↦ (hh_int t).integrableOn) (fun B hB _ ↦ ?_) (hh_meas t).aestronglyMeasurable
    let S : (ι → ℕ) → Set Ω := fun m ↦ B ∩ {ω | α t ω = m}
    have hSm_t (m : ι → ℕ) : MeasurableSet[ℱ t] (S m) :=
      hB.inter (measurableSet_eq_const_of_measurable (hproc.adapted t) m)
    have hSm (m : ι → ℕ) : MeasurableSet (S m) := ℱ.le t _ (hSm_t m)
    have hSdisj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    rw [← (show (⋃ m : ι → ℕ, S m) = B by ext ω; simp [S, Set.mem_iUnion]),
      integral_iUnion hSm hSdisj (hh_int t).integrableOn,
      integral_iUnion hSm hSdisj hg_int.integrableOn]
    refine tsum_congr fun m ↦ ?_
    have hLHS : ∫ ω in S m, h t ω ∂μ = μ.real (S m) * ∏ j : ι, (q j) ^ (m j) := by
      calc ∫ ω in S m, h t ω ∂μ
          = ∫ _ in S m, (∏ j : ι, (q j) ^ (m j)) ∂μ :=
            setIntegral_congr_fun (hSm m) fun ω hω ↦ by dsimp only [h]; rw [hω.2]
        _ = μ.real (S m) * ∏ j : ι, (q j) ^ (m j) := by rw [setIntegral_const, smul_eq_mul]
    have hRHS_ind : ∫ ω in S m, g ω ∂μ = μ.real (S m ∩ E₀) := by
      rw [setIntegral_indicator hm_E₀, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    rw [hLHS, hRHS_ind]
    by_cases hSm0 : μ (S m) = 0
    · simp [Measure.real, hSm0, measure_mono_null Set.inter_subset_left hSm0]
    · let ℱt : Filtration ℕ m0 :=
        ⟨fun s ↦ ℱ (s + t), fun _ _ hs ↦ ℱ.mono (Nat.add_le_add_right hs t),
          fun s ↦ ℱ.le (s + t)⟩
      have hSm_0 : MeasurableSet[ℱt 0] (S m) := by
        change MeasurableSet[ℱ (0 + t)] (S m); rw [Nat.zero_add]; exact hSm_t m
      have hcond_proc :=
        isStochasticSubstitutionProcess_cond (isStochasticSubstitutionProcess_shift_add hproc t)
          hSm_0
      let μm : Measure Ω := (μ (S m))⁻¹ • μ.restrict (S m)
      have : IsProbabilityMeasure μm := isProbabilityMeasure_cond_of_ne_zero μ hSm0
      have hinit_m : ∀ᵐ ω ∂μm, α (0 + t) ω = m := by
        simp only [Nat.zero_add]; rw [ae_iff]
        have hsub : {ω | ¬α t ω = m} ∩ S m = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨h1, _, h2⟩ ↦ h1 h2
        simp [μm, Measure.restrict_apply' (hSm m), hsub]
      have hmap_m := substLimit_comp_eq_canonical_countable hcond_proc hinit_m r ρ
      have hm_sh : Measurable (substLimit (fun s ↦ α (s + t)) r ρ) :=
        measurable_substLimit (fun s ↦ (hproc.adapted (s + t)).mono (ℱ.le (s + t)) le_rfl) r ρ
      have hm_can : Measurable (substLimit (canonicalSubstProcess offspring m) r ρ) :=
        measurable_substLimit (fun s ↦
          ((isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring m).adapted
            s).mono ((canonicalSubstFiltration κ).le s) le_rfl) r ρ
      have hm0 := congrArg (fun m0 : Measure ℝ ↦ m0 {0}) hmap_m
      rw [Measure.map_apply hm_sh (measurableSet_singleton 0),
        Measure.map_apply hm_can (measurableSet_singleton 0)] at hm0
      have hset_eq : substLimit (fun s ↦ α (s + t)) r ρ ⁻¹' {0} = E₀ := by
        ext ω; simp [E₀, substLimit_shift_add α r hρ.ne' t ω, pow_ne_zero t hρ.ne']
      have hcan_eq : substLimit (canonicalSubstProcess offspring m) r ρ ⁻¹' {0} =
          {ω | substLimit (canonicalSubstProcess offspring m) r ρ ω = 0} := by ext ω; simp
      rw [hset_eq, hcan_eq, canonical_extinction_eq_prod_countable p offspring hsumm hr hρ hM m]
        at hm0
      simp only [smul_apply, smul_eq_mul, Measure.restrict_apply' (hSm m),
        Set.inter_comm E₀ (S m)] at hm0
      have hmul := congrArg (μ (S m) * ·) hm0
      rw [← mul_assoc, ENNReal.mul_inv_cancel hSm0 (measure_ne_top μ (S m)), one_mul] at hmul
      have hreal := congrArg ENNReal.toReal hmul
      rw [ENNReal.toReal_mul, ENNReal.toReal_prod] at hreal
      symm; refine hreal.trans ?_
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [ENNReal.toReal_pow]
      exact congrArg (· ^ m j) (canonicalZeroLimitProb_apply p offspring r ρ j).symm
  filter_upwards [hg_int.tendsto_ae_condExp hgmeas, ae_all_iff.mpr hcond_eq]
    with ω hconv hht hsurv
  rcases hsurv 0 with ⟨j₀, _⟩
  have : Nonempty ι := ⟨j₀⟩
  let qmax : ℝ := Finset.univ.sup' Finset.univ_nonempty q
  have hqmax_lt : qmax < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hq i
  have hh_conv : Tendsto (fun t ↦ h t ω) atTop (𝓝 (g ω)) :=
    hconv.congr fun t ↦ (hht t).symm
  have hh_le_qmax (t : ℕ) : h t ω ≤ qmax := by
    rcases hsurv t with ⟨j, hj⟩
    dsimp only [h]
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (q l) ^ (α t ω l)) (Finset.mem_univ j)]
    have herase : ∏ l ∈ Finset.univ.erase j, (q l) ^ (α t ω l) ≤ 1 :=
      Finset.prod_le_one₀ (fun l _ ↦ pow_nonneg (hq0 l) _) fun l _ ↦ pow_le_one₀ (hq0 l) (hq1 l)
    calc (q j) ^ (α t ω j) * ∏ l ∈ Finset.univ.erase j, (q l) ^ (α t ω l)
        ≤ (q j) ^ (α t ω j) * 1 := mul_le_mul_of_nonneg_left herase (pow_nonneg (hq0 j) _)
      _ ≤ (q j) ^ 1 := by rw [mul_one]; exact pow_le_pow_of_le_one (hq0 j) (hq1 j) hj
      _ ≤ qmax := by rw [pow_one]; exact Finset.le_sup' q (Finset.mem_univ j)
  have hg_lt_one : g ω < 1 := (le_of_tendsto hh_conv (.of_forall hh_le_qmax)).trans_lt hqmax_lt
  have hne0 : substLimit α r ρ ω ≠ 0 := fun h0 ↦ hg_lt_one.ne (Set.indicator_of_mem h0 _)
  exact lt_of_le_of_ne (substLimit_nonneg α hr hρ.le ω) (Ne.symm hne0)

end CountablePositivity

/-! ### 5. Infinite-support non-vacuity and subcritical sharpness witnesses -/

section CountableWitnesses

private def geomWitnessPMF' (r : ℝ≥0) (hr : r < 1) : PMF ℕ :=
  ⟨fun k ↦ ((1 - r : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) ^ k, by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    have hpow : (fun k : ℕ ↦ (r : ℝ≥0∞) ^ k) = fun k ↦ ((r ^ k : ℝ≥0) : ℝ≥0∞) := by ext k; simp
    rw [ENNReal.tsum_mul_left, hpow, ← ENNReal.coe_tsum (NNReal.summable_geometric hr),
      NNReal.tsum_geometric hr, ← ENNReal.coe_mul, mul_inv_cancel₀ (tsub_pos_of_lt hr).ne',
      ENNReal.coe_one]⟩

private lemma geomWitnessPMF'_ne_zero (r : ℝ≥0) (hr : r < 1) (hr0 : r ≠ 0) (k : ℕ) :
    geomWitnessPMF' r hr k ≠ 0 :=
  mul_ne_zero (ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hr).ne')
    (pow_ne_zero k (ENNReal.coe_ne_zero.mpr hr0))

private lemma geomWitnessPMF'_toReal (r : ℝ≥0) (hr : r < 1) (k : ℕ) :
    (geomWitnessPMF' r hr k).toReal = (1 - (r : ℝ)) * (r : ℝ) ^ k := by
  change (((1 - r : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) ^ k).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_pow, ENNReal.coe_toReal,
    NNReal.coe_sub hr.le, NNReal.coe_one]

private lemma summable_geomWitness'_sq (r : ℝ≥0) (hr : r < 1) :
    Summable fun k : ℕ ↦ (geomWitnessPMF' r hr k).toReal * (k : ℝ) ^ 2 := by
  have hnorm : ‖(r : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg r.coe_nonneg]; exact mod_cast hr
  exact ((hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (1 - (r : ℝ))).congr
    fun k ↦ by rw [geomWitnessPMF'_toReal]; ring

private lemma summable_geomWitness'_coe (r : ℝ≥0) (hr : r < 1) :
    Summable fun k : ℕ ↦ (geomWitnessPMF' r hr k).toReal * (k : ℝ) :=
  summable_one_of_summable_sq_pmf (geomWitnessPMF' r hr) (fun _ ↦ Nat.cast_nonneg _)
    (summable_geomWitness'_sq r hr)

private lemma tsum_geomWitness'_coe (r : ℝ≥0) (hr : r < 1) :
    ∑' k : ℕ, (geomWitnessPMF' r hr k).toReal * (k : ℝ) = (r : ℝ) / (1 - (r : ℝ)) := by
  have hnorm : ‖(r : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg r.coe_nonneg]; exact mod_cast hr
  have h1 : ∑' k : ℕ, (geomWitnessPMF' r hr k).toReal * (k : ℝ) =
      (1 - (r : ℝ)) * ∑' k : ℕ, (k : ℝ) * (r : ℝ) ^ k := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [geomWitnessPMF'_toReal]; ring
  rw [h1, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  field_simp [sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hr : (r : ℝ) < 1))]

/-- Supercritical infinite-support witness on `Fin 2 × ℕ`: the shifted-geometric two-type
stochastic substitution process with primitive mean matrix `[[2, 1], [2, 1]]`, Perron–Frobenius
eigenpair `(r = ![1, 1], ρ = 3)`, and infinite offspring support on both types satisfies
`Martingale (substMartingale α r ρ) ℱ μ`, almost-sure convergence to `substLimit α r ρ`,
`∀ i, canonicalZeroLimitProb p offspring r ρ i < 1`, and `∀ᵐ ω ∂μ, 0 < substLimit α r ρ ω`. -/
theorem exists_fin2_countable_substLimit_pos_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 2, PMF ℕ)
      (offspring : ∀ _ : Fin 2, ℕ → (Fin 2 → ℕ)) (α : ℕ → Ω → (Fin 2 → ℕ)),
      let r : Fin 2 → ℝ := ![1, 1]
      let ρ : ℝ := 3
      IsStochasticSubstitutionProcess ℱ μ p offspring α ∧
      (∀ i : Fin 2, ((p i).map (offspring i)).support.Infinite) ∧
      (countableOffspringMeanMatrix p offspring).IsPrimitive ∧
      countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r ∧
      Martingale (substMartingale α r ρ) ℱ μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 (substLimit α r ρ ω))) ∧
      (∀ i : Fin 2, canonicalZeroLimitProb p offspring r ρ i < 1) ∧
      (∀ᵐ ω ∂μ, 0 < substLimit α r ρ ω) := by
  let g := geomWitnessPMF' (1 / 2) (by norm_num)
  let p : ∀ _ : Fin 2, PMF ℕ := fun _ ↦ g
  let offspring : ∀ _ : Fin 2, ℕ → (Fin 2 → ℕ) := fun _ k ↦ ![k + 1, 1]
  let α₀ : Fin 2 → ℕ := Pi.single 0 1
  let Ω := CanonicalSubstSample (Fin 2) (fun _ ↦ ℕ)
  have hΩ : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ zero_ne_one (congrFun (congrFun h (0, 0, 0)) 0)⟩
  let μ := canonicalSubstMeasure p
  let ℱ := canonicalSubstFiltration (ι := Fin 2) (fun _ ↦ ℕ)
  let α := canonicalSubstProcess offspring α₀
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring α₀
  have hinf (i : Fin 2) : ((p i).map (offspring i)).support.Infinite := by
    rw [PMF.support_map]
    refine Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ by simpa [offspring] using congrFun hab 0)
      fun k ↦ ⟨k, geomWitnessPMF'_ne_zero (1 / 2) (by norm_num) (by norm_num) k, rfl⟩
  have hpmf_s : Summable fun k : ℕ ↦ (g k).toReal := ENNReal.summable_toReal g.tsum_coe_ne_top
  have hpmf_one : ∑' k : ℕ, (g k).toReal = 1 := tsum_pmf_toReal_eq_one g
  have hsumm2 (i j : Fin 2) : Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) ^ 2 := by
    fin_cases j
    · refine (((summable_geomWitness'_sq (1 / 2) (by norm_num)).add
        ((summable_geomWitness'_coe (1 / 2) (by norm_num)).mul_left 2)).add hpmf_s).congr
        fun k ↦ by simp [p, g, offspring]; ring
    · exact hpmf_s.congr fun k ↦ by simp [p, g, offspring]
  have hsumm1 (i j : Fin 2) : Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) :=
    summable_one_of_summable_sq_pmf (p i) (fun _ ↦ Nat.cast_nonneg _) (hsumm2 i j)
  have hmean (i : Fin 2) :
      countableOffspringMeanMatrix p offspring i 0 = 2 ∧
        countableOffspringMeanMatrix p offspring i 1 = 1 := by
    constructor
    · rw [countableOffspringMeanMatrix_apply]
      have hc : (fun k : ℕ ↦ (p i k).toReal * (offspring i k 0 : ℝ)) =
          fun k ↦ (g k).toReal * (k : ℝ) + (g k).toReal := by
        ext k; simp [p, g, offspring]; ring
      rw [hc, (summable_geomWitness'_coe (1 / 2) (by norm_num)).tsum_add hpmf_s,
        tsum_geomWitness'_coe, hpmf_one]; norm_num
    · rw [countableOffspringMeanMatrix_apply]; simpa [p, g, offspring] using hpmf_one
  let r : Fin 2 → ℝ := ![1, 1]
  let ρ : ℝ := 3
  have hr_pos : ∀ i : Fin 2, 0 < r i := fun i ↦ by fin_cases i <;> norm_num [r]
  have hr_nn : ∀ i : Fin 2, 0 ≤ r i := fun i ↦ (hr_pos i).le
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hρ_gt1 : 1 < ρ := by norm_num [ρ]
  have hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive := by
    refine ⟨countableOffspringMeanMatrix_nonneg p offspring, ⟨1, Nat.one_pos, fun i j ↦ ?_⟩⟩
    rw [pow_one]; fin_cases j
    · change 0 < countableOffspringMeanMatrix p offspring i 0; rw [(hmean i).1]; norm_num
    · change 0 < countableOffspringMeanMatrix p offspring i 1; rw [(hmean i).2]; norm_num
  have hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, r, ρ]
    rw [(hmean i).1, (hmean i).2]; fin_cases i <;> norm_num
  have h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ := by
    simp only [α, canonicalSubstProcess_zero]; exact integrable_const _
  have hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ := by
    simpa [α, canonicalSubstProcess_zero] using (memLp_const (∑ i, (α₀ i : ℝ)) : MemLp _ 2 μ)
  have hm := substMartingale_martingale_countable hsumm1 hproc hρ_pos hM h0
  have hae_conv := ae_tendsto_substLimit_countable hsumm1 hproc hr_nn hρ_pos hM
  have hint_lim : 0 < ∫ ω, substLimit α r ρ ω ∂μ := by
    rw [integral_substLimit_eq_countable hsumm2 hproc hr_pos hρ_gt1 hM hL2]
    simp [α₀, substMartingale_zero, Pi.single_apply, r]
  have hq0_lt : canonicalZeroLimitProb p offspring r ρ 0 < 1 :=
    canonicalZeroLimitProb_lt_one_of_process_integral_pos hproc
      (.of_forall fun ω ↦ canonicalSubstProcess_zero offspring α₀ ω) r ρ hint_lim
  have hq_all : ∀ i : Fin 2, canonicalZeroLimitProb p offspring r ρ i < 1 :=
    canonicalZeroLimitProb_lt_one_forall_of_isPrimitive p offspring hsumm1 hprim hr_nn hρ_pos hM
      ⟨0, hq0_lt⟩
  have hsurv_all (ω : Ω) : ∀ t : ℕ, ∃ j : Fin 2, 0 < α t ω j := by
    intro t; induction t with
    | zero => exact ⟨0, by simp [α, α₀, canonicalSubstProcess_zero]⟩
    | succ t ih =>
      rcases ih with ⟨i₀, hi₀⟩
      refine ⟨1, ?_⟩
      rw [show α (t + 1) ω 1 = canonicalSubstStep offspring t (α t ω) ω 1 by
        simp [α, canonicalSubstProcess_succ], canonicalSubstStep_apply]
      have hterm : 0 < ∑ r ∈ Finset.range (α t ω i₀), offspring i₀ (ω (t, i₀, r) i₀) 1 := by
        simpa [offspring] using hi₀
      exact lt_of_lt_of_le hterm (Finset.single_le_sum
        (f := fun i ↦ ∑ r ∈ Finset.range (α t ω i), offspring i (ω (t, i, r) i) 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hae_pos : ∀ᵐ ω ∂μ, 0 < substLimit α r ρ ω := by
    filter_upwards [ae_substLimit_pos_of_prob_eq_zero_lt_one_countable hsumm1 hproc hr_nn hρ_pos
      hM hq_all] with ω hω
    exact hω (hsurv_all ω)
  exact ⟨Ω, hΩ, inferInstance, ℱ, μ, inferInstance, p, offspring, α, hproc, hinf, hprim, hM, hm,
    hae_conv, hq_all, hae_pos⟩

/-- Subcritical infinite-support sharpness witness on `Fin 1 × ℕ`: for geometric offspring with
parameter `1 / 4` (mean `ρ = 1 / 3 < 1`), `substMartingale` is a martingale with constant unit
expectation `∫ ω, substMartingale α r ρ t ω ∂μ = 1` at every finite time `t` and converges almost
surely, yet the population goes extinct in finite time a.s. and `substLimit α r ρ = 0` a.s. -/
theorem exists_fin1_countable_subcritical_substLimit_eq_zero_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (p : ∀ _ : Fin 1, PMF ℕ)
      (offspring : ∀ _ : Fin 1, ℕ → (Fin 1 → ℕ)) (α : ℕ → Ω → (Fin 1 → ℕ)),
      let r : Fin 1 → ℝ := ![1]
      let ρ : ℝ := 1 / 3
      IsStochasticSubstitutionProcess ℱ μ p offspring α ∧
      ((p 0).map (offspring 0)).support.Infinite ∧
      countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r ∧
      Martingale (substMartingale α r ρ) ℱ μ ∧
      (∀ t : ℕ, ∫ ω, substMartingale α r ρ t ω ∂μ = 1) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 (substLimit α r ρ ω))) ∧
      (∀ᵐ ω ∂μ, (∃ T : ℕ, ∀ t ≥ T, α t ω = 0) ∧ substLimit α r ρ ω = 0) := by
  let p : ∀ _ : Fin 1, PMF ℕ := fun _ ↦ geomWitnessPMF' (1 / 4) (by norm_num)
  let offspring : ∀ _ : Fin 1, ℕ → (Fin 1 → ℕ) := fun _ k _ ↦ k
  let α₀ : Fin 1 → ℕ := ![1]
  let Ω := CanonicalSubstSample (Fin 1) (fun _ ↦ ℕ)
  have hΩ : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ zero_ne_one (congrFun (congrFun h (0, 0, 0)) 0)⟩
  let μ := canonicalSubstMeasure p
  let ℱ := canonicalSubstFiltration (ι := Fin 1) (fun _ ↦ ℕ)
  let α := canonicalSubstProcess offspring α₀
  have hproc := isStochasticSubstitutionProcess_canonicalSubstProcess_countable p offspring α₀
  have hinf : ((p 0).map (offspring 0)).support.Infinite := by
    rw [PMF.support_map]
    refine Set.infinite_of_injective_forall_mem (fun a b hab ↦ congrFun hab 0)
      fun k ↦ ⟨k, geomWitnessPMF'_ne_zero (1 / 4) (by norm_num) (by norm_num) k, rfl⟩
  have hsumm (i j : Fin 1) : Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ) :=
    summable_geomWitness'_coe (1 / 4) (by norm_num)
  let r : Fin 1 → ℝ := ![1]
  let ρ : ℝ := 1 / 3
  have hr : ∀ i : Fin 1, 0 < r i := fun i ↦ by fin_cases i; norm_num [r]
  have hρ0 : 0 < ρ := by norm_num [ρ]
  have hρ1 : ρ < 1 := by norm_num [ρ]
  have hM : countableOffspringMeanMatrix p offspring *ᵥ r = ρ • r := by
    ext i; fin_cases i
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, countableOffspringMeanMatrix_apply, Pi.smul_apply, smul_eq_mul, r, ρ,
      Matrix.cons_val_zero, mul_one]
    rw [show (fun k : ℕ ↦ (p 0 k).toReal * (offspring 0 k 0 : ℝ)) =
      fun k ↦ (geomWitnessPMF' (1 / 4) (by norm_num) k).toReal * (k : ℝ) from rfl,
      tsum_geomWitness'_coe]
    norm_num
  have h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ := by
    simp only [α, canonicalSubstProcess_zero]; exact integrable_const _
  have hm := substMartingale_martingale_countable hsumm hproc hρ0 hM h0
  have hint_eq (t : ℕ) : ∫ ω, substMartingale α r ρ t ω ∂μ = 1 := by
    rw [integral_substMartingale_eq_countable hsumm hproc hρ0 hM h0 t]
    simp [α₀, r, substMartingale_zero]
  exact ⟨Ω, hΩ, inferInstance, ℱ, μ, inferInstance, p, offspring, α, hproc, hinf, hM, hm,
    hint_eq, ae_tendsto_substLimit_countable hsumm hproc (fun i ↦ (hr i).le) hρ0 hM,
    ae_substLimit_eq_zero_of_lt_one_countable hsumm hproc hr hρ0 hρ1 hM⟩

end CountableWitnesses

end ProbabilityTheory
