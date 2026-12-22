module

public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kesten–Stigum Martingale, Limit Convergence, and Positivity

Builds on `PaperLib.Probability.BranchingProcess.MultitypeSubstitution` to establish the
martingale convergence and positivity theory of bounded-offspring multitype stochastic substitution
processes:

1. **Kesten–Stigum martingale and `L^2` / a.s. convergence**: `substMartingale` and its almost-sure
   limit `substLimit`, martingale property `substMartingale_martingale`, `L^2` convergence
   `tendsto_eLpNorm_substLimit`, mean preservation `integral_substLimit_eq`, and general a.s.
   convergence `ae_tendsto_substLimit`, together with shift, integrability, `L^p`, expected-size,
   and initial-configuration disintegration helpers.
2. **Almost-sure positivity**: `ae_substLimit_pos` proves `0 < substLimit α r ρ ω` a.s. on
   `{∃ i, 0 < α 0 ω i}` for non-extinguishing supercritical processes via joint-law transfer to
   `canonicalSubstProcess` (`map_process_eq_canonicalSubstProcess`,
   `substLimit_comp_eq_canonical`), product-process multiplicativity of extinction probabilities
   (`sum_isStochasticSubstitutionProcess`), and high-generation offspring growth.

## Main declarations

- `ProbabilityTheory.substMartingale`, `ProbabilityTheory.substMartingale_def`,
  `ProbabilityTheory.substMartingale_zero`, `ProbabilityTheory.substMartingale_nonneg`
- `ProbabilityTheory.substLimit`, `ProbabilityTheory.substLimit_def`,
  `ProbabilityTheory.substLimit_eq_of_tendsto`, `ProbabilityTheory.substLimit_nonneg`,
  `ProbabilityTheory.measurable_substLimit`, `ProbabilityTheory.substLimit_shift`
- `ProbabilityTheory.measurableSet_singleton_pi_nat`,
  `ProbabilityTheory.measurableSet_eq_const_of_measurable`,
  `ProbabilityTheory.integrable_sum_of_integrable_zero`,
  `ProbabilityTheory.memLp_dotProduct_of_memLp_sum`,
  `ProbabilityTheory.integrable_dotProduct_of_integrable_sum`,
  `ProbabilityTheory.ae_of_forall_init_eq`
- `ProbabilityTheory.substMartingale_martingale`, `ProbabilityTheory.integral_substMartingale_eq`,
  `ProbabilityTheory.memLp_substMartingale`, `ProbabilityTheory.integral_sum_le_pow`,
  `ProbabilityTheory.tendsto_eLpNorm_substLimit`, `ProbabilityTheory.integral_substLimit_eq`,
  `ProbabilityTheory.ae_tendsto_substLimit`
- `ProbabilityTheory.map_process_eq_canonicalSubstProcess`,
  `ProbabilityTheory.substLimit_comp_eq_canonical`,
  `ProbabilityTheory.sum_isStochasticSubstitutionProcess`,
  `ProbabilityTheory.tsum_pmf_mul_eq_sum`, `ProbabilityTheory.ae_substLimit_pos`

## References

* Nero Ziyu Li, Thomas Britz, *On the scale-freeness of random colored substitution networks*,
  arXiv:2109.14463 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Kesten–Stigum martingale and L² / almost-sure convergence -/

section KestenStigum

/-- Normalized Kesten–Stigum martingale `W_t = (α_t · r) / ρ^t`. -/
def substMartingale {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) (r : ι → ℝ)
    (ρ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  (∑ i, (α t ω i : ℝ) * r i) / ρ ^ t

theorem substMartingale_def {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) (r : ι → ℝ)
    (ρ : ℝ) (t : ℕ) (ω : Ω) :
    substMartingale α r ρ t ω = (∑ i, (α t ω i : ℝ) * r i) / ρ ^ t := rfl

@[simp]
theorem substMartingale_zero {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) (r : ι → ℝ)
    (ρ : ℝ) (ω : Ω) :
    substMartingale α r ρ 0 ω = ∑ i, (α 0 ω i : ℝ) * r i := by
  simp [substMartingale_def]

/-- Pointwise nonnegativity of `substMartingale` when `0 ≤ r i` and `0 ≤ ρ`. -/
theorem substMartingale_nonneg {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℕ) (ω : Ω) :
    0 ≤ substMartingale α r ρ t ω :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hr i)) (pow_nonneg hρ t)

/-- Almost-sure limit `W_∞ = lim_{t → ∞} W_t` of the Kesten–Stigum martingale, defaulted to `0` on
the null set where convergence fails. -/
def substLimit {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) (r : ι → ℝ)
    (ρ : ℝ) (ω : Ω) : ℝ :=
  have := Classical.propDecidable
  if ∃ L : ℝ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 L) then
    limUnder atTop (fun t ↦ substMartingale α r ρ t ω)
  else 0

theorem substLimit_def {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) (r : ι → ℝ)
    (ρ : ℝ) (ω : Ω) :
    substLimit α r ρ ω =
      @ite ℝ (∃ L : ℝ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 L))
        (Classical.propDecidable _)
        (limUnder atTop (fun t ↦ substMartingale α r ρ t ω)) 0 := rfl

/-- When `t ↦ substMartingale α r ρ t ω` converges to `L`, `substLimit α r ρ ω = L`. -/
theorem substLimit_eq_of_tendsto {Ω ι : Type*} [Fintype ι] {α : ℕ → Ω → (ι → ℕ)} {r : ι → ℝ}
    {ρ : ℝ} {ω : Ω} {L : ℝ} (hL : Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 L)) :
    substLimit α r ρ ω = L := by
  classical
  rw [substLimit_def]
  split_ifs with h
  · exact hL.limUnder_eq
  · exact (h ⟨L, hL⟩).elim

/-- Pointwise nonnegativity of `substLimit` when `0 ≤ r i` and `0 ≤ ρ`. -/
theorem substLimit_nonneg {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) {r : ι → ℝ}
    (hr : ∀ i, 0 ≤ r i) {ρ : ℝ} (hρ : 0 ≤ ρ) (ω : Ω) :
    0 ≤ substLimit α r ρ ω := by
  classical
  rw [substLimit_def]
  split_ifs with h
  · rcases h with ⟨L, hL⟩
    rw [hL.limUnder_eq]
    exact ge_of_tendsto hL (.of_forall fun t ↦ substMartingale_nonneg α hr hρ t ω)
  · exact le_rfl

/-- Measurability of `substLimit α r ρ` whenever each generation map `α t` is measurable. -/
theorem measurable_substLimit {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω}
    {α : ℕ → Ω → (ι → ℕ)} (hm : ∀ t, Measurable (α t)) (r : ι → ℝ) (ρ : ℝ) :
    Measurable (substLimit α r ρ) := by
  classical
  let W : ℕ → Ω → ℝ := fun t ω ↦ substMartingale α r ρ t ω
  have hWm (t : ℕ) : Measurable (W t) :=
    (Finset.measurable_sum _ fun i _ ↦
      (measurable_from_top.comp ((measurable_pi_apply i).comp (hm t))).mul_const (r i)).div_const _
  let S : Set Ω :=
    ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N, {ω | |W m ω - W n ω| < 1 / (k + 1 : ℝ)}
  have hSm : MeasurableSet S := MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.biInter (Set.to_countable _) fun m _ ↦
      MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
        measurableSet_lt (continuous_abs.measurable.comp ((hWm m).sub (hWm n))) measurable_const
  have hSeq (ω : Ω) : ω ∈ S ↔ ∃ L : ℝ, Tendsto (fun t ↦ W t ω) atTop (𝓝 L) := by
    constructor
    · intro hω
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      simp only [S, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] at hω
      obtain ⟨N, hN⟩ := hω k
      exact ⟨N, fun m hm n hn ↦ (Real.dist_eq _ _).symm ▸ (hN m hm n hn).trans hk⟩
    · rintro ⟨L, hL⟩
      have hcauchy := Metric.cauchySeq_iff.mp hL.cauchySeq
      simp only [S, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
      intro k
      exact hcauchy (1 / (k + 1 : ℝ)) (by positivity)
  let L : Ω → ℝ := fun ω ↦ (⨆ N : ℕ, ⨅ k : ℕ, (W (k + N) ω : EReal)).toReal
  have hLm : Measurable L := by
    refine measurable_ereal_toReal.comp (Measurable.iSup fun N ↦ Measurable.iInf fun k ↦ ?_)
    exact measurable_coe_real_ereal.comp (hWm (k + N))
  have hEq : substLimit α r ρ = S.piecewise L 0 := by
    ext ω
    by_cases hω : ω ∈ S
    · obtain ⟨L₀, hL₀⟩ := (hSeq ω).mp hω
      rw [substLimit_eq_of_tendsto hL₀, Set.piecewise_eq_of_mem _ _ _ hω]
      have hL_ereal : Tendsto (fun t ↦ (W t ω : EReal)) atTop (𝓝 (L₀ : EReal)) :=
        continuous_coe_real_ereal.continuousAt.tendsto.comp hL₀
      have hsup : (⨆ N : ℕ, ⨅ k : ℕ, (W (k + N) ω : EReal)) = (L₀ : EReal) := by
        have hli := hL_ereal.liminf_eq
        rw [Filter.liminf_eq_iSup_iInf_of_nat'] at hli
        exact hli
      simp [L, hsup]
    · have hn : ¬ ∃ L : ℝ, Tendsto (fun t ↦ W t ω) atTop (𝓝 L) := fun h ↦ hω ((hSeq ω).mpr h)
      rw [substLimit_def]
      split_ifs with h
      · exact (hn h).elim
      · simp [Set.piecewise_eq_of_notMem _ _ _ hω]
  rw [hEq]
  exact hLm.piecewise hSm measurable_zero

/-- Time-shift scaling identity for the Kesten–Stigum limit: shifting `α` by one generation
multiplies `substLimit` by `ρ` when `ρ ≠ 0`. -/
theorem substLimit_shift {Ω ι : Type*} [Fintype ι] (α : ℕ → Ω → (ι → ℕ)) (r : ι → ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (ω : Ω) :
    substLimit (fun s ↦ α (s + 1)) r ρ ω = ρ * substLimit α r ρ ω := by
  classical
  have hsc (s : ℕ) :
      substMartingale (fun k ↦ α (k + 1)) r ρ s ω = ρ * substMartingale α r ρ (s + 1) ω := by
    simp only [substMartingale, pow_succ']; field_simp [hρ]
  by_cases hc : ∃ L, Tendsto (fun s ↦ substMartingale α r ρ s ω) atTop (𝓝 L)
  · rcases hc with ⟨L, hL⟩
    have hL' : Tendsto (fun s ↦ substMartingale (fun k ↦ α (k + 1)) r ρ s ω) atTop (𝓝 (ρ * L)) := by
      simpa only [hsc] using ((tendsto_add_atTop_iff_nat 1).mpr hL).const_mul ρ
    rw [substLimit_eq_of_tendsto hL, substLimit_eq_of_tendsto hL']
  · have hn : ¬ ∃ L, Tendsto (fun s ↦ substMartingale (fun k ↦ α (k + 1)) r ρ s ω) atTop (𝓝 L) := by
      rintro ⟨L, hL⟩
      refine hc ⟨ρ⁻¹ * L, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
      simpa only [hsc, ← mul_assoc, inv_mul_cancel₀ hρ, one_mul] using hL.const_mul ρ⁻¹
    simp [substLimit_def, hc, hn]

/-- Any singleton `{n}` in a finite-dimensional product `ι → ℕ` is measurable. -/
theorem measurableSet_singleton_pi_nat {ι : Type*} [Finite ι] (n : ι → ℕ) :
    MeasurableSet ({n} : Set (ι → ℕ)) := by
  rw [show ({n} : Set (ι → ℕ)) = Set.univ.pi fun i ↦ {n i} by ext x; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (n i)

/-- The level set `{ω | f ω = n}` is `m`-measurable for any `m`-measurable `f : Ω → (ι → ℕ)` on a
finite index type `ι`. -/
theorem measurableSet_eq_const_of_measurable {Ω ι : Type*} [Finite ι]
    {m : MeasurableSpace Ω} {f : Ω → (ι → ℕ)} (hf : Measurable[m] f) (n : ι → ℕ) :
    MeasurableSet[m] {ω | f ω = n} := hf (measurableSet_singleton_pi_nat n)

/-- Integrability of the total population `∑ i, α t · i` propagates from generation `0` to all
generations `t` for a stochastic substitution process. -/
theorem integrable_sum_of_integrable_zero {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Finite (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) (t : ℕ) :
    Integrable (fun ω ↦ ∑ i, (α t ω i : ℝ)) μ :=
  memLp_one_iff_integrable.mp (memLp_sum_of_memLp_zero hproc (memLp_one_iff_integrable.mpr h0) t)

/-- Any weighted coordinate sum `∑ i, α t · i * w i` lies in `L^q(μ)` whenever the total
population `∑ i, α t · i` lies in `L^q(μ)` and `α` is `ℱ`-adapted. -/
theorem memLp_dotProduct_of_memLp_sum {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {α : ℕ → Ω → (ι → ℕ)}
    (hadapt : ∀ t, Measurable[ℱ t] (α t)) {q : ℝ≥0∞} {t : ℕ}
    (ht : MemLp (fun ω ↦ ∑ i, (α t ω i : ℝ)) q μ) (w : ι → ℝ) :
    MemLp (fun ω ↦ ∑ i, (α t ω i : ℝ) * w i) q μ := by
  have hm_t : Measurable (α t) := (hadapt t).mono (ℱ.le t) le_rfl
  refine (ht.const_mul (∑ i, |w i|)).mono' ((Finset.measurable_sum _ fun i _ ↦
    (measurable_from_top.comp ((measurable_pi_apply i).comp hm_t)).mul_const (w i))
      |>.stronglyMeasurable.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm (|w i|)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α t ω j)) (Finset.mem_univ i)) (abs_nonneg _)

/-- Any weighted coordinate sum `∑ i, α t · i * w i` is integrable whenever the total population
`∑ i, α t · i` is integrable and `α` is `ℱ`-adapted. -/
theorem integrable_dotProduct_of_integrable_sum {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} {α : ℕ → Ω → (ι → ℕ)}
    (hadapt : ∀ t, Measurable[ℱ t] (α t)) {t : ℕ}
    (ht : Integrable (fun ω ↦ ∑ i, (α t ω i : ℝ)) μ) (w : ι → ℝ) :
    Integrable (fun ω ↦ ∑ i, (α t ω i : ℝ) * w i) μ :=
  memLp_one_iff_integrable.mp
    (memLp_dotProduct_of_memLp_sum hadapt (memLp_one_iff_integrable.mpr ht) w)

/-- The normalized scalar projection `substMartingale α r ρ` is a martingale whenever
`offspringMeanMatrix p offspring *ᵥ r = ρ • r`, `0 < ρ`, and `∑ i, α 0 · i` is integrable. -/
theorem substMartingale_martingale {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) :
    Martingale (substMartingale α r ρ) ℱ μ := by
  have hadapt : StronglyAdapted ℱ (substMartingale α r ρ) := fun t ↦
    ((Finset.measurable_sum _ fun i _ ↦ (measurable_from_top.comp
      ((measurable_pi_apply i).comp (hproc.adapted t))).mul_const _).div_const _).stronglyMeasurable
  have hint (t : ℕ) : Integrable (substMartingale α r ρ t) μ :=
    (integrable_dotProduct_of_integrable_sum hproc.adapted
      (integrable_sum_of_integrable_zero hproc h0 t) r).div_const _
  refine martingale_of_setIntegral_eq_succ hadapt hint fun t B hB ↦ ?_
  have hdot_int (s : ℕ) : Integrable (fun ω ↦ ∑ j, (α s ω j : ℝ) * r j) μ :=
    integrable_dotProduct_of_integrable_sum hproc.adapted
      (integrable_sum_of_integrable_zero hproc h0 s) r
  have hmul_eq (ω : Ω) :
      ∑' y : ι → ℕ, (branchStepPMF p offspring (α t ω) y).toReal * ∑ j, (y j : ℝ) * r j =
        ρ * ∑ i, (α t ω i : ℝ) * r i := by
    rw [tsum_branchStepPMF_mul_dotProduct_eq_mulVec, hM]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcond := setIntegral_comp_succ_eq hproc hB (fun y ↦ ∑ j, (y j : ℝ) * r j)
    (hdot_int (t + 1)) (by simp_rw [hmul_eq]; exact (hdot_int t).const_mul ρ)
  simp_rw [hmul_eq, integral_const_mul] at hcond
  simp only [substMartingale, div_eq_inv_mul, integral_const_mul, hcond, pow_succ', mul_inv]
  field_simp [hρ.ne']

/-- Constant expectation of `substMartingale α r ρ t` across generations `t`. -/
theorem integral_substMartingale_eq {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) (t : ℕ) :
    ∫ ω, substMartingale α r ρ t ω ∂μ = ∫ ω, substMartingale α r ρ 0 ω ∂μ := by
  simpa using ((substMartingale_martingale hproc hρ hM h0).setIntegral_eq
    (Nat.zero_le t) MeasurableSet.univ).symm

/-- `substMartingale α r ρ t` belongs to `L^q(μ)` whenever the initial total population belongs to
`L^q(μ)`. -/
theorem memLp_substMartingale {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Finite (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} {ρ : ℝ} {q : ℝ≥0∞}
    (hq : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) q μ) (t : ℕ) :
    MemLp (substMartingale α r ρ t) q μ := by
  rw [show substMartingale α r ρ t = fun ω ↦ (ρ ^ t)⁻¹ * ∑ i, (α t ω i : ℝ) * r i by
    ext ω; simp [substMartingale, div_eq_inv_mul]]
  exact (memLp_dotProduct_of_memLp_sum hproc.adapted
    (memLp_sum_of_memLp_zero hproc hq t) r).const_mul (ρ ^ t)⁻¹

/-- Expected total population bound `𝔼[∑ i, α t · i] ≤ (min_i r i)⁻¹ * ρ^t * 𝔼[W_0]` when
`offspringMeanMatrix p offspring *ᵥ r = ρ • r` with `∀ i, 0 < r i` and `0 < ρ`. -/
theorem integral_sum_le_pow {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 0 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r)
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
  refine (integral_mono (integrable_sum_of_integrable_zero hproc h0 t)
    ((integrable_dotProduct_of_integrable_sum hproc.adapted
      (integrable_sum_of_integrable_zero hproc h0 t) r).const_mul _) hpt).trans_eq ?_
  rw [integral_const_mul, ← integral_substMartingale_eq hproc hρ hM h0 t]
  simp_rw [show ∀ ω, substMartingale α r ρ t ω =
    (ρ ^ t)⁻¹ * ∑ i, (α t ω i : ℝ) * r i from fun _ ↦ by simp [substMartingale, div_eq_inv_mul],
    integral_const_mul]
  rw [← mul_assoc, mul_assoc rmin⁻¹ (ρ ^ t), mul_inv_cancel₀ (pow_ne_zero t hρ.ne'), mul_one]

private lemma integral_sq_substMartingale_le {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, ∫ ω, (substMartingale α r ρ t ω) ^ 2 ∂μ ≤ C := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ :=
    (memLp_sum_of_memLp_zero hproc hL2 0).integrable one_le_two
  have hm := substMartingale_martingale hproc hρ0 hM h0
  let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  let gvar : ι → ℝ := fun i ↦ ∑ k, (p i k).toReal *
    ((∑ j, (offspring i k j : ℝ) * r j) -
      ∑ k', (p i k').toReal * ∑ j, (offspring i k' j : ℝ) * r j) ^ 2
  let Cvar : ℝ := Finset.univ.sup' Finset.univ_nonempty gvar
  have hCvar_nn : 0 ≤ Cvar := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact le_trans (Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (Finset.le_sup' gvar (Finset.mem_univ i₀))
  have hW_memLp (t : ℕ) : MemLp (substMartingale α r ρ t) 2 μ := memLp_substMartingale hproc hL2 t
  have hdiff_step (t : ℕ) :
      ∫ ω, (substMartingale α r ρ (t + 1) ω) ^ 2 ∂μ =
        ∫ ω, (substMartingale α r ρ t ω) ^ 2 ∂μ +
          ∫ ω, (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2 ∂μ := by
    have hdiff_int : Integrable (fun ω ↦
        (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2) μ :=
      ((hW_memLp (t + 1)).sub (hW_memLp t)).integrable_sq
    have h2 : Integrable (fun ω ↦ substMartingale α r ρ t ω ^ 2) μ := (hW_memLp t).integrable_sq
    have h2mul : Integrable (substMartingale α r ρ t * substMartingale α r ρ t) μ :=
      (hW_memLp t).integrable_mul (hW_memLp t)
    have hcross_int : Integrable (fun ω ↦ substMartingale α r ρ t ω *
        (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω)) μ :=
      (hW_memLp t).integrable_mul ((hW_memLp (t + 1)).sub (hW_memLp t))
    have hcross2 : Integrable (fun ω ↦ 2 * (substMartingale α r ρ t ω *
        (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω))) μ := hcross_int.const_mul 2
    have h12 : Integrable (fun ω ↦ substMartingale α r ρ t ω ^ 2 + 2 * (substMartingale α r ρ t ω *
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
    rw [integral_add h12 hdiff_int, integral_add h2 hcross2, integral_const_mul,
      hcross, mul_zero, add_zero]
  have hsum_le_dot := integral_sum_le_pow hproc hr hρ0 hM h0
  have hinc_bound (t : ℕ) :
      ∫ ω, (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2 ∂μ ≤
        (Cvar * rmin⁻¹ * ∫ ω, substMartingale α r ρ 0 ω ∂μ) * ρ⁻¹ ^ (t + 2) := by
    have hrew (ω : Ω) : (substMartingale α r ρ (t + 1) ω - substMartingale α r ρ t ω) ^ 2 =
        (ρ ^ (t + 1))⁻¹ ^ 2 * ((∑ j, (α (t + 1) ω j : ℝ) * r j) -
          ∑ i, (α t ω i : ℝ) * ((offspringMeanMatrix p offspring) *ᵥ r) i) ^ 2 := by
      rw [hM]; simp only [substMartingale, pow_succ', Pi.smul_apply, smul_eq_mul]
      have hmul : ∑ i, (α t ω i : ℝ) * (ρ * r i) = ρ * ∑ i, (α t ω i : ℝ) * r i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul]; field_simp [hρ0.ne']
    simp_rw [hrew, integral_const_mul]
    calc (ρ ^ (t + 1))⁻¹ ^ 2 * ∫ ω, ((∑ j, (α (t + 1) ω j : ℝ) * r j) -
          ∑ i, (α t ω i : ℝ) * ((offspringMeanMatrix p offspring) *ᵥ r) i) ^ 2 ∂μ
        ≤ (ρ ^ (t + 1))⁻¹ ^ 2 * (Cvar * ∫ ω, ∑ i, (α t ω i : ℝ) ∂μ) :=
          mul_le_mul_of_nonneg_left
            (integral_sq_dotProduct_succ_sub_mulVec_le hproc hL2 t r) (sq_nonneg _)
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
  rw [htele]
  refine add_le_add_right ?_ _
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

private lemma eLpNorm_two_le_of_memLp_integral_sq_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hsq : ∫ ω, (f ω) ^ 2 ∂μ ≤ C) :
    eLpNorm f 2 μ ≤ ((Real.toNNReal (Real.sqrt C) : ℝ≥0) : ℝ≥0∞) := by
  have hpow_le : (eLpNorm f 2 μ) ^ (2 : ℝ) ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
      lintegral_congr fun ω ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ← eNorm_pow,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)],
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq
  calc eLpNorm f 2 μ
      = ((eLpNorm f 2 μ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num), ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal C) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hpow_le (by norm_num)
    _ = ((Real.toNNReal (Real.sqrt C) : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.sqrt_eq_rpow]; rfl

private lemma eLpNorm_substMartingale_bdd {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    ∃ R : ℝ≥0, ∀ t : ℕ, eLpNorm (substMartingale α r ρ t) 2 μ ≤ R := by
  obtain ⟨C, hC, hsq⟩ := integral_sq_substMartingale_le hproc hr hρ hM hL2
  exact ⟨Real.toNNReal (Real.sqrt C), fun t ↦
    eLpNorm_two_le_of_memLp_integral_sq_le (memLp_substMartingale hproc hL2 t) hC (hsq t)⟩

private lemma ae_tendsto_substLimit_of_memLp {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 (substLimit α r ρ ω))) ∧
      substLimit α r ρ =ᵐ[μ] ℱ.limitProcess (substMartingale α r ρ) μ := by
  have hm := substMartingale_martingale hproc (zero_lt_one.trans hρ) hM
    ((memLp_sum_of_memLp_zero hproc hL2 0).integrable one_le_two)
  obtain ⟨R, hR⟩ := eLpNorm_substMartingale_bdd hproc hr hρ hM hL2
  have hae := hm.ae_tendsto_limitProcess_of_eLpNorm_bdd one_le_two hR
  exact ⟨hae.mono fun ω hω ↦ by rwa [substLimit_eq_of_tendsto hω],
    hae.mono fun ω hω ↦ substLimit_eq_of_tendsto hω⟩

/-- Under finite second moment of the initial population, `substMartingale α r ρ` converges in
`L^2(μ)` to `substLimit α r ρ` whenever `offspringMeanMatrix p offspring *ᵥ r = ρ • r`, `1 < ρ`,
and `∀ i, 0 < r i`. -/
theorem tendsto_eLpNorm_substLimit {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    Tendsto (fun t ↦ eLpNorm (substMartingale α r ρ t - substLimit α r ρ) 2 μ) atTop (𝓝 0) := by
  have hm := substMartingale_martingale hproc (zero_lt_one.trans hρ) hM
    ((memLp_sum_of_memLp_zero hproc hL2 0).integrable one_le_two)
  obtain ⟨R, hR⟩ := eLpNorm_substMartingale_bdd hproc hr hρ hM hL2
  have hlim := (ae_tendsto_substLimit_of_memLp hproc hr hρ hM hL2).2
  exact (hm.tendsto_eLpNorm_limitProcess_of_eLpNorm_bdd (by norm_num) (by norm_num) hR).congr
    fun t ↦ eLpNorm_congr_ae (hlim.mono fun _ hω ↦ by simp [hω])

/-- Under finite second moment of the initial population, the Kesten–Stigum limit preserves the
expectation: `∫ ω, substLimit α r ρ ω ∂μ = ∫ ω, substMartingale α r ρ 0 ω ∂μ`. -/
theorem integral_substLimit_eq {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r)
    (hL2 : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μ) :
    ∫ ω, substLimit α r ρ ω ∂μ = ∫ ω, substMartingale α r ρ 0 ω ∂μ := by
  have hm := substMartingale_martingale hproc (zero_lt_one.trans hρ) hM
    ((memLp_sum_of_memLp_zero hproc hL2 0).integrable one_le_two)
  obtain ⟨R, hR⟩ := eLpNorm_substMartingale_bdd hproc hr hρ hM hL2
  have hlim := (ae_tendsto_substLimit_of_memLp hproc hr hρ hM hL2).2
  have hce := hm.ae_eq_condExp_limitProcess_of_eLpNorm_bdd (by norm_num) (by norm_num) hR 0
  rw [integral_congr_ae hlim, ← integral_condExp (ℱ.le 0), ← integral_congr_ae hce]

/-- Disintegration over initial configurations: if `P` holds almost surely under every positive-mass
conditioned measure on `{ω | α 0 ω = n}`, then `P` holds `μ`-almost surely. -/
theorem ae_of_forall_init_eq {Ω ι : Type*} [Finite ι] {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {α : ℕ → Ω → (ι → ℕ)}
    (hadapt0 : Measurable[ℱ 0] (α 0)) {P : Ω → Prop}
    (hP : ∀ n : ι → ℕ, μ {ω | α 0 ω = n} ≠ 0 →
      ∀ᵐ ω ∂((μ {ω | α 0 ω = n})⁻¹ • μ.restrict {ω | α 0 ω = n}), P ω) :
    ∀ᵐ ω ∂μ, P ω := by
  rw [ae_iff, show {ω | ¬ P ω} = ⋃ n : ι → ℕ, ({ω | α 0 ω = n} ∩ {ω | ¬ P ω}) by
    ext ω; simp [Set.mem_iUnion]]
  refine measure_iUnion_null fun n ↦ ?_
  by_cases hn : μ {ω | α 0 ω = n} = 0
  · exact measure_mono_null Set.inter_subset_left hn
  · have hAE := ae_iff.mp (hP n hn)
    simp only [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero] at hAE
    rcases hAE with htop | hnull
    · exact (measure_ne_top μ _ htop).elim
    · rwa [Measure.restrict_apply' (ℱ.le 0 _ (measurableSet_eq_const_of_measurable hadapt0 n)),
        Set.inter_comm] at hnull

/-- Almost-sure convergence of `substMartingale α r ρ` to `substLimit α r ρ` for an arbitrary
stochastic substitution process (without any moment assumption on `α 0`). -/
theorem ae_tendsto_substLimit {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : (offspringMeanMatrix p offspring) *ᵥ r = ρ • r) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ substMartingale α r ρ t ω) atTop (𝓝 (substLimit α r ρ ω)) := by
  refine ae_of_forall_init_eq (hproc.adapted 0) fun n hn ↦ ?_
  let A : Set Ω := {ω | α 0 ω = n}
  let μn : Measure Ω := (μ A)⁻¹ • μ.restrict A
  have hAm0 : MeasurableSet[ℱ 0] A := measurableSet_eq_const_of_measurable (hproc.adapted 0) n
  have hAm : MeasurableSet A := ℱ.le 0 A hAm0
  have : IsProbabilityMeasure μn := ⟨by
    simp only [μn, smul_apply, smul_eq_mul, Measure.restrict_apply .univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hn (measure_ne_top μ A)⟩
  have hL2_n : MemLp (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) 2 μn := by
    refine (memLp_const (∑ i, (n i : ℝ))).ae_eq ?_
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (t := Aᶜ)
      (fun ω hω hA ↦ hω (by simp only [A, Set.mem_ofPred_eq] at hA; rw [hA]))
      (by simp [μn, Measure.restrict_apply' hAm])
  exact (ae_tendsto_substLimit_of_memLp (isStochasticSubstitutionProcess_cond hproc hAm0)
    hr hρ hM hL2_n).1

end KestenStigum

/-! ### 2. Positivity on non-extinguishing supercritical processes -/

section Positivity

/-- Joint path-law uniqueness: any stochastic substitution process starting a.s. at `n` has the
same joint trajectory law as `canonicalSubstProcess offspring n` under `canonicalSubstMeasure p`. -/
theorem map_process_eq_canonicalSubstProcess {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Finite (κ i)]
    [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {n : ι → ℕ} (hinit : ∀ᵐ ω ∂μ, α 0 ω = n) :
    μ.map (fun ω t ↦ α t ω) =
      (canonicalSubstMeasure p).map (fun ω t ↦ canonicalSubstProcess offspring n t ω) := by
  classical
  let β := canonicalSubstProcess offspring n
  let ν := canonicalSubstMeasure p
  let ℱc := canonicalSubstFiltration κ
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring n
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
        · split_ifs with ht1
          · exact h1 t ht1
          · exact h2 t (by omega)
        have h' := h t (ht.trans (le_max_right _ _))
        split_ifs at h' with ht1
        · exact h'.trans (hagree t (le_min ht1 ht))
        · exact h'
      · push Not at hagree
        rcases hagree with ⟨t, ht, hne⟩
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
      by_cases hv : v 0 = n
      · rw [hv]
        have h1 : μ {ω | α 0 ω = n} = 1 := by
          have hs : ({ω | α 0 ω = n} : Set Ω) =ᵐ[μ] Set.univ :=
            hinit.mono fun ω hω ↦ by simp [hω]
          rw [measure_congr hs, measure_univ]
        rw [h1]; simp [β, canonicalSubstProcess_zero]
      · have h1 : μ {ω | α 0 ω = v 0} = 0 :=
          measure_mono_null (fun ω (hω : α 0 ω = v 0) ↦ show ¬ α 0 ω = n from
            fun h0 ↦ hv (hω.symm.trans h0)) (ae_iff.mp hinit)
        have h2 : ν {ω | β 0 ω = v 0} = 0 := by
          have : {ω | β 0 ω = v 0} = ∅ := by
            ext ω; simp [β, canonicalSubstProcess_zero, Ne.symm hv]
          rw [this, measure_empty]
        rw [h1, h2]
    | succ T ih =>
      rw [Measure.map_apply hmα (hmcyl (T + 1)), Measure.map_apply hmβ (hmcyl (T + 1))]
      rw [Measure.map_apply hmα (hmcyl T), Measure.map_apply hmβ (hmcyl T)] at ih
      have hsplit {f : ℕ → Ω → (ι → ℕ)} :
          (fun ω t ↦ f t ω) ⁻¹' cyl (T + 1) v =
            ((fun ω t ↦ f t ω) ⁻¹' cyl T v) ∩ {ω | f T ω = v T} ∩
              {ω | f (T + 1) ω = v (T + 1)} := by
        ext ω; simp only [cyl, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨⟨fun t ht ↦ h t (by omega), h T (by omega)⟩, h (T + 1) le_rfl⟩,
          fun ⟨⟨hT, _⟩, hS⟩ t ht ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le ht)) with hlt | rfl
        · exact hT t (Nat.lt_succ_iff.mp hlt)
        · exact hS
      have hsplitβ : (fun ω t ↦ β t ω) ⁻¹' cyl (T + 1) v =
          ((fun ω t ↦ β t ω) ⁻¹' cyl T v) ∩ {ω | β T ω = v T} ∩
            {ω | β (T + 1) ω = v (T + 1)} := by
        ext ω; simp only [cyl, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ⟨⟨fun t ht ↦ h t (by omega), h T (by omega)⟩, h (T + 1) le_rfl⟩,
          fun ⟨⟨hT, _⟩, hS⟩ t ht ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le ht)) with hlt | rfl
        · exact hT t (Nat.lt_succ_iff.mp hlt)
        · exact hS
      have hsubα : ((fun ω t ↦ α t ω) ⁻¹' cyl T v) ∩ {ω | α T ω = v T} =
          (fun ω t ↦ α t ω) ⁻¹' cyl T v := Set.inter_eq_left.mpr fun ω h ↦ h T le_rfl
      have hsubβ : ((fun ω t ↦ β t ω) ⁻¹' cyl T v) ∩ {ω | β T ω = v T} =
          (fun ω t ↦ β t ω) ⁻¹' cyl T v := Set.inter_eq_left.mpr fun ω h ↦ h T le_rfl
      rw [hsplit (f := α), hproc.branch_law T _ (hℱα T) (v T) (v (T + 1)), hsubα, ih,
        hsplitβ, hcan.branch_law T _ (hℱβ T) (v T) (v (T + 1)), hsubβ]
  refine MeasureTheory.ext_of_generate_finite 𝒞 hgen hpi ?_ (by simp)
  rintro S (rfl | ⟨T, v, rfl⟩)
  · simp
  · exact hcyl_eq T v

/-- Law invariance of `substLimit`: when `α 0 = n` a.s., the law of `substLimit α r ρ` under `μ`
agrees with the law of `substLimit (canonicalSubstProcess offspring n) r ρ` under
`canonicalSubstMeasure p`. -/
theorem substLimit_comp_eq_canonical {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Finite (κ i)]
    [∀ i, MeasurableSpace (κ i)] [∀ i, MeasurableSingletonClass (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {n : ι → ℕ} (hinit : ∀ᵐ ω ∂μ, α 0 ω = n) (r : ι → ℝ) (ρ : ℝ) :
    μ.map (substLimit α r ρ) =
      (canonicalSubstMeasure p).map (substLimit (canonicalSubstProcess offspring n) r ρ) := by
  let β := canonicalSubstProcess offspring n
  let F : (ℕ → (ι → ℕ)) → ℝ := substLimit (fun t (x : ℕ → (ι → ℕ)) ↦ x t) r ρ
  have hmF : Measurable F := measurable_substLimit (fun t ↦ measurable_pi_apply t) r ρ
  have hmα : Measurable (fun ω t ↦ α t ω) :=
    Measurable.of_eval fun t ↦ (hproc.adapted t).mono (ℱ.le t) le_rfl
  have hmβ : Measurable (fun ω t ↦ β t ω) :=
    Measurable.of_eval fun t ↦
      ((isStochasticSubstitutionProcess_canonicalSubstProcess p offspring n).adapted t).mono
        ((canonicalSubstFiltration κ).le t) le_rfl
  change μ.map (F ∘ fun ω t ↦ α t ω) =
    (canonicalSubstMeasure p).map (F ∘ fun ω t ↦ β t ω)
  rw [← Measure.map_map hmF hmα, ← Measure.map_map hmF hmβ,
    map_process_eq_canonicalSubstProcess hproc hinit]

private lemma addConvPMF_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ μ₂ : PMF (ι → ℕ)) (y : ι → ℕ) :
    addConvPMF μ₁ μ₂ y =
      ∑ y₁ ∈ Fintype.piFinset (fun i ↦ Finset.range (y i + 1)), μ₁ y₁ * μ₂ (y - y₁) := by
  let S : Finset (ι → ℕ) := Fintype.piFinset (fun i ↦ Finset.range (y i + 1))
  rw [addConvPMF_def, PMF.bind_apply, tsum_eq_sum (s := S) fun x hx ↦ ?_]
  · refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
    have hle : y₁ ≤ y := fun i ↦ Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp hy₁ i))
    have hadd : y₁ + (y - y₁) = y := funext fun i ↦ Nat.add_sub_cancel' (hle i)
    rw [PMF.map_apply, tsum_eq_single (y - y₁) fun z hz ↦ ?_]
    · simp [hadd]
    · have : y ≠ y₁ + z := fun h ↦ hz (funext fun i ↦ by
        rw [Pi.sub_apply, congrFun h i, Pi.add_apply, Nat.add_sub_cancel_left])
      simp [this]
  · rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z ↦ ?_, mul_zero]
    have hnot : ¬ x ≤ y := fun hle ↦ hx (Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i)))
    have hne : y ≠ x + z := fun h ↦ hnot fun i ↦ by rw [h]; exact Nat.le_add_right _ _
    simp [hne]

/-- The independent sum `ω ↦ α₁ t ω.1 + α₂ t ω.2` on the product space `μ₁.prod μ₂` is a
stochastic substitution process with respect to the product filtration. -/
theorem sum_isStochasticSubstitutionProcess {Ω₁ Ω₂ ι : Type*} [Fintype ι]
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂} {κ : ι → Type*}
    {ℱ₁ : Filtration ℕ m₁} {ℱ₂ : Filtration ℕ m₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α₁ : ℕ → Ω₁ → (ι → ℕ)} {α₂ : ℕ → Ω₂ → (ι → ℕ)}
    (hproc₁ : IsStochasticSubstitutionProcess ℱ₁ μ₁ p offspring α₁)
    (hproc₂ : IsStochasticSubstitutionProcess ℱ₂ μ₂ p offspring α₂) :
    let ℱ : Filtration ℕ (m₁.prod m₂) :=
      ⟨fun t ↦ (ℱ₁ t).prod (ℱ₂ t),
        fun _ _ h ↦ MeasurableSpace.prod_mono (ℱ₁.mono h) (ℱ₂.mono h),
        fun t ↦ MeasurableSpace.prod_mono (ℱ₁.le t) (ℱ₂.le t)⟩
    IsStochasticSubstitutionProcess ℱ (μ₁.prod μ₂) p offspring
      (fun t ω ↦ α₁ t ω.1 + α₂ t ω.2) := by
  classical
  intro ℱ
  have hadapt : ∀ t, Measurable[ℱ t] (fun ω ↦ α₁ t ω.1 + α₂ t ω.2) := fun t ↦
    (@measurable_pi_iff (Ω₁ × Ω₂) ι _ (ℱ t) _ _).mpr fun i ↦ by
      have h1 : Measurable[ℱ t] (fun ω : Ω₁ × Ω₂ ↦ α₁ t ω.1 i) :=
        (measurable_pi_apply i).comp ((hproc₁.adapted t).comp measurable_fst)
      have h2 : Measurable[ℱ t] (fun ω : Ω₁ × Ω₂ ↦ α₂ t ω.2 i) :=
        (measurable_pi_apply i).comp ((hproc₂.adapted t).comp measurable_snd)
      exact h1.add h2
  refine ⟨hadapt, fun t B hB n y ↦ ?_⟩
  let α : ℕ → Ω₁ × Ω₂ → (ι → ℕ) := fun s ω ↦ α₁ s ω.1 + α₂ s ω.2
  have hmα (s : ℕ) : Measurable (α s) := (hadapt s).mono (ℱ.le s) le_rfl
  have hm_n : MeasurableSet {ω | α t ω = n} := measurableSet_eq_const_of_measurable (hmα t) n
  have hm_y : MeasurableSet {ω | α (t + 1) ω = y} :=
    measurableSet_eq_const_of_measurable (hmα (t + 1)) y
  let 𝒞 : Set (Set (Ω₁ × Ω₂)) :=
    Set.image2 (· ×ˢ ·) {B₁ | MeasurableSet[ℱ₁ t] B₁} {B₂ | MeasurableSet[ℱ₂ t] B₂}
  have hgen : ℱ t = MeasurableSpace.generateFrom 𝒞 :=
    (@generateFrom_prod Ω₁ Ω₂ (ℱ₁ t) (ℱ₂ t)).symm
  have hpi : IsPiSystem 𝒞 := @isPiSystem_prod Ω₁ Ω₂ (ℱ₁ t) (ℱ₂ t)
  have h_eq_rect (B₁ : Set Ω₁) (hB₁ : MeasurableSet[ℱ₁ t] B₁)
      (B₂ : Set Ω₂) (hB₂ : MeasurableSet[ℱ₂ t] B₂) :
      (μ₁.prod μ₂) ((B₁ ×ˢ B₂) ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y}) =
        (μ₁.prod μ₂) ((B₁ ×ˢ B₂) ∩ {ω | α t ω = n}) * branchStepPMF p offspring n y := by
    let Sn : Finset (ι → ℕ) := Fintype.piFinset (fun i ↦ Finset.range (n i + 1))
    let Sy : Finset (ι → ℕ) := Fintype.piFinset (fun i ↦ Finset.range (y i + 1))
    have hdecomp (u : ι → ℕ) (Su : Finset (ι → ℕ))
        (hSu : ∀ u₁, u₁ ∈ Su ↔ u₁ ≤ u) (s : ℕ) :
        {ω : Ω₁ × Ω₂ | α s ω = u} =
          ⋃ u₁ ∈ Su, ({ω₁ | α₁ s ω₁ = u₁} ×ˢ {ω₂ | α₂ s ω₂ = u - u₁}) := by
      ext ⟨ω₁, ω₂⟩
      simp only [α, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
      constructor
      · intro h
        refine ⟨α₁ s ω₁, (hSu _).mpr fun i ↦ by rw [← h]; exact Nat.le_add_right _ _, rfl, ?_⟩
        ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; omega
      · rintro ⟨u₁, hu₁, hu_eq, h2⟩
        have hle := (hSu u₁).mp hu₁
        ext i; simp only [Pi.add_apply]; rw [congrFun hu_eq i, congrFun h2 i, Pi.sub_apply]
        exact Nat.add_sub_cancel' (hle i)
    have hSn (n₁ : ι → ℕ) : n₁ ∈ Sn ↔ n₁ ≤ n := by
      simp only [Sn, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]; rfl
    have hSy (y₁ : ι → ℕ) : y₁ ∈ Sy ↔ y₁ ≤ y := by
      simp only [Sy, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]; rfl
    have hn_eq : (B₁ ×ˢ B₂) ∩ {ω | α t ω = n} =
        ⋃ n₁ ∈ Sn, ((B₁ ∩ {ω₁ | α₁ t ω₁ = n₁}) ×ˢ (B₂ ∩ {ω₂ | α₂ t ω₂ = n - n₁})) := by
      rw [hdecomp n Sn hSn t]; ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      tauto
    have hny_eq : (B₁ ×ˢ B₂) ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y} =
        ⋃ p₁ ∈ Sn ×ˢ Sy,
          ((B₁ ∩ {ω₁ | α₁ t ω₁ = p₁.1} ∩ {ω₁ | α₁ (t + 1) ω₁ = p₁.2}) ×ˢ
            (B₂ ∩ {ω₂ | α₂ t ω₂ = n - p₁.1} ∩ {ω₂ | α₂ (t + 1) ω₂ = y - p₁.2})) := by
      rw [hn_eq, hdecomp y Sy hSy (t + 1)]; ext ⟨ω₁, ω₂⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_iUnion, Set.mem_ofPred_eq,
        Finset.mem_product, exists_prop]
      exact ⟨fun ⟨⟨n₁, hn₁, h1, h2⟩, ⟨y₁, hy₁, hy₁', hy₂'⟩⟩ ↦
          ⟨⟨n₁, y₁⟩, ⟨hn₁, hy₁⟩, ⟨h1, hy₁'⟩, ⟨h2, hy₂'⟩⟩,
        fun ⟨⟨n₁, y₁⟩, ⟨hn₁, hy₁⟩, ⟨h1, hy₁'⟩, ⟨h2, hy₂'⟩⟩ ↦
          ⟨⟨n₁, hn₁, h1, h2⟩, ⟨y₁, hy₁, hy₁', hy₂'⟩⟩⟩
    have hm1 (s : ℕ) (u : ι → ℕ) : MeasurableSet {ω₁ | α₁ s ω₁ = u} :=
      ℱ₁.le s _ (measurableSet_eq_const_of_measurable (hproc₁.adapted s) u)
    have hm2 (s : ℕ) (u : ι → ℕ) : MeasurableSet {ω₂ | α₂ s ω₂ = u} :=
      ℱ₂.le s _ (measurableSet_eq_const_of_measurable (hproc₂.adapted s) u)
    rw [hny_eq, hn_eq, measure_biUnion_finset (fun a _ b _ hab ↦ by
        dsimp [Function.onFun]; rw [Set.disjoint_left]
        rintro ⟨ω₁, ω₂⟩ ⟨⟨_, ha⟩, _⟩ ⟨⟨_, hb⟩, _⟩; exact hab (ha.symm.trans hb))
        (fun n₁ _ ↦ ((ℱ₁.le t B₁ hB₁).inter (hm1 t n₁)).prod
          ((ℱ₂.le t B₂ hB₂).inter (hm2 t (n - n₁)))),
      measure_biUnion_finset (fun ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ hab ↦ by
        dsimp [Function.onFun]; rw [Set.disjoint_left]
        rintro ⟨ω₁, ω₂⟩ ⟨⟨⟨_, ha₁⟩, ha₂⟩, _⟩ ⟨⟨⟨_, hb₁⟩, hb₂⟩, _⟩
        exact hab (Prod.ext (ha₁.symm.trans hb₁) (ha₂.symm.trans hb₂)))
        (fun p₁ _ ↦ (((ℱ₁.le t B₁ hB₁).inter (hm1 t p₁.1)).inter (hm1 (t + 1) p₁.2)).prod
          (((ℱ₂.le t B₂ hB₂).inter (hm2 t (n - p₁.1))).inter (hm2 (t + 1) (y - p₁.2))))]
    simp_rw [Measure.prod_prod, Finset.sum_product]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    have hadd := branchStepPMF_add p offspring n₁ (n - n₁)
    rw [show n₁ + (n - n₁) = n from funext fun i ↦ Nat.add_sub_cancel' ((hSn n₁).mp hn₁ i)] at hadd
    rw [hadd, addConvPMF_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [hproc₁.branch_law t B₁ hB₁ n₁ y₁, hproc₂.branch_law t B₂ hB₂ (n - n₁) (y - y₁)]; ring
  induction B, hB using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs => rcases hs with ⟨B₁, hB₁, B₂, hB₂, rfl⟩; exact h_eq_rect B₁ hB₁ B₂ hB₂
  | compl s hs ih =>
    have hms : MeasurableSet s := ℱ.le t s hs
    have hsplit (E : Set (Ω₁ × Ω₂)) (hE : MeasurableSet E) :
        (μ₁.prod μ₂) (sᶜ ∩ E) + (μ₁.prod μ₂) (s ∩ E) = (μ₁.prod μ₂) E := by
      rw [← measure_union (Set.disjoint_left.mpr fun ω h1 h2 ↦ by
          simp only [Set.mem_inter_iff, Set.mem_compl_iff] at h1 h2; exact h1.1 h2.1)
          (hms.inter hE),
        (show (sᶜ ∩ E) ∪ (s ∩ E) = E by
          ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto)]
    have hU := h_eq_rect Set.univ (@MeasurableSet.univ Ω₁ (ℱ₁ t)) Set.univ
      (@MeasurableSet.univ Ω₂ (ℱ₂ t))
    rw [Set.univ_prod_univ, Set.univ_inter] at hU
    have h1 := hsplit ({ω | α t ω = n} ∩ {ω | α (t + 1) ω = y}) (hm_n.inter hm_y)
    have h2 := hsplit {ω | α t ω = n} hm_n
    simp_rw [← Set.inter_assoc] at h1
    rw [hU, ← h2, add_mul, ih] at h1
    exact (ENNReal.add_left_inj
      (ENNReal.mul_ne_top (measure_ne_top _ _) (PMF.apply_ne_top _ _))).mp h1
  | iUnion f hdisj hf ih =>
    have hL : (⋃ i, f i) ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y} =
        ⋃ i, (f i ∩ {ω | α t ω = n} ∩ {ω | α (t + 1) ω = y}) := by ext ω; simp
    have hR : (⋃ i, f i) ∩ {ω | α t ω = n} = ⋃ i, (f i ∩ {ω | α t ω = n}) := by ext ω; simp
    rw [hL, hR, measure_iUnion (fun a b hab ↦ (hdisj hab).mono
        (Set.inter_subset_left.trans Set.inter_subset_left)
        (Set.inter_subset_left.trans Set.inter_subset_left))
        (fun k ↦ ((ℱ.le t _ (hf k)).inter hm_n).inter hm_y),
      measure_iUnion (fun a b hab ↦ (hdisj hab).mono Set.inter_subset_left Set.inter_subset_left)
        (fun k ↦ (ℱ.le t _ (hf k)).inter hm_n), ← ENNReal.tsum_mul_right]
    exact tsum_congr ih

private lemma canonical_extinction_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : offspringMeanMatrix p offspring *ᵥ r = ρ • r) (m₁ m₂ : ι → ℕ) :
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
  have hcan₁ := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring m₁
  have hcan₂ := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring m₂
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring (m₁ + m₂)
  have hsum := sum_isStochasticSubstitutionProcess hcan₁ hcan₂
  let α := fun t (ω : CanonicalSubstSample ι κ × CanonicalSubstSample ι κ) ↦ β₁ t ω.1 + β₂ t ω.2
  have hinit : ∀ᵐ ω ∂(ν.prod ν), α 0 ω = m₁ + m₂ :=
    Filter.Eventually.of_forall fun ω ↦ by simp [α, β₁, β₂, canonicalSubstProcess_zero]
  have hmap := substLimit_comp_eq_canonical hsum hinit r ρ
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
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae
      (ae_tendsto_substLimit hcan₁ hr hρ hM)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae
      (ae_tendsto_substLimit hcan₂ hr hρ hM)
    filter_upwards [h1, h2] with ω hω₁ hω₂
    have hadd_t (t : ℕ) :
        substMartingale α r ρ t ω =
          substMartingale β₁ r ρ t ω.1 + substMartingale β₂ r ρ t ω.2 := by
      simp [substMartingale, α, add_mul, Finset.sum_add_distrib, add_div]
    exact substLimit_eq_of_tendsto (by simpa only [hadd_t] using hω₁.add hω₂)
  have hset_eq : (substLimit α r ρ ⁻¹' {0}) =ᵐ[ν.prod ν]
      ({ω₁ | substLimit β₁ r ρ ω₁ = 0} ×ˢ {ω₂ | substLimit β₂ r ρ ω₂ = 0}) := by
    filter_upwards [hae_sum] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_ofPred_eq, hω]
    have hnn₁ := substLimit_nonneg β₁ (fun i ↦ (hr i).le) (zero_lt_one.trans hρ).le ω.1
    have hnn₂ := substLimit_nonneg β₂ (fun i ↦ (hr i).le) (zero_lt_one.trans hρ).le ω.2
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
  rw [show {ω | substLimit (canonicalSubstProcess offspring (m₁ + m₂)) r ρ ω = 0} =
      substLimit β r ρ ⁻¹' {0} from rfl, ← hLHS, measure_congr hset_eq, Measure.prod_prod]

private lemma canonical_extinction_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : offspringMeanMatrix p offspring *ᵥ r = ρ • r) (n : ι → ℕ) :
    (canonicalSubstMeasure p)
        {ω | substLimit (canonicalSubstProcess offspring n) r ρ ω = 0} =
      ∏ i : ι, ((canonicalSubstMeasure p)
        {ω | substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω = 0}) ^ (n i) := by
  let q (m : ι → ℕ) : ℝ≥0∞ :=
    (canonicalSubstMeasure p) {ω | substLimit (canonicalSubstProcess offspring m) r ρ ω = 0}
  change q n = ∏ i, q (Pi.single i 1) ^ (n i)
  have hq0 : q 0 = 1 := by
    have h0 (t : ℕ) (ω : CanonicalSubstSample ι κ) : canonicalSubstProcess offspring 0 t ω = 0 := by
      induction t with | zero => simp | succ t ih => ext j; simp [ih]
    have hlim (ω : CanonicalSubstSample ι κ) :
        substLimit (canonicalSubstProcess offspring 0) r ρ ω = 0 :=
      substLimit_eq_of_tendsto (by simp [substMartingale, h0])
    simp [q, hlim]
  have hqadd (m₁ m₂ : ι → ℕ) : q (m₁ + m₂) = q m₁ * q m₂ :=
    canonical_extinction_mul p offspring hr hρ hM m₁ m₂
  have hq_nsmul (k : ℕ) (m : ι → ℕ) : q (k • m) = q m ^ k := by
    induction k with
    | zero => simp [hq0]
    | succ k ih => rw [add_nsmul, one_nsmul, hqadd, ih, pow_succ]
  have hfold (s : Finset ι) :
      q (∑ i ∈ s, n i • Pi.single i 1) = ∏ i ∈ s, q (Pi.single i 1) ^ (n i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [hq0]
    | insert a s ha ih => rw [Finset.sum_insert ha, hqadd, hq_nsmul, ih, Finset.prod_insert ha]
  have hdecomp : n = ∑ i : ι, n i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
  have hf := hfold Finset.univ
  rwa [← hdecomp] at hf

private lemma canonical_extinction_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, MeasurableSpace (κ i)]
    [∀ i, MeasurableSingletonClass (κ i)] (p : ∀ i, PMF (κ i))
    (offspring : ∀ i, κ i → (ι → ℕ)) {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : offspringMeanMatrix p offspring *ᵥ r = ρ • r) (i : ι) :
    (canonicalSubstMeasure p).real
      {ω | substLimit (canonicalSubstProcess offspring (Pi.single i 1)) r ρ ω = 0} < 1 := by
  let ν := canonicalSubstMeasure p
  let β := canonicalSubstProcess offspring (Pi.single i 1)
  have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring (Pi.single i 1)
  have hL2 : MemLp (fun ω ↦ ∑ j, (β 0 ω j : ℝ)) 2 ν := by
    simpa [β, canonicalSubstProcess_zero, Pi.single_apply] using (memLp_const (1 : ℝ) : MemLp _ 2 ν)
  have hint : ∫ ω, substLimit β r ρ ω ∂ν = r i := by
    rw [integral_substLimit_eq hcan hr hρ hM hL2]
    simp [substMartingale_zero, canonicalSubstProcess_zero, Pi.single_apply]
  by_contra hge; push Not at hge
  have heq1 : ν {ω | substLimit β r ρ ω = 0} = 1 := by
    have hreal1 : ν.real {ω | substLimit β r ρ ω = 0} = 1 := le_antisymm measureReal_le_one hge
    have heq_of := congrArg ENNReal.ofReal hreal1
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)] using heq_of
  have hae0 : ∀ᵐ ω ∂ν, substLimit β r ρ ω = 0 := by
    rw [ae_iff]
    have hm : MeasurableSet {ω | substLimit β r ρ ω = 0} :=
      (measurable_substLimit (fun t ↦ (hcan.adapted t).mono
        ((canonicalSubstFiltration κ).le t) le_rfl) r ρ) (measurableSet_singleton 0)
    change ν ({ω | substLimit β r ρ ω = 0}ᶜ) = 0
    rw [measure_compl hm (measure_ne_top ν _), heq1, measure_univ, tsub_self]
  have hzero : ∫ ω, substLimit β r ρ ω ∂ν = 0 := by rw [integral_congr_ae hae0]; simp
  linarith [hr i]

/-- Collapse a `PMF`-weighted `tsum` over `α` to a finite sum over any `Finset` containing the
support of `μ`. -/
theorem tsum_pmf_mul_eq_sum {α : Type*} (μ : PMF α) (S : Finset α)
    (hS : μ.support ⊆ S) (f : α → ℝ) :
    ∑' y : α, (μ y).toReal * f y = ∑ y ∈ S, (μ y).toReal * f y :=
  tsum_eq_sum fun y hy ↦ by
    have hz : μ y = 0 := by by_contra hne; exact hy (hS ((PMF.mem_support_iff _ _).mpr hne))
    simp [hz]

/-- Almost-sure positivity of `substLimit α r ρ` on the positive-start event `{∃ i, 0 < α 0 ω i}`
for any non-extinguishing supercritical stochastic substitution process. -/
theorem ae_substLimit_pos {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 1 < ρ)
    (hM : offspringMeanMatrix p offspring *ᵥ r = ρ • r)
    (hnoext : ∀ i (k : κ i), p i k ≠ 0 → ∃ j, 0 < offspring i k j) :
    ∀ᵐ ω ∂μ, (∃ i, 0 < α 0 ω i) → 0 < substLimit α r ρ ω := by
  classical
  let _ : ∀ i, MeasurableSpace (κ i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (κ i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let ν := canonicalSubstMeasure p
  let q (m : ι → ℕ) : ℝ :=
    ν.real {ω | substLimit (canonicalSubstProcess offspring m) r ρ ω = 0}
  have hq_nn (m : ι → ℕ) : 0 ≤ q m := ENNReal.toReal_nonneg
  have hq_le_one (m : ι → ℕ) : q m ≤ 1 := measureReal_le_one
  have hq_prod (m : ι → ℕ) : q m = ∏ i : ι, q (Pi.single i 1) ^ (m i) := by
    have h := congrArg ENNReal.toReal (canonical_extinction_eq_prod p offspring hr hρ hM m)
    dsimp only [q, ν, Measure.real]; rw [h]; simp [ENNReal.toReal_prod, ENNReal.toReal_pow]
  have hq_step (i₀ : ι) (t : ℕ) :
      q (Pi.single i₀ 1) =
        ∫ ω, q (canonicalSubstProcess offspring (Pi.single i₀ 1) t ω) ∂ν := by
    let β := canonicalSubstProcess offspring (Pi.single i₀ 1)
    have hcan := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring (Pi.single i₀ 1)
    induction t with
    | zero => simp [canonicalSubstProcess_zero]
    | succ t ih =>
      rw [ih]
      have hbd (s : ℕ) : Integrable (fun ω ↦ q (β s ω)) ν :=
        Integrable.of_bound ((measurable_of_countable q).comp
          ((hcan.adapted s).mono ((canonicalSubstFiltration κ).le s)
            le_rfl)).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (hq_nn _)]; exact hq_le_one _)
      have hg_int : Integrable (fun ω ↦
          ∑' y : ι → ℕ, (branchStepPMF p offspring (β t ω) y).toReal * q y) ν := by
        refine Integrable.of_bound ((measurable_of_countable fun m : ι → ℕ ↦
            ∑' y : ι → ℕ, (branchStepPMF p offspring m y).toReal * q y).comp
            ((hcan.adapted t).mono ((canonicalSubstFiltration κ).le t) le_rfl)).aestronglyMeasurable
          1 (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hq_nn y))]
        let S := (finite_support_branchStepPMF p offspring (β t ω)).toFinset
        rw [tsum_pmf_mul_eq_sum _ S (by simp [S]) q]
        calc ∑ y ∈ S, (branchStepPMF p offspring (β t ω) y).toReal * q y
            ≤ ∑ y ∈ S, (branchStepPMF p offspring (β t ω) y).toReal * 1 :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hq_le_one y)
                ENNReal.toReal_nonneg
          _ = 1 := by
              rw [← tsum_pmf_mul_eq_sum _ S (by simp [S]) (fun _ ↦ (1 : ℝ))]
              simp [← ENNReal.tsum_toReal_eq (fun y ↦ PMF.apply_ne_top _ y)]
      have hcomp := setIntegral_comp_succ_eq hcan
        (@MeasurableSet.univ _ (canonicalSubstFiltration κ t)) q (hbd (t + 1)) hg_int
      simp only [Measure.restrict_univ] at hcomp; rw [hcomp]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only; symm
      let m := β t ω
      let βm := canonicalSubstProcess offspring m
      let hcanm := isStochasticSubstitutionProcess_canonicalSubstProcess p offspring m
      let S := (finite_support_branchStepPMF p offspring m).toFinset
      rw [tsum_pmf_mul_eq_sum (branchStepPMF p offspring m) S (by simp [S]) q]
      have hsum_y : ν {ω' | substLimit βm r ρ ω' = 0} =
          ∑ y ∈ S, ν ({ω' | βm 1 ω' = y} ∩ {ω' | substLimit βm r ρ ω' = 0}) := by
        have hae_supp : ∀ᵐ ω' ∂ν, βm 1 ω' ∈ (branchStepPMF p offspring m).support := by
          filter_upwards [ae_mem_support_branchStepPMF hcanm 0] with ω' hω'
          simpa [βm, canonicalSubstProcess_zero] using hω'
        have hU : {ω' | substLimit βm r ρ ω' = 0} =ᵐ[ν]
            ⋃ y ∈ S, ({ω' | βm 1 ω' = y} ∩ {ω' | substLimit βm r ρ ω' = 0}) := by
          filter_upwards [hae_supp] with ω' hω'
          exact ⟨fun h ↦ Set.mem_iUnion₂.mpr ⟨βm 1 ω',
            (Set.Finite.mem_toFinset _).mpr hω', rfl, h⟩,
            fun h ↦ by rcases Set.mem_iUnion₂.mp h with ⟨_, _, _, h0⟩; exact h0⟩
        rw [measure_congr hU, measure_biUnion_finset]
        · intro y₁ _ y₂ _ hne; dsimp [Function.onFun]; rw [Set.disjoint_left]
          rintro ω' ⟨h1, _⟩ ⟨h2, _⟩; exact hne (h1.symm.trans h2)
        · intro y _
          exact (measurableSet_eq_const_of_measurable ((hcanm.adapted 1).mono
            ((canonicalSubstFiltration κ).le 1) le_rfl) y).inter
            ((measurable_substLimit (fun s ↦ (hcanm.adapted s).mono
              ((canonicalSubstFiltration κ).le s) le_rfl) r ρ) (measurableSet_singleton 0))
      have hterm (y : ι → ℕ) :
          ν.real ({ω' | βm 1 ω' = y} ∩ {ω' | substLimit βm r ρ ω' = 0}) =
            (branchStepPMF p offspring m y).toReal * q y := by
        by_cases hy0 : branchStepPMF p offspring m y = 0
        · have hb : ν {ω' | βm 1 ω' = y} = 0 := by
            simpa [βm, canonicalSubstProcess_zero, hy0] using
              hcanm.branch_law 0 Set.univ .univ m y
          simp [Measure.real, measure_mono_null Set.inter_subset_left hb, hy0]
        · have hb : ν {ω' | βm 1 ω' = y} = branchStepPMF p offspring m y := by
            simpa [βm, canonicalSubstProcess_zero] using hcanm.branch_law 0 Set.univ .univ m y
          let A : Set (CanonicalSubstSample ι κ) := {ω' | βm 1 ω' = y}
          have hAm1 : MeasurableSet[(canonicalSubstFiltration κ) 1] A :=
            measurableSet_eq_const_of_measurable (hcanm.adapted 1) y
          have hshift_cond :=
            isStochasticSubstitutionProcess_cond (isStochasticSubstitutionProcess_shift hcanm) hAm1
          let νy := (ν A)⁻¹ • ν.restrict A
          have : IsProbabilityMeasure νy := ⟨by
            simp only [νy, smul_apply, smul_eq_mul, Measure.restrict_apply .univ, Set.univ_inter]
            exact ENNReal.inv_mul_cancel (by rwa [hb]) (measure_ne_top ν A)⟩
          have hinit_y : ∀ᵐ ω' ∂νy, βm (0 + 1) ω' = y := by
            rw [ae_iff]
            have hsub : {a | ¬βm 1 a = y} ∩ A = ∅ := by ext ω'; simp [A]
            simp [νy, Measure.restrict_apply' ((canonicalSubstFiltration κ).le 1 A hAm1), hsub]
          have hmap_y := substLimit_comp_eq_canonical hshift_cond hinit_y r ρ
          have hm_eq := congrArg (fun m0 : Measure ℝ ↦ m0.real {0}) hmap_y
          have hmβ_y : Measurable (substLimit (canonicalSubstProcess offspring y) r ρ) :=
            measurable_substLimit (fun s ↦ ((isStochasticSubstitutionProcess_canonicalSubstProcess
              p offspring y).adapted s).mono ((canonicalSubstFiltration κ).le s) le_rfl) r ρ
          have hmβ_s : Measurable (substLimit (fun s ↦ βm (s + 1)) r ρ) :=
            measurable_substLimit (fun s ↦ (hcanm.adapted (s + 1)).mono
              ((canonicalSubstFiltration κ).le (s + 1)) le_rfl) r ρ
          rw [Measure.real, Measure.real, Measure.map_apply hmβ_s (measurableSet_singleton 0),
            Measure.map_apply hmβ_y (measurableSet_singleton 0)] at hm_eq
          have hset_shift : substLimit (fun s ↦ βm (s + 1)) r ρ ⁻¹' {0} =
              {ω' | substLimit βm r ρ ω' = 0} := by
            ext ω'; simp [substLimit_shift βm r (zero_lt_one.trans hρ).ne',
              (zero_lt_one.trans hρ).ne']
          rw [hset_shift] at hm_eq
          simp only [smul_apply, smul_eq_mul,
            Measure.restrict_apply' ((canonicalSubstFiltration κ).le 1 A hAm1),
            ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm _ A] at hm_eq
          have hne0 : (ν A).toReal ≠ 0 :=
            ENNReal.toReal_ne_zero.mpr ⟨by rwa [hb], measure_ne_top ν A⟩
          have hmul := congrArg ((ν A).toReal * ·) hm_eq
          rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul, hb] at hmul
          simpa only [Measure.real, A, q, ν, Set.preimage, Set.mem_singleton_iff] using hmul
      have hreal := congrArg ENNReal.toReal hsum_y
      rw [ENNReal.toReal_sum (fun y _ ↦ measure_ne_top ν _)] at hreal
      exact (hreal.trans (Finset.sum_congr rfl fun y _ ↦ hterm y)).symm
  have hnoext_step (m : ι → ℕ) (hm : ∃ j, 0 < m j) (y : ι → ℕ)
      (hy : y ∈ (branchStepPMF p offspring m).support) : ∃ j, 0 < y j := by
    by_contra h0; push Not at h0
    have hy0 : y = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (h0 j)
    subst hy0
    have hprob := tsum_branchStepPMF_prod_pow p offspring m (fun _ ↦ (0 : ℝ))
    have hLHS_pos : 0 < (branchStepPMF p offspring m 0).toReal :=
      ENNReal.toReal_pos ((branchStepPMF p offspring m).mem_support_iff 0 |>.mp hy)
        (PMF.apply_ne_top _ 0)
    have htsum_eq : ∑' z : ι → ℕ, (branchStepPMF p offspring m z).toReal * ∏ j, (0 : ℝ) ^ (z j) =
        (branchStepPMF p offspring m 0).toReal := by
      rw [tsum_eq_single 0]
      · simp
      · intro z hz
        obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by by_contra hall; push Not at hall; exact hz (funext hall)
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj (M₀ := ℝ)), mul_zero]
    rcases hm with ⟨i₀, hi₀⟩
    have hsum_i₀ : ∑ k : κ i₀, (p i₀ k).toReal * ∏ j, (0 : ℝ) ^ (offspring i₀ k j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hpk : p i₀ k = 0
        · simp [hpk]
        · obtain ⟨j, hj⟩ := hnoext i₀ k hpk
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj.ne' (M₀ := ℝ)), mul_zero]
    rw [htsum_eq, Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [hsum_i₀, zero_pow hi₀.ne'])] at hprob
    linarith
  have hq_all_zero : ∀ i : ι, q (Pi.single i 1) = 0 := by
    let qmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ q (Pi.single i 1)
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ q (Pi.single i 1))
    have hqmax_lt_one : qmax < 1 := by
      change Finset.univ.sup' _ _ < 1; rw [hi₀]
      exact canonical_extinction_lt_one p offspring hr hρ hM i₀
    have hqmax_nn : 0 ≤ qmax := by
      change 0 ≤ Finset.univ.sup' _ _; rw [hi₀]; exact hq_nn _
    have hqmax_eq0 : qmax = 0 := by
      by_contra hpos
      have hqmax_pos : 0 < qmax := lt_of_le_of_ne hqmax_nn (Ne.symm hpos)
      let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
      have hrmax_pos : 0 < rmax := (hr i₀).trans_le (Finset.le_sup' r (Finset.mem_univ i₀))
      obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (rmax / r i₀) hρ
      let β := canonicalSubstProcess offspring (Pi.single i₀ 1)
      have hcan :=
        isStochasticSubstitutionProcess_canonicalSubstProcess p offspring (Pi.single i₀ 1)
      have hL2 : MemLp (fun ω ↦ ∑ j, (β 0 ω j : ℝ)) 2 ν := by
        simpa [β, canonicalSubstProcess_zero, Pi.single_apply] using
          (memLp_const (1 : ℝ) : MemLp _ 2 ν)
      have hsum_pos : ∀ᵐ ω ∂ν, 1 ≤ ∑ j, (β t ω j : ℝ) := by
        have hae_pos : ∀ s, ∀ᵐ ω ∂ν, ∃ j, 0 < β s ω j := fun s ↦ by
          induction s with
          | zero => exact .of_forall fun _ ↦ ⟨i₀, by simp [β, canonicalSubstProcess_zero]⟩
          | succ s ih =>
            filter_upwards [ih, ae_mem_support_branchStepPMF hcan s] with ω hω hsupp
            exact hnoext_step (β s ω) hω (β (s + 1) ω) hsupp
        filter_upwards [hae_pos t] with ω ⟨j, hj⟩
        exact (by exact_mod_cast hj : (1 : ℝ) ≤ (β t ω j : ℝ)).trans
          (Finset.single_le_sum (fun l _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j))
      have h0_int : Integrable (fun ω ↦ ∑ j, (β 0 ω j : ℝ)) ν := hL2.integrable one_le_two
      have hint_sum := integrable_sum_of_integrable_zero hcan h0_int t
      have hE_gt_one : 1 < ∫ ω, ∑ j, (β t ω j : ℝ) ∂ν := by
        have hdot_le (ω : CanonicalSubstSample ι κ) :
            ∑ j, (β t ω j : ℝ) * r j ≤ rmax * ∑ j, (β t ω j : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' r (Finset.mem_univ j)) (Nat.cast_nonneg _) |>.trans_eq (mul_comm _ _)
        have hint_eq := integral_substMartingale_eq hcan (zero_lt_one.trans hρ) hM h0_int t
        simp only [substMartingale, div_eq_inv_mul, integral_const_mul, pow_zero, inv_one, one_mul,
          canonicalSubstProcess_zero, Pi.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one] at hint_eq
        have hdot_eq : ∫ ω, ∑ j, (β t ω j : ℝ) * r j ∂ν = ρ ^ t * r i₀ := by
          have := congrArg (ρ ^ t * ·) hint_eq
          rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero t (zero_lt_one.trans hρ).ne'),
            one_mul] at this
        have hle_int := integral_mono (integrable_dotProduct_of_integrable_sum hcan.adapted
          hint_sum r) (hint_sum.const_mul rmax) hdot_le
        rw [integral_const_mul, hdot_eq] at hle_int
        have hlt_rmax : rmax < ρ ^ t * r i₀ := (div_lt_iff₀ (hr i₀)).mp ht
        nlinarith [hrmax_pos]
      have hge2_pos : 0 < ν {ω | 2 ≤ ∑ j, β t ω j} := by
        by_contra h0
        have hnull : ν {ω | 2 ≤ ∑ j, β t ω j} = 0 := le_antisymm (le_of_not_gt h0) bot_le
        have hle1_ae : ∀ᵐ ω ∂ν, ∑ j, (β t ω j : ℝ) ≤ 1 := by
          rw [ae_iff]
          refine measure_mono_null (fun ω hω ↦ ?_) hnull
          simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
          exact_mod_cast (by simpa using hω : (1 : ℝ) < ((∑ j, β t ω j : ℕ) : ℝ))
        have hle1 := integral_mono_ae hint_sum (integrable_const (1 : ℝ)) hle1_ae
        simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
          one_mul] at hle1
        linarith
      have hq_le_pow (ω : CanonicalSubstSample ι κ) : q (β t ω) ≤ qmax ^ (∑ j, β t ω j) := by
        rw [hq_prod, ← Finset.prod_pow_eq_pow_sum]
        gcongr with j _
        exact Finset.le_sup' (fun i ↦ q (Pi.single i 1)) (Finset.mem_univ j)
      let B₂ : Set (CanonicalSubstSample ι κ) := {ω | 2 ≤ ∑ j, β t ω j}
      have hmB₂ : MeasurableSet B₂ :=
        ((measurable_of_countable fun v : ι → ℕ ↦ ∑ j, v j).comp
          ((hcan.adapted t).mono ((canonicalSubstFiltration κ).le t) le_rfl)) measurableSet_Ici
      have hbd_q : Integrable (fun ω ↦ q (β t ω)) ν :=
        Integrable.of_bound ((measurable_of_countable q).comp
          ((hcan.adapted t).mono ((canonicalSubstFiltration κ).le t)
            le_rfl)).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (hq_nn _)]; exact hq_le_one _)
      have hgap : 0 < (qmax - qmax ^ 2) * ν.real B₂ :=
        mul_pos (by nlinarith) (ENNReal.toReal_pos hge2_pos.ne' (measure_ne_top ν B₂))
      have hbound_ae : ∀ᵐ ω ∂ν,
          q (β t ω) ≤ qmax - (qmax - qmax ^ 2) * B₂.indicator (fun _ ↦ (1 : ℝ)) ω := by
        filter_upwards [hsum_pos] with ω hω
        have hsum_ge1 : 1 ≤ ∑ j, β t ω j :=
          by exact_mod_cast (by simpa using hω : (1 : ℝ) ≤ ((∑ j, β t ω j : ℕ) : ℝ))
        by_cases hB : ω ∈ B₂
        · simp only [B₂, Set.mem_ofPred_eq] at hB
          rw [Set.indicator_of_mem hB, mul_one, sub_sub_cancel]
          exact (hq_le_pow ω).trans (pow_le_pow_of_le_one hqmax_nn hqmax_lt_one.le hB)
        · rw [Set.indicator_of_notMem hB, mul_zero, sub_zero]
          exact (hq_le_pow ω).trans
            ((pow_le_pow_of_le_one hqmax_nn hqmax_lt_one.le hsum_ge1).trans_eq (pow_one _))
      have hint_le := integral_mono_ae hbd_q ((integrable_const qmax).sub
        (((integrable_const (1 : ℝ)).indicator hmB₂).const_mul (qmax - qmax ^ 2))) hbound_ae
      simp only [Pi.sub_apply] at hint_le
      rw [integral_sub (integrable_const qmax)
          (((integrable_const (1 : ℝ)).indicator hmB₂).const_mul (qmax - qmax ^ 2)),
        integral_const_mul, integral_indicator hmB₂, setIntegral_const, smul_eq_mul, mul_one,
        integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        ← hq_step i₀ t, ← hi₀] at hint_le
      linarith
    intro i
    exact le_antisymm (hqmax_eq0 ▸ Finset.le_sup' (fun j ↦ q (Pi.single j 1)) (Finset.mem_univ i))
      (hq_nn _)
  refine ae_of_forall_init_eq (hproc.adapted 0) fun n hn ↦ ?_
  let A : Set Ω := {ω | α 0 ω = n}
  let μn : Measure Ω := (μ A)⁻¹ • μ.restrict A
  have hAm0 : MeasurableSet[ℱ 0] A := measurableSet_eq_const_of_measurable (hproc.adapted 0) n
  have hAm : MeasurableSet A := ℱ.le 0 A hAm0
  have : IsProbabilityMeasure μn := ⟨by
    simp only [μn, smul_apply, smul_eq_mul, Measure.restrict_apply .univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hn (measure_ne_top μ A)⟩
  have hinit : ∀ᵐ ω ∂μn, α 0 ω = n := by
    rw [ae_iff]
    have hsub : {a | ¬α 0 a = n} ∩ A = ∅ := by ext ω; simp [A]
    simp [μn, Measure.restrict_apply' hAm, hsub]
  by_cases hnpos : ∃ i, 0 < n i
  · have hmap := substLimit_comp_eq_canonical (isStochasticSubstitutionProcess_cond hproc hAm0)
      hinit r ρ
    have hm_n : Measurable (substLimit α r ρ) :=
      measurable_substLimit (fun t ↦ (hproc.adapted t).mono (ℱ.le t) le_rfl) r ρ
    have hm_c : Measurable (substLimit (canonicalSubstProcess offspring n) r ρ) :=
      measurable_substLimit (fun t ↦ ((isStochasticSubstitutionProcess_canonicalSubstProcess p
        offspring n).adapted t).mono ((canonicalSubstFiltration κ).le t) le_rfl) r ρ
    have h0eq := congrArg (fun m : Measure ℝ ↦ m {0}) hmap
    rw [Measure.map_apply hm_n (measurableSet_singleton 0),
      Measure.map_apply hm_c (measurableSet_singleton 0)] at h0eq
    rcases hnpos with ⟨i₀, hi₀⟩
    have hq_enn0 : ν {ω | substLimit (canonicalSubstProcess offspring n) r ρ ω = 0} = 0 := by
      rw [canonical_extinction_eq_prod p offspring hr hρ hM n]
      have hq_i₀ : ν {ω | substLimit (canonicalSubstProcess offspring (Pi.single i₀ 1)) r ρ ω = 0} =
          0 := by
        have hreal0 : q (Pi.single i₀ 1) = 0 := hq_all_zero i₀
        dsimp only [q, Measure.real] at hreal0
        rw [ENNReal.toReal_eq_zero_iff] at hreal0
        exact hreal0.resolve_right (measure_ne_top ν _)
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hq_i₀, zero_pow hi₀.ne'])
    have hμ0 : μn {ω | substLimit α r ρ ω = 0} = 0 :=
      h0eq.trans (by simpa only [Set.preimage, Set.mem_singleton_iff] using hq_enn0)
    filter_upwards [Filter.Eventually.of_forall fun ω ↦ substLimit_nonneg α (fun i ↦ (hr i).le)
        (zero_lt_one.trans hρ).le ω,
      (ae_iff.mpr (by simpa using hμ0) : ∀ᵐ ω ∂μn, substLimit α r ρ ω ≠ 0)] with ω hnn hne _
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  · filter_upwards [hinit] with ω hω hpos; exact (hnpos (by simpa [hω] using hpos)).elim

end Positivity

end ProbabilityTheory
