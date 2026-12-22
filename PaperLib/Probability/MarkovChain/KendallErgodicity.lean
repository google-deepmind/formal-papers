module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Ergodic.MarkovErgodic
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Probability.MarkovProcess.WeightedErgodicity
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# Kendall's Return-Time Geometric Ergodicity Theorem

This module develops exponential return-time and entry-time moment theory and proves Kendall's and
Douc–Moulines–Priouret–Soulier's geometric ergodicity theorem for discrete-time Markov kernels on
arbitrary measurable spaces without topological or countability assumptions:

1. **Exponential return-time and entry-time moments** (`ProbabilityTheory.returnExpMoment`,
   `ProbabilityTheory.entryExpMoment`): path-law expectations `E_x[β^{T_C^+}]` and `E_x[β^{H_C}]`
   in `ℝ≥0∞` expressed directly over Mathlib's `Function.hittingAfter ω C 1` and
   `Function.hittingAfter ω C 0` (evaluating to `⊤` on `{Function.hittingAfter = ⊤}`), mixture
   disintegration against arbitrary initial measures `ξ`, one-step Markov Bellman equations,
   almost-sure return finiteness from `< ⊤`, and uniform geometric bounds under bounded escape
   probabilities.
2. **Kendall's geometric ergodicity theorem** (Kendall; Douc–Moulines–Priouret–Soulier): if `κ`
   satisfies one-step small-set Doeblin minorization `IsSmallSetDoeblinMinorized κ C ε ν` on a
   measurable set `C` with `0 < ε` and `0 < ν C`, and for some `1 < β` and `0 ≤ M_C` the return
   moment satisfies `∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C` and
   `∀ x, returnExpMoment κ C β x < ⊤`, then `κ` admits a unique invariant probability measure `π`
   and uniform constants `δ > 1`, `ζ > 0` (independent of `ξ`) such that for every initial
   probability measure `ξ`,
   `∑' k, ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
     ENNReal.ofReal ζ * ∫⁻ x, returnExpMoment κ C β x ∂ξ`,
   together with real `Summable` and `tsum` corollaries when the integrated return moment is finite.
3. **Two-state positive and sharpness witnesses on `Bool`**: a nonconstant-moment positive witness
   via `resetMixtureKernel` on `Bool` with `C = {false}`, and a periodic sharpness witness via
   `swapBoolKernel` on `Bool` with `C = {false}` and `ν = Measure.dirac true` showing that the
   aperiodicity condition `0 < ν C` cannot be dropped even when all other hypotheses hold.

## Main declarations

* `ProbabilityTheory.returnExpMoment`, `ProbabilityTheory.entryExpMoment`,
  `ProbabilityTheory.lintegral_returnExpMoment_eq`,
  `ProbabilityTheory.lintegral_entryExpMoment_eq`,
  `ProbabilityTheory.entryExpMoment_eq_one_of_mem`,
  `ProbabilityTheory.entryExpMoment_eq_returnExpMoment_of_notMem`,
  `ProbabilityTheory.returnExpMoment_eq_mul_lintegral_entryExpMoment`,
  `ProbabilityTheory.entryExpMoment_eq_mul_lintegral_entryExpMoment_of_notMem`,
  `ProbabilityTheory.returnExpMoment_le_of_forall_compl_le`:
  exponential return and entry moments, disintegration, and one-step Markov Bellman identities.
* `ProbabilityTheory.existsUnique_invariant_of_returnExpMoment_smallSet`,
  `ProbabilityTheory.existsUnique_invariant_tsum_tvDist_le_of_returnExpMoment_smallSet`,
  `ProbabilityTheory.tsum_tvDist_le_of_returnExpMoment_smallSet`,
  `ProbabilityTheory.summable_and_tsum_tvDist_le_of_returnExpMoment_smallSet`,
  `ProbabilityTheory.existsUnique_invariant_summable_tvDist_of_returnExpMoment_smallSet`,
  `ProbabilityTheory.tvDist_bind_pow_le_of_returnExpMoment_smallSet`:
  Kendall's return-time geometric ergodicity theorem and real `Summable`/`tsum` corollaries.
* `ProbabilityTheory.exists_kendall_geometric_ergodic_bool`,
  `ProbabilityTheory.not_kendall_ergodic_swapBoolKernel_of_measure_zero`:
  nontrivial positive witness and `0 < ν C` sharpness witness on `Bool`.

## References

* Charly Andral, Randal Douc, Hugo Marival, Christian P. Robert, *The Importance Markov Chain*,
  arXiv:2207.08271 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Exponential Return-Time and Entry-Time Moments and Bellman Equations -/

section ExponentialMoments

variable {S : Type*} [MeasurableSpace S]

private lemma isStoppingTime_hittingAfter_coord {C : Set S} (hC : MeasurableSet C) (m : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S))
      (fun ω : ℕ → S ↦ Function.hittingAfter ω C m) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := m) hC

private lemma measurable_hittingAfter_coord {C : Set S} (hC : MeasurableSet C) (m : ℕ) :
    Measurable (fun ω : ℕ → S ↦ Function.hittingAfter ω C m) :=
  (isStoppingTime_hittingAfter_coord hC m).measurable'

private def expWeight (β : ℝ) (t : WithTop ℕ) : ℝ≥0∞ :=
  t.recTopCoe ⊤ (fun k ↦ (ENNReal.ofReal β) ^ k)

/-- **Exponential first-return-time moment** `E_x[β^{T_C^+}]` in `ℝ≥0∞` under
`markovChainLaw (Measure.dirac x) κ`, evaluating to `(ENNReal.ofReal β) ^ k` when
`Function.hittingAfter ω C 1 = (k : WithTop ℕ)` and to `⊤` when `Function.hittingAfter ω C 1 = ⊤`.
-/
def returnExpMoment (κ : Kernel S S) [IsMarkovKernel κ] (C : Set S) (β : ℝ) (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, (Function.hittingAfter ω C 1).recTopCoe ⊤ (fun k ↦ (ENNReal.ofReal β) ^ k)
    ∂markovChainLaw (Measure.dirac x) κ

/-- Definitional unfolding of `ProbabilityTheory.returnExpMoment`. -/
theorem returnExpMoment_def (κ : Kernel S S) [IsMarkovKernel κ] (C : Set S) (β : ℝ) (x : S) :
    returnExpMoment κ C β x =
      ∫⁻ ω, (Function.hittingAfter ω C 1).recTopCoe ⊤ (fun k ↦ (ENNReal.ofReal β) ^ k)
        ∂markovChainLaw (Measure.dirac x) κ := rfl

/-- **Exponential first-entry-time moment** `E_x[β^{H_C}]` in `ℝ≥0∞` under
`markovChainLaw (Measure.dirac x) κ`, evaluating to `(ENNReal.ofReal β) ^ k` when
`Function.hittingAfter ω C 0 = (k : WithTop ℕ)` and to `⊤` when `Function.hittingAfter ω C 0 = ⊤`.
-/
def entryExpMoment (κ : Kernel S S) [IsMarkovKernel κ] (C : Set S) (β : ℝ) (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, (Function.hittingAfter ω C 0).recTopCoe ⊤ (fun k ↦ (ENNReal.ofReal β) ^ k)
    ∂markovChainLaw (Measure.dirac x) κ

/-- Definitional unfolding of `ProbabilityTheory.entryExpMoment`. -/
theorem entryExpMoment_def (κ : Kernel S S) [IsMarkovKernel κ] (C : Set S) (β : ℝ) (x : S) :
    entryExpMoment κ C β x =
      ∫⁻ ω, (Function.hittingAfter ω C 0).recTopCoe ⊤ (fun k ↦ (ENNReal.ofReal β) ^ k)
        ∂markovChainLaw (Measure.dirac x) κ := rfl

private lemma measurable_expWeight (β : ℝ) : Measurable (expWeight β) :=
  measurable_of_countable _

/-- Measurability of `ProbabilityTheory.returnExpMoment` for a measurable set `C`. -/
@[fun_prop]
theorem measurable_returnExpMoment (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) (β : ℝ) :
    Measurable (returnExpMoment κ C β) := by
  have heq : returnExpMoment κ C β = fun x ↦
      ∫⁻ ω, expWeight β (Function.hittingAfter ω C 1) ∂κ.markovChainKernel x :=
    funext fun x ↦ by rw [returnExpMoment_def, Kernel.markovChainKernel_apply]; rfl
  exact heq ▸ Measurable.lintegral_kernel
    ((measurable_expWeight β).comp (measurable_hittingAfter_coord hC 1))

/-- Measurability of `ProbabilityTheory.entryExpMoment` for a measurable set `C`. -/
@[fun_prop]
theorem measurable_entryExpMoment (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) (β : ℝ) :
    Measurable (entryExpMoment κ C β) := by
  have heq : entryExpMoment κ C β = fun x ↦
      ∫⁻ ω, expWeight β (Function.hittingAfter ω C 0) ∂κ.markovChainKernel x :=
    funext fun x ↦ by rw [entryExpMoment_def, Kernel.markovChainKernel_apply]; rfl
  exact heq ▸ Measurable.lintegral_kernel
    ((measurable_expWeight β).comp (measurable_hittingAfter_coord hC 0))

/-- **Initial-law disintegration of `returnExpMoment`**: under `markovChainLaw ξ κ` for any
initial measure `ξ : Measure S`, the expected exponential return moment equals
`∫⁻ x, returnExpMoment κ C β x ∂ξ`. -/
theorem lintegral_returnExpMoment_eq (κ : Kernel S S) [IsMarkovKernel κ] (ξ : Measure S)
    {C : Set S} (hC : MeasurableSet C) (β : ℝ) :
    ∫⁻ ω, (Function.hittingAfter ω C 1).recTopCoe ⊤ (fun k ↦ (ENNReal.ofReal β) ^ k)
        ∂markovChainLaw ξ κ =
      ∫⁻ x, returnExpMoment κ C β x ∂ξ := by
  have hm : Measurable fun ω : ℕ → S ↦ expWeight β (Function.hittingAfter ω C 1) :=
    (measurable_expWeight β).comp (measurable_hittingAfter_coord hC 1)
  change ∫⁻ ω, expWeight β (Function.hittingAfter ω C 1) ∂markovChainLaw ξ κ = _
  rw [Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.markovChainKernel_apply, returnExpMoment_def]
  rfl

/-- **Initial-law disintegration of `entryExpMoment`**: under `markovChainLaw ξ κ` for any
initial measure `ξ : Measure S`, the expected exponential entry moment equals
`∫⁻ x, entryExpMoment κ C β x ∂ξ`. -/
theorem lintegral_entryExpMoment_eq (κ : Kernel S S) [IsMarkovKernel κ] (ξ : Measure S)
    {C : Set S} (hC : MeasurableSet C) (β : ℝ) :
    ∫⁻ ω, (Function.hittingAfter ω C 0).recTopCoe ⊤ (fun k ↦ (ENNReal.ofReal β) ^ k)
        ∂markovChainLaw ξ κ =
      ∫⁻ x, entryExpMoment κ C β x ∂ξ := by
  have hm : Measurable fun ω : ℕ → S ↦ expWeight β (Function.hittingAfter ω C 0) :=
    (measurable_expWeight β).comp (measurable_hittingAfter_coord hC 0)
  change ∫⁻ ω, expWeight β (Function.hittingAfter ω C 0) ∂markovChainLaw ξ κ = _
  rw [Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.markovChainKernel_apply, entryExpMoment_def]
  rfl

/-- Finiteness `returnExpMoment κ C β x < ⊤` forces `Function.hittingAfter ω C 1 ≠ ⊤` almost surely
under `markovChainLaw (Measure.dirac x) κ`. -/
theorem ae_hittingAfter_one_ne_top_of_returnExpMoment_lt_top {κ : Kernel S S} [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {β : ℝ} {x : S}
    (hfin : returnExpMoment κ C β x < ⊤) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, Function.hittingAfter ω C 1 ≠ ⊤ := by
  have hm : Measurable fun ω : ℕ → S ↦ expWeight β (Function.hittingAfter ω C 1) :=
    (measurable_expWeight β).comp (measurable_hittingAfter_coord hC 1)
  filter_upwards [ae_lt_top hm hfin.ne] with ω hω htop
  rw [htop] at hω
  exact lt_irrefl ⊤ hω

/-- Finiteness `entryExpMoment κ C β x < ⊤` forces `Function.hittingAfter ω C 0 ≠ ⊤` almost surely
under `markovChainLaw (Measure.dirac x) κ`. -/
theorem ae_hittingAfter_zero_ne_top_of_entryExpMoment_lt_top {κ : Kernel S S} [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {β : ℝ} {x : S}
    (hfin : entryExpMoment κ C β x < ⊤) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, Function.hittingAfter ω C 0 ≠ ⊤ := by
  have hm : Measurable fun ω : ℕ → S ↦ expWeight β (Function.hittingAfter ω C 0) :=
    (measurable_expWeight β).comp (measurable_hittingAfter_coord hC 0)
  filter_upwards [ae_lt_top hm hfin.ne] with ω hω htop
  rw [htop] at hω
  exact lt_irrefl ⊤ hω

/-- Starting from `x ∈ C`, `entryExpMoment κ C β x = 1`. -/
theorem entryExpMoment_eq_one_of_mem (κ : Kernel S S) [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) (β : ℝ) {x : S} (hx : x ∈ C) :
    entryExpMoment κ C β x = 1 := by
  change ∫⁻ ω, expWeight β (Function.hittingAfter ω C 0) ∂markovChainLaw (Measure.dirac x) κ = 1
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      expWeight β (Function.hittingAfter ω C 0) = 1 := by
    filter_upwards [κ.ae_eval_zero_mem_of_mem hC hx] with ω hω
    rw [Function.hittingAfter_eq_start hω]
    exact pow_zero _
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Starting from `x ∉ C`, `entryExpMoment κ C β x = returnExpMoment κ C β x`. -/
theorem entryExpMoment_eq_returnExpMoment_of_notMem (κ : Kernel S S) [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) (β : ℝ) {x : S} (hx : x ∉ C) :
    entryExpMoment κ C β x = returnExpMoment κ C β x := by
  change ∫⁻ ω, expWeight β (Function.hittingAfter ω C 0) ∂markovChainLaw (Measure.dirac x) κ =
    ∫⁻ ω, expWeight β (Function.hittingAfter ω C 1) ∂markovChainLaw (Measure.dirac x) κ
  refine lintegral_congr_ae ?_
  filter_upwards [κ.ae_eval_zero_mem_of_mem hC.compl hx] with ω hω
  rw [← MeasureTheory.hittingAfter_succ_of_notMem (u := fun k (w : ℕ → S) ↦ w k) hω]

private lemma expWeight_mono_of_one_le {β : ℝ} (hβ : 1 ≤ β) {t₁ t₂ : WithTop ℕ} (hle : t₁ ≤ t₂) :
    expWeight β t₁ ≤ expWeight β t₂ := by
  have hb1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β := ENNReal.one_le_ofReal.mpr hβ
  cases t₁ using WithTop.recTopCoe with
  | top => rw [top_le_iff.mp hle]
  | coe k₁ =>
    cases t₂ using WithTop.recTopCoe with
    | top => exact le_top
    | coe k₂ => exact pow_le_pow_right hb1 (WithTop.coe_le_coe.mp hle)

/-- For `1 ≤ β`, `1 ≤ entryExpMoment κ C β x` at every state `x : S`. -/
theorem one_le_entryExpMoment (κ : Kernel S S) [IsMarkovKernel κ] (C : Set S) {β : ℝ}
    (hβ : 1 ≤ β) (x : S) :
    1 ≤ entryExpMoment κ C β x := by
  change 1 ≤ ∫⁻ ω, expWeight β (Function.hittingAfter ω C 0) ∂markovChainLaw (Measure.dirac x) κ
  have h1 : (1 : ℝ≥0∞) = ∫⁻ _, expWeight β 0 ∂markovChainLaw (Measure.dirac x) κ := by
    change (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂markovChainLaw (Measure.dirac x) κ
    rw [lintegral_const, measure_univ, mul_one]
  rw [h1]
  exact lintegral_mono fun ω ↦ expWeight_mono_of_one_le hβ (bot_le : (0 : WithTop ℕ) ≤ _)

/-- For `1 ≤ β`, `ENNReal.ofReal β ≤ returnExpMoment κ C β x` at every state `x : S`. -/
theorem ofReal_le_returnExpMoment (κ : Kernel S S) [IsMarkovKernel κ] (C : Set S) {β : ℝ}
    (hβ : 1 ≤ β) (x : S) :
    ENNReal.ofReal β ≤ returnExpMoment κ C β x := by
  change ENNReal.ofReal β ≤
    ∫⁻ ω, expWeight β (Function.hittingAfter ω C 1) ∂markovChainLaw (Measure.dirac x) κ
  have hb : ENNReal.ofReal β = ∫⁻ _, expWeight β 1 ∂markovChainLaw (Measure.dirac x) κ := by
    change ENNReal.ofReal β = ∫⁻ _, (ENNReal.ofReal β) ^ 1 ∂markovChainLaw (Measure.dirac x) κ
    rw [pow_one, lintegral_const, measure_univ, mul_one]
  rw [hb]
  exact lintegral_mono fun ω ↦
    expWeight_mono_of_one_le hβ (Function.start_le_hittingAfter ω C 1)

/-- For `1 ≤ β`, `1 ≤ returnExpMoment κ C β x` at every state `x : S`. -/
theorem one_le_returnExpMoment (κ : Kernel S S) [IsMarkovKernel κ] (C : Set S) {β : ℝ}
    (hβ : 1 ≤ β) (x : S) :
    1 ≤ returnExpMoment κ C β x :=
  (ENNReal.one_le_ofReal.mpr hβ).trans (ofReal_le_returnExpMoment κ C hβ x)

/-- For `1 ≤ β`, `entryExpMoment κ C β x ≤ returnExpMoment κ C β x` at every state `x : S`. -/
theorem entryExpMoment_le_returnExpMoment (κ : Kernel S S) [IsMarkovKernel κ] (C : Set S)
    {β : ℝ} (hβ : 1 ≤ β) (x : S) :
    entryExpMoment κ C β x ≤ returnExpMoment κ C β x :=
  lintegral_mono fun ω ↦
    expWeight_mono_of_one_le hβ (Function.hittingAfter_start_monotone ω C (Nat.zero_le 1))

/-- **One-step Markov Bellman identity for `returnExpMoment`**: for `0 < β` and measurable `C`,
every state `x : S` (including every `x ∈ C`) satisfies
`returnExpMoment κ C β x = ENNReal.ofReal β * ∫⁻ y, entryExpMoment κ C β y ∂(κ x)`. -/
theorem returnExpMoment_eq_mul_lintegral_entryExpMoment (κ : Kernel S S) [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {β : ℝ} (hβ : 0 < β) (x : S) :
    returnExpMoment κ C β x = ENNReal.ofReal β * ∫⁻ y, entryExpMoment κ C β y ∂(κ x) := by
  have hb_ne : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
  have hshift_pt (ω : ℕ → S) :
      expWeight β (Function.hittingAfter ω C 1) =
        ENNReal.ofReal β * expWeight β (Function.hittingAfter (shift S ω) C 0) := by
    rw [Kernel.hittingAfter_one_eq_one_add_shift]
    cases Function.hittingAfter (shift S ω) C 0 using WithTop.recTopCoe with
    | top =>
      change (⊤ : ℝ≥0∞) = ENNReal.ofReal β * ⊤
      rw [ENNReal.mul_top hb_ne]
    | coe m =>
      change (ENNReal.ofReal β) ^ (1 + m) = ENNReal.ofReal β * (ENNReal.ofReal β) ^ m
      rw [pow_add, pow_one]
  have hm_ent : Measurable fun w : ℕ → S ↦ expWeight β (Function.hittingAfter w C 0) :=
    (measurable_expWeight β).comp (measurable_hittingAfter_coord hC 0)
  have hm_sh : Measurable fun ω : ℕ → S ↦ expWeight β (Function.hittingAfter (shift S ω) C 0) :=
    hm_ent.comp measurable_shift
  change ∫⁻ ω, expWeight β (Function.hittingAfter ω C 1) ∂markovChainLaw (Measure.dirac x) κ = _
  simp_rw [hshift_pt]
  rw [lintegral_const_mul _ hm_sh]
  congr 1
  have hmap := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1
  rw [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] at hmap
  rw [← MeasureTheory.lintegral_map hm_ent measurable_shift, hmap]
  exact lintegral_entryExpMoment_eq κ (κ x) hC β

/-- **One-step Markov Bellman identity for `entryExpMoment` outside `C`**: for `0 < β`,
measurable `C`, and `x ∉ C`,
`entryExpMoment κ C β x = ENNReal.ofReal β * ∫⁻ y, entryExpMoment κ C β y ∂(κ x)`. -/
theorem entryExpMoment_eq_mul_lintegral_entryExpMoment_of_notMem (κ : Kernel S S)
    [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C) {β : ℝ} (hβ : 0 < β) {x : S}
    (hx : x ∉ C) :
    entryExpMoment κ C β x = ENNReal.ofReal β * ∫⁻ y, entryExpMoment κ C β y ∂(κ x) := by
  rw [entryExpMoment_eq_returnExpMoment_of_notMem κ hC β hx]
  exact returnExpMoment_eq_mul_lintegral_entryExpMoment κ hC hβ x

private lemma markovChainLaw_avoid_le_pow {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) {q : ℝ} (hq : ∀ y : S, κ y Cᶜ ≤ ENNReal.ofReal q) (x : S) :
    ∀ n : ℕ, markovChainLaw (Measure.dirac x) κ
        {ω : ℕ → S | ∀ j ∈ Finset.Icc 1 n, ω j ∉ C} ≤ (ENNReal.ofReal q) ^ n
  | 0 => by
    have huniv : {ω : ℕ → S | ∀ j ∈ Finset.Icc 1 0, ω j ∉ C} = Set.univ := by ext ω; simp
    rw [huniv, pow_zero, measure_univ]
  | n + 1 => by
    let A : Set (ℕ → S) := {ω : ℕ → S | ∀ j ∈ Finset.Icc 1 n, ω j ∉ C}
    have hA_pi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) n] A := by
      have hA_eq : A = ⋂ j ∈ Finset.Icc 1 n, (fun ω : ℕ → S ↦ ω j) ⁻¹' Cᶜ := by ext ω; simp [A]
      rw [hA_eq]
      exact Finset.measurableSet_biInter _ fun j hj ↦
        Filtration.mono _ (Finset.mem_Icc.mp hj).2 _
          (Filtration.adapted_piLE (X := fun _ : ℕ ↦ S) j hC.compl)
    have hsplit : {ω : ℕ → S | ∀ j ∈ Finset.Icc 1 (n + 1), ω j ∉ C} =
        A ∩ (fun ω : ℕ → S ↦ ω (n + 1)) ⁻¹' Cᶜ := by
      ext ω
      simp only [mem_ofPred_eq, Finset.mem_Icc, mem_inter_iff, mem_preimage, mem_compl_iff, A]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j ⟨hj.1, hj.2.trans (Nat.le_succ n)⟩,
          h (n + 1) ⟨by omega, le_rfl⟩⟩,
        fun ⟨h1, h2⟩ j ⟨hj1, hj2⟩ ↦ by
          rcases eq_or_lt_of_le hj2 with rfl | hlt
          · exact h2
          · exact h1 j ⟨hj1, Nat.lt_succ_iff.mp hlt⟩⟩
    rw [hsplit, Measure.markovChainLaw_inter_preimage_eval_add (Measure.dirac x) κ n 1 hA_pi
      hC.compl]
    simp only [pow_one]
    calc ∫⁻ ω in A, κ (ω n) Cᶜ ∂markovChainLaw (Measure.dirac x) κ
        ≤ ∫⁻ _ in A, ENNReal.ofReal q ∂markovChainLaw (Measure.dirac x) κ :=
          setLIntegral_mono measurable_const fun ω _ ↦ hq (ω n)
      _ = ENNReal.ofReal q * markovChainLaw (Measure.dirac x) κ A := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal q * (ENNReal.ofReal q) ^ n := by
          gcongr; exact markovChainLaw_avoid_le_pow hC hq x n
      _ = (ENNReal.ofReal q) ^ (n + 1) := (pow_succ' _ n).symm

/-- **Uniform geometric return-moment bound under bounded escape probability**: if
`κ y Cᶜ ≤ ENNReal.ofReal q` for all `y : S` with `0 ≤ q`, `1 ≤ β`, and `β * q < 1`, then
`returnExpMoment κ C β x ≤ ENNReal.ofReal (β / (1 - β * q))` for every `x : S`. -/
theorem returnExpMoment_le_of_forall_compl_le {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) {q β : ℝ} (hq0 : 0 ≤ q) (hβ1 : 1 ≤ β) (hβq : β * q < 1)
    (hq : ∀ y : S, κ y Cᶜ ≤ ENNReal.ofReal q) (x : S) :
    returnExpMoment κ C β x ≤ ENNReal.ofReal (β / (1 - β * q)) := by
  set P := markovChainLaw (Measure.dirac x) κ
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  have hq_lt1 : q < 1 := by nlinarith
  have htop_le (n : ℕ) : P {ω | Function.hittingAfter ω C 1 = ⊤} ≤ ENNReal.ofReal (q ^ n) := by
    rw [ENNReal.ofReal_pow hq0]
    refine (measure_mono fun ω hω ↦ ?_).trans (markovChainLaw_avoid_le_pow hC hq x n)
    intro j hj
    exact (Function.hittingAfter_eq_top_iff.mp hω) j (Finset.mem_Icc.mp hj).1
  have htend_q : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (q ^ n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq_lt1)
  have htop_zero : P {ω | Function.hittingAfter ω C 1 = ⊤} = 0 :=
    le_antisymm (ge_of_tendsto' htend_q htop_le) bot_le
  let E : ℕ → Set (ℕ → S) := fun k ↦ {ω | Function.hittingAfter ω C 1 = WithTop.some (k + 1)}
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_singleton (WithTop.some (k + 1))).preimage (measurable_hittingAfter_coord hC 1)
  have hPE_le (k : ℕ) : P (E k) ≤ (ENNReal.ofReal q) ^ k := by
    refine (measure_mono fun ω hω ↦ ?_).trans (markovChainLaw_avoid_le_pow hC hq x k)
    intro j hj
    have hlt : WithTop.some j < Function.hittingAfter ω C 1 := by
      rw [mem_ofPred_eq.mp hω]
      exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
    exact Function.notMem_of_lt_hittingAfter (Finset.mem_Icc.mp hj).1 hlt
  have hae_fin : ∀ᵐ ω ∂P, Function.hittingAfter ω C 1 ≠ ⊤ :=
    ae_iff.mpr (show P {ω | ¬ Function.hittingAfter ω C 1 ≠ ⊤} = 0 by simpa using htop_zero)
  have hae_sum : ∀ᵐ ω ∂P,
      expWeight β (Function.hittingAfter ω C 1) =
        ∑' k : ℕ, (E k).indicator (fun _ ↦ (ENNReal.ofReal β) ^ (k + 1)) ω := by
    filter_upwards [hae_fin] with ω hfin
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hm1 : 1 ≤ m := by
      have h1 := Function.start_le_hittingAfter ω C 1
      rw [← hm] at h1
      exact WithTop.coe_le_coe.mp h1
    set k₀ : ℕ := m - 1
    have hk₀ : k₀ + 1 = m := Nat.sub_add_cancel hm1
    rw [tsum_eq_single k₀]
    · have hmem : ω ∈ E k₀ := by
        change Function.hittingAfter ω C 1 = WithTop.some (k₀ + 1)
        rw [hk₀, hm]
      rw [indicator_of_mem hmem, ← hm, ← hk₀]
      rfl
    · intro k hk
      refine indicator_of_notMem (fun hmem ↦ hk ?_) _
      have heq : WithTop.some (k + 1) = WithTop.some (k₀ + 1) :=
        (mem_ofPred_eq.mp hmem).symm.trans (hm.symm.trans (congrArg WithTop.some hk₀.symm))
      exact Nat.succ.inj (WithTop.coe_inj.mp heq)
  change ∫⁻ ω, expWeight β (Function.hittingAfter ω C 1) ∂P ≤ _
  rw [lintegral_congr_ae hae_sum,
    lintegral_tsum fun k ↦ (measurable_const.indicator (hEm k)).aemeasurable]
  have hterm_le (k : ℕ) :
      ∫⁻ ω, (E k).indicator (fun _ ↦ (ENNReal.ofReal β) ^ (k + 1)) ω ∂P ≤
        ENNReal.ofReal (β * (β * q) ^ k) := by
    rw [lintegral_indicator (hEm k), setLIntegral_const]
    calc (ENNReal.ofReal β) ^ (k + 1) * P (E k)
        ≤ (ENNReal.ofReal β) ^ (k + 1) * (ENNReal.ofReal q) ^ k := by gcongr; exact hPE_le k
      _ = ENNReal.ofReal (β * (β * q) ^ k) := by
          rw [← ENNReal.ofReal_pow hβ0.le, ← ENNReal.ofReal_pow hq0,
            ← ENNReal.ofReal_mul (pow_nonneg hβ0.le _)]
          congr 1
          rw [pow_succ', mul_assoc, ← mul_pow]
  have hbq0 : 0 ≤ β * q := mul_nonneg hβ0.le hq0
  have hsumm : Summable fun k : ℕ ↦ β * (β * q) ^ k :=
    (summable_geometric_of_lt_one hbq0 hβq).mul_left β
  calc ∑' k : ℕ, ∫⁻ ω, (E k).indicator (fun _ ↦ (ENNReal.ofReal β) ^ (k + 1)) ω ∂P
      ≤ ∑' k : ℕ, ENNReal.ofReal (β * (β * q) ^ k) := tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' k : ℕ, β * (β * q) ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hβ0.le (pow_nonneg hbq0 k)) hsumm).symm
    _ = ENNReal.ofReal (β / (1 - β * q)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hbq0 hβq, div_eq_mul_inv]

end ExponentialMoments

/-! ### 2. Kendall's Return-Time Geometric Ergodicity Theorem -/

section KendallTheorem

variable {S : Type*} [MeasurableSpace S]

private lemma pow_succ_le_apply_of_smallSet {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S}
    (hC : MeasurableSet C) {ε : ℝ} {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C ε ν) :
    ∀ (r : ℕ) {y : S}, y ∈ C → ∀ {B : Set S}, MeasurableSet B →
      ENNReal.ofReal ε * (ENNReal.ofReal ε * ν C) ^ r * ν B ≤ (κ ^ (r + 1)) y B
  | 0, y, hy, B, hB => by
    simpa [pow_zero, mul_one, pow_one] using hmin.le_apply hy hB
  | r + 1, y, hy, B, hB => by
    rw [show r + 1 + 1 = (r + 1) + 1 from rfl, Kernel.pow_add κ (r + 1) 1, pow_one,
      Kernel.comp_apply' _ _ _ hB]
    set c : ℝ≥0∞ := ENNReal.ofReal ε * (ENNReal.ofReal ε * ν C) ^ r * ν B
    calc ENNReal.ofReal ε * (ENNReal.ofReal ε * ν C) ^ (r + 1) * ν B
        = c * (ENNReal.ofReal ε * ν C) := by dsimp only [c]; rw [pow_succ']; ac_rfl
      _ ≤ c * κ y C := by gcongr; exact hmin.le_apply hy hC
      _ = ∫⁻ _ in C, c ∂(κ y) := (setLIntegral_const C c).symm
      _ ≤ ∫⁻ z in C, (κ ^ (r + 1)) z B ∂(κ y) :=
          setLIntegral_mono' hC fun z hz ↦ pow_succ_le_apply_of_smallSet hC hmin r hz hB
      _ ≤ ∫⁻ z, (κ ^ (r + 1)) z B ∂(κ y) := setLIntegral_le_lintegral C _

private lemma markovChainLaw_hittingAfter_zero_lt_ge_half {κ : Kernel S S} [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {β R : ℝ} (hβ1 : 1 ≤ β) {m₀ : ℕ}
    (hrm : R / β ^ m₀ ≤ 1 / 2) {x : S} (hent : entryExpMoment κ C β x ≤ ENNReal.ofReal R) :
    (1 / 2 : ℝ≥0∞) ≤
      markovChainLaw (Measure.dirac x) κ
        {ω : ℕ → S | Function.hittingAfter ω C 0 < WithTop.some m₀} := by
  set P := markovChainLaw (Measure.dirac x) κ
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ1
  let A_ge : Set (ℕ → S) := {ω : ℕ → S | WithTop.some m₀ ≤ Function.hittingAfter ω C 0}
  have hA_meas : MeasurableSet A_ge :=
    measurableSet_Ici.preimage (measurable_hittingAfter_coord hC 0)
  have hmarkov : (ENNReal.ofReal β) ^ m₀ * P A_ge ≤ ENNReal.ofReal R := by
    calc (ENNReal.ofReal β) ^ m₀ * P A_ge
        = ∫⁻ _ in A_ge, expWeight β (WithTop.some m₀) ∂P := (setLIntegral_const A_ge _).symm
      _ ≤ ∫⁻ ω in A_ge, expWeight β (Function.hittingAfter ω C 0) ∂P :=
          setLIntegral_mono' hA_meas fun ω hω ↦
            expWeight_mono_of_one_le hβ1 (mem_ofPred_eq.mp hω)
      _ ≤ entryExpMoment κ C β x := setLIntegral_le_lintegral A_ge _
      _ ≤ ENNReal.ofReal R := hent
  have hbm_pos : 0 < β ^ m₀ := pow_pos hβ0 m₀
  have hPA_le : P A_ge ≤ (1 / 2 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_pow hβ0.le] at hmarkov
    have hdiv : P A_ge ≤ ENNReal.ofReal (R / β ^ m₀) := by
      rw [ENNReal.ofReal_div_of_pos hbm_pos]
      exact (ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr hbm_pos).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rwa [mul_comm])
    have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
    exact hdiv.trans ((ENNReal.ofReal_le_ofReal hrm).trans_eq hhalf)
  have hcompl : A_geᶜ = {ω : ℕ → S | Function.hittingAfter ω C 0 < WithTop.some m₀} := by
    ext ω; simp [A_ge]
  rw [← hcompl, prob_compl_eq_one_sub hA_meas]
  exact (by norm_num : (1 / 2 : ℝ≥0∞) = 1 - 1 / 2).trans_le (tsub_le_tsub_left hPA_le 1)

private lemma isSmallSetDoeblinMinorized_pow_sublevel {κ : Kernel S S} [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {ε : ℝ} (hε : 0 < ε) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized κ C ε ν) (hνC : 0 < ν C) {β R : ℝ} (hβ1 : 1 ≤ β)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hrm : R / β ^ m₀ ≤ 1 / 2)
    (hfin : ∀ x : S, entryExpMoment κ C β x < ⊤) :
    ∃ α₀ > 0, IsSmallSetDoeblinMinorized (κ ^ m₀)
      {x : S | (entryExpMoment κ C β x).toReal ≤ R} α₀ ν := by
  have hν_prob : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
  have hC_ne : C.Nonempty := nonempty_of_measure_ne_zero hνC.ne'
  have hε1 : ε ≤ 1 := hmin.eps_le_one hC_ne
  have hνC_real_pos : 0 < ν.real C := ENNReal.toReal_pos hνC.ne' (measure_ne_top ν C)
  set α₀ : ℝ := (1 / 2) * ε * (ε * ν.real C) ^ (m₀ - 1)
  have hα₀_pos : 0 < α₀ :=
    mul_pos (mul_pos (by norm_num) hε) (pow_pos (mul_pos hε hνC_real_pos) (m₀ - 1))
  refine ⟨α₀, hα₀_pos, isSmallSetDoeblinMinorized_iff.mpr ⟨hα₀_pos.le, hν_prob, fun x hx B hB ↦ ?_⟩⟩
  have hent_le : entryExpMoment κ C β x ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal (hfin x).ne]
    exact ENNReal.ofReal_le_ofReal (mem_ofPred_eq.mp hx)
  set P := markovChainLaw (Measure.dirac x) κ
  let τ : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω C 0
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ :=
    isStoppingTime_hittingAfter_coord hC 0
  let E : ℕ → Set (ℕ → S) := fun k ↦ {ω : ℕ → S | τ ω = WithTop.some k}
  have hE_meas (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_singleton (WithTop.some k)).preimage hτ.measurable'
  have hE_stop (k : ℕ) : MeasurableSet[hτ.measurableSpace] (E k) :=
    (measurableSet_singleton (WithTop.some k)).preimage hτ.measurable
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint (E i) (E j) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦
      hij (WithTop.coe_inj.mp ((mem_ofPred_eq.mp hi).symm.trans (mem_ofPred_eq.mp hj)))
  set p_C : ℝ≥0∞ := ENNReal.ofReal ε * ν C
  have hp_C_le1 : p_C ≤ 1 := by
    calc ENNReal.ofReal ε * ν C ≤ 1 * 1 :=
          mul_le_mul' (ENNReal.ofReal_le_one.mpr hε1) prob_le_one
      _ = 1 := one_mul 1
  set c₀ : ℝ≥0∞ := ENNReal.ofReal ε * p_C ^ (m₀ - 1) * ν B
  have heach (k : ℕ) (hk : k ∈ Finset.range m₀) :
      c₀ * P (E k) ≤ P (E k ∩ (fun ω : ℕ → S ↦ ω m₀) ⁻¹' B) := by
    have hkm : k < m₀ := Finset.mem_range.mp hk
    set d : ℕ := m₀ - k
    have hd_succ : d = (m₀ - 1 - k) + 1 := by omega
    let B_path : Set (ℕ → S) := (fun w : ℕ → S ↦ w d) ⁻¹' B
    have hBp_meas : MeasurableSet B_path := hB.preimage (measurable_pi_apply d)
    have hset_eq : E k ∩ (fun ω : ℕ → S ↦ ω m₀) ⁻¹' B =
        E k ∩ {ω | τ ω ≠ ⊤} ∩
          stoppedValue (fun n ↦ (shift S)^[n]) τ ⁻¹' B_path := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, stoppedValue, B_path]
      refine ⟨fun ⟨hEk, hm₀B⟩ ↦ ⟨⟨hEk, ?_⟩, ?_⟩, fun ⟨⟨hEk, _⟩, hsh⟩ ↦ ⟨hEk, ?_⟩⟩
      · rw [hEk]; exact WithTop.coe_ne_top
      · have hu : (τ ω).untopA = k := by rw [hEk]; rfl
        rw [hu, shift_iterate_apply, show d + k = m₀ by omega]
        exact hm₀B
      · have hu : (τ ω).untopA = k := by rw [hEk]; rfl
        rw [hu, shift_iterate_apply, show d + k = m₀ by omega] at hsh
        exact hsh
    have hE_inter : E k ∩ {ω | τ ω ≠ ⊤} = E k := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, and_iff_left_iff_imp]
      intro h; rw [h]; exact WithTop.coe_ne_top
    rw [hset_eq, Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac x) κ hτ (hE_stop k) hBp_meas, hE_inter]
    calc c₀ * P (E k)
        = ∫⁻ _ in E k, c₀ ∂P := (setLIntegral_const (E k) c₀).symm
      _ ≤ ∫⁻ ω in E k,
            markovChainLaw (Measure.dirac (stoppedValue (fun n w ↦ w n) τ ω))
              κ B_path ∂P := by
          refine setLIntegral_mono' (hE_meas k) fun ω hω ↦ ?_
          have hne : Function.hittingAfter ω C 0 ≠ ⊤ := by
            rw [show Function.hittingAfter ω C 0 = τ ω from rfl, mem_ofPred_eq.mp hω]
            exact WithTop.coe_ne_top
          have hmemC : stoppedValue (fun n (w : ℕ → S) ↦ w n) τ ω ∈ C :=
            Function.hittingAfter_mem_of_ne_top hne
          have hlaw : markovChainLaw
              (Measure.dirac (stoppedValue (fun n w ↦ w n) τ ω)) κ B_path =
              (κ ^ d) (stoppedValue (fun n w ↦ w n) τ ω) B := by
            rw [← Measure.map_apply (measurable_pi_apply d) hB, Measure.markovChainLaw_map_eval,
              Measure.dirac_bind (κ ^ d).measurable]
          rw [hlaw, hd_succ]
          have hp_le : p_C ^ (m₀ - 1) ≤ p_C ^ (m₀ - 1 - k) :=
            pow_le_pow_of_le_one (zero_le : 0 ≤ p_C) hp_C_le1 (by omega)
          calc c₀ = ENNReal.ofReal ε * p_C ^ (m₀ - 1) * ν B := rfl
            _ ≤ ENNReal.ofReal ε * p_C ^ (m₀ - 1 - k) * ν B := by gcongr
            _ ≤ (κ ^ ((m₀ - 1 - k) + 1)) _ B :=
                pow_succ_le_apply_of_smallSet hC hmin (m₀ - 1 - k) hmemC hB
  have hunion : (⋃ k ∈ Finset.range m₀, E k) =
      {ω : ℕ → S | τ ω < WithTop.some m₀} := by
    ext ω
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, E]
    cases τ ω using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      exact ⟨fun ⟨j, hj, hkj⟩ ↦ WithTop.coe_lt_coe.mpr (WithTop.coe_inj.mp hkj ▸ hj),
        fun hlt ↦ ⟨k, WithTop.coe_lt_coe.mp hlt, rfl⟩⟩
  have hsum_E : ∑ k ∈ Finset.range m₀, P (E k) =
      P {ω : ℕ → S | τ ω < WithTop.some m₀} := by
    rw [← hunion, measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun k _ ↦ hE_meas k)]
  have hdisj_inter : Pairwise fun i j : ℕ ↦
      Disjoint (E i ∩ (fun ω : ℕ → S ↦ ω m₀) ⁻¹' B) (E j ∩ (fun ω : ℕ → S ↦ ω m₀) ⁻¹' B) :=
    fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left
  have hPm₀_eq : P ((fun ω : ℕ → S ↦ ω m₀) ⁻¹' B) = (κ ^ m₀) x B := by
    rw [← Measure.map_apply (measurable_pi_apply m₀) hB, Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (κ ^ m₀).measurable]
  have hα₀_eq : ENNReal.ofReal α₀ * ν B = c₀ * (1 / 2 : ℝ≥0∞) := by
    have hp_C_eq : ENNReal.ofReal (ε * ν.real C) = p_C := by
      rw [ENNReal.ofReal_mul hε.le, ofReal_measureReal]
    have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
    have hα_ofReal : ENNReal.ofReal α₀ =
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ε * p_C ^ (m₀ - 1) := by
      dsimp only [α₀]
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hε.le),
        ENNReal.ofReal_mul (by norm_num), hhalf,
        ENNReal.ofReal_pow (mul_nonneg hε.le measureReal_nonneg), hp_C_eq]
    rw [hα_ofReal]
    dsimp only [c₀]
    ac_rfl
  rw [← hPm₀_eq, hα₀_eq]
  calc c₀ * (1 / 2 : ℝ≥0∞)
      ≤ c₀ * P {ω : ℕ → S | τ ω < WithTop.some m₀} := by
        gcongr; exact markovChainLaw_hittingAfter_zero_lt_ge_half hC hβ1 hrm hent_le
    _ = ∑ k ∈ Finset.range m₀, c₀ * P (E k) := by rw [← hsum_E, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range m₀, P (E k ∩ (fun ω : ℕ → S ↦ ω m₀) ⁻¹' B) := Finset.sum_le_sum heach
    _ = P (⋃ k ∈ Finset.range m₀, (E k ∩ (fun ω : ℕ → S ↦ ω m₀) ⁻¹' B)) :=
        (measure_biUnion_finset (fun i _ j _ hij ↦ hdisj_inter hij)
          fun k _ ↦ (hE_meas k).inter (hB.preimage (measurable_pi_apply m₀))).symm
    _ ≤ P ((fun ω : ℕ → S ↦ ω m₀) ⁻¹' B) :=
        measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right)

private lemma integrable_and_drift_toReal_entryExpMoment {κ : Kernel S S} [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {β M_C : ℝ} (hβ : 1 < β) (hM_C : 0 ≤ M_C)
    (hret_C : ∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C)
    (hret_fin : ∀ x : S, returnExpMoment κ C β x < ⊤) (x : S) :
    let W : S → ℝ := fun z ↦ (entryExpMoment κ C β z).toReal
    Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ β⁻¹ * W x + β⁻¹ * M_C := by
  intro W
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hent_fin (z : S) : entryExpMoment κ C β z < ⊤ :=
    (entryExpMoment_le_returnExpMoment κ C hβ.le z).trans_lt (hret_fin z)
  have hWm : Measurable W := (measurable_entryExpMoment κ hC β).ennreal_toReal
  have hW0 (z : S) : 0 ≤ W z := ENNReal.toReal_nonneg
  have hbell := returnExpMoment_eq_mul_lintegral_entryExpMoment κ hC hβ0 x
  have hlint_eq : ∫⁻ y, entryExpMoment κ C β y ∂(κ x) =
      (ENNReal.ofReal β)⁻¹ * returnExpMoment κ C β x := by
    rw [hbell, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hβ0).ne'
      ENNReal.ofReal_ne_top, one_mul]
  have hlint_lt : ∫⁻ y, entryExpMoment κ C β y ∂(κ x) < ⊤ := by
    rw [hlint_eq]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hβ0)) (hret_fin x)
  have hWx_int : Integrable W (κ x) := by
    refine ⟨hWm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have henorm : (fun y ↦ ‖W y‖ₑ) = entryExpMoment κ C β := funext fun y ↦ by
      rw [Real.eNorm_eq_ofReal (hW0 y), ENNReal.ofReal_toReal (hent_fin y).ne]
    rwa [henorm]
  refine ⟨hWx_int, ?_⟩
  have hint_eq : ∫ y, W y ∂(κ x) = β⁻¹ * (returnExpMoment κ C β x).toReal := by
    have htr := integral_toReal (μ := κ x) (measurable_entryExpMoment κ hC β).aemeasurable
      (ae_of_all _ fun y ↦ hent_fin y)
    change ∫ y, W y ∂(κ x) = (∫⁻ y, entryExpMoment κ C β y ∂(κ x)).toReal at htr
    rw [htr, hlint_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hβ0.le]
  rw [hint_eq]
  by_cases hxC : x ∈ C
  · have hret_le : (returnExpMoment κ C β x).toReal ≤ M_C :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hret_C x hxC)).trans_eq
        (ENNReal.toReal_ofReal hM_C)
    have h1 : β⁻¹ * (returnExpMoment κ C β x).toReal ≤ β⁻¹ * M_C :=
      mul_le_mul_of_nonneg_left hret_le (inv_nonneg.mpr hβ0.le)
    linarith [mul_nonneg (inv_nonneg.mpr hβ0.le) (hW0 x)]
  · have heq : (returnExpMoment κ C β x).toReal = W x := by
      dsimp only [W]; rw [entryExpMoment_eq_returnExpMoment_of_notMem κ hC β hxC]
    rw [heq]
    linarith [mul_nonneg (inv_nonneg.mpr hβ0.le) hM_C]

private lemma integrable_and_drift_pow {κ : Kernel S S} [IsMarkovKernel κ]
    {W : S → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {γ b₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hb₀ : 0 ≤ b₀)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ γ * W x + b₀)
    (x₀ : S) :
    ∀ m : ℕ, Integrable W ((κ ^ m) x₀) ∧
      ∫ y, W y ∂((κ ^ m) x₀) ≤ γ ^ m * W x₀ + b₀ / (1 - γ)
  | 0 => by
    have h0 : (κ ^ 0 : Kernel S S) x₀ = Measure.dirac x₀ := by
      simp [Kernel.one_def, Kernel.id_apply]
    rw [h0, pow_zero, one_mul]
    refine ⟨integrable_dirac' hW.stronglyMeasurable (by simp), ?_⟩
    rw [integral_dirac' W x₀ hW.stronglyMeasurable]
    linarith [div_nonneg hb₀ (sub_pos.mpr hγ1).le]
  | m + 1 => by
    obtain ⟨ih_int, ih_le⟩ := integrable_and_drift_pow hW hW0 hγ0 hγ1 hb₀ hdrift x₀ m
    have hstep : (κ ^ (m + 1) : Kernel S S) x₀ = κ ∘ₘ ((κ ^ m) x₀) := by
      rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ m) x₀
    rw [hstep]
    have hint : Integrable W (κ ∘ₘ ((κ ^ m) x₀)) := by
      refine (Measure.integrable_comp_iff hW.aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun y ↦ (hdrift y).1, ?_⟩
      have hsm : AEStronglyMeasurable (fun y ↦ ∫ z, ‖W z‖ ∂(κ y)) ((κ ^ m) x₀) :=
        hW.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
      refine ((ih_int.const_mul γ).add (integrable_const b₀)).mono' hsm (ae_of_all _ fun y ↦ ?_)
      have hnorm : (∫ z, ‖W z‖ ∂(κ y)) = ∫ z, W z ∂(κ y) :=
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hW0 z)])
      rw [Real.norm_eq_abs, hnorm, abs_of_nonneg (integral_nonneg hW0)]
      exact (hdrift y).2
    refine ⟨hint, ?_⟩
    have hcomp_int : ∫ z, W z ∂(κ ∘ₘ ((κ ^ m) x₀)) = ∫ y, ∫ z, W z ∂(κ y) ∂((κ ^ m) x₀) := by
      have hc : κ ∘ₘ ((κ ^ m) x₀) = (κ ∘ₖ Kernel.const Unit ((κ ^ m) x₀)) () :=
        Measure.comp_eq_comp_const_apply
      have hint' : Integrable W ((κ ∘ₖ Kernel.const Unit ((κ ^ m) x₀)) ()) := hc ▸ hint
      rw [hc]
      simpa only [Kernel.const_apply] using Kernel.integral_comp hint'
    rw [hcomp_int]
    have hinner : Integrable (fun y ↦ ∫ z, W z ∂(κ y)) ((κ ^ m) x₀) := by
      have hint' : Integrable W ((κ ∘ₖ Kernel.const Unit ((κ ^ m) x₀)) ()) :=
        Measure.comp_eq_comp_const_apply (μ := (κ ^ m) x₀) (κ := κ) ▸ hint
      simpa [Kernel.const_apply] using hint'.integral_comp
    have h1 : ∫ y, ∫ z, W z ∂(κ y) ∂((κ ^ m) x₀) ≤ ∫ y, (γ * W y + b₀) ∂((κ ^ m) x₀) :=
      integral_mono hinner ((ih_int.const_mul γ).add (integrable_const b₀)) fun y ↦ (hdrift y).2
    rw [integral_add (ih_int.const_mul γ) (integrable_const b₀), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h2 : γ * (γ ^ m * W x₀ + b₀ / (1 - γ)) + b₀ = γ ^ (m + 1) * W x₀ + b₀ / (1 - γ) := by
      rw [pow_succ']; field_simp [h1γ.ne']; ring
    linarith [mul_le_mul_of_nonneg_left ih_le hγ0]

private lemma etvDist_bind_le_lintegral_of_forall_le {η : Kernel S S} [IsMarkovKernel η]
    {ξ π : Measure S} [IsProbabilityMeasure ξ] [IsProbabilityMeasure π]
    {g : S → ℝ≥0∞} (hg : Measurable g) (hle : ∀ x : S, etvDist (η x) π ≤ g x) :
    etvDist (ξ.bind η) π ≤ ∫⁻ x, g x ∂ξ := by
  have htwo : 2 * ∫⁻ x, g x / 2 ∂ξ = ∫⁻ x, g x ∂ξ :=
    (lintegral_const_mul 2 (hg.div_const 2)).symm.trans
      (lintegral_congr fun x ↦ by
        rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top])
  rw [← htwo, etvDist_le_two_mul_iff (by simp [measure_univ])]
  intro A hA
  have hpt (x : S) : η x A ≤ π A + g x / 2 := by
    have hgx : etvDist (η x) π ≤ 2 * (g x / 2) :=
      (hle x).trans_eq (by rw [mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top])
    exact (etvDist_le_two_mul_iff (by simp [measure_univ])).mp hgx A hA
  calc (ξ.bind η) A = ∫⁻ x, η x A ∂ξ := Measure.bind_apply hA η.aemeasurable
    _ ≤ ∫⁻ x, (π A + g x / 2) ∂ξ := lintegral_mono hpt
    _ = π A + ∫⁻ x, g x / 2 ∂ξ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

private lemma tsum_tvDist_le_of_pointwise_geom {κ : Kernel S S} [IsMarkovKernel κ]
    {C : Set S} (hC : MeasurableSet C) {β : ℝ}
    (hret_fin : ∀ x : S, returnExpMoment κ C β x < ⊤)
    {π : Measure S} [IsProbabilityMeasure π] {M₁ r : ℝ}
    (hM₁ : 0 < M₁) (hr0 : 0 < r) (hr1 : r < 1)
    (hpt_tv : ∀ (x : S) (n : ℕ),
      tvDist ((κ ^ n) x) π ≤ M₁ * r ^ n * (returnExpMoment κ C β x).toReal) :
    ∃ δ > 1, ∃ ζ > 0, ∀ (ξ : Measure S) [IsProbabilityMeasure ξ],
      ∑' k : ℕ, ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
        ENNReal.ofReal ζ * ∫⁻ x, returnExpMoment κ C β x ∂ξ := by
  set δ : ℝ := (1 + r⁻¹) / 2
  have hδ1 : 1 < δ := by dsimp only [δ]; linarith [(one_lt_inv₀ hr0).mpr hr1]
  have hδ0 : 0 < δ := zero_lt_one.trans hδ1
  have hδr_eq : δ * r = (r + 1) / 2 := by dsimp only [δ]; field_simp [hr0.ne']
  have hδr0 : 0 < δ * r := mul_pos hδ0 hr0
  have hδr1 : δ * r < 1 := by linarith
  set ζ : ℝ := M₁ * (δ * r) / (1 - δ * r)
  have hζ0 : 0 < ζ := div_pos (mul_pos hM₁ hδr0) (sub_pos.mpr hδr1)
  refine ⟨δ, hδ1, ζ, hζ0, fun ξ _ ↦ ?_⟩
  have hterm (k : ℕ) :
      ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
        ENNReal.ofReal (M₁ * (δ * r) ^ (k + 1)) * ∫⁻ x, returnExpMoment κ C β x ∂ξ := by
    have hbind_etv : etvDist (ξ.bind (κ ^ (k + 1))) π ≤
        ENNReal.ofReal (M₁ * r ^ (k + 1)) * ∫⁻ x, returnExpMoment κ C β x ∂ξ := by
      rw [← lintegral_const_mul _ (measurable_returnExpMoment κ hC β)]
      refine etvDist_bind_le_lintegral_of_forall_le
        (measurable_const.mul (measurable_returnExpMoment κ hC β)) fun x ↦ ?_
      rw [← ofReal_tvDist, ← ENNReal.ofReal_toReal (hret_fin x).ne,
        ← ENNReal.ofReal_mul (mul_nonneg hM₁.le (pow_nonneg hr0.le _))]
      exact ENNReal.ofReal_le_ofReal (hpt_tv x (k + 1))
    rw [ENNReal.ofReal_mul (pow_nonneg hδ0.le _), ofReal_tvDist]
    calc ENNReal.ofReal (δ ^ (k + 1)) * etvDist (ξ.bind (κ ^ (k + 1))) π
        ≤ ENNReal.ofReal (δ ^ (k + 1)) *
            (ENNReal.ofReal (M₁ * r ^ (k + 1)) * ∫⁻ x, returnExpMoment κ C β x ∂ξ) := by
          gcongr
      _ = ENNReal.ofReal (M₁ * (δ * r) ^ (k + 1)) * ∫⁻ x, returnExpMoment κ C β x ∂ξ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hδ0.le _)]
          congr 2; rw [mul_pow]; ring
  have hsumm_geom : Summable fun k : ℕ ↦ M₁ * (δ * r) * (δ * r) ^ k :=
    (summable_geometric_of_lt_one hδr0.le hδr1).mul_left _
  have htsum_geom : (∑' k : ℕ, ENNReal.ofReal (M₁ * (δ * r) ^ (k + 1))) = ENNReal.ofReal ζ := by
    have hfun (k : ℕ) : M₁ * (δ * r) ^ (k + 1) = M₁ * (δ * r) * (δ * r) ^ k := by
      rw [pow_succ']; ring
    simp_rw [hfun]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (mul_nonneg hM₁.le hδr0.le) (pow_nonneg hδr0.le k)) hsumm_geom,
      tsum_mul_left, tsum_geometric_of_lt_one hδr0.le hδr1, ← div_eq_mul_inv]
  calc ∑' k : ℕ, ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π)
      ≤ ∑' k : ℕ, (ENNReal.ofReal (M₁ * (δ * r) ^ (k + 1)) *
          ∫⁻ x, returnExpMoment κ C β x ∂ξ) := tsum_le_tsum hterm
    _ = (∑' k : ℕ, ENNReal.ofReal (M₁ * (δ * r) ^ (k + 1))) *
          ∫⁻ x, returnExpMoment κ C β x ∂ξ := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal ζ * ∫⁻ x, returnExpMoment κ C β x ∂ξ := by rw [htsum_geom]

/-- **Kendall's Return-Time Geometric Ergodicity Theorem (Douc–Moulines–Priouret–Soulier)**:
let `κ : Kernel S S` be a Markov kernel on an arbitrary measurable space `S`, and suppose `C` is a
measurable set satisfying small-set Doeblin minorization `IsSmallSetDoeblinMinorized κ C ε ν` with
`0 < ε` and `0 < ν C`. If `1 < β` and `0 ≤ M_C` satisfy
`∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C` and `∀ x, returnExpMoment κ C β x < ⊤`,
then `κ` admits a unique invariant probability measure `π` and constants `δ > 1`, `ζ > 0`
(independent of `ξ`) such that for every initial probability measure `ξ : Measure S`,
`∑' k, ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
  ENNReal.ofReal ζ * ∫⁻ x, returnExpMoment κ C β x ∂ξ`. -/
theorem existsUnique_invariant_tsum_tvDist_le_of_returnExpMoment_smallSet
    {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C ε ν)
    (hνC : 0 < ν C) {β : ℝ} (hβ : 1 < β) {M_C : ℝ} (hM_C : 0 ≤ M_C)
    (hret_C : ∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C)
    (hret_fin : ∀ x : S, returnExpMoment κ C β x < ⊤) :
    ∃ π : Measure S,
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      ∃ δ > 1, ∃ ζ > 0, ∀ (ξ : Measure S) [IsProbabilityMeasure ξ],
        ∑' k : ℕ, ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
          ENNReal.ofReal ζ * ∫⁻ x, returnExpMoment κ C β x ∂ξ := by
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero hνC.ne'
  have : Nonempty S := ⟨x₀⟩
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hent_fin (x : S) : entryExpMoment κ C β x < ⊤ :=
    (entryExpMoment_le_returnExpMoment κ C hβ.le x).trans_lt (hret_fin x)
  set W : S → ℝ := fun x ↦ (entryExpMoment κ C β x).toReal
  have hWm : Measurable W := (measurable_entryExpMoment κ hC β).ennreal_toReal
  have hW1 (x : S) : 1 ≤ W x := by
    have hle := ENNReal.toReal_mono (hent_fin x).ne (one_le_entryExpMoment κ C hβ.le x)
    rwa [ENNReal.toReal_one] at hle
  have hW0 (x : S) : 0 ≤ W x := zero_le_one.trans (hW1 x)
  set γ : ℝ := β⁻¹
  set b₀ : ℝ := β⁻¹ * M_C
  have hγ0 : 0 ≤ γ := inv_nonneg.mpr hβ0.le
  have hγ1 : γ < 1 := inv_lt_one_of_one_lt₀ hβ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hb₀ : 0 ≤ b₀ := mul_nonneg hγ0 hM_C
  have hdrift1 := integrable_and_drift_toReal_entryExpMoment hC hβ hM_C hret_C hret_fin
  set K_s : ℝ := b₀ / (1 - γ)
  have hKs0 : 0 ≤ K_s := div_nonneg hb₀ h1γ.le
  set R : ℝ := 2 * K_s / (1 - γ) + 1
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (2 * R + 1)⁻¹ by positivity) hγ1
  set m₀ : ℕ := max m₁ 1
  have hm₀_ge1 : 1 ≤ m₀ := le_max_right m₁ 1
  have hm₀_pos : 0 < m₀ := hm₀_ge1
  have hrm : R / β ^ m₀ ≤ 1 / 2 := by
    have hγ_le : γ ^ m₀ ≤ γ ^ m₁ := pow_le_pow_of_le_one hγ0 hγ1.le (le_max_left m₁ 1)
    have hlt : γ ^ m₀ < (2 * R + 1)⁻¹ := hγ_le.trans_lt hm₁
    have hmul : R / β ^ m₀ = R * γ ^ m₀ := by rw [div_eq_mul_inv, ← inv_pow]
    rw [hmul]
    have hprod : R * (2 * R + 1)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left hlt.le hR0).trans hprod
  obtain ⟨α₀, hα₀, hmin_m₀⟩ :=
    isSmallSetDoeblinMinorized_pow_sublevel hC hε hmin hνC hβ.le hm₀_ge1 hrm hent_fin
  have hγm0 : 0 ≤ γ ^ m₀ := pow_nonneg hγ0 m₀
  have hγm1 : γ ^ m₀ < 1 := pow_lt_one₀ hγ0 hγ1 (by omega)
  have hR_lt : 2 * K_s / (1 - γ ^ m₀) < R := by
    have hγm_le : γ ^ m₀ ≤ γ := (pow_le_pow_of_le_one hγ0 hγ1.le hm₀_ge1).trans_eq (pow_one γ)
    have hdiv_le : 2 * K_s / (1 - γ ^ m₀) ≤ 2 * K_s / (1 - γ) :=
      div_le_div_of_nonneg_left (by positivity) h1γ (by linarith)
    exact hdiv_le.trans_lt (lt_add_one _)
  have hdrift_m₀ (x : S) : Integrable W ((κ ^ m₀) x) ∧
      ∫ y, W y ∂((κ ^ m₀) x) ≤ γ ^ m₀ * W x + K_s :=
    integrable_and_drift_pow hWm hW0 hγ0 hγ1 hb₀ hdrift1 x m₀
  obtain ⟨π, hπ_prob, hπ_m₀, hπ_uniq_m₀, hWπ, -, M₀, hM₀, r₀, ⟨hr₀0, hr₀1⟩, hgeom⟩ :=
    existsUnique_invariant_geometric_ergodic_of_drift_minorization
      (κ := κ ^ m₀) hWm hW0 hγm0 hγm1 hKs0 hR_lt hα₀ hdrift_m₀ hmin_m₀
  have hπ_inv : κ.Invariant π := by
    have hcomm : (κ ^ m₀) ∘ₖ κ = κ ∘ₖ (κ ^ m₀) := by
      calc (κ ^ m₀) ∘ₖ κ = (κ ^ m₀) ∘ₖ (κ ^ 1) := by rw [pow_one]
        _ = κ ^ (m₀ + 1) := (Kernel.pow_add κ m₀ 1).symm
        _ = κ ^ (1 + m₀) := by rw [add_comm]
        _ = (κ ^ 1) ∘ₖ (κ ^ m₀) := Kernel.pow_add κ 1 m₀
        _ = κ ∘ₖ (κ ^ m₀) := by rw [pow_one]
    have hinv_k : (κ ^ m₀).Invariant (κ ∘ₘ π) := by
      rw [Kernel.Invariant, Measure.comp_assoc, hcomm, ← Measure.comp_assoc, hπ_m₀.def]
    exact hπ_uniq_m₀ (κ ∘ₘ π) inferInstance hinv_k
  have hπ_uniq (π' : Measure S) (hprob' : IsProbabilityMeasure π') (hinv' : κ.Invariant π') :
      π' = π :=
    hπ_uniq_m₀ π' hprob' (hinv'.pow_comp m₀)
  have hm₀_real : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀_pos
  set r : ℝ := r₀ ^ ((m₀ : ℝ)⁻¹)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hr₀0 _
  have hr1 : r < 1 := Real.rpow_lt_one hr₀0.le hr₀1 (inv_pos.mpr hm₀_real)
  have hrm₀_eq : r ^ m₀ = r₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀0.le, inv_mul_cancel₀ hm₀_real.ne', Real.rpow_one]
  set M₁ : ℝ := 2 * M₀ * r₀⁻¹
  have hM₁ : 0 < M₁ := mul_pos (mul_pos zero_lt_two hM₀) (inv_pos.mpr hr₀0)
  have hpt_tv (x : S) (n : ℕ) :
      tvDist ((κ ^ n) x) π ≤ M₁ * r ^ n * (returnExpMoment κ C β x).toReal := by
    set q : ℕ := n / m₀
    set j : ℕ := n % m₀
    have hnj : n = j + m₀ * q := (Nat.mod_add_div n m₀).symm
    have hj_lt : j < m₀ := Nat.mod_lt n hm₀_pos
    have hWq : Integrable W ((κ ^ (m₀ * q)) x) :=
      (integrable_and_drift_pow hWm hW0 hγ0 hγ1 hb₀ hdrift1 x (m₀ * q)).1
    have htv_q : tvDist ((κ ^ (m₀ * q)) x) π ≤ M₀ * (1 + W x) * r₀ ^ q := by
      have h1W (y : S) : 1 ≤ 1 + W y := by linarith [hW0 y]
      have hle_w := tvDist_le_weightedTVDist h1W ((integrable_const 1).add hWq)
        ((integrable_const 1).add hWπ)
      have hgq := hgeom x q
      rw [← pow_mul] at hgq
      exact hle_w.trans hgq
    have hcomp_n : (κ ^ n) x = (κ ^ j) ∘ₘ ((κ ^ (m₀ * q)) x) := by
      rw [hnj, Kernel.pow_add κ j (m₀ * q), Kernel.comp_apply]
    have htv_n : tvDist ((κ ^ n) x) π ≤ tvDist ((κ ^ (m₀ * q)) x) π := by
      have huniv : ((κ ^ (m₀ * q)) x) univ = π univ := by rw [measure_univ, measure_univ]
      conv_lhs => rw [hcomp_n, ← hπ_inv.pow_comp j]
      exact tvDist_comp_le (κ ^ j) huniv
    have hrq_le : r₀ ^ q ≤ r₀⁻¹ * r ^ n := by
      have hn_le : n ≤ m₀ * (q + 1) := by rw [hnj, Nat.mul_succ]; omega
      have hpow_le : r ^ (m₀ * (q + 1)) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le hn_le
      calc r₀ ^ q = r₀⁻¹ * r₀ ^ (q + 1) := by
            rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr₀0.ne', one_mul]
        _ = r₀⁻¹ * r ^ (m₀ * (q + 1)) := by rw [← hrm₀_eq, pow_mul]
        _ ≤ r₀⁻¹ * r ^ n := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hr₀0.le)
    have h1W_ret : 1 + W x ≤ 2 * (returnExpMoment κ C β x).toReal := by
      have hW_le : W x ≤ (returnExpMoment κ C β x).toReal :=
        ENNReal.toReal_mono (hret_fin x).ne (entryExpMoment_le_returnExpMoment κ C hβ.le x)
      linarith [hW1 x]
    calc tvDist ((κ ^ n) x) π
        ≤ M₀ * (1 + W x) * r₀ ^ q := htv_n.trans htv_q
      _ ≤ M₀ * (2 * (returnExpMoment κ C β x).toReal) * (r₀⁻¹ * r ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1W_ret hM₀.le) hrq_le (pow_nonneg hr₀0.le q)
            (mul_nonneg hM₀.le (by positivity))
      _ = M₁ * r ^ n * (returnExpMoment κ C β x).toReal := by dsimp only [M₁]; ring
  exact ⟨π, hπ_prob, hπ_inv, hπ_uniq,
    tsum_tvDist_le_of_pointwise_geom hC hret_fin hM₁ hr0 hr1 hpt_tv⟩

/-- **Existence and uniqueness of the invariant probability measure** from finite exponential
return-time moments on an aperiodic `1`-step minorized small set `C`. -/
theorem existsUnique_invariant_of_returnExpMoment_smallSet
    {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C ε ν)
    (hνC : 0 < ν C) {β : ℝ} (hβ : 1 < β) {M_C : ℝ} (hM_C : 0 ≤ M_C)
    (hret_C : ∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C)
    (hret_fin : ∀ x : S, returnExpMoment κ C β x < ⊤) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, -⟩ :=
    existsUnique_invariant_tsum_tvDist_le_of_returnExpMoment_smallSet
      hC hε hmin hνC hβ hM_C hret_C hret_fin
  exact ⟨π, ⟨hπ_prob, hπ_inv⟩, fun π' ⟨h1, h2⟩ ↦ hπ_uniq π' h1 h2⟩

/-- **Kendall's geometric ergodicity series bound for a given invariant law `π`**: if `π` is any
`κ`-invariant probability measure under the return-moment and small-set minorization hypotheses,
there exist `δ > 1` and `ζ > 0` (independent of `ξ`) bounding the `δ ^ (k + 1)`-weighted
total-variation series for every initial probability measure `ξ`. -/
theorem tsum_tvDist_le_of_returnExpMoment_smallSet
    {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C ε ν)
    (hνC : 0 < ν C) {β : ℝ} (hβ : 1 < β) {M_C : ℝ} (hM_C : 0 ≤ M_C)
    (hret_C : ∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C)
    (hret_fin : ∀ x : S, returnExpMoment κ C β x < ⊤)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    ∃ δ > 1, ∃ ζ > 0, ∀ (ξ : Measure S) [IsProbabilityMeasure ξ],
      ∑' k : ℕ, ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
        ENNReal.ofReal ζ * ∫⁻ x, returnExpMoment κ C β x ∂ξ := by
  obtain ⟨π₀, -, -, hπ_uniq, δ, hδ, ζ, hζ, hbound⟩ :=
    existsUnique_invariant_tsum_tvDist_le_of_returnExpMoment_smallSet
      hC hε hmin hνC hβ hM_C hret_C hret_fin
  obtain rfl : π = π₀ := hπ_uniq π ‹_› hπ
  exact ⟨δ, hδ, ζ, hζ, hbound⟩

private lemma summable_and_tsum_real_of_ennreal_bound {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    {ζ : ℝ} (hζ : 0 < ζ) {I : ℝ≥0∞} (hI : I < ⊤)
    (hsum : ∑' k : ℕ, ENNReal.ofReal (a k) ≤ ENNReal.ofReal ζ * I) :
    Summable a ∧ (∑' k : ℕ, a k) ≤ ζ * I.toReal := by
  have hrhs_ne : ENNReal.ofReal ζ * I ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne
  have hne : (∑' k : ℕ, ENNReal.ofReal (a k)) ≠ ⊤ := ne_top_of_le_ne_top hrhs_ne hsum
  have hsumm : Summable a :=
    (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal (ha0 k)
  refine ⟨hsumm, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsumm] at hsum
  have htr := ENNReal.toReal_mono hrhs_ne hsum
  rwa [ENNReal.toReal_ofReal (tsum_nonneg ha0), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hζ.le] at htr

/-- **Real-valued `Summable` and `tsum` corollary of Kendall's theorem** for a given invariant
probability measure `π`: there exist `δ > 1` and `ζ > 0` (independent of `ξ`) such that for every
initial probability measure `ξ` with `∫⁻ x, returnExpMoment κ C β x ∂ξ < ⊤`, the real series
`fun k ↦ δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π` is summable with sum at most
`ζ * (∫⁻ x, returnExpMoment κ C β x ∂ξ).toReal`. -/
theorem summable_and_tsum_tvDist_le_of_returnExpMoment_smallSet
    {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C ε ν)
    (hνC : 0 < ν C) {β : ℝ} (hβ : 1 < β) {M_C : ℝ} (hM_C : 0 ≤ M_C)
    (hret_C : ∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C)
    (hret_fin : ∀ x : S, returnExpMoment κ C β x < ⊤)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    ∃ δ > 1, ∃ ζ > 0, ∀ (ξ : Measure S) [IsProbabilityMeasure ξ],
      ∫⁻ x, returnExpMoment κ C β x ∂ξ < ⊤ →
        Summable (fun k : ℕ ↦ δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ∧
        (∑' k : ℕ, δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
          ζ * (∫⁻ x, returnExpMoment κ C β x ∂ξ).toReal := by
  obtain ⟨δ, hδ, ζ, hζ, hbound⟩ :=
    tsum_tvDist_le_of_returnExpMoment_smallSet hC hε hmin hνC hβ hM_C hret_C hret_fin hπ
  have hδ0 : 0 ≤ δ := (zero_lt_one.trans hδ).le
  refine ⟨δ, hδ, ζ, hζ, fun ξ _ hI ↦ ?_⟩
  exact summable_and_tsum_real_of_ennreal_bound
    (fun k ↦ mul_nonneg (pow_nonneg hδ0 _) tvDist_nonneg) hζ hI (hbound ξ)

/-- **Combined existence, uniqueness, and real `Summable`/`tsum` corollary of Kendall's theorem**
with uniform constants `δ > 1` and `ζ > 0` independent of `ξ`. -/
theorem existsUnique_invariant_summable_tvDist_of_returnExpMoment_smallSet
    {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C ε ν)
    (hνC : 0 < ν C) {β : ℝ} (hβ : 1 < β) {M_C : ℝ} (hM_C : 0 ≤ M_C)
    (hret_C : ∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C)
    (hret_fin : ∀ x : S, returnExpMoment κ C β x < ⊤) :
    ∃ π : Measure S,
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      ∃ δ > 1, ∃ ζ > 0, ∀ (ξ : Measure S) [IsProbabilityMeasure ξ],
        ∫⁻ x, returnExpMoment κ C β x ∂ξ < ⊤ →
          Summable (fun k : ℕ ↦ δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ∧
          (∑' k : ℕ, δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
            ζ * (∫⁻ x, returnExpMoment κ C β x ∂ξ).toReal := by
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, -⟩ :=
    existsUnique_invariant_tsum_tvDist_le_of_returnExpMoment_smallSet
      hC hε hmin hνC hβ hM_C hret_C hret_fin
  obtain ⟨δ, hδ, ζ, hζ, hreal⟩ :=
    summable_and_tsum_tvDist_le_of_returnExpMoment_smallSet
      hC hε hmin hνC hβ hM_C hret_C hret_fin hπ_inv
  exact ⟨π, hπ_prob, hπ_inv, hπ_uniq, δ, hδ, ζ, hζ, hreal⟩

/-- **Stepwise geometric total-variation bound** from Kendall's theorem: for a `κ`-invariant
probability measure `π`, there exist `δ > 1` and `ζ > 0` (independent of `ξ`) such that whenever
`∫⁻ x, returnExpMoment κ C β x ∂ξ < ⊤`, every step `k : ℕ` satisfies
`tvDist (ξ.bind (κ ^ (k + 1))) π ≤
  ζ * (δ⁻¹) ^ (k + 1) * (∫⁻ x, returnExpMoment κ C β x ∂ξ).toReal`. -/
theorem tvDist_bind_pow_le_of_returnExpMoment_smallSet
    {κ : Kernel S S} [IsMarkovKernel κ] {C : Set S} (hC : MeasurableSet C)
    {ε : ℝ} (hε : 0 < ε) {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized κ C ε ν)
    (hνC : 0 < ν C) {β : ℝ} (hβ : 1 < β) {M_C : ℝ} (hM_C : 0 ≤ M_C)
    (hret_C : ∀ x ∈ C, returnExpMoment κ C β x ≤ ENNReal.ofReal M_C)
    (hret_fin : ∀ x : S, returnExpMoment κ C β x < ⊤)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    ∃ δ > 1, ∃ ζ > 0, ∀ (ξ : Measure S) [IsProbabilityMeasure ξ],
      ∫⁻ x, returnExpMoment κ C β x ∂ξ < ⊤ → ∀ k : ℕ,
        tvDist (ξ.bind (κ ^ (k + 1))) π ≤
          ζ * (δ⁻¹) ^ (k + 1) * (∫⁻ x, returnExpMoment κ C β x ∂ξ).toReal := by
  obtain ⟨δ, hδ, ζ, hζ, hreal⟩ :=
    summable_and_tsum_tvDist_le_of_returnExpMoment_smallSet
      hC hε hmin hνC hβ hM_C hret_C hret_fin hπ
  have hδ0 : 0 < δ := zero_lt_one.trans hδ
  refine ⟨δ, hδ, ζ, hζ, fun ξ _ hI k ↦ ?_⟩
  obtain ⟨hsumm, htsum⟩ := hreal ξ hI
  have hle_sum : δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π ≤
      ζ * (∫⁻ x, returnExpMoment κ C β x ∂ξ).toReal :=
    (hsumm.le_tsum k fun m _ ↦ mul_nonneg (pow_nonneg hδ0.le _) tvDist_nonneg).trans htsum
  have hmul := mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr (pow_nonneg hδ0.le (k + 1)))
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hδ0 (k + 1)).ne', one_mul, ← inv_pow] at hmul
  exact hmul.trans_eq (by ring)

end KendallTheorem

/-! ### 3. Two-State Positive and Sharpness Witnesses on `Bool` -/

section Witnesses

/-- Exact exponential return moment `returnExpMoment` at `false` for
`resetMixtureKernel (1 / 2) (Measure.dirac false)` on `Bool` with `C = {false}` and `β = 3 / 2`. -/
theorem returnExpMoment_resetMixtureKernel_bool_false :
    have : IsMarkovKernel (resetMixtureKernel (1 / 2) (Measure.dirac false)) :=
      isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) (Measure.dirac false)
    returnExpMoment (resetMixtureKernel (1 / 2) (Measure.dirac false))
        ({false} : Set Bool) (3 / 2) false =
      ENNReal.ofReal (3 / 2) := by
  let κ : Kernel Bool Bool := resetMixtureKernel (1 / 2) (Measure.dirac false)
  have : IsMarkovKernel κ :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) (Measure.dirac false)
  have hC : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
  change returnExpMoment κ {false} (3 / 2) false = ENNReal.ofReal (3 / 2)
  rw [returnExpMoment_eq_mul_lintegral_entryExpMoment κ hC (by norm_num : (0 : ℝ) < 3 / 2) false,
    show κ false = ENNReal.ofReal (1 - 1 / 2) • Measure.dirac false +
        ENNReal.ofReal (1 / 2) • Measure.dirac false from
      resetMixtureKernel_apply (1 / 2) (Measure.dirac false) false,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_entryExpMoment κ hC (3 / 2)),
    entryExpMoment_eq_one_of_mem κ hC (3 / 2) (mem_singleton false)]
  simp only [smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Exact exponential return moment `returnExpMoment` at `true` for
`resetMixtureKernel (1 / 2) (Measure.dirac false)` on `Bool` with `C = {false}` and `β = 3 / 2`,
strictly exceeding its value at `false`. -/
theorem returnExpMoment_resetMixtureKernel_bool_true :
    have : IsMarkovKernel (resetMixtureKernel (1 / 2) (Measure.dirac false)) :=
      isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) (Measure.dirac false)
    returnExpMoment (resetMixtureKernel (1 / 2) (Measure.dirac false))
        ({false} : Set Bool) (3 / 2) true =
      ENNReal.ofReal 3 := by
  let κ : Kernel Bool Bool := resetMixtureKernel (1 / 2) (Measure.dirac false)
  have : IsMarkovKernel κ :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) (Measure.dirac false)
  have hC : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
  change returnExpMoment κ {false} (3 / 2) true = ENNReal.ofReal 3
  have hcompl (y : Bool) : κ y ({false} : Set Bool)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    rw [show κ y = ENNReal.ofReal (1 - 1 / 2) • Measure.dirac y +
        ENNReal.ofReal (1 / 2) • Measure.dirac false from
      resetMixtureKernel_apply (1 / 2) (Measure.dirac false) y]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    cases y <;> simp
  have hfin : returnExpMoment κ {false} (3 / 2) true < ⊤ :=
    (returnExpMoment_le_of_forall_compl_le hC (q := 1 / 2) (β := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) hcompl true).trans_lt ENNReal.ofReal_lt_top
  have hbell := returnExpMoment_eq_mul_lintegral_entryExpMoment κ hC
    (by norm_num : (0 : ℝ) < 3 / 2) true
  rw [show κ true = ENNReal.ofReal (1 - 1 / 2) • Measure.dirac true +
        ENNReal.ofReal (1 / 2) • Measure.dirac false from
      resetMixtureKernel_apply (1 / 2) (Measure.dirac false) true,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_entryExpMoment κ hC (3 / 2)),
    lintegral_dirac' _ (measurable_entryExpMoment κ hC (3 / 2)),
    entryExpMoment_eq_one_of_mem κ hC (3 / 2) (mem_singleton false),
    entryExpMoment_eq_returnExpMoment_of_notMem κ hC (3 / 2) (by simp)]
    at hbell
  simp only [smul_eq_mul, mul_one] at hbell
  have htr := congrArg ENNReal.toReal hbell
  rw [ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at htr
  have hval : (returnExpMoment κ {false} (3 / 2) true).toReal = 3 := by linarith
  rw [← ENNReal.ofReal_toReal hfin.ne, hval]

/-- **Nontrivial positive witness on `Bool`**: `resetMixtureKernel (1 / 2) (Measure.dirac false)` on
`Bool` with `C = {false}`, `ε = 1 / 2`, `ν = Measure.dirac false`, `β = 3 / 2`, and `M_C = 3 / 2`
satisfies all hypotheses of Kendall's theorem with nonconstant `returnExpMoment`
(`3 / 2 ≠ 3`), and exhibits summable `δ ^ (k + 1)`-weighted total-variation convergence to its
unique invariant law `Measure.dirac false`. -/
theorem exists_kendall_geometric_ergodic_bool :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (C : Set Bool) (ν π : Measure Bool),
      MeasurableSet C ∧ C ≠ Set.univ ∧
      IsSmallSetDoeblinMinorized κ C (1 / 2) ν ∧ 0 < ν C ∧
      returnExpMoment κ C (3 / 2) false ≠ returnExpMoment κ C (3 / 2) true ∧
      (∀ x ∈ C, returnExpMoment κ C (3 / 2) x ≤ ENNReal.ofReal (3 / 2)) ∧
      (∀ x : Bool, returnExpMoment κ C (3 / 2) x < ⊤) ∧
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      ∃ δ > 1, ∃ ζ > 0, ∀ (ξ : Measure Bool) [IsProbabilityMeasure ξ],
        ∑' k : ℕ, ENNReal.ofReal (δ ^ (k + 1) * tvDist (ξ.bind (κ ^ (k + 1))) π) ≤
          ENNReal.ofReal ζ * ∫⁻ x, returnExpMoment κ C (3 / 2) x ∂ξ := by
  let κ : Kernel Bool Bool := resetMixtureKernel (1 / 2) (Measure.dirac false)
  have hmk : IsMarkovKernel κ :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) (Measure.dirac false)
  have hC : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
  have hC_ne_univ : ({false} : Set Bool) ≠ Set.univ := fun heq ↦ by
    have : true ∈ ({false} : Set Bool) := heq.symm ▸ mem_univ true
    simp at this
  have hmin : IsSmallSetDoeblinMinorized κ {false} (1 / 2) (Measure.dirac false) :=
    isSmallSetDoeblinMinorized_resetMixtureKernel (by norm_num) {false} (Measure.dirac false)
  have hνC : 0 < (Measure.dirac false : Measure Bool) {false} := by simp
  have hrf := returnExpMoment_resetMixtureKernel_bool_false
  have hrt := returnExpMoment_resetMixtureKernel_bool_true
  have hret_C : ∀ x ∈ ({false} : Set Bool),
      returnExpMoment κ {false} (3 / 2) x ≤ ENNReal.ofReal (3 / 2) := fun x hx ↦ by
    rw [mem_singleton_iff.mp hx]; exact hrf.le
  have hret_fin : ∀ x : Bool, returnExpMoment κ {false} (3 / 2) x < ⊤ := fun x ↦ by
    cases x
    · exact hrf.trans_lt ENNReal.ofReal_lt_top
    · exact hrt.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨π, hπ_prob, hπ_inv, -, δ, hδ, ζ, hζ, hbound⟩ :=
    existsUnique_invariant_tsum_tvDist_le_of_returnExpMoment_smallSet
      hC (by norm_num : (0 : ℝ) < 1 / 2) hmin hνC (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (0 : ℝ) ≤ 3 / 2) hret_C hret_fin
  refine ⟨κ, hmk, {false}, Measure.dirac false, π, hC, hC_ne_univ, hmin, hνC, ?_, hret_C, hret_fin,
    hπ_prob, hπ_inv, δ, hδ, ζ, hζ, hbound⟩
  rw [hrf, hrt]
  intro heq
  have htr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at htr
  norm_num at htr

/-- Exact exponential return moment of `swapBoolKernel` at `true` for `C = {false}` and `β = 2`. -/
theorem returnExpMoment_swapBoolKernel_true :
    returnExpMoment swapBoolKernel ({false} : Set Bool) 2 true = ENNReal.ofReal 2 := by
  have hC : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
  rw [returnExpMoment_eq_mul_lintegral_entryExpMoment swapBoolKernel hC zero_lt_two true,
    swapBoolKernel_apply, Bool.not_true,
    lintegral_dirac' _ (measurable_entryExpMoment swapBoolKernel hC 2),
    entryExpMoment_eq_one_of_mem swapBoolKernel hC 2 (mem_singleton false), mul_one]

/-- Exact exponential return moment of `swapBoolKernel` at `false` for `C = {false}` and `β = 2`. -/
theorem returnExpMoment_swapBoolKernel_false :
    returnExpMoment swapBoolKernel ({false} : Set Bool) 2 false = ENNReal.ofReal 4 := by
  have hC : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
  rw [returnExpMoment_eq_mul_lintegral_entryExpMoment swapBoolKernel hC zero_lt_two false,
    swapBoolKernel_apply, Bool.not_false,
    lintegral_dirac' _ (measurable_entryExpMoment swapBoolKernel hC 2),
    entryExpMoment_eq_returnExpMoment_of_notMem swapBoolKernel hC 2 (by simp),
    returnExpMoment_swapBoolKernel_true, ← ENNReal.ofReal_mul zero_le_two]
  norm_num

/-- **Sharpness of `0 < ν C` in Kendall's theorem**: on `Bool`, `swapBoolKernel` with
`C = {false}`, `ε = 1 > 0`, `ν = Measure.dirac true`, `β = 2 > 1`, and `M_C = 4 ≥ 0` satisfies
`IsSmallSetDoeblinMinorized swapBoolKernel C 1 ν`, `∀ x ∈ C, returnExpMoment ≤ ENNReal.ofReal 4`,
and `∀ x, returnExpMoment < ⊤`, violating only `0 < ν C` (`ν {false} = 0`); yet for every
probability measure `π` on `Bool` and every `δ > 1`, the weighted total-variation series from
`ξ = Measure.dirac false` diverges to `⊤` while `∫⁻ x, returnExpMoment ∂ξ = ENNReal.ofReal 4 < ⊤`.
-/
theorem not_kendall_ergodic_swapBoolKernel_of_measure_zero :
    MeasurableSet ({false} : Set Bool) ∧
      IsSmallSetDoeblinMinorized swapBoolKernel ({false} : Set Bool) 1 (Measure.dirac true) ∧
      (Measure.dirac true : Measure Bool) {false} = 0 ∧
      (∀ x ∈ ({false} : Set Bool),
        returnExpMoment swapBoolKernel {false} 2 x ≤ ENNReal.ofReal 4) ∧
      (∀ x : Bool, returnExpMoment swapBoolKernel {false} 2 x < ⊤) ∧
      ∫⁻ x, returnExpMoment swapBoolKernel {false} 2 x ∂(Measure.dirac false) < ⊤ ∧
      ∀ (π : Measure Bool) [IsProbabilityMeasure π], ∀ δ > (1 : ℝ),
        ∑' k : ℕ, ENNReal.ofReal
          (δ ^ (k + 1) * tvDist ((Measure.dirac false).bind (swapBoolKernel ^ (k + 1))) π) = ⊤ := by
  have hC : MeasurableSet ({false} : Set Bool) := measurableSet_singleton false
  have hmin : IsSmallSetDoeblinMinorized swapBoolKernel {false} 1 (Measure.dirac true) := by
    refine isSmallSetDoeblinMinorized_iff.mpr ⟨zero_le_one, inferInstance, fun x hx B _ ↦ ?_⟩
    rw [mem_singleton_iff.mp hx, swapBoolKernel_apply, Bool.not_false, ENNReal.ofReal_one, one_mul]
  have hν0 : (Measure.dirac true : Measure Bool) {false} = 0 := by simp
  have hret_C : ∀ x ∈ ({false} : Set Bool),
      returnExpMoment swapBoolKernel {false} 2 x ≤ ENNReal.ofReal 4 := fun x hx ↦ by
    rw [mem_singleton_iff.mp hx, returnExpMoment_swapBoolKernel_false]
  have hret_fin : ∀ x : Bool, returnExpMoment swapBoolKernel {false} 2 x < ⊤ := fun x ↦ by
    cases x
    · exact returnExpMoment_swapBoolKernel_false.trans_lt ENNReal.ofReal_lt_top
    · exact returnExpMoment_swapBoolKernel_true.trans_lt ENNReal.ofReal_lt_top
  have hint_fin : ∫⁻ x, returnExpMoment swapBoolKernel {false} 2 x ∂(Measure.dirac false) < ⊤ := by
    rw [lintegral_dirac' _ (measurable_returnExpMoment swapBoolKernel hC 2)]
    exact hret_fin false
  refine ⟨hC, hmin, hν0, hret_C, hret_fin, hint_fin, fun π _ δ hδ ↦ ?_⟩
  have hδ0 : 0 ≤ δ := (zero_lt_one.trans hδ).le
  have hpow_even (m : ℕ) : (swapBoolKernel ^ (2 * m)) false = Measure.dirac false := by
    induction m with
    | zero => simp [Kernel.one_def, Kernel.id_apply]
    | succ m ih =>
      rw [Nat.mul_succ, Kernel.pow_add swapBoolKernel (2 * m) 2,
        Kernel.pow_add swapBoolKernel 1 1, pow_one, Kernel.comp_apply, Kernel.comp_apply,
        swapBoolKernel_apply, Measure.dirac_bind swapBoolKernel.measurable,
        swapBoolKernel_apply, Bool.not_not,
        Measure.dirac_bind (swapBoolKernel ^ (2 * m)).measurable, ih]
  have hpow_odd (m : ℕ) : (swapBoolKernel ^ (2 * m + 1)) false = Measure.dirac true := by
    rw [add_comm (2 * m) 1, Kernel.pow_add swapBoolKernel 1 (2 * m), pow_one, Kernel.comp_apply,
      hpow_even m, Measure.dirac_bind swapBoolKernel.measurable, swapBoolKernel_apply,
      Bool.not_false]
  have htv_pair : 2 ≤ tvDist (Measure.dirac true) π + tvDist (Measure.dirac false) π := by
    have h2 : (2 : ℝ) ≤ tvDist (Measure.dirac true : Measure Bool) (Measure.dirac false) := by
      rw [tvDist_dirac_left]; simp [Measure.real]
    have htri := tvDist_triangle (Measure.dirac true) π (Measure.dirac false)
    rw [tvDist_comm π (Measure.dirac false)] at htri
    exact h2.trans htri
  by_contra hne_top
  have hsumm := (ENNReal.summable_toReal hne_top).congr fun k ↦
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hδ0 _) tvDist_nonneg)
  have htend0 := hsumm.tendsto_atTop_zero
  have htend_even : Tendsto (fun m : ℕ ↦
      δ ^ (2 * m + 1) * tvDist ((Measure.dirac false).bind (swapBoolKernel ^ (2 * m + 1))) π +
      δ ^ (2 * m + 2) * tvDist ((Measure.dirac false).bind (swapBoolKernel ^ (2 * m + 2))) π)
      atTop (𝓝 (0 + 0)) :=
    (htend0.comp (tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ 2 * m)) tendsto_id)).add
      (htend0.comp (tendsto_atTop_mono (fun m : ℕ ↦ (by omega : m ≤ 2 * m + 1)) tendsto_id))
  rw [add_zero] at htend_even
  have hge2 (m : ℕ) : (2 : ℝ) ≤
      δ ^ (2 * m + 1) * tvDist ((Measure.dirac false).bind (swapBoolKernel ^ (2 * m + 1))) π +
      δ ^ (2 * m + 2) * tvDist ((Measure.dirac false).bind (swapBoolKernel ^ (2 * m + 2))) π := by
    rw [Measure.dirac_bind (swapBoolKernel ^ (2 * m + 1)).measurable,
      Measure.dirac_bind (swapBoolKernel ^ (2 * m + 2)).measurable, hpow_odd m,
      show 2 * m + 2 = 2 * (m + 1) by omega, hpow_even (m + 1)]
    have h1 : 1 ≤ δ ^ (2 * m + 1) := one_le_pow₀ hδ.le
    have h2 : 1 ≤ δ ^ (2 * (m + 1)) := one_le_pow₀ hδ.le
    nlinarith [tvDist_nonneg (μ := Measure.dirac true) (ν := π),
      tvDist_nonneg (μ := Measure.dirac false) (ν := π)]
  linarith [ge_of_tendsto' htend_even hge2]

end Witnesses

end ProbabilityTheory
