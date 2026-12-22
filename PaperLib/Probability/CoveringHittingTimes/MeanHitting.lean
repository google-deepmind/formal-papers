module

public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Mean Hitting Times, First-Step Harmonicity, and the Commute Metric

This file develops the extended-real expectation theory of first entrance times, state-to-state
hitting times, and commute times for discrete-time homogeneous Markov kernels on general measurable
state spaces.

First, for any measurable `WithTop ℕ`-valued random variable `τ`, we express its `ℝ≥0∞`-valued
Lebesgue expectation as the layer-cake series of strict and non-strict integer tail measures and
derive the coarse-grained block tail bound with step size `m > 0`.

Second, for a Markov kernel `κ : Kernel S S`, we define the mean entrance time
`Kernel.meanSetHittingTime κ A x` of a target set `A ⊆ S` started from `x`, the state-to-state mean
hitting time `Kernel.meanHittingTime κ x y`, and the symmetrized commute time
`Kernel.commuteTime κ x y`, together with measurability in the starting state and disintegration
over arbitrary initial measures `ν` and `HasLaw` realizations.

Third, we establish the first-step Poisson boundary equations for `meanSetHittingTime`, the return
time bridge `κ.meanReturnTime x = 1 + ∫⁻ y, κ.meanHittingTime y x ∂(κ x)`, the minimal nonnegative
superharmonic characterization (`meanSetHittingTime_le_of_superharmonic`), uniqueness of bounded
(and finite-state accessible) solutions to the Poisson boundary-value problem, and an explicit
infinite-state counterexample (`exists_unbounded_poisson_solution_gt_meanSetHittingTime`).

Fourth, on state spaces with measurable singletons, we prove the strong-Markov hitting-time
triangle inequality `κ.meanHittingTime x z ≤ κ.meanHittingTime x y + κ.meanHittingTime y z` and
deduce that `Kernel.commuteTime κ` is a symmetric extended metric satisfying `2 ≤ κ.commuteTime x y`
for `x ≠ y`, together with sharp `[Nontrivial S]` witnesses attaining commute times `⊤` and `2`.

## Main declarations

* `MeasureTheory.enat_toENNReal_eq_encard_Iio`,
  `MeasureTheory.lintegral_toENNReal_eq_tsum_measure_gt`,
  `MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ`,
  `MeasureTheory.lintegral_toENNReal_le_mul_tsum_measure_ge_mul`: tail-sum expectation identities
  and block tail inequality for `WithTop ℕ`-valued random variables.
* `ProbabilityTheory.Kernel.meanSetHittingTime`: expected entrance time `𝔼_x[H_A]` into `A : Set S`.
* `ProbabilityTheory.Kernel.meanHittingTime`: expected hitting time `𝔼_x[H_{y}]` from `x` to `y`.
* `ProbabilityTheory.Kernel.commuteTime`: symmetrized commute time
  `κ.meanHittingTime x y + κ.meanHittingTime y x`.
* `ProbabilityTheory.Kernel.lintegral_hittingAfter_markovChainLaw_eq`,
  `ProbabilityTheory.HasLaw.lintegral_hittingAfter_eq`: mixture disintegration of expected entrance
  times under `markovChainLaw ν κ` and arbitrary `HasLaw` realizations.
* `ProbabilityTheory.Kernel.hittingAfter_one_eq_one_add_shift`,
  `ProbabilityTheory.Kernel.ae_eval_zero_mem_of_mem`,
  `ProbabilityTheory.Kernel.ae_eval_zero_eq_self`: one-step hitting-time shift identity and
  Dirac initial-coordinate almost-sure membership laws.
* `ProbabilityTheory.Kernel.meanSetHittingTime_eq_zero_of_mem`,
  `ProbabilityTheory.Kernel.meanSetHittingTime_eq_one_add_lintegral`,
  `ProbabilityTheory.Kernel.meanReturnTime_eq_one_add_lintegral_meanHittingTime`: first-step
  Poisson equations and return-time identity.
* `ProbabilityTheory.Kernel.meanSetHittingTime_le_of_superharmonic`,
  `ProbabilityTheory.Kernel.eq_meanSetHittingTime_of_bounded`,
  `ProbabilityTheory.Kernel.eq_meanSetHittingTime_of_finite`,
  `ProbabilityTheory.Kernel.exists_unbounded_poisson_solution_gt_meanSetHittingTime`: minimal
  nonnegative superharmonic characterization, uniqueness of bounded / finite-state Poisson
  solutions, and unbounded infinite-state non-uniqueness counterexample.
* `ProbabilityTheory.Kernel.meanHittingTime_triangle`,
  `ProbabilityTheory.Kernel.commuteTime_triangle`,
  `ProbabilityTheory.Kernel.two_le_commuteTime_of_ne`,
  `ProbabilityTheory.Kernel.exists_meanHittingTime_one_and_commuteTime_top`,
  `ProbabilityTheory.Kernel.exists_commuteTime_eq_two`: triangle inequalities, extended-metric laws,
  and `[Nontrivial S]` sharpness witnesses for `meanHittingTime` and `commuteTime`.

## References

* Tongseok Lim, *Axiomatic and Probabilistic Foundations for the Hodge-Theoretic Shapley Value*,
  arXiv:2106.15094 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Tail-sum expectation identities for `WithTop ℕ`-valued random variables -/

namespace MeasureTheory

/-- Every extended natural value `t : WithTop ℕ` cast to `ℝ≥0∞` equals the extended cardinality of
the strict lower integer ray `{k : ℕ | (k : WithTop ℕ) < t}`. -/
theorem enat_toENNReal_eq_encard_Iio (t : WithTop ℕ) :
    ENat.toENNReal t = ({k : ℕ | (k : WithTop ℕ) < t}.encard : ℝ≥0∞) := by
  induction t using WithTop.recTopCoe with
  | top =>
    have hset : {k : ℕ | (k : WithTop ℕ) < ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun k ↦ WithTop.coe_lt_top k
    rw [hset, Set.encard_univ, ENat.card_eq_top_of_infinite]
    rfl
  | coe n =>
    have hset : {k : ℕ | (k : WithTop ℕ) < (n : WithTop ℕ)} = {k : ℕ | k < n} :=
      Set.ext fun _ ↦ WithTop.coe_lt_coe
    have henc : ({k : ℕ | (k : WithTop ℕ) < (n : WithTop ℕ)}.encard : ℝ≥0∞) = (n : ℝ≥0∞) := by
      rw [hset, Set.Nat.encard_range]
      exact ENat.toENNReal_coe n
    exact (ENat.toENNReal_coe n).trans henc.symm

/-- **Strict tail-sum expectation formula.** For any measure `μ` and measurable random variable
`τ : Ω → WithTop ℕ`, the Lebesgue integral of `ENat.toENNReal ∘ τ` equals the series of strict
upper-tail measures `∑' k : ℕ, μ {ω | (k : WithTop ℕ) < τ ω}`. -/
theorem lintegral_toENNReal_eq_tsum_measure_gt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ∑' k : ℕ, μ {ω | (k : WithTop ℕ) < τ ω} := by
  simp_rw [enat_toENNReal_eq_encard_Iio]
  exact lintegral_encard_setOf_eq_tsum μ fun k ↦
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (k : WithTop ℕ))).preimage hτ

/-- **Non-strict successor tail-sum expectation formula.** For any measure `μ` and measurable
random variable `τ : Ω → WithTop ℕ`, the Lebesgue integral of `ENat.toENNReal ∘ τ` equals
`∑' k : ℕ, μ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω}`. -/
theorem lintegral_toENNReal_eq_tsum_measure_ge_succ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ = ∑' k : ℕ, μ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ τ ω} := by
  rw [lintegral_toENNReal_eq_tsum_measure_gt μ hτ]
  refine tsum_congr fun k ↦ congrArg μ ?_
  ext ω
  simp only [Set.mem_ofPred_eq]
  induction h : τ ω using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    exact WithTop.coe_lt_coe.trans (Nat.succ_le_iff.symm.trans WithTop.coe_le_coe.symm)

/-- **Block tail-sum upper bound.** For any measure `μ`, measurable `τ : Ω → WithTop ℕ`, and
positive block length `m > 0`, the Lebesgue integral of `ENat.toENNReal ∘ τ` is bounded above by
`(m : ℝ≥0∞) * ∑' k : ℕ, μ {ω | ((k * m : ℕ) : WithTop ℕ) ≤ τ ω}`. -/
theorem lintegral_toENNReal_le_mul_tsum_measure_ge_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {τ : Ω → WithTop ℕ} (hτ : Measurable τ) {m : ℕ} (hm : 0 < m) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≤
      (m : ℝ≥0∞) * ∑' k : ℕ, μ {ω | ((k * m : ℕ) : WithTop ℕ) ≤ τ ω} := by
  rw [lintegral_toENNReal_eq_tsum_measure_ge_succ μ hτ]
  let e : ℕ × Fin m ≃ ℕ :=
    { toFun := fun p ↦ p.1 * m + p.2.val
      invFun := fun n ↦ (n / m, ⟨n % m, Nat.mod_lt n hm⟩)
      left_inv := fun ⟨k, r, hr⟩ ↦ by
        have hmul : k * m + r = r + m * k := by rw [Nat.mul_comm, Nat.add_comm]
        ext
        · simp [hmul, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr]
        · simp [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      right_inv := fun n ↦ by simpa [Nat.mul_comm] using Nat.div_add_mod n m }
  rw [← e.tsum_eq (f := fun n ↦ μ {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω}),
    tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  rw [tsum_fintype]
  calc ∑ r : Fin m, μ {ω | ((e (k, r) + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
      ≤ ∑ _r : Fin m, μ {ω | ((k * m : ℕ) : WithTop ℕ) ≤ τ ω} :=
        Finset.sum_le_sum fun r _ ↦ measure_mono fun ω hω ↦ by
          have hle : k * m ≤ e (k, r) + 1 :=
            (Nat.le_add_right (k * m) r.val).trans (Nat.le_succ _)
          exact le_trans (WithTop.coe_le_coe.mpr hle) hω
    _ = (m : ℝ≥0∞) * μ {ω | ((k * m : ℕ) : WithTop ℕ) ≤ τ ω} := by simp

end MeasureTheory

/-! ### Mean hitting times and commute time of a Markov kernel -/

namespace ProbabilityTheory.Kernel

section Definitions

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- The **mean set hitting time** (expected first entrance time, allowing time zero) of a Markov
kernel `κ` into a target set `A : Set S` started from `x : S`, valued in `ℝ≥0∞`. Paths that never
enter `A` contribute `⊤`. -/
noncomputable def meanSetHittingTime (A : Set S) (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0)
    ∂markovChainLaw (Measure.dirac x) κ

/-- The **mean hitting time** `𝔼_x[H_{y}]` of state `y` started from `x` under `κ`, defined as the
mean entrance time into `{y}` starting at time zero. -/
noncomputable def meanHittingTime (x y : S) : ℝ≥0∞ :=
  κ.meanSetHittingTime {y} x

/-- The **commute time** `𝔼_x[H_{y}] + 𝔼_y[H_{x}]` between states `x` and `y` under `κ`. -/
noncomputable def commuteTime (x y : S) : ℝ≥0∞ :=
  κ.meanHittingTime x y + κ.meanHittingTime y x

/-- Definitional expansion of `meanSetHittingTime κ A x` as the Lebesgue integral of the coordinate
entrance time `Function.hittingAfter` under `markovChainLaw (Measure.dirac x) κ`. -/
theorem meanSetHittingTime_def (A : Set S) (x : S) :
    κ.meanSetHittingTime A x =
      ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0)
        ∂markovChainLaw (Measure.dirac x) κ :=
  (rfl)

/-- Definitional expansion of `meanHittingTime κ x y` as `meanSetHittingTime κ {y} x`. -/
theorem meanHittingTime_def (x y : S) : κ.meanHittingTime x y = κ.meanSetHittingTime {y} x :=
  (rfl)

/-- Definitional expansion of `commuteTime κ x y` as the sum of the two directed pairwise mean
hitting times `κ.meanHittingTime x y + κ.meanHittingTime y x`. -/
theorem commuteTime_def (x y : S) :
    κ.commuteTime x y = κ.meanHittingTime x y + κ.meanHittingTime y x := (rfl)

/-- The mean entrance time into the empty set is `⊤` from every starting state `x`. -/
@[simp, grind =]
theorem meanSetHittingTime_empty (x : S) : κ.meanSetHittingTime ∅ x = ⊤ := by
  have htop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top
  simp [meanSetHittingTime_def, htop]

/-- The mean entrance time into the entire state space `Set.univ` is `0` from every starting state
`x`. -/
@[simp, grind =]
theorem meanSetHittingTime_univ (x : S) : κ.meanSetHittingTime Set.univ x = 0 := by
  have hzero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero
  simp [meanSetHittingTime_def, hzero]

/-- The mean entrance time into a singleton `{y}` from `x` equals the pairwise mean hitting time
`κ.meanHittingTime x y`. -/
theorem meanSetHittingTime_singleton (x y : S) :
    κ.meanSetHittingTime {y} x = κ.meanHittingTime x y := (meanHittingTime_def κ x y).symm

/-- Expanding the target set can only decrease the mean entrance time. -/
theorem meanSetHittingTime_anti (x : S) : Antitone (fun A ↦ κ.meanSetHittingTime A x) :=
  fun _ _ hAB ↦ lintegral_mono fun ω ↦
    ENat.toENNReal_mono (Function.hittingAfter_set_antitone ω 0 hAB)

private lemma measurable_toENNReal_withTop :
    Measurable (fun t : WithTop ℕ ↦ ENat.toENNReal t) :=
  measurable_of_countable _

private lemma measurable_toENNReal_hittingAfter {A : Set S} (hA : MeasurableSet A) (m : ℕ) :
    Measurable fun ω : ℕ → S ↦ ENat.toENNReal (Function.hittingAfter ω A m) :=
  measurable_toENNReal_withTop.comp
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := m) hA).measurable'

/-- For a measurable target set `A`, the mean entrance time `x ↦ κ.meanSetHittingTime A x` is a
measurable function of the starting state. -/
@[fun_prop]
theorem measurable_meanSetHittingTime {A : Set S} (hA : MeasurableSet A) :
    Measurable (κ.meanSetHittingTime A) := by
  have heq : κ.meanSetHittingTime A = fun x ↦
      ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0) ∂κ.markovChainKernel x :=
    funext fun x ↦ by rw [meanSetHittingTime_def, markovChainKernel_apply]
  exact heq ▸ Measurable.lintegral_kernel (measurable_toENNReal_hittingAfter hA 0)

/-- On a state space with measurable singletons, the mean hitting time `x ↦ κ.meanHittingTime x y`
into any fixed target state `y` is measurable in `x`. -/
@[fun_prop]
theorem measurable_meanHittingTime_left [MeasurableSingletonClass S] (y : S) :
    Measurable (fun x ↦ κ.meanHittingTime x y) :=
  κ.measurable_meanSetHittingTime (measurableSet_singleton y)

/-- **Mixture disintegration of expected entrance times.** Under `markovChainLaw ν κ` for an
arbitrary initial measure `ν`, the expected entrance time into a measurable set `A` is the integral
of `κ.meanSetHittingTime A` against `ν`. -/
theorem lintegral_hittingAfter_markovChainLaw_eq (ν : Measure S) {A : Set S}
    (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0) ∂markovChainLaw ν κ =
      ∫⁻ x, κ.meanSetHittingTime A x ∂ν := by
  rw [Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable
      (measurable_toENNReal_hittingAfter hA 0).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [markovChainKernel_apply, meanSetHittingTime_def]

end Definitions

end ProbabilityTheory.Kernel

namespace ProbabilityTheory.HasLaw

/-- **Process-level expected entrance time.** For any stochastic process `X : ℕ → Ω → S` on a
measure space `(Ω, P)` whose trajectory has law `markovChainLaw ν κ`, the expected entrance time
into a measurable set `A` equals `∫⁻ x, κ.meanSetHittingTime A x ∂ν`. -/
theorem lintegral_hittingAfter_eq {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S} {P : Measure Ω} {X : ℕ → Ω → S}
    (hX : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) P) {A : Set S} (hA : MeasurableSet A) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (X · ω) A 0) ∂P =
      ∫⁻ x, κ.meanSetHittingTime A x ∂ν := by
  have hmeas : Measurable fun w : ℕ → S ↦
      ENat.toENNReal (Function.hittingAfter w A 0) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  have hmap := MeasureTheory.lintegral_map' (μ := P)
    (f := fun w : ℕ → S ↦ ENat.toENNReal (Function.hittingAfter w A 0))
    (g := fun ω n ↦ X n ω) hmeas.aemeasurable hX.aemeasurable
  rw [hX.map_eq] at hmap
  exact hmap.symm.trans (κ.lintegral_hittingAfter_markovChainLaw_eq ν hA)

end ProbabilityTheory.HasLaw

/-! ### First-step Poisson equation, return-time bridge, and superharmonic minimality -/

namespace ProbabilityTheory.Kernel

section PathIdentities

private lemma toENNReal_withTop_zero : ENat.toENNReal (0 : WithTop ℕ) = 0 := ENat.toENNReal_zero

private lemma toENNReal_withTop_top : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top

/-- **One-step hitting-time shift identity.** The first hitting time of `A` after time `1` along
a trajectory `ω` equals `1` plus the first hitting time of `A` after time `0` along `shift S ω`. -/
theorem hittingAfter_one_eq_one_add_shift {S : Type*} (A : Set S) (ω : ℕ → S) :
    Function.hittingAfter ω A 1 =
      1 + Function.hittingAfter (shift S ω) A 0 := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  cases m with
  | zero =>
    have hL : ¬ Function.hittingAfter ω A 1 ≤ WithTop.some 0 := by
      rw [Function.hittingAfter_le_iff (t := 0)]
      rintro ⟨j, ⟨hj1, hj0⟩, -⟩
      omega
    have hR : ¬ (1 + Function.hittingAfter (shift S ω) A 0 ≤ WithTop.some 0) := by
      induction Function.hittingAfter (shift S ω) A 0 using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        intro hk
        have hk' : 1 + k ≤ 0 := WithTop.coe_le_coe.mp hk
        omega
    exact iff_of_false hL hR
  | succ k =>
    have hR : (1 + Function.hittingAfter (shift S ω) A 0 ≤ WithTop.some (k + 1)) ↔
        (Function.hittingAfter (shift S ω) A 0 ≤ WithTop.some k) := by
      induction Function.hittingAfter (shift S ω) A 0 using WithTop.recTopCoe with
      | top => simp
      | coe j =>
        exact WithTop.coe_le_coe.trans
          ((show 1 + j ≤ k + 1 ↔ j ≤ k by omega).trans WithTop.coe_le_coe.symm)
    refine Iff.trans ?_ hR.symm
    rw [Function.hittingAfter_le_iff (t := k + 1), Function.hittingAfter_le_iff (t := k)]
    constructor
    · rintro ⟨j, ⟨hj1, hjk⟩, hjA⟩
      refine ⟨j - 1, ⟨Nat.zero_le _, by omega⟩, ?_⟩
      simpa [shift_apply, Nat.sub_add_cancel hj1] using hjA
    · rintro ⟨j, ⟨_, hjk⟩, hjA⟩
      refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
      simpa [shift_apply] using hjA

private lemma hittingAfter_zero_eq_hittingAfter_one_of_notMem {S : Type*} {A : Set S} {ω : ℕ → S}
    (hω : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = Function.hittingAfter ω A 1 := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro m
  rw [Function.hittingAfter_le_iff (t := m), Function.hittingAfter_le_iff (t := m)]
  constructor
  · rintro ⟨j, ⟨_, hjm⟩, hjA⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd hjA hω
    · exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩
  · rintro ⟨j, ⟨_, hjm⟩, hjA⟩
    exact ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩

private lemma iSup_min_nat (t : ℝ≥0∞) :
    (⨆ n : ℕ, min t (n : ℝ≥0∞)) = t := by
  apply le_antisymm
  · exact iSup_le fun n ↦ min_le_left t _
  · rcases eq_or_ne t ⊤ with rfl | ht
    · rw [top_le_iff, iSup_eq_top]
      intro b hb
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
      exact ⟨n, by rwa [min_eq_right le_top]⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ht
      exact le_iSup_of_le n (min_eq_left hn.le).ge

end PathIdentities

section PoissonAndMinimality

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- Under `markovChainLaw (Measure.dirac x) κ`, the initial coordinate almost surely belongs to
any measurable set `A` containing `x`. -/
theorem ae_eval_zero_mem_of_mem {A : Set S} (hA : MeasurableSet A) {x : S} (hx : x ∈ A) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 0 ∈ A := by
  rw [ae_iff]
  change markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → S ↦ ω 0) ⁻¹' Aᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) hA.compl,
    markovChainLaw_map_eval_zero, Measure.dirac_apply' x hA.compl]
  simp [hx]

/-- Under `markovChainLaw (Measure.dirac x) κ` on a space with measurable singletons, the
initial coordinate almost surely equals `x`. -/
theorem ae_eval_zero_eq_self [MeasurableSingletonClass S] (x : S) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 0 = x :=
  κ.ae_eval_zero_mem_of_mem (measurableSet_singleton x) rfl

private lemma ae_eval_zero_notMem_of_notMem {A : Set S} (hA : MeasurableSet A) {x : S}
    (hx : x ∉ A) : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 0 ∉ A := by
  simpa using κ.ae_eval_zero_mem_of_mem hA.compl hx

private lemma lintegral_hittingAfter_one_eq {A : Set S} (hA : MeasurableSet A) (x : S) :
    ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 1)
        ∂markovChainLaw (Measure.dirac x) κ =
      1 + ∫⁻ y, κ.meanSetHittingTime A y ∂(κ x) := by
  have hshift_eq : ∀ ω : ℕ → S,
      ENat.toENNReal (Function.hittingAfter ω A 1) =
        1 + ENat.toENNReal (Function.hittingAfter ((shift S)^[1] ω) A 0) := fun ω ↦ by
    rw [Function.iterate_one, hittingAfter_one_eq_one_add_shift]
    exact (ENat.toENNReal_add 1 _).trans (by rw [ENat.toENNReal_one])
  simp_rw [hshift_eq]
  rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ, mul_one,
    ← MeasureTheory.lintegral_map (measurable_toENNReal_hittingAfter hA 0)
      (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    κ.lintegral_hittingAfter_markovChainLaw_eq (κ x) hA]

/-- **Poisson boundary condition.** Starting inside a measurable set `A`, the mean entrance time
into `A` is zero. -/
theorem meanSetHittingTime_eq_zero_of_mem {A : Set S} (hA : MeasurableSet A) {x : S}
    (hx : x ∈ A) : κ.meanSetHittingTime A x = 0 := by
  rw [meanSetHittingTime_def]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      ENat.toENNReal (Function.hittingAfter ω A 0) = 0 := by
    filter_upwards [κ.ae_eval_zero_mem_of_mem hA hx] with ω hω
    have h0 : Function.hittingAfter ω A 0 = 0 :=
      le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl hω)
    rw [h0, toENNReal_withTop_zero]
  simpa using lintegral_congr_ae hae

/-- **First-step Poisson equation for `meanSetHittingTime`.** Starting outside a measurable set `A`,
the mean entrance time equals one step plus the one-step transition expectation of
`κ.meanSetHittingTime A`. -/
theorem meanSetHittingTime_eq_one_add_lintegral {A : Set S} (hA : MeasurableSet A) {x : S}
    (hx : x ∉ A) :
    κ.meanSetHittingTime A x = 1 + ∫⁻ y, κ.meanSetHittingTime A y ∂(κ x) := by
  rw [meanSetHittingTime_def, ← κ.lintegral_hittingAfter_one_eq hA x]
  refine lintegral_congr_ae ?_
  filter_upwards [κ.ae_eval_zero_notMem_of_notMem hA hx] with ω hω
  rw [hittingAfter_zero_eq_hittingAfter_one_of_notMem hω]

/-- **First-step return-time bridge.** On a state space with measurable singletons, the mean return
time `κ.meanReturnTime x` equals one step plus the one-step expectation of the mean hitting time
back into `x`. -/
theorem meanReturnTime_eq_one_add_lintegral_meanHittingTime [MeasurableSingletonClass S] (x : S) :
    κ.meanReturnTime x = 1 + ∫⁻ y, κ.meanHittingTime y x ∂(κ x) := by
  rw [meanReturnTime_def, κ.lintegral_hittingAfter_one_eq (measurableSet_singleton x) x]
  rfl

private noncomputable def truncatedBellmanIntegrand (A : Set S) (g : S → ℝ≥0∞) (n : ℕ)
    (ω : ℕ → S) : ℝ≥0∞ :=
  min (ENat.toENNReal (Function.hittingAfter ω A 0)) (n : ℝ≥0∞) +
    {ω : ℕ → S | (n : WithTop ℕ) ≤ Function.hittingAfter ω A 0}.indicator
      (fun ω ↦ g (ω n)) ω

private lemma measurable_min_toENNReal {A : Set S} (hA : MeasurableSet A) (n : ℕ) :
    Measurable fun ω : ℕ → S ↦
      min (ENat.toENNReal (Function.hittingAfter ω A 0)) (n : ℝ≥0∞) :=
  (measurable_toENNReal_hittingAfter hA 0).min measurable_const

private lemma measurable_truncatedBellmanIntegrand {A : Set S} (hA : MeasurableSet A)
    {g : S → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (truncatedBellmanIntegrand A g n) := by
  have hτ : Measurable (fun ω : ℕ → S ↦ Function.hittingAfter ω A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  have hev : MeasurableSet {ω : ℕ → S | (n : WithTop ℕ) ≤ Function.hittingAfter ω A 0} :=
    (measurableSet_Ici : MeasurableSet (Set.Ici (n : WithTop ℕ))).preimage hτ
  exact (measurable_min_toENNReal hA n).add ((hg.comp (measurable_pi_apply n)).indicator hev)

private lemma lintegral_truncatedBellmanIntegrand_zero (A : Set S) {g : S → ℝ≥0∞}
    (hg : Measurable g) (x : S) :
    ∫⁻ ω, truncatedBellmanIntegrand A g 0 ω ∂markovChainLaw (Measure.dirac x) κ = g x := by
  have h0 : ∀ ω : ℕ → S, truncatedBellmanIntegrand A g 0 ω = g (ω 0) := fun ω ↦ by
    have hmem : ω ∈ {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω A 0} := by
      simp
    dsimp only [truncatedBellmanIntegrand]
    rw [Nat.cast_zero, min_eq_right zero_le, zero_add, Set.indicator_of_mem hmem]
  simp_rw [h0]
  rw [← MeasureTheory.lintegral_map hg (measurable_pi_apply 0), markovChainLaw_map_eval_zero,
    lintegral_dirac' x hg]

private lemma lintegral_truncatedBellmanIntegrand_succ_of_mem {A : Set S} (hA : MeasurableSet A)
    (g : S → ℝ≥0∞) (n : ℕ) {x : S} (hx : x ∈ A) :
    ∫⁻ ω, truncatedBellmanIntegrand A g (n + 1) ω ∂markovChainLaw (Measure.dirac x) κ = 0 := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      truncatedBellmanIntegrand A g (n + 1) ω = 0 := by
    filter_upwards [κ.ae_eval_zero_mem_of_mem hA hx] with ω hω
    have h0 : Function.hittingAfter ω A 0 = 0 :=
      le_bot_iff.mp (Function.hittingAfter_le_of_mem le_rfl hω)
    have hnot : ω ∉ {ω : ℕ → S |
        ((n + 1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω A 0} := by simp [h0]
    dsimp only [truncatedBellmanIntegrand]
    rw [Set.indicator_of_notMem hnot, h0, toENNReal_withTop_zero, min_eq_left zero_le, add_zero]
  simpa using lintegral_congr_ae hae

private lemma lintegral_truncatedBellmanIntegrand_succ_of_notMem {A : Set S} (hA : MeasurableSet A)
    {g : S → ℝ≥0∞} (hg : Measurable g) (n : ℕ) {x : S} (hx : x ∉ A) :
    ∫⁻ ω, truncatedBellmanIntegrand A g (n + 1) ω ∂markovChainLaw (Measure.dirac x) κ =
      1 + ∫⁻ y, (∫⁻ ω, truncatedBellmanIntegrand A g n ω ∂markovChainLaw (Measure.dirac y) κ)
        ∂(κ x) := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      truncatedBellmanIntegrand A g (n + 1) ω =
        1 + truncatedBellmanIntegrand A g n ((shift S)^[1] ω) := by
    filter_upwards [κ.ae_eval_zero_notMem_of_notMem hA hx] with ω hω
    set t : WithTop ℕ := Function.hittingAfter (shift S ω) A 0
    have hτ : Function.hittingAfter ω A 0 = 1 + t := by
      rw [hittingAfter_zero_eq_hittingAfter_one_of_notMem hω, hittingAfter_one_eq_one_add_shift]
    have hle_iff : (((n + 1 : ℕ) : WithTop ℕ) ≤ 1 + t) ↔ ((n : WithTop ℕ) ≤ t) := by
      induction t using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        exact WithTop.coe_le_coe.trans
          ((show n + 1 ≤ 1 + k ↔ n ≤ k by omega).trans WithTop.coe_le_coe.symm)
    have hmin_eq : min (ENat.toENNReal (Function.hittingAfter ω A 0))
        ((n + 1 : ℕ) : ℝ≥0∞) = 1 + min (ENat.toENNReal t) (n : ℝ≥0∞) := by
      have h1t : ENat.toENNReal ((1 : WithTop ℕ) + t) = 1 + ENat.toENNReal t :=
        (ENat.toENNReal_add 1 _).trans (by rw [ENat.toENNReal_one])
      rw [hτ, h1t, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ≥0∞) 1]
      rcases le_total (ENat.toENNReal t) (n : ℝ≥0∞) with htn | hnt
      · rw [min_eq_left htn, min_eq_left (add_le_add_right htn 1)]
      · rw [min_eq_right hnt, min_eq_right (add_le_add_right hnt 1)]
    have hind_eq : {ω' : ℕ → S |
          ((n + 1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω' A 0}.indicator
            (fun ω' ↦ g (ω' (n + 1))) ω =
        {ω' : ℕ → S | (n : WithTop ℕ) ≤ Function.hittingAfter ω' A 0}.indicator
          (fun ω' ↦ g (ω' n)) (shift S ω) := by
      have hmem_iff : ω ∈ {ω' : ℕ → S |
            ((n + 1 : ℕ) : WithTop ℕ) ≤ Function.hittingAfter ω' A 0} ↔
          (n : WithTop ℕ) ≤ t := by
        simpa only [Set.mem_ofPred_eq, hτ] using hle_iff
      by_cases h : (n : WithTop ℕ) ≤ t
      · rw [Set.indicator_of_mem (hmem_iff.mpr h), Set.indicator_of_mem h, shift_apply]
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp h), Set.indicator_of_notMem h]
    rw [Function.iterate_one]
    dsimp only [truncatedBellmanIntegrand]
    rw [hmin_eq, hind_eq, add_assoc]
  have hmeas := measurable_truncatedBellmanIntegrand hA hg n
  rw [lintegral_congr_ae hae, lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
    measure_univ, mul_one, ← MeasureTheory.lintegral_map hmeas (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hmeas.aemeasurable]
  exact congrArg (1 + ·) (lintegral_congr fun y ↦ by rw [markovChainKernel_apply])

/-- **Minimal nonnegative superharmonic characterization of `meanSetHittingTime`.** If a measurable
function `g : S → ℝ≥0∞` satisfies the first-step superharmonic inequality
`1 + ∫⁻ y, g y ∂(κ x) ≤ g x` outside a measurable target set `A`, then
`κ.meanSetHittingTime A x ≤ g x` for every `x : S`. -/
theorem meanSetHittingTime_le_of_superharmonic {A : Set S} (hA : MeasurableSet A) {g : S → ℝ≥0∞}
    (hg : Measurable g) (hstep : ∀ x ∉ A, 1 + ∫⁻ y, g y ∂(κ x) ≤ g x) (x : S) :
    κ.meanSetHittingTime A x ≤ g x := by
  have hbellman : ∀ (n : ℕ) (z : S),
      ∫⁻ ω, truncatedBellmanIntegrand A g n ω ∂markovChainLaw (Measure.dirac z) κ ≤ g z := by
    intro n z
    induction n generalizing z with
    | zero => exact (κ.lintegral_truncatedBellmanIntegrand_zero A hg z).le
    | succ n ih =>
      by_cases hz : z ∈ A
      · simp [κ.lintegral_truncatedBellmanIntegrand_succ_of_mem hA g n hz]
      · rw [κ.lintegral_truncatedBellmanIntegrand_succ_of_notMem hA hg n hz]
        exact (add_le_add_right (lintegral_mono ih) 1).trans (hstep z hz)
  rw [meanSetHittingTime_def]
  have hiSup : (fun ω : ℕ → S ↦ ENat.toENNReal (Function.hittingAfter ω A 0)) =
      fun ω ↦ ⨆ n : ℕ, min (ENat.toENNReal (Function.hittingAfter ω A 0)) (n : ℝ≥0∞) :=
    funext fun _ ↦ (iSup_min_nat _).symm
  rw [lintegral_congr (congrFun hiSup),
    lintegral_iSup (fun n ↦ measurable_min_toENNReal hA n)
      (fun i j hij ω ↦ min_le_min_left _ (Nat.cast_le.mpr hij))]
  exact iSup_le fun n ↦ (lintegral_mono fun _ ↦ le_self_add).trans (hbellman n x)

private lemma lintegral_truncatedBellmanIntegrand_eq {A : Set S} (hA : MeasurableSet A)
    {g : S → ℝ≥0∞} (hg : Measurable g) (hzero : ∀ x ∈ A, g x = 0)
    (heq : ∀ x ∉ A, g x = 1 + ∫⁻ y, g y ∂(κ x)) (n : ℕ) (x : S) :
    ∫⁻ ω, truncatedBellmanIntegrand A g n ω ∂markovChainLaw (Measure.dirac x) κ = g x := by
  induction n generalizing x with
  | zero => exact κ.lintegral_truncatedBellmanIntegrand_zero A hg x
  | succ n ih =>
    by_cases hx : x ∈ A
    · rw [κ.lintegral_truncatedBellmanIntegrand_succ_of_mem hA g n hx, hzero x hx]
    · rw [κ.lintegral_truncatedBellmanIntegrand_succ_of_notMem hA hg n hx]
      simp_rw [ih]
      exact (heq x hx).symm

/-- **Uniqueness of bounded solutions to the Poisson boundary-value problem.** If `g : S → ℝ≥0∞` is
measurable, uniformly bounded by `M ≠ ⊤`, vanishes on a measurable set `A`, satisfies the Poisson
equation `g x = 1 + ∫⁻ y, g y ∂(κ x)` outside `A`, and `A` is entered almost surely from every
starting state, then `g = κ.meanSetHittingTime A`. -/
theorem eq_meanSetHittingTime_of_bounded {A : Set S} (hA : MeasurableSet A) {g : S → ℝ≥0∞}
    (hg : Measurable g) {M : ℝ≥0∞} (hM : M ≠ ⊤) (hbdd : ∀ x, g x ≤ M)
    (hzero : ∀ x ∈ A, g x = 0) (heq : ∀ x ∉ A, g x = 1 + ∫⁻ y, g y ∂(κ x))
    (hhit : ∀ x, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      Function.hittingAfter ω A 0 ≠ ⊤)
    (x : S) : g x = κ.meanSetHittingTime A x := by
  apply le_antisymm
  · set P := markovChainLaw (Measure.dirac x) κ
    set τ : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω A 0
    have hτ : Measurable τ :=
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
    let E : ℕ → Set (ℕ → S) := fun n ↦ {ω | (n : WithTop ℕ) ≤ τ ω}
    have hEm : ∀ n, MeasurableSet (E n) :=
      fun n ↦ (measurableSet_Ici : MeasurableSet (Set.Ici (n : WithTop ℕ))).preimage hτ
    have hbound : ∀ n : ℕ, g x ≤ κ.meanSetHittingTime A x + M * P (E n) := fun n ↦ by
      rw [← κ.lintegral_truncatedBellmanIntegrand_eq hA hg hzero heq n x]
      have hmin_meas : Measurable fun ω : ℕ → S ↦ min (ENat.toENNReal (τ ω)) (n : ℝ≥0∞) :=
        measurable_min_toENNReal hA n
      change ∫⁻ ω, (min (ENat.toENNReal (τ ω)) (n : ℝ≥0∞) +
          (E n).indicator (fun ω ↦ g (ω n)) ω) ∂P ≤ _
      rw [lintegral_add_left hmin_meas, meanSetHittingTime_def]
      refine add_le_add (lintegral_mono fun ω ↦ min_le_left _ _) ?_
      calc ∫⁻ ω, (E n).indicator (fun ω ↦ g (ω n)) ω ∂P
          ≤ ∫⁻ ω, (E n).indicator (fun _ ↦ M) ω ∂P :=
            lintegral_mono fun ω ↦ Set.indicator_le_indicator (hbdd (ω n))
        _ = M * P (E n) := lintegral_indicator_const (hEm n) M
    have hInter : (⋂ n : ℕ, E n) = {ω | ¬ τ ω ≠ ⊤} := by
      ext ω
      simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, not_not]
      induction τ ω using WithTop.recTopCoe with
      | top => simp
      | coe k =>
        simp only [WithTop.coe_ne_top, iff_false, not_forall, not_le]
        exact ⟨k + 1, WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)⟩
    have hnull : P (⋂ n : ℕ, E n) = 0 := by
      rw [hInter]
      exact ae_iff.mp (hhit x)
    have hE_anti : Antitone E := fun i j hij ω hω ↦
      le_trans (WithTop.coe_le_coe.mpr hij) hω
    have htend : Filter.Tendsto (fun n ↦ κ.meanSetHittingTime A x + M * P (E n))
        Filter.atTop (nhds (κ.meanSetHittingTime A x)) := by
      have hP := tendsto_measure_iInter_atTop (fun n ↦ (hEm n).nullMeasurableSet) hE_anti
        ⟨0, measure_ne_top P (E 0)⟩
      rw [hnull] at hP
      have hMP : Filter.Tendsto (fun n ↦ M * P (E n)) Filter.atTop (nhds (M * 0)) :=
        ENNReal.Tendsto.const_mul hP (Or.inr hM)
      rw [mul_zero] at hMP
      simpa only [add_zero] using tendsto_const_nhds.add hMP
    exact ge_of_tendsto' htend hbound
  · exact κ.meanSetHittingTime_le_of_superharmonic hA hg (fun y hy ↦ (heq y hy).symm.le) x

/-- **Finite-state uniqueness of Poisson hitting solutions.** On a finite state space `S`, if a
measurable target set `A` is accessible with positive multi-step probability from every state, then
any finite-valued measurable function `g : S → ℝ≥0∞` vanishing on `A` and satisfying
`g x = 1 + ∫⁻ y, g y ∂(κ x)` outside `A` equals `κ.meanSetHittingTime A`. -/
theorem eq_meanSetHittingTime_of_finite [Finite S] {A : Set S} (hA : MeasurableSet A)
    {g : S → ℝ≥0∞} (hg : Measurable g) (hfin : ∀ x, g x ≠ ⊤)
    (hzero : ∀ x ∈ A, g x = 0) (heq : ∀ x ∉ A, g x = 1 + ∫⁻ y, g y ∂(κ x))
    (hreach : ∀ x, ∃ n, 0 < (κ ^ n) x A) (x : S) :
    g x = κ.meanSetHittingTime A x := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max g
  exact κ.eq_meanSetHittingTime_of_bounded hA hg (hfin x₀) hx₀ hzero heq
    (fun y ↦ κ.ae_hittingAfter_ne_top_of_finite hA hreach (Measure.dirac y)) x

end PoissonAndMinimality

/-- **Necessity of uniform boundedness for Poisson uniqueness on infinite state spaces.**
On `ℕ` with its discrete `σ`-algebra and absorbing target `{0}`, the Markov kernel `κ` with
`κ(0, {0}) = 1` and `κ(x, {0}) = κ(x, {x + 1}) = 2⁻¹` for `x ≠ 0` hits `{0}` almost surely from
every starting state with bounded mean hitting time `κ.meanSetHittingTime {0} 0 = 0` and
`κ.meanSetHittingTime {0} x = 2` for `x ≠ 0`. Nevertheless, the unbounded pointwise-finite profile
`g(0) = 0`, `g(x) = 2 + 2 ^ x` (`x ≠ 0`) satisfies the same Dirichlet-Poisson equations while
strictly exceeding `κ.meanSetHittingTime {0} x` for every `x ≠ 0`, with the truncated Bellman
remainder converging to `2 ^ x` rather than `0`. -/
theorem exists_unbounded_poisson_solution_gt_meanSetHittingTime :
    ∃ (κ : Kernel ℕ ℕ) (g : ℕ → ℝ≥0∞),
      IsMarkovKernel κ ∧ ∀ [IsMarkovKernel κ],
        κ 0 {0} = 1 ∧ (∀ x ≠ 0, κ x {0} = 2⁻¹ ∧ κ x {x + 1} = 2⁻¹) ∧
        Measurable g ∧ (∀ x, g x ≠ ⊤) ∧ g 0 = 0 ∧
        (∀ x ≠ 0, g x = 2 + (2 : ℝ≥0∞) ^ x) ∧
        (∀ x ≠ 0, g x = 1 + ∫⁻ y, g y ∂(κ x)) ∧
        (∀ x, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
          Function.hittingAfter ω {0} 0 ≠ ⊤) ∧
        κ.meanSetHittingTime {0} 0 = 0 ∧
        (∀ x ≠ 0, κ.meanSetHittingTime {0} x = 2) ∧
        (∀ x ≠ 0, κ.meanSetHittingTime {0} x < g x) ∧
        (∀ x ≠ 0, Filter.Tendsto (fun n : ℕ ↦
          ∫⁻ ω, {ω | (n : WithTop ℕ) ≤ Function.hittingAfter ω {0} 0}.indicator
            (fun ω ↦ g (ω n)) ω ∂markovChainLaw (Measure.dirac x) κ)
          Filter.atTop (nhds ((2 : ℝ≥0∞) ^ x))) := by
  let μ : ℕ → Measure ℕ := fun x ↦
    if x = 0 then Measure.dirac 0
    else (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (x + 1)
  let κ : Kernel ℕ ℕ := { toFun := μ, measurable' := measurable_of_countable μ }
  have htwo_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hinv_mul_two : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero htwo_ne_top
  have hhalves : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    simpa [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
  have hκ : IsMarkovKernel κ := ⟨fun x ↦ ⟨by
    change μ x Set.univ = 1
    by_cases hx : x = 0 <;> simp [μ, hx, hhalves]⟩⟩
  have hκ_ne : ∀ {x : ℕ}, x ≠ 0 →
      κ x = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (x + 1) :=
    fun {x} hx ↦ by simp [κ, μ, hx]
  have hlint : ∀ (f : ℕ → ℝ≥0∞) {x : ℕ}, x ≠ 0 →
      ∫⁻ y, f y ∂(κ x) = 2⁻¹ * f 0 + 2⁻¹ * f (x + 1) := fun f x hx ↦ by
    rw [hκ_ne hx, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable f),
      lintegral_dirac' _ (measurable_of_countable f), smul_eq_mul, smul_eq_mul]
  let g : ℕ → ℝ≥0∞ := fun x ↦ if x = 0 then 0 else 2 + (2 : ℝ≥0∞) ^ x
  have hg_ne : ∀ {x : ℕ}, x ≠ 0 → g x = 2 + (2 : ℝ≥0∞) ^ x := fun {x} hx ↦ by simp [g, hx]
  refine ⟨κ, g, hκ, fun {_} ↦ ?_⟩
  let h₀ : ℕ → ℝ≥0∞ := fun x ↦ if x = 0 then 0 else 2
  have hh₀_step : ∀ {x : ℕ}, x ≠ 0 → 1 + ∫⁻ y, h₀ y ∂(κ x) = h₀ x := fun {x} hx ↦ by
    rw [hlint h₀ hx]
    simp only [h₀, ↓reduceIte, mul_zero, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      hinv_mul_two, one_add_one_eq_two, hx]
  have hle_h₀ : ∀ x, κ.meanSetHittingTime {0} x ≤ h₀ x :=
    κ.meanSetHittingTime_le_of_superharmonic (measurableSet_singleton 0)
      (measurable_of_countable h₀) fun x hx ↦ (hh₀_step (Set.mem_singleton_iff.not.mp hx)).le
  have hhit : ∀ x, ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      Function.hittingAfter ω {0} 0 ≠ ⊤ := fun x ↦ by
    have hlt : κ.meanSetHittingTime {0} x < ⊤ :=
      (hle_h₀ x).trans_lt (by by_cases hx : x = 0 <;> simp [h₀, hx])
    filter_upwards [ae_lt_top (measurable_toENNReal_hittingAfter (measurableSet_singleton 0) 0)
      (κ.meanSetHittingTime_def {0} x ▸ hlt.ne)] with ω hω htop
    exact hω.ne (htop ▸ toENNReal_withTop_top)
  have hmean_eq : ∀ x, h₀ x = κ.meanSetHittingTime {0} x :=
    κ.eq_meanSetHittingTime_of_bounded (measurableSet_singleton 0) (measurable_of_countable h₀)
      htwo_ne_top (fun x ↦ by by_cases hx : x = 0 <;> simp [h₀, hx])
      (fun x hx ↦ by simp [h₀, Set.mem_singleton_iff.mp hx])
      (fun x hx ↦ (hh₀_step (Set.mem_singleton_iff.not.mp hx)).symm) hhit
  have hmean_two : ∀ x ≠ 0, κ.meanSetHittingTime {0} x = 2 := fun x hx ↦ by
    rw [← hmean_eq x]
    simp [h₀, hx]
  have hg_step : ∀ x ≠ 0, g x = 1 + ∫⁻ y, g y ∂(κ x) := fun x hx ↦ by
    rw [hlint g hx, hg_ne hx]
    have hgx1 : g (x + 1) = 2 * (1 + (2 : ℝ≥0∞) ^ x) := by
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ', mul_add,
        mul_one]
    rw [show g 0 = 0 from rfl, mul_zero, zero_add, hgx1, ← mul_assoc, hinv_mul_two, one_mul,
      ← add_assoc, one_add_one_eq_two]
  have hrem : ∀ x ≠ 0, Filter.Tendsto (fun n : ℕ ↦
      ∫⁻ ω, {ω | (n : WithTop ℕ) ≤ Function.hittingAfter ω {0} 0}.indicator
        (fun ω ↦ g (ω n)) ω ∂markovChainLaw (Measure.dirac x) κ)
      Filter.atTop (nhds ((2 : ℝ≥0∞) ^ x)) := fun x hx ↦ by
    let M : ℕ → ℝ≥0∞ := fun n ↦
      ∫⁻ ω, min (ENat.toENNReal (Function.hittingAfter ω {0} 0)) (n : ℝ≥0∞)
        ∂markovChainLaw (Measure.dirac x) κ
    let R : ℕ → ℝ≥0∞ := fun n ↦
      ∫⁻ ω, {ω | (n : WithTop ℕ) ≤ Function.hittingAfter ω {0} 0}.indicator
        (fun ω ↦ g (ω n)) ω ∂markovChainLaw (Measure.dirac x) κ
    have hMR : ∀ n, M n + R n = g x := fun n ↦ by
      rw [← lintegral_add_left (measurable_min_toENNReal (measurableSet_singleton 0) n)]
      exact κ.lintegral_truncatedBellmanIntegrand_eq (measurableSet_singleton 0)
        (measurable_of_countable g) (fun z hz ↦ by simp [g, Set.mem_singleton_iff.mp hz])
        (fun z hz ↦ hg_step z (Set.mem_singleton_iff.not.mp hz)) n x
    have hM_ne : ∀ n, M n ≠ ⊤ := fun n ↦
      ne_top_of_le_ne_top (hmean_two x hx ▸ htwo_ne_top)
        ((lintegral_mono fun _ ↦ min_le_left _ _).trans_eq (κ.meanSetHittingTime_def {0} x).symm)
    have hM_sup : (⨆ n, M n) = 2 := by
      rw [← lintegral_iSup (fun n ↦ measurable_min_toENNReal (measurableSet_singleton 0) n)
        (fun i j hij _ ↦ min_le_min_left _ (Nat.cast_le.mpr hij)),
        lintegral_congr fun _ ↦ iSup_min_nat _, ← κ.meanSetHittingTime_def]
      exact hmean_two x hx
    have hM_tend : Filter.Tendsto M Filter.atTop (nhds 2) :=
      hM_sup ▸ tendsto_atTop_iSup fun i j hij ↦
        lintegral_mono fun _ ↦ min_le_min_left _ (Nat.cast_le.mpr hij)
    have hsub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := g x)) hM_tend (Or.inr htwo_ne_top)
    have hlim : g x - 2 = (2 : ℝ≥0∞) ^ x := by
      rw [hg_ne hx, ENNReal.add_sub_cancel_left htwo_ne_top]
    have hfn : (fun n : ℕ ↦ g x - M n) = R := funext fun n ↦ by
      rw [← hMR n, ENNReal.add_sub_cancel_left (hM_ne n)]
    rwa [hlim, hfn] at hsub
  refine ⟨by simp [κ, μ], fun x hx ↦ by simp [hκ_ne hx], measurable_of_countable g, fun x ↦ ?_,
    rfl, fun x hx ↦ hg_ne hx, hg_step, hhit,
    κ.meanSetHittingTime_eq_zero_of_mem (measurableSet_singleton 0) rfl, hmean_two,
    fun x hx ↦ ?_, hrem⟩
  · by_cases hx : x = 0 <;> simp [g, hx, htwo_ne_top, ENNReal.pow_ne_top htwo_ne_top]
  · rw [hmean_two x hx, hg_ne hx]
    exact ENNReal.lt_add_right htwo_ne_top (pow_ne_zero x two_ne_zero)

/-! ### Triangle inequality and extended-metric properties of `commuteTime` -/

section CommuteSymm

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- Commute time is symmetric in its two state arguments. -/
theorem commuteTime_symm (x y : S) : κ.commuteTime x y = κ.commuteTime y x := by
  rw [commuteTime_def, commuteTime_def, add_comm]

end CommuteSymm

section CommuteMetric

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ]

/-- The mean hitting time from any state to itself is zero. -/
@[simp, grind =]
theorem meanHittingTime_self (x : S) : κ.meanHittingTime x x = 0 := by
  rw [meanHittingTime_def]
  exact κ.meanSetHittingTime_eq_zero_of_mem (measurableSet_singleton x) rfl

/-- Reaching a distinct state `y ≠ x` requires at least one transition step, so
`1 ≤ κ.meanHittingTime x y`. -/
theorem one_le_meanHittingTime_of_ne {x y : S} (hxy : x ≠ y) :
    1 ≤ κ.meanHittingTime x y := by
  rw [meanHittingTime_def,
    κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton y)
      (Set.mem_singleton_iff.not.mpr hxy)]
  exact le_self_add

/-- The mean hitting time `κ.meanHittingTime x y` vanishes if and only if `x = y`. -/
@[simp]
theorem meanHittingTime_eq_zero_iff {x y : S} : κ.meanHittingTime x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ κ.meanHittingTime_self x⟩
  by_contra hxy
  exact one_ne_zero (le_antisymm ((κ.one_le_meanHittingTime_of_ne hxy).trans_eq h) zero_le)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma hittingAfter_le_add_stoppedValue_shift (y z : S) {ω : ℕ → S}
    (hω : Function.hittingAfter ω {y} 0 ≠ ⊤) :
    Function.hittingAfter ω {z} 0 ≤
      Function.hittingAfter ω {y} 0 +
        Function.hittingAfter
          (stoppedValue (fun n ↦ (shift S)^[n]) (fun ω ↦ Function.hittingAfter ω {y} 0) ω)
          {z} 0 := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hω
  rw [← hn]
  set θω := stoppedValue (fun k ↦ (shift S)^[k]) (fun ω ↦ Function.hittingAfter ω {y} 0) ω
  have hθω : θω = (shift S)^[n] ω := by
    simp only [θω, stoppedValue, ← hn]
    rfl
  induction hm : Function.hittingAfter θω {z} 0 using WithTop.recTopCoe with
  | top => simp
  | coe m =>
    have hmem : θω m ∈ ({z} : Set S) := by
      have hne : Function.hittingAfter θω {z} 0 ≠ ⊤ := by simp [hm]
      have h := Function.hittingAfter_mem_of_ne_top hne
      rw [hm] at h
      exact h
    rw [hθω, shift_iterate_apply] at hmem
    refine (Function.hittingAfter_le_of_mem (Nat.zero_le (m + n)) hmem).trans_eq ?_
    exact congrArg Nat.cast (Nat.add_comm m n)

/-- **Triangle inequality for mean hitting times.** For any three states `x, y, z : S`,
`κ.meanHittingTime x z ≤ κ.meanHittingTime x y + κ.meanHittingTime y z`. -/
theorem meanHittingTime_triangle (x y z : S) :
    κ.meanHittingTime x z ≤ κ.meanHittingTime x y + κ.meanHittingTime y z := by
  set P := markovChainLaw (Measure.dirac x) κ
  set τy : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω {y} 0
  set τz : (ℕ → S) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω {z} 0
  have hE : MeasurableSet {ω : ℕ → S | τy ω ≠ ⊤} :=
    measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton y) 0
  by_cases hae : ∀ᵐ ω ∂P, τy ω ≠ ⊤
  · have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τy :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) (measurableSet_singleton y)
    have hθ : Measurable (stoppedValue (fun n ↦ (shift S)^[n]) τy) :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hσ.measurable'
    have hτz_meas : Measurable (fun w : ℕ → S ↦ ENat.toENNReal (τz w)) :=
      measurable_toENNReal_hittingAfter (measurableSet_singleton z) 0
    have hτy_meas : Measurable (fun w : ℕ → S ↦ ENat.toENNReal (τy w)) :=
      measurable_toENNReal_hittingAfter (measurableSet_singleton y) 0
    have hpoint : ∀ᵐ ω ∂P, ENat.toENNReal (τz ω) ≤
        ENat.toENNReal (τy ω) +
          ENat.toENNReal (τz (stoppedValue (fun n ↦ (shift S)^[n]) τy ω)) := by
      filter_upwards [hae] with ω hω
      exact (ENat.toENNReal_mono (hittingAfter_le_add_stoppedValue_shift y z hω)).trans_eq
        (ENat.toENNReal_add _ _)
    have hlaw := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
      (Measure.dirac x) κ hσ MeasurableSet.univ (y := y) fun ω hω ↦
        Set.mem_singleton_iff.mp (Function.hittingAfter_mem_of_ne_top hω.2)
    have hP1 : P (Set.univ ∩ {ω | τy ω ≠ ⊤}) = 1 :=
      Set.univ_inter _ ▸ (prob_compl_eq_zero_iff hE).mp (ae_iff.mp hae)
    have hrest : P.restrict (Set.univ ∩ {ω | τy ω ≠ ⊤}) = P :=
      Set.univ_inter _ ▸ Measure.restrict_eq_self_of_ae_mem hae
    rw [hP1, one_smul, hrest] at hlaw
    calc κ.meanHittingTime x z
        ≤ ∫⁻ ω, (ENat.toENNReal (τy ω) +
            ENat.toENNReal (τz (stoppedValue (fun n ↦ (shift S)^[n]) τy ω))) ∂P :=
          lintegral_mono_ae hpoint
      _ = κ.meanHittingTime x y +
            ∫⁻ ω, ENat.toENNReal (τz (stoppedValue (fun n ↦ (shift S)^[n]) τy ω)) ∂P := by
          rw [lintegral_add_left hτy_meas]
          rfl
      _ = κ.meanHittingTime x y + κ.meanHittingTime y z := by
          rw [← MeasureTheory.lintegral_map hτz_meas hθ, hlaw]
          rfl
  · have hpos : 0 < P {ω | τy ω ≠ ⊤}ᶜ := pos_iff_ne_zero.mpr (ae_iff.not.mp hae)
    have htop : κ.meanHittingTime x y = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞)
          = ∫⁻ ω, ({ω : ℕ → S | τy ω ≠ ⊤}ᶜ).indicator (fun _ ↦ (⊤ : ℝ≥0∞)) ω ∂P := by
              rw [lintegral_indicator_const hE.compl, ENNReal.top_mul hpos.ne']
        _ ≤ κ.meanHittingTime x y := lintegral_mono fun ω ↦ by
              by_cases hω : ω ∈ ({ω : ℕ → S | τy ω ≠ ⊤}ᶜ)
              · rw [Set.indicator_of_mem hω]
                simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hω
                change ⊤ ≤ ENat.toENNReal (τy ω)
                rw [hω, toENNReal_withTop_top]
              · rw [Set.indicator_of_notMem hω]
                exact zero_le
    simp [htop]

/-- The commute time from any state to itself is zero. -/
@[simp, grind =]
theorem commuteTime_self (x : S) : κ.commuteTime x x = 0 := by
  simp [commuteTime_def]

/-- **Triangle inequality for commute times.** For any three states `x, y, z : S`,
`κ.commuteTime x z ≤ κ.commuteTime x y + κ.commuteTime y z`. -/
theorem commuteTime_triangle (x y z : S) :
    κ.commuteTime x z ≤ κ.commuteTime x y + κ.commuteTime y z := by
  rw [commuteTime_def, commuteTime_def, commuteTime_def]
  calc κ.meanHittingTime x z + κ.meanHittingTime z x
      ≤ (κ.meanHittingTime x y + κ.meanHittingTime y z) +
          (κ.meanHittingTime z y + κ.meanHittingTime y x) :=
        add_le_add (κ.meanHittingTime_triangle x y z) (κ.meanHittingTime_triangle z y x)
    _ = (κ.meanHittingTime x y + κ.meanHittingTime y x) +
          (κ.meanHittingTime y z + κ.meanHittingTime z y) := by ac_rfl

/-- Any two distinct states `x ≠ y` have commute time at least `2`. -/
theorem two_le_commuteTime_of_ne {x y : S} (hxy : x ≠ y) :
    2 ≤ κ.commuteTime x y := by
  rw [commuteTime_def, ← one_add_one_eq_two]
  exact add_le_add (κ.one_le_meanHittingTime_of_ne hxy) (κ.one_le_meanHittingTime_of_ne hxy.symm)

/-- The commute time `κ.commuteTime x y` vanishes if and only if `x = y`. -/
@[simp]
theorem commuteTime_eq_zero_iff {x y : S} : κ.commuteTime x y = 0 ↔ x = y := by
  rw [commuteTime_def, add_eq_zero, meanHittingTime_eq_zero_iff, meanHittingTime_eq_zero_iff,
    eq_comm, and_self]

end CommuteMetric

section Witnesses

/-- **Asymmetric absorption witness.** On any nontrivial measurable state space with measurable
singletons, there exist a Markov kernel `κ` and distinct states `a ≠ b` such that
`κ.meanHittingTime a b = 1`, `κ.meanHittingTime b a = ⊤`, and `κ.commuteTime a b = ⊤`. -/
theorem exists_meanHittingTime_one_and_commuteTime_top (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (a b : S),
      a ≠ b ∧ κ.meanHittingTime a b = 1 ∧ κ.meanHittingTime b a = ⊤ ∧
        κ.commuteTime a b = ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let κ : Kernel S S := Kernel.const S (Measure.dirac b)
  have h1 : κ.meanHittingTime a b = 1 := by
    rw [meanHittingTime_def,
      κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton b)
        (Set.mem_singleton_iff.not.mpr hab),
      Kernel.const_apply, lintegral_dirac' b (κ.measurable_meanSetHittingTime
        (measurableSet_singleton b)),
      meanSetHittingTime_singleton, κ.meanHittingTime_self b, add_zero]
  have htop : κ.meanHittingTime b a = ⊤ := by
    have heq : κ.meanHittingTime b a = 1 + κ.meanHittingTime b a := by
      nth_rw 1 [meanHittingTime_def]
      rw [κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton a)
          (Set.mem_singleton_iff.not.mpr hab.symm),
        Kernel.const_apply,
        lintegral_dirac' b (κ.measurable_meanSetHittingTime (measurableSet_singleton a)),
        meanSetHittingTime_singleton]
    by_contra hfin
    exact zero_ne_one ((ENNReal.add_right_inj hfin).mp
      ((add_zero _).trans (heq.trans (add_comm _ _))))
  exact ⟨κ, inferInstance, a, b, hab, h1, htop, by simp [commuteTime_def, h1, htop]⟩

/-- **Sharp lower-bound witness for `commuteTime`.** On any nontrivial measurable state space with
measurable singletons, there exist a Markov kernel `κ` and distinct states `a ≠ b` attaining the
minimum possible commute time `κ.commuteTime a b = 2` (with `κ.meanHittingTime a b = 1` and
`κ.meanHittingTime b a = 1`). -/
theorem exists_commuteTime_eq_two (S : Type*) [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nontrivial S] :
    ∃ (κ : Kernel S S) (_ : IsMarkovKernel κ) (a b : S),
      a ≠ b ∧ κ.meanHittingTime a b = 1 ∧ κ.meanHittingTime b a = 1 ∧
        κ.commuteTime a b = 2 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let f : S → S := fun z ↦ if z = a then b else a
  have hf : Measurable f :=
    Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
  let κ : Kernel S S := Kernel.deterministic f hf
  have hstep : ∀ {u v : S}, u ≠ v → f u = v → κ.meanHittingTime u v = 1 :=
    fun {u v} huv hfuv ↦ by
      rw [meanHittingTime_def,
        κ.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton v)
          (Set.mem_singleton_iff.not.mpr huv),
        Kernel.deterministic_apply,
        lintegral_dirac' (f u) (κ.measurable_meanSetHittingTime (measurableSet_singleton v)),
        meanSetHittingTime_singleton, hfuv, κ.meanHittingTime_self v, add_zero]
  have hab1 : κ.meanHittingTime a b = 1 := hstep hab (by simp [f])
  have hba1 : κ.meanHittingTime b a = 1 := hstep hab.symm (by simp [f, hab.symm])
  exact ⟨κ, inferInstance, a, b, hab, hab1, hba1,
    by rw [commuteTime_def, hab1, hba1, one_add_one_eq_two]⟩

end Witnesses

end ProbabilityTheory.Kernel

end
