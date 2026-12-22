module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Competing Exponential Clocks and Rubin's Infinite Clock Array

Memoryless race identities for finite families of independent exponential clocks and the countable
product clock array underlying Rubin's exponential embedding of reinforced discrete-time processes.

Given a finite index type `S` and positive rates `rate : S → ℝ`, the product law
`Measure.pi (fun v ↦ expMeasure (rate v))` models independent competing exponential clocks.
Conditioning on `expRaceWinnerSet v₀` and pairing with an independent replacement clock of rate
`r'`, the residual clock vector `expRaceResidual v₀` has sub-probability law equal to
`(rate v₀ / ∑ w, rate w)` times the updated product exponential law with rate `r'` at `v₀`.

Lifting this finite race identity to a product of countable exponential queues
`rubinClockMeasure rates` yields the one-step Rubin clock transition theorem
`rubinClockMeasure_restrict_map_advance`, together with almost-sure positivity, non-tying of
cross-coordinate partial sums, explosion-time summability under `Summable (fun k ↦ (rates v k)⁻¹)`,
and almost-sure distinctness of total explosion times across distinct coordinates.

## Main declarations

- `ProbabilityTheory.lintegral_ofReal_expMeasure`: lower Lebesgue integral of a positive-rate
  exponential distribution equals `ENNReal.ofReal r⁻¹`.
- `ProbabilityTheory.expRaceWinnerSet`, `ProbabilityTheory.expRaceResidual`,
  `ProbabilityTheory.expRace_restrict_prod_map_residual`,
  `ProbabilityTheory.expRace_measure_winnerSet`: finite competing exponential race event,
  residual map, memoryless post-race joint law, and exact winning probability.
- `ProbabilityTheory.ae_pos_pi_expMeasure`, `ProbabilityTheory.ae_ne_pi_expMeasure`,
  `ProbabilityTheory.ae_mem_iUnion_expRaceWinnerSet`: almost-sure positivity, absence of ties, and
  unique winner existence for finite exponential clock families.
- `ProbabilityTheory.rubinClockMeasure`, `ProbabilityTheory.isProbabilityMeasure_rubinClockMeasure`,
  `ProbabilityTheory.rubinClockWinsAt`, `ProbabilityTheory.ae_mem_iUnion_rubinClockWinsAt`,
  `ProbabilityTheory.rubinClockAdvance`, `ProbabilityTheory.rubinShiftRates`,
  `ProbabilityTheory.rubinClockMeasure_restrict_map_advance`: Rubin's infinite exponential clock
  array and its exact one-step memoryless queue-advance identity.
- `ProbabilityTheory.ae_pos_rubinClockMeasure`,
  `ProbabilityTheory.ae_partialSum_ne_rubinClockMeasure`,
  `ProbabilityTheory.ae_summable_rubinClockMeasure`,
  `ProbabilityTheory.ae_tsum_ne_tsum_rubinClockMeasure`: almost-sure positivity, absence of
  cross-coordinate partial-sum ties, explosion-time summability, and distinctness of total
  explosion times.

## References

* Dirk Erhard, Guilherme Reis, *Stochastic processes with competing reinforcements*,
  arXiv:2105.00880 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Expectation and memoryless tail identity for a single exponential clock -/

/-- The lower Lebesgue integral of `ENNReal.ofReal x` under an exponential law of positive rate `r`
equals `ENNReal.ofReal r⁻¹`. -/
theorem lintegral_ofReal_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal x ∂expMeasure r = ENNReal.ofReal r⁻¹ := by
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure r) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1
  have hnn : 0 ≤ᵐ[expMeasure r] fun x : ℝ ↦ x :=
    (TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx ↦ hx.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    TauCeti.Probability.integral_id_expMeasure hr]

private lemma expMeasure_Ioi_inter_sub_preimage {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    {B : Set ℝ} (hB : MeasurableSet B) :
    expMeasure r {x | t < x ∧ x - t ∈ B} =
      ENNReal.ofReal (Real.exp (-(r * t))) * expMeasure r B := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcond := congrArg (fun ν : Measure ℝ ↦ ν B)
    (TauCeti.Probability.map_sub_cond_expMeasure hr ht)
  rw [Measure.map_apply (by fun_prop) hB, cond_apply measurableSet_Ioi] at hcond
  have htail : expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r * t))) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hr t, ite_eq_left ht]
  have hpos : expMeasure r (Ioi t) ≠ 0 := by
    rw [htail]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hset : Ioi t ∩ (fun x : ℝ ↦ x - t) ⁻¹' B = {x | t < x ∧ x - t ∈ B} := rfl
  rw [hset] at hcond
  calc expMeasure r {x | t < x ∧ x - t ∈ B}
      = expMeasure r (Ioi t) * ((expMeasure r (Ioi t))⁻¹ *
          expMeasure r {x | t < x ∧ x - t ∈ B}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hpos (measure_ne_top _ _), one_mul]
    _ = ENNReal.ofReal (Real.exp (-(r * t))) * expMeasure r B := by rw [hcond, htail]

/-! ### 2. Finite competing exponential clocks -/

section FiniteRace

/-- The event on which coordinate `v₀` of a clock vector `x : S → ℝ` is strictly positive and
strictly smaller than every other coordinate `w ≠ v₀`. -/
def expRaceWinnerSet {S : Type*} (v₀ : S) : Set (S → ℝ) :=
  {x | 0 < x v₀ ∧ ∀ w, w ≠ v₀ → x v₀ < x w}

/-- Defining formula for `expRaceWinnerSet`. -/
theorem expRaceWinnerSet_def {S : Type*} (v₀ : S) :
    expRaceWinnerSet v₀ = {x | 0 < x v₀ ∧ ∀ w, w ≠ v₀ → x v₀ < x w} := by rfl

@[simp]
theorem mem_expRaceWinnerSet {S : Type*} {v₀ : S} {x : S → ℝ} :
    x ∈ expRaceWinnerSet v₀ ↔ 0 < x v₀ ∧ ∀ w, w ≠ v₀ → x v₀ < x w := by rfl

/-- Measurability of the winning race event `expRaceWinnerSet v₀` on a countable index type. -/
theorem measurableSet_expRaceWinnerSet {S : Type*} [Countable S] (v₀ : S) :
    MeasurableSet (expRaceWinnerSet v₀) := by
  have heq : expRaceWinnerSet v₀ =
      {x : S → ℝ | 0 < x v₀} ∩ ⋂ w : {w : S // w ≠ v₀}, {x : S → ℝ | x v₀ < x w.val} := by
    ext x; simp [expRaceWinnerSet]
  rw [heq]
  exact (measurableSet_lt measurable_const (measurable_pi_apply v₀)).inter
    (MeasurableSet.iInter fun w ↦
      measurableSet_lt (measurable_pi_apply v₀) (measurable_pi_apply w.val))

/-- Post-race residual clock configuration when `v₀` wins: coordinate `v₀` receives a fresh clock
`x'`, and every other coordinate `w ≠ v₀` retains its excess `x w - x v₀`. -/
def expRaceResidual {S : Type*} [DecidableEq S] (v₀ : S) (x : S → ℝ) (x' : ℝ) : S → ℝ :=
  Function.update (fun w ↦ x w - x v₀) v₀ x'

/-- Defining formula for `expRaceResidual`. -/
theorem expRaceResidual_def {S : Type*} [DecidableEq S] (v₀ : S) (x : S → ℝ) (x' : ℝ) :
    expRaceResidual v₀ x x' = Function.update (fun w ↦ x w - x v₀) v₀ x' := by rfl

@[simp]
theorem expRaceResidual_apply_self {S : Type*} [DecidableEq S] (v₀ : S) (x : S → ℝ) (x' : ℝ) :
    expRaceResidual v₀ x x' v₀ = x' := by simp [expRaceResidual]

@[simp]
theorem expRaceResidual_apply_of_ne {S : Type*} [DecidableEq S] (v₀ : S) (x : S → ℝ) (x' : ℝ)
    {w : S} (hw : w ≠ v₀) :
    expRaceResidual v₀ x x' w = x w - x v₀ := by simp [expRaceResidual, hw]

/-- Joint measurability of `expRaceResidual v₀`. -/
theorem measurable_expRaceResidual {S : Type*} [DecidableEq S] (v₀ : S) :
    Measurable fun p : (S → ℝ) × ℝ ↦ expRaceResidual v₀ p.1 p.2 := by
  rw [measurable_pi_iff]; intro w
  by_cases hw : w = v₀
  · subst hw; simpa [expRaceResidual] using measurable_snd
  · simp only [expRaceResidual_apply_of_ne v₀ _ _ hw]
    exact ((measurable_pi_apply w).comp measurable_fst).sub
      ((measurable_pi_apply v₀).comp measurable_fst)

/-- Under a finite product of exponential laws, every coordinate is almost surely positive. -/
theorem ae_pos_pi_expMeasure {S : Type*} [Fintype S] (rate : S → ℝ) :
    ∀ᵐ x ∂Measure.pi (fun v ↦ expMeasure (rate v)), ∀ v, 0 < x v := by
  have : ∀ v, SigmaFinite (expMeasure (rate v)) := fun v ↦ by
    rcases lt_or_ge 0 (rate v) with h | h
    · have := isProbabilityMeasure_expMeasure h; infer_instance
    · rw [expMeasure_of_nonpos h]; infer_instance
  exact ae_all_iff.mpr fun v ↦
    Measure.tendsto_eval_ae_ae.eventually (TauCeti.Probability.ae_pos_expMeasure (rate v))

/-- Under a finite product of positive-rate exponential laws, distinct coordinates almost surely
do not tie. -/
theorem ae_ne_pi_expMeasure {S : Type*} [Fintype S] {rate : S → ℝ}
    (hrate : ∀ v, 0 < rate v) {u v : S} (huv : u ≠ v) :
    ∀ᵐ x ∂Measure.pi (fun w ↦ expMeasure (rate w)), x u ≠ x v := by
  let _ : ∀ w, IsProbabilityMeasure (expMeasure (rate w)) :=
    fun w ↦ isProbabilityMeasure_expMeasure (hrate w)
  have hmp := TauCeti.measurePreserving_eval_pair (fun w ↦ expMeasure (rate w)) huv
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  have hpre : {x : S → ℝ | ¬ x u ≠ x v} = (fun x : S → ℝ ↦ (x u, x v)) ⁻¹' {p | p.1 = p.2} := by
    ext x; simp
  rw [hpre, ← Measure.map_apply hmp.measurable hdiag, hmp.map_eq, Measure.prod_apply hdiag]
  simp

/-- Under a nonempty finite product of positive-rate exponential laws, almost surely some
coordinate strictly wins the race. -/
theorem ae_mem_iUnion_expRaceWinnerSet {S : Type*} [Fintype S] [Nonempty S] {rate : S → ℝ}
    (hrate : ∀ v, 0 < rate v) :
    ∀ᵐ x ∂Measure.pi (fun w ↦ expMeasure (rate w)), x ∈ ⋃ v : S, expRaceWinnerSet v := by
  have hne : ∀ᵐ x ∂Measure.pi (fun w ↦ expMeasure (rate w)),
      ∀ u v : S, u ≠ v → x u ≠ x v := by
    simp_rw [ae_all_iff]; intro u v huv
    exact ae_ne_pi_expMeasure hrate huv
  filter_upwards [ae_pos_pi_expMeasure rate, hne] with x hxpos hxne
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  exact Set.mem_iUnion.mpr ⟨v₀, hxpos v₀, fun w hw ↦
    lt_of_le_of_ne (hv₀ w (Finset.mem_univ w)) (hxne v₀ w hw.symm)⟩

private lemma expRace_winner_inter_excess_box {S : Type*} [Fintype S] [DecidableEq S]
    {rate : S → ℝ} (hrate : ∀ v, 0 < rate v) (v₀ : S)
    {B : S → Set ℝ} (hB : ∀ w, MeasurableSet (B w)) :
    Measure.pi (fun w ↦ expMeasure (rate w))
        {x : S → ℝ | 0 < x v₀ ∧ ∀ w, w ≠ v₀ → x v₀ < x w ∧ x w - x v₀ ∈ B w} =
      ENNReal.ofReal (rate v₀ / ∑ w, rate w) *
        ∏ w ∈ Finset.univ.erase v₀, expMeasure (rate w) (B w) := by
  let _ : ∀ w, IsProbabilityMeasure (expMeasure (rate w)) :=
    fun w ↦ isProbabilityMeasure_expMeasure (hrate w)
  let S' := {w : S // w ≠ v₀}
  have hmp := TauCeti.measurePreserving_piSplitAt (fun w ↦ expMeasure (rate w)) v₀
  let E : Set (ℝ × (S' → ℝ)) :=
    {q | 0 < q.1 ∧ ∀ w : S', q.1 < q.2 w ∧ q.2 w - q.1 ∈ B w.val}
  have hEm : MeasurableSet E := by
    have heq : E = {q : ℝ × (S' → ℝ) | 0 < q.1} ∩
        ⋂ w : S', ({q | q.1 < q.2 w} ∩ {q | q.2 w - q.1 ∈ B w.val}) := by ext q; simp [E]
    rw [heq]
    refine (measurableSet_lt measurable_const measurable_fst).inter
      (MeasurableSet.iInter fun w ↦ ?_)
    have hw : Measurable fun q : ℝ × (S' → ℝ) ↦ q.2 w :=
      (measurable_pi_apply w).comp measurable_snd
    exact (measurableSet_lt measurable_fst hw).inter ((hw.sub measurable_fst) (hB w.val))
  have hpre : {x : S → ℝ | 0 < x v₀ ∧ ∀ w, w ≠ v₀ → x v₀ < x w ∧ x w - x v₀ ∈ B w} =
      MeasurableEquiv.piSplitAt v₀ (fun _ : S ↦ ℝ) ⁻¹' E := by
    ext x; simp [E, S', MeasurableEquiv.piSplitAt_apply]
  rw [hpre, ← Measure.map_apply hmp.measurable hEm, hmp.map_eq, Measure.prod_apply hEm]
  have hslice : ∀ᵐ t ∂expMeasure (rate v₀),
      Measure.pi (fun w : S' ↦ expMeasure (rate w.val)) (Prod.mk t ⁻¹' E) =
        ENNReal.ofReal (Real.exp (-((∑ w : S', rate w.val) * t))) *
          ∏ w : S', expMeasure (rate w.val) (B w.val) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (rate v₀)] with t ht
    have hbox : Prod.mk t ⁻¹' E =
        Set.univ.pi fun w : S' ↦ {z : ℝ | t < z ∧ z - t ∈ B w.val} := by ext y; simp [E, ht]
    rw [hbox, Measure.pi_pi]
    simp_rw [fun w : S' ↦ expMeasure_Ioi_inter_sub_preimage (hrate w.val) ht.le (hB w.val),
      Finset.prod_mul_distrib]
    congr 1
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
    congr 2; simp_rw [← neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [lintegral_congr_ae hslice, lintegral_mul_const _ (by fun_prop)]
  have hlt : -(∑ w : S', rate w.val) < rate v₀ := by
    linarith [hrate v₀, Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) ↦ (hrate (w : S').val).le]
  have hint := (TauCeti.Probability.integrable_exp_mul_expMeasure_iff (hrate v₀)).mpr hlt
  have hmgf := TauCeti.Probability.mgf_id_expMeasure (hrate v₀) hlt
  rw [ProbabilityTheory.mgf] at hmgf
  have hlint : ∫⁻ t, ENNReal.ofReal (Real.exp (-((∑ w : S', rate w.val) * t)))
      ∂expMeasure (rate v₀) =
      ENNReal.ofReal (rate v₀ / (rate v₀ + ∑ w : S', rate w.val)) := by
    simp_rw [← neg_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    congr 1; simpa [id_eq, sub_neg_eq_add] using hmgf
  have hsum_eq : rate v₀ + ∑ w : S', rate w.val = ∑ w : S, rate w := by
    rw [← Finset.sum_subtype (Finset.univ.erase v₀) (fun w ↦ by simp) rate,
      Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
  have hprod_eq : (∏ w : S', expMeasure (rate w.val) (B w.val)) =
      ∏ w ∈ Finset.univ.erase v₀, expMeasure (rate w) (B w) :=
    (Finset.prod_subtype (Finset.univ.erase v₀) (fun w ↦ by simp)
      (fun w ↦ expMeasure (rate w) (B w))).symm
  rw [hlint, hsum_eq, hprod_eq]

/-- **Memoryless exponential race identity.** Restricting a finite product of independent
exponential clocks of positive rates `rate` to `expRaceWinnerSet v₀`, pairing with an independent
clock of rate `r'`, and pushing forward along `expRaceResidual v₀` yields
`(rate v₀ / ∑ w, rate w)` times the product exponential measure with updated rate `r'` at `v₀`. -/
theorem expRace_restrict_prod_map_residual {S : Type*} [Fintype S] [DecidableEq S]
    {rate : S → ℝ} (hrate : ∀ v, 0 < rate v) (v₀ : S) {r' : ℝ} (hr' : 0 < r') :
    (((Measure.pi fun v ↦ expMeasure (rate v)).restrict (expRaceWinnerSet v₀)).prod
        (expMeasure r')).map (fun p ↦ expRaceResidual v₀ p.1 p.2) =
      ENNReal.ofReal (rate v₀ / ∑ w, rate w) •
        Measure.pi (fun w ↦ expMeasure (Function.update rate v₀ r' w)) := by
  let _ : ∀ v, IsProbabilityMeasure (expMeasure (rate v)) :=
    fun v ↦ isProbabilityMeasure_expMeasure (hrate v)
  let _ : IsProbabilityMeasure (expMeasure r') := isProbabilityMeasure_expMeasure hr'
  let _ : ∀ w, IsProbabilityMeasure (expMeasure (Function.update rate v₀ r' w)) := fun w ↦ by
    by_cases hw : w = v₀
    · subst hw; simpa using isProbabilityMeasure_expMeasure hr'
    · simpa [hw] using isProbabilityMeasure_expMeasure (hrate w)
  refine Measure.ext_pi fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_expRaceResidual v₀) (MeasurableSet.univ_pi hB),
    smul_apply, smul_eq_mul, Measure.pi_pi]
  have hpre : (fun p : (S → ℝ) × ℝ ↦ expRaceResidual v₀ p.1 p.2) ⁻¹' Set.univ.pi B =
      {x : S → ℝ | ∀ w, w ≠ v₀ → x w - x v₀ ∈ B w} ×ˢ B v₀ := by
    ext ⟨x, x'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨fun w hw ↦ by simpa [hw] using h w, by simpa using h v₀⟩, fun ⟨h1, h2⟩ w ↦ ?_⟩
    by_cases hw : w = v₀
    · subst hw; simpa using h2
    · simpa [hw] using h1 w hw
  have hAm : MeasurableSet {x : S → ℝ | ∀ w, w ≠ v₀ → x w - x v₀ ∈ B w} := by
    have heq : {x : S → ℝ | ∀ w, w ≠ v₀ → x w - x v₀ ∈ B w} =
        ⋂ w : {w : S // w ≠ v₀}, {x : S → ℝ | x w.val - x v₀ ∈ B w.val} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun w ↦
      ((measurable_pi_apply w.val).sub (measurable_pi_apply v₀)) (hB w.val)
  rw [hpre, Measure.prod_prod, Measure.restrict_apply hAm]
  have hinter : {x : S → ℝ | ∀ w, w ≠ v₀ → x w - x v₀ ∈ B w} ∩ expRaceWinnerSet v₀ =
      {x : S → ℝ | 0 < x v₀ ∧ ∀ w, w ≠ v₀ → x v₀ < x w ∧ x w - x v₀ ∈ B w} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_expRaceWinnerSet]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, fun w hw ↦ ⟨h3 w hw, h1 w hw⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun w hw ↦ (h2 w hw).2, h1, fun w hw ↦ (h2 w hw).1⟩⟩
  rw [hinter, expRace_winner_inter_excess_box hrate v₀ hB, mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun w ↦ expMeasure (Function.update rate v₀ r' w) (B w)) (Finset.mem_univ v₀), mul_comm]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun w hw ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

/-- **Winning probability in a finite exponential race.** Coordinate `v₀` wins the competing
exponential race with exact probability `rate v₀ / ∑ w, rate w`. -/
theorem expRace_measure_winnerSet {S : Type*} [Fintype S] {rate : S → ℝ}
    (hrate : ∀ v, 0 < rate v) (v₀ : S) :
    Measure.pi (fun v ↦ expMeasure (rate v)) (expRaceWinnerSet v₀) =
      ENNReal.ofReal (rate v₀ / ∑ w, rate w) := by
  classical
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let _ : ∀ w, IsProbabilityMeasure (expMeasure (Function.update rate v₀ 1 w)) := fun w ↦ by
    by_cases hw : w = v₀
    · subst hw; simpa using isProbabilityMeasure_expMeasure one_pos
    · simpa [hw] using isProbabilityMeasure_expMeasure (hrate w)
  have h := congrArg (fun ν : Measure (S → ℝ) ↦ ν Set.univ)
    (expRace_restrict_prod_map_residual hrate v₀ one_pos)
  rw [Measure.map_apply (measurable_expRaceResidual v₀) MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ, mul_one,
    smul_apply, measure_univ, smul_eq_mul, mul_one] at h
  exact h

end FiniteRace

/-! ### 3. Rubin's infinite exponential clock array -/

section RubinArray

/-- **Rubin's infinite exponential clock measure**: on `S → ℕ → ℝ`, each coordinate `v : S`
independently carries a sequence of independent exponential clocks of rates `rates v k`. -/
def rubinClockMeasure {S : Type*} [Fintype S] (rates : S → ℕ → ℝ) : Measure (S → ℕ → ℝ) :=
  Measure.pi fun v ↦ Measure.infinitePi fun k ↦ expMeasure (rates v k)

/-- Defining formula for `rubinClockMeasure`. -/
theorem rubinClockMeasure_def {S : Type*} [Fintype S] (rates : S → ℕ → ℝ) :
    rubinClockMeasure rates =
      Measure.pi fun v ↦ Measure.infinitePi fun k ↦ expMeasure (rates v k) := by rfl

/-- When all clock rates are positive, `rubinClockMeasure rates` is a probability measure. -/
theorem isProbabilityMeasure_rubinClockMeasure {S : Type*} [Fintype S] {rates : S → ℕ → ℝ}
    (hrates : ∀ v k, 0 < rates v k) :
    IsProbabilityMeasure (rubinClockMeasure rates) := by
  let _ : ∀ v k, IsProbabilityMeasure (expMeasure (rates v k)) :=
    fun v k ↦ isProbabilityMeasure_expMeasure (hrates v k)
  rw [rubinClockMeasure_def]; infer_instance

/-- The event on which coordinate `v₀`'s active `0`-th clock wins the exponential race at
step `0`. -/
def rubinClockWinsAt {S : Type*} (v₀ : S) : Set (S → ℕ → ℝ) :=
  {ω | 0 < ω v₀ 0 ∧ ∀ w, w ≠ v₀ → ω v₀ 0 < ω w 0}

/-- Defining formula for `rubinClockWinsAt`. -/
theorem rubinClockWinsAt_def {S : Type*} (v₀ : S) :
    rubinClockWinsAt v₀ = {ω | 0 < ω v₀ 0 ∧ ∀ w, w ≠ v₀ → ω v₀ 0 < ω w 0} := by rfl

@[simp]
theorem mem_rubinClockWinsAt {S : Type*} {v₀ : S} {ω : S → ℕ → ℝ} :
    ω ∈ rubinClockWinsAt v₀ ↔ 0 < ω v₀ 0 ∧ ∀ w, w ≠ v₀ → ω v₀ 0 < ω w 0 := by rfl

/-- Measurability of `rubinClockWinsAt v₀` on a countable index type. -/
theorem measurableSet_rubinClockWinsAt {S : Type*} [Countable S] (v₀ : S) :
    MeasurableSet (rubinClockWinsAt v₀) := by
  have heq : rubinClockWinsAt v₀ =
      (fun ω : S → ℕ → ℝ ↦ fun w ↦ ω w 0) ⁻¹' expRaceWinnerSet v₀ := rfl
  rw [heq]
  exact (measurable_pi_iff.mpr fun w ↦
    (measurable_pi_apply (0 : ℕ)).comp (measurable_pi_apply w))
      (measurableSet_expRaceWinnerSet v₀)

/-- One-step queue advance of Rubin's clock array when coordinate `v₀` wins: `v₀` shifts its clock
queue by one index (`k ↦ k + 1`), while every other coordinate `w ≠ v₀` subtracts `ω v₀ 0` from its
active `0`-th clock and leaves future clocks `k ≥ 1` untouched. -/
def rubinClockAdvance {S : Type*} [DecidableEq S] (v₀ : S) (ω : S → ℕ → ℝ) : S → ℕ → ℝ :=
  Function.update (fun w k ↦ if k = 0 then ω w 0 - ω v₀ 0 else ω w k)
    v₀ (fun k ↦ ω v₀ (k + 1))

/-- Defining formula for `rubinClockAdvance`. -/
theorem rubinClockAdvance_def {S : Type*} [DecidableEq S] (v₀ : S) (ω : S → ℕ → ℝ) :
    rubinClockAdvance v₀ ω =
      Function.update (fun w k ↦ if k = 0 then ω w 0 - ω v₀ 0 else ω w k)
        v₀ (fun k ↦ ω v₀ (k + 1)) := by rfl

@[simp]
theorem rubinClockAdvance_apply_self {S : Type*} [DecidableEq S] (v₀ : S) (ω : S → ℕ → ℝ)
    (k : ℕ) :
    rubinClockAdvance v₀ ω v₀ k = ω v₀ (k + 1) := by simp [rubinClockAdvance]

@[simp]
theorem rubinClockAdvance_apply_zero_of_ne {S : Type*} [DecidableEq S] (v₀ : S) (ω : S → ℕ → ℝ)
    {w : S} (hw : w ≠ v₀) :
    rubinClockAdvance v₀ ω w 0 = ω w 0 - ω v₀ 0 := by simp [rubinClockAdvance, hw]

@[simp]
theorem rubinClockAdvance_apply_succ_of_ne {S : Type*} [DecidableEq S] (v₀ : S) (ω : S → ℕ → ℝ)
    {w : S} (hw : w ≠ v₀) (k : ℕ) :
    rubinClockAdvance v₀ ω w (k + 1) = ω w (k + 1) := by simp [rubinClockAdvance, hw]

/-- Measurability of the queue-advance operator `rubinClockAdvance v₀`. -/
theorem measurable_rubinClockAdvance {S : Type*} [DecidableEq S] (v₀ : S) :
    Measurable (rubinClockAdvance v₀ : (S → ℕ → ℝ) → S → ℕ → ℝ) := by
  have evalMeas : ∀ (u : S) (j : ℕ), Measurable fun ω : S → ℕ → ℝ ↦ ω u j :=
    fun u j ↦ (measurable_pi_apply j).comp (measurable_pi_apply u)
  rw [measurable_pi_iff]; intro w; rw [measurable_pi_iff]; intro k
  by_cases hw : w = v₀
  · subst hw; simpa using evalMeas w (k + 1)
  · cases k with
    | zero =>
      have hfun : (fun ω : S → ℕ → ℝ ↦ rubinClockAdvance v₀ ω w 0) =
          fun ω ↦ ω w 0 - ω v₀ 0 := funext fun ω ↦ rubinClockAdvance_apply_zero_of_ne v₀ ω hw
      rw [hfun]
      exact (evalMeas w 0).sub (evalMeas v₀ 0)
    | succ k => simpa [hw] using evalMeas w (k + 1)

/-- Rate update when coordinate `v₀` advances its clock queue by one step. -/
def rubinShiftRates {S : Type*} [DecidableEq S] (rates : S → ℕ → ℝ) (v₀ : S) : S → ℕ → ℝ :=
  Function.update rates v₀ (fun k ↦ rates v₀ (k + 1))

/-- Defining formula for `rubinShiftRates`. -/
theorem rubinShiftRates_def {S : Type*} [DecidableEq S] (rates : S → ℕ → ℝ) (v₀ : S) :
    rubinShiftRates rates v₀ = Function.update rates v₀ (fun k ↦ rates v₀ (k + 1)) := by rfl

@[simp]
theorem rubinShiftRates_apply_self {S : Type*} [DecidableEq S] (rates : S → ℕ → ℝ) (v₀ : S)
    (k : ℕ) :
    rubinShiftRates rates v₀ v₀ k = rates v₀ (k + 1) := by simp [rubinShiftRates]

@[simp]
theorem rubinShiftRates_apply_of_ne {S : Type*} [DecidableEq S] (rates : S → ℕ → ℝ) (v₀ : S)
    {w : S} (hw : w ≠ v₀) (k : ℕ) :
    rubinShiftRates rates v₀ w k = rates w k := by simp [rubinShiftRates, hw]

private def natHeadTailEquiv : (ℕ → ℝ) ≃ᵐ ℝ × (ℕ → ℝ) where
  toFun seq := (seq 0, fun k ↦ seq (k + 1))
  invFun p k := Nat.casesOn k p.1 p.2
  left_inv seq := by funext k; cases k <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1))
  measurable_invFun := measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma measurePreserving_natHeadTail (P : ℕ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (P k)] :
    MeasurePreserving natHeadTailEquiv (Measure.infinitePi P)
      ((P 0).prod (Measure.infinitePi fun k ↦ P (k + 1))) := by
  refine ⟨natHeadTailEquiv.measurable, ?_⟩
  have hdisj : Disjoint (Set.range (fun _ : Unit ↦ (0 : ℕ))) (Set.range Nat.succ) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨⟩, rfl⟩ ⟨k, hk⟩; exact Nat.succ_ne_zero k hk
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp P Nat.succ_injective hdisj
  have hmp1 : MeasurePreserving (MeasurableEquiv.piUnique fun _ : Unit ↦ ℝ)
      ((Measure.infinitePi P).map fun x (_ : Unit) ↦ x 0) (P 0) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
    simpa [Function.comp_def] using Measure.infinitePi_map_eval P 0
  have hunit := hmp1.prod (MeasurePreserving.id (Measure.infinitePi fun k ↦ P (k + 1)))
  have hcomp : (Prod.map (MeasurableEquiv.piUnique fun _ : Unit ↦ ℝ) (id : (ℕ → ℝ) → ℕ → ℝ)) ∘
      (fun x : ℕ → ℝ ↦ (fun _ : Unit ↦ x 0, fun k ↦ x (k + 1))) = ⇑natHeadTailEquiv := rfl
  rw [← hcomp, ← Measure.map_map hunit.measurable (by fun_prop), hpair, hunit.map_eq]

private def rubinLayerSplitEquiv (S : Type*) : (S → ℕ → ℝ) ≃ᵐ (S → ℝ) × (S → ℕ → ℝ) where
  toFun ω := (fun w ↦ ω w 0, fun w k ↦ ω w (k + 1))
  invFun p w k := Nat.casesOn k (p.1 w) (p.2 w)
  left_inv ω := by funext w k; cases k <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun w ↦
      (measurable_pi_apply (0 : ℕ)).comp (measurable_pi_apply w)).prodMk
      (measurable_pi_iff.mpr fun w ↦ measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply (k + 1)).comp (measurable_pi_apply w))
  measurable_invFun := measurable_pi_iff.mpr fun w ↦ measurable_pi_iff.mpr fun k ↦ by
    cases k with
    | zero => exact (measurable_pi_apply w).comp measurable_fst
    | succ k => exact (measurable_pi_apply k).comp ((measurable_pi_apply w).comp measurable_snd)

private lemma measurePreserving_rubinLayerSplit {S : Type*} [Fintype S]
    {r : S → ℕ → ℝ} (hr : ∀ v k, 0 < r v k) :
    MeasurePreserving (rubinLayerSplitEquiv S) (rubinClockMeasure r)
      ((Measure.pi fun v ↦ expMeasure (r v 0)).prod
        (rubinClockMeasure fun v k ↦ r v (k + 1))) := by
  let _ : ∀ v k, IsProbabilityMeasure (expMeasure (r v k)) :=
    fun v k ↦ isProbabilityMeasure_expMeasure (hr v k)
  rw [rubinClockMeasure_def, rubinClockMeasure_def]
  have hmp_pi := measurePreserving_pi
    (fun v : S ↦ Measure.infinitePi fun k ↦ expMeasure (r v k))
    (fun v : S ↦ (expMeasure (r v 0)).prod (Measure.infinitePi fun k ↦ expMeasure (r v (k + 1))))
    fun v ↦ measurePreserving_natHeadTail (fun k ↦ expMeasure (r v k))
  have hcomp := (measurePreserving_arrowProdEquivProdArrow ℝ (ℕ → ℝ) S
    (fun v ↦ expMeasure (r v 0))
    (fun v ↦ Measure.infinitePi fun k ↦ expMeasure (r v (k + 1)))).comp hmp_pi
  exact hcomp.congr (rubinLayerSplitEquiv S).measurable (ae_of_all _ fun _ ↦ rfl)

/-- Under `rubinClockMeasure rates`, almost surely some coordinate strictly wins at step `0`. -/
theorem ae_mem_iUnion_rubinClockWinsAt {S : Type*} [Fintype S] [Nonempty S]
    {rates : S → ℕ → ℝ} (hrates : ∀ v k, 0 < rates v k) :
    ∀ᵐ ω ∂rubinClockMeasure rates, ω ∈ ⋃ v : S, rubinClockWinsAt v := by
  let _ : ∀ v k, IsProbabilityMeasure (expMeasure (rates v k)) :=
    fun v k ↦ isProbabilityMeasure_expMeasure (hrates v k)
  let _ : IsProbabilityMeasure (rubinClockMeasure fun v k ↦ rates v (k + 1)) :=
    isProbabilityMeasure_rubinClockMeasure fun v k ↦ hrates v (k + 1)
  have hmeas_head : Measurable (fun ω : S → ℕ → ℝ ↦ fun w ↦ ω w 0) :=
    measurable_pi_iff.mpr fun w ↦ (measurable_pi_apply 0).comp (measurable_pi_apply w)
  have hpi : (rubinClockMeasure rates).map (fun ω w ↦ ω w 0) =
      Measure.pi (fun w ↦ expMeasure (rates w 0)) := by
    have hfst : (fun ω : S → ℕ → ℝ ↦ fun w ↦ ω w 0) =
        Prod.fst ∘ rubinLayerSplitEquiv S := rfl
    rw [hfst, ← Measure.map_map measurable_fst (rubinLayerSplitEquiv S).measurable,
      (measurePreserving_rubinLayerSplit hrates).map_eq]
    exact Measure.fst_prod
  have hmp : MeasurePreserving (fun ω : S → ℕ → ℝ ↦ fun w ↦ ω w 0)
      (rubinClockMeasure rates) (Measure.pi fun w ↦ expMeasure (rates w 0)) := ⟨hmeas_head, hpi⟩
  exact (hmp.quasiMeasurePreserving.tendsto_ae.eventually
    (ae_mem_iUnion_expRaceWinnerSet fun w ↦ hrates w 0)).mono fun ω hω ↦ by simpa using hω

private lemma measurePreserving_extractZeroAt {S : Type*} [Fintype S] [DecidableEq S]
    {r : S → ℕ → ℝ} (hr : ∀ v k, 0 < r v k) (v₀ : S) :
    MeasurePreserving
      (fun z : S → ℕ → ℝ ↦ (z v₀ 0, Function.update z v₀ (fun k ↦ z v₀ (k + 1))))
      (rubinClockMeasure r)
      ((expMeasure (r v₀ 0)).prod (rubinClockMeasure (rubinShiftRates r v₀))) := by
  let _ : ∀ v k, IsProbabilityMeasure (expMeasure (r v k)) :=
    fun v k ↦ isProbabilityMeasure_expMeasure (hr v k)
  let _ : ∀ v k, IsProbabilityMeasure (expMeasure (rubinShiftRates r v₀ v k)) := fun v k ↦ by
    by_cases hv : v = v₀
    · rw [hv, rubinShiftRates_apply_self]; exact isProbabilityMeasure_expMeasure (hr v₀ (k + 1))
    · rw [rubinShiftRates_apply_of_ne _ _ hv]; exact isProbabilityMeasure_expMeasure (hr v k)
  let S' := {w : S // w ≠ v₀}
  let splitEquiv : (S → ℕ → ℝ) ≃ᵐ (ℕ → ℝ) × (S' → ℕ → ℝ) :=
    MeasurableEquiv.piSplitAt v₀ (fun _ : S ↦ ℕ → ℝ)
  have hmp_split1 : MeasurePreserving splitEquiv (rubinClockMeasure r)
      ((Measure.infinitePi fun k ↦ expMeasure (r v₀ k)).prod
        (Measure.pi fun w : S' ↦ Measure.infinitePi fun k ↦ expMeasure (r w.val k))) :=
    TauCeti.measurePreserving_piSplitAt _ v₀
  have hmp_split2 : MeasurePreserving splitEquiv (rubinClockMeasure (rubinShiftRates r v₀))
      ((Measure.infinitePi fun k ↦ expMeasure (r v₀ (k + 1))).prod
        (Measure.pi fun w : S' ↦ Measure.infinitePi fun k ↦ expMeasure (r w.val k))) := by
    have h := TauCeti.measurePreserving_piSplitAt
      (fun w ↦ Measure.infinitePi fun k ↦ expMeasure (rubinShiftRates r v₀ w k)) v₀
    have heq1 : (fun k ↦ expMeasure (rubinShiftRates r v₀ v₀ k)) =
        fun k ↦ expMeasure (r v₀ (k + 1)) := funext fun _ ↦ by simp
    have heq2 : (fun w : S' ↦ Measure.infinitePi fun k ↦
        expMeasure (rubinShiftRates r v₀ w.val k)) =
        fun w : S' ↦ Measure.infinitePi fun k ↦ expMeasure (r w.val k) :=
      funext fun w ↦ congrArg _ <| funext fun k ↦ by rw [rubinShiftRates_apply_of_ne _ _ w.property]
    change MeasurePreserving splitEquiv
      (Measure.pi fun w ↦ Measure.infinitePi fun k ↦ expMeasure (rubinShiftRates r v₀ w k)) _
    rw [← heq1, ← heq2]
    exact h
  have hcomp := ((MeasurePreserving.id (expMeasure (r v₀ 0))).prod
    (MeasurePreserving.symm splitEquiv hmp_split2)).comp
      ((MeasureTheory.measurePreserving_prodAssoc (expMeasure (r v₀ 0))
        (Measure.infinitePi fun k ↦ expMeasure (r v₀ (k + 1)))
        (Measure.pi fun w : S' ↦ Measure.infinitePi fun k ↦ expMeasure (r w.val k))).comp
        (((measurePreserving_natHeadTail _).prod (MeasurePreserving.id _)).comp hmp_split1))
  have evalMeas : ∀ (u : S) (j : ℕ), Measurable fun z : S → ℕ → ℝ ↦ z u j :=
    fun u j ↦ (measurable_pi_apply j).comp (measurable_pi_apply u)
  refine hcomp.congr ?_ (ae_of_all _ fun z ↦ ?_)
  · refine (evalMeas v₀ 0).prodMk (measurable_pi_iff.mpr fun w ↦ ?_)
    by_cases hw : w = v₀
    · subst hw; simp only [Function.update_self]
      exact measurable_pi_iff.mpr fun k ↦ evalMeas w (k + 1)
    · simp only [Function.update_of_ne hw]; exact measurable_pi_apply w
  · ext w k
    · simp [splitEquiv, S', MeasurableEquiv.piSplitAt_apply, natHeadTailEquiv]; rfl
    · dsimp only [Function.comp_apply]
      have hleft : (Prod.map id (⇑splitEquiv.symm)
          (MeasurableEquiv.prodAssoc (Prod.map (⇑natHeadTailEquiv) id (splitEquiv z)))).2 =
          splitEquiv.symm ((natHeadTailEquiv (splitEquiv z).1).2, (splitEquiv z).2) := rfl
      rw [hleft]
      by_cases hw : w = v₀
      · subst hw
        rw [Function.update_self, MeasurableEquiv.piSplitAt_symm_apply_self]
        simp [splitEquiv, S', MeasurableEquiv.piSplitAt_apply, natHeadTailEquiv]
      · rw [MeasurableEquiv.piSplitAt_symm_apply_ne _ _ _ hw, Function.update_of_ne hw]
        simp [splitEquiv, S', MeasurableEquiv.piSplitAt_apply]

/-- **One-step Rubin clock transition identity.** Restricting `rubinClockMeasure rates` to the
event `rubinClockWinsAt v₀` and pushing forward along `rubinClockAdvance v₀` yields
`(rates v₀ 0 / ∑ w, rates w 0)` times `rubinClockMeasure (rubinShiftRates rates v₀)`. -/
theorem rubinClockMeasure_restrict_map_advance {S : Type*} [Fintype S] [DecidableEq S]
    {rates : S → ℕ → ℝ} (hrates : ∀ v k, 0 < rates v k) (v₀ : S) :
    ((rubinClockMeasure rates).restrict (rubinClockWinsAt v₀)).map (rubinClockAdvance v₀) =
      ENNReal.ofReal (rates v₀ 0 / ∑ w, rates w 0) •
        rubinClockMeasure (rubinShiftRates rates v₀) := by
  let _ : ∀ v k, IsProbabilityMeasure (expMeasure (rates v k)) :=
    fun v k ↦ isProbabilityMeasure_expMeasure (hrates v k)
  have hrates' : ∀ v k, 0 < rubinShiftRates rates v₀ v k := fun v k ↦ by
    by_cases hv : v = v₀
    · rw [hv, rubinShiftRates_apply_self]; exact hrates v₀ (k + 1)
    · rw [rubinShiftRates_apply_of_ne _ _ hv]; exact hrates v k
  let _ : ∀ v k, IsProbabilityMeasure (expMeasure (rubinShiftRates rates v₀ v k)) :=
    fun v k ↦ isProbabilityMeasure_expMeasure (hrates' v k)
  let _ : IsProbabilityMeasure (rubinClockMeasure fun w k ↦ rates w (k + 1)) :=
    isProbabilityMeasure_rubinClockMeasure fun w k ↦ hrates w (k + 1)
  let P₀ := Measure.pi fun w : S ↦ expMeasure (rates w 0)
  let Q := expMeasure (rates v₀ 1)
  let R₂ := rubinClockMeasure fun w k ↦ rubinShiftRates rates v₀ w (k + 1)
  let _ : IsProbabilityMeasure R₂ :=
    isProbabilityMeasure_rubinClockMeasure fun w k ↦ hrates' w (k + 1)
  have h2 := measurePreserving_extractZeroAt (r := fun w k ↦ rates w (k + 1))
    (fun w k ↦ hrates w (k + 1)) v₀
  have h2_eq : rubinShiftRates (fun w k ↦ rates w (k + 1)) v₀ =
      fun w k ↦ rubinShiftRates rates v₀ w (k + 1) := by
    funext w k; by_cases hw : w = v₀ <;> simp [hw]
  rw [h2_eq] at h2
  have evalMeas : ∀ (u : S) (j : ℕ), Measurable fun ω : S → ℕ → ℝ ↦ ω u j :=
    fun u j ↦ (measurable_pi_apply j).comp (measurable_pi_apply u)
  let Φ : (S → ℕ → ℝ) → ((S → ℝ) × ℝ) × (S → ℕ → ℝ) := fun ω ↦
    (((fun w ↦ ω w 0), ω v₀ 1),
      Function.update (fun w k ↦ ω w (k + 1)) v₀ (fun k ↦ ω v₀ (k + 2)))
  have hΦ_meas : Measurable Φ :=
    ((measurable_pi_iff.mpr fun w ↦ evalMeas w 0).prodMk (evalMeas v₀ 1)).prodMk
      (measurable_pi_iff.mpr fun w ↦ measurable_pi_iff.mpr fun k ↦ by
        by_cases hw : w = v₀
        · subst hw; simpa using evalMeas w (k + 2)
        · simpa [hw] using evalMeas w (k + 1))
  have hmpΦ : MeasurePreserving Φ (rubinClockMeasure rates) ((P₀.prod Q).prod R₂) := by
    refine ((MeasureTheory.measurePreserving_prodAssoc P₀ Q R₂).symm.comp
      (((MeasurePreserving.id P₀).prod h2).comp (measurePreserving_rubinLayerSplit hrates))).congr
        hΦ_meas (ae_of_all _ fun ω ↦ ?_)
    ext w k <;> rfl
  let Ψ := (rubinLayerSplitEquiv S).symm
  have hmpΨ : MeasurePreserving Ψ
      ((Measure.pi fun w ↦ expMeasure (rubinShiftRates rates v₀ w 0)).prod R₂)
      (rubinClockMeasure (rubinShiftRates rates v₀)) :=
    MeasurePreserving.symm (rubinLayerSplitEquiv S) (measurePreserving_rubinLayerSplit hrates')
  let stepMap := Prod.map (fun p : (S → ℝ) × ℝ ↦ expRaceResidual v₀ p.1 p.2) (id : (S → ℕ → ℝ) → _)
  have hstep_meas : Measurable stepMap := (measurable_expRaceResidual v₀).prodMap measurable_id
  have hadv : (rubinClockAdvance v₀ : (S → ℕ → ℝ) → S → ℕ → ℝ) = (⇑Ψ ∘ stepMap) ∘ Φ := by
    funext ω w k
    by_cases hw : w = v₀
    · subst hw; cases k <;> simp [Ψ, stepMap, Φ, rubinLayerSplitEquiv]
    · cases k <;> simp [Ψ, stepMap, Φ, rubinLayerSplitEquiv, hw]
  have hwin : rubinClockWinsAt v₀ = Φ ⁻¹' ((expRaceWinnerSet v₀ ×ˢ Set.univ) ×ˢ Set.univ) := by
    ext ω; simp [Φ]
  have hWm : MeasurableSet (expRaceWinnerSet v₀ ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_expRaceWinnerSet v₀).prod MeasurableSet.univ
  have hmap_restrict : ((rubinClockMeasure rates).restrict (rubinClockWinsAt v₀)).map Φ =
      ((P₀.restrict (expRaceWinnerSet v₀)).prod Q).prod R₂ := by
    rw [hwin, ← Measure.restrict_map hmpΦ.measurable (hWm.prod MeasurableSet.univ), hmpΦ.map_eq,
      Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ]
  have hrace := expRace_restrict_prod_map_residual (fun w ↦ hrates w 0) v₀ (hrates v₀ 1)
  have hrate_upd : Function.update (fun w ↦ rates w 0) v₀ (rates v₀ 1) =
      fun w ↦ rubinShiftRates rates v₀ w 0 := by funext w; by_cases hw : w = v₀ <;> simp [hw]
  rw [hrate_upd] at hrace
  rw [hadv, ← Measure.map_map (Ψ.measurable.comp hstep_meas) hmpΦ.measurable, hmap_restrict,
    ← Measure.map_map Ψ.measurable hstep_meas,
    show stepMap = Prod.map (fun p : (S → ℝ) × ℝ ↦ expRaceResidual v₀ p.1 p.2) id from rfl,
    ← Measure.map_prod_map _ _ (measurable_expRaceResidual v₀) measurable_id,
    hrace, Measure.map_id, Measure.prod_smul_left,
    Measure.map_smul _ Ψ.measurable.aemeasurable, hmpΨ.map_eq]

/-! ### 4. Positivity, non-tying partial sums, and explosion times -/

private lemma nullSingletonClass_map_head_add_tail {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {g : (ℕ → ℝ) → ℝ} (hg : Measurable g) :
    NullSingletonClass
      ((Measure.infinitePi fun k ↦ expMeasure (r k)).map
        fun seq : ℕ → ℝ ↦ seq 0 + g (fun k ↦ seq (k + 1))) := by
  let _ : ∀ k, IsProbabilityMeasure (expMeasure (r k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (hr k)
  have hmp1 := measurePreserving_natHeadTail (fun k ↦ expMeasure (r k))
  let ν₂ := (Measure.infinitePi fun k ↦ expMeasure (r (k + 1))).map g
  let _ : IsProbabilityMeasure ν₂ := inferInstance
  have hmp2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) g)
      ((expMeasure (r 0)).prod (Measure.infinitePi fun k ↦ expMeasure (r (k + 1))))
      ((expMeasure (r 0)).prod ν₂) :=
    (MeasurePreserving.id (expMeasure (r 0))).prod (MeasurePreserving.mk hg rfl)
  have hfun : (fun seq : ℕ → ℝ ↦ seq 0 + g (fun k ↦ seq (k + 1))) =
      ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map (id : ℝ → ℝ) g) ∘ natHeadTailEquiv := rfl
  have haddm : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  rw [hfun, ← Measure.map_map (haddm.comp hmp2.measurable) hmp1.measurable, hmp1.map_eq,
    ← Measure.map_map haddm hmp2.measurable, hmp2.map_eq]
  refine ⟨fun c ↦ ?_⟩
  have hm : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {c}) := haddm (measurableSet_singleton c)
  rw [Measure.map_apply haddm (measurableSet_singleton c), Measure.prod_apply_symm hm]
  have hslice : ∀ y : ℝ,
      expMeasure (r 0) ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {c})) = 0 :=
    fun y ↦ by
      have hset : (fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {c}) = {c - y} := by
        ext x; simp [eq_sub_iff_add_eq]
      rw [hset, measure_singleton]
  simp_rw [hslice]; simp

private lemma ae_ne_of_nullSingletonClass_rubinClockMeasure {S : Type*} [Fintype S]
    {rates : S → ℕ → ℝ} (hrates : ∀ v k, 0 < rates v k) {u v : S} (huv : u ≠ v)
    {f₁ f₂ : (ℕ → ℝ) → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hnull : NullSingletonClass
      ((Measure.infinitePi fun k ↦ expMeasure (rates u k)).map f₁)) :
    ∀ᵐ ω ∂rubinClockMeasure rates, f₁ (ω u) ≠ f₂ (ω v) := by
  let _ : ∀ w k, IsProbabilityMeasure (expMeasure (rates w k)) :=
    fun w k ↦ isProbabilityMeasure_expMeasure (hrates w k)
  let μ := fun w : S ↦ Measure.infinitePi fun k ↦ expMeasure (rates w k)
  let _ : IsProbabilityMeasure ((μ u).map f₁) := inferInstance
  let _ : IsProbabilityMeasure ((μ v).map f₂) := inferInstance
  have hmp : MeasurePreserving (fun ω : S → ℕ → ℝ ↦ (f₁ (ω u), f₂ (ω v)))
      (rubinClockMeasure rates) (((μ u).map f₁).prod ((μ v).map f₂)) :=
    ((MeasurePreserving.mk hf₁ rfl).prod (MeasurePreserving.mk hf₂ rfl)).comp
      (TauCeti.measurePreserving_eval_pair μ huv)
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  have hpre : {ω : S → ℕ → ℝ | ¬ f₁ (ω u) ≠ f₂ (ω v)} =
      (fun ω : S → ℕ → ℝ ↦ (f₁ (ω u), f₂ (ω v))) ⁻¹' {p | p.1 = p.2} := by ext ω; simp
  rw [hpre, ← Measure.map_apply hmp.measurable hdiag, hmp.map_eq, Measure.prod_apply_symm hdiag]
  have hslice : ∀ y : ℝ, ((μ u).map f₁) ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 :=
    fun y ↦ by
      have hset : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by ext x; simp
      rw [hset, measure_singleton]
  simp_rw [hslice]; simp

/-- Under `rubinClockMeasure rates` with positive rates, every clock `ω v k` is almost surely
strictly positive. -/
theorem ae_pos_rubinClockMeasure {S : Type*} [Fintype S] {rates : S → ℕ → ℝ}
    (hrates : ∀ v k, 0 < rates v k) :
    ∀ᵐ ω ∂rubinClockMeasure rates, ∀ v k, 0 < ω v k := by
  let _ : ∀ v k, IsProbabilityMeasure (expMeasure (rates v k)) :=
    fun v k ↦ isProbabilityMeasure_expMeasure (hrates v k)
  simp_rw [rubinClockMeasure_def, ae_all_iff]; intro v k
  have heval1 := MeasureTheory.measurePreserving_eval
    (fun w ↦ Measure.infinitePi fun j ↦ expMeasure (rates w j)) v
  have heval2 : HasLaw (fun seq : ℕ → ℝ ↦ seq k) (expMeasure (rates v k))
      (Measure.infinitePi fun j ↦ expMeasure (rates v j)) :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  exact heval1.quasiMeasurePreserving.tendsto_ae.eventually
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure heval2)

/-- Under `rubinClockMeasure rates` with positive rates, almost surely no two nonempty finite
partial sums at distinct coordinates ever tie. -/
theorem ae_partialSum_ne_rubinClockMeasure {S : Type*} [Fintype S] {rates : S → ℕ → ℝ}
    (hrates : ∀ v k, 0 < rates v k) :
    ∀ᵐ ω ∂rubinClockMeasure rates, ∀ u v : S, u ≠ v → ∀ a b : ℕ,
      (∑ i ∈ Finset.range (a + 1), ω u i) ≠ ∑ j ∈ Finset.range (b + 1), ω v j := by
  simp_rw [ae_all_iff]; intro u v huv a b
  let psum : ℕ → (ℕ → ℝ) → ℝ := fun c s ↦ ∑ i ∈ Finset.range c, s i
  have hf : ∀ c : ℕ, Measurable (psum c) :=
    fun c ↦ Finset.measurable_sum (Finset.range c) fun i _ ↦ measurable_pi_apply i
  have heq : psum (a + 1) = fun s ↦ s 0 + psum a (fun k ↦ s (k + 1)) := by
    funext s; simp [psum, Finset.sum_range_succ', add_comm]
  refine ae_ne_of_nullSingletonClass_rubinClockMeasure (f₁ := psum (a + 1)) (f₂ := psum (b + 1))
    hrates huv (hf (a + 1)) (hf (b + 1)) ?_
  rw [heq]
  exact nullSingletonClass_map_head_add_tail (hrates u) (hf a)

private lemma ae_summable_infinitePi_expMeasure {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hsum : Summable fun k ↦ (r k)⁻¹) :
    ∀ᵐ seq ∂Measure.infinitePi (fun k ↦ expMeasure (r k)), Summable seq := by
  let _ : ∀ k, IsProbabilityMeasure (expMeasure (r k)) :=
    fun k ↦ isProbabilityMeasure_expMeasure (hr k)
  let μ := Measure.infinitePi fun k ↦ expMeasure (r k)
  have hpos : ∀ᵐ seq ∂μ, ∀ k, 0 < seq k := ae_all_iff.mpr fun k ↦
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hmeas : ∀ k : ℕ, Measurable fun seq : ℕ → ℝ ↦ ENNReal.ofReal (seq k) :=
    fun k ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply k)
  have hlint : (∫⁻ seq, ∑' k, ENNReal.ofReal (seq k) ∂μ) < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hmeas k).aemeasurable]
    have hterm : ∀ k, (∫⁻ seq, ENNReal.ofReal (seq k) ∂μ) = ENNReal.ofReal (r k)⁻¹ := fun k ↦ by
      rw [← lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply k),
        Measure.infinitePi_map_eval (fun j ↦ expMeasure (r j)) k,
        lintegral_ofReal_expMeasure (hr k)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ inv_nonneg.mpr (hr k).le) hsum]
    exact ENNReal.ofReal_lt_top
  have hfin : ∀ᵐ seq ∂μ, (∑' k, ENNReal.ofReal (seq k)) < ⊤ :=
    ae_lt_top (Measurable.tsum hmeas) hlint.ne
  filter_upwards [hpos, hfin] with seq hseq_pos hseq_fin
  let g : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal (seq k)
  have hg_sum : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.mp hseq_fin.ne
  exact (NNReal.summable_coe.mpr hg_sum).congr fun k ↦ Real.coe_toNNReal (seq k) (hseq_pos k).le

/-- **Explosion-time summability.** If `∑ k, (rates v k)⁻¹ < ∞`, then coordinate `v`'s clock
sequence `ω v` is almost surely summable under `rubinClockMeasure rates`. -/
theorem ae_summable_rubinClockMeasure {S : Type*} [Fintype S] {rates : S → ℕ → ℝ}
    (hrates : ∀ v k, 0 < rates v k) {v : S} (hsum : Summable fun k ↦ (rates v k)⁻¹) :
    ∀ᵐ ω ∂rubinClockMeasure rates, Summable (ω v) := by
  let _ : ∀ w k, IsProbabilityMeasure (expMeasure (rates w k)) :=
    fun w k ↦ isProbabilityMeasure_expMeasure (hrates w k)
  exact (MeasureTheory.measurePreserving_eval
    (fun w ↦ Measure.infinitePi fun k ↦ expMeasure (rates w k)) v
    |>.quasiMeasurePreserving.tendsto_ae.eventually)
      (ae_summable_infinitePi_expMeasure (hrates v) hsum)

/-- **Distinct coordinates have distinct explosion times.** If `u ≠ v` and both `(rates u k)⁻¹`
and `(rates v k)⁻¹` are summable, then almost surely `∑' k, ω u k ≠ ∑' k, ω v k` under
`rubinClockMeasure rates`. -/
theorem ae_tsum_ne_tsum_rubinClockMeasure {S : Type*} [Fintype S] {rates : S → ℕ → ℝ}
    (hrates : ∀ v k, 0 < rates v k) {u v : S} (huv : u ≠ v)
    (hsum_u : Summable fun k ↦ (rates u k)⁻¹) (hsum_v : Summable fun k ↦ (rates v k)⁻¹) :
    ∀ᵐ ω ∂rubinClockMeasure rates, (∑' k, ω u k) ≠ ∑' k, ω v k := by
  have htsum_meas : Measurable fun s : ℕ → ℝ ↦ ∑' k, s k :=
    Measurable.tsum fun k ↦ measurable_pi_apply k
  let f : (ℕ → ℝ) → ℝ := fun s ↦ s 0 + ∑' k, s (k + 1)
  have hf : Measurable f :=
    (measurable_pi_apply 0).add (htsum_meas.comp (measurable_pi_iff.mpr fun k ↦
      measurable_pi_apply (k + 1)))
  have hne := ae_ne_of_nullSingletonClass_rubinClockMeasure hrates huv hf hf
    (nullSingletonClass_map_head_add_tail (hrates u) htsum_meas)
  filter_upwards [ae_summable_rubinClockMeasure hrates hsum_u,
    ae_summable_rubinClockMeasure hrates hsum_v, hne] with ω hu hv hne'
  rw [hu.tsum_eq_zero_add, hv.tsum_eq_zero_add]
  exact hne'

end RubinArray

end ProbabilityTheory

end

end
