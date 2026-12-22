module

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.Probability.Distributions.Uniform

/-!
# Discrete Statistical Distance, Bounded Uniform Samplers, and Bernoulli Rounding

This module develops three foundational probabilistic primitives for discrete randomized
computation:

1. **Statistical distance and distinguishing advantage**: the total-variation (statistical)
   distance on finite probability mass functions `PMF α`, its metric properties, the
   data-processing contraction inequality under arbitrary randomized Markov kernels, the
   distinguishing-advantage upper bound for arbitrary randomized distinguishers, and exact
   tightness via the Bayes-optimal deterministic distinguisher.
2. **Bounded-depth uniform binary samplers**: an exact characterization showing that a
   deterministic map `(Fin k → Bool) → Fin n` transforms `k` fair random bits into the exact
   uniform distribution on `Fin n` if and only if `n` is a power of two.
3. **Expectation-to-probability conversion**: the Bernoulli rounding kernel `bernoulliDivPMF n`,
   which converts any integer-valued distribution supported on `{0, ..., n}` (`0 < n`) into a
   Boolean output whose acceptance probability equals the normalized expectation `𝔼[Y] / n`.

## Main declarations

- `Computability.statisticalDistance`, `Computability.statisticalDistance_def`,
  `Computability.statisticalDistance_eq_finTvDist`,
  `Computability.statisticalDistance_eq_half_tvDist`,
  `Computability.statisticalDistance_nonneg`, `Computability.statisticalDistance_self`,
  `Computability.statisticalDistance_comm`, `Computability.statisticalDistance_triangle`,
  `Computability.statisticalDistance_le_one`, `Computability.statisticalDistance_eq_zero_iff`,
  `Computability.statisticalDistance_eq_sum_pos`, `Computability.statisticalDistance_bind_le`,
  `Computability.distinguishing_advantage_le_statisticalDistance`,
  `Computability.exists_distinguisher_eq_statisticalDistance`,
  `Computability.statisticalDistance_pure_of_ne`,
  `Computability.exists_statisticalDistance_witness`.
- `Computability.IsBoundedUniformSampler`, `Computability.isBoundedUniformSampler_def`,
  `Computability.isBoundedUniformSampler_iff_map_uniform`,
  `Computability.IsBoundedUniformSampler.dvd_two_pow`,
  `Computability.not_exists_isBoundedUniformSampler_of_not_isPowTwo`,
  `Computability.exists_isBoundedUniformSampler_two_pow`,
  `Computability.exists_isBoundedUniformSampler_iff_isPowTwo`.
- `Computability.bernoulliDivPMF`, `Computability.bernoulliDivPMF_true`,
  `Computability.bernoulliDivPMF_false`, `Computability.bernoulliDivPMF_true_of_le`,
  `Computability.bernoulliDivPMF_false_of_le`,
  `Computability.bind_bernoulliDivPMF_true_eq_tsum_div`,
  `Computability.toReal_bind_bernoulliDivPMF_true_eq_tsum_div`.

## References

* S. Venkitesh, *Partial Derandomization for Leakage-Resilient Shamir's Secret Sharing over
  Composite Order Fields*, arXiv:2607.28757 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Computability

/-! ### Statistical distance and distinguishing advantage -/

section StatisticalDistance

variable {α β : Type*}

/-- The statistical (total-variation) distance between two probability mass functions `P` and `Q`
on a finite type `α`, defined via `ProbabilityTheory.finTvDist` on their real point-mass functions,
i.e., `(1 / 2) * ∑ x, |(P x).toReal - (Q x).toReal|`. -/
noncomputable def statisticalDistance [Fintype α] (P Q : PMF α) : ℝ :=
  ProbabilityTheory.finTvDist P.toProbDist Q.toProbDist

/-- Definitional unfolding of `statisticalDistance`. -/
theorem statisticalDistance_def [Fintype α] (P Q : PMF α) :
    statisticalDistance P Q = (1 / 2 : ℝ) * ∑ x : α, |(P x).toReal - (Q x).toReal| := rfl

/-- Bridge relating `Computability.statisticalDistance` to `ProbabilityTheory.finTvDist`. -/
theorem statisticalDistance_eq_finTvDist [Fintype α] (P Q : PMF α) :
    statisticalDistance P Q = ProbabilityTheory.finTvDist P.toProbDist Q.toProbDist := rfl

/-- On a finite measurable space with measurable singletons, statistical distance equals one half of
Mathlib's total-variation distance `MeasureTheory.tvDist` between the associated measures. -/
theorem statisticalDistance_eq_half_tvDist [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) :
    statisticalDistance P Q = (1 / 2 : ℝ) * MeasureTheory.tvDist P.toMeasure Q.toMeasure :=
  ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist P Q

private lemma pmf_sum_toReal [Fintype α] (P : PMF α) :
    ∑ x : α, (P x).toReal = 1 :=
  P.isProbDist_toProbDist.sum_eq_one

/-- Statistical distance is nonnegative. -/
theorem statisticalDistance_nonneg [Fintype α] (P Q : PMF α) :
    0 ≤ statisticalDistance P Q :=
  ProbabilityTheory.finTvDist_nonneg P.toProbDist Q.toProbDist

/-- Statistical distance from a distribution to itself is zero. -/
@[simp]
theorem statisticalDistance_self [Fintype α] (P : PMF α) :
    statisticalDistance P P = 0 :=
  ProbabilityTheory.finTvDist_self P.toProbDist

/-- Statistical distance is symmetric. -/
theorem statisticalDistance_comm [Fintype α] (P Q : PMF α) :
    statisticalDistance P Q = statisticalDistance Q P :=
  ProbabilityTheory.finTvDist_comm P.toProbDist Q.toProbDist

/-- Statistical distance satisfies the triangle inequality. -/
theorem statisticalDistance_triangle [Fintype α] (P Q R : PMF α) :
    statisticalDistance P R ≤ statisticalDistance P Q + statisticalDistance Q R :=
  ProbabilityTheory.finTvDist_triangle P.toProbDist Q.toProbDist R.toProbDist

/-- Statistical distance between finite distributions is at most `1`. -/
theorem statisticalDistance_le_one [Fintype α] (P Q : PMF α) :
    statisticalDistance P Q ≤ 1 := by
  rw [statisticalDistance_def]
  have h1 : ∑ x : α, |(P x).toReal - (Q x).toReal| ≤
      ∑ x : α, ((P x).toReal + (Q x).toReal) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    calc |(P x).toReal - (Q x).toReal|
        ≤ |(P x).toReal| + |(Q x).toReal| := abs_sub _ _
      _ = (P x).toReal + (Q x).toReal := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [Finset.sum_add_distrib, pmf_sum_toReal P, pmf_sum_toReal Q] at h1
  linarith

/-- Statistical distance vanishes if and only if the two distributions are equal. -/
@[simp]
theorem statisticalDistance_eq_zero_iff [Fintype α] (P Q : PMF α) :
    statisticalDistance P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    rw [statisticalDistance_def, mul_eq_zero] at h
    have hsum : ∑ x : α, |(P x).toReal - (Q x).toReal| = 0 :=
      h.resolve_left (by norm_num)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hsum
    ext x
    have hx := abs_eq_zero.mp (hsum x (Finset.mem_univ x))
    exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x) (Q.apply_ne_top x)).mp
      (sub_eq_zero.mp hx)
  · rintro rfl
    exact statisticalDistance_self P

/-- One-sided representation of statistical distance over the set where `P` dominates `Q`. -/
theorem statisticalDistance_eq_sum_pos [Fintype α] (P Q : PMF α)
    [DecidablePred fun x ↦ (Q x).toReal ≤ (P x).toReal] :
    statisticalDistance P Q =
      ∑ x ∈ Finset.univ.filter (fun x ↦ (Q x).toReal ≤ (P x).toReal),
        ((P x).toReal - (Q x).toReal) := by
  have hzero : ∑ x : α, ((P x).toReal - (Q x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, pmf_sum_toReal P, pmf_sum_toReal Q, sub_self]
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x ↦ (Q x).toReal ≤ (P x).toReal) (fun x ↦ (P x).toReal - (Q x).toReal)).symm
  rw [hzero] at hsplit
  have habs : ∑ x : α, |(P x).toReal - (Q x).toReal| =
      ∑ x ∈ Finset.univ.filter (fun x ↦ (Q x).toReal ≤ (P x).toReal),
        ((P x).toReal - (Q x).toReal) +
      ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (Q x).toReal ≤ (P x).toReal),
        ((Q x).toReal - (P x).toReal) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ (Q x).toReal ≤ (P x).toReal)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hlt : (P x).toReal < (Q x).toReal := not_le.mp (Finset.mem_filter.mp hx).2
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hneg : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (Q x).toReal ≤ (P x).toReal),
      ((Q x).toReal - (P x).toReal) =
      -(∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (Q x).toReal ≤ (P x).toReal),
        ((P x).toReal - (Q x).toReal)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [statisticalDistance_def, habs, hneg]
  linarith

private lemma abs_sum_sub_mul_le_statisticalDistance [Fintype α] (P Q : PMF α) (g : α → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    |∑ x : α, ((P x).toReal - (Q x).toReal) * g x| ≤ statisticalDistance P Q := by
  classical
  have hupper : ∀ (P₁ Q₁ : PMF α),
      ∑ x : α, ((P₁ x).toReal - (Q₁ x).toReal) * g x ≤ statisticalDistance P₁ Q₁ := by
    intro P₁ Q₁
    rw [statisticalDistance_eq_sum_pos P₁ Q₁,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ (Q₁ x).toReal ≤ (P₁ x).toReal)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x ↦ (Q₁ x).toReal ≤ (P₁ x).toReal),
        ((P₁ x).toReal - (Q₁ x).toReal) * g x ≤
        ∑ x ∈ Finset.univ.filter (fun x ↦ (Q₁ x).toReal ≤ (P₁ x).toReal),
          ((P₁ x).toReal - (Q₁ x).toReal) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hle : 0 ≤ (P₁ x).toReal - (Q₁ x).toReal := sub_nonneg.mpr (Finset.mem_filter.mp hx).2
      simpa using mul_le_mul_of_nonneg_left (hg1 x) hle
    have h2 : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (Q₁ x).toReal ≤ (P₁ x).toReal),
        ((P₁ x).toReal - (Q₁ x).toReal) * g x ≤ 0 := by
      refine Finset.sum_nonpos fun x hx ↦ ?_
      have hlt : (P₁ x).toReal - (Q₁ x).toReal ≤ 0 :=
        le_of_lt (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hx).2))
      exact mul_nonpos_of_nonpos_of_nonneg hlt (hg0 x)
    linarith
  rw [abs_le]
  refine ⟨?_, hupper P Q⟩
  have hsym := hupper Q P
  rw [statisticalDistance_comm Q P] at hsym
  have hneg : -(∑ x : α, ((P x).toReal - (Q x).toReal) * g x) =
      ∑ x : α, ((Q x).toReal - (P x).toReal) * g x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- The distinguishing advantage of any randomized distinguisher `D : α → PMF β` at any target
output `b : β` is bounded above by the statistical distance between `P` and `Q`. -/
theorem distinguishing_advantage_le_statisticalDistance [Fintype α] (P Q : PMF α)
    (D : α → PMF β) (b : β) :
    |(P.bind D b).toReal - (Q.bind D b).toReal| ≤ statisticalDistance P Q := by
  have hbind : ∀ R : PMF α, (R.bind D b).toReal = ∑ x : α, (R x).toReal * (D x b).toReal := by
    intro R
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
    · exact fun x _ ↦ ENNReal.mul_ne_top (R.apply_ne_top x) ((D x).apply_ne_top b)
  rw [hbind P, hbind Q, ← Finset.sum_sub_distrib]
  have hsub : ∑ x : α, ((P x).toReal * (D x b).toReal - (Q x).toReal * (D x b).toReal) =
      ∑ x : α, ((P x).toReal - (Q x).toReal) * (D x b).toReal :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]
  refine abs_sum_sub_mul_le_statisticalDistance P Q (fun x ↦ (D x b).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun x ↦ ?_)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (D x).coe_le_one b)

/-- The distinguishing-advantage upper bound is sharp: there exists a deterministic Boolean
distinguisher achieving exact equality with `statisticalDistance P Q`. -/
theorem exists_distinguisher_eq_statisticalDistance [Fintype α] (P Q : PMF α) :
    ∃ D : α → PMF Bool,
      |(P.bind D true).toReal - (Q.bind D true).toReal| = statisticalDistance P Q := by
  classical
  refine ⟨fun x ↦ PMF.pure (decide ((Q x).toReal ≤ (P x).toReal)), ?_⟩
  have hbind : ∀ R : PMF α,
      (R.bind (fun x ↦ PMF.pure (decide ((Q x).toReal ≤ (P x).toReal))) true).toReal =
        ∑ x ∈ Finset.univ.filter (fun x ↦ (Q x).toReal ≤ (P x).toReal), (R x).toReal := by
    intro R
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : (Q x).toReal ≤ (P x).toReal <;> simp [PMF.pure_apply, hx]
    · exact fun x _ ↦ ENNReal.mul_ne_top (R.apply_ne_top x) (PMF.apply_ne_top _ _)
  rw [hbind P, hbind Q, ← Finset.sum_sub_distrib, ← statisticalDistance_eq_sum_pos P Q,
    abs_of_nonneg (statisticalDistance_nonneg P Q)]

/-- Data-processing inequality: post-processing by any randomized Markov kernel `K : α → PMF β`
cannot increase statistical distance. -/
theorem statisticalDistance_bind_le [Fintype α] [Fintype β] (P Q : PMF α) (K : α → PMF β) :
    statisticalDistance (P.bind K) (Q.bind K) ≤ statisticalDistance P Q := by
  rw [statisticalDistance_def, statisticalDistance_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm : ∀ y : β,
      |(P.bind K y).toReal - (Q.bind K y).toReal| ≤
        ∑ x : α, |(P x).toReal - (Q x).toReal| * (K x y).toReal := by
    intro y
    have hbind : ∀ R : PMF α, (R.bind K y).toReal = ∑ x : α, (R x).toReal * (K x y).toReal := by
      intro R
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
      · exact fun x _ ↦ ENNReal.mul_ne_top (R.apply_ne_top x) ((K x).apply_ne_top y)
    rw [hbind P, hbind Q, ← Finset.sum_sub_distrib]
    have hsub : ∑ x : α, ((P x).toReal * (K x y).toReal - (Q x).toReal * (K x y).toReal) =
        ∑ x : α, ((P x).toReal - (Q x).toReal) * (K x y).toReal :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub]
    calc |∑ x : α, ((P x).toReal - (Q x).toReal) * (K x y).toReal|
        ≤ ∑ x : α, |((P x).toReal - (Q x).toReal) * (K x y).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : α, |(P x).toReal - (Q x).toReal| * (K x y).toReal := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc ∑ y : β, |(P.bind K y).toReal - (Q.bind K y).toReal|
      ≤ ∑ y : β, ∑ x : α, |(P x).toReal - (Q x).toReal| * (K x y).toReal :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = ∑ x : α, ∑ y : β, |(P x).toReal - (Q x).toReal| * (K x y).toReal := Finset.sum_comm
    _ = ∑ x : α, |(P x).toReal - (Q x).toReal| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, pmf_sum_toReal (K x), mul_one]

/-- On any finite type, distinct Dirac distributions have statistical distance `1`. -/
theorem statisticalDistance_pure_of_ne [Fintype α] {a b : α} (hab : a ≠ b) :
    statisticalDistance (PMF.pure a) (PMF.pure b) = 1 := by
  classical
  rw [statisticalDistance_def]
  have hsum : ∑ x : α, |(PMF.pure a x).toReal - (PMF.pure b x).toReal| = 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ hbmem]
    have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
        |(PMF.pure a x).toReal - (PMF.pure b x).toReal| = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [PMF.pure_apply, hxa, hxb]
    rw [hrest, add_zero]
    simp only [PMF.pure_apply, hab, hab.symm, ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero,
      sub_zero, zero_sub, abs_one, abs_neg]
    norm_num
  rw [hsum]
  norm_num

/-- Nontrivial witness: every nontrivial finite type admits pairs of distributions at statistical
distance `0` and at statistical distance `1`. -/
theorem exists_statisticalDistance_witness [Fintype α] [Nontrivial α] :
    (∃ P Q : PMF α, statisticalDistance P Q = 0) ∧
    (∃ P Q : PMF α, statisticalDistance P Q = 1) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact ⟨⟨PMF.pure a, PMF.pure a, statisticalDistance_self _⟩,
    ⟨PMF.pure a, PMF.pure b, statisticalDistance_pure_of_ne hab⟩⟩

end StatisticalDistance

/-! ### Bounded-depth uniform binary samplers -/

section BoundedUniformSampler

/-- A function `f : (Fin k → Bool) → Fin n` is a bounded-depth uniform binary sampler if every
output in `Fin n` has the same number of preimages among the `2 ^ k` random bit-strings. -/
def IsBoundedUniformSampler (n k : ℕ) (f : (Fin k → Bool) → Fin n) : Prop :=
  ∀ x y : Fin n,
    (Finset.univ.filter (fun r ↦ f r = x)).card =
    (Finset.univ.filter (fun r ↦ f r = y)).card

/-- Definitional unfolding of `IsBoundedUniformSampler`. -/
theorem isBoundedUniformSampler_def (n k : ℕ) (f : (Fin k → Bool) → Fin n) :
    IsBoundedUniformSampler n k f ↔
      ∀ x y : Fin n,
        (Finset.univ.filter (fun r ↦ f r = x)).card =
        (Finset.univ.filter (fun r ↦ f r = y)).card := Iff.rfl

/-- Pushing forward the uniform measure on `Fin k → Bool` yields the uniform measure on `Fin n`
if and only if `f` is a bounded-depth uniform binary sampler. -/
theorem isBoundedUniformSampler_iff_map_uniform (n k : ℕ) [NeZero n]
    [MeasurableSpace (Fin k → Bool)] [DiscreteMeasurableSpace (Fin k → Bool)]
    [MeasurableSpace (Fin n)] [DiscreteMeasurableSpace (Fin n)]
    (f : (Fin k → Bool) → Fin n) :
    IsBoundedUniformSampler n k f ↔
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin k → Bool))).map f =
        Measure.uniformOfFinset (Finset.univ : Finset (Fin n)) := by
  classical
  have hmeas : Measurable f := measurable_of_finite f
  have hcard_dom : ((Finset.univ : Finset (Fin k → Bool)).card : ℝ≥0∞) = ((2 ^ k : ℕ) : ℝ≥0∞) := by
    simp
  have hcard_cod : ((Finset.univ : Finset (Fin n)).card : ℝ≥0∞) = (n : ℝ≥0∞) := by
    simp
  have hmap_sing : ∀ x : Fin n,
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin k → Bool))).map f) {x} =
        ((Finset.univ.filter (fun r ↦ f r = x)).card : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞) := by
    intro x
    rw [Measure.map_apply hmeas (measurableSet_singleton x), Measure.uniformOfFinset_apply,
      hcard_dom]
    have hfilt : Finset.univ.filter (fun r : Fin k → Bool ↦ r ∈ f ⁻¹' {x}) =
        Finset.univ.filter (fun r : Fin k → Bool ↦ f r = x) := by
      ext r
      simp
    rw [hfilt]
  have hne : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by norm_num))
  have htop : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  constructor
  · intro hf
    have hmul : ∀ x : Fin n, n * (Finset.univ.filter (fun r ↦ f r = x)).card = 2 ^ k := by
      intro x
      have hpart := Finset.card_eq_sum_card_fiberwise
        (f := f) (s := (Finset.univ : Finset (Fin k → Bool)))
        (t := (Finset.univ : Finset (Fin n))) (fun r _ ↦ Finset.mem_univ (f r))
      have hconst : ∑ y : Fin n, (Finset.univ.filter (fun r ↦ f r = y)).card =
          n * (Finset.univ.filter (fun r ↦ f r = x)).card := by
        rw [Finset.sum_congr rfl (fun y _ ↦ hf y x), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      have h2k : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
      omega
    refine Measure.ext_of_singleton fun x ↦ ?_
    rw [hmap_sing x, Measure.uniformOfFinset_apply_singleton, hcard_cod]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcast : (n : ℝ≥0∞) * ((Finset.univ.filter (fun r ↦ f r = x)).card : ℝ≥0∞) =
        ((2 ^ k : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hmul x
    calc ((Finset.univ.filter (fun r ↦ f r = x)).card : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞)
        = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) *
            ((Finset.univ.filter (fun r ↦ f r = x)).card : ℝ≥0∞)) / ((2 ^ k : ℕ) : ℝ≥0∞) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hn0 hntop, one_mul]
      _ = (n : ℝ≥0∞)⁻¹ * ((2 ^ k : ℕ) : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞) := by rw [hcast]
      _ = (n : ℝ≥0∞)⁻¹ := by
          rw [div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hne htop, mul_one]
  · intro heq x y
    have hval : ∀ z : Fin n,
        ((Finset.univ.filter (fun r ↦ f r = z)).card : ℝ≥0∞) / ((2 ^ k : ℕ) : ℝ≥0∞) =
          (n : ℝ≥0∞)⁻¹ := by
      intro z
      rw [← hmap_sing z, heq, Measure.uniformOfFinset_apply_singleton, hcard_cod]
      simp
    have hxy := (hval x).trans (hval y).symm
    have hmul_eq : ((Finset.univ.filter (fun r ↦ f r = x)).card : ℝ≥0∞) =
        ((Finset.univ.filter (fun r ↦ f r = y)).card : ℝ≥0∞) := by
      have hstep := congrArg (· * ((2 ^ k : ℕ) : ℝ≥0∞)) hxy
      simpa only [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hne htop, mul_one] using hstep
    exact_mod_cast hmul_eq

/-- If `f : (Fin k → Bool) → Fin n` is a bounded-depth uniform binary sampler, then `n ∣ 2 ^ k`. -/
theorem IsBoundedUniformSampler.dvd_two_pow {n k : ℕ} {f : (Fin k → Bool) → Fin n}
    (hf : IsBoundedUniformSampler n k f) : n ∣ 2 ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 (f (fun _ ↦ false))
  · let x₀ : Fin n := ⟨0, hn⟩
    refine ⟨(Finset.univ.filter (fun r ↦ f r = x₀)).card, ?_⟩
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := (Finset.univ : Finset (Fin k → Bool)))
      (t := (Finset.univ : Finset (Fin n))) (fun r _ ↦ Finset.mem_univ (f r))
    have hconst : ∑ y : Fin n, (Finset.univ.filter (fun r ↦ f r = y)).card =
        n * (Finset.univ.filter (fun r ↦ f r = x₀)).card := by
      rw [Finset.sum_congr rfl (fun y _ ↦ hf y x₀), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have h2k : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
    omega

/-- No bounded-depth binary randomized algorithm can sample uniformly from `Fin n` when `n` is not
a power of two. -/
theorem not_exists_isBoundedUniformSampler_of_not_isPowTwo {n : ℕ} (hn : ¬ ∃ m : ℕ, n = 2 ^ m)
    (k : ℕ) : ¬ ∃ f : (Fin k → Bool) → Fin n, IsBoundedUniformSampler n k f := by
  rintro ⟨f, hf⟩
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hf.dvd_two_pow
  exact hn ⟨m, hm⟩

/-- Every power of two `n = 2 ^ m` admits an exact `m`-bit bounded-depth uniform binary sampler. -/
theorem exists_isBoundedUniformSampler_two_pow (m : ℕ) :
    ∃ f : (Fin m → Bool) → Fin (2 ^ m), IsBoundedUniformSampler (2 ^ m) m f := by
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  let e : (Fin m → Bool) ≃ Fin (2 ^ m) := (Fintype.equivFin (Fin m → Bool)).trans (finCongr hcard)
  refine ⟨e, fun x y ↦ ?_⟩
  have hsing : ∀ z : Fin (2 ^ m), (Finset.univ.filter (fun r ↦ e r = z)).card = 1 := by
    intro z
    have hset : Finset.univ.filter (fun r ↦ e r = z) = {e.symm z} := by
      ext r
      simp [Equiv.eq_symm_apply]
    rw [hset, Finset.card_singleton]
  rw [hsing x, hsing y]

/-- Exact characterization: a bounded-depth uniform binary sampler onto `Fin n` exists if and only
if `n` is a power of two. -/
theorem exists_isBoundedUniformSampler_iff_isPowTwo (n : ℕ) :
    (∃ k : ℕ, ∃ f : (Fin k → Bool) → Fin n, IsBoundedUniformSampler n k f) ↔
      ∃ m : ℕ, n = 2 ^ m := by
  constructor
  · rintro ⟨k, f, hf⟩
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hf.dvd_two_pow
    exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, exists_isBoundedUniformSampler_two_pow m⟩

end BoundedUniformSampler

/-! ### Expectation-to-probability conversion -/

section ExpectationToProbability

/-- The Bernoulli rounding kernel `bernoulliDivPMF n y` outputs `true` with probability
`min (y / n) 1` and `false` with the complementary probability. -/
noncomputable def bernoulliDivPMF (n y : ℕ) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦
      let p : ℝ≥0∞ := min ((y : ℝ≥0∞) / (n : ℝ≥0∞)) 1
      cond b p (1 - p))
    (by
      dsimp only
      rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
      exact add_tsub_cancel_of_le (min_le_right _ _))

/-- Definitional evaluation of `bernoulliDivPMF` at `true`. -/
@[simp]
theorem bernoulliDivPMF_true (n y : ℕ) :
    bernoulliDivPMF n y true = min ((y : ℝ≥0∞) / (n : ℝ≥0∞)) 1 := by
  simp [bernoulliDivPMF]

/-- Definitional evaluation of `bernoulliDivPMF` at `false`. -/
@[simp]
theorem bernoulliDivPMF_false (n y : ℕ) :
    bernoulliDivPMF n y false = 1 - min ((y : ℝ≥0∞) / (n : ℝ≥0∞)) 1 := by
  simp [bernoulliDivPMF]

/-- For `0 < n` and `y ≤ n`, `bernoulliDivPMF n y true = y / n`. -/
theorem bernoulliDivPMF_true_of_le {n y : ℕ} (hn : 0 < n) (hy : y ≤ n) :
    bernoulliDivPMF n y true = (y : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [bernoulliDivPMF_true, min_eq_left]
  rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n)), one_mul]
  exact_mod_cast hy

/-- For `0 < n` and `y ≤ n`, `bernoulliDivPMF n y false = 1 - y / n`. -/
theorem bernoulliDivPMF_false_of_le {n y : ℕ} (hn : 0 < n) (hy : y ≤ n) :
    bernoulliDivPMF n y false = 1 - (y : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [bernoulliDivPMF_false, ← bernoulliDivPMF_true, bernoulliDivPMF_true_of_le hn hy]

/-- Expectation-to-probability conversion in `ℝ≥0∞`: composing any distribution `P` supported on
`{0, ..., n}` (`0 < n`) with `bernoulliDivPMF n` yields acceptance probability `𝔼[Y] / n`. -/
theorem bind_bernoulliDivPMF_true_eq_tsum_div (P : PMF ℕ) {n : ℕ} (hn : 0 < n)
    (hsupp : ∀ y ∈ P.support, y ≤ n) :
    (P.bind (bernoulliDivPMF n)) true = (∑' y : ℕ, (y : ℝ≥0∞) * P y) / (n : ℝ≥0∞) := by
  rw [PMF.bind_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y ↦ ?_
  by_cases hPy : P y = 0
  · simp [hPy]
  · have hy : y ≤ n := hsupp y ((PMF.mem_support_iff P y).mpr hPy)
    rw [bernoulliDivPMF_true_of_le hn hy, div_eq_mul_inv]
    ring

/-- Real-valued expectation-to-probability conversion: composing any distribution `P` supported on
`{0, ..., n}` (`0 < n`) with `bernoulliDivPMF n` yields acceptance probability equal to the
normalized real expectation `(∑' y, y * (P y).toReal) / n`. -/
theorem toReal_bind_bernoulliDivPMF_true_eq_tsum_div (P : PMF ℕ) {n : ℕ} (hn : 0 < n)
    (hsupp : ∀ y ∈ P.support, y ≤ n) :
    ((P.bind (bernoulliDivPMF n)) true).toReal =
      (∑' y : ℕ, (y : ℝ) * (P y).toReal) / (n : ℝ) := by
  rw [bind_bernoulliDivPMF_true_eq_tsum_div P hn hsupp, ENNReal.toReal_div, ENNReal.toReal_natCast]
  congr 1
  have hfin_enn : ∑' y : ℕ, (y : ℝ≥0∞) * P y =
      ∑ y ∈ Finset.range (n + 1), (y : ℝ≥0∞) * P y := by
    refine tsum_eq_sum fun y hy ↦ ?_
    have hPy : P y = 0 := by
      by_contra hne
      have hle : y ≤ n := hsupp y ((PMF.mem_support_iff P y).mpr hne)
      exact hy (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [hPy]
  have hfin_real : ∑' y : ℕ, (y : ℝ) * (P y).toReal =
      ∑ y ∈ Finset.range (n + 1), (y : ℝ) * (P y).toReal := by
    refine tsum_eq_sum fun y hy ↦ ?_
    have hPy : P y = 0 := by
      by_contra hne
      have hle : y ≤ n := hsupp y ((PMF.mem_support_iff P y).mpr hne)
      exact hy (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [hPy]
  rw [hfin_enn, hfin_real, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  · intro y _
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top y) (P.apply_ne_top y)

end ExpectationToProbability

end Computability
