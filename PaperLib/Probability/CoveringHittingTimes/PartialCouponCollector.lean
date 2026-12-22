module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import TauCeti.Probability.UniformSampling

/-!
# Partial Coupon Collector Stopping Times and Tail Bounds

For a finite nonempty measurable state space `S` with measurable singletons, let
`w := Fintype.card S`. This module models `r` independent uniform draws with replacement on `S`
via `ProbabilityTheory.uniformOnSampleMeasure r S` on `Fin r → S`, and infinite independent uniform
draw sequences via `ProbabilityTheory.uniformOnSeqMeasure S` on `ℕ → S`.

For any target number of distinct coupons `m : ℕ`, `ProbabilityTheory.partialCoverDraws m ω` is
the `WithTop ℕ`-valued draw count required for `ω : ℕ → S` to collect at least `m` distinct
elements of `S`. We establish prefix reduction to `Fin r → S`, the exact harmonic expectation
`w * (H_w - H_{w - m})` for `m ≤ w` via finite-prefix recurrence, strict Euler--Mascheroni
logarithmic sandwich bounds, union-bound and exponential/power-law upper tail estimates for
missing more than `g` coupons, negative-correlation variance and Chebyshev lower tail bounds on
missed coupons, and explicit `Fin 2` non-vacuity and floor-threshold witnesses.

## Main declarations

- `ProbabilityTheory.uniformOnSampleMeasure`, `ProbabilityTheory.uniformOnSampleMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureUniformOnSampleMeasure`,
  `ProbabilityTheory.uniformOnSampleMeasure_eq_uniformOn_univ`: uniform measure on `Fin r → S`
  and its probability-measure instance.
- `ProbabilityTheory.uniformOnSeqMeasure`, `ProbabilityTheory.uniformOnSeqMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureUniformOnSeqMeasure`,
  `ProbabilityTheory.measurePreserving_prefix_uniformOnSeqMeasure`,
  `ProbabilityTheory.measurePreserving_eval_uniformOnSeqMeasure`,
  `ProbabilityTheory.iIndepFun_eval_uniformOnSeqMeasure`,
  `ProbabilityTheory.uniformOnSeqMeasure_map_fin`: infinite i.i.d. uniform sequence measure on
  `ℕ → S`, coordinate marginals, mutual independence, and prefix projection invariance.
- `ProbabilityTheory.partialCoverDraws`, `ProbabilityTheory.partialCoverDraws_def`,
  `ProbabilityTheory.partialCoverDraws_zero`, `ProbabilityTheory.partialCoverDraws_one`,
  `ProbabilityTheory.lt_partialCoverDraws_iff_ncard`,
  `ProbabilityTheory.lt_partialCoverDraws_iff`,
  `ProbabilityTheory.measurable_partialCoverDraws`,
  `ProbabilityTheory.uniformOnSeqMeasure_coe_lt_partialCoverDraws`: partial coupon-collection draw
  count, measurability, and finite-prefix tail equivalence.
- `ProbabilityTheory.lintegral_partialCoverDraws`,
  `ProbabilityTheory.toReal_lintegral_partialCoverDraws`,
  `ProbabilityTheory.integral_toReal_partialCoverDraws`,
  `ProbabilityTheory.mul_log_add_eulerMascheroni_sub_harmonic_lt`,
  `ProbabilityTheory.mul_harmonic_sub_lt_mul_log_add_one_add_eulerMascheroni`: exact harmonic
  expectation formulas and strict Euler--Mascheroni logarithmic bounds.
- `ProbabilityTheory.uniformOnSampleMeasure_disjoint_range`,
  `ProbabilityTheory.uniformOnSeqMeasure_forall_lt_not_mem`,
  `ProbabilityTheory.uniformOnSeqMeasure_forall_lt_not_mem_real`,
  `ProbabilityTheory.uniformOnSampleMeasure_card_image_lt_le_choose_mul_prod`,
  `ProbabilityTheory.uniformOnSampleMeasure_card_image_lt_le_exp_harmonic`,
  `ProbabilityTheory.uniformOnSampleMeasure_card_image_lt_le_exp_div`,
  `ProbabilityTheory.uniformOnSampleMeasure_card_image_lt_le_rpow`,
  `ProbabilityTheory.uniformOnSeqMeasure_partialCoverDraws_gt_ceil_le`,
  `ProbabilityTheory.uniformOnSeqMeasure_partialCoverDraws_gt_add_one_le`: subset avoidance formulas
  and union-bound, harmonic-exponential, and power-law upper tail inequalities.
- `ProbabilityTheory.integral_missedCoupons_eq`,
  `ProbabilityTheory.variance_missedCoupons_le`,
  `ProbabilityTheory.chebyshev_card_image_lt_ge`,
  `ProbabilityTheory.uniformOnSampleMeasure_fin2_card_image_lt_two`,
  `ProbabilityTheory.exists_partialCouponCollector_floor_tail_gap`: missed-coupon mean/variance
  bounds, Chebyshev lower tail bound, exact `Fin 2` formula, and `Fin 2` sharpness witness.

## References

* Sameera Bharadwaja H., Chandra R. Murthy, *A Probably Approximately Correct Analysis of Group
  Testing Algorithms*, arXiv:2412.00466 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Uniform sampling measures and finite prefixes -/

section UniformMeasures

/-- Product probability measure on `Fin r → S` modeling `r` independent uniform draws with
replacement from a measurable space `S`. -/
noncomputable def uniformOnSampleMeasure (r : ℕ) (S : Type*) [MeasurableSpace S] :
    Measure (Fin r → S) :=
  Measure.pi fun _ ↦ uniformOn (Set.univ : Set S)

/-- Definitional expansion of `uniformOnSampleMeasure`. -/
theorem uniformOnSampleMeasure_def (r : ℕ) (S : Type*) [MeasurableSpace S] :
    uniformOnSampleMeasure r S = Measure.pi fun _ ↦ uniformOn (Set.univ : Set S) := by
  rfl

/-- `uniformOnSampleMeasure r S` is a probability measure when `S` is finite and nonempty. -/
instance instIsProbabilityMeasureUniformOnSampleMeasure (r : ℕ) (S : Type*) [Finite S]
    [Nonempty S] [MeasurableSpace S] :
    IsProbabilityMeasure (uniformOnSampleMeasure r S) := by
  rw [uniformOnSampleMeasure_def]
  infer_instance

/-- On `Fin r → S`, the product of uniform measures on `S` equals the uniform measure on
`Set.univ : Set (Fin r → S)`. -/
theorem uniformOnSampleMeasure_eq_uniformOn_univ (r : ℕ) (S : Type*) [Finite S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    uniformOnSampleMeasure r S = uniformOn (Set.univ : Set (Fin r → S)) := by
  cases nonempty_fintype S
  rw [uniformOnSampleMeasure_def, ← uniformOn_pi (f := fun _ : Fin r ↦ (Set.univ : Set S)),
    Set.pi_univ]

/-- Infinite product probability measure on `ℕ → S` modeling an endless sequence of independent
uniform draws with replacement from `S`. -/
noncomputable def uniformOnSeqMeasure (S : Type*) [MeasurableSpace S] : Measure (ℕ → S) :=
  Measure.infinitePi fun _ ↦ uniformOn (Set.univ : Set S)

/-- Definitional expansion of `uniformOnSeqMeasure`. -/
theorem uniformOnSeqMeasure_def (S : Type*) [MeasurableSpace S] :
    uniformOnSeqMeasure S = Measure.infinitePi fun _ ↦ uniformOn (Set.univ : Set S) := by
  rfl

/-- `uniformOnSeqMeasure S` is a probability measure when `S` is finite and nonempty. -/
instance instIsProbabilityMeasureUniformOnSeqMeasure (S : Type*) [Finite S] [Nonempty S]
    [MeasurableSpace S] :
    IsProbabilityMeasure (uniformOnSeqMeasure S) := by
  rw [uniformOnSeqMeasure_def]
  infer_instance

/-- Projecting an infinite uniform sequence onto its first `r` coordinates preserves measure
into `uniformOnSampleMeasure r S`. -/
theorem measurePreserving_prefix_uniformOnSeqMeasure (r : ℕ) {S : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] :
    MeasurePreserving (fun (ω : ℕ → S) (i : Fin r) ↦ ω i) (uniformOnSeqMeasure S)
      (uniformOnSampleMeasure r S) where
  measurable := Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  map_eq := by
    rw [uniformOnSeqMeasure_def, uniformOnSampleMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

/-- Every coordinate projection `Function.eval n` is measure-preserving from
`uniformOnSeqMeasure S` to `uniformOn (Set.univ : Set S)`. -/
theorem measurePreserving_eval_uniformOnSeqMeasure (S : Type*) [Finite S] [Nonempty S]
    [MeasurableSpace S] (n : ℕ) :
    MeasurePreserving (Function.eval n) (uniformOnSeqMeasure S)
      (uniformOn (Set.univ : Set S)) where
  measurable := measurable_pi_apply n
  map_eq := by
    rw [uniformOnSeqMeasure_def]
    exact (measurePreserving_eval_infinitePi _ n).map_eq

/-- The coordinate projections `fun n ω ↦ ω n` are mutually independent under
`uniformOnSeqMeasure S`. -/
theorem iIndepFun_eval_uniformOnSeqMeasure (S : Type*) [Finite S] [Nonempty S]
    [MeasurableSpace S] :
    iIndepFun (fun (n : ℕ) (ω : ℕ → S) ↦ ω n) (uniformOnSeqMeasure S) := by
  rw [uniformOnSeqMeasure_def]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : S) ↦ x) fun _ ↦ measurable_id

/-- Pushing `uniformOnSeqMeasure S` forward to the first `r` coordinates yields the uniform
measure `uniformOn (Set.univ : Set (Fin r → S))`. -/
theorem uniformOnSeqMeasure_map_fin (r : ℕ) (S : Type*) [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    (uniformOnSeqMeasure S).map (fun (ω : ℕ → S) (j : Fin r) ↦ ω j) =
      uniformOn (Set.univ : Set (Fin r → S)) :=
  (measurePreserving_prefix_uniformOnSeqMeasure r).map_eq.trans
    (uniformOnSampleMeasure_eq_uniformOn_univ r S)

end UniformMeasures

/-! ### Partial cover draw counts and prefix reductions -/

section PartialCoverDraws

private lemma ncard_image_lt_mono {S : Type*} (ω : ℕ → S) {r t : ℕ} (hrt : r ≤ t) :
    (ω '' {i | i < r}).ncard ≤ (ω '' {i | i < t}).ncard :=
  Set.ncard_le_ncard (Set.image_mono fun _ hi ↦ lt_of_lt_of_le hi hrt)
    ((Set.finite_lt_nat t).image ω)

private lemma measurableSet_finite_pi {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (r : ℕ) (E : Set (Fin r → S)) : MeasurableSet E := by
  rw [← Set.biUnion_of_singleton E]
  refine MeasurableSet.biUnion (Set.toFinite E).countable fun x _ ↦ ?_
  have hx : ({x} : Set (Fin r → S)) = Set.univ.pi fun i ↦ ({x i} : Set S) := by
    ext y; simp [funext_iff]
  rw [hx]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)

private lemma finset_image_prefix_eq_range {S : Type*} [DecidableEq S] (ω : ℕ → S) (r : ℕ) :
    Finset.univ.image (fun j : Fin r ↦ ω j) = Finset.image ω (Finset.range r) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, j.isLt, hj⟩, fun ⟨j, hjr, hj⟩ ↦ ⟨⟨j, hjr⟩, hj⟩⟩

/-- Number of draws needed for a trajectory `ω : ℕ → S` to collect at least `m` distinct elements
of `S`, valued in `WithTop ℕ`. -/
noncomputable def partialCoverDraws {S : Type*} (m : ℕ) (ω : ℕ → S) : WithTop ℕ :=
  ⨅ (t : ℕ) (_ : m ≤ (ω '' {i | i < t}).ncard), (t : WithTop ℕ)

/-- Definitional expansion of `partialCoverDraws`. -/
theorem partialCoverDraws_def {S : Type*} (m : ℕ) (ω : ℕ → S) :
    partialCoverDraws m ω =
      ⨅ (t : ℕ) (_ : m ≤ (ω '' {i | i < t}).ncard), (t : WithTop ℕ) := by
  rfl

/-- `r < partialCoverDraws m ω` holds if and only if fewer than `m` distinct elements appear in
the first `r` draws (`Set.ncard` form, free of `DecidableEq`). -/
theorem lt_partialCoverDraws_iff_ncard {S : Type*} {r m : ℕ} {ω : ℕ → S} :
    (r : WithTop ℕ) < partialCoverDraws m ω ↔ (ω '' {i | i < r}).ncard < m := by
  rw [partialCoverDraws_def]
  constructor
  · intro hlt
    by_contra! hm
    exact (lt_of_lt_of_le hlt (iInf₂_le r hm)).false
  · intro hlt
    have hge : ((r + 1 : ℕ) : WithTop ℕ) ≤
        ⨅ (t : ℕ) (_ : m ≤ (ω '' {i | i < t}).ncard), (t : WithTop ℕ) := by
      refine le_iInf₂ fun t ht ↦ WithTop.coe_le_coe.mpr ?_
      by_contra! hle
      exact not_le_of_gt hlt (ht.trans (ncard_image_lt_mono ω (Nat.le_of_lt_succ hle)))
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self r)) hge

/-- `r < partialCoverDraws m ω` holds if and only if
`(Finset.image ω (Finset.range r)).card < m`. -/
theorem lt_partialCoverDraws_iff {S : Type*} [DecidableEq S] {r m : ℕ} {ω : ℕ → S} :
    (r : WithTop ℕ) < partialCoverDraws m ω ↔
      (Finset.image ω (Finset.range r)).card < m := by
  rw [lt_partialCoverDraws_iff_ncard]
  have himg : ω '' {i | i < r} = ((Finset.image ω (Finset.range r) : Finset S) : Set S) := by
    ext y; simp
  rw [himg, Set.ncard_coe_finset]

/-- Collecting `0` distinct elements takes `0` draws. -/
@[simp, grind =]
theorem partialCoverDraws_zero {S : Type*} (ω : ℕ → S) : partialCoverDraws 0 ω = 0 := by
  rw [partialCoverDraws_def]
  exact le_antisymm (iInf₂_le 0 (Nat.zero_le (ω '' {i | i < 0}).ncard)) (by simp)

/-- Collecting `1` distinct element takes `1` draw. -/
@[simp, grind =]
theorem partialCoverDraws_one {S : Type*} (ω : ℕ → S) : partialCoverDraws 1 ω = 1 := by
  refine le_antisymm ?_ ?_
  · rw [partialCoverDraws_def]
    refine iInf₂_le 1 ?_
    have himg : ω '' {i | i < 1} = {ω 0} := by ext y; simp
    rw [himg, Set.ncard_singleton]
  · have h0 : ((0 : ℕ) : WithTop ℕ) < partialCoverDraws 1 ω := by
      rw [lt_partialCoverDraws_iff_ncard]; simp
    cases h : partialCoverDraws 1 ω with
    | top => simp
    | coe t => rw [h] at h0; exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h0)

/-- For every `m : ℕ` and finite measurable state space `S` with measurable singletons,
`partialCoverDraws m` is measurable. -/
theorem measurable_partialCoverDraws {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite S] (m : ℕ) : Measurable (partialCoverDraws (S := S) m) := by
  classical
  refine measurable_of_Iic fun i ↦ ?_
  cases i with
  | top =>
    have huniv : (partialCoverDraws (S := S) m) ⁻¹' Set.Iic ⊤ = Set.univ := by ext ω; simp
    rw [huniv]; exact MeasurableSet.univ
  | coe r =>
    change MeasurableSet ((partialCoverDraws (S := S) m) ⁻¹' Set.Iic ((r : ℕ) : WithTop ℕ))
    have hpre : (partialCoverDraws (S := S) m) ⁻¹' Set.Iic ((r : ℕ) : WithTop ℕ) =
        ((fun (ω : ℕ → S) (j : Fin r) ↦ ω j) ⁻¹'
          {x : Fin r → S | (Finset.univ.image x).card < m})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt,
        ← lt_partialCoverDraws_iff, finset_image_prefix_eq_range]
    rw [hpre]
    exact ((measurableSet_finite_pi r _).preimage
      (Measurable.of_eval fun j ↦ measurable_pi_apply j.val)).compl

/-- The probability under `uniformOnSeqMeasure S` that `partialCoverDraws m ω > r` equals the
probability under `uniformOnSampleMeasure r S` that the `r`-sample image has cardinality `< m`. -/
theorem uniformOnSeqMeasure_coe_lt_partialCoverDraws {S : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S] (r m : ℕ) :
    (uniformOnSeqMeasure S).real {ω | (r : WithTop ℕ) < partialCoverDraws m ω} =
      (uniformOnSampleMeasure r S).real {ω : Fin r → S | (Finset.univ.image ω).card < m} := by
  have hset : {ω : ℕ → S | (r : WithTop ℕ) < partialCoverDraws m ω} =
      (fun (ω : ℕ → S) (j : Fin r) ↦ ω j) ⁻¹'
        {ω' : Fin r → S | (Finset.univ.image ω').card < m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, lt_partialCoverDraws_iff,
      finset_image_prefix_eq_range]
  rw [hset, measureReal_def, measureReal_def]
  congr 1
  exact (measurePreserving_prefix_uniformOnSeqMeasure r).measure_preimage
    (measurableSet_finite_pi r _).nullMeasurableSet

end PartialCoverDraws

/-! ### Exact expected stopping time and logarithmic sandwich -/

section ExpectedPartialCover

private lemma enat_toENNReal_eq_encard_Iio (t : WithTop ℕ) :
    ENat.toENNReal t = ({k : ℕ | (k : WithTop ℕ) < t}.encard : ℝ≥0∞) := by
  induction t using WithTop.recTopCoe with
  | top =>
    have hset : {k : ℕ | (k : WithTop ℕ) < ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun k ↦ WithTop.coe_lt_top k
    rw [hset, Set.encard_univ, ENat.card_eq_top_of_infinite]; rfl
  | coe n =>
    have hset : {k : ℕ | (k : WithTop ℕ) < (n : WithTop ℕ)} = {k : ℕ | k < n} :=
      Set.ext fun _ ↦ WithTop.coe_lt_coe
    change ENat.toENNReal (n : ENat) = ({k : ℕ | (k : WithTop ℕ) < (n : WithTop ℕ)}.encard : ℝ≥0∞)
    rw [ENat.toENNReal_coe, hset, Set.Nat.encard_range, ENat.toENNReal_coe]

private lemma harmonic_cast_mono : Monotone (fun n : ℕ ↦ (harmonic n : ℝ)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)

private noncomputable def prefixTail {S : Type*} [MeasurableSpace S]
    [DecidableEq S] (m : ℕ) (A : Finset S) (r : ℕ) : ℝ≥0∞ :=
  uniformOnSampleMeasure r S {ω : Fin r → S | (A ∪ Finset.univ.image ω).card < m}

private lemma prefixTail_zero_of_le {S : Type*} [MeasurableSpace S]
    [DecidableEq S] {m : ℕ} {A : Finset S} (hA : m ≤ A.card) (r : ℕ) :
    prefixTail m A r = 0 := by
  have hsub : {ω : Fin r → S | (A ∪ Finset.univ.image ω).card < m} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hA.trans (Finset.card_le_card Finset.subset_union_left)
  rw [prefixTail, hsub, measure_empty]

private lemma prefixTail_zero_steps {S : Type*} [Finite S] [Nonempty S] [MeasurableSpace S]
    [DecidableEq S] {m : ℕ} {A : Finset S} (hA : A.card < m) :
    prefixTail m A 0 = 1 := by
  have huniv : {ω : Fin 0 → S | (A ∪ Finset.univ.image ω).card < m} = Set.univ := by
    ext ω; simp [hA]
  rw [prefixTail, huniv, measure_univ]

private lemma lintegral_uniformOn_univ {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (f : S → ℝ≥0∞) :
    ∫⁻ x, f x ∂uniformOn (Set.univ : Set S) = ((Fintype.card S : ℝ≥0∞))⁻¹ * ∑ x : S, f x := by
  rw [lintegral_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [uniformOn_univ, Measure.count_singleton, one_div, mul_comm]

private lemma prefixTail_succ {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] (m : ℕ) (A : Finset S) (r : ℕ) :
    prefixTail m A (r + 1) =
      ((Fintype.card S : ℝ≥0∞))⁻¹ * ∑ x : S, prefixTail m (insert x A) r := by
  let e : S × (Fin r → S) ≃ᵐ (Fin (r + 1) → S) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ S) 0).symm
  have hmp : MeasurePreserving e
      ((uniformOn (Set.univ : Set S)).prod (uniformOnSampleMeasure r S))
      (uniformOnSampleMeasure (r + 1) S) := by
    rw [uniformOnSampleMeasure_def, uniformOnSampleMeasure_def]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (r + 1) ↦ uniformOn (Set.univ : Set S)) 0).symm
  let E : Set (Fin (r + 1) → S) := {ω | (A ∪ Finset.univ.image ω).card < m}
  have hpre : e ⁻¹' E =
      {p : S × (Fin r → S) | (insert p.1 A ∪ Finset.univ.image p.2).card < m} := by
    ext ⟨x, ω⟩
    simp only [Set.mem_preimage, E, Set.mem_ofPred_eq]
    have himg : Finset.univ.image (e (x, ω)) = insert x (Finset.univ.image ω) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.exists_fin_succ]
      constructor
      · rintro (h0 | ⟨i, hi⟩)
        · left; simpa [e] using h0.symm
        · right; exact ⟨i, by simpa [e] using hi⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · left; simp [e]
        · right; exact ⟨i, by simp [e]⟩
    rw [himg, Finset.union_insert, Finset.insert_union]
  have hmE' : MeasurableSet
      {p : S × (Fin r → S) | (insert p.1 A ∪ Finset.univ.image p.2).card < m} :=
    hpre ▸ (measurableSet_finite_pi (r + 1) E).preimage e.measurable
  rw [prefixTail, ← hmp.measure_preimage (measurableSet_finite_pi (r + 1) E).nullMeasurableSet,
    hpre, Measure.prod_apply hmE', lintegral_uniformOn_univ]
  congr 1

private noncomputable def prefixTailSum {S : Type*} [MeasurableSpace S]
    [DecidableEq S] (m : ℕ) (A : Finset S) : ℝ≥0∞ :=
  ∑' r : ℕ, prefixTail m A r

private lemma prefixTailSum_eq {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] {m : ℕ} (hm : m ≤ Fintype.card S) :
    ∀ k : ℕ, ∀ A : Finset S, m - A.card = k →
      prefixTailSum m A = (Fintype.card S : ℝ≥0∞) *
        ENNReal.ofReal ((harmonic (Fintype.card S - A.card) : ℝ) - harmonic (Fintype.card S - m))
  | 0, A, hA => by
    have hmA : m ≤ A.card := Nat.sub_eq_zero_iff_le.mp hA
    have hle : (harmonic (Fintype.card S - A.card) : ℝ) - harmonic (Fintype.card S - m) ≤ 0 :=
      sub_nonpos.mpr (harmonic_cast_mono (Nat.sub_le_sub_left hmA _))
    rw [ENNReal.ofReal_eq_zero.mpr hle, mul_zero, prefixTailSum]
    simp [prefixTail_zero_of_le hmA]
  | k + 1, A, hA => by
    let w := Fintype.card S
    have hAm : A.card < m := by omega
    have hAw : A.card < w := lt_of_lt_of_le hAm hm
    have hw_pos : 0 < w := Fintype.card_pos
    let C : ℝ := (w : ℝ) * ((harmonic (w - (A.card + 1)) : ℝ) - harmonic (w - m))
    have hC_nn : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (harmonic_cast_mono (Nat.sub_le_sub_left (Nat.succ_le_of_lt hAm) w)))
    have hIH : ∀ x ∈ Aᶜ, prefixTailSum m (insert x A) = ENNReal.ofReal C := fun x hx ↦ by
      have hcard : (insert x A).card = A.card + 1 :=
        Finset.card_insert_of_notMem (Finset.mem_compl.mp hx)
      have hrec := prefixTailSum_eq hm k (insert x A) (by omega)
      rw [hcard, ← ENNReal.ofReal_natCast w, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hrec
      exact hrec
    have hrec_ennreal : prefixTailSum m A = 1 + ((w : ℝ≥0∞))⁻¹ *
        ((A.card : ℝ≥0∞) * prefixTailSum m A +
          ((w - A.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal C) := by
      conv_lhs =>
        rw [prefixTailSum,
          tsum_eq_zero_add' (f := fun r ↦ prefixTail m A r) CompleteLattice.summable,
          prefixTail_zero_steps hAm]
      congr 1
      simp_rw [prefixTail_succ, ENNReal.tsum_mul_left]
      congr 1
      have htsum_sum : (∑' r : ℕ, ∑ x : S, prefixTail m (insert x A) r) =
          ∑ x : S, prefixTailSum m (insert x A) :=
        Summable.tsum_finsetSum (f := fun x r ↦ prefixTail m (insert x A) r)
          (fun _ _ ↦ CompleteLattice.summable)
      rw [htsum_sum, ← Finset.sum_add_sum_compl A (fun x ↦ prefixTailSum m (insert x A))]
      congr 1
      · rw [Finset.sum_congr rfl fun x hx ↦ by rw [Finset.insert_eq_of_mem hx],
          Finset.sum_const, nsmul_eq_mul]
      · rw [Finset.sum_congr rfl hIH, Finset.sum_const, Finset.card_compl, nsmul_eq_mul]
    let target : ℝ := (w : ℝ) / (w - A.card : ℕ) + C
    have hsum_le : prefixTailSum m A ≤ ENNReal.ofReal target := by
      rw [prefixTailSum, ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N ↦ ?_
      cases N with
      | zero => simp
      | succ N =>
        let G : ℕ → ℝ≥0∞ := fun n ↦ ∑ r ∈ Finset.range n, prefixTail m A r
        have hG_mono : G N ≤ G (N + 1) := by
          dsimp [G]; rw [Finset.sum_range_succ]; exact le_self_add
        have hG_step : G (N + 1) ≤ 1 + ((w : ℝ≥0∞))⁻¹ *
            ((A.card : ℝ≥0∞) * G (N + 1) +
              ((w - A.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal C) := by
          have h1 : G (N + 1) = 1 + ((w : ℝ≥0∞))⁻¹ * ((A.card : ℝ≥0∞) * G N +
              ∑ x ∈ Aᶜ, ∑ r ∈ Finset.range N, prefixTail m (insert x A) r) := by
            dsimp [G]
            rw [Finset.sum_range_succ', prefixTail_zero_steps hAm, add_comm]
            congr 1
            simp_rw [prefixTail_succ, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm, ← Finset.sum_add_sum_compl A]
            congr 1
            rw [Finset.sum_congr rfl fun x hx ↦
              Finset.sum_congr rfl fun r _ ↦ by rw [Finset.insert_eq_of_mem hx],
              Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ x ∈ Aᶜ, ∑ r ∈ Finset.range N, prefixTail m (insert x A) r ≤
              ((w - A.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
            calc ∑ x ∈ Aᶜ, ∑ r ∈ Finset.range N, prefixTail m (insert x A) r
                ≤ ∑ x ∈ Aᶜ, prefixTailSum m (insert x A) :=
                  Finset.sum_le_sum fun x _ ↦ sum_le_tsum (Finset.range N)
              _ = ((w - A.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
                  rw [Finset.sum_congr rfl hIH, Finset.sum_const, Finset.card_compl, nsmul_eq_mul]
          exact h1.le.trans (by gcongr)
        have hG_fin : G (N + 1) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _
        have hreal := ENNReal.toReal_mono (by finiteness) hG_step
        rw [ENNReal.toReal_add ENNReal.one_ne_top (by finiteness), ENNReal.toReal_one,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal hC_nn] at hreal
        have hwA_pos : (0 : ℝ) < ((w - A.card : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.sub_pos_of_lt hAw)
        have hmul := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg w)
        have hsimp : (w : ℝ) * (1 + (w : ℝ)⁻¹ *
            ((A.card : ℝ) * (G (N + 1)).toReal + ((w - A.card : ℕ) : ℝ) * C)) =
            (w : ℝ) + (A.card : ℝ) * (G (N + 1)).toReal + ((w - A.card : ℕ) : ℝ) * C := by
          field_simp; ring
        rw [hsimp] at hmul
        have hsub : ((w - A.card : ℕ) : ℝ) * (G (N + 1)).toReal ≤
            (w : ℝ) + ((w - A.card : ℕ) : ℝ) * C := by
          have h' : ((w : ℝ) - (A.card : ℝ)) * (G (N + 1)).toReal ≤
              (w : ℝ) + ((w - A.card : ℕ) : ℝ) * C := by linarith
          rwa [← Nat.cast_sub hAw.le] at h'
        have hdiv := div_le_div_of_nonneg_right hsub hwA_pos.le
        rw [mul_div_cancel_left₀ _ hwA_pos.ne', add_div,
          mul_div_cancel_left₀ _ hwA_pos.ne'] at hdiv
        change G (N + 1) ≤ ENNReal.ofReal target
        rw [← ENNReal.ofReal_toReal hG_fin]
        exact ENNReal.ofReal_le_ofReal hdiv
    have hsum_fin : prefixTailSum m A ≠ ⊤ := (lt_of_le_of_lt hsum_le ENNReal.ofReal_lt_top).ne
    have hreal := congrArg ENNReal.toReal hrec_ennreal
    rw [ENNReal.toReal_add ENNReal.one_ne_top (by finiteness), ENNReal.toReal_one,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hC_nn] at hreal
    have hwA_pos : (0 : ℝ) < ((w - A.card : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hAw)
    have hmul := congrArg ((w : ℝ) * ·) hreal
    have hsimp : (w : ℝ) * (1 + (w : ℝ)⁻¹ * ((A.card : ℝ) * (prefixTailSum m A).toReal +
        ((w - A.card : ℕ) : ℝ) * C)) =
        (w : ℝ) + (A.card : ℝ) * (prefixTailSum m A).toReal + ((w - A.card : ℕ) : ℝ) * C := by
      field_simp; ring
    rw [hsimp] at hmul
    have hsub : ((w - A.card : ℕ) : ℝ) * (prefixTailSum m A).toReal =
        (w : ℝ) + ((w - A.card : ℕ) : ℝ) * C := by
      have h' : ((w : ℝ) - (A.card : ℝ)) * (prefixTailSum m A).toReal =
          (w : ℝ) + ((w - A.card : ℕ) : ℝ) * C := by linarith
      rwa [← Nat.cast_sub hAw.le] at h'
    have hdiv := congrArg (· / ((w - A.card : ℕ) : ℝ)) hsub
    rw [mul_div_cancel_left₀ _ hwA_pos.ne', add_div, mul_div_cancel_left₀ _ hwA_pos.ne'] at hdiv
    have hharm : (w : ℝ) / (w - A.card : ℕ) + C =
        (w : ℝ) * ((harmonic (w - A.card) : ℝ) - harmonic (w - m)) := by
      have hsucc : w - (A.card + 1) + 1 = w - A.card := by omega
      dsimp [C]
      rw [← hsucc, harmonic_succ, hsucc, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hne : ((w - A.card : ℕ) : ℝ) ≠ 0 := hwA_pos.ne'
      field_simp; ring
    rw [← ENNReal.ofReal_toReal hsum_fin, hdiv, hharm,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Exact expected value in `ℝ≥0∞` of `partialCoverDraws m` under `uniformOnSeqMeasure S` for
`m ≤ Fintype.card S`:
`Fintype.card S * (harmonic (Fintype.card S) - harmonic (Fintype.card S - m))`. -/
theorem lintegral_partialCoverDraws {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {m : ℕ} (hm : m ≤ Fintype.card S) :
    ∫⁻ ω, ENat.toENNReal (partialCoverDraws m ω) ∂uniformOnSeqMeasure S =
      (Fintype.card S : ℝ≥0∞) *
        ENNReal.ofReal ((harmonic (Fintype.card S) : ℝ) - harmonic (Fintype.card S - m)) := by
  classical
  have hmeas_lt : ∀ r : ℕ,
      MeasurableSet {ω : ℕ → S | (r : WithTop ℕ) < partialCoverDraws m ω} := fun r ↦
    (measurableSet_Ioi : MeasurableSet (Set.Ioi (r : WithTop ℕ))).preimage
      (measurable_partialCoverDraws m)
  have hlt_eq : ∫⁻ ω, ENat.toENNReal (partialCoverDraws m ω) ∂uniformOnSeqMeasure S =
      ∑' r : ℕ, uniformOnSeqMeasure S {ω | (r : WithTop ℕ) < partialCoverDraws m ω} := by
    simp_rw [enat_toENNReal_eq_encard_Iio]
    exact lintegral_encard_setOf_eq_tsum (uniformOnSeqMeasure S) hmeas_lt
  have hterm : ∀ r : ℕ,
      uniformOnSeqMeasure S {ω | (r : WithTop ℕ) < partialCoverDraws m ω} =
        prefixTail m (∅ : Finset S) r := by
    intro r
    have hset : {ω : ℕ → S | (r : WithTop ℕ) < partialCoverDraws m ω} =
        (fun (ω : ℕ → S) (j : Fin r) ↦ ω j) ⁻¹'
          {ω' : Fin r → S | ((∅ : Finset S) ∪ Finset.univ.image ω').card < m} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, lt_partialCoverDraws_iff,
        Finset.empty_union, finset_image_prefix_eq_range]
    rw [hset, prefixTail]
    exact (measurePreserving_prefix_uniformOnSeqMeasure r).measure_preimage
      (measurableSet_finite_pi r _).nullMeasurableSet
  rw [hlt_eq]
  simp_rw [hterm]
  rw [← prefixTailSum]
  simpa using prefixTailSum_eq hm m (∅ : Finset S) (by simp)

/-- Real-valued `.toReal` expectation of `partialCoverDraws m` under `uniformOnSeqMeasure S` for
`m ≤ Fintype.card S`. -/
theorem toReal_lintegral_partialCoverDraws {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {m : ℕ} (hm : m ≤ Fintype.card S) :
    (∫⁻ ω, ENat.toENNReal (partialCoverDraws m ω) ∂uniformOnSeqMeasure S).toReal =
      (Fintype.card S : ℝ) *
        ((harmonic (Fintype.card S) : ℝ) - harmonic (Fintype.card S - m)) := by
  have hnonneg : 0 ≤ (harmonic (Fintype.card S) : ℝ) - harmonic (Fintype.card S - m) :=
    sub_nonneg.mpr (harmonic_cast_mono (Nat.sub_le _ _))
  rw [lintegral_partialCoverDraws hm, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hnonneg]

/-- Bochner expectation of `(ENat.toENNReal (partialCoverDraws m ω)).toReal` under
`uniformOnSeqMeasure S` for `m ≤ Fintype.card S`. -/
theorem integral_toReal_partialCoverDraws {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {m : ℕ} (hm : m ≤ Fintype.card S) :
    ∫ ω, (ENat.toENNReal (partialCoverDraws m ω)).toReal ∂uniformOnSeqMeasure S =
      (Fintype.card S : ℝ) *
        ((harmonic (Fintype.card S) : ℝ) - harmonic (Fintype.card S - m)) := by
  have hmeas : Measurable fun ω ↦ ENat.toENNReal (partialCoverDraws (S := S) m ω) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (measurable_partialCoverDraws m)
  have hlt_top : ∫⁻ ω, ENat.toENNReal (partialCoverDraws m ω) ∂uniformOnSeqMeasure S ≠ ⊤ := by
    rw [lintegral_partialCoverDraws hm]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hlt_top),
    toReal_lintegral_partialCoverDraws hm]

/-- Strict Euler--Mascheroni lower bound on the partial coupon-collector harmonic expectation. -/
theorem mul_log_add_eulerMascheroni_sub_harmonic_lt {S : Type*} [Fintype S] [Nonempty S]
    (m : ℕ) :
    (Fintype.card S : ℝ) *
        (Real.log (Fintype.card S) + Real.eulerMascheroniConstant -
          harmonic (Fintype.card S - m)) <
      (Fintype.card S : ℝ) *
        ((harmonic (Fintype.card S) : ℝ) - harmonic (Fintype.card S - m)) := by
  have hw_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (Fintype.card S)
  rw [Real.eulerMascheroniSeq', ite_eq_right_iff.mpr fun h ↦ absurd h Fintype.card_ne_zero] at hlt
  exact mul_lt_mul_of_pos_left (by linarith) hw_pos

/-- Strict Euler--Mascheroni upper bound on the partial coupon-collector harmonic expectation. -/
theorem mul_harmonic_sub_lt_mul_log_add_one_add_eulerMascheroni {S : Type*} [Fintype S]
    [Nonempty S] (m : ℕ) :
    (Fintype.card S : ℝ) *
        ((harmonic (Fintype.card S) : ℝ) - harmonic (Fintype.card S - m)) <
      (Fintype.card S : ℝ) *
        (Real.log (Fintype.card S + 1) + Real.eulerMascheroniConstant -
          harmonic (Fintype.card S - m)) := by
  have hw_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (Fintype.card S)
  rw [Real.eulerMascheroniSeq] at hlt
  exact mul_lt_mul_of_pos_left (by linarith) hw_pos

end ExpectedPartialCover

/-! ### Subset tail upper bounds -/

section TailUpperBounds

/-- Exact probability under `uniformOnSampleMeasure r S` that all `r` draws miss a finset `T`. -/
theorem uniformOnSampleMeasure_disjoint_range {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (r : ℕ) (T : Finset S) :
    (uniformOnSampleMeasure r S).real {ω : Fin r → S | Disjoint (T : Set S) (Set.range ω)} =
      (1 - (T.card : ℝ) / (Fintype.card S : ℝ)) ^ r := by
  classical
  have hset : {ω : Fin r → S | Disjoint (T : Set S) (Set.range ω)} =
      Set.univ.pi fun _ : Fin r ↦ ((Tᶜ : Finset S) : Set S) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.disjoint_left, Finset.mem_coe, Set.mem_range, not_exists,
      Set.mem_pi, Set.mem_univ, Finset.coe_compl, Set.mem_compl_iff, true_implies]
    exact ⟨fun h i hi ↦ h hi i rfl, fun h x hx i hi ↦ h i (hi ▸ hx)⟩
  rw [hset, measureReal_def, uniformOnSampleMeasure_def, Measure.pi_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, TauCeti.Probability.uniformOn_toReal]
  have hcard1 : Nat.card {x : S // x ∈ (Set.univ ∩ ((Tᶜ : Finset S) : Set S))} =
      Fintype.card S - T.card := by
    rw [Set.inter_comm, Set.inter_univ, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard,
      Set.ncard_coe_finset, Finset.card_compl]
  have hcard2 : Nat.card {x : S // x ∈ (Set.univ : Set S)} = Fintype.card S := by
    rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card]
  rw [hcard1, hcard2, Nat.cast_sub (Finset.card_le_univ T)]
  have hw0 : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1; field_simp

/-- Extended-real joint avoidance probability under `uniformOnSeqMeasure S`: the probability that
none of the first `T` draws falls in `A : Finset S` equals
`(uniformOn Set.univ (A : Set S)ᶜ) ^ T`. -/
theorem uniformOnSeqMeasure_forall_lt_not_mem (S : Type*) [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (A : Finset S) (T : ℕ) :
    uniformOnSeqMeasure S {ω : ℕ → S | ∀ j < T, ω j ∉ A} =
      (uniformOn (Set.univ : Set S) (A : Set S)ᶜ) ^ T := by
  have hset : {ω : ℕ → S | ∀ j < T, ω j ∉ A} =
      ((Finset.range T : Set ℕ).pi fun _ ↦ (A : Set S)ᶜ) := by
    ext ω; simp
  rw [hset, uniformOnSeqMeasure_def, Measure.infinitePi_pi]
  · simp
  · intro _ _
    exact (Set.toFinite (A : Set S)).measurableSet.compl

/-- Real-valued joint avoidance probability under `uniformOnSeqMeasure S`: for any `A : Finset S`
and `T : ℕ`, the probability that none of the first `T` draws lands in `A` equals
`(1 - (A.card : ℝ) / (Fintype.card S : ℝ)) ^ T`. -/
theorem uniformOnSeqMeasure_forall_lt_not_mem_real {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (A : Finset S) (T : ℕ) :
    (uniformOnSeqMeasure S).real {ω : ℕ → S | ∀ j < T, ω j ∉ A} =
      (1 - (A.card : ℝ) / (Fintype.card S : ℝ)) ^ T := by
  have hpre : {ω : ℕ → S | ∀ j < T, ω j ∉ A} =
      (fun (ω : ℕ → S) (j : Fin T) ↦ ω j) ⁻¹'
        {ω' : Fin T → S | Disjoint (A : Set S) (Set.range ω')} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.disjoint_left, Finset.mem_coe,
      Set.mem_range, not_exists]
    exact ⟨fun h x hx j hj ↦ h j.val j.isLt (hj ▸ hx),
      fun h j hj hjA ↦ h hjA ⟨j, hj⟩ rfl⟩
  rw [hpre, (measurePreserving_prefix_uniformOnSeqMeasure T).measureReal_preimage
    (measurableSet_finite_pi T _).nullMeasurableSet,
    uniformOnSampleMeasure_disjoint_range T A]

private lemma prod_range_one_sub_div {w q : ℕ} (hq : q ≤ w) :
    ∏ i ∈ Finset.range q, (1 - (1 : ℝ) / ((w - i : ℕ) : ℝ)) = 1 - (q : ℝ) / (w : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq_le : q ≤ w := Nat.le_of_succ_le hq
    have hw_pos : (0 : ℝ) < (w : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_succ q) hq
    have hwq_pos : (0 : ℝ) < ((w - q : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hq)
    rw [Finset.prod_range_succ, ih hq_le]
    have hsub : ((w - q : ℕ) : ℝ) = (w : ℝ) - (q : ℝ) := Nat.cast_sub hq_le
    field_simp; rw [hsub]; push_cast; ring

private lemma sum_range_inv_sub {w q : ℕ} (hq : q ≤ w) :
    ∑ i ∈ Finset.range q, ((w - i : ℕ) : ℝ)⁻¹ = (harmonic w : ℝ) - harmonic (w - q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsucc : w - (q + 1) + 1 = w - q := by omega
    have hharm : (harmonic (w - q) : ℝ) =
        (harmonic (w - (q + 1)) : ℝ) + ((w - q : ℕ) : ℝ)⁻¹ := by
      conv_lhs => rw [← hsucc, harmonic_succ, hsucc]
      push_cast; ring
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hq), hharm]
    ring

/-- Union bound over `(g + 1)`-subsets for the partial-cover tail probability on `Fin r → S`. -/
theorem uniformOnSampleMeasure_card_image_lt_le_choose_mul_prod {S : Type*} [Fintype S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    {g : ℕ} (hg : g < Fintype.card S) (r : ℕ) :
    (uniformOnSampleMeasure r S).real
        {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g} ≤
      ((Fintype.card S).choose (g + 1) : ℝ) *
        ∏ i ∈ Finset.range (g + 1), (1 - (1 : ℝ) / ((Fintype.card S - i : ℕ) : ℝ)) ^ r := by
  let w := Fintype.card S
  have hq : g + 1 ≤ w := hg
  have hunion : {ω : Fin r → S | (Finset.univ.image ω).card < w - g} =
      ⋃ T ∈ (Finset.univ : Finset S).powersetCard (g + 1),
        {ω : Fin r → S | Disjoint (T : Set S) (Set.range ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, exists_prop]
    constructor
    · intro hlt
      have hcompl : g + 1 ≤ (Finset.univ.image ω)ᶜ.card := by rw [Finset.card_compl]; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl
      refine ⟨T, hTcard, Set.disjoint_left.mpr ?_⟩
      rintro x hxT ⟨i, rfl⟩
      exact (Finset.mem_compl.mp (hTsub hxT)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rintro ⟨T, hTcard, hdisj⟩
      have hsub : T ⊆ (Finset.univ.image ω)ᶜ := fun x hxT ↦ by
        rw [Finset.mem_compl, Finset.mem_image]
        rintro ⟨i, _, rfl⟩
        exact Set.disjoint_left.mp hdisj hxT ⟨i, rfl⟩
      have hcard_le : g + 1 ≤ (Finset.univ.image ω)ᶜ.card := by
        simpa [hTcard] using Finset.card_le_card hsub
      rw [Finset.card_compl] at hcard_le; omega
  have hmeas_union :
      (uniformOnSampleMeasure r S) {ω : Fin r → S | (Finset.univ.image ω).card < w - g} ≤
        ∑ T ∈ (Finset.univ : Finset S).powersetCard (g + 1),
          (uniformOnSampleMeasure r S) {ω : Fin r → S | Disjoint (T : Set S) (Set.range ω)} := by
    rw [hunion]; exact measure_biUnion_finset_le _ _
  have hreal_le := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hmeas_union
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)] at hreal_le
  have hterm : ∀ T ∈ (Finset.univ : Finset S).powersetCard (g + 1),
      (uniformOnSampleMeasure r S).real {ω : Fin r → S | Disjoint (T : Set S) (Set.range ω)} =
        (1 - ((g + 1 : ℕ) : ℝ) / (w : ℝ)) ^ r := fun T hT ↦ by
    rw [uniformOnSampleMeasure_disjoint_range, (Finset.mem_powersetCard.mp hT).2]
  calc (uniformOnSampleMeasure r S).real {ω : Fin r → S | (Finset.univ.image ω).card < w - g}
      ≤ ∑ T ∈ (Finset.univ : Finset S).powersetCard (g + 1),
          (uniformOnSampleMeasure r S).real {ω : Fin r → S | Disjoint (T : Set S) (Set.range ω)} :=
        hreal_le
    _ = ∑ _T ∈ (Finset.univ : Finset S).powersetCard (g + 1),
          (1 - ((g + 1 : ℕ) : ℝ) / (w : ℝ)) ^ r :=
        Finset.sum_congr rfl hterm
    _ = (w.choose (g + 1) : ℝ) * (1 - ((g + 1 : ℕ) : ℝ) / (w : ℝ)) ^ r := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    _ = (w.choose (g + 1) : ℝ) *
          ∏ i ∈ Finset.range (g + 1), (1 - (1 : ℝ) / ((w - i : ℕ) : ℝ)) ^ r := by
        rw [← prod_range_one_sub_div hq, Finset.prod_pow]

/-- Exponential-harmonic upper tail bound for missing more than `g` coupons in `r` draws. -/
theorem uniformOnSampleMeasure_card_image_lt_le_exp_harmonic {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    {g : ℕ} (hg : g < Fintype.card S) (r : ℕ) :
    (uniformOnSampleMeasure r S).real
        {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g} ≤
      ((Fintype.card S).choose (g + 1) : ℝ) *
        Real.exp (-(r : ℝ) * ((harmonic (Fintype.card S) : ℝ) -
          harmonic (Fintype.card S - (g + 1)))) := by
  let w := Fintype.card S
  have hq : g + 1 ≤ w := hg
  refine (uniformOnSampleMeasure_card_image_lt_le_choose_mul_prod hg r).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hterm_nn : ∀ i ∈ Finset.range (g + 1), 0 ≤ 1 - (1 : ℝ) / ((w - i : ℕ) : ℝ) := fun i hi ↦ by
    have h1 : (1 : ℝ) ≤ ((w - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hq)
    rw [sub_nonneg, div_le_one (by positivity)]; exact h1
  have hprod : ∏ i ∈ Finset.range (g + 1), (1 - (1 : ℝ) / ((w - i : ℕ) : ℝ)) ^ r ≤
      ∏ i ∈ Finset.range (g + 1), Real.exp (-(r : ℝ) / ((w - i : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun i hi ↦ pow_nonneg (hterm_nn i hi) r) fun i hi ↦ ?_
    calc (1 - (1 : ℝ) / ((w - i : ℕ) : ℝ)) ^ r
        ≤ (Real.exp (-((1 : ℝ) / ((w - i : ℕ) : ℝ)))) ^ r :=
          pow_le_pow_left₀ (hterm_nn i hi) (Real.one_sub_le_exp_neg _) r
      _ = Real.exp (-(r : ℝ) / ((w - i : ℕ) : ℝ)) := by
          rw [← Real.exp_natCast_mul]; congr 1; ring
  refine hprod.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  have hsum_eq : ∑ i ∈ Finset.range (g + 1), -(r : ℝ) / ((w - i : ℕ) : ℝ) =
      -(r : ℝ) * ∑ i ∈ Finset.range (g + 1), ((w - i : ℕ) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ div_eq_mul_inv (-(r : ℝ)) _
  rw [hsum_eq, sum_range_inv_sub hq]

/-- Exponential-linear upper tail bound for missing more than `g` coupons in `r` draws. -/
theorem uniformOnSampleMeasure_card_image_lt_le_exp_div {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    {g : ℕ} (hg : g < Fintype.card S) (r : ℕ) :
    (uniformOnSampleMeasure r S).real
        {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g} ≤
      ((Fintype.card S).choose (g + 1) : ℝ) *
        Real.exp (-(r : ℝ) * (g + 1 : ℝ) / (Fintype.card S : ℝ)) := by
  let w := Fintype.card S
  have hq : g + 1 ≤ w := hg
  refine (uniformOnSampleMeasure_card_image_lt_le_choose_mul_prod hg r).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← (Finset.prod_pow (Finset.range (g + 1)) r
    (fun i ↦ 1 - (1 : ℝ) / ((Fintype.card S - i : ℕ) : ℝ))).symm,
    prod_range_one_sub_div hq, Nat.cast_add, Nat.cast_one]
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : 0 ≤ 1 - (g + 1 : ℝ) / (w : ℝ) := by
    rw [sub_nonneg, div_le_one hw_pos]; exact_mod_cast hq
  calc (1 - (g + 1 : ℝ) / (w : ℝ)) ^ r
      ≤ (Real.exp (-((g + 1 : ℝ) / (w : ℝ)))) ^ r :=
        pow_le_pow_left₀ hsub (Real.one_sub_le_exp_neg _) r
    _ = Real.exp (-(r : ℝ) * (g + 1 : ℝ) / (w : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma pow_div_exp_le_factorial (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ (n + 1) / Real.exp n ≤ ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 + ((n + 1 : ℕ) : ℝ)⁻¹) ^ (n + 1) ≤ Real.exp 1 := by
      have h1 : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ ≤ Real.exp (((n + 1 : ℕ) : ℝ)⁻¹) := by
        linarith [Real.add_one_le_exp (((n + 1 : ℕ) : ℝ)⁻¹)]
      calc (1 + ((n + 1 : ℕ) : ℝ)⁻¹) ^ (n + 1)
          ≤ (Real.exp (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (n + 1) :=
            pow_le_pow_left₀ (by positivity) h1 (n + 1)
        _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
    have hid : ((n + 2 : ℕ) : ℝ) ^ (n + 2) / Real.exp (n + 1 : ℕ) =
        ((n + 2 : ℕ) : ℝ) * (((1 + ((n + 1 : ℕ) : ℝ)⁻¹) ^ (n + 1)) / Real.exp 1) *
          (((n + 1 : ℕ) : ℝ) ^ (n + 1) / Real.exp n) := by
      have hbase : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ = ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        field_simp; push_cast; ring
      have hexp : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_comm, Real.exp_add]
      rw [hbase, div_pow, pow_succ ((n + 2 : ℕ) : ℝ) (n + 1), hexp]
      field_simp
    rw [hid, Nat.factorial_succ, Nat.cast_mul]
    have hfrac : (1 + ((n + 1 : ℕ) : ℝ)⁻¹) ^ (n + 1) / Real.exp 1 ≤ 1 :=
      (div_le_one (Real.exp_pos 1)).mpr hstep
    calc ((n + 2 : ℕ) : ℝ) * ((1 + ((n + 1 : ℕ) : ℝ)⁻¹) ^ (n + 1) / Real.exp 1) *
          (((n + 1 : ℕ) : ℝ) ^ (n + 1) / Real.exp n)
        ≤ ((n + 2 : ℕ) : ℝ) * 1 * ((n + 1).factorial : ℝ) := by gcongr
      _ = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by rw [mul_one]

/-- Power-law upper tail bound for `Fin r → S` when
`r ≥ χ * w * (Real.log w + Real.eulerMascheroniConstant - harmonic g)`. -/
theorem uniformOnSampleMeasure_card_image_lt_le_rpow {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    {g r : ℕ} {χ : ℝ} (hg : g < Fintype.card S)
    (hr : χ * (Fintype.card S : ℝ) *
      (Real.log (Fintype.card S) + Real.eulerMascheroniConstant - harmonic g) ≤ (r : ℝ)) :
    (uniformOnSampleMeasure r S).real
        {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g} ≤
      (Fintype.card S : ℝ) ^ ((g + 1 : ℝ) * (-χ + 1)) *
        Real.exp ((g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant) + g) /
          (g + 1 : ℝ) ^ (g + 1) := by
  let w := Fintype.card S
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hchoose : (w.choose (g + 1) : ℝ) ≤
      (w : ℝ) ^ (g + 1) * Real.exp g / (g + 1 : ℝ) ^ (g + 1) := by
    have hdesc : ((g + 1).factorial : ℝ) * (w.choose (g + 1) : ℝ) ≤ (w : ℝ) ^ (g + 1) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose w (g + 1)).symm.le.trans
        (Nat.descFactorial_le_pow w (g + 1))
    have hfact_pos : (0 : ℝ) < ((g + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1 : (w.choose (g + 1) : ℝ) ≤ (w : ℝ) ^ (g + 1) * (((g + 1).factorial : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hfact_pos]; simpa [mul_comm] using hdesc
    have h2 : ((g + 1 : ℕ) : ℝ) ^ (g + 1) / Real.exp g ≤ ((g + 1).factorial : ℝ) :=
      pow_div_exp_le_factorial g
    have h3 : (((g + 1).factorial : ℝ))⁻¹ ≤ Real.exp g / ((g + 1 : ℕ) : ℝ) ^ (g + 1) := by
      rw [← one_div, div_le_div_iff₀ hfact_pos (by positivity)]
      rw [div_le_iff₀ (Real.exp_pos _)] at h2
      linarith
    calc (w.choose (g + 1) : ℝ)
        ≤ (w : ℝ) ^ (g + 1) * (((g + 1).factorial : ℝ))⁻¹ := h1
      _ ≤ (w : ℝ) ^ (g + 1) * (Real.exp g / ((g + 1 : ℕ) : ℝ) ^ (g + 1)) := by gcongr
      _ = (w : ℝ) ^ (g + 1) * Real.exp g / (g + 1 : ℝ) ^ (g + 1) := by push_cast; ring
  have hexp_le : Real.exp (-(r : ℝ) * (g + 1 : ℝ) / (w : ℝ)) ≤
      (w : ℝ) ^ ((g + 1 : ℝ) * (-χ)) *
        Real.exp ((g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant)) := by
    have harg : -(r : ℝ) * (g + 1 : ℝ) / (w : ℝ) ≤
        (g + 1 : ℝ) * (-χ) * Real.log (w : ℝ) +
          (g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant) := by
      have hr' : -(r : ℝ) ≤ -(χ * (w : ℝ) *
          (Real.log w + Real.eulerMascheroniConstant - harmonic g)) := neg_le_neg hr
      calc -(r : ℝ) * (g + 1 : ℝ) / (w : ℝ)
          ≤ -(χ * (w : ℝ) * (Real.log w + Real.eulerMascheroniConstant - harmonic g)) *
              (g + 1 : ℝ) / (w : ℝ) := by gcongr
        _ = (g + 1 : ℝ) * (-χ) * Real.log (w : ℝ) +
              (g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant) := by
            field_simp; ring
    rw [Real.rpow_def_of_pos hw_pos, mul_comm (Real.log (w : ℝ)), ← Real.exp_add]
    exact Real.exp_le_exp.mpr harg
  have hpow_split : (w : ℝ) ^ ((g + 1 : ℝ) * (-χ + 1)) =
      (w : ℝ) ^ (g + 1) * (w : ℝ) ^ ((g + 1 : ℝ) * (-χ)) := by
    have heq : (g + 1 : ℝ) * (-χ + 1) = (g + 1 : ℝ) * (-χ) + ((g + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq, Real.rpow_add hw_pos, Real.rpow_natCast, mul_comm]
  refine (uniformOnSampleMeasure_card_image_lt_le_exp_div hg r).trans ?_
  calc (w.choose (g + 1) : ℝ) * Real.exp (-(r : ℝ) * (g + 1 : ℝ) / (w : ℝ))
      ≤ ((w : ℝ) ^ (g + 1) * Real.exp g / (g + 1 : ℝ) ^ (g + 1)) *
          ((w : ℝ) ^ ((g + 1 : ℝ) * (-χ)) *
            Real.exp ((g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant))) := by
        gcongr
    _ = ((w : ℝ) ^ (g + 1) * (w : ℝ) ^ ((g + 1 : ℝ) * (-χ))) *
          (Real.exp ((g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant)) *
            Real.exp g) / (g + 1 : ℝ) ^ (g + 1) := by ring
    _ = (w : ℝ) ^ ((g + 1 : ℝ) * (-χ + 1)) *
          Real.exp ((g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant) + g) /
            (g + 1 : ℝ) ^ (g + 1) := by rw [← hpow_split, ← Real.exp_add]

/-- Sequence-level power-law upper tail bound for `partialCoverDraws (w - g)` at the ceiling
threshold `⌈χ * w * (Real.log w + Real.eulerMascheroniConstant - harmonic g)⌉₊`. -/
theorem uniformOnSeqMeasure_partialCoverDraws_gt_ceil_le {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {g : ℕ} {χ : ℝ}
    (hg : g < Fintype.card S) :
    (uniformOnSeqMeasure S).real
        {ω | ((⌈χ * (Fintype.card S : ℝ) *
            (Real.log (Fintype.card S) + Real.eulerMascheroniConstant -
              harmonic g)⌉₊ : ℕ) : WithTop ℕ) <
          partialCoverDraws (Fintype.card S - g) ω} ≤
      (Fintype.card S : ℝ) ^ ((g + 1 : ℝ) * (-χ + 1)) *
        Real.exp ((g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant) + g) /
          (g + 1 : ℝ) ^ (g + 1) := by
  classical
  let r : ℕ := ⌈χ * (Fintype.card S : ℝ) *
    (Real.log (Fintype.card S) + Real.eulerMascheroniConstant - harmonic g)⌉₊
  rw [uniformOnSeqMeasure_coe_lt_partialCoverDraws r (Fintype.card S - g)]
  exact uniformOnSampleMeasure_card_image_lt_le_rpow hg (Nat.le_ceil _)

/-- Real-valued `+ 1` shifted sequence-level power-law upper tail bound for
`partialCoverDraws (w - g)`. -/
theorem uniformOnSeqMeasure_partialCoverDraws_gt_add_one_le {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {g : ℕ} {χ : ℝ}
    (hg : g < Fintype.card S) (hχ : 1 < χ) :
    (uniformOnSeqMeasure S).real
        {ω | ENNReal.ofReal (χ * (Fintype.card S : ℝ) *
            (Real.log (Fintype.card S) + Real.eulerMascheroniConstant -
              harmonic g) + 1) <
          ENat.toENNReal (partialCoverDraws (Fintype.card S - g) ω)} ≤
      (Fintype.card S : ℝ) ^ ((g + 1 : ℝ) * (-χ + 1)) *
        Real.exp ((g + 1 : ℝ) * χ * (harmonic g - Real.eulerMascheroniConstant) + g) /
          (g + 1 : ℝ) ^ (g + 1) := by
  let T : ℝ := χ * (Fintype.card S : ℝ) *
    (Real.log (Fintype.card S) + Real.eulerMascheroniConstant - harmonic g)
  have hlog_pos : 0 < Real.log (Fintype.card S) + Real.eulerMascheroniConstant - harmonic g := by
    have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant g
    rw [Real.eulerMascheroniSeq] at hlt
    have hlog : Real.log ((g : ℝ) + 1) ≤ Real.log (Fintype.card S) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hg)
    linarith
  have hT_nonneg : 0 ≤ T :=
    mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hlog_pos.le
  have hsub :
      {ω : ℕ → S | ENNReal.ofReal (T + 1) <
          ENat.toENNReal (partialCoverDraws (Fintype.card S - g) ω)} ⊆
        {ω : ℕ → S | ((⌈T⌉₊ : ℕ) : WithTop ℕ) < partialCoverDraws (Fintype.card S - g) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    cases h : partialCoverDraws (Fintype.card S - g) ω with
    | top => simp
    | coe k =>
      rw [h] at hω
      have hk : ENNReal.ofReal (T + 1) < (k : ℝ≥0∞) := by
        have hk' : ENNReal.ofReal (T + 1) < ENat.toENNReal (k : ENat) := hω
        rwa [ENat.toENNReal_coe] at hk'
      have hk_pos : 0 < k := by
        by_contra! hk0
        have hk0' : k = 0 := Nat.eq_zero_of_le_zero hk0
        subst hk0'; simp at hk
      rw [← ENNReal.ofReal_natCast k,
        ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hk_pos)] at hk
      exact WithTop.coe_lt_coe.mpr (by exact_mod_cast (Nat.ceil_lt_add_one hT_nonneg).trans hk)
  exact (measureReal_mono hsub).trans (uniformOnSeqMeasure_partialCoverDraws_gt_ceil_le hg)

end TailUpperBounds

/-! ### Second moment, Chebyshev lower bound, and `Fin 2` witnesses -/

section ChebyshevLowerAndWitnesses

private lemma missedCoupons_eq_sum_indicator {S : Type*} [Fintype S] [DecidableEq S] (r : ℕ) :
    (fun ω : Fin r → S ↦ ((Fintype.card S - (Finset.univ.image ω).card : ℕ) : ℝ)) =
      ∑ s : S, fun ω : Fin r → S ↦ if s ∈ Finset.univ.image ω then (0 : ℝ) else 1 := by
  ext ω
  rw [Finset.sum_apply, ← Finset.card_compl]
  have hsum : ∑ s : S, (if s ∈ Finset.univ.image ω then (0 : ℝ) else 1) =
      ∑ s ∈ (Finset.univ : Finset S) with s ∈ (Finset.univ.image ω)ᶜ, (1 : ℝ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp_all
  have hfilt : (Finset.univ.filter (· ∈ (Finset.univ.image ω)ᶜ)) = (Finset.univ.image ω)ᶜ := by
    ext s; simp
  rw [hsum, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma indicator_missed_integral {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] (r : ℕ) (s : S) :
    ∫ ω : Fin r → S, (if s ∈ Finset.univ.image ω then (0 : ℝ) else 1)
        ∂uniformOnSampleMeasure r S =
      (1 - 1 / (Fintype.card S : ℝ)) ^ r := by
  let E : Set (Fin r → S) := {ω | Disjoint (({s} : Finset S) : Set S) (Set.range ω)}
  have hind : (fun ω : Fin r → S ↦ if s ∈ Finset.univ.image ω then (0 : ℝ) else 1) =
      E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hs : s ∈ Finset.univ.image ω
    · have hnE : ω ∉ E := by
        simp only [E, Set.mem_ofPred_eq, Set.disjoint_left, Finset.coe_singleton,
          Set.mem_singleton_iff, Set.mem_range, not_forall, not_not]
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs; exact ⟨s, rfl, i, hi⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), Set.indicator_of_notMem hnE]
    · have hE : ω ∈ E := by
        simp only [E, Set.mem_ofPred_eq, Set.disjoint_left, Finset.coe_singleton,
          Set.mem_singleton_iff, Set.mem_range, forall_eq]
        rintro ⟨i, hi⟩; exact hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), Set.indicator_of_mem hE]
  rw [hind, integral_indicator (measurableSet_finite_pi r E), setIntegral_const, smul_eq_mul,
    mul_one]
  simpa [E, ← measureReal_def] using uniformOnSampleMeasure_disjoint_range r {s}

private lemma memLp_of_finite_uniformSample {S : Type*} [Finite S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (r : ℕ) (f : (Fin r → S) → ℝ) :
    MemLp f 2 (uniformOnSampleMeasure r S) := by
  cases nonempty_fintype S
  have hmeas : Measurable f := fun s _ ↦ measurableSet_finite_pi r _
  let M : ℝ := (Finset.univ : Finset (Fin r → S)).sup' Finset.univ_nonempty (fun ω ↦ ‖f ω‖)
  exact MemLp.of_bound hmeas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ Finset.le_sup' (fun ω ↦ ‖f ω‖) (Finset.mem_univ ω))

/-- Exact expected number of missed coupons after `r` independent uniform draws. -/
theorem integral_missedCoupons_eq {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] (r : ℕ) :
    ∫ ω : Fin r → S, ((Fintype.card S - (Finset.univ.image ω).card : ℕ) : ℝ)
        ∂uniformOnSampleMeasure r S =
      (Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r := by
  rw [missedCoupons_eq_sum_indicator r, Finset.sum_fn,
    MeasureTheory.integral_finsetSum _ fun s _ ↦
      (memLp_of_finite_uniformSample r _).integrable one_le_two]
  simp_rw [indicator_missed_integral, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Variance upper bound for missed coupons after `r` independent uniform draws (by negative
correlation of indicator variables). -/
theorem variance_missedCoupons_le {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] (r : ℕ) :
    variance (fun ω : Fin r → S ↦ ((Fintype.card S - (Finset.univ.image ω).card : ℕ) : ℝ))
        (uniformOnSampleMeasure r S) ≤
      (Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r := by
  let μ := uniformOnSampleMeasure r S
  let I : S → (Fin r → S) → ℝ := fun s ω ↦ if s ∈ Finset.univ.image ω then 0 else 1
  let p : ℝ := (1 - 1 / (Fintype.card S : ℝ)) ^ r
  have hI_mean : ∀ s : S, μ[I s] = p := indicator_missed_integral r
  have hI_diag : ∀ s : S, cov[I s, I s; μ] ≤ p := fun s ↦ by
    rw [covariance_self (memLp_of_finite_uniformSample r (I s)).aemeasurable,
      variance_eq_sub (memLp_of_finite_uniformSample r (I s)), hI_mean s]
    have hsq : (I s) ^ 2 = I s := by ext ω; dsimp [I]; split_ifs <;> norm_num
    rw [hsq, hI_mean s]
    exact sub_le_self _ (sq_nonneg p)
  have hI_off : ∀ s t : S, s ≠ t → cov[I s, I t; μ] ≤ 0 := fun s t hst ↦ by
    rw [covariance_eq_sub (memLp_of_finite_uniformSample r (I s))
      (memLp_of_finite_uniformSample r (I t)), hI_mean s, hI_mean t]
    let E : Set (Fin r → S) := {ω | Disjoint (({s, t} : Finset S) : Set S) (Set.range ω)}
    have hmul_ind : (fun ω : Fin r → S ↦ I s ω * I t ω) = E.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hE : ω ∈ E
      · have hs : s ∉ Finset.univ.image ω := by
          rintro hs'
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs'
          exact Set.disjoint_left.mp hE (by simp) ⟨i, hi⟩
        have ht : t ∉ Finset.univ.image ω := by
          rintro ht'
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht'
          exact Set.disjoint_left.mp hE (by simp) ⟨i, hi⟩
        dsimp [I]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ht), mul_one, Set.indicator_of_mem hE]
      · have hnot : s ∈ Finset.univ.image ω ∨ t ∈ Finset.univ.image ω := by
          by_contra! hboth
          apply hE
          simp only [E, Set.mem_ofPred_eq, Set.disjoint_left, Finset.coe_insert,
            Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
          rintro x (rfl | rfl) ⟨i, rfl⟩
          · exact hboth.1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          · exact hboth.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        rw [Set.indicator_of_notMem hE]
        dsimp [I]
        rcases hnot with hs | ht
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), zero_mul]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), mul_zero]
    have hmul_int : μ[fun ω ↦ I s ω * I t ω] = (1 - 2 / (Fintype.card S : ℝ)) ^ r := by
      rw [hmul_ind, integral_indicator (measurableSet_finite_pi r E), setIntegral_const,
        smul_eq_mul, mul_one]
      have hdisj := uniformOnSampleMeasure_disjoint_range r {s, t}
      rw [Finset.card_pair hst, Nat.cast_ofNat] at hdisj
      simpa [μ, E, ← measureReal_def] using hdisj
    have h2w : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by
      exact_mod_cast (Finset.card_pair hst).symm.le.trans (Finset.card_le_univ {s, t})
    have hbase_nn : 0 ≤ 1 - 2 / (Fintype.card S : ℝ) := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]; exact h2w
    have hbase_le : 1 - 2 / (Fintype.card S : ℝ) ≤ (1 - 1 / (Fintype.card S : ℝ)) ^ 2 := by
      have hw_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsq : (1 - 1 / (Fintype.card S : ℝ)) ^ 2 =
          1 - 2 / (Fintype.card S : ℝ) + (1 / (Fintype.card S : ℝ)) ^ 2 := by ring
      rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hpow : (1 - 2 / (Fintype.card S : ℝ)) ^ r ≤ p * p := by
      calc (1 - 2 / (Fintype.card S : ℝ)) ^ r
          ≤ ((1 - 1 / (Fintype.card S : ℝ)) ^ 2) ^ r := pow_le_pow_left₀ hbase_nn hbase_le r
        _ = ((1 - 1 / (Fintype.card S : ℝ)) ^ r) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        _ = p * p := sq p
    rw [sub_nonpos]; exact hmul_int.symm ▸ hpow
  rw [missedCoupons_eq_sum_indicator r,
    variance_sum (fun s ↦ memLp_of_finite_uniformSample r (I s))]
  calc ∑ s : S, ∑ t : S, cov[I s, I t; μ]
      ≤ ∑ s : S, ∑ t : S, if t = s then cov[I s, I s; μ] else 0 := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
        by_cases hts : t = s
        · subst hts; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hts)]; exact hI_off s t (Ne.symm hts)
    _ = ∑ s : S, cov[I s, I s; μ] := by simp
    _ ≤ ∑ _s : S, p := Finset.sum_le_sum fun s _ ↦ hI_diag s
    _ = (Fintype.card S : ℝ) * p := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Chebyshev lower tail bound for missing more than `g` coupons in `r` uniform draws. -/
theorem chebyshev_card_image_lt_ge {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [DecidableEq S] {g r : ℕ}
    (hmean : (g : ℝ) < (Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r) :
    1 - ((Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r) /
        ((Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r - g) ^ 2 ≤
      (uniformOnSampleMeasure r S).real
        {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g} := by
  let μ := uniformOnSampleMeasure r S
  let X : (Fin r → S) → ℝ := fun ω ↦ ((Fintype.card S - (Finset.univ.image ω).card : ℕ) : ℝ)
  let c : ℝ := (Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r - g
  have hc_pos : 0 < c := sub_pos.mpr hmean
  have hX_mean : μ[X] = (Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r :=
    integral_missedCoupons_eq r
  have hcompl_sub :
      ({ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g} : Set (Fin r → S))ᶜ ⊆
        {ω : Fin r → S | c ≤ |X ω - μ[X]|} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
    have hXle : X ω ≤ (g : ℝ) := by
      dsimp [X]; exact_mod_cast (by omega : Fintype.card S - (Finset.univ.image ω).card ≤ g)
    have hc_le : c ≤ μ[X] - X ω := by dsimp [c]; rw [hX_mean]; linarith
    exact hc_le.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq (memLp_of_finite_uniformSample r X) hc_pos
  have hcheb_real : μ.real {ω : Fin r → S | c ≤ |X ω - μ[X]|} ≤ variance X μ / c ^ 2 := by
    dsimp [μ] at hcheb ⊢
    rw [measureReal_def]
    have hnonneg : 0 ≤ variance X (uniformOnSampleMeasure r S) / c ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg c)
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal hnonneg] at hmono
  have hcompl_le :
      μ.real {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g}ᶜ ≤
        ((Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r) / c ^ 2 := by
    calc μ.real {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g}ᶜ
        ≤ μ.real {ω : Fin r → S | c ≤ |X ω - μ[X]|} := measureReal_mono hcompl_sub
      _ ≤ variance X μ / c ^ 2 := hcheb_real
      _ ≤ ((Fintype.card S : ℝ) * (1 - 1 / (Fintype.card S : ℝ)) ^ r) / c ^ 2 :=
          div_le_div_of_nonneg_right (variance_missedCoupons_le r) (sq_nonneg c)
  have hprob : μ.real {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g} =
      1 - μ.real {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g}ᶜ := by
    have hc := probReal_compl_eq_one_sub (μ := μ)
      (measurableSet_finite_pi r
        {ω : Fin r → S | (Finset.univ.image ω).card < Fintype.card S - g})
    linarith
  rw [hprob]
  exact sub_le_sub_left hcompl_le 1

/-- Exact partial-cover tail probability for `S = Fin 2` and `1 ≤ r`:
`(uniformOnSampleMeasure r (Fin 2)).real {ω | (Finset.univ.image ω).card < 2} =
  (1 / 2) ^ (r - 1)`. -/
theorem uniformOnSampleMeasure_fin2_card_image_lt_two {r : ℕ} (hr : 1 ≤ r) :
    (uniformOnSampleMeasure r (Fin 2)).real
        {ω : Fin r → Fin 2 | (Finset.univ.image ω).card < 2} =
      (1 / 2 : ℝ) ^ (r - 1) := by
  let i0 : Fin r := ⟨0, hr⟩
  let c0 : Fin r → Fin 2 := fun _ ↦ 0
  let c1 : Fin r → Fin 2 := fun _ ↦ 1
  have hc01 : c0 ≠ c1 := fun h ↦ by have h0 := congrFun h i0; simp [c0, c1] at h0
  have : Nonempty (Fin r) := ⟨i0⟩
  have hset : {ω : Fin r → Fin 2 | (Finset.univ.image ω).card < 2} = {c0, c1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hlt
      have hne : (Finset.univ.image ω).Nonempty :=
        Finset.image_nonempty.mpr ⟨i0, Finset.mem_univ i0⟩
      have hcard1 : (Finset.univ.image ω).card = 1 := by
        have hpos := Finset.card_pos.mpr hne; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have hconst : ∀ i : Fin r, ω i = a := fun i ↦ by
        have hi : ω i ∈ Finset.univ.image ω := Finset.mem_image_of_mem ω (Finset.mem_univ i)
        rwa [ha, Finset.mem_singleton] at hi
      fin_cases a
      · left; ext i; exact congrArg Fin.val (hconst i)
      · right; ext i; exact congrArg Fin.val (hconst i)
    · rintro (rfl | rfl)
      · have : Finset.univ.image c0 = ({0} : Finset (Fin 2)) := by ext x; simp [c0, eq_comm]
        rw [this, Finset.card_singleton]; norm_num
      · have : Finset.univ.image c1 = ({1} : Finset (Fin 2)) := by ext x; simp [c1, eq_comm]
        rw [this, Finset.card_singleton]; norm_num
  rw [hset, uniformOnSampleMeasure_eq_uniformOn_univ, measureReal_def,
    TauCeti.Probability.uniformOn_toReal]
  have hcard1 :
      Nat.card {x : Fin r → Fin 2 // x ∈ (Set.univ ∩ ({c0, c1} : Set (Fin r → Fin 2)))} =
        2 := by
    rw [Set.inter_comm, Set.inter_univ, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard,
      Set.ncard_pair hc01]
  have hcard2 : Nat.card {x : Fin r → Fin 2 // x ∈ (Set.univ : Set (Fin r → Fin 2))} = 2 ^ r := by
    rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card, Fintype.card_fun]
    simp
  rw [hcard1, hcard2]
  push_cast
  have hr1 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_lhs => rw [hr1, pow_succ]
  rw [show (2 : ℝ) / ((2 : ℝ) ^ (r - 1) * 2) = (1 / 2 : ℝ) ^ (r - 1) by
    rw [one_div, inv_pow]; field_simp]

private lemma eulerMascheroniSeqMid_strictAnti :
    StrictAnti (fun k : ℕ ↦ (harmonic k : ℝ) - Real.log ((k : ℝ) + 1 / 2)) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hlog : Real.log ((k : ℝ) + 1 + 1 / 2) - Real.log ((k : ℝ) + 1 / 2) =
      Real.log (1 + ((k : ℝ) + 1 / 2)⁻¹) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have hsum := Real.hasSum_log_one_add_inv hk_pos
  have hlt : ((k : ℝ) + 1)⁻¹ < Real.log (1 + ((k : ℝ) + 1 / 2)⁻¹) := by
    have hpart := hsum.summable.sum_le_tsum (Finset.range 2) (fun j _ ↦ by positivity)
    rw [hsum.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hpart
    norm_num at hpart
    have ht0 : 2 * (2 * ((k : ℝ) + 2⁻¹) + 1)⁻¹ = ((k : ℝ) + 1)⁻¹ := by field_simp; ring
    have ht1 : (0 : ℝ) < 2 * (3 : ℝ)⁻¹ * ((2 * ((k : ℝ) + 2⁻¹) + 1) ^ 3)⁻¹ := by positivity
    linarith
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  linarith

private lemma eulerMascheroniConstant_lt_harmonic_sub_log_half (k : ℕ) :
    Real.eulerMascheroniConstant < (harmonic k : ℝ) - Real.log ((k : ℝ) + 1 / 2) := by
  let c : ℕ → ℝ := fun n ↦ (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)
  have htend : Filter.Tendsto c Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log (x + 1 / 2) - Real.log (x + 1))
        Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun x : ℝ ↦ 1 - (1 / 2 : ℝ) / (x + 1)) Filter.atTop
          (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (Filter.tendsto_id.atTop_add tendsto_const_nhds))
      rw [sub_zero] at hsub
      have hratio : Filter.Tendsto (fun x : ℝ ↦ (x + 1 / 2) / (x + 1)) Filter.atTop (nhds 1) :=
        hsub.congr' (Filter.eventually_atTop.mpr ⟨0, fun x hx ↦ by
          have hx1 : x + 1 ≠ 0 := by linarith
          field_simp; ring⟩)
      have hcomp : Filter.Tendsto (fun x : ℝ ↦ Real.log ((x + 1 / 2) / (x + 1)))
          Filter.atTop (nhds 0) := by
        have hcomp' := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
        rwa [Real.log_one] at hcomp'
      exact hcomp.congr' (Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ by
        rw [Real.log_div (by linarith) (by linarith)]⟩)
    have hdiff : Filter.Tendsto (fun n : ℕ ↦ Real.eulerMascheroniSeq n - c n) Filter.atTop
        (nhds 0) := by
      have hrew : (fun n : ℕ ↦ Real.eulerMascheroniSeq n - c n) =
          fun n : ℕ ↦ Real.log ((n : ℝ) + 1 / 2) - Real.log ((n : ℝ) + 1) := by
        ext n; dsimp [c, Real.eulerMascheroniSeq]; ring
      rw [hrew]; exact hlog.comp tendsto_natCast_atTop_atTop
    simpa using Real.tendsto_eulerMascheroniSeq.sub hdiff
  refine lt_of_le_of_lt ?_ (eulerMascheroniSeqMid_strictAnti (Nat.lt_succ_self k))
  exact eulerMascheroniSeqMid_strictAnti.antitone.le_of_tendsto htend (k + 1)

/- Concrete `Fin 2` witness demonstrating the strict expectation gap and tail-bound satisfaction
at `r = 6` draws (`χ = 2`, `g = 0`). -/
example :
    let χ : ℝ := 2
    1 < χ ∧
      (2 : ℝ) * (Real.log 2 + Real.eulerMascheroniConstant) <
        ∫ ω, (ENat.toENNReal (partialCoverDraws (S := Fin 2) 2 ω)).toReal
          ∂uniformOnSeqMeasure (Fin 2) ∧
      ∫ ω, (ENat.toENNReal (partialCoverDraws (S := Fin 2) 2 ω)).toReal
          ∂uniformOnSeqMeasure (Fin 2) <
        (2 : ℝ) * (Real.log 3 + Real.eulerMascheroniConstant) ∧
      χ * (2 : ℝ) * (Real.log 2 + Real.eulerMascheroniConstant - harmonic 0) ≤ (6 : ℝ) ∧
      0 < (uniformOnSampleMeasure 6 (Fin 2)).real
        {ω : Fin 6 → Fin 2 | (Finset.univ.image ω).card < 2} ∧
      (uniformOnSampleMeasure 6 (Fin 2)).real
          {ω : Fin 6 → Fin 2 | (Finset.univ.image ω).card < 2} <
        (2 : ℝ) ^ ((0 + 1 : ℝ) * (-χ + 1)) *
          Real.exp ((0 + 1 : ℝ) * χ * (harmonic 0 - Real.eulerMascheroniConstant) + 0) /
            (0 + 1 : ℝ) ^ (0 + 1) := by
  dsimp only
  have hint : ∫ ω, (ENat.toENNReal (partialCoverDraws (S := Fin 2) 2 ω)).toReal
      ∂uniformOnSeqMeasure (Fin 2) = 3 := by
    rw [integral_toReal_partialCoverDraws (S := Fin 2) (m := 2) (by simp)]
    norm_num [harmonic_succ]
  have hgap1 : (2 : ℝ) * (Real.log 2 + Real.eulerMascheroniConstant) < 3 := by
    have h := mul_log_add_eulerMascheroni_sub_harmonic_lt (S := Fin 2) 2
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.sub_self, harmonic_zero, Rat.cast_zero,
      sub_zero, harmonic_succ, Rat.cast_add, Rat.cast_inv] at h
    norm_num at h
    linarith
  have hgap2 : (3 : ℝ) < (2 : ℝ) * (Real.log 3 + Real.eulerMascheroniConstant) := by
    have h := mul_harmonic_sub_lt_mul_log_add_one_add_eulerMascheroni (S := Fin 2) 2
    simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.sub_self, harmonic_zero, Rat.cast_zero,
      sub_zero, harmonic_succ, Rat.cast_add, Rat.cast_inv] at h
    norm_num at h
    linarith
  have hlog2 := Real.log_two_lt_d9
  have hγ_ub := Real.eulerMascheroniConstant_lt_two_thirds
  have hr : (2 : ℝ) * 2 * (Real.log 2 + Real.eulerMascheroniConstant - harmonic 0) ≤ 6 := by
    rw [harmonic_zero, Rat.cast_zero, sub_zero]; linarith
  have hprob : (uniformOnSampleMeasure 6 (Fin 2)).real
      {ω : Fin 6 → Fin 2 | (Finset.univ.image ω).card < 2} = 1 / 32 := by
    rw [uniformOnSampleMeasure_fin2_card_image_lt_two (by omega)]; norm_num
  have hrhs : (1 / 32 : ℝ) < (2 : ℝ) ^ ((0 + 1 : ℝ) * (-(2 : ℝ) + 1)) *
      Real.exp ((0 + 1 : ℝ) * 2 * (harmonic 0 - Real.eulerMascheroniConstant) + 0) /
        (0 + 1 : ℝ) ^ (0 + 1) := by
    have he3 := Real.exp_one_lt_three
    have hpow2 : Real.exp 2 < 9 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        simpa [one_add_one_eq_two] using Real.exp_add 1 1
      rw [this]; nlinarith [Real.exp_pos 1]
    have hexp_gt : 1 / 9 < Real.exp (-(2 * Real.eulerMascheroniConstant) + 0) := by
      have hexp_neg2 : 1 / 9 < Real.exp (-2) := by
        rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)).mpr hpow2
      exact hexp_neg2.trans (Real.exp_lt_exp.mpr (by linarith))
    have hpow_eq : (2 : ℝ) ^ ((0 + 1 : ℝ) * (-(2 : ℝ) + 1)) = 1 / 2 := by
      rw [show (0 + 1 : ℝ) * (-(2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    rw [hpow_eq, harmonic_zero, Rat.cast_zero, zero_sub]
    simp only [pow_one, div_one, zero_add, one_mul, mul_neg]; linarith
  refine ⟨by norm_num, ?_, ?_, hr, ?_, ?_⟩ <;> simp only [hint, hprob]
  · exact hgap1
  · exact hgap2
  · norm_num
  · exact hrhs

/-- Concrete counterexample showing that replacing `⌈T⌉₊` or `T + 1` by `⌊T⌋₊` (or the unshifted
real threshold `T`) in the power-law tail bound fails on `S = Fin 2` at `r = 2`, `χ = 59 / 50`. -/
theorem exists_partialCouponCollector_floor_tail_gap :
    let χ : ℝ := 59 / 50
    let T : ℝ := χ * (Fintype.card (Fin 2) : ℝ) *
      (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0)
    1 < χ ∧ ⌊T⌋₊ = 2 ∧ 2 < T ∧ T < 3 ∧
      (Fintype.card (Fin 2) : ℝ) ^ ((0 + 1 : ℝ) * (-χ + 1)) *
          Real.exp ((0 + 1 : ℝ) * χ * (harmonic 0 - Real.eulerMascheroniConstant) + 0) /
            (0 + 1 : ℝ) ^ (0 + 1) <
        (uniformOnSampleMeasure 2 (Fin 2)).real
          {ω : Fin 2 → Fin 2 | (Finset.univ.image ω).card < 2} ∧
      (Fintype.card (Fin 2) : ℝ) ^ ((0 + 1 : ℝ) * (-χ + 1)) *
          Real.exp ((0 + 1 : ℝ) * χ * (harmonic 0 - Real.eulerMascheroniConstant) + 0) /
            (0 + 1 : ℝ) ^ (0 + 1) <
        (uniformOnSeqMeasure (Fin 2)).real
          {ω : ℕ → Fin 2 | ((⌊T⌋₊ : ℕ) : WithTop ℕ) < partialCoverDraws 2 ω} ∧
      (Fintype.card (Fin 2) : ℝ) ^ ((0 + 1 : ℝ) * (-χ + 1)) *
          Real.exp ((0 + 1 : ℝ) * χ * (harmonic 0 - Real.eulerMascheroniConstant) + 0) /
            (0 + 1 : ℝ) ^ (0 + 1) <
        (uniformOnSeqMeasure (Fin 2)).real
          {ω : ℕ → Fin 2 | ENNReal.ofReal T < ENat.toENNReal (partialCoverDraws 2 ω)} := by
  dsimp only
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlog3_gt := Real.log_three_gt_d9
  have hlog5_gt := Real.log_five_gt_d9
  have hγ_lb := Real.one_half_lt_eulerMascheroniConstant
  have hγ_ub7 := eulerMascheroniConstant_lt_harmonic_sub_log_half 7
  have hlog_half7 : Real.log (((7 : ℕ) : ℝ) + 1 / 2) = Real.log 3 + Real.log 5 - Real.log 2 := by
    rw [show ((7 : ℕ) : ℝ) + 1 / 2 = (3 * 5) / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hharm7 : (harmonic 7 : ℝ) = 363 / 140 := by norm_num [harmonic_succ, harmonic_zero]
  rw [hlog_half7, hharm7] at hγ_ub7
  have hT_gt : (2 : ℝ) < (59 / 50 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, harmonic_zero, Rat.cast_zero, sub_zero]; linarith
  have hT_lt : (59 / 50 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0) < 3 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, harmonic_zero, Rat.cast_zero, sub_zero]; linarith
  have hfloor : ⌊(59 / 50 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
      (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hprob_sample : (uniformOnSampleMeasure 2 (Fin 2)).real
      {ω : Fin 2 → Fin 2 | (Finset.univ.image ω).card < 2} = 1 / 2 := by
    rw [uniformOnSampleMeasure_fin2_card_image_lt_two (by omega)]; norm_num
  have hprob_seq2 : (uniformOnSeqMeasure (Fin 2)).real
      {ω : ℕ → Fin 2 | ((2 : ℕ) : WithTop ℕ) < partialCoverDraws 2 ω} = 1 / 2 := by
    rw [uniformOnSeqMeasure_coe_lt_partialCoverDraws 2 2, hprob_sample]
  have hevent_T :
      {ω : ℕ → Fin 2 |
        ENNReal.ofReal ((59 / 50 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0)) <
          ENat.toENNReal (partialCoverDraws 2 ω)} =
        {ω : ℕ → Fin 2 | ((2 : ℕ) : WithTop ℕ) < partialCoverDraws 2 ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    cases h : partialCoverDraws 2 ω with
    | top =>
      change ENNReal.ofReal _ < ENat.toENNReal (⊤ : ENat) ↔ ((2 : ℕ) : WithTop ℕ) < ⊤
      rw [ENat.toENNReal_top]
      exact ⟨fun _ ↦ WithTop.coe_lt_top 2, fun _ ↦ ENNReal.ofReal_lt_top⟩
    | coe k =>
      have hk_iff : (ENNReal.ofReal ((59 / 50 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0)) <
            (k : ℝ≥0∞)) ↔ 2 < k := by
        constructor
        · intro hk
          have hk_pos : 0 < k := by
            by_contra! hk0
            have hk0' : k = 0 := Nat.eq_zero_of_le_zero hk0
            subst hk0'; simp at hk
          rw [← ENNReal.ofReal_natCast k, ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hk_pos)]
            at hk
          exact_mod_cast hT_gt.trans hk
        · intro hk
          have h3k : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          rw [← ENNReal.ofReal_natCast k, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
          exact hT_lt.trans_le h3k
      change (ENNReal.ofReal ((59 / 50 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
          (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0)) <
            ENat.toENNReal (k : ENat)) ↔ ((2 : ℕ) : WithTop ℕ) < (k : WithTop ℕ)
      rw [ENat.toENNReal_coe, hk_iff]
      exact ⟨WithTop.coe_lt_coe.mpr, WithTop.coe_lt_coe.mp⟩
  have hrhs_lt : (Fintype.card (Fin 2) : ℝ) ^ ((0 + 1 : ℝ) * (-(59 / 50 : ℝ) + 1)) *
      Real.exp ((0 + 1 : ℝ) * (59 / 50 : ℝ) * (harmonic 0 - Real.eulerMascheroniConstant) + 0) /
        (0 + 1 : ℝ) ^ (0 + 1) < 1 / 2 := by
    have hpow_exp : (2 : ℝ) ^ ((0 + 1 : ℝ) * (-(59 / 50 : ℝ) + 1)) *
        Real.exp ((0 + 1 : ℝ) * (59 / 50 : ℝ) *
          (harmonic 0 - Real.eulerMascheroniConstant) + 0) / (0 + 1 : ℝ) ^ (0 + 1) =
        Real.exp
          (-((9 / 50 : ℝ) * Real.log 2 + (59 / 50 : ℝ) * Real.eulerMascheroniConstant)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), harmonic_zero, Rat.cast_zero,
        zero_sub]
      simp only [pow_one, div_one, zero_add, one_mul]
      rw [← Real.exp_add]; congr 1; ring
    have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [Fintype.card_fin, Nat.cast_ofNat, hpow_exp, ← hhalf]
    exact Real.exp_lt_exp.mpr (by linarith)
  refine ⟨by norm_num, hfloor, hT_gt, hT_lt, ?_, ?_, ?_⟩
  · rwa [hprob_sample]
  · rw [hfloor]; exact hrhs_lt.trans_eq hprob_seq2.symm
  · rw [hevent_T]; exact hrhs_lt.trans_eq hprob_seq2.symm

end ChebyshevLowerAndWitnesses

end ProbabilityTheory

end
