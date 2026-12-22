module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Topology.ContinuousMap.Polynomial
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Completely Monotone Sequences and the Hausdorff Moment Theorem

This module develops completely monotone real sequences `a : ℕ → ℝ` and proves Hausdorff's moment
theorem characterizing them as the power-moment sequences of finite (unique and regular) Borel
measures on the compact unit interval `[0, 1]` (`unitInterval`):

1. `TauCeti.IsCompletelyMonotoneSeq` via iterated unit-step forward differences and
   `TauCeti.RepresentsHausdorffMoment` for finite Borel measures on `unitInterval`, with cone
   operations, Dirac representations, and moment-determinacy (`RepresentsHausdorffMoment.unique`).
2. Alternating binomial-sum characterization `TauCeti.isCompletelyMonotoneSeq_iff_alternating_sum`,
   order bounds, cone/shift closure, signed discrete Leibniz rule
   `TauCeti.neg_one_pow_mul_fwdDiff_iter_mul_eq_sum`, product/power closure, geometric and
   origin-atom sequences, and half-line restriction bridges.
3. The `ℝ`-linear map `TauCeti.hausdorffPolyFunctional` (`X ^ n ↦ a n`), evaluation on
   `bernsteinPolynomial ℝ m j`, exact monomial expansion `TauCeti.X_pow_eq_sum_bernsteinPolynomial`,
   positivity `TauCeti.hausdorffPolyFunctional_nonneg_of_eval_nonneg`, and uniform norm bound
   `TauCeti.abs_hausdorffPolyFunctional_le`.
4. `TauCeti.hausdorff_moment`, `TauCeti.hausdorff_moment_existsUnique`, the canonical regular
   measure `TauCeti.hausdorffMeasure`, its algebraic/atomic API, and the Bernstein-measure
   pushforward bridge `TauCeti.hausdorffMeasure_natCast_eq_map_bernsteinMeasure` with
   `TauCeti.hausdorffMeasure_natCast_singleton_zero`.
5. Lebesgue measure on `unitInterval` representing `n ↦ ((n : ℝ) + 1)⁻¹`, and negative witnesses
   `n ↦ (n : ℝ)` and `n ↦ (2 : ℝ) ^ n`.

## Main declarations

* `TauCeti.IsCompletelyMonotoneSeq`, `TauCeti.isCompletelyMonotoneSeq_iff`,
  `TauCeti.isCompletelyMonotoneSeq_iff_alternating_sum`
* `TauCeti.RepresentsHausdorffMoment`, `TauCeti.RepresentsHausdorffMoment.unique`,
  `TauCeti.RepresentsHausdorffMoment.regular`
* `TauCeti.neg_one_pow_mul_fwdDiff_iter_mul_eq_sum`, `TauCeti.IsCompletelyMonotoneSeq.mul`,
  `TauCeti.IsDifferenceCompletelyMonotone.isCompletelyMonotoneSeq_natCast`,
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi.isCompletelyMonotoneSeq_natCast`
* `TauCeti.hausdorffPolyFunctional`, `TauCeti.hausdorffPolyFunctional_bernsteinPolynomial`,
  `TauCeti.X_pow_eq_sum_bernsteinPolynomial`,
  `TauCeti.hausdorffPolyFunctional_nonneg_of_eval_nonneg`, `TauCeti.abs_hausdorffPolyFunctional_le`
* `TauCeti.exists_representsHausdorffMoment_of_isCompletelyMonotoneSeq`,
  `TauCeti.hausdorff_moment`, `TauCeti.hausdorff_moment_existsUnique`, `TauCeti.hausdorffMeasure`,
  `TauCeti.hausdorffMeasure_natCast_eq_map_bernsteinMeasure`,
  `TauCeti.hausdorffMeasure_natCast_singleton_zero`
* `TauCeti.representsHausdorffMoment_volume`, `TauCeti.isCompletelyMonotoneSeq_inv_add_one`,
  `TauCeti.not_isCompletelyMonotoneSeq_natCast`, `TauCeti.not_isCompletelyMonotoneSeq_two_pow`

## References

* Mohammad Taha Shah, Gourab Ghatak, Shobha Sundar Ram, *Fine Grained Analysis and Optimization
  of Large Scale Automotive Radar Networks*, arXiv:2412.00441 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped unitInterval ENNReal NNReal Topology fwdDiff

namespace TauCeti

/-! ### 1. Completely monotone sequences and Hausdorff moment representations -/

/-- A real sequence `a : ℕ → ℝ` is completely monotone if all its iterated unit-step forward
differences alternate in sign: `0 ≤ (-1) ^ k * (fwdDiff 1)^[k] a n` for every `k, n : ℕ`. -/
def IsCompletelyMonotoneSeq (a : ℕ → ℝ) : Prop :=
  ∀ k n : ℕ, 0 ≤ (-1 : ℝ) ^ k * (fwdDiff 1)^[k] a n

/-- `IsCompletelyMonotoneSeq a` unfolds to alternating signs of iterated unit-step forward
differences. -/
theorem isCompletelyMonotoneSeq_def (a : ℕ → ℝ) :
    IsCompletelyMonotoneSeq a = ∀ k n : ℕ, 0 ≤ (-1 : ℝ) ^ k * (fwdDiff 1)^[k] a n := by
  rw [IsCompletelyMonotoneSeq]

/-- Characterization of `IsCompletelyMonotoneSeq a` by nonnegativity of `(-1)^k (Δ^k a)_n`. -/
@[grind =]
theorem isCompletelyMonotoneSeq_iff {a : ℕ → ℝ} :
    IsCompletelyMonotoneSeq a ↔ ∀ k n : ℕ, 0 ≤ (-1 : ℝ) ^ k * (fwdDiff 1)^[k] a n := Iff.rfl

/-- A Borel measure `μ` on `unitInterval` (`[0, 1]`) represents `a : ℕ → ℝ` as a Hausdorff moment
sequence if `μ` is finite and `∫ x : unitInterval, (x : ℝ) ^ n ∂μ = a n` for every `n : ℕ`. -/
def RepresentsHausdorffMoment (μ : Measure unitInterval) (a : ℕ → ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ n : ℕ, ∫ x : unitInterval, (x : ℝ) ^ n ∂μ = a n

/-- `RepresentsHausdorffMoment μ a` unfolds to finiteness of `μ` and matching power moments. -/
theorem representsHausdorffMoment_def (μ : Measure unitInterval) (a : ℕ → ℝ) :
    RepresentsHausdorffMoment μ a =
      (IsFiniteMeasure μ ∧ ∀ n : ℕ, ∫ x : unitInterval, (x : ℝ) ^ n ∂μ = a n) := by
  rw [RepresentsHausdorffMoment]

/-- Characterization of `RepresentsHausdorffMoment μ a` by finiteness and moment equations. -/
@[grind =]
theorem representsHausdorffMoment_iff {μ : Measure unitInterval} {a : ℕ → ℝ} :
    RepresentsHausdorffMoment μ a ↔
      IsFiniteMeasure μ ∧ ∀ n : ℕ, ∫ x : unitInterval, (x : ℝ) ^ n ∂μ = a n := Iff.rfl

private lemma integrable_pow_unitInterval (μ : Measure unitInterval) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun x : unitInterval ↦ (x : ℝ) ^ n) μ :=
  (continuous_subtypeVal.pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

namespace RepresentsHausdorffMoment

/-- Any Hausdorff representing measure on `[0, 1]` is finite. -/
@[grind →]
theorem isFiniteMeasure {μ : Measure unitInterval} {a : ℕ → ℝ}
    (h : RepresentsHausdorffMoment μ a) : IsFiniteMeasure μ := h.1

/-- The `n`-th power moment of a Hausdorff representing measure equals `a n`. -/
theorem integral_pow_eq {μ : Measure unitInterval} {a : ℕ → ℝ}
    (h : RepresentsHausdorffMoment μ a) (n : ℕ) :
    ∫ x : unitInterval, (x : ℝ) ^ n ∂μ = a n := h.2 n

/-- The zeroth term `a 0` of a represented sequence equals the total real mass of `μ`. -/
theorem apply_zero {μ : Measure unitInterval} {a : ℕ → ℝ} (h : RepresentsHausdorffMoment μ a) :
    a 0 = μ.real Set.univ := by have := h.isFiniteMeasure; simpa using (h.integral_pow_eq 0).symm

/-- Addition of finite Borel measures on `[0, 1]` corresponds to pointwise addition of their
Hausdorff moment sequences. -/
protected theorem add {μ ν : Measure unitInterval} {a b : ℕ → ℝ}
    (ha : RepresentsHausdorffMoment μ a) (hb : RepresentsHausdorffMoment ν b) :
    RepresentsHausdorffMoment (μ + ν) (a + b) := by
  have := ha.isFiniteMeasure; have := hb.isFiniteMeasure
  refine ⟨inferInstance, fun n ↦ ?_⟩
  rw [Pi.add_apply, ← ha.integral_pow_eq n, ← hb.integral_pow_eq n,
    integral_add_measure (integrable_pow_unitInterval μ n) (integrable_pow_unitInterval ν n)]

/-- Scaling a representing measure by `c : ℝ≥0` scales its Hausdorff moment sequence by `c`. -/
protected theorem smul {μ : Measure unitInterval} {a : ℕ → ℝ} (c : ℝ≥0)
    (ha : RepresentsHausdorffMoment μ a) :
    RepresentsHausdorffMoment ((c : ℝ≥0∞) • μ) (fun n ↦ (c : ℝ) * a n) := by
  have := ha.isFiniteMeasure
  have : IsFiniteMeasure ((c : ℝ≥0∞) • μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ Set.univ)⟩
  refine ⟨inferInstance, fun n ↦ ?_⟩
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, ha.integral_pow_eq n]

/-- The zero measure on `[0, 1]` represents the zero sequence. -/
protected theorem zero : RepresentsHausdorffMoment 0 0 := ⟨inferInstance, fun _ ↦ by simp⟩

/-- The Dirac point mass at `r ∈ [0, 1]` represents the geometric sequence `n ↦ (r : ℝ) ^ n`. -/
protected theorem dirac (r : unitInterval) :
    RepresentsHausdorffMoment (Measure.dirac r) (fun n ↦ (r : ℝ) ^ n) :=
  ⟨inferInstance, fun n ↦ integral_dirac (fun x : unitInterval ↦ (x : ℝ) ^ n) r⟩

/-- Moment determinacy on `[0, 1]`: a real sequence admits at most one Hausdorff representing
measure on `unitInterval`. -/
protected theorem unique {μ ν : Measure unitInterval} {a : ℕ → ℝ}
    (hμ : RepresentsHausdorffMoment μ a) (hν : RepresentsHausdorffMoment ν a) : μ = ν := by
  have := hμ.isFiniteMeasure; have := hν.isFiniteMeasure
  have hsupp (ρ : Measure unitInterval) :
      (ρ.map (Subtype.val : unitInterval → ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtypeVal measurableSet_Icc.compl]
    have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by ext x; simp
    simp [hpre]
  refine unitInterval.measurableEmbedding_subtypeVal.map_injective
    (Measure.ext_of_forall_integral_pow_eq_of_support isCompact_Icc (hsupp μ) (hsupp ν) fun n ↦ ?_)
  rw [unitInterval.measurableEmbedding_subtypeVal.integral_map,
    unitInterval.measurableEmbedding_subtypeVal.integral_map, hμ.integral_pow_eq n,
      hν.integral_pow_eq n]

end RepresentsHausdorffMoment

/-! ### 2. Binomial expansion and algebraic closure of completely monotone sequences -/

/-- For any sequence `a : ℕ → ℝ` and `k, n : ℕ`, `(-1) ^ k * (fwdDiff 1)^[k] a n` equals the
alternating binomial sum `∑ j ∈ Finset.range (k + 1), (-1) ^ j * k.choose j * a (n + j)`. -/
theorem neg_one_pow_mul_fwdDiff_iter_one_eq_sum (a : ℕ → ℝ) (k n : ℕ) :
    (-1 : ℝ) ^ k * (fwdDiff 1)^[k] a n =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * a (n + j) := by
  simpa using neg_one_pow_mul_fwdDiff_iter_eq_alternating_sum k a 1 n

/-- Binomial alternating-sum characterization of completely monotone sequences. -/
theorem isCompletelyMonotoneSeq_iff_alternating_sum {a : ℕ → ℝ} :
    IsCompletelyMonotoneSeq a ↔
      ∀ k n : ℕ, 0 ≤ ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * a (n + j) := by
  simp only [isCompletelyMonotoneSeq_iff, neg_one_pow_mul_fwdDiff_iter_one_eq_sum]

/-- Signed discrete Leibniz identity for the `k`-th alternating unit-step forward difference of a
pointwise product `a * b`. -/
theorem neg_one_pow_mul_fwdDiff_iter_mul_eq_sum (a b : ℕ → ℝ) (k n : ℕ) :
    (-1 : ℝ) ^ k * (fwdDiff 1)^[k] (a * b) n =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((-1 : ℝ) ^ (k - j) * (fwdDiff 1)^[k - j] a (n + j)) *
          ((-1 : ℝ) ^ j * (fwdDiff 1)^[j] b n) := by
  rw [show a * b = b • a from funext fun m ↦ mul_comm (a m) (b m),
    fwdDiff_iter_smul_eq_sum_range (R := ℝ) (G := ℝ) 1 b a k n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsign : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - j) * (-1 : ℝ) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hsign]; simp only [nsmul_eq_mul, smul_eq_mul, mul_one]; ring

namespace IsCompletelyMonotoneSeq

/-- Every completely monotone sequence is termwise nonnegative (`k = 0`). -/
theorem nonneg {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) (n : ℕ) : 0 ≤ a n := by
  simpa using ha 0 n

/-- Every completely monotone sequence satisfies `a (n + 1) ≤ a n` (`k = 1`). -/
theorem apply_succ_le {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) (n : ℕ) : a (n + 1) ≤ a n := by
  have h1 := ha 1 n; simp only [pow_one, Function.iterate_one, fwdDiff] at h1; linarith

/-- Every completely monotone sequence is antitone (nonincreasing). -/
theorem antitone {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) : Antitone a :=
  antitone_nat_of_succ_le ha.apply_succ_le

/-- Every term of a completely monotone sequence is bounded above by `a 0`. -/
theorem apply_le_zero {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) (n : ℕ) : a n ≤ a 0 :=
  ha.antitone (Nat.zero_le n)

/-- The cone of completely monotone sequences is closed under addition. -/
protected theorem add {a b : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a)
    (hb : IsCompletelyMonotoneSeq b) : IsCompletelyMonotoneSeq (a + b) := fun k n ↦ by
  rw [fwdDiff_iter_add, Pi.add_apply, mul_add]; exact add_nonneg (ha k n) (hb k n)

/-- The cone of completely monotone sequences is closed under nonnegative scalar multiplication. -/
protected theorem smul {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) {c : ℝ} (hc : 0 ≤ c) :
    IsCompletelyMonotoneSeq (c • a) := fun k n ↦ by
  rw [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_comm ((-1 : ℝ) ^ k) c, mul_assoc]
  exact mul_nonneg hc (ha k n)

/-- Nonnegative constant sequences are completely monotone. -/
protected theorem const {c : ℝ} (hc : 0 ≤ c) : IsCompletelyMonotoneSeq (fun _ : ℕ ↦ c) := by
  rintro (_ | k) n
  · simpa using hc
  · have hzero : (fwdDiff 1)^[k] (fun _ : ℕ ↦ (0 : ℝ)) n = 0 := by simp [fwdDiff_iter_eq_sum_shift]
    rw [Function.iterate_succ_apply, fwdDiff_const, hzero, mul_zero]

/-- The zero sequence is completely monotone. -/
protected theorem zero : IsCompletelyMonotoneSeq 0 := IsCompletelyMonotoneSeq.const le_rfl

/-- The constant sequence `1` is completely monotone. -/
protected theorem one : IsCompletelyMonotoneSeq 1 := IsCompletelyMonotoneSeq.const zero_le_one

/-- The cone of completely monotone sequences is closed under finite sums. -/
protected theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, IsCompletelyMonotoneSeq (f i)) : IsCompletelyMonotoneSeq (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCompletelyMonotoneSeq.zero
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Index shifts `n ↦ a (n + m)` preserve complete monotonicity of sequences. -/
protected theorem shift {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) (m : ℕ) :
    IsCompletelyMonotoneSeq (fun n ↦ a (n + m)) := fun k n ↦ by
  rw [fwdDiff_iter_comp_add 1 a m k n]; exact ha k (n + m)

/-- Pointwise products of completely monotone sequences are completely monotone. -/
protected theorem mul {a b : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a)
    (hb : IsCompletelyMonotoneSeq b) : IsCompletelyMonotoneSeq (a * b) := fun k n ↦ by
  rw [neg_one_pow_mul_fwdDiff_iter_mul_eq_sum]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha (k - j) (n + j))) (hb j n)

/-- Finite pointwise products of completely monotone sequences are completely monotone. -/
protected theorem prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, IsCompletelyMonotoneSeq (f i)) : IsCompletelyMonotoneSeq (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCompletelyMonotoneSeq.one
  | @insert i s his ih =>
    rw [Finset.prod_insert his]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Natural-number pointwise powers `a ^ m` of a completely monotone sequence are completely
monotone. -/
protected theorem pow {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) (m : ℕ) :
    IsCompletelyMonotoneSeq (a ^ m) := by
  induction m with
  | zero => simpa using IsCompletelyMonotoneSeq.one
  | succ m ih => rw [pow_succ]; exact ih.mul ha

end IsCompletelyMonotoneSeq

private lemma alternating_binomial_pow_eq (r : ℝ) (k n : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * r ^ (n + j)) =
      r ^ n * (1 - r) ^ k := by
  rw [show (1 - r) ^ k = (-r + 1) ^ k by ring, add_pow (-r) 1 k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add, neg_eq_neg_one_mul r, mul_pow, one_pow, mul_one]; ring

/-- For every `r ∈ [0, 1]`, the geometric sequence `n ↦ r ^ n` is completely monotone. -/
theorem isCompletelyMonotoneSeq_pow {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsCompletelyMonotoneSeq (fun n ↦ r ^ n) := by
  rw [isCompletelyMonotoneSeq_iff_alternating_sum]; intro k n; rw [alternating_binomial_pow_eq]
  exact mul_nonneg (pow_nonneg hr.1 n) (pow_nonneg (sub_nonneg.mpr hr.2) k)

/-- For every `c ≥ 0`, the origin-atom sequence `n ↦ if n = 0 then c else 0` is completely
monotone. -/
theorem isCompletelyMonotoneSeq_ite_zero {c : ℝ} (hc : 0 ≤ c) :
    IsCompletelyMonotoneSeq (fun n ↦ if n = 0 then c else 0) := by
  rw [isCompletelyMonotoneSeq_iff_alternating_sum]; rintro k (_ | n)
  · rw [Finset.sum_eq_single 0]
    · simpa using hc
    · intro j _ hj0; simp [hj0]
    · simp
  · exact le_of_eq (Finset.sum_eq_zero fun j _ ↦ by simp).symm

private lemma fwdDiff_iter_natCast_apply (f : ℝ → ℝ) (k n : ℕ) :
    (fwdDiff 1)^[k] (fun m : ℕ ↦ f m) n = (fwdDiff (1 : ℝ))^[k] f n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff, ih (n + 1),
      ih n, Nat.cast_add, Nat.cast_one]

/-- Restricting a function `f : ℝ → ℝ` that is completely monotone in the finite-difference sense
on `[0, ∞)` to `ℕ` yields a completely monotone sequence. -/
theorem IsDifferenceCompletelyMonotone.isCompletelyMonotoneSeq_natCast {f : ℝ → ℝ}
    (hf : IsDifferenceCompletelyMonotone f) :
    IsCompletelyMonotoneSeq (fun n : ℕ ↦ f n) := fun k n ↦ by
  rw [fwdDiff_iter_natCast_apply, ← fwdDiffList_replicate]
  have hl : ∀ h ∈ List.replicate k (1 : ℝ), 0 ≤ h := fun h hh ↦ by
    rw [(List.mem_replicate.mp hh).2]; exact zero_le_one
  simpa [List.length_replicate] using
    isDifferenceCompletelyMonotone_iff.mp hf (List.replicate k (1 : ℝ)) hl n (Nat.cast_nonneg n)

/-- Restricting a function `f : ℝ → ℝ` continuous on `[0, ∞)` and completely monotone on `(0, ∞)`
to `ℕ` yields a completely monotone sequence. -/
theorem IsContinuousCompletelyMonotoneOnIoi.isCompletelyMonotoneSeq_natCast {f : ℝ → ℝ}
    (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    IsCompletelyMonotoneSeq (fun n : ℕ ↦ f n) :=
  hf.isDifferenceCompletelyMonotone.isCompletelyMonotoneSeq_natCast

/-! ### 3. Bernstein basis expansion of monomials and polynomial moment functional -/

/-- The `ℝ`-linear polynomial moment functional `L_a : ℝ[X] →ₗ[ℝ] ℝ` associated to a sequence
`a : ℕ → ℝ`, sending `∑ c_n X^n` to `∑ c_n a_n`. -/
noncomputable def hausdorffPolyFunctional (a : ℕ → ℝ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun P := P.sum fun n c ↦ c * a n
  map_add' P Q := Polynomial.sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' r P := by
    rw [RingHom.id_apply,
      Polynomial.sum_smul_index' P r (fun n c ↦ c * a n) (fun _ ↦ zero_mul _)]
    simp only [Polynomial.sum_def, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Function-level unfolding of `hausdorffPolyFunctional a`. -/
theorem hausdorffPolyFunctional_def (a : ℕ → ℝ) :
    ⇑(hausdorffPolyFunctional a) = fun P : Polynomial ℝ ↦ P.sum fun n c ↦ c * a n := by
  ext P; rw [hausdorffPolyFunctional]; rfl

/-- Pointwise evaluation formula for `hausdorffPolyFunctional a` on `P : ℝ[X]`. -/
theorem hausdorffPolyFunctional_apply (a : ℕ → ℝ) (P : Polynomial ℝ) :
    hausdorffPolyFunctional a P = P.sum fun n c ↦ c * a n := by rw [hausdorffPolyFunctional]; rfl

/-- Evaluating `hausdorffPolyFunctional a` on the monomial `c • X ^ n` yields `c * a n`. -/
@[simp, grind =]
theorem hausdorffPolyFunctional_monomial (a : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    hausdorffPolyFunctional a (Polynomial.monomial n c) = c * a n := by
  rw [hausdorffPolyFunctional_apply]
  exact Polynomial.sum_monomial_index c (fun m r ↦ r * a m) (zero_mul _)

/-- Evaluating `hausdorffPolyFunctional a` on the power `X ^ n` yields `a n`. -/
@[simp, grind =]
theorem hausdorffPolyFunctional_X_pow (a : ℕ → ℝ) (n : ℕ) :
    hausdorffPolyFunctional a (Polynomial.X ^ n) = a n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, hausdorffPolyFunctional_monomial, one_mul]

/-- Evaluating `hausdorffPolyFunctional a` on the indeterminate `X` yields `a 1`. -/
@[simp, grind =]
theorem hausdorffPolyFunctional_X (a : ℕ → ℝ) : hausdorffPolyFunctional a Polynomial.X = a 1 := by
  simpa using hausdorffPolyFunctional_X_pow a 1

/-- Evaluating `hausdorffPolyFunctional a` on the constant polynomial `C c` yields `c * a 0`. -/
@[simp, grind =]
theorem hausdorffPolyFunctional_C (a : ℕ → ℝ) (c : ℝ) :
    hausdorffPolyFunctional a (Polynomial.C c) = c * a 0 := by
  rw [← Polynomial.monomial_zero_left, hausdorffPolyFunctional_monomial]

/-- Evaluating `hausdorffPolyFunctional a` on the constant polynomial `1` yields `a 0`. -/
@[simp, grind =]
theorem hausdorffPolyFunctional_one (a : ℕ → ℝ) : hausdorffPolyFunctional a 1 = a 0 := by
  simpa using hausdorffPolyFunctional_C a 1

/-- Evaluating `hausdorffPolyFunctional a` on `bernsteinPolynomial ℝ m j` gives
`(m.choose j) * (-1) ^ (m - j) * (fwdDiff 1)^[m - j] a j`. -/
@[simp, grind =]
theorem hausdorffPolyFunctional_bernsteinPolynomial (a : ℕ → ℝ) (m j : ℕ) :
    hausdorffPolyFunctional a (bernsteinPolynomial ℝ m j) =
      (m.choose j : ℝ) * (-1 : ℝ) ^ (m - j) * (fwdDiff 1)^[m - j] a j := by
  have h1 : ((1 - Polynomial.X : Polynomial ℝ) ^ (m - j)) =
      ∑ i ∈ Finset.range (m - j + 1),
        ((-1 : ℝ) ^ i * ((m - j).choose i : ℝ)) • (Polynomial.X : Polynomial ℝ) ^ i := by
    rw [show (1 - Polynomial.X : Polynomial ℝ) = -Polynomial.X + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_eq_neg_one_mul (Polynomial.X : Polynomial ℝ), mul_pow, one_pow, mul_one,
      Algebra.smul_def, Polynomial.algebraMap_eq]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  rw [bernsteinPolynomial, h1, Finset.mul_sum]
  have h2 : ∀ i ∈ Finset.range (m - j + 1),
      (m.choose j : Polynomial ℝ) * Polynomial.X ^ j *
          (((-1 : ℝ) ^ i * ((m - j).choose i : ℝ)) • (Polynomial.X : Polynomial ℝ) ^ i) =
        ((m.choose j : ℝ) * ((-1 : ℝ) ^ i * ((m - j).choose i : ℝ))) •
          (Polynomial.X : Polynomial ℝ) ^ (j + i) := fun i _ ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq, pow_add]
    simp only [map_mul, map_natCast]; ring
  rw [Finset.sum_congr rfl h2, map_sum]
  simp only [map_smul, hausdorffPolyFunctional_X_pow, smul_eq_mul]
  have h3 : (∑ i ∈ Finset.range (m - j + 1),
      ((m.choose j : ℝ) * ((-1 : ℝ) ^ i * ((m - j).choose i : ℝ))) * a (j + i)) =
      (m.choose j : ℝ) * ∑ i ∈ Finset.range (m - j + 1),
        (-1 : ℝ) ^ i * ((m - j).choose i : ℝ) * a (j + i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h3, ← neg_one_pow_mul_fwdDiff_iter_one_eq_sum a (m - j) j, ← mul_assoc]

/-- For a completely monotone sequence `a`, `hausdorffPolyFunctional a` is nonnegative on every
Bernstein basis polynomial `bernsteinPolynomial ℝ m j`. -/
theorem hausdorffPolyFunctional_bernsteinPolynomial_nonneg {a : ℕ → ℝ}
    (ha : IsCompletelyMonotoneSeq a) (m j : ℕ) :
    0 ≤ hausdorffPolyFunctional a (bernsteinPolynomial ℝ m j) := by
  rw [hausdorffPolyFunctional_bernsteinPolynomial, mul_assoc]
  exact mul_nonneg (Nat.cast_nonneg _) (ha (m - j) j)

/-- Summing `hausdorffPolyFunctional a (bernsteinPolynomial ℝ m j)` over `0 ≤ j ≤ m` recovers
`a 0`. -/
theorem sum_hausdorffPolyFunctional_bernsteinPolynomial (a : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), hausdorffPolyFunctional a (bernsteinPolynomial ℝ m j) = a 0 := by
  rw [← map_sum, bernsteinPolynomial.sum, hausdorffPolyFunctional_one]

private lemma choose_smul_X_pow_eq_sum_bernsteinPolynomial {n m : ℕ} (hnm : n ≤ m) :
    ((m.choose n : ℝ) • Polynomial.X ^ n : Polynomial ℝ) =
      ∑ j ∈ Finset.range (m + 1), (j.choose n : ℝ) • bernsteinPolynomial ℝ m j := by
  rw [show m + 1 = n + (m - n + 1) by omega, Finset.sum_range_add, Finset.sum_eq_zero fun j hj ↦ by
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)], zero_add]
  have hterm : ∀ r ∈ Finset.range (m - n + 1),
      (((n + r).choose n : ℝ) • bernsteinPolynomial ℝ m (n + r)) =
        (m.choose n : Polynomial ℝ) * Polynomial.X ^ n * bernsteinPolynomial ℝ (m - n) r := by
    intro r _
    have hc := Nat.choose_mul (n := m) (k := n + r) (s := n) (Nat.le_add_right n r)
    rw [Nat.add_sub_cancel_left] at hc
    have hchoose_poly :
        ((n + r).choose n : Polynomial ℝ) * (m.choose (n + r) : Polynomial ℝ) =
          (m.choose n : Polynomial ℝ) * ((m - n).choose r : Polynomial ℝ) := by
      norm_cast; rw [mul_comm, hc]
    rw [bernsteinPolynomial, bernsteinPolynomial, show m - (n + r) = m - n - r by omega, pow_add,
      Algebra.smul_def, Polynomial.algebraMap_eq, map_natCast, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, hchoose_poly]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernsteinPolynomial.sum, mul_one,
    Algebra.smul_def, Polynomial.algebraMap_eq, map_natCast]

/-- Exact expansion of the monomial `X ^ n` (`n ≤ m`) in the degree-`m` Bernstein polynomial basis
in `Polynomial ℝ`. -/
theorem X_pow_eq_sum_bernsteinPolynomial {n m : ℕ} (hnm : n ≤ m) :
    (Polynomial.X ^ n : Polynomial ℝ) =
      ∑ j ∈ Finset.range (m + 1),
        ((j.choose n : ℝ) / (m.choose n : ℝ)) • bernsteinPolynomial ℝ m j := by
  have hm_ne : (m.choose n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hnm).ne'
  have h := congrArg (fun P : Polynomial ℝ ↦ (m.choose n : ℝ)⁻¹ • P)
    (choose_smul_X_pow_eq_sum_bernsteinPolynomial hnm)
  simpa [smul_smul, inv_mul_cancel₀ hm_ne, Finset.smul_sum, div_eq_inv_mul] using h

/-- Exact expansion of the monomial `X ^ n` (`n ≤ m`) over `Finset.Icc n m` in the degree-`m`
Bernstein polynomial basis. -/
theorem X_pow_eq_sum_Icc_bernsteinPolynomial {n m : ℕ} (hnm : n ≤ m) :
    (Polynomial.X ^ n : Polynomial ℝ) =
      ∑ j ∈ Finset.Icc n m,
        ((j.choose n : ℝ) / (m.choose n : ℝ)) • bernsteinPolynomial ℝ m j := by
  rw [X_pow_eq_sum_bernsteinPolynomial hnm]; symm
  refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hj).2])) fun j hj hnot ↦ ?_
  have hlt : j < n := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); have := Finset.mem_Icc.not.mp hnot; omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma abs_choose_div_sub_pow_le (n : ℕ) {m j : ℕ} (hm : n < m) (hj : j ≤ m) :
    |(j.choose n : ℝ) / (m.choose n : ℝ) - ((j : ℝ) / m) ^ n| ≤
      (n : ℝ) ^ 2 / ((m : ℝ) - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm_lt : n < m := Nat.lt_of_succ_lt hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
    have hmn_pos : (0 : ℝ) < (m : ℝ) - n := sub_pos.mpr (by exact_mod_cast hm_lt)
    have hmn1_pos : (0 : ℝ) < (m : ℝ) - ((n + 1 : ℕ) : ℝ) := sub_pos.mpr (by exact_mod_cast hm)
    have hmn_le : (m : ℝ) - ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) - n := by push_cast; linarith
    have hjm_nonneg : 0 ≤ (j : ℝ) / m := div_nonneg (Nat.cast_nonneg j) hm_pos.le
    have hjm_le_one : (j : ℝ) / m ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) hm_pos.le
    have hih := ih hm_lt
    by_cases hjn : j < n
    · simp only [Nat.choose_eq_zero_of_lt hjn, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hjn),
        Nat.cast_zero, zero_div, zero_sub, abs_neg,
        abs_of_nonneg (pow_nonneg hjm_nonneg _)] at hih ⊢
      have hpow_le : ((j : ℝ) / m) ^ (n + 1) ≤ ((j : ℝ) / m) ^ n := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hjm_nonneg n) hjm_le_one
      exact hpow_le.trans (hih.trans ((div_le_div_of_nonneg_left (sq_nonneg _) hmn1_pos
        hmn_le).trans (by gcongr; exact_mod_cast Nat.le_succ n)))
    · have hnj : n ≤ j := le_of_not_gt hjn
      have hratio : (j.choose (n + 1) : ℝ) / (m.choose (n + 1) : ℝ) =
          ((j.choose n : ℝ) / (m.choose n : ℝ)) * (((j : ℝ) - n) / ((m : ℝ) - n)) := by
        have hcj : (j.choose (n + 1) : ℝ) * (n + 1 : ℝ) = (j.choose n : ℝ) * ((j : ℝ) - n) := by
          simpa [Nat.cast_sub hnj] using congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq j n)
        have hcm : (m.choose (n + 1) : ℝ) * (n + 1 : ℝ) = (m.choose n : ℝ) * ((m : ℝ) - n) := by
          simpa [Nat.cast_sub hm_lt.le] using
            congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq m n)
        have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [← mul_div_mul_right (j.choose (n + 1) : ℝ) (m.choose (n + 1) : ℝ) hn1_ne,
          hcj, hcm, mul_div_mul_comm]
      set A : ℝ := (j.choose n : ℝ) / (m.choose n : ℝ)
      set A' : ℝ := ((j : ℝ) / m) ^ n
      set B : ℝ := ((j : ℝ) - n) / ((m : ℝ) - n)
      set B' : ℝ := (j : ℝ) / m
      have hB_nonneg : 0 ≤ B := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hnj)) hmn_pos.le
      have hB_le_one : B ≤ 1 :=
        div_le_one_of_le₀ (by linarith [show (j : ℝ) ≤ m by exact_mod_cast hj]) hmn_pos.le
      have hA'_nonneg : 0 ≤ A' := pow_nonneg hjm_nonneg n
      have hA'_le_one : A' ≤ 1 := pow_le_one₀ hjm_nonneg hjm_le_one
      have hB_diff : |B - B'| ≤ (n : ℝ) / ((m : ℝ) - n) := by
        have hdiff_eq : B' - B = (n : ℝ) * ((m : ℝ) - j) / ((m : ℝ) * ((m : ℝ) - n)) := by
          simp only [B, B']; field_simp [hm_pos.ne', hmn_pos.ne']; ring
        have hmj_nonneg : 0 ≤ (m : ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hj)
        rw [abs_sub_comm, abs_of_nonneg (by rw [hdiff_eq]; positivity), hdiff_eq]
        have hnum_le : (n : ℝ) * ((m : ℝ) - j) ≤ (n : ℝ) * m :=
          mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) j]) (Nat.cast_nonneg n)
        exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq
          (by rw [mul_comm (n : ℝ) m, mul_div_mul_left _ _ hm_pos.ne'])
      rw [hratio, pow_succ]
      calc
        |A * B - A' * B'| = |(A - A') * B + A' * (B - B')| := by ring_nf
        _ ≤ |A - A'| * B + A' * |B - B'| := (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_of_nonneg hB_nonneg, abs_mul, abs_of_nonneg hA'_nonneg])
        _ ≤ |A - A'| * 1 + 1 * |B - B'| := by gcongr
        _ ≤ ((n : ℝ) ^ 2 + n) / ((m : ℝ) - n) := by
          rw [add_div]; simpa using add_le_add hih hB_diff
        _ ≤ ((n : ℝ) ^ 2 + n) / ((m : ℝ) - ((n + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hmn1_pos hmn_le
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / ((m : ℝ) - ((n + 1 : ℕ) : ℝ)) := by
          gcongr; push_cast; linarith

private lemma hausdorffPolyFunctional_nonneg_of_eval_ge_pos {a : ℕ → ℝ}
    (ha : IsCompletelyMonotoneSeq a) {Q : Polynomial ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ x ∈ Set.Icc (0 : ℝ) 1, δ ≤ Q.eval x) :
    0 ≤ hausdorffPolyFunctional a Q := by
  let d := Q.natDegree
  let S : ℝ := ∑ n ∈ Finset.range (d + 1), |Q.coeff n| * (n : ℝ) ^ 2
  let K : ℕ := Nat.ceil (2 * S / δ)
  let m : ℕ := d + 1 + K
  have hdm : d < m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hdm
  have hQ_bern : Q = ∑ j ∈ Finset.range (m + 1),
      (∑ n ∈ Finset.range (d + 1), Q.coeff n * ((j.choose n : ℝ) / (m.choose n : ℝ))) •
        bernsteinPolynomial ℝ m j := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    have hexp : ∀ n ∈ Finset.range (d + 1),
        Polynomial.C (Q.coeff n) * Polynomial.X ^ n =
          ∑ j ∈ Finset.range (m + 1),
            (Q.coeff n * ((j.choose n : ℝ) / (m.choose n : ℝ))) • bernsteinPolynomial ℝ m j := by
      intro n hn
      rw [← smul_eq_C_mul, X_pow_eq_sum_bernsteinPolynomial
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hdm.le), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    rw [show Q.natDegree = d from rfl, Finset.sum_congr rfl hexp, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
  rw [hQ_bern, map_sum]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  rw [map_smul, smul_eq_mul]
  refine mul_nonneg ?_ (hausdorffPolyFunctional_bernsteinPolynomial_nonneg ha m j)
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjm_mem : (j : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg j) hm_pos.le,
      div_le_one_of_le₀ (by exact_mod_cast hj_le) hm_pos.le⟩
  have hQ_eval : Q.eval ((j : ℝ) / m) =
      ∑ n ∈ Finset.range (d + 1), Q.coeff n * ((j : ℝ) / m) ^ n := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]; simp [Polynomial.eval_finsetSum, d]
  have herr : |(∑ n ∈ Finset.range (d + 1), Q.coeff n * ((j.choose n : ℝ) / (m.choose n : ℝ))) -
      Q.eval ((j : ℝ) / m)| ≤ δ / 2 := by
    rw [hQ_eval, ← Finset.sum_sub_distrib]
    have hmd_pos : (0 : ℝ) < (m : ℝ) - d := sub_pos.mpr (by exact_mod_cast hdm)
    have h1 : |∑ n ∈ Finset.range (d + 1),
        (Q.coeff n * ((j.choose n : ℝ) / (m.choose n : ℝ)) - Q.coeff n * ((j : ℝ) / m) ^ n)| ≤
        S / ((m : ℝ) - d) := by
      rw [show S / ((m : ℝ) - d) =
        ∑ n ∈ Finset.range (d + 1), |Q.coeff n| * ((n : ℝ) ^ 2 / ((m : ℝ) - d)) by
          simp only [S, ← mul_div_assoc, ← Finset.sum_div]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      have hnd : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hsub_le : (m : ℝ) - d ≤ (m : ℝ) - n := by gcongr
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_choose_div_sub_pow_le n (lt_of_le_of_lt hnd hdm)
        hj_le).trans (div_le_div_of_nonneg_left (sq_nonneg _) hmd_pos hsub_le)) (abs_nonneg _)
    have hmd_ge : 2 * S / δ ≤ (m : ℝ) - d := by
      have hm_sub : (m : ℝ) - d = 1 + K := by simp only [m]; push_cast; ring
      linarith [Nat.le_ceil (2 * S / δ)]
    exact h1.trans ((div_le_iff₀ hmd_pos).mpr (by linarith [(div_le_iff₀ hδ).mp hmd_ge]))
  linarith [(abs_le.mp herr).1, hQ ((j : ℝ) / m) hjm_mem]

/-- Positivity of the polynomial moment functional: if `a` is completely monotone and `P : ℝ[X]`
satisfies `0 ≤ P.eval x` for every `x ∈ [0, 1]`, then `0 ≤ hausdorffPolyFunctional a P`. -/
theorem hausdorffPolyFunctional_nonneg_of_eval_nonneg {a : ℕ → ℝ}
    (ha : IsCompletelyMonotoneSeq a) {P : Polynomial ℝ}
    (hP : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x) :
    0 ≤ hausdorffPolyFunctional a P := by
  by_contra! hneg
  have ha0 : 0 ≤ a 0 := ha.nonneg 0
  let ε : ℝ := -hausdorffPolyFunctional a P / (2 * (a 0 + 1))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hpos := hausdorffPolyFunctional_nonneg_of_eval_ge_pos ha hε (Q := P + Polynomial.C ε)
    fun x hx ↦ by simp only [Polynomial.eval_add, Polynomial.eval_C]; linarith [hP x hx]
  rw [map_add, hausdorffPolyFunctional_C] at hpos
  have hε_bound : ε * a 0 ≤ -hausdorffPolyFunctional a P / 2 := by
    simp only [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]; nlinarith
  linarith

/-- If `a` is completely monotone and `|P.eval x| ≤ M` on `[0, 1]`, then
`|hausdorffPolyFunctional a P| ≤ a 0 * M`. -/
theorem abs_hausdorffPolyFunctional_le_of_forall_abs_le {a : ℕ → ℝ}
    (ha : IsCompletelyMonotoneSeq a) {P : Polynomial ℝ} {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ M) :
    |hausdorffPolyFunctional a P| ≤ a 0 * M := by
  have h1 : 0 ≤ hausdorffPolyFunctional a (Polynomial.C M - P) :=
    hausdorffPolyFunctional_nonneg_of_eval_nonneg ha fun x hx ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_C]; linarith [(abs_le.mp (hM x hx)).2]
  have h2 : 0 ≤ hausdorffPolyFunctional a (Polynomial.C M + P) :=
    hausdorffPolyFunctional_nonneg_of_eval_nonneg ha fun x hx ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_C]; linarith [(abs_le.mp (hM x hx)).1]
  rw [map_sub, hausdorffPolyFunctional_C] at h1
  rw [map_add, hausdorffPolyFunctional_C] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform supremum-norm bound on `[0, 1]` for the polynomial moment functional of a completely
monotone sequence: `|hausdorffPolyFunctional a P| ≤ a 0 * ‖P.toContinuousMapOn unitInterval‖`. -/
theorem abs_hausdorffPolyFunctional_le {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a)
    (P : Polynomial ℝ) :
    |hausdorffPolyFunctional a P| ≤ a 0 * ‖P.toContinuousMapOn unitInterval‖ :=
  abs_hausdorffPolyFunctional_le_of_forall_abs_le ha fun x hx ↦
    ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn unitInterval) ⟨x, hx⟩

/-! ### 4. Hausdorff's moment theorem and canonical representing measure -/

/-- Easy direction of Hausdorff's moment theorem: every sequence represented as a Hausdorff moment
sequence of a finite Borel measure on `[0, 1]` is completely monotone. -/
theorem RepresentsHausdorffMoment.isCompletelyMonotoneSeq {μ : Measure unitInterval} {a : ℕ → ℝ}
    (h : RepresentsHausdorffMoment μ a) : IsCompletelyMonotoneSeq a := by
  have := h.isFiniteMeasure
  rw [isCompletelyMonotoneSeq_iff_alternating_sum]
  intro k n
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * a (n + j) =
        ∫ x : unitInterval, (-1 : ℝ) ^ j * (k.choose j : ℝ) * (x : ℝ) ^ (n + j) ∂μ := fun j _ ↦ by
    rw [← h.integral_pow_eq (n + j), integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ fun j _ ↦
    (integrable_pow_unitInterval μ (n + j)).const_mul _]
  refine integral_nonneg fun x ↦ ?_
  rw [alternating_binomial_pow_eq]
  exact mul_nonneg (pow_nonneg x.property.1 n) (pow_nonneg (sub_nonneg.mpr x.property.2) k)

private lemma toContinuousMapOnAlgHom_unitInterval_injective :
    Function.Injective (Polynomial.toContinuousMapOnAlgHom (R := ℝ) unitInterval) := by
  intro P Q hPQ
  rw [← sub_eq_zero]
  by_contra hne
  refine Set.Icc_infinite zero_lt_one ((Finset.finite_toSet (P - Q).roots.toFinset).subset ?_)
  intro x hx
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
  simpa [sub_eq_zero] using congrArg (fun f : C(unitInterval, ℝ) ↦ f ⟨x, hx⟩) hPQ

/-- Existence half of Hausdorff's moment theorem: every completely monotone sequence `a : ℕ → ℝ`
admits a regular finite Borel representing measure on `unitInterval`. -/
theorem exists_representsHausdorffMoment_of_isCompletelyMonotoneSeq {a : ℕ → ℝ}
    (ha : IsCompletelyMonotoneSeq a) :
    ∃ μ : Measure unitInterval, μ.Regular ∧ RepresentsHausdorffMoment μ a := by
  let S : Submodule ℝ C(unitInterval, ℝ) := (polynomialFunctions unitInterval).toSubmodule
  let f : Polynomial ℝ →ₗ[ℝ] C(unitInterval, ℝ) :=
    (Polynomial.toContinuousMapOnAlgHom (R := ℝ) unitInterval).toLinearMap
  let e : Polynomial ℝ ≃ₗ[ℝ] S :=
    (LinearEquiv.ofInjective f toContinuousMapOnAlgHom_unitInterval_injective).trans
      (LinearEquiv.ofEq _ _ (by ext g; simp [S, f, polynomialFunctions]))
  have he_apply (P : Polynomial ℝ) :
      (e P : C(unitInterval, ℝ)) = P.toContinuousMapOn unitInterval := rfl
  let L₀ : S →L[ℝ] ℝ :=
    (hausdorffPolyFunctional a ∘ₗ e.symm.toLinearMap).mkContinuous (a 0) fun g ↦ by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Real.norm_eq_abs]
      have h1 : (e.symm g).toContinuousMapOn unitInterval = (g : C(unitInterval, ℝ)) :=
        (he_apply (e.symm g)).symm.trans (congrArg Subtype.val (e.apply_symm_apply g))
      exact (abs_hausdorffPolyFunctional_le ha (e.symm g)).trans_eq
        (congrArg (a 0 * ·) ((congrArg norm h1).trans (Submodule.norm_coe g)))
  have hdense : DenseRange S.subtypeL := by
    have hr : Set.range S.subtypeL = (polynomialFunctions unitInterval : Set C(I, ℝ)) := by
      ext g; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hg ↦ ⟨⟨g, hg⟩, rfl⟩⟩
    rw [DenseRange, hr, dense_iff_closure_eq]
    exact congrArg SetLike.coe polynomialFunctions_closure_eq_top'
  have hunif : IsUniformInducing S.subtypeL := Isometry.isUniformInducing fun _ _ ↦ rfl
  let Λ : C(unitInterval, ℝ) →L[ℝ] ℝ := L₀.extend S.subtypeL
  have hΛ_poly (P : Polynomial ℝ) :
      Λ (P.toContinuousMapOn unitInterval) = hausdorffPolyFunctional a P := by
    change Λ (S.subtypeL (e P)) = hausdorffPolyFunctional a P
    rw [L₀.extend_eq hdense hunif (e P)]; simp [L₀]
  have hΛ_nonneg : ∀ h : C(unitInterval, ℝ), 0 ≤ h → 0 ≤ Λ h := fun h hh ↦ by
    have hlim : Tendsto (fun m : ℕ ↦ Λ (bernsteinApproximation m h)) atTop (𝓝 (Λ h)) :=
      (Λ.continuous.tendsto h).comp (bernsteinApproximation_uniform h)
    refine ge_of_tendsto hlim (.of_forall fun m ↦ ?_)
    let Qm : Polynomial ℝ := ∑ j : Fin (m + 1), h (bernstein.z j) • bernsteinPolynomial ℝ m j
    have hQm : bernsteinApproximation m h = Qm.toContinuousMapOn unitInterval := by
      ext x
      simp only [bernsteinApproximation.apply, Qm, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, Polynomial.eval_finsetSum, Polynomial.eval_smul,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hQm, hΛ_poly Qm]
    simp only [Qm, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hh (bernstein.z j)) (hausdorffPolyFunctional_bernsteinPolynomial_nonneg ha m j)
  obtain ⟨μ, hreg, hμ⟩ := LinearMap.exists_regular_integral_eq Λ.toLinearMap hΛ_nonneg
  refine ⟨μ, hreg, inferInstance, fun n ↦ ?_⟩
  simpa [hΛ_poly (Polynomial.X ^ n)] using
    hμ ((Polynomial.X ^ n : Polynomial ℝ).toContinuousMapOn unitInterval)

/-- Every Hausdorff representing measure on `[0, 1]` is automatically regular. -/
theorem RepresentsHausdorffMoment.regular {μ : Measure unitInterval} {a : ℕ → ℝ}
    (h : RepresentsHausdorffMoment μ a) : μ.Regular := by
  obtain ⟨ν, hreg, hν⟩ :=
    exists_representsHausdorffMoment_of_isCompletelyMonotoneSeq h.isCompletelyMonotoneSeq
  rwa [h.unique hν]

/-- **Hausdorff's moment theorem**: a real sequence `a : ℕ → ℝ` is completely monotone if and only
if it is represented as the power-moment sequence of a finite Borel measure on `[0, 1]`. -/
theorem hausdorff_moment (a : ℕ → ℝ) :
    IsCompletelyMonotoneSeq a ↔ ∃ μ : Measure unitInterval, RepresentsHausdorffMoment μ a :=
  ⟨fun ha ↦ let ⟨μ, _, hμ⟩ := exists_representsHausdorffMoment_of_isCompletelyMonotoneSeq ha
    ⟨μ, hμ⟩, fun ⟨_, hμ⟩ ↦ hμ.isCompletelyMonotoneSeq⟩

/-- Unique-existence form of Hausdorff's moment theorem on `[0, 1]`. -/
theorem hausdorff_moment_existsUnique (a : ℕ → ℝ) :
    IsCompletelyMonotoneSeq a ↔ ∃! μ : Measure unitInterval, RepresentsHausdorffMoment μ a := by
  rw [hausdorff_moment]
  exact ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ, hμ, fun ν hν ↦ hν.unique hμ⟩, fun ⟨μ, hμ, _⟩ ↦ ⟨μ, hμ⟩⟩

/-- The canonical Hausdorff representing measure of `a : ℕ → ℝ` on `unitInterval`: the unique
finite Borel measure on `[0, 1]` whose power moments equal `a`, when one exists, and `0`
otherwise. -/
noncomputable def hausdorffMeasure (a : ℕ → ℝ) : Measure unitInterval := by
  classical
  exact if h : ∃ μ : Measure unitInterval, RepresentsHausdorffMoment μ a then h.choose else 0

/-- Outside the cone of Hausdorff moment sequences, `hausdorffMeasure a` is `0`. -/
theorem hausdorffMeasure_eq_zero_of_not {a : ℕ → ℝ}
    (h : ¬ ∃ μ : Measure unitInterval, RepresentsHausdorffMoment μ a) :
    hausdorffMeasure a = 0 := by
  classical rw [hausdorffMeasure, dite_eq_right h]

/-- For every completely monotone sequence `a`, `hausdorffMeasure a` represents `a` on `[0, 1]`. -/
theorem representsHausdorffMoment_hausdorffMeasure {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) :
    RepresentsHausdorffMoment (hausdorffMeasure a) a := by
  classical
  have h : ∃ μ : Measure unitInterval, RepresentsHausdorffMoment μ a := (hausdorff_moment a).mp ha
  rw [hausdorffMeasure, dite_eq_left h]; exact h.choose_spec

/-- For every sequence `a : ℕ → ℝ`, `hausdorffMeasure a` is a finite measure on `unitInterval`. -/
instance isFiniteMeasure_hausdorffMeasure (a : ℕ → ℝ) :
    IsFiniteMeasure (hausdorffMeasure a) := by
  classical
  rw [hausdorffMeasure]; split
  · rename_i h; exact h.choose_spec.isFiniteMeasure
  · infer_instance

/-- For every sequence `a : ℕ → ℝ`, `hausdorffMeasure a` is a regular Borel measure on
`unitInterval`. -/
instance regular_hausdorffMeasure (a : ℕ → ℝ) : (hausdorffMeasure a).Regular := by
  classical
  rw [hausdorffMeasure]; split
  · rename_i h; exact h.choose_spec.regular
  · infer_instance

/-- Uniqueness of `hausdorffMeasure`: any finite Borel measure on `[0, 1]` representing `a` equals
`hausdorffMeasure a`. -/
theorem eq_hausdorffMeasure (μ : Measure unitInterval) {a : ℕ → ℝ}
    (hμ : RepresentsHausdorffMoment μ a) : μ = hausdorffMeasure a :=
  hμ.unique (representsHausdorffMoment_hausdorffMeasure hμ.isCompletelyMonotoneSeq)

/-- The `n`-th power moment of `hausdorffMeasure a` recovers `a n` for every completely monotone
sequence `a`. -/
theorem integral_pow_hausdorffMeasure {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) (n : ℕ) :
    ∫ x : unitInterval, (x : ℝ) ^ n ∂(hausdorffMeasure a) = a n :=
  (representsHausdorffMoment_hausdorffMeasure ha).integral_pow_eq n

/-- The total real mass of `hausdorffMeasure a` is `a 0` when `a` is completely monotone. -/
@[simp, grind =]
theorem hausdorffMeasure_real_univ {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) :
    (hausdorffMeasure a).real Set.univ = a 0 :=
  (representsHausdorffMoment_hausdorffMeasure ha).apply_zero.symm

/-- The total `ℝ≥0∞`-mass of `hausdorffMeasure a` is `ENNReal.ofReal (a 0)` when `a` is completely
monotone. -/
@[simp, grind =]
theorem hausdorffMeasure_univ {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) :
    hausdorffMeasure a Set.univ = ENNReal.ofReal (a 0) := by
  rw [← hausdorffMeasure_real_univ ha, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- For a completely monotone sequence `a`, `hausdorffMeasure a` is a probability measure on
`[0, 1]` if and only if `a 0 = 1`. -/
theorem isProbabilityMeasure_hausdorffMeasure_iff {a : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a) :
    IsProbabilityMeasure (hausdorffMeasure a) ↔ a 0 = 1 := by
  rw [isProbabilityMeasure_iff_real, hausdorffMeasure_real_univ ha]

/-- The Hausdorff representing measure of the zero sequence is the zero measure. -/
@[simp, grind =]
theorem hausdorffMeasure_zero : hausdorffMeasure 0 = 0 :=
  (eq_hausdorffMeasure 0 RepresentsHausdorffMoment.zero).symm

/-- `hausdorffMeasure` is additive on the cone of completely monotone sequences. -/
theorem hausdorffMeasure_add {a b : ℕ → ℝ} (ha : IsCompletelyMonotoneSeq a)
    (hb : IsCompletelyMonotoneSeq b) :
    hausdorffMeasure (a + b) = hausdorffMeasure a + hausdorffMeasure b :=
  (eq_hausdorffMeasure _ ((representsHausdorffMoment_hausdorffMeasure ha).add
    (representsHausdorffMoment_hausdorffMeasure hb))).symm

/-- `hausdorffMeasure` is positively homogeneous under multiplication by `c : ℝ≥0`. -/
theorem hausdorffMeasure_const_mul (c : ℝ≥0) (a : ℕ → ℝ) :
    hausdorffMeasure (fun n ↦ (c : ℝ) * a n) = (c : ℝ≥0∞) • hausdorffMeasure a := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun n : ℕ ↦ ((0 : ℝ≥0) : ℝ) * a n) = 0 := by ext n; simp
    rw [h0, hausdorffMeasure_zero, ENNReal.coe_zero, zero_smul]
  by_cases h : ∃ μ : Measure unitInterval, RepresentsHausdorffMoment μ a
  · obtain ⟨μ, hμ⟩ := h
    exact (eq_hausdorffMeasure _
      ((representsHausdorffMoment_hausdorffMeasure hμ.isCompletelyMonotoneSeq).smul c)).symm
  · rw [hausdorffMeasure_eq_zero_of_not h, smul_zero]
    refine hausdorffMeasure_eq_zero_of_not fun ⟨ν, hν⟩ ↦ h ⟨((c⁻¹ : ℝ≥0) : ℝ≥0∞) • ν, ?_⟩
    have hfun : a = fun n ↦ ((c⁻¹ : ℝ≥0) : ℝ) * ((c : ℝ) * a n) := by ext n; simp [hc]
    rw [hfun]; exact hν.smul c⁻¹

/-- The Hausdorff representing measure of a geometric sequence `n ↦ (r : ℝ) ^ n` (`r ∈ [0, 1]`) is
the Dirac point mass at `r`. -/
@[simp, grind =]
theorem hausdorffMeasure_pow_const (r : unitInterval) :
    hausdorffMeasure (fun n ↦ (r : ℝ) ^ n) = Measure.dirac r :=
  (eq_hausdorffMeasure _ (RepresentsHausdorffMoment.dirac r)).symm

/-- The Hausdorff representing measure of the Kronecker delta sequence at `0` is the Dirac point
mass at `0 ∈ [0, 1]`. -/
@[simp, grind =]
theorem hausdorffMeasure_ite_zero :
    hausdorffMeasure (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) = Measure.dirac 0 := by
  have hfun : (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) =
      fun n : ℕ ↦ ((0 : unitInterval) : ℝ) ^ n := by ext (_ | n) <;> simp
  rw [hfun, hausdorffMeasure_pow_const]

/-- Laplace-to-Hausdorff pushforward bridge: for `f : ℝ → ℝ` continuous on `[0, ∞)` and completely
monotone on `(0, ∞)`, the Hausdorff representing measure of `n ↦ f n` on `[0, 1]` is the
pushforward of `bernsteinMeasure f` along `p ↦ e^{-p}`. -/
theorem hausdorffMeasure_natCast_eq_map_bernsteinMeasure {f : ℝ → ℝ}
    (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    hausdorffMeasure (fun n : ℕ ↦ f n) =
      (bernsteinMeasure f).map
        (fun p : ℝ≥0 ↦
          (⟨Real.exp (-(p : ℝ)), Real.exp_nonneg _,
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)⟩ : unitInterval)) := by
  let Φ : ℝ≥0 → unitInterval := fun p ↦
    ⟨Real.exp (-(p : ℝ)), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)⟩
  have hΦ_cont : Continuous Φ := by fun_prop
  refine (eq_hausdorffMeasure ((bernsteinMeasure f).map Φ) ⟨inferInstance, fun n ↦ ?_⟩).symm
  rw [integral_map hΦ_cont.aemeasurable (f := fun x : unitInterval ↦ (x : ℝ) ^ n)
    (continuous_subtypeVal.pow n).aestronglyMeasurable]
  have hexp : (fun p : ℝ≥0 ↦ (Φ p : ℝ) ^ n) = fun p : ℝ≥0 ↦ Real.exp (-((n : ℝ) * (p : ℝ))) := by
    ext p; simp only [Φ, ← Real.exp_natCast_mul, mul_neg]
  rw [hexp, ← laplaceTransform_apply, laplaceTransform_bernsteinMeasure hf (Nat.cast_nonneg n)]

/-- The Hausdorff representing measure of the natural-number restriction `n ↦ f n` of any function
`f` continuous on `[0, ∞)` and completely monotone on `(0, ∞)` assigns measure zero to `{0}`. -/
theorem hausdorffMeasure_natCast_singleton_zero {f : ℝ → ℝ}
    (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    hausdorffMeasure (fun n : ℕ ↦ f n) {0} = 0 := by
  let Φ : ℝ≥0 → unitInterval := fun p ↦
    ⟨Real.exp (-(p : ℝ)), Real.exp_nonneg _,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.coe_nonneg)⟩
  rw [hausdorffMeasure_natCast_eq_map_bernsteinMeasure hf,
    Measure.map_apply (by fun_prop : Continuous Φ).measurable (measurableSet_singleton 0)]
  have hpre : Φ ⁻¹' {(0 : unitInterval)} = ∅ := by
    ext p; simp [Subtype.ext_iff, Φ, (Real.exp_pos _).ne']
  simp [hpre]

/-! ### 5. Harmonic Lebesgue moments and non-completely-monotone witnesses -/

/-- Restricted Lebesgue measure `volume : Measure unitInterval` represents the harmonic sequence
`n ↦ ((n : ℝ) + 1)⁻¹` as a Hausdorff moment sequence. -/
theorem representsHausdorffMoment_volume :
    RepresentsHausdorffMoment (volume : Measure unitInterval) (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  refine ⟨inferInstance, fun n ↦ ?_⟩
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc fun x : ℝ ↦ x ^ n,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp [zero_pow (Nat.succ_ne_zero n)]

/-- The canonical Hausdorff representing measure of the harmonic sequence `n ↦ ((n : ℝ) + 1)⁻¹` is
Lebesgue measure on `unitInterval`. -/
@[simp, grind =]
theorem hausdorffMeasure_inv_add_one :
    hausdorffMeasure (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) = volume :=
  (eq_hausdorffMeasure _ representsHausdorffMoment_volume).symm

/-- The harmonic sequence `n ↦ ((n : ℝ) + 1)⁻¹` is completely monotone. -/
theorem isCompletelyMonotoneSeq_inv_add_one :
    IsCompletelyMonotoneSeq (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) :=
  representsHausdorffMoment_volume.isCompletelyMonotoneSeq

/-- The arithmetic sequence `n ↦ (n : ℝ)` is not completely monotone. -/
theorem not_isCompletelyMonotoneSeq_natCast :
    ¬ IsCompletelyMonotoneSeq (fun n : ℕ ↦ (n : ℝ)) := fun h ↦ by
  have h01 := h.apply_succ_le 0; norm_num at h01

/-- The geometric sequence `n ↦ (2 : ℝ) ^ n` is not completely monotone. -/
theorem not_isCompletelyMonotoneSeq_two_pow :
    ¬ IsCompletelyMonotoneSeq (fun n : ℕ ↦ (2 : ℝ) ^ n) := fun h ↦ by
  have h01 := h.apply_succ_le 0; norm_num at h01

/-- Non-vacuity witness: there exists a strictly decreasing completely monotone real sequence. -/
theorem exists_isCompletelyMonotoneSeq_strictAnti :
    ∃ a : ℕ → ℝ, IsCompletelyMonotoneSeq a ∧ StrictAnti a :=
  ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, isCompletelyMonotoneSeq_inv_add_one, fun _ _ hmn ↦
    inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)⟩

/-- Non-tautology witness: there exists a nonnegative sequence `a : ℕ → ℝ` that is not completely
monotone. -/
theorem exists_nonneg_not_isCompletelyMonotoneSeq :
    ∃ a : ℕ → ℝ, (∀ n : ℕ, 0 ≤ a n) ∧ ¬ IsCompletelyMonotoneSeq a :=
  ⟨fun n : ℕ ↦ (n : ℝ), fun n ↦ Nat.cast_nonneg n, not_isCompletelyMonotoneSeq_natCast⟩

/-- Non-vacuity witness for `RepresentsHausdorffMoment`: Lebesgue measure on `unitInterval` is a
nonzero atomless measure representing the harmonic sequence. -/
theorem exists_representsHausdorffMoment_atomless :
    ∃ (μ : Measure unitInterval) (a : ℕ → ℝ),
      RepresentsHausdorffMoment μ a ∧ μ ≠ 0 ∧ ∀ x : unitInterval, μ {x} = 0 :=
  ⟨volume, fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹, representsHausdorffMoment_volume,
    NeZero.ne volume, fun x ↦ measure_singleton x⟩

/-- Negative witness for `RepresentsHausdorffMoment`: Lebesgue measure on `unitInterval` does not
represent the arithmetic sequence `n ↦ (n : ℝ)`. -/
theorem not_representsHausdorffMoment_volume_natCast :
    ¬ RepresentsHausdorffMoment (volume : Measure unitInterval) (fun n : ℕ ↦ (n : ℝ)) :=
  fun h ↦ not_isCompletelyMonotoneSeq_natCast h.isCompletelyMonotoneSeq

/-- Non-tautology witness for `RepresentsHausdorffMoment`: there exist a nonzero finite Borel
measure `μ` on `unitInterval` and a real sequence `a` with `¬ RepresentsHausdorffMoment μ a`. -/
theorem exists_not_representsHausdorffMoment :
    ∃ (μ : Measure unitInterval) (a : ℕ → ℝ),
      IsFiniteMeasure μ ∧ μ ≠ 0 ∧ ¬ RepresentsHausdorffMoment μ a :=
  ⟨volume, fun n : ℕ ↦ (n : ℝ), inferInstance, NeZero.ne volume,
    not_representsHausdorffMoment_volume_natCast⟩

end TauCeti
