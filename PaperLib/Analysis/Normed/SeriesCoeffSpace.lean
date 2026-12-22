/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence

/-!
# Series Coefficient Banach Spaces and Schauder Basis Equivalence

This module develops Singer's series coefficient Banach space for sequences in real Banach spaces
and Albiac–Kalton's conditional-convergence characterization of Schauder basis equivalence:

1. **Series coefficient Banach space** (`NormedSpace.SeriesCoeffSpace`):
   for a sequence `v : ℕ → X` of nonzero vectors in a real Banach space `X`, the space of
   scalar sequences `a : ℕ → ℝ` for which `∑ n, a n • v n` converges conditionally, equipped
   with Singer's supremum partial-sum norm `‖a‖ = ⨆ N, ‖∑ i ∈ Finset.range N, a i • v i‖`,
   completeness (Singer, *Bases in Banach Spaces I*, Proposition 3.1), topological isomorphism
   with `X` when `v` is a Schauder basis, and isometric identification with `ℓ²(ℕ, ℝ)` when `v`
   is orthonormal in a Hilbert space.
2. **Equivalence of Schauder bases via convergence**
   (`SchauderBasis.isEquivalent_iff_condSummable`):
   Albiac–Kalton Theorem 1.3.2 identifying basis equivalence (existence of a continuous linear
   isomorphism sending `b₁ n ↦ b₂ n`) with equality of convergent coefficient series.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `NormedSpace.SeriesCoeffSpace`: the space of scalar sequences `a : ℕ → ℝ` for which
  `∑ n, a n • v n` converges conditionally in `X`.
* `NormedSpace.SeriesCoeffSpace.sumVal`, `NormedSpace.SeriesCoeffSpace.seriesNorm`: the conditional
  sum and Singer's supremum partial-sum norm on `SeriesCoeffSpace v`.
* `NormedSpace.SeriesCoeffSpace.sumCLM`: the continuous linear summation operator
  `SeriesCoeffSpace v →L[ℝ] X` of norm at most `1`.
* `NormedSpace.SeriesCoeffSpace.equivOfSchauderBasis`: topological isomorphism
  `SeriesCoeffSpace b ≃L[ℝ] X` for a Schauder basis `b` of a Banach space `X`.
* `NormedSpace.SeriesCoeffSpace.orthonormalEquivLpTwo`: linear isometry
  `SeriesCoeffSpace v ≃ₗᵢ[ℝ] ℓ^2(ℕ, ℝ)` for an orthonormal sequence `v` in a real Hilbert space.

## Main results

* `NormedSpace.bddAbove_range_norm_sum_of_hasSum`: partial-sum norms of a conditionally convergent
  series are bounded above.
* `NormedSpace.SeriesCoeffSpace.instCompleteSpace`: completeness of `SeriesCoeffSpace v` for a
  sequence of nonzero vectors in a Banach space (Singer, Proposition 3.1(1)).
* `NormedSpace.SeriesCoeffSpace.norm_sumCLM_le_one`: the summation operator `sumCLM` has
  operator norm at most `1`.
* `NormedSpace.SeriesCoeffSpace.norm_sum_smul_orthonormal`: Pythagorean norm formula for finite
  linear combinations of an orthonormal sequence.
* `SchauderBasis.isEquivalent_iff_condSummable`: equivalence of Schauder bases via conditional
  convergence of coefficient series (Albiac–Kalton, Theorem 1.3.2).

## References

* I. Singer, *Bases in Banach Spaces I* (1970), Grundlehren der mathematischen Wissenschaften
  **154**, Springer, Proposition 3.1, doi:10.1007/978-3-642-51633-7.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory* (2016), 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, Theorem 1.3.2, doi:10.1007/978-3-319-31557-7.
* Ewa M. Bednarczuk, Krzysztof W. Leśniewski, Krzysztof E. Rutkowski, *Abadie condition for
  infinite programming problems under Relaxed Constant Rank Constraint Qualification Plus*,
  arXiv:2112.07460 (2021) (source licensed under CC BY 4.0).

## Tags

Banach space, Schauder basis, series coefficient space, basis equivalence, Singer
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal lp

/-! ### Part 1: Series Coefficient Space (Singer Proposition 3.1) -/

namespace NormedSpace

section SeriesCoeffSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private theorem hasSum_conditional_iff_tendsto_range {f : ℕ → X} {x : X} :
    HasSum f x (SummationFilter.conditional ℕ) ↔
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, f i) atTop (𝓝 x) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl

/-- The partial sums `N ↦ ∑ i ∈ Finset.range N, a i • v i` of a conditionally convergent series
have bounded norms. -/
theorem bddAbove_range_norm_sum_of_hasSum {v : ℕ → X} {a : ℕ → ℝ} {x : X}
    (h : HasSum (fun n ↦ a n • v n) x (SummationFilter.conditional ℕ)) :
    BddAbove (range fun N ↦ ‖∑ i ∈ Finset.range N, a i • v i‖) :=
  (hasSum_conditional_iff_tendsto_range.mp h).norm.bddAbove_range

/-- The Banach space of scalar sequences `a : ℕ → ℝ` such that `∑ n, a n • v n` converges
conditionally in `X`, equipped with Singer's supremum partial-sum norm. -/
@[ext]
structure SeriesCoeffSpace (v : ℕ → X) where
  /-- The underlying scalar sequence. -/
  toFun : ℕ → ℝ
  /-- Conditional convergence of the associated series in `X`. -/
  summable_cond : ∃ x : X, HasSum (fun n ↦ toFun n • v n) x (SummationFilter.conditional ℕ)

instance {v : ℕ → X} : CoeFun (SeriesCoeffSpace v) (fun _ ↦ ℕ → ℝ) :=
  ⟨SeriesCoeffSpace.toFun⟩

namespace SeriesCoeffSpace

variable {v : ℕ → X}

@[simp] theorem coe_mk (f : ℕ → ℝ)
    (hf : ∃ x : X, HasSum (fun n ↦ f n • v n) x (SummationFilter.conditional ℕ)) :
    (⟨f, hf⟩ : SeriesCoeffSpace v) = f := rfl

/-- The conditional sum `∑ n, a n • v n` of a sequence `a ∈ SeriesCoeffSpace v`. -/
@[expose] def sumVal (a : SeriesCoeffSpace v) : X := a.summable_cond.choose

/-- The series `∑ n, a n • v n` converges conditionally to `a.sumVal`. -/
theorem hasSum_sumVal (a : SeriesCoeffSpace v) :
    HasSum (fun n ↦ a n • v n) a.sumVal (SummationFilter.conditional ℕ) :=
  a.summable_cond.choose_spec

/-- The ordered partial sums `∑ i ∈ Finset.range N, a i • v i` tend to `a.sumVal`. -/
theorem tendsto_partialSum (a : SeriesCoeffSpace v) :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range N, a i • v i) atTop (𝓝 a.sumVal) :=
  hasSum_conditional_iff_tendsto_range.mp a.hasSum_sumVal

/-- The partial-sum norms of `a ∈ SeriesCoeffSpace v` are bounded above. -/
theorem bddAbove_partialSum_norm (a : SeriesCoeffSpace v) :
    BddAbove (range fun N ↦ ‖∑ i ∈ Finset.range N, a i • v i‖) :=
  bddAbove_range_norm_sum_of_hasSum a.hasSum_sumVal

/-- Singer's supremum partial-sum norm on `SeriesCoeffSpace v`. -/
@[expose] def seriesNorm (a : SeriesCoeffSpace v) : ℝ :=
  ⨆ N : ℕ, ‖∑ i ∈ Finset.range N, a i • v i‖

/-- Singer's partial-sum norm is nonnegative. -/
theorem seriesNorm_nonneg (a : SeriesCoeffSpace v) : 0 ≤ a.seriesNorm :=
  le_ciSup_of_le a.bddAbove_partialSum_norm 0 (by simp)

/-- Every partial sum of `a` has norm at most `a.seriesNorm`. -/
theorem norm_partialSum_le_seriesNorm (a : SeriesCoeffSpace v) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, a i • v i‖ ≤ a.seriesNorm :=
  le_ciSup a.bddAbove_partialSum_norm N

/-- For `C ≥ 0`, `a.seriesNorm ≤ C` holds iff every partial sum has norm at most `C`. -/
theorem seriesNorm_le_iff (a : SeriesCoeffSpace v) :
    ∀ {C : ℝ}, 0 ≤ C → (a.seriesNorm ≤ C ↔ ∀ N, ‖∑ i ∈ Finset.range N, a i • v i‖ ≤ C) :=
  fun {_} _ ↦ ⟨fun h N ↦ (a.norm_partialSum_le_seriesNorm N).trans h, fun h ↦ ciSup_le h⟩

/-- The conditional sum `a.sumVal` has norm at most `a.seriesNorm`. -/
theorem norm_sumVal_le_seriesNorm (a : SeriesCoeffSpace v) : ‖a.sumVal‖ ≤ a.seriesNorm :=
  le_of_tendsto a.tendsto_partialSum.norm (Eventually.of_forall a.norm_partialSum_le_seriesNorm)

/-- Each individual term `a n • v n` has norm at most `2 * a.seriesNorm`. -/
theorem norm_term_le_two_mul_seriesNorm (a : SeriesCoeffSpace v) (n : ℕ) :
    ‖a n • v n‖ ≤ 2 * a.seriesNorm := by
  have hdiff : a n • v n =
      (∑ i ∈ Finset.range (n + 1), a i • v i) - (∑ i ∈ Finset.range n, a i • v i) := by
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  rw [hdiff]
  calc ‖(∑ i ∈ Finset.range (n + 1), a i • v i) - (∑ i ∈ Finset.range n, a i • v i)‖
      ≤ ‖∑ i ∈ Finset.range (n + 1), a i • v i‖ + ‖∑ i ∈ Finset.range n, a i • v i‖ :=
        norm_sub_le _ _
    _ ≤ a.seriesNorm + a.seriesNorm :=
        add_le_add (a.norm_partialSum_le_seriesNorm (n + 1)) (a.norm_partialSum_le_seriesNorm n)
    _ = 2 * a.seriesNorm := by ring

private def zeroElem : SeriesCoeffSpace v :=
  ⟨0, ⟨0, hasSum_conditional_iff_tendsto_range.mpr (by simp)⟩⟩

private def addElem (a b : SeriesCoeffSpace v) : SeriesCoeffSpace v :=
  ⟨a + b, ⟨a.sumVal + b.sumVal, by
    simpa [Pi.add_apply, add_smul] using a.hasSum_sumVal.add b.hasSum_sumVal⟩⟩

private def negElem (a : SeriesCoeffSpace v) : SeriesCoeffSpace v :=
  ⟨-a, ⟨-a.sumVal, by
    simpa [Pi.neg_apply, neg_smul] using a.hasSum_sumVal.neg⟩⟩

private def subElem (a b : SeriesCoeffSpace v) : SeriesCoeffSpace v :=
  ⟨a - b, ⟨a.sumVal - b.sumVal, by
    simpa [Pi.sub_apply, sub_smul] using a.hasSum_sumVal.sub b.hasSum_sumVal⟩⟩

private def smulElem (c : ℝ) (a : SeriesCoeffSpace v) : SeriesCoeffSpace v :=
  ⟨c • a, ⟨c • a.sumVal, by
    simpa [Pi.smul_apply, mul_smul] using a.hasSum_sumVal.const_smul c⟩⟩

private theorem seriesNorm_zeroElem : (zeroElem (v := v)).seriesNorm = 0 :=
  le_antisymm (ciSup_le fun N ↦ by simp [zeroElem]) (seriesNorm_nonneg zeroElem)

private theorem seriesNorm_negElem (a : SeriesCoeffSpace v) :
    (negElem a).seriesNorm = a.seriesNorm := by
  simp only [seriesNorm, negElem, coe_mk, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, norm_neg]

private theorem seriesNorm_addElem_le (a b : SeriesCoeffSpace v) :
    (addElem a b).seriesNorm ≤ a.seriesNorm + b.seriesNorm := by
  refine ciSup_le fun N ↦ ?_
  have hsum : ∑ i ∈ Finset.range N, (addElem a b) i • v i =
      (∑ i ∈ Finset.range N, a i • v i) + (∑ i ∈ Finset.range N, b i • v i) := by
    simp only [addElem, coe_mk, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [hsum]
  exact (norm_add_le _ _).trans
    (add_le_add (a.norm_partialSum_le_seriesNorm N) (b.norm_partialSum_le_seriesNorm N))

private theorem seriesNorm_smulElem_le (c : ℝ) (a : SeriesCoeffSpace v) :
    (smulElem c a).seriesNorm ≤ ‖c‖ * a.seriesNorm := by
  refine ciSup_le fun N ↦ ?_
  have hsum : ∑ i ∈ Finset.range N, (smulElem c a) i • v i =
      c • ∑ i ∈ Finset.range N, a i • v i := by
    simp only [smulElem, coe_mk, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [hsum, norm_smul]
  exact mul_le_mul_of_nonneg_left (a.norm_partialSum_le_seriesNorm N) (norm_nonneg c)

private theorem seriesNorm_smulElem (c : ℝ) (a : SeriesCoeffSpace v) :
    (smulElem c a).seriesNorm = ‖c‖ * a.seriesNorm := by
  refine le_antisymm (seriesNorm_smulElem_le c a) ?_
  by_cases hc : c = 0
  · subst hc
    have h0 : smulElem (0 : ℝ) a = zeroElem := by ext n; simp [smulElem, zeroElem]
    rw [h0, seriesNorm_zeroElem, norm_zero, zero_mul]
  · have h1 : a = smulElem c⁻¹ (smulElem c a) := by ext n; simp [smulElem, hc]
    have h2 := seriesNorm_smulElem_le c⁻¹ (smulElem c a)
    rw [← h1, norm_inv] at h2
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc ‖c‖ * a.seriesNorm ≤ ‖c‖ * (‖c‖⁻¹ * (smulElem c a).seriesNorm) :=
          mul_le_mul_of_nonneg_left h2 hpos.le
      _ = (smulElem c a).seriesNorm := by field_simp [hpos.ne']

/-- Under `[Fact (∀ n, v n ≠ 0)]`, `SeriesCoeffSpace v` carries the canonical `NormedAddCommGroup`
structure with Singer's supremum partial-sum norm. -/
instance [Fact (∀ n, v n ≠ 0)] : NormedAddCommGroup (SeriesCoeffSpace v) where
  add a b := ⟨a + b, by exact (addElem a b).summable_cond⟩
  zero := ⟨0, by exact zeroElem.summable_cond⟩
  neg a := ⟨-a, by exact (negElem a).summable_cond⟩
  sub a b := ⟨a - b, by exact (subElem a b).summable_cond⟩
  nsmul n a := ⟨(n : ℝ) • a, by exact (smulElem (n : ℝ) a).summable_cond⟩
  nsmul_zero a := by
    ext k
    change ((0 : ℕ) : ℝ) * a k = 0
    simp
  nsmul_succ n a := by
    ext k
    change (((n + 1 : ℕ) : ℝ) * a k) = (n : ℝ) * a k + a k
    push_cast; ring
  zsmul n a := ⟨(n : ℝ) • a, by exact (smulElem (n : ℝ) a).summable_cond⟩
  zsmul_zero' a := by
    ext k
    change ((0 : ℤ) : ℝ) * a k = 0
    simp
  zsmul_succ' n a := by
    ext k
    change (((Int.ofNat n.succ : ℤ) : ℝ) * a k) = ((Int.ofNat n : ℤ) : ℝ) * a k + a k
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring
  zsmul_neg' n a := by
    ext k
    change (((Int.negSucc n : ℤ) : ℝ) * a k) = -(((n.succ : ℕ) : ℝ) * a k)
    simp only [Int.cast_negSucc]
    push_cast
    ring
  add_assoc a b c := by ext n; exact add_assoc (a n) (b n) (c n)
  zero_add a := by ext n; exact zero_add (a n)
  add_zero a := by ext n; exact add_zero (a n)
  neg_add_cancel a := by ext n; exact neg_add_cancel (a n)
  add_comm a b := by ext n; exact add_comm (a n) (b n)
  sub_eq_add_neg a b := by ext n; exact sub_eq_add_neg (a n) (b n)
  norm := seriesNorm
  dist a b := seriesNorm ⟨a - b, by exact (subElem a b).summable_cond⟩
  dist_self a := by
    have h0 : (⟨a - a, (subElem a a).summable_cond⟩ : SeriesCoeffSpace v) = zeroElem := by
      ext n; exact sub_self (a n)
    rw [h0, seriesNorm_zeroElem]
  dist_comm a b := by
    have hneg : (⟨a - b, (subElem a b).summable_cond⟩ : SeriesCoeffSpace v) =
        negElem (subElem b a) := by
      ext n; exact (neg_sub (b n) (a n)).symm
    rw [hneg, seriesNorm_negElem]; rfl
  dist_triangle a b c := by
    have hadd : (⟨a - c, (subElem a c).summable_cond⟩ : SeriesCoeffSpace v) =
        addElem (subElem a b) (subElem b c) := by
      ext n; exact (sub_add_sub_cancel (a n) (b n) (c n)).symm
    rw [hadd]
    exact seriesNorm_addElem_le _ _
  eq_of_dist_eq_zero {a b} h := by
    ext n
    have hle := (subElem a b).norm_term_le_two_mul_seriesNorm n
    change (subElem a b).seriesNorm = 0 at h
    rw [h, mul_zero, norm_smul] at hle
    have hmul : ‖a n - b n‖ * ‖v n‖ = 0 := le_antisymm hle (by positivity)
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact sub_eq_zero.mp (norm_eq_zero.mp h1)
    · exact absurd (norm_eq_zero.mp h2) (Fact.out (p := ∀ k, v k ≠ 0) n)
  dist_eq a b := by
    have h : (⟨a - b, (subElem a b).summable_cond⟩ : SeriesCoeffSpace v) =
        negElem (addElem (negElem a) b) := by
      ext n; change a n - b n = -(-a n + b n); ring
    rw [h, seriesNorm_negElem]
    rfl

@[simp] theorem coe_zero [Fact (∀ n, v n ≠ 0)] : ((0 : SeriesCoeffSpace v) : ℕ → ℝ) = 0 := rfl

@[simp] theorem coe_add [Fact (∀ n, v n ≠ 0)] (a b : SeriesCoeffSpace v) :
    ((a + b : SeriesCoeffSpace v) : ℕ → ℝ) = a + b := rfl

@[simp] theorem coe_neg [Fact (∀ n, v n ≠ 0)] (a : SeriesCoeffSpace v) :
    ((-a : SeriesCoeffSpace v) : ℕ → ℝ) = -a := rfl

@[simp] theorem coe_sub [Fact (∀ n, v n ≠ 0)] (a b : SeriesCoeffSpace v) :
    ((a - b : SeriesCoeffSpace v) : ℕ → ℝ) = a - b := rfl

/-- The norm on `SeriesCoeffSpace v` equals `SeriesCoeffSpace.seriesNorm`. -/
theorem norm_eq_seriesNorm [Fact (∀ n, v n ≠ 0)] (a : SeriesCoeffSpace v) :
    ‖a‖ = a.seriesNorm := rfl

/-- Explicit supremum partial-sum formula for the norm on `SeriesCoeffSpace v`. -/
theorem norm_def [Fact (∀ n, v n ≠ 0)] (a : SeriesCoeffSpace v) :
    ‖a‖ = ⨆ N : ℕ, ‖∑ i ∈ Finset.range N, a i • v i‖ := rfl

instance [Fact (∀ n, v n ≠ 0)] : NormedSpace ℝ (SeriesCoeffSpace v) where
  smul c a := ⟨c • a, by exact (smulElem c a).summable_cond⟩
  one_smul a := by ext n; exact one_smul ℝ (a n)
  mul_smul c d a := by ext n; exact mul_smul c d (a n)
  smul_zero c := by ext; exact smul_zero c
  smul_add c a b := by ext n; exact smul_add c (a n) (b n)
  add_smul c d a := by ext n; exact add_smul c d (a n)
  zero_smul a := by ext n; exact zero_smul ℝ (a n)
  norm_smul_le c a := by exact le_of_eq (seriesNorm_smulElem c a)

@[simp] theorem coe_smul [Fact (∀ n, v n ≠ 0)] (c : ℝ) (a : SeriesCoeffSpace v) :
    ((c • a : SeriesCoeffSpace v) : ℕ → ℝ) = c • a := rfl

/-- **Singer's Proposition 3.1(1)**: when `X` is a Banach space and `v n ≠ 0` for all `n`,
`SeriesCoeffSpace v` is a Banach space. -/
instance instCompleteSpace [CompleteSpace X] [Fact (∀ n, v n ≠ 0)] :
    CompleteSpace (SeriesCoeffSpace v) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- Step 1: Extract the coordinatewise limit sequence `a : ℕ → ℝ`.
  have hcoord_cauchy : ∀ n : ℕ, CauchySeq (fun k ↦ u k n) := fun n ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    have hvn : 0 < ‖v n‖ := norm_pos_iff.mpr (Fact.out (p := ∀ k, v k ≠ 0) n)
    obtain ⟨K, hK⟩ := hu (ε * ‖v n‖ / 2) (by positivity)
    refine ⟨K, fun j hj k hk ↦ ?_⟩
    have hnorm : ‖(u j - u k) n • v n‖ ≤ 2 * ‖u j - u k‖ :=
      (u j - u k).norm_term_le_two_mul_seriesNorm n
    have hdist : ‖u j - u k‖ < ε * ‖v n‖ / 2 := by
      simpa [dist_eq_norm] using hK j hj k hk
    rw [coe_sub, Pi.sub_apply, norm_smul, Real.norm_eq_abs] at hnorm
    rw [Real.dist_eq]
    have h1 : |u j n - u k n| * ‖v n‖ < ε * ‖v n‖ := by linarith
    exact lt_of_mul_lt_mul_right h1 hvn.le
  choose a ha using fun n ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy n)
  -- Step 2: Uniform partial-sum tail estimate `‖∑_{i < N} (u k i - a i) • v i‖ ≤ ε`.
  have htail_bound : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ N : ℕ,
      ‖∑ i ∈ Finset.range N, (u k i - a i) • v i‖ ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨K, hK⟩ := hu ε hε
    refine ⟨K, fun k hk N ↦ ?_⟩
    have hsum_t : Tendsto (fun j ↦ ∑ i ∈ Finset.range N, (u k i - u j i) • v i) atTop
        (𝓝 (∑ i ∈ Finset.range N, (u k i - a i) • v i)) := by
      induction N with
      | zero => simp
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((tendsto_const_nhds.sub (ha N)).smul_const (v N))
    refine le_of_tendsto hsum_t.norm (eventually_atTop.2 ⟨K, fun j hj ↦ ?_⟩)
    have hle : ‖∑ i ∈ Finset.range N, (u k i - u j i) • v i‖ ≤ ‖u k - u j‖ :=
      (u k - u j).norm_partialSum_le_seriesNorm N
    have hlt : ‖u k - u j‖ < ε := by simpa [dist_eq_norm] using hK k hk j hj
    exact hle.trans hlt.le
  -- Step 3: Show that `∑ a i • v i` has Cauchy partial sums and thus converges in `X`.
  have ha_cauchy : CauchySeq (fun N ↦ ∑ i ∈ Finset.range N, a i • v i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := htail_bound (ε / 4) (by positivity)
    have hK_cauchy : CauchySeq (fun N ↦ ∑ i ∈ Finset.range N, u K i • v i) :=
      (u K).tendsto_partialSum.cauchySeq
    rw [Metric.cauchySeq_iff] at hK_cauchy
    obtain ⟨N₀, hN₀⟩ := hK_cauchy (ε / 4) (by positivity)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsplit : (∑ i ∈ Finset.range m, a i • v i) - (∑ i ∈ Finset.range n, a i • v i) =
        -(∑ i ∈ Finset.range m, (u K i - a i) • v i) +
        ((∑ i ∈ Finset.range m, u K i • v i) - (∑ i ∈ Finset.range n, u K i • v i)) +
        (∑ i ∈ Finset.range n, (u K i - a i) • v i) := by
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    rw [hsplit]
    have h1 : ‖-(∑ i ∈ Finset.range m, (u K i - a i) • v i)‖ ≤ ε / 4 := by
      rw [norm_neg]; exact hK K le_rfl m
    have h2 : ‖(∑ i ∈ Finset.range m, u K i • v i) - (∑ i ∈ Finset.range n, u K i • v i)‖ <
        ε / 4 := by simpa [dist_eq_norm] using hN₀ m hm n hn
    have h3 : ‖∑ i ∈ Finset.range n, (u K i - a i) • v i‖ ≤ ε / 4 := hK K le_rfl n
    have htri : ‖-(∑ i ∈ Finset.range m, (u K i - a i) • v i) +
          ((∑ i ∈ Finset.range m, u K i • v i) - (∑ i ∈ Finset.range n, u K i • v i)) +
          (∑ i ∈ Finset.range n, (u K i - a i) • v i)‖ ≤
        ‖-(∑ i ∈ Finset.range m, (u K i - a i) • v i)‖ +
          ‖(∑ i ∈ Finset.range m, u K i • v i) - (∑ i ∈ Finset.range n, u K i • v i)‖ +
          ‖∑ i ∈ Finset.range n, (u K i - a i) • v i‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith
  -- Step 4: Package `a` in `SeriesCoeffSpace v` and conclude norm convergence `u k → aElem`.
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ha_cauchy
  let aElem : SeriesCoeffSpace v := ⟨a, ⟨x, hasSum_conditional_iff_tendsto_range.mpr hx⟩⟩
  refine ⟨aElem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := htail_bound (ε / 2) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u k - aElem‖ ≤ ε / 2 :=
    ((u k - aElem).seriesNorm_le_iff (C := ε / 2) (by positivity)).2 fun N ↦ hK k hk N
  linarith

/-- The continuous linear summation map `SeriesCoeffSpace v →L[ℝ] X` sending
`a ↦ ∑ n, a n • v n`. -/
@[expose] def sumCLM [Fact (∀ n, v n ≠ 0)] : SeriesCoeffSpace v →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := sumVal
      map_add' := fun a b ↦
        (a + b).hasSum_sumVal.unique (by
          simpa [coe_add, Pi.add_apply, add_smul] using a.hasSum_sumVal.add b.hasSum_sumVal)
      map_smul' := fun c a ↦
        (c • a).hasSum_sumVal.unique (by
          simpa [coe_smul, Pi.smul_apply, mul_smul] using a.hasSum_sumVal.const_smul c) }
    1 (fun a ↦ by rw [one_mul, norm_eq_seriesNorm]; exact a.norm_sumVal_le_seriesNorm)

@[simp] theorem sumCLM_apply [Fact (∀ n, v n ≠ 0)] (a : SeriesCoeffSpace v) :
    sumCLM a = a.sumVal := rfl

/-- The series `∑ n, a n • v n` converges conditionally to `sumCLM a`. -/
theorem hasSum_sumCLM [Fact (∀ n, v n ≠ 0)] (a : SeriesCoeffSpace v) :
    HasSum (fun n ↦ a n • v n) (sumCLM a) (SummationFilter.conditional ℕ) :=
  a.hasSum_sumVal

/-- The summation operator `sumCLM` has operator norm at most `1`. -/
theorem norm_sumCLM_le_one [Fact (∀ n, v n ≠ 0)] : ‖sumCLM (v := v)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul, sumCLM_apply, norm_eq_seriesNorm]
    exact a.norm_sumVal_le_seriesNorm

/-- Every Schauder basis satisfies `Fact (∀ n, b n ≠ 0)`. -/
scoped instance instFactNeZeroOfSchauderBasis {b : SchauderBasis ℝ X} :
    Fact (∀ n, (b : ℕ → X) n ≠ 0) :=
  ⟨b.ne_zero⟩

/-- **Singer's Proposition 3.1(2)**: if `b` is a Schauder basis of a Banach space `X`, then
`sumCLM : SeriesCoeffSpace b →L[ℝ] X` upgrades to a topological isomorphism
`SeriesCoeffSpace b ≃L[ℝ] X` with inverse `x ↦ (b.coord n x)_n`. -/
@[expose] def equivOfSchauderBasis [CompleteSpace X] (b : SchauderBasis ℝ X)
    [Fact (∀ n, (b : ℕ → X) n ≠ 0)] :
    SeriesCoeffSpace (b : ℕ → X) ≃L[ℝ] X :=
  ContinuousLinearEquiv.ofBijective (sumCLM (v := b))
    (LinearMap.ker_eq_bot.mpr fun a₁ a₂ h ↦ by
      ext n
      have h1 := b.coord_eq_of_hasSum a₁.hasSum_sumVal n (by simp)
      have h2 := b.coord_eq_of_hasSum a₂.hasSum_sumVal n (by simp)
      rw [← h1, ← h2]
      exact congrArg (b.coord n) h)
    (LinearMap.range_eq_top.mpr fun x ↦
      let a : SeriesCoeffSpace (b : ℕ → X) := ⟨fun n ↦ b.coord n x, ⟨x, b.expansion x⟩⟩
      ⟨a, a.hasSum_sumVal.unique (b.expansion x)⟩)

@[simp] theorem equivOfSchauderBasis_apply [CompleteSpace X] (b : SchauderBasis ℝ X)
    [Fact (∀ n, (b : ℕ → X) n ≠ 0)] (a : SeriesCoeffSpace (b : ℕ → X)) :
    equivOfSchauderBasis b a = a.sumVal := rfl

@[simp] theorem equivOfSchauderBasis_symm_apply [CompleteSpace X] (b : SchauderBasis ℝ X)
    [Fact (∀ n, (b : ℕ → X) n ≠ 0)] (x : X) (n : ℕ) :
    (equivOfSchauderBasis b).symm x n = b.coord n x := by
  have h := ((equivOfSchauderBasis b).symm x).hasSum_sumVal
  rw [show ((equivOfSchauderBasis b).symm x).sumVal = x from
    (equivOfSchauderBasis b).apply_symm_apply x] at h
  exact (b.coord_eq_of_hasSum h n (by simp)).symm

/-- Norm of a finite linear combination of an orthonormal family equals the Euclidean norm of its
coefficients. -/
theorem norm_sum_smul_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : ℕ → H} (hv : Orthonormal ℝ v) (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ s, a i • v i‖ = Real.sqrt (∑ i ∈ s, (a i) ^ 2) := by
  have hsq : ‖∑ i ∈ s, a i • v i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hv.1 i]
      simp [sq]
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, hv.2 hji.symm, mul_zero, mul_zero]
    · intro hi'; exact absurd hi hi'
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem memℓp_of_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : ℕ → H} (hv : Orthonormal ℝ v) [Fact (∀ n, v n ≠ 0)] (a : SeriesCoeffSpace v) :
    Memℓp (a : ℕ → ℝ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ‖a‖ ^ 2) fun N ↦ ?_
  have hle : Real.sqrt (∑ i ∈ Finset.range N, a i ^ 2) ≤ ‖a‖ := by
    rw [← norm_sum_smul_orthonormal hv]
    exact a.norm_partialSum_le_seriesNorm N
  exact (Real.sqrt_le_left (norm_nonneg a)).mp hle

private theorem norm_lp_eq_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {v : ℕ → H} (hv : Orthonormal ℝ v) [Fact (∀ n, v n ≠ 0)]
    (a : SeriesCoeffSpace v) :
    ‖(⟨a.toFun, memℓp_of_orthonormal hv a⟩ : ℓ^2(ℕ, ℝ))‖ = ‖a‖ := by
  have hmem := memℓp_of_orthonormal hv a
  have hlp : ‖(⟨a.toFun, hmem⟩ : ℓ^2(ℕ, ℝ))‖ = Real.sqrt (∑' i, (a i) ^ 2) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div, lp.coe_mk]
    rw [Real.sqrt_eq_rpow, one_div]
  rw [hlp]
  have hsum : Summable (fun i ↦ (a i) ^ 2) := by
    have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp hmem
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
  refine le_antisymm ?_ ?_
  · rw [Real.sqrt_le_left (norm_nonneg a)]
    refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
    have hle : Real.sqrt (∑ i ∈ Finset.range N, a i ^ 2) ≤ ‖a‖ := by
      rw [← norm_sum_smul_orthonormal hv]
      exact a.norm_partialSum_le_seriesNorm N
    exact (Real.sqrt_le_left (norm_nonneg a)).mp hle
  · refine (a.seriesNorm_le_iff (Real.sqrt_nonneg _)).2 fun N ↦ ?_
    rw [norm_sum_smul_orthonormal hv]
    exact Real.sqrt_le_sqrt (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _)

private theorem hasSum_of_memℓp_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℝ v)
    (y : ℓ^2(ℕ, ℝ)) :
    ∃ x : H, HasSum (fun n ↦ y n • v n) x (SummationFilter.conditional ℕ) := by
  have hy_sum : Summable (fun i ↦ (y i) ^ 2) := by
    have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y)
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hm
  have hcauchy : CauchySeq (fun N ↦ ∑ i ∈ Finset.range N, y i • v i) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht := hy_sum.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N₀, hN₀⟩ := ht (ε ^ 2 / 2) (by positivity)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev]
    have hdiff : (∑ i ∈ Finset.range n, y i • v i) - (∑ i ∈ Finset.range m, y i • v i) =
        ∑ i ∈ Finset.Ico m n, y i • v i := by
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    rw [hdiff, norm_sum_smul_orthonormal hv]
    have htail : ∑ i ∈ Finset.Ico m n, y i ^ 2 =
        (∑ i ∈ Finset.range n, y i ^ 2) - (∑ i ∈ Finset.range m, y i ^ 2) := by
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    rw [htail]
    have hdm : |∑ i ∈ Finset.range m, y i ^ 2 - ∑' i, y i ^ 2| < ε ^ 2 / 2 := by
      simpa [Real.dist_eq] using hN₀ m hm
    have hdn : |∑ i ∈ Finset.range n, y i ^ 2 - ∑' i, y i ^ 2| < ε ^ 2 / 2 := by
      simpa [Real.dist_eq] using hN₀ n hn
    have hlt : (∑ i ∈ Finset.range n, y i ^ 2) - (∑ i ∈ Finset.range m, y i ^ 2) < ε ^ 2 := by
      linarith [(abs_lt.mp hdm).1, (abs_lt.mp hdn).2]
    calc Real.sqrt ((∑ i ∈ Finset.range n, y i ^ 2) - (∑ i ∈ Finset.range m, y i ^ 2))
        < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by
          rw [← htail]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hlt
      _ = ε := Real.sqrt_sq hε.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨x, hasSum_conditional_iff_tendsto_range.mpr hx⟩

/-- **Hilbert-space orthonormal remark**: if `v : ℕ → H` is an orthonormal sequence in a real
Hilbert space `H`, then `SeriesCoeffSpace v` is linearly isometric to `ℓ²(ℕ, ℝ)` via the identity
on coefficient sequences. -/
@[expose] def orthonormalEquivLpTwo {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℝ v) [Fact (∀ n, v n ≠ 0)] :
    SeriesCoeffSpace v ≃ₗᵢ[ℝ] ℓ^2(ℕ, ℝ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun a ↦ ⟨a.toFun, by exact memℓp_of_orthonormal hv a⟩
          map_add' := fun _ _ ↦ by ext n; simp [lp.coe_mk]
          map_smul' := fun _ _ ↦ by ext n; simp [lp.coe_mk] }
      norm_map' := fun a ↦ by exact norm_lp_eq_of_orthonormal hv a }
    (fun y ↦ ⟨⟨y, by exact hasSum_of_memℓp_orthonormal hv y⟩, by ext n; simp [lp.coe_mk]⟩)

@[simp] theorem orthonormalEquivLpTwo_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {v : ℕ → H} (hv : Orthonormal ℝ v)
    [Fact (∀ n, v n ≠ 0)] (a : SeriesCoeffSpace v) (n : ℕ) :
    orthonormalEquivLpTwo hv a n = a n :=
  congrFun (lp.coe_mk a.toFun (memℓp_of_orthonormal hv a)) n

end SeriesCoeffSpace

end SeriesCoeffSpace

end NormedSpace

/-! ### Part 2: Basis Equivalence via Conditional Convergence (Albiac–Kalton Theorem 1.3.2) -/

namespace SchauderBasis

section EquivalenceConvergence

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem continuous_eval_seriesCoeffSpace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (b : SchauderBasis ℝ Z)
    [Fact (∀ n, (b : ℕ → Z) n ≠ 0)] (n : ℕ) :
    Continuous (fun a : NormedSpace.SeriesCoeffSpace (b : ℕ → Z) ↦ a n) := by
  let e := NormedSpace.SeriesCoeffSpace.equivOfSchauderBasis b
  have h : (fun a : NormedSpace.SeriesCoeffSpace (b : ℕ → Z) ↦ a n) =
      fun a ↦ b.coord n (e a) :=
    funext fun a ↦ (b.coord_eq_of_hasSum a.hasSum_sumVal n (by simp)).symm
  rw [h]
  exact (b.coord n).continuous.comp e.continuous

private theorem hasSum_single_smul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : ℕ → Z) (n : ℕ) :
    HasSum (fun k ↦ (Pi.single n (1 : ℝ) : ℕ → ℝ) k • v k) (v n)
      (SummationFilter.conditional ℕ) := by
  have h : (fun k ↦ (Pi.single n (1 : ℝ) : ℕ → ℝ) k • v k) = Pi.single n (v n) := by
    ext k; by_cases hk : k = n <;> simp [hk]
  rw [h]
  exact (hasSum_pi_single n (v n)).mono_left SummationFilter.le_atTop

/-- **Albiac–Kalton Theorem 1.3.2**: two Schauder bases `b₁` of `X` and `b₂` of `Y` (real Banach
spaces) are equivalent (there is a continuous linear isomorphism sending `b₁ n ↦ b₂ n`) if and
only if a scalar series `∑ a n • b₁ n` converges conditionally in `X` precisely when
`∑ a n • b₂ n` converges conditionally in `Y`. -/
theorem isEquivalent_iff_condSummable (b₁ : SchauderBasis ℝ X) (b₂ : SchauderBasis ℝ Y) :
    b₁.IsEquivalent b₂ ↔
      ∀ a : ℕ → ℝ,
        (∃ x : X, HasSum (fun n ↦ a n • b₁ n) x (SummationFilter.conditional ℕ)) ↔
        (∃ y : Y, HasSum (fun n ↦ a n • b₂ n) y (SummationFilter.conditional ℕ)) := by
  constructor
  · exact fun heq _ ↦ heq.summable_iff
  · intro hiff
    open scoped NormedSpace.SeriesCoeffSpace in
    -- Step 1: Identify `X` and `Y` with their series coefficient Banach spaces and form the
    -- set-theoretic identity operator `Tlin : SeriesCoeffSpace b₁ →ₗ[ℝ] SeriesCoeffSpace b₂`.
    let e₁ := NormedSpace.SeriesCoeffSpace.equivOfSchauderBasis b₁
    let e₂ := NormedSpace.SeriesCoeffSpace.equivOfSchauderBasis b₂
    let Tlin : NormedSpace.SeriesCoeffSpace (b₁ : ℕ → X) →ₗ[ℝ]
        NormedSpace.SeriesCoeffSpace (b₂ : ℕ → Y) :=
      { toFun := fun a ↦ ⟨a, (hiff a).mp a.summable_cond⟩
        map_add' := fun _ _ ↦ by ext n; rfl
        map_smul' := fun _ _ ↦ by ext n; rfl }
    -- Step 2: Deduce continuity of `Tlin` via the closed graph theorem and upgrade it to a
    -- topological isomorphism `eS` via the open mapping theorem.
    have hcont : Continuous Tlin := by
      refine Tlin.continuous_of_seq_closed_graph fun u x y hux huy ↦ ?_
      ext n
      have ht₁ : Tendsto (fun k ↦ u k n) atTop (𝓝 (x n)) :=
        ((continuous_eval_seriesCoeffSpace b₁ n).tendsto x).comp hux
      have ht₂ : Tendsto (fun k ↦ Tlin (u k) n) atTop (𝓝 (y n)) :=
        ((continuous_eval_seriesCoeffSpace b₂ n).tendsto y).comp huy
      exact tendsto_nhds_unique ht₂ ht₁
    let Tclm : NormedSpace.SeriesCoeffSpace (b₁ : ℕ → X) →L[ℝ]
        NormedSpace.SeriesCoeffSpace (b₂ : ℕ → Y) :=
      { toLinearMap := Tlin
        cont := hcont }
    have hbij : Bijective Tclm := by
      refine ⟨fun a₁ a₂ h ↦ by ext n; exact congrArg (fun a ↦ a n) h,
        fun b ↦ ⟨⟨b, (hiff b).mpr b.summable_cond⟩, by ext n; rfl⟩⟩
    let eS : NormedSpace.SeriesCoeffSpace (b₁ : ℕ → X) ≃L[ℝ]
        NormedSpace.SeriesCoeffSpace (b₂ : ℕ → Y) :=
      ContinuousLinearEquiv.ofBijective Tclm
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    -- Step 3: Transport `eS` to `e : X ≃L[ℝ] Y` and verify `e (b₁ n) = b₂ n` on unit vectors.
    let e : X ≃L[ℝ] Y := (e₁.symm.trans eS).trans e₂
    rw [GeneralSchauderBasis.isEquivalent_def]
    refine ⟨e, fun n ↦ ?_⟩
    let δn : ℕ → ℝ := Pi.single n (1 : ℝ)
    have hsingle₁ := hasSum_single_smul (b₁ : ℕ → X) n
    have hsingle₂ := hasSum_single_smul (b₂ : ℕ → Y) n
    have h1 : e₁.symm (b₁ n) = ⟨δn, ⟨b₁ n, hsingle₁⟩⟩ := by
      ext k
      simp [e₁, δn, b₁.ortho, Pi.single_apply, eq_comm]
    change e₂ (eS (e₁.symm (b₁ n))) = b₂ n
    rw [h1]
    change (⟨δn, _⟩ : NormedSpace.SeriesCoeffSpace (b₂ : ℕ → Y)).sumVal = b₂ n
    exact (⟨δn, _⟩ : NormedSpace.SeriesCoeffSpace (b₂ : ℕ → Y)).hasSum_sumVal.unique hsingle₂

end EquivalenceConvergence

end SchauderBasis
