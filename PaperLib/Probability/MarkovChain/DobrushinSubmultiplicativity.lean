module

public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Dobrushin Contraction and Submultiplicativity of Mixing Distances

For a finite-state Markov chain with transition matrix `P : Matrix S S ℝ` and stationary
probability distribution `π : S → ℝ`, the maximal pairwise total-variation distance
`barTvDist P t` between rows of `P ^ t` compares to the worst-case distance `P.maxTvDist π t`
within a factor of `2`, contracts arbitrary pairs of probability distributions by the Dobrushin
contraction inequality, and is submultiplicative in the step index `t` when `P` is row-stochastic.
For primitive row-stochastic chains this yields geometric decay at multiples of the threshold
mixing time `P.mixingTime π (1 / 4)` and a universal constant comparison between `P.mixingTime π ε`
and `P.mixingTime π (1 / 4)` for every `ε > 0`, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Probability.barTvDist`: maximal pairwise total-variation distance
  `sSup {r | ∃ x y : S, r = ProbabilityTheory.tvDistVec ((P ^ t) x) ((P ^ t) y)}` between rows
  of `P ^ t`.

## Main results

* `PaperLib.Probability.maxTvDist_le_barTvDist`,
  `PaperLib.Probability.barTvDist_le_two_mul_maxTvDist`: two-sided comparison
  `P.maxTvDist π t ≤ barTvDist P t ≤ 2 * P.maxTvDist π t`.
* `PaperLib.Probability.tvDistVec_vecMul_le_mul_barTvDist`: Dobrushin total-variation contraction
  `tvDistVec (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) ≤ tvDistVec μ ν * barTvDist P t`.
* `PaperLib.Probability.barTvDist_add_le_mul`, `PaperLib.Probability.barTvDist_mul_le_pow`:
  submultiplicativity `barTvDist P (s + t) ≤ barTvDist P s * barTvDist P t` and its iterated power
  bound `barTvDist P (k * t) ≤ (barTvDist P t) ^ k`.
* `PaperLib.Probability.maxTvDist_mul_mixingTime_quarter_le`: geometric decay
  `P.maxTvDist π (k * P.mixingTime π (1 / 4)) ≤ (1 / 2) ^ k` for primitive stochastic matrices.
* `PaperLib.Probability.exists_const_mixingTime_le_mul_mixingTime_quarter`: universal constant
  `k ≥ 1` depending only on `ε > 0` such that `P.mixingTime π ε ≤ k * P.mixingTime π (1 / 4)`.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
  Society, Providence, RI, 2017, ISBN 978-1-4704-2962-1, Section 4.4.
* Thomas C. Hull, Marcus Michelen, Corrine Yap, *On random locally flat-foldable origami*,
  arXiv:2502.04279 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Probability

open scoped BigOperators Matrix
open Finset Matrix ProbabilityTheory

section BarTvDist

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Maximal row-to-row total-variation distance of `P ^ t` on a finite state space `S`. -/
noncomputable def barTvDist (P : Matrix S S ℝ) (t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x y : S, r = tvDistVec ((P ^ t) x) ((P ^ t) y)}

private lemma barTvDist_set_finite (P : Matrix S S ℝ) (t : ℕ) :
    {r : ℝ | ∃ x y : S, r = tvDistVec ((P ^ t) x) ((P ^ t) y)}.Finite := by
  refine (Set.finite_univ.image fun p : S × S ↦ tvDistVec ((P ^ t) p.1) ((P ^ t) p.2)).subset ?_
  rintro _ ⟨x, y, rfl⟩
  exact ⟨(x, y), Set.mem_univ _, rfl⟩

/-- The maximal row-to-row total-variation distance `barTvDist P t` is nonnegative. -/
theorem barTvDist_nonneg (P : Matrix S S ℝ) (t : ℕ) : 0 ≤ barTvDist P t :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ tvDistVec_nonneg _ _

/-- Every pairwise row total-variation distance of `P ^ t` is bounded above by `barTvDist P t`. -/
theorem tvDistVec_pow_le_barTvDist (P : Matrix S S ℝ) (t : ℕ) (x y : S) :
    tvDistVec ((P ^ t) x) ((P ^ t) y) ≤ barTvDist P t :=
  le_csSup (barTvDist_set_finite P t).bddAbove ⟨x, y, rfl⟩

/-- Upper bound criterion for `barTvDist P t` from a uniform bound over all pairs of states. -/
theorem barTvDist_le_of_forall {P : Matrix S S ℝ} {t : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : S, tvDistVec ((P ^ t) x) ((P ^ t) y) ≤ c) :
    barTvDist P t ≤ c :=
  Real.sSup_le (fun _ ⟨x, y, hr⟩ ↦ hr ▸ h x y) hc

/-- At step `0`, the maximal row-to-row total-variation distance between identity rows is at
most `1`. -/
theorem barTvDist_zero_le_one (P : Matrix S S ℝ) : barTvDist P 0 ≤ 1 := by
  refine barTvDist_le_of_forall zero_le_one fun x y ↦ ?_
  have hrow (a : S) : (P ^ 0) a = Pi.single a (1 : ℝ) := by
    ext z
    simp [pow_zero, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [hrow x, hrow y]
  exact tvDistVec_le_one (isProbDist_pi_single x) (isProbDist_pi_single y)

/-- Comparison `P.maxTvDist π t ≤ barTvDist P t` when `π` is a stationary probability distribution
for `P`. -/
theorem maxTvDist_le_barTvDist {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) (t : ℕ) :
    P.maxTvDist π t ≤ barTvDist P t := by
  have : Nonempty S := hπ.nonempty
  rw [maxTvDist_eq_sup']
  refine sup'_le _ _ fun x _ ↦ ?_
  have hstat_t : π ᵥ* P ^ t = π := (isStationaryMeasure_iff (P ^ t) π).mp (hstat.pow t)
  have hdiff (z : S) : (P ^ t) x z - π z = ∑ y : S, π y * ((P ^ t) x z - (P ^ t) y z) := by
    have hπz : π z = ∑ y : S, π y * (P ^ t) y z := by
      simpa [Matrix.vecMul, dotProduct] using (congrFun hstat_t z).symm
    calc (P ^ t) x z - π z
        = (∑ y : S, π y) * (P ^ t) x z - ∑ y : S, π y * (P ^ t) y z := by
          rw [hπ.sum_eq_one, one_mul, hπz]
      _ = ∑ y : S, π y * (P ^ t) x z - ∑ y : S, π y * (P ^ t) y z := by rw [sum_mul]
      _ = ∑ y : S, π y * ((P ^ t) x z - (P ^ t) y z) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun _ _ ↦ (mul_sub ..).symm
  have hsum :
      ∑ z : S, |(P ^ t) x z - π z| ≤ ∑ y : S, π y * ∑ z : S, |(P ^ t) x z - (P ^ t) y z| := by
    calc ∑ z : S, |(P ^ t) x z - π z|
        = ∑ z : S, |∑ y : S, π y * ((P ^ t) x z - (P ^ t) y z)| :=
          sum_congr rfl fun z _ ↦ by rw [hdiff z]
      _ ≤ ∑ z : S, ∑ y : S, |π y * ((P ^ t) x z - (P ^ t) y z)| :=
          sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
      _ = ∑ y : S, ∑ z : S, π y * |(P ^ t) x z - (P ^ t) y z| := by
          rw [sum_comm]
          exact sum_congr rfl fun y _ ↦ sum_congr rfl fun _ _ ↦ by
            rw [abs_mul, abs_of_nonneg (hπ.nonneg y)]
      _ = ∑ y : S, π y * ∑ z : S, |(P ^ t) x z - (P ^ t) y z| :=
          sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
  calc tvDistVec ((P ^ t) x) π
      = (1 / 2 : ℝ) * ∑ z : S, |(P ^ t) x z - π z| := tvDistVec_apply _ _
    _ ≤ (1 / 2 : ℝ) * ∑ y : S, π y * ∑ z : S, |(P ^ t) x z - (P ^ t) y z| :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ∑ y : S, π y * tvDistVec ((P ^ t) x) ((P ^ t) y) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by rw [tvDistVec_apply]; ring
    _ ≤ ∑ y : S, π y * barTvDist P t :=
        sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (tvDistVec_pow_le_barTvDist P t x y) (hπ.nonneg y)
    _ = barTvDist P t := by rw [← sum_mul, hπ.sum_eq_one, one_mul]

/-- Comparison `barTvDist P t ≤ 2 * P.maxTvDist π t` by the triangle inequality for
total-variation distance. -/
theorem barTvDist_le_two_mul_maxTvDist (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    barTvDist P t ≤ 2 * P.maxTvDist π t := by
  refine barTvDist_le_of_forall (mul_nonneg (by norm_num) (maxTvDist_nonneg P π t)) fun x y ↦ ?_
  have hrow (a : S) : tvDistVec ((P ^ t) a) π ≤ P.maxTvDist π t := by
    have hdirac : Pi.single a (1 : ℝ) ᵥ* P ^ t = (P ^ t) a := by
      ext z
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [← hdirac]
    exact tvDistVec_vecMul_pow_le_maxTvDist P π t (isProbDist_pi_single a)
  calc tvDistVec ((P ^ t) x) ((P ^ t) y)
      ≤ tvDistVec ((P ^ t) x) π + tvDistVec π ((P ^ t) y) := tvDistVec_triangle _ _ _
    _ = tvDistVec ((P ^ t) x) π + tvDistVec ((P ^ t) y) π := by rw [tvDistVec_comm π]
    _ ≤ P.maxTvDist π t + P.maxTvDist π t := add_le_add (hrow x) (hrow y)
    _ = 2 * P.maxTvDist π t := by ring

/-- Dobrushin contraction inequality: pushing forward two finite probability distributions `μ` and
`ν` by `P ^ t` contracts their total-variation distance by at most `barTvDist P t`. -/
theorem tvDistVec_vecMul_le_mul_barTvDist (P : Matrix S S ℝ) (t : ℕ) {μ ν : S → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec (μ ᵥ* P ^ t) (ν ᵥ* P ^ t) ≤ tvDistVec μ ν * barTvDist P t := by
  set δ : ℝ := tvDistVec μ ν
  by_cases hδ : δ = 0
  · have hμν : μ = ν := tvDistVec_eq_zero_iff.mp hδ
    subst hμν
    simp [δ]
  · have hδ_pos : 0 < δ := lt_of_le_of_ne (tvDistVec_nonneg μ ν) (Ne.symm hδ)
    set p : S → ℝ := fun x ↦ max (μ x - ν x) 0
    set q : S → ℝ := fun x ↦ max (ν x - μ x) 0
    have hp_nn (x : S) : 0 ≤ p x := le_max_right _ _
    have hq_nn (x : S) : 0 ≤ q x := le_max_right _ _
    have hpq_sub (x : S) : p x - q x = μ x - ν x := by
      simp only [p, q]
      rcases le_total (μ x) (ν x) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        ring
    have hpq_add (x : S) : p x + q x = |μ x - ν x| := by
      simp only [p, q]
      rcases le_total (μ x) (ν x) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
          abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    have hsum_sub : ∑ x : S, p x - ∑ x : S, q x = 0 := by
      calc ∑ x : S, p x - ∑ x : S, q x
          = ∑ x : S, (p x - q x) := (sum_sub_distrib ..).symm
        _ = ∑ x : S, (μ x - ν x) := sum_congr rfl fun x _ ↦ hpq_sub x
        _ = ∑ x : S, μ x - ∑ x : S, ν x := sum_sub_distrib ..
        _ = 0 := by rw [hμ.sum_eq_one, hν.sum_eq_one, sub_self]
    have hsum_add : ∑ x : S, p x + ∑ x : S, q x = 2 * δ := by
      calc ∑ x : S, p x + ∑ x : S, q x
          = ∑ x : S, (p x + q x) := (sum_add_distrib ..).symm
        _ = ∑ x : S, |μ x - ν x| := sum_congr rfl fun x _ ↦ hpq_add x
        _ = 2 * δ := by simp only [δ, tvDistVec_apply]; ring
    have hsum_p : ∑ x : S, p x = δ := by linarith
    have hsum_q : ∑ x : S, q x = δ := by linarith
    set μ' : S → ℝ := fun x ↦ p x / δ
    set ν' : S → ℝ := fun x ↦ q x / δ
    have hμ'_nn (x : S) : 0 ≤ μ' x := div_nonneg (hp_nn x) hδ_pos.le
    have hν'_nn (x : S) : 0 ≤ ν' x := div_nonneg (hq_nn x) hδ_pos.le
    have hμ'_sum : ∑ x : S, μ' x = 1 := by
      simp only [μ', ← sum_div, hsum_p, div_self hδ]
    have hν'_sum : ∑ x : S, ν' x = 1 := by
      simp only [ν', ← sum_div, hsum_q, div_self hδ]
    have hdiff (z : S) :
        (μ ᵥ* P ^ t) z - (ν ᵥ* P ^ t) z =
          δ * ∑ x : S, ∑ y : S, μ' x * ν' y * ((P ^ t) x z - (P ^ t) y z) := by
      have h1 :
          ∑ x : S, ∑ y : S, μ' x * ν' y * (P ^ t) x z = ∑ x : S, μ' x * (P ^ t) x z := by
        refine sum_congr rfl fun x _ ↦ ?_
        calc ∑ y : S, μ' x * ν' y * (P ^ t) x z
            = (∑ y : S, ν' y) * (μ' x * (P ^ t) x z) := by
              rw [sum_mul]
              exact sum_congr rfl fun _ _ ↦ by ring
          _ = μ' x * (P ^ t) x z := by rw [hν'_sum, one_mul]
      have h2 :
          ∑ x : S, ∑ y : S, μ' x * ν' y * (P ^ t) y z = ∑ y : S, ν' y * (P ^ t) y z := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        calc ∑ x : S, μ' x * ν' y * (P ^ t) y z
            = (∑ x : S, μ' x) * (ν' y * (P ^ t) y z) := by
              rw [sum_mul]
              exact sum_congr rfl fun _ _ ↦ by ring
          _ = ν' y * (P ^ t) y z := by rw [hμ'_sum, one_mul]
      calc (μ ᵥ* P ^ t) z - (ν ᵥ* P ^ t) z
          = ∑ x : S, (μ x - ν x) * (P ^ t) x z := by
            simp only [Matrix.vecMul, dotProduct, ← sum_sub_distrib, ← sub_mul]
        _ = ∑ x : S, δ * ((μ' x - ν' x) * (P ^ t) x z) := by
            refine sum_congr rfl fun x _ ↦ ?_
            have hcoef : δ * (μ' x - ν' x) = μ x - ν x := by
              simp only [μ', ν', mul_sub, mul_div_cancel₀ _ hδ, hpq_sub x]
            rw [← mul_assoc, hcoef]
        _ = δ * (∑ x : S, μ' x * (P ^ t) x z - ∑ x : S, ν' x * (P ^ t) x z) := by
            rw [← mul_sum, ← sum_sub_distrib]
            congr 1
            exact sum_congr rfl fun _ _ ↦ sub_mul _ _ _
        _ = δ * (∑ x : S, ∑ y : S, μ' x * ν' y * (P ^ t) x z -
              ∑ x : S, ∑ y : S, μ' x * ν' y * (P ^ t) y z) := by rw [h1, h2]
        _ = δ * ∑ x : S, ∑ y : S, μ' x * ν' y * ((P ^ t) x z - (P ^ t) y z) := by
            congr 1
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun x _ ↦ ?_
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun _ _ ↦ (mul_sub ..).symm
    have habs (z : S) :
        |(μ ᵥ* P ^ t) z - (ν ᵥ* P ^ t) z| ≤
          δ * ∑ x : S, ∑ y : S, μ' x * ν' y * |(P ^ t) x z - (P ^ t) y z| := by
      rw [hdiff z, abs_mul, abs_of_nonneg hδ_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
      calc |∑ x : S, ∑ y : S, μ' x * ν' y * ((P ^ t) x z - (P ^ t) y z)|
          ≤ ∑ x : S, |∑ y : S, μ' x * ν' y * ((P ^ t) x z - (P ^ t) y z)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : S, ∑ y : S, |μ' x * ν' y * ((P ^ t) x z - (P ^ t) y z)| :=
            sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
        _ = ∑ x : S, ∑ y : S, μ' x * ν' y * |(P ^ t) x z - (P ^ t) y z| :=
            sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hμ'_nn x) (hν'_nn y))]
    calc tvDistVec (μ ᵥ* P ^ t) (ν ᵥ* P ^ t)
        = (1 / 2 : ℝ) * ∑ z : S, |(μ ᵥ* P ^ t) z - (ν ᵥ* P ^ t) z| := tvDistVec_apply _ _
      _ ≤ (1 / 2 : ℝ) * ∑ z : S,
            (δ * ∑ x : S, ∑ y : S, μ' x * ν' y * |(P ^ t) x z - (P ^ t) y z|) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ habs z) (by norm_num)
      _ = δ * ∑ x : S, ∑ y : S, μ' x * ν' y * tvDistVec ((P ^ t) x) ((P ^ t) y) := by
          rw [← mul_sum, sum_comm]
          have hswap :
              ∑ x : S, ∑ z : S, ∑ y : S, μ' x * ν' y * |(P ^ t) x z - (P ^ t) y z| =
                ∑ x : S, ∑ y : S, ∑ z : S, μ' x * ν' y * |(P ^ t) x z - (P ^ t) y z| :=
            sum_congr rfl fun _ _ ↦ sum_comm
          rw [hswap, ← mul_assoc, mul_comm (1 / 2 : ℝ) δ, mul_assoc]
          congr 1
          rw [mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ ↦ ?_
          rw [← mul_sum, tvDistVec_apply]
          ring
      _ ≤ δ * ∑ x : S, ∑ y : S, μ' x * ν' y * barTvDist P t :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_left (tvDistVec_pow_le_barTvDist P t x y)
                (mul_nonneg (hμ'_nn x) (hν'_nn y)))
            hδ_pos.le
      _ = δ * barTvDist P t := by
          congr 1
          calc ∑ x : S, ∑ y : S, μ' x * ν' y * barTvDist P t
              = ∑ x : S, μ' x * ((∑ y : S, ν' y) * barTvDist P t) :=
                sum_congr rfl fun x _ ↦ by rw [← sum_mul, ← mul_sum, mul_assoc]
            _ = (∑ x : S, μ' x) * barTvDist P t := by rw [hν'_sum, one_mul, ← sum_mul]
            _ = barTvDist P t := by rw [hμ'_sum, one_mul]

/-- Submultiplicativity of the maximal row-to-row total-variation distance for a row-stochastic
matrix: `barTvDist P (s + t) ≤ barTvDist P s * barTvDist P t`. -/
theorem barTvDist_add_le_mul {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (s t : ℕ) :
    barTvDist P (s + t) ≤ barTvDist P s * barTvDist P t := by
  refine barTvDist_le_of_forall
    (mul_nonneg (barTvDist_nonneg P s) (barTvDist_nonneg P t)) fun x y ↦ ?_
  have hPs : IsStochasticMatrix (P ^ s) := hP.pow s
  have hrow (a : S) : (P ^ (s + t)) a = (P ^ s) a ᵥ* P ^ t := by
    ext z
    rw [pow_add, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  calc tvDistVec ((P ^ (s + t)) x) ((P ^ (s + t)) y)
      = tvDistVec ((P ^ s) x ᵥ* P ^ t) ((P ^ s) y ᵥ* P ^ t) := by rw [hrow x, hrow y]
    _ ≤ tvDistVec ((P ^ s) x) ((P ^ s) y) * barTvDist P t :=
        tvDistVec_vecMul_le_mul_barTvDist P t ⟨hPs.nonneg x, hPs.row_sum x⟩
          ⟨hPs.nonneg y, hPs.row_sum y⟩
    _ ≤ barTvDist P s * barTvDist P t :=
        mul_le_mul_of_nonneg_right (tvDistVec_pow_le_barTvDist P s x y) (barTvDist_nonneg P t)

/-- Iterated submultiplicativity of `barTvDist` for a row-stochastic matrix:
`barTvDist P (k * t) ≤ (barTvDist P t) ^ k`. -/
theorem barTvDist_mul_le_pow {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (k t : ℕ) :
    barTvDist P (k * t) ≤ (barTvDist P t) ^ k := by
  induction k with
  | zero =>
    simpa using barTvDist_zero_le_one P
  | succ k ih =>
    calc barTvDist P ((k + 1) * t)
        = barTvDist P (k * t + t) := by rw [add_mul, one_mul]
      _ ≤ barTvDist P (k * t) * barTvDist P t := barTvDist_add_le_mul hP (k * t) t
      _ ≤ (barTvDist P t) ^ k * barTvDist P t :=
          mul_le_mul_of_nonneg_right ih (barTvDist_nonneg P t)
      _ = (barTvDist P t) ^ (k + 1) := (pow_succ _ _).symm

/-- Geometric decay of the worst-case total-variation distance at multiples of the threshold
mixing time `P.mixingTime π (1 / 4)` for a primitive row-stochastic matrix. -/
theorem maxTvDist_mul_mixingTime_quarter_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) (k : ℕ) :
    P.maxTvDist π (k * P.mixingTime π (1 / 4)) ≤ (1 / 2 : ℝ) ^ k := by
  set t : ℕ := P.mixingTime π (1 / 4)
  have ht : P.maxTvDist π t ≤ 1 / 4 :=
    hPrim.maxTvDist_mixingTime_le hP hstat hπ (by norm_num : (0 : ℝ) < 1 / 4)
  have hbar : barTvDist P t ≤ 1 / 2 :=
    (barTvDist_le_two_mul_maxTvDist P π t).trans (by linarith)
  calc P.maxTvDist π (k * t)
      ≤ barTvDist P (k * t) := maxTvDist_le_barTvDist hstat hπ (k * t)
    _ ≤ (barTvDist P t) ^ k := barTvDist_mul_le_pow hP k t
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (barTvDist_nonneg P t) hbar k

end BarTvDist

/-- Universal threshold comparison for discrete total-variation mixing times: for every `ε > 0`,
there exists a positive integer `k ≥ 1` depending only on `ε` such that every finite primitive
row-stochastic matrix `P` with stationary probability distribution `π` satisfies
`P.mixingTime π ε ≤ k * P.mixingTime π (1 / 4)`. -/
theorem exists_const_mixingTime_le_mul_mixingTime_quarter.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {S : Type u} [Fintype S] [DecidableEq S]
      {P : Matrix S S ℝ} {π : S → ℝ},
      IsStochasticMatrix P → P.IsPrimitive → IsStationaryMeasure P π → IsProbDist π →
      P.mixingTime π ε ≤ k * P.mixingTime π (1 / 4) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ ε := by
    have hlt1 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    have hlt2 : ((n + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.lt_two_pow_self (n := n + 1)
    have hlt : 1 / ε < (2 : ℝ) ^ (n + 1) := hn.trans (hlt1.trans hlt2)
    have hmul : 1 < (2 : ℝ) ^ (n + 1) * ε := by
      have h1 := (div_lt_iff₀ hε).mp hlt
      simpa [mul_comm] using h1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    rw [one_div, inv_pow, ← one_div]
    exact ((div_lt_iff₀ hpos).mpr (by simpa [mul_comm] using hmul)).le
  intro S _ _ P π hP hPrim hstat hπ
  exact mixingTime_le_of_le
    ((maxTvDist_mul_mixingTime_quarter_le hP hPrim hstat hπ (n + 1)).trans hpow)

/-! ### Non-vacuity witness -/

example (k : ℕ) :
    swapMatrixFinTwo.lazyChain.maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        (k * swapMatrixFinTwo.lazyChain.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)) ≤
      (1 / 2 : ℝ) ^ k :=
  maxTvDist_mul_mixingTime_quarter_le
    (isStochasticMatrix_lazyChain isStochasticMatrix_swapMatrixFinTwo)
    isPrimitive_lazyChain_swapMatrixFinTwo
    (isStationaryMeasure_lazyChain_iff.mpr
      (isReversibleMeasure_swapMatrixFinTwo.isStationaryMeasure
        isStochasticMatrix_swapMatrixFinTwo))
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩ k

end PaperLib.Probability
