module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein's Inequality for Independent Bernoulli Random Variables

Formalizes Bernstein's exponential tail inequality for sums of independent and identically
distributed Bernoulli random variables under standard Lean axioms. Both exact binomial-sum /
Boolean-cube formulations (via `bernoulliAverage` and uniform coordinate sampling)
and the general measure-theoretic statement for `ProbabilityTheory.iIndepFun` Bernoulli families
are established.

## Main results

* `PaperLib.Probability.sum_choose_bernstein_upper`: one-sided upper-tail Bernstein bound
  `∑_{k : θ < k - m q} C(m, k) q^k (1 - q)^(m - k) ≤ exp (-θ² / (2 m q (1 - q) + 2 θ / 3))`.
* `PaperLib.Probability.sum_choose_bernstein_lower`: one-sided lower-tail Bernstein bound
  `∑_{k : θ < m q - k} C(m, k) q^k (1 - q)^(m - k) ≤ exp (-θ² / (2 m q (1 - q) + 2 θ / 3))`.
* `PaperLib.Probability.sum_choose_bernstein_abs`: two-sided binomial Bernstein bound with
  prefactor `2`.
* `PaperLib.Probability.bernoulliAverage_abs_weight_sub_gt_le`: two-sided Bernstein inequality for
  the Hamming weight under the product Bernoulli distribution `bernoulliAverage`.
* `PaperLib.Probability.card_sample_abs_weight_sub_gt_le`: two-sided Bernstein inequality for
  uniform coordinate sampling with replacement from a fixed Boolean string.
* `PaperLib.Probability.iIndepFun_bernoulli_abs_sum_sub_gt_le`: general measure-theoretic
  Bernstein inequality for i.i.d. `{0, 1}`-valued Bernoulli random variables with mean `q`.

## References

* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge University Press, 2009, Theorem 1.2 (ISBN 978-0-521-88427-3).
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, Section 2.8, Theorem 2.10
  (`doi:10.1093/acprof:oso/9780199535255.001.0001`).
-/

public section

open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Hamming weight (number of `true` coordinates) of a Boolean vector `x : ι → Bool`. -/
def boolWeight {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  #(univ.filter fun i : ι ↦ x i = true)

/-- Product Bernoulli weight of `x : ι → Bool` with parameter `q : ℝ`. -/
def bernoulliWeight {ι : Type*} [Fintype ι] (q : ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then q else 1 - q

/-- Expectation of `f : (ι → Bool) → ℝ` under the product Bernoulli distribution of parameter `q`.
-/
def bernoulliAverage {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, bernoulliWeight q x * f x

private lemma bernoulliWeight_eq_pow_mul_pow {ι : Type*} [Fintype ι] (q : ℝ) (x : ι → Bool) :
    bernoulliWeight q x = q ^ boolWeight x * (1 - q) ^ (Fintype.card ι - boolWeight x) := by
  classical
  simp only [bernoulliWeight, prod_ite, prod_const]
  have hfalse : #(univ.filter fun i : ι ↦ ¬x i = true) = Fintype.card ι - boolWeight x := by
    have hp := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i : ι ↦ x i = true)
    simp only [card_univ] at hp
    change boolWeight x + _ = Fintype.card ι at hp
    omega
  rw [hfalse]
  rfl

private lemma bernoulliAverage_comp_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (g : ℕ → ℝ) :
    bernoulliAverage q (fun x : ι → Bool ↦ g (boolWeight x)) =
      ∑ k ∈ range (Fintype.card ι + 1),
        ((Fintype.card ι).choose k : ℝ) * q ^ k * (1 - q) ^ (Fintype.card ι - k) * g k := by
  classical
  unfold bernoulliAverage
  have hpart : (univ : Finset (ι → Bool)) =
      (range (Fintype.card ι + 1)).biUnion fun k ↦
        univ.filter fun x : ι → Bool ↦ boolWeight x = k := by
    ext x
    simp only [mem_univ, mem_biUnion, mem_range, mem_filter, true_and, true_iff]
    refine ⟨boolWeight x, Nat.lt_succ_of_le ?_, rfl⟩
    simpa [boolWeight] using card_filter_le (univ : Finset ι) (fun i ↦ x i = true)
  rw [hpart, sum_biUnion]
  · refine sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ x ∈ univ.filter (fun x : ι → Bool ↦ boolWeight x = k),
        bernoulliWeight q x * g (boolWeight x) =
          q ^ k * (1 - q) ^ (Fintype.card ι - k) * g k := fun x hx ↦ by
      have hwx : boolWeight x = k := (mem_filter.mp hx).2
      rw [bernoulliWeight_eq_pow_mul_pow, hwx]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hcard : #(univ.filter fun x : ι → Bool ↦ boolWeight x = k) =
        (Fintype.card ι).choose k := by
      rw [← card_univ, ← card_powersetCard]
      refine card_bij (fun x _ ↦ univ.filter fun i : ι ↦ x i = true) ?_ ?_ ?_
      · intro x hx
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ hEq
        funext i
        have hi : i ∈ univ.filter (fun j : ι ↦ x₁ j = true) ↔
            i ∈ univ.filter (fun j : ι ↦ x₂ j = true) := by rw [hEq]
        simp only [mem_filter, mem_univ, true_and] at hi
        cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp [h1, h2] at hi ⊢
      · intro S hS
        have hfilt : (univ.filter fun i : ι ↦ decide (i ∈ S) = true) = S := by
          ext i
          rw [mem_filter]
          exact ⟨fun ⟨_, h⟩ ↦ of_decide_eq_true h, fun h ↦ ⟨mem_univ _, decide_eq_true h⟩⟩
        refine ⟨fun i ↦ decide (i ∈ S), ?_, hfilt⟩
        exact mem_filter.mpr ⟨mem_univ _, by
          rw [boolWeight, hfilt]
          exact (mem_powersetCard.mp hS).2⟩
    rw [hcard]; ring
  · intro k₁ _ k₂ _ hne
    exact disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)

private lemma sum_choose_mul_pow_mul_exp (m : ℕ) (q s : ℝ) :
    ∑ k ∈ range (m + 1),
        (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) * exp (s * ((k : ℝ) - m * q)) =
      ((1 - q) * exp (-s * q) + q * exp (s * (1 - q))) ^ m := by
  rw [add_comm ((1 - q) * exp (-s * q)), add_pow]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
  have hexp : exp ((k : ℝ) * (s * (1 - q))) * exp (((m - k : ℕ) : ℝ) * (-s * q)) =
      exp (s * ((k : ℝ) - m * q)) := by
    rw [← exp_add, Nat.cast_sub hkm]
    congr 1; ring
  calc (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) * exp (s * ((k : ℝ) - m * q))
      = (q ^ k * exp ((k : ℝ) * (s * (1 - q)))) *
          ((1 - q) ^ (m - k) * exp (((m - k : ℕ) : ℝ) * (-s * q))) * (m.choose k : ℝ) := by
        rw [← hexp]; ring

namespace PaperLib

namespace Probability

/-! ### Elementary exponential inequalities for the Bernstein cumulant bound -/

private lemma half_sq_le_exp_sub_one_sub {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 / 2 ≤ exp s - 1 - s := by
  let f : ℝ → ℝ := fun x ↦ exp x - 1 - x - x ^ 2 / 2
  have hf_diff : ∀ x, HasDerivAt f (exp x - 1 - x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    convert (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).sub h1 using 1
    ext t; simp [f]
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun x ↦ (hf_diff x).differentiableAt).continuousOn
    · exact fun x _ ↦ (hf_diff x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hf_diff x).deriv]
      linarith [add_one_le_exp x]
  have h0 : f 0 ≤ f s := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  simp only [f, exp_zero] at h0
  linarith

private lemma exp_neg_sub_one_add_le_half_sq {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) - 1 + u ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - x + 1 - exp (-x)
  have hg_diff : ∀ x, HasDerivAt g (x - 1 + exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (-t)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    convert ((h1.sub (hasDerivAt_id x)).add_const 1).sub h2 using 1
    · ext t; simp [g]
    · simp only [sub_neg_eq_add]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun x ↦ (hg_diff x).differentiableAt).continuousOn
    · exact fun x _ ↦ (hg_diff x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hg_diff x).deriv]
      linarith [add_one_le_exp (-x)]
  have h0 : g 0 ≤ g u := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simp only [g, neg_zero, exp_zero] at h0
  linarith

private lemma exp_mul_sub_one_sub_le {s y : ℝ} (hs : 0 ≤ s) (hy1 : y ≤ 1) :
    exp (s * y) - 1 - s * y ≤ y ^ 2 * (exp s - 1 - s) := by
  let F' : ℝ → ℝ := fun x ↦ y ^ 2 * (exp x - 1) - y * (exp (x * y) - 1)
  have hF'_diff : ∀ x, HasDerivAt F' (y ^ 2 * (exp x - exp (x * y))) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ y ^ 2 * (exp t - 1)) (y ^ 2 * exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).sub_const 1).const_mul (y ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ y * (exp (t * y) - 1)) (y * (exp (x * y) * y)) x := by
      have hm : HasDerivAt (fun t : ℝ ↦ t * y) y x := by simpa using (hasDerivAt_id x).mul_const y
      simpa using (hm.exp.sub_const 1).const_mul y
    convert h1.sub h2 using 1
    ring
  have hF'_mono : MonotoneOn F' (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun x ↦ (hF'_diff x).differentiableAt).continuousOn
    · exact fun x _ ↦ (hF'_diff x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hF'_diff x).deriv]
      have hx0 : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have hxy : x * y ≤ x := mul_le_of_le_one_right hx0 hy1
      exact mul_nonneg (sq_nonneg y) (sub_nonneg.mpr (exp_le_exp.mpr hxy))
  have hF'_nonneg : ∀ x ≥ 0, 0 ≤ F' x := fun x hx ↦ by
    have h0 := hF'_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
    simpa [F'] using h0
  let F : ℝ → ℝ := fun x ↦ y ^ 2 * (exp x - 1 - x) - (exp (x * y) - 1 - x * y)
  have hF_diff : ∀ x, HasDerivAt F (F' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ y ^ 2 * (exp t - 1 - t)) (y ^ 2 * (exp x - 1)) x := by
      simpa using (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).const_mul (y ^ 2)
    have hm : HasDerivAt (fun t : ℝ ↦ t * y) y x := by simpa using (hasDerivAt_id x).mul_const y
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (t * y) - 1 - t * y) (exp (x * y) * y - y) x :=
      (hm.exp.sub_const 1).sub hm
    convert h1.sub h2 using 1
    simp only [F']
    ring
  have hF_mono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun x ↦ (hF_diff x).differentiableAt).continuousOn
    · exact fun x _ ↦ (hF_diff x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hF_diff x).deriv]
      exact hF'_nonneg x (Set.mem_Ici.mp (interior_subset hx))
  have h0 := hF_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs hs
  simp only [F, exp_zero, zero_mul] at h0
  linarith

private lemma exp_sub_one_sub_le_div {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < 3) :
    exp s - 1 - s ≤ s ^ 2 / (2 * (1 - s / 3)) := by
  let G2 : ℝ → ℝ := fun x ↦ 1 + (x - 1) * exp x
  have hG2_diff : ∀ x, HasDerivAt G2 (x * exp x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1) * exp t) (1 * exp x + (x - 1) * exp x) x :=
      ((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x)
    convert h1.const_add 1 using 1
    ring
  have hG2_nonneg : ∀ x ≥ 0, 0 ≤ G2 x := fun x hx ↦ by
    have hm : MonotoneOn G2 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Differentiable.continuous fun t ↦ (hG2_diff t).differentiableAt).continuousOn
      · exact fun t _ ↦ (hG2_diff t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hG2_diff t).deriv]
        exact mul_nonneg (Set.mem_Ici.mp (interior_subset ht)) (exp_pos t).le
    have h0 := hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
    simpa [G2] using h0
  let G1 : ℝ → ℝ := fun x ↦ 2 * x - (2 - x) * (exp x - 1)
  have hG1_diff : ∀ x, HasDerivAt G1 (G2 x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ (2 - t) * (exp t - 1))
        ((-1) * (exp x - 1) + (2 - x) * exp x) x :=
      ((hasDerivAt_id x).const_sub 2).mul ((Real.hasDerivAt_exp x).sub_const 1)
    convert h1.sub h2 using 1
    simp only [G2]
    ring
  have hG1_nonneg : ∀ x ≥ 0, 0 ≤ G1 x := fun x hx ↦ by
    have hm : MonotoneOn G1 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Differentiable.continuous fun t ↦ (hG1_diff t).differentiableAt).continuousOn
      · exact fun t _ ↦ (hG1_diff t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hG1_diff t).deriv]
        exact hG2_nonneg t (Set.mem_Ici.mp (interior_subset ht))
    have h0 := hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
    simpa [G1] using h0
  let G : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - (1 - x / 3) * (exp x - 1 - x)
  have hG_diff : ∀ x, HasDerivAt G (G1 x / 3) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have ha : HasDerivAt (fun t : ℝ ↦ 1 - t / 3) (-(1 / 3)) x := by
      simpa using ((hasDerivAt_id x).div_const 3).const_sub 1
    have hb : HasDerivAt (fun t : ℝ ↦ exp t - 1 - t) (exp x - 1) x :=
      ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
    convert h1.sub (ha.mul hb) using 1
    simp only [G1]
    ring
  have hG_mono : MonotoneOn G (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun t ↦ (hG_diff t).differentiableAt).continuousOn
    · exact fun t _ ↦ (hG_diff t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hG_diff t).deriv]
      exact div_nonneg (hG1_nonneg t (Set.mem_Ici.mp (interior_subset ht))) (by norm_num)
  have h0 : 0 ≤ G s := by
    have h := hG_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs0 hs0
    simpa [G] using h
  have hden : 0 < 1 - s / 3 := by linarith
  rw [le_div_iff₀ (by positivity)]
  simp only [G] at h0
  linarith

private lemma bernoulli_mgf_le {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hs0 : 0 ≤ s) (hs3 : s < 3) :
    (1 - q) * exp (-s * q) + q * exp (s * (1 - q)) ≤
      exp (q * (1 - q) * s ^ 2 / (2 * (1 - s / 3))) := by
  have hneg : exp (-s * q) - 1 + s * q ≤ q ^ 2 * (exp s - 1 - s) := by
    have h1 : exp (-(s * q)) - 1 + s * q ≤ (s * q) ^ 2 / 2 :=
      exp_neg_sub_one_add_le_half_sq (mul_nonneg hs0 hq0)
    have h2 : q ^ 2 * (s ^ 2 / 2) ≤ q ^ 2 * (exp s - 1 - s) :=
      mul_le_mul_of_nonneg_left (half_sq_le_exp_sub_one_sub hs0) (sq_nonneg q)
    rw [show -s * q = -(s * q) by ring]
    linarith [show (s * q) ^ 2 / 2 = q ^ 2 * (s ^ 2 / 2) by ring]
  have hpos : exp (s * (1 - q)) - 1 - s * (1 - q) ≤ (1 - q) ^ 2 * (exp s - 1 - s) :=
    exp_mul_sub_one_sub_le hs0 (by linarith)
  have hcomb : (1 - q) * exp (-s * q) + q * exp (s * (1 - q)) ≤
      1 + q * (1 - q) * (exp s - 1 - s) := by
    have ha := mul_le_mul_of_nonneg_left hneg (sub_nonneg.mpr hq1)
    have hb := mul_le_mul_of_nonneg_left hpos hq0
    linarith [show (1 - q) * (q ^ 2 * (exp s - 1 - s)) + q * ((1 - q) ^ 2 * (exp s - 1 - s)) =
      q * (1 - q) * (exp s - 1 - s) by ring]
  have hdiv : q * (1 - q) * (exp s - 1 - s) ≤ q * (1 - q) * s ^ 2 / (2 * (1 - s / 3)) := by
    have hv : 0 ≤ q * (1 - q) := mul_nonneg hq0 (sub_nonneg.mpr hq1)
    have h := mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_div hs0 hs3) hv
    simpa [mul_div_assoc] using h
  calc (1 - q) * exp (-s * q) + q * exp (s * (1 - q))
      ≤ 1 + q * (1 - q) * (exp s - 1 - s) := hcomb
    _ ≤ 1 + q * (1 - q) * s ^ 2 / (2 * (1 - s / 3)) := by linarith
    _ ≤ exp (q * (1 - q) * s ^ 2 / (2 * (1 - s / 3))) := by
        linarith [add_one_le_exp (q * (1 - q) * s ^ 2 / (2 * (1 - s / 3)))]

/-! ### Exact binomial and Boolean-cube Bernstein inequalities -/

/-- **One-sided upper Bernstein inequality for the binomial distribution**: for `m : ℕ`,
`q ∈ [0, 1]`, and `θ > 0`, the probability that a `Binomial(m, q)` random variable exceeds its mean
`m * q` by more than `θ` is at most `exp (-θ² / (2 * m * q * (1 - q) + 2 * θ / 3))`. -/
theorem sum_choose_bernstein_upper (m : ℕ) {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : 0 < θ) :
    ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < (k : ℝ) - m * q),
      (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) ≤
      exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) := by
  set v : ℝ := (m : ℝ) * q * (1 - q)
  have hv0 : 0 ≤ v := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hq0) (sub_nonneg.mpr hq1)
  by_cases hv : v = 0
  · have hsum : ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < (k : ℝ) - m * q),
        (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) = 0 := by
      apply sum_eq_zero
      intro k hk
      simp only [mem_filter, mem_range] at hk
      rcases hk with ⟨hkm, hkθ⟩
      have hkm' : k ≤ m := Nat.lt_succ_iff.mp hkm
      have hmul : (m : ℝ) * q = 0 ∨ 1 - q = 0 := mul_eq_zero.mp hv
      rcases hmul with hmq | hq1'
      · rcases mul_eq_zero.mp hmq with hm0 | hq0'
        · have hm' : m = 0 := Nat.cast_eq_zero.mp hm0
          have hk' : k = 0 := by omega
          simp [hm', hk'] at hkθ
          linarith
        · have hkpos : k ≠ 0 := by
            intro hk0
            simp [hk0, hq0'] at hkθ
            linarith
          simp [hq0', zero_pow hkpos]
      · have hq_eq : q = 1 := by linarith
        have hkgt : (m : ℝ) < (k : ℝ) := by simp [hq_eq] at hkθ; linarith
        exact absurd (Nat.cast_le.mpr hkm') (not_le.mpr hkgt)
    rw [hsum]
    exact (exp_pos _).le
  · have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv)
    set s : ℝ := θ / (v + θ / 3)
    have hden_pos : 0 < v + θ / 3 := by positivity
    have hs_pos : 0 < s := div_pos hθ hden_pos
    have hs3 : s < 3 := by
      rw [div_lt_iff₀ hden_pos]
      linarith
    have h1s : 1 - s / 3 = v / (v + θ / 3) := by
      simp only [s]
      field_simp
      ring
    have hterm_nonneg : ∀ k ∈ range (m + 1),
        0 ≤ (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) := fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
        (pow_nonneg (sub_nonneg.mpr hq1) _)
    -- Step 1: Cramér–Chernoff exponential Markov inequality with parameter s.
    have hmarkov : (∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < (k : ℝ) - m * q),
        (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k)) * exp (s * θ) ≤
        ∑ k ∈ range (m + 1),
          (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) * exp (s * ((k : ℝ) - m * q)) := by
      rw [sum_mul]
      calc ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < (k : ℝ) - m * q),
            (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) * exp (s * θ)
          ≤ ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < (k : ℝ) - m * q),
            (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) * exp (s * ((k : ℝ) - m * q)) := by
            refine sum_le_sum fun k hk ↦ ?_
            simp only [mem_filter] at hk
            exact mul_le_mul_of_nonneg_left
              (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk.2.le hs_pos.le))
              (hterm_nonneg k hk.1)
        _ ≤ ∑ k ∈ range (m + 1),
            (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) * exp (s * ((k : ℝ) - m * q)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k hk _ ↦
              mul_nonneg (hterm_nonneg k hk) (exp_pos _).le
    -- Step 2: Factorize binomial MGF and apply the single-trial Bernstein cumulant bound.
    have hmgf : ∑ k ∈ range (m + 1),
        (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) * exp (s * ((k : ℝ) - m * q)) ≤
        exp (v * s ^ 2 / (2 * (1 - s / 3))) := by
      rw [sum_choose_mul_pow_mul_exp]
      have hbase_nn : 0 ≤ (1 - q) * exp (-s * q) + q * exp (s * (1 - q)) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (exp_pos _).le)
          (mul_nonneg hq0 (exp_pos _).le)
      calc ((1 - q) * exp (-s * q) + q * exp (s * (1 - q))) ^ m
          ≤ (exp (q * (1 - q) * s ^ 2 / (2 * (1 - s / 3)))) ^ m :=
            pow_le_pow_left₀ hbase_nn (bernoulli_mgf_le hq0 hq1 hs_pos.le hs3) m
        _ = exp (v * s ^ 2 / (2 * (1 - s / 3))) := by
            rw [← exp_natCast_mul]
            congr 1
            simp only [v]
            ring
    have hle : ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < (k : ℝ) - m * q),
        (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) ≤
        exp (v * s ^ 2 / (2 * (1 - s / 3)) - s * θ) := by
      rw [exp_sub, le_div_iff₀ (exp_pos _)]
      exact hmarkov.trans hmgf
    refine hle.trans (le_of_eq ?_)
    congr 1
    rw [h1s]
    have h2v : 2 * (m : ℝ) * q * (1 - q) + 2 * θ / 3 = 2 * (v + θ / 3) := by
      simp only [v]; ring
    have hv_ne : v ≠ 0 := hv
    have hden_ne : v + θ / 3 ≠ 0 := hden_pos.ne'
    rw [h2v]
    simp only [s]
    field_simp
    ring

/-- **One-sided lower Bernstein inequality for the binomial distribution**: for `m : ℕ`,
`q ∈ [0, 1]`, and `θ > 0`, the probability that a `Binomial(m, q)` random variable falls below its
mean `m * q` by more than `θ` is at most `exp (-θ² / (2 * m * q * (1 - q) + 2 * θ / 3))`. -/
theorem sum_choose_bernstein_lower (m : ℕ) {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : 0 < θ) :
    ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < m * q - (k : ℝ)),
      (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) ≤
      exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) := by
  have hupper := sum_choose_bernstein_upper m (q := 1 - q) (sub_nonneg.mpr hq1) (by linarith) hθ
  have hbij : ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < m * q - (k : ℝ)),
      (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) =
      ∑ j ∈ (range (m + 1)).filter (fun j : ℕ ↦ θ < (j : ℝ) - m * (1 - q)),
        (m.choose j : ℝ) * (1 - q) ^ j * (1 - (1 - q)) ^ (m - j) := by
    refine sum_nbij (fun k ↦ m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      have hkm : k ≤ m := Nat.lt_succ_iff.mp hk.1
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub hkm]
      linarith [hk.2]
    · intro a ha b hb hab
      have ha' : a < m + 1 := mem_range.mp (mem_filter.mp ha).1
      have hb' : b < m + 1 := mem_range.mp (mem_filter.mp hb).1
      dsimp only at hab
      omega
    · intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
      have hjθ : θ < (j : ℝ) - m * (1 - q) := (mem_filter.mp hj).2
      refine ⟨m - j, ?_, by dsimp only; omega⟩
      simp only [mem_coe, mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub hjm]
      linarith [hjθ]
    · intro k hk
      simp only [mem_filter, mem_range] at hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp hk.1
      rw [Nat.choose_symm hkm, Nat.sub_sub_self hkm, sub_sub_cancel]
      ring
  rw [hbij]
  refine hupper.trans (le_of_eq ?_)
  congr 1
  ring

/-- **Two-sided Bernstein inequality for the binomial distribution**: for `m : ℕ`, `q ∈ [0, 1]`,
and `θ > 0`,
`∑_{k : θ < |k - m * q|} C(m, k) q^k (1 - q)^(m - k) ≤ 2 exp (-θ² / (2 m q (1 - q) + 2 θ / 3))`. -/
theorem sum_choose_bernstein_abs (m : ℕ) {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : 0 < θ) :
    ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < |(k : ℝ) - m * q|),
      (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) ≤
      2 * exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) := by
  set S_up := (range (m + 1)).filter (fun k : ℕ ↦ θ < (k : ℝ) - m * q)
  set S_lo := (range (m + 1)).filter (fun k : ℕ ↦ θ < m * q - (k : ℝ))
  have hsub : (range (m + 1)).filter (fun k : ℕ ↦ θ < |(k : ℝ) - m * q|) ⊆ S_up ∪ S_lo := by
    intro k hk
    simp only [S_up, S_lo, mem_union, mem_filter, lt_abs] at hk ⊢
    rcases hk.2 with h1 | h2
    · exact Or.inl ⟨hk.1, h1⟩
    · exact Or.inr ⟨hk.1, by linarith⟩
  have hdisj : Disjoint S_up S_lo := by
    rw [disjoint_left]
    intro k hk1 hk2
    simp only [S_up, S_lo, mem_filter] at hk1 hk2
    linarith
  have hnn : ∀ k ∈ S_up ∪ S_lo,
      0 ≤ (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) := fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
      (pow_nonneg (sub_nonneg.mpr hq1) _)
  calc ∑ k ∈ (range (m + 1)).filter (fun k : ℕ ↦ θ < |(k : ℝ) - m * q|),
        (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k)
      ≤ ∑ k ∈ S_up ∪ S_lo, (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) :=
        sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hnn k hk
    _ = (∑ k ∈ S_up, (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k)) +
        (∑ k ∈ S_lo, (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k)) :=
        sum_union hdisj
    _ ≤ exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) +
        exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) :=
        add_le_add (sum_choose_bernstein_upper m hq0 hq1 hθ)
          (sum_choose_bernstein_lower m hq0 hq1 hθ)
    _ = 2 * exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) := by ring

/-- **Bernstein's inequality on the product-Bernoulli Boolean cube**: under the `q`-biased product
distribution `bernoulliAverage q` over `ι → Bool` (`m = Fintype.card ι`), the
probability that the Hamming weight deviates from `m * q` by more than `θ > 0` is at most
`2 * exp (-θ² / (2 * m * q * (1 - q) + 2 * θ / 3))`. -/
theorem bernoulliAverage_abs_weight_sub_gt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hθ : 0 < θ)
    [inst : DecidablePred fun x : ι → Bool ↦
      θ < |(boolWeight x : ℝ) - Fintype.card ι * q|] :
    bernoulliAverage q
      (fun x : ι → Bool ↦
        if θ < |(boolWeight x : ℝ) - Fintype.card ι * q| then (1 : ℝ) else 0) ≤
      2 * exp (-θ ^ 2 / (2 * Fintype.card ι * q * (1 - q) + 2 * θ / 3)) := by
  let decK : DecidablePred (fun k : ℕ ↦ θ < |(k : ℝ) - Fintype.card ι * q|) :=
    fun _ ↦ Classical.propDecidable _
  have hcon : bernoulliAverage q
      (fun x : ι → Bool ↦
        @ite ℝ (θ < |(boolWeight x : ℝ) - Fintype.card ι * q|) (inst x) 1 0) =
      bernoulliAverage q
        (fun x : ι → Bool ↦
          @ite ℝ (θ < |(boolWeight x : ℝ) - Fintype.card ι * q|)
            (decK (boolWeight x)) 1 0) :=
    sum_congr rfl fun x _ ↦ by
      by_cases h : θ < |(boolWeight x : ℝ) - Fintype.card ι * q| <;> simp [h]
  have hcomp := bernoulliAverage_comp_weight (ι := ι) q
    (fun k ↦ @ite ℝ (θ < |(k : ℝ) - Fintype.card ι * q|) (decK k) 1 0)
  have hsf : (∑ k ∈ range (Fintype.card ι + 1),
      ((Fintype.card ι).choose k : ℝ) * q ^ k * (1 - q) ^ (Fintype.card ι - k) *
        @ite ℝ (θ < |(k : ℝ) - Fintype.card ι * q|) (decK k) 1 0) =
      ∑ k ∈ @Finset.filter ℕ
        (fun k : ℕ ↦ θ < |(k : ℝ) - Fintype.card ι * q|) decK (range (Fintype.card ι + 1)),
        ((Fintype.card ι).choose k : ℝ) * q ^ k * (1 - q) ^ (Fintype.card ι - k) := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases h : θ < |(k : ℝ) - Fintype.card ι * q| <;> simp [h]
  have hRHS : bernoulliAverage q
      (fun x : ι → Bool ↦
        @ite ℝ (θ < |(boolWeight x : ℝ) - Fintype.card ι * q|)
          (decK (boolWeight x)) 1 0) ≤
      2 * exp (-θ ^ 2 / (2 * Fintype.card ι * q * (1 - q) + 2 * θ / 3)) := by
    refine (le_of_eq (hcomp.trans hsf)).trans ?_
    refine (le_of_eq (by refine sum_congr ?_ fun _ _ ↦ rfl; ext k; simp)).trans
      (sum_choose_bernstein_abs (Fintype.card ι) hq0 hq1 hθ)
  exact Eq.trans_le hcon hRHS

/-- **Bernstein's inequality for uniform coordinate sampling with replacement**: given a nonempty
index type `α` and a Boolean vector `a : α → Bool` with fraction `q = weight a / card α` of `true`
entries, sampling `m` coordinates independently and uniformly via `I : Fin m → α` yields Hamming
weight concentrating around `m * q`. -/
theorem card_sample_abs_weight_sub_gt_le {α : Type*} [Fintype α] [Nonempty α]
    (a : α → Bool) (m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    (#(univ.filter (fun I : Fin m → α ↦
      θ < |(boolWeight (fun j : Fin m ↦ a (I j)) : ℝ) -
        m * ((boolWeight a : ℝ) / Fintype.card α)|)) : ℝ) /
      (Fintype.card α : ℝ) ^ m ≤
      2 * exp (-θ ^ 2 /
        (2 * m * ((boolWeight a : ℝ) / Fintype.card α) *
          (1 - (boolWeight a : ℝ) / Fintype.card α) + 2 * θ / 3)) := by
  classical
  set n : ℕ := Fintype.card α
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set w : ℕ := boolWeight a
  have hwn : w ≤ n := by
    simpa [w, n, boolWeight] using
      (card_filter_le (univ : Finset α) (fun i ↦ a i = true))
  set q : ℝ := (w : ℝ) / (n : ℝ)
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg w) hn_pos_r.le
  have hq1 : q ≤ 1 := (div_le_one hn_pos_r).mpr (Nat.cast_le.mpr hwn)
  -- Partition `Fin m → α` according to the induced Boolean pattern `j ↦ a (I j)`.
  have hcount : ∀ x : Fin m → Bool,
      (#(univ.filter (fun I : Fin m → α ↦ (fun j ↦ a (I j)) = x)) : ℝ) =
        (w : ℝ) ^ boolWeight x * (n - w : ℝ) ^ (m - boolWeight x) := by
    intro x
    have hset : univ.filter (fun I : Fin m → α ↦ (fun j ↦ a (I j)) = x) =
        Fintype.piFinset (fun j : Fin m ↦ univ.filter (fun i : α ↦ a i = x j)) := by
      ext I
      simp [Fintype.mem_piFinset, funext_iff]
    rw [hset, Fintype.card_piFinset, Nat.cast_prod]
    have hfactor : ∀ j : Fin m,
        (#(univ.filter (fun i : α ↦ a i = x j)) : ℝ) =
          if x j then (w : ℝ) else (n - w : ℝ) := by
      intro j
      cases hxj : x j
      · have hpart := card_filter_add_card_filter_not (s := (univ : Finset α))
          (fun i : α ↦ a i = false)
        simp only [card_univ, Bool.not_eq_false] at hpart
        have hfalse : #(univ.filter (fun i : α ↦ a i = false)) = n - w := by
          change _ + w = n at hpart; omega
        simp [hfalse, Nat.cast_sub hwn]
      · simp [w, boolWeight]
    simp_rw [hfactor]
    rw [prod_ite, prod_const, prod_const]
    have htrue : #(univ.filter (fun j : Fin m ↦ x j = true)) = boolWeight x := rfl
    have hfalse : #(univ.filter (fun j : Fin m ↦ ¬x j = true)) = m - boolWeight x := by
      have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun j : Fin m ↦ x j = true)
      simp only [card_univ, Fintype.card_fin] at hp
      omega
    rw [htrue, hfalse]
  have heq : (#(univ.filter (fun I : Fin m → α ↦
      θ < |(boolWeight (fun j : Fin m ↦ a (I j)) : ℝ) - m * q|)) : ℝ) /
      (n : ℝ) ^ m =
      bernoulliAverage q
        (fun x : Fin m → Bool ↦
          if θ < |(boolWeight x : ℝ) - Fintype.card (Fin m) * q| then 1 else 0) := by
    simp only [Fintype.card_fin, bernoulliAverage, mul_ite, mul_one, mul_zero,
      ← sum_filter]
    rw [div_eq_iff (pow_ne_zero m hn_pos_r.ne'), sum_mul]
    have hfiber : #(univ.filter (fun I : Fin m → α ↦
        θ < |(boolWeight (fun j : Fin m ↦ a (I j)) : ℝ) - m * q|)) =
        ∑ x ∈ univ.filter (fun x : Fin m → Bool ↦
          θ < |(boolWeight x : ℝ) - m * q|),
          #(univ.filter (fun I : Fin m → α ↦ (fun j ↦ a (I j)) = x)) := by
      rw [← card_biUnion]
      · congr 1
        ext I
        simp
      · intro x _ y _ hxy
        exact Finset.disjoint_left.mpr fun I hIx hIy ↦ by
          simp only [mem_filter, mem_univ, true_and] at hIx hIy
          exact hxy (hIx.symm.trans hIy)
    rw [hfiber, Nat.cast_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [hcount x, bernoulliWeight_eq_pow_mul_pow]
    simp only [Fintype.card_fin]
    have hwx : boolWeight x ≤ m := by
      simpa [boolWeight] using
        (card_filter_le (univ : Finset (Fin m)) (fun j ↦ x j = true))
    have h1q : 1 - q = (n - w : ℝ) / (n : ℝ) := by
      simp only [q]
      field_simp
    rw [h1q, div_pow, div_pow]
    have hpow : (n : ℝ) ^ m =
        (n : ℝ) ^ boolWeight x * (n : ℝ) ^ (m - boolWeight x) := by
      rw [← pow_add, Nat.add_sub_of_le hwx]
    rw [hpow]
    field_simp
  rw [heq]
  refine (bernoulliAverage_abs_weight_sub_gt_le (ι := Fin m) hq0 hq1 hθ).trans (le_of_eq ?_)
  rw [Fintype.card_fin]

/-! ### General measure-theoretic Bernstein inequality for i.i.d. Bernoulli random variables -/

/-- **Bernstein's inequality for i.i.d. Bernoulli random variables** (Dubhashi–Panconesi,
Theorem 1.2): let `X₁, …, Xₘ` be independent random variables on a probability space `(Ω, P)` each
taking value `1` with probability `q ∈ [0, 1]` and value `0` with probability `1 - q`. Then for
every `θ > 0`,
`(P {ω | θ < |(∑ i, X i ω) - m * q|}).toReal ≤ 2 * exp (-θ² / (2 * m * q * (1 - q) + 2 * θ / 3))`.
-/
theorem iIndepFun_bernoulli_abs_sum_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : ∀ i, P {ω | X i ω = 1} = ENNReal.ofReal q)
    (h0 : ∀ i, P {ω | X i ω = 0} = ENNReal.ofReal (1 - q)) (hθ : 0 < θ) :
    (P {ω | θ < |(∑ i : Fin m, X i ω) - m * q|}).toReal ≤
      2 * exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) := by
  classical
  -- Step 1: Each X_i takes values in {0, 1} P-almost everywhere.
  have hsupp_one : ∀ i : Fin m, P {ω | X i ω ≠ 1 ∧ X i ω ≠ 0} = 0 := by
    intro i
    have hm1 : MeasurableSet {ω | X i ω = 1} := (hmeas i) (measurableSet_singleton 1)
    have hm0 : MeasurableSet {ω | X i ω = 0} := (hmeas i) (measurableSet_singleton 0)
    have hdisj : Disjoint {ω | X i ω = 1} {ω | X i ω = 0} :=
      Set.disjoint_left.mpr fun ω ha hb ↦ by
        change X i ω = 1 at ha; change X i ω = 0 at hb; linarith
    have hunion : P ({ω | X i ω = 1} ∪ {ω | X i ω = 0}) = 1 := by
      rw [measure_union hdisj hm0, h1 i, h0 i, ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)]
      simp
    have hcompl : {ω | X i ω ≠ 1 ∧ X i ω ≠ 0} = ({ω | X i ω = 1} ∪ {ω | X i ω = 0})ᶜ := by
      ext ω; simp
    rw [hcompl, measure_compl (hm1.union hm0) (measure_ne_top P _), measure_univ, hunion, tsub_self]
  have hbad_zero : P (⋃ i : Fin m, {ω | X i ω ≠ 1 ∧ X i ω ≠ 0}) = 0 :=
    measure_iUnion_null hsupp_one
  -- Step 2: Compute the exact probability of each Boolean atom `x : Fin m → Bool`.
  let atom : (Fin m → Bool) → Set Ω :=
    fun x ↦ ⋂ i : Fin m, {ω | X i ω = if x i then (1 : ℝ) else 0}
  have hatom_meas : ∀ x : Fin m → Bool,
      P (atom x) = ENNReal.ofReal (bernoulliWeight q x) := by
    intro x
    have hset : atom x = ⋂ i ∈ (univ : Finset (Fin m)),
        X i ⁻¹' {if x i then (1 : ℝ) else 0} := by
      ext ω; simp [atom]
    rw [hset, hindep.meas_biInter (fun i _ ↦
      ⟨{if x i then (1 : ℝ) else 0}, measurableSet_singleton _, rfl⟩)]
    have hfac : ∀ i : Fin m, P (X i ⁻¹' {if x i then (1 : ℝ) else 0}) =
        ENNReal.ofReal (if x i then q else 1 - q) := by
      intro i
      cases x i
      · exact h0 i
      · exact h1 i
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · intro i _
      split_ifs
      · exact hq0
      · exact sub_nonneg.mpr hq1
  -- Step 3: Cover the tail event by the bad null set together with the tail Boolean atoms.
  let tail : Finset (Fin m → Bool) :=
    univ.filter (fun x ↦ θ < |(boolWeight x : ℝ) - m * q|)
  have hcover : {ω | θ < |(∑ i : Fin m, X i ω) - m * q|} ⊆
      (⋃ i : Fin m, {ω | X i ω ≠ 1 ∧ X i ω ≠ 0}) ∪ ⋃ x ∈ tail, atom x := by
    intro ω hω
    by_cases hbad : ω ∈ ⋃ i : Fin m, {ω | X i ω ≠ 1 ∧ X i ω ≠ 0}
    · exact Or.inl hbad
    · right
      have hbad' : ∀ i : Fin m, X i ω = 1 ∨ X i ω = 0 := fun i ↦ by
        by_contra hni
        push Not at hni
        exact hbad (Set.mem_iUnion.mpr ⟨i, hni⟩)
      let x : Fin m → Bool := fun i ↦ decide (X i ω = 1)
      have hx_atom : ω ∈ atom x := Set.mem_iInter.mpr fun i ↦ by
        change X i ω = if x i then (1 : ℝ) else 0
        rcases hbad' i with hi1 | hi0
        · simp [x, hi1]
        · simp [x, hi0]
      have hsum_eq : ∑ i : Fin m, X i ω = (boolWeight x : ℝ) := by
        have hpt : ∀ i : Fin m, X i ω = if x i then (1 : ℝ) else 0 := by
          simpa [atom] using hx_atom
        simp_rw [hpt]
        simp [boolWeight]
      have hx_tail : x ∈ tail := by
        simp only [tail, mem_filter, mem_univ, true_and]
        rw [← hsum_eq]
        exact hω
      exact Set.mem_biUnion hx_tail hx_atom
  have hle_enn : P {ω | θ < |(∑ i : Fin m, X i ω) - m * q|} ≤
      ENNReal.ofReal (∑ x ∈ tail, bernoulliWeight q x) := by
    calc P {ω | θ < |(∑ i : Fin m, X i ω) - m * q|}
        ≤ P ((⋃ i : Fin m, {ω | X i ω ≠ 1 ∧ X i ω ≠ 0}) ∪ ⋃ x ∈ tail, atom x) :=
          measure_mono hcover
      _ ≤ P (⋃ i : Fin m, {ω | X i ω ≠ 1 ∧ X i ω ≠ 0}) + P (⋃ x ∈ tail, atom x) :=
          measure_union_le _ _
      _ = P (⋃ x ∈ tail, atom x) := by rw [hbad_zero, zero_add]
      _ ≤ ∑ x ∈ tail, P (atom x) := measure_biUnion_finset_le tail atom
      _ = ∑ x ∈ tail, ENNReal.ofReal (bernoulliWeight q x) :=
          sum_congr rfl fun x _ ↦ hatom_meas x
      _ = ENNReal.ofReal (∑ x ∈ tail, bernoulliWeight q x) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro x _
          refine prod_nonneg fun i _ ↦ ?_
          split_ifs
          · exact hq0
          · exact sub_nonneg.mpr hq1
  have hsum_nn : 0 ≤ ∑ x ∈ tail, bernoulliWeight q x :=
    sum_nonneg fun x _ ↦ prod_nonneg fun i _ ↦ by
      split_ifs
      · exact hq0
      · exact sub_nonneg.mpr hq1
  calc (P {ω | θ < |(∑ i : Fin m, X i ω) - m * q|}).toReal
      ≤ (ENNReal.ofReal (∑ x ∈ tail, bernoulliWeight q x)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    _ = ∑ x ∈ tail, bernoulliWeight q x := ENNReal.toReal_ofReal hsum_nn
    _ = bernoulliAverage q
          (fun x : Fin m → Bool ↦
            if θ < |(boolWeight x : ℝ) - Fintype.card (Fin m) * q| then 1 else 0) := by
        simp [bernoulliAverage, tail, mul_ite, ← sum_filter]
    _ ≤ 2 * exp (-θ ^ 2 / (2 * m * q * (1 - q) + 2 * θ / 3)) := by
        refine (bernoulliAverage_abs_weight_sub_gt_le (ι := Fin m) hq0 hq1 hθ).trans (le_of_eq ?_)
        rw [Fintype.card_fin]

-- Non-vacuity sanity check on a non-degenerate binomial tail (m = 100, q = 1/4, θ = 15).
private example :
    ∑ k ∈ (range 101).filter (fun k : ℕ ↦ (15 : ℝ) < |(k : ℝ) - 100 * (1 / 4 : ℝ)|),
      ((100 : ℕ).choose k : ℝ) * (1 / 4 : ℝ) ^ k * (1 - 1 / 4 : ℝ) ^ (100 - k) ≤
      2 * exp (-(15 : ℝ) ^ 2 / (2 * 100 * (1 / 4) * (1 - 1 / 4) + 2 * 15 / 3)) :=
  sum_choose_bernstein_abs 100 (by norm_num) (by norm_num) (by norm_num)

end Probability

end PaperLib
