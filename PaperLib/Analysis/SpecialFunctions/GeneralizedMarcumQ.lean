module

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Marcum Q-Function, Kummer and Humbert Series, and Gamma-Weighted Integrals

This module develops the real-analytic theory of the generalized Marcum Q-function `Q_M(a, b)`
of integer order `M : ℕ`, its modified Bessel series connection, Kummer's confluent
hypergeometric function `₁F₁(a; b; x)` and Humbert's bivariate confluent hypergeometric series
`Φ₁(a; b; c; x, y)`, and the closed-form Gamma-weighted integral of `1 - Q_M(α, β √r)`.

## Main declarations

* `Real.besselI_nonneg`: nonnegativity of `Real.besselI ν x` for `-1 < ν` and `0 ≤ x`.
* `Real.marcumQ`, `Real.marcumQ_def`, `Real.summable_marcumQ`, `Real.marcumQ_nonneg`,
  `Real.marcumQ_le_one`, `Real.marcumQ_zero_left`, `Real.marcumQ_zero_right`,
  `Real.one_sub_marcumQ_eq_tsum`, `Real.one_sub_marcumQ_eq_besselI_tsum`: definition, bounds,
  boundary values, complementary series, and modified Bessel series identity for the generalized
  Marcum Q-function.
* `Real.kummer1F1`, `Real.kummer1F1_def`, `Real.kummer1F1_zero_right`, `Real.kummer1F1_zero_left`,
  `Real.kummer1F1_self`, `Real.summable_kummer1F1`: Kummer's confluent hypergeometric function
  `₁F₁(a; b; x)` on `ℝ`.
* `Real.humbertPhi1`, `Real.humbertPhi1_def`, `Real.humbertPhi1_zero_zero`,
  `Real.humbertPhi1_zero_left`, `Real.humbertPhi1_one_one_eq_tsum_pow`,
  `Real.humbertPhi1_one_one_eq_tsum`: Humbert's bivariate confluent hypergeometric function
  `Φ₁(a; b; c; x, y)` and its diagonal summation identity at `b = c = 1`.
* `Real.integral_one_sub_marcumQ_mul_gammaPDFReal_eq_tsum`,
  `Real.integral_one_sub_marcumQ_mul_gammaPDFReal`, `Real.integral_marcumQ_mul_gammaPDFReal`,
  `Real.integral_one_sub_marcumQ_mul_gammaPDFReal_one_one_witness`: series expansion, closed-form
  Sofotasios–Muhaidat–Karagiannidis–Sharif formula in terms of `Φ₁` and `₁F₁`, complementary
  identity, and exact unit-parameter evaluation of the Gamma-weighted Marcum Q integral.

## References

* Ibrahim Al-Nahhal, Ertugrul Basar, Octavia A. Dobre, Salama Ikki, *Optimum Low-Complexity
  Decoder for Spatial Modulation*, arXiv:1905.09401 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal Nat Topology

namespace Real

/-! ### 1. Nonnegativity of the Modified Bessel Function of the First Kind -/

/-- For order `ν > -1` and argument `x ≥ 0`, the modified Bessel function `Real.besselI ν x` is
nonnegative. -/
theorem besselI_nonneg {ν x : ℝ} (hν : -1 < ν) (hx : 0 ≤ x) : 0 ≤ besselI ν x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [besselI_zero]
    split_ifs <;> norm_num
  · exact (besselI_pos hν hx_pos).le

/-! ### 2. Generalized Marcum Q-Function and Modified Bessel Series -/

private lemma expSeries_div_hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private def poissonWeight (u : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-u) * (u ^ k / (k.factorial : ℝ))

private lemma poissonWeight_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 0 ≤ poissonWeight u k := by
  unfold poissonWeight
  positivity

private lemma hasSum_poissonWeight (u : ℝ) : HasSum (poissonWeight u) 1 := by
  have h := (expSeries_div_hasSum_real_exp u).mul_left (Real.exp (-u))
  have hexp : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hexp] at h
  exact h

private lemma summable_poissonWeight (u : ℝ) : Summable (poissonWeight u) :=
  (hasSum_poissonWeight u).summable

private lemma tsum_poissonWeight (u : ℝ) : ∑' k : ℕ, poissonWeight u k = 1 :=
  (hasSum_poissonWeight u).tsum_eq

private def poissonTruncSum (N : ℕ) (v : ℝ) : ℝ :=
  Real.exp (-v) * ∑ m ∈ Finset.range N, v ^ m / (m.factorial : ℝ)

private lemma poissonTruncSum_nonneg (N : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ poissonTruncSum N v := by
  unfold poissonTruncSum
  positivity

private lemma poissonTruncSum_le_one (N : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    poissonTruncSum N v ≤ 1 := by
  unfold poissonTruncSum
  calc
    Real.exp (-v) * ∑ m ∈ Finset.range N, v ^ m / (m.factorial : ℝ)
        ≤ Real.exp (-v) * Real.exp v := by
          gcongr
          exact Real.sum_le_exp_of_nonneg hv N
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma one_sub_poissonTruncSum_eq_tsum (N : ℕ) (v : ℝ) :
    1 - poissonTruncSum N v =
      Real.exp (-v) * ∑' j : ℕ, v ^ (N + j) / ((N + j).factorial : ℝ) := by
  have hsum : Summable (fun m : ℕ ↦ v ^ m / (m.factorial : ℝ)) :=
    (expSeries_div_hasSum_real_exp v).summable
  have hexp : (∑ m ∈ Finset.range N, v ^ m / (m.factorial : ℝ)) +
      ∑' j : ℕ, v ^ (j + N) / ((j + N).factorial : ℝ) = Real.exp v := by
    rw [hsum.sum_add_tsum_nat_add N, (expSeries_div_hasSum_real_exp v).tsum_eq]
  have hcomm : (∑' j : ℕ, v ^ (j + N) / ((j + N).factorial : ℝ)) =
      ∑' j : ℕ, v ^ (N + j) / ((N + j).factorial : ℝ) := by
    refine tsum_congr fun j ↦ ?_
    rw [Nat.add_comm j N]
  unfold poissonTruncSum
  calc
    1 - Real.exp (-v) * ∑ m ∈ Finset.range N, v ^ m / (m.factorial : ℝ)
        = Real.exp (-v) * Real.exp v -
            Real.exp (-v) * ∑ m ∈ Finset.range N, v ^ m / (m.factorial : ℝ) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ = Real.exp (-v) * (Real.exp v - ∑ m ∈ Finset.range N, v ^ m / (m.factorial : ℝ)) := by
          ring
    _ = Real.exp (-v) * ∑' j : ℕ, v ^ (N + j) / ((N + j).factorial : ℝ) := by
          rw [← hexp, add_sub_cancel_left, hcomm]

private lemma besselI_series_term_eq (M : ℕ) {a b : ℝ} (ha : a ≠ 0) (k m : ℕ) :
    (b / a) ^ (M + m) * ((a * b / 2) ^ (2 * k + (M + m)) /
      ((k.factorial : ℝ) * ((k + (M + m)).factorial : ℝ))) =
      ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
        ((b ^ 2 / 2) ^ (M + k + m) / ((M + k + m).factorial : ℝ)) := by
  have h1 : (b / a) * (a * b / 2) = b ^ 2 / 2 := by
    field_simp
  have h2 : (a * b / 2) ^ 2 = (a ^ 2 / 2) * (b ^ 2 / 2) := by ring
  have hpow : (b / a) ^ (M + m) * (a * b / 2) ^ (2 * k + (M + m)) =
      (a ^ 2 / 2) ^ k * (b ^ 2 / 2) ^ (M + k + m) := by
    calc
      (b / a) ^ (M + m) * (a * b / 2) ^ (2 * k + (M + m))
          = (b / a) ^ (M + m) * ((a * b / 2) ^ (2 * k) * (a * b / 2) ^ (M + m)) := by
            rw [pow_add (a * b / 2) (2 * k) (M + m)]
      _ = ((b / a) * (a * b / 2)) ^ (M + m) * ((a * b / 2) ^ 2) ^ k := by
            rw [mul_pow, pow_mul]
            ring
      _ = (b ^ 2 / 2) ^ (M + m) * ((a ^ 2 / 2) * (b ^ 2 / 2)) ^ k := by rw [h1, h2]
      _ = (a ^ 2 / 2) ^ k * ((b ^ 2 / 2) ^ (M + m) * (b ^ 2 / 2) ^ k) := by
            rw [mul_pow]
            ring
      _ = (a ^ 2 / 2) ^ k * (b ^ 2 / 2) ^ (M + k + m) := by
            rw [← pow_add]
            congr 2
            omega
  have hfac : ((k + (M + m)).factorial : ℝ) = ((M + k + m).factorial : ℝ) := by
    congr 2
    omega
  calc
    (b / a) ^ (M + m) * ((a * b / 2) ^ (2 * k + (M + m)) /
        ((k.factorial : ℝ) * ((k + (M + m)).factorial : ℝ)))
        = ((b / a) ^ (M + m) * (a * b / 2) ^ (2 * k + (M + m))) /
            ((k.factorial : ℝ) * ((k + (M + m)).factorial : ℝ)) := by ring
    _ = ((a ^ 2 / 2) ^ k * (b ^ 2 / 2) ^ (M + k + m)) /
          ((k.factorial : ℝ) * ((M + k + m).factorial : ℝ)) := by rw [hpow, hfac]
    _ = ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
          ((b ^ 2 / 2) ^ (M + k + m) / ((M + k + m).factorial : ℝ)) := by ring

/-- The generalized Marcum Q-function `Q_M(a, b)` of integer order `M : ℕ` with real parameters
`a, b : ℝ`, defined via its Poisson-weighted regularized incomplete gamma series. -/
def marcumQ (M : ℕ) (a b : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
    (Real.exp (-(b ^ 2 / 2)) * ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ))

/-- Definitional expansion of `Real.marcumQ`. -/
theorem marcumQ_def (M : ℕ) (a b : ℝ) :
    marcumQ M a b =
      ∑' k : ℕ, Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
        (Real.exp (-(b ^ 2 / 2)) *
          ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ)) := by
  rfl

/-- Summability of the defining series for `Real.marcumQ M a b`. -/
theorem summable_marcumQ (M : ℕ) (a b : ℝ) :
    Summable (fun k : ℕ ↦ Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
      (Real.exp (-(b ^ 2 / 2)) *
        ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ))) := by
  have hu : 0 ≤ a ^ 2 / 2 := by positivity
  have hv : 0 ≤ b ^ 2 / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (summable_poissonWeight (a ^ 2 / 2))
  · exact mul_nonneg (poissonWeight_nonneg hu k) (poissonTruncSum_nonneg (M + k) hv)
  · exact mul_le_of_le_one_right (poissonWeight_nonneg hu k) (poissonTruncSum_le_one (M + k) hv)

/-- Nonnegativity `0 ≤ Real.marcumQ M a b` for all `M : ℕ` and `a, b : ℝ`. -/
theorem marcumQ_nonneg (M : ℕ) (a b : ℝ) : 0 ≤ marcumQ M a b := by
  have hu : 0 ≤ a ^ 2 / 2 := by positivity
  have hv : 0 ≤ b ^ 2 / 2 := by positivity
  rw [marcumQ_def]
  exact tsum_nonneg fun k ↦
    mul_nonneg (poissonWeight_nonneg hu k) (poissonTruncSum_nonneg (M + k) hv)

/-- Upper bound `Real.marcumQ M a b ≤ 1` for all `M : ℕ` and `a, b : ℝ`. -/
theorem marcumQ_le_one (M : ℕ) (a b : ℝ) : marcumQ M a b ≤ 1 := by
  have hu : 0 ≤ a ^ 2 / 2 := by positivity
  have hv : 0 ≤ b ^ 2 / 2 := by positivity
  rw [marcumQ_def, ← tsum_poissonWeight (a ^ 2 / 2)]
  exact (summable_marcumQ M a b).tsum_le_tsum
    (fun k ↦ mul_le_of_le_one_right (poissonWeight_nonneg hu k)
      (poissonTruncSum_le_one (M + k) hv))
    (summable_poissonWeight (a ^ 2 / 2))

/-- Boundary evaluation at `a = 0`: `Q_M(0, b)` reduces to the regularized upper incomplete gamma
polynomial `e^{-b^2 / 2} ∑_{m < M} (b^2 / 2)^m / m!`. -/
@[simp, grind =]
theorem marcumQ_zero_left (M : ℕ) (b : ℝ) :
    marcumQ M 0 b =
      Real.exp (-(b ^ 2 / 2)) * ∑ m ∈ Finset.range M, (b ^ 2 / 2) ^ m / (m.factorial : ℝ) := by
  rw [marcumQ_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

/-- Boundary evaluation at `b = 0`: `Q_M(a, 0) = 1` for every positive order `0 < M`. -/
@[simp, grind =]
theorem marcumQ_zero_right {M : ℕ} (hM : 0 < M) (a : ℝ) : marcumQ M a 0 = 1 := by
  rw [marcumQ_def]
  have hterm : (fun k : ℕ ↦ Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
      (Real.exp (-((0 : ℝ) ^ 2 / 2)) *
        ∑ m ∈ Finset.range (M + k), ((0 : ℝ) ^ 2 / 2) ^ m / (m.factorial : ℝ))) =
      poissonWeight (a ^ 2 / 2) := by
    ext k
    have hsum : ∑ m ∈ Finset.range (M + k), (0 : ℝ) ^ m / (m.factorial : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm
        simp [hm]
      · intro h0
        exfalso
        exact h0 (Finset.mem_range.mpr (by omega))
    simp [poissonWeight, hsum]
  rw [hterm, tsum_poissonWeight]

/-- Complementary Poisson series representation of `1 - Real.marcumQ M a b`. -/
theorem one_sub_marcumQ_eq_tsum (M : ℕ) (a b : ℝ) :
    1 - marcumQ M a b =
      ∑' k : ℕ, Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
        (1 - Real.exp (-(b ^ 2 / 2)) *
          ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ)) := by
  have hsub : (∑' k : ℕ, poissonWeight (a ^ 2 / 2) k) - marcumQ M a b =
      ∑' k : ℕ, Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
        (1 - Real.exp (-(b ^ 2 / 2)) *
          ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ)) := by
    rw [marcumQ_def, ← (summable_poissonWeight (a ^ 2 / 2)).tsum_sub (summable_marcumQ M a b)]
    refine tsum_congr fun k ↦ ?_
    dsimp [poissonWeight]
    ring
  rwa [tsum_poissonWeight (a ^ 2 / 2)] at hsub

private def marcumQSeriesTerm (M : ℕ) (a b : ℝ) (k m : ℕ) : ℝ :=
  ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
    ((b ^ 2 / 2) ^ (M + k + m) / ((M + k + m).factorial : ℝ))

private lemma marcumQSeriesTerm_nonneg (M : ℕ) (a b : ℝ) (k m : ℕ) :
    0 ≤ marcumQSeriesTerm M a b k m := by
  unfold marcumQSeriesTerm
  positivity

private lemma summable_marcumQSeriesTerm_row (M : ℕ) (a b : ℝ) (k : ℕ) :
    Summable (marcumQSeriesTerm M a b k) := by
  have hshift : Summable (fun j : ℕ ↦
      (b ^ 2 / 2) ^ (j + (M + k)) / ((j + (M + k)).factorial : ℝ)) :=
    (summable_nat_add_iff (M + k)).mpr (expSeries_div_hasSum_real_exp (b ^ 2 / 2)).summable
  refine (hshift.mul_left ((a ^ 2 / 2) ^ k / (k.factorial : ℝ))).congr fun m ↦ ?_
  unfold marcumQSeriesTerm
  rw [Nat.add_comm m (M + k)]

private lemma marcumQ_sub_term_eq (M : ℕ) (a b : ℝ) (k : ℕ) :
    poissonWeight (a ^ 2 / 2) k -
      Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
        (Real.exp (-(b ^ 2 / 2)) *
          ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ)) =
      Real.exp (-((a ^ 2 + b ^ 2) / 2)) * ∑' m : ℕ, marcumQSeriesTerm M a b k m := by
  have h1 := one_sub_poissonTruncSum_eq_tsum (M + k) (b ^ 2 / 2)
  have hdiff : poissonWeight (a ^ 2 / 2) k -
      Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
        (Real.exp (-(b ^ 2 / 2)) *
          ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ)) =
      poissonWeight (a ^ 2 / 2) k * (1 - poissonTruncSum (M + k) (b ^ 2 / 2)) := by
    unfold poissonWeight poissonTruncSum
    ring
  rw [hdiff, h1]
  unfold poissonWeight marcumQSeriesTerm
  have hexp : Real.exp (-(a ^ 2 / 2)) * Real.exp (-(b ^ 2 / 2)) =
      Real.exp (-((a ^ 2 + b ^ 2) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hexp, mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc, mul_comm ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)), mul_assoc]
  have hshift : Summable (fun j : ℕ ↦
      (b ^ 2 / 2) ^ (M + k + j) / ((M + k + j).factorial : ℝ)) := by
    refine ((summable_nat_add_iff (M + k)).mpr
      (expSeries_div_hasSum_real_exp (b ^ 2 / 2)).summable).congr fun j ↦ ?_
    rw [Nat.add_comm j (M + k)]
  rw [hshift.tsum_mul_left ((a ^ 2 / 2) ^ k / (k.factorial : ℝ))]

private lemma besselI_mul_series_eq (M : ℕ) {a b : ℝ} (ha : a ≠ 0) (m : ℕ) :
    (∑' k : ℕ, marcumQSeriesTerm M a b k m) =
      (b / a) ^ (M + m) * besselI (M + m) (a * b) := by
  have hbessel := hasSum_besselI_natCast (M + m) (a * b)
  have hcast : ((M + m : ℕ) : ℝ) = (M : ℝ) + (m : ℝ) := by push_cast; ring
  rw [← hcast, ← hbessel.tsum_eq, ← hbessel.summable.tsum_mul_left ((b / a) ^ (M + m))]
  exact tsum_congr fun k ↦ (besselI_series_term_eq M ha k m).symm

private lemma summable_marcumQSeriesTerm_outer (M : ℕ) (a b : ℝ) :
    Summable (fun k : ℕ ↦ ∑' m : ℕ, marcumQSeriesTerm M a b k m) := by
  have hsub : Summable (fun k : ℕ ↦
      poissonWeight (a ^ 2 / 2) k -
        Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
          (Real.exp (-(b ^ 2 / 2)) *
            ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ))) :=
    (summable_poissonWeight (a ^ 2 / 2)).sub (summable_marcumQ M a b)
  have hscaled := hsub.mul_left (Real.exp ((a ^ 2 + b ^ 2) / 2))
  refine hscaled.congr fun k ↦ ?_
  rw [marcumQ_sub_term_eq M a b k, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]

private lemma summable_marcumQSeriesTerm_prod (M : ℕ) (a b : ℝ) :
    Summable (fun km : ℕ × ℕ ↦ marcumQSeriesTerm M a b km.1 km.2) :=
  (summable_prod_of_nonneg fun km : ℕ × ℕ ↦ marcumQSeriesTerm_nonneg M a b km.1 km.2).mpr
    ⟨summable_marcumQSeriesTerm_row M a b, summable_marcumQSeriesTerm_outer M a b⟩

private lemma tsum_comm_of_summable_prod {f : ℕ → ℕ → ℝ}
    (hf : Summable (fun km : ℕ × ℕ ↦ f km.1 km.2))
    (hrow : ∀ k : ℕ, Summable (fun m : ℕ ↦ f k m))
    (hcol : ∀ m : ℕ, Summable (fun k : ℕ ↦ f k m)) :
    (∑' k : ℕ, ∑' m : ℕ, f k m) = ∑' m : ℕ, ∑' k : ℕ, f k m := by
  have h1 : (∑' km : ℕ × ℕ, f km.1 km.2) = ∑' k : ℕ, ∑' m : ℕ, f k m := hf.tsum_prod' hrow
  have h2 : (∑' km : ℕ × ℕ, f km.swap.1 km.swap.2) = ∑' m : ℕ, ∑' k : ℕ, f k m :=
    hf.prod_symm.tsum_prod' hcol
  have h3 : (∑' km : ℕ × ℕ, f km.swap.1 km.swap.2) = ∑' km : ℕ × ℕ, f km.1 km.2 :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun km : ℕ × ℕ ↦ f km.1 km.2)
  exact h1.symm.trans (h3.symm.trans h2)

private lemma tsum_marcumQSeriesTerm_comm (M : ℕ) (a b : ℝ) :
    (∑' k : ℕ, ∑' m : ℕ, marcumQSeriesTerm M a b k m) =
      ∑' m : ℕ, ∑' k : ℕ, marcumQSeriesTerm M a b k m := by
  have hprod : Summable (fun km : ℕ × ℕ ↦ marcumQSeriesTerm M a b km.1 km.2) :=
    summable_marcumQSeriesTerm_prod M a b
  have hrow : ∀ k : ℕ, Summable (fun m : ℕ ↦ marcumQSeriesTerm M a b k m) :=
    summable_marcumQSeriesTerm_row M a b
  have hcol : ∀ m : ℕ, Summable (fun k : ℕ ↦ marcumQSeriesTerm M a b k m) := by
    intro m
    have hcomp : Summable (fun k : ℕ ↦
        (fun km : ℕ × ℕ ↦ marcumQSeriesTerm M a b km.1 km.2) (k, m)) :=
      hprod.comp_injective fun k₁ k₂ h ↦ (Prod.mk.inj h).1
    exact hcomp
  exact tsum_comm_of_summable_prod hprod hrow hcol

private lemma one_sub_marcumQ_eq_tsum_series (M : ℕ) (a b : ℝ) :
    1 - marcumQ M a b =
      Real.exp (-((a ^ 2 + b ^ 2) / 2)) *
        ∑' k : ℕ, ∑' m : ℕ, marcumQSeriesTerm M a b k m := by
  have hcongr : (∑' k : ℕ,
      (poissonWeight (a ^ 2 / 2) k -
        Real.exp (-(a ^ 2 / 2)) * ((a ^ 2 / 2) ^ k / (k.factorial : ℝ)) *
          (Real.exp (-(b ^ 2 / 2)) *
            ∑ m ∈ Finset.range (M + k), (b ^ 2 / 2) ^ m / (m.factorial : ℝ)))) =
      ∑' k : ℕ,
        Real.exp (-((a ^ 2 + b ^ 2) / 2)) * ∑' m : ℕ, marcumQSeriesTerm M a b k m :=
    tsum_congr fun k ↦ marcumQ_sub_term_eq M a b k
  rw [← tsum_poissonWeight (a ^ 2 / 2), marcumQ_def,
    ← (summable_poissonWeight (a ^ 2 / 2)).tsum_sub (summable_marcumQ M a b), hcongr,
    (summable_marcumQSeriesTerm_outer M a b).tsum_mul_left (Real.exp (-((a ^ 2 + b ^ 2) / 2)))]

/-- **Proakis modified Bessel series representation** of `1 - Real.marcumQ M a b` for `1 ≤ M` and
`a, b > 0`:
`1 - Q_M(a, b) = e^{-(a^2 + b^2)/2} ∑_{m=0}^∞ (b / a)^{M + m} I_{M + m}(a b)`. -/
theorem one_sub_marcumQ_eq_besselI_tsum {M : ℕ} (hM : 1 ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - marcumQ M a b =
      Real.exp (-((a ^ 2 + b ^ 2) / 2)) *
        ∑' m : ℕ, (b / a) ^ (M + m) * besselI (M + m) (a * b) := by
  have _ := hM
  have _ := hb
  rw [one_sub_marcumQ_eq_tsum_series M a b, tsum_marcumQSeriesTerm_comm M a b]
  congr 1
  exact tsum_congr fun m ↦ besselI_mul_series_eq M ha.ne' m

/-! ### 3. Kummer's Confluent Hypergeometric Function and Humbert's Series -/

private lemma ascPochhammer_eval_one (n : ℕ) :
    (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_ne_zero {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval b ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (hb k)

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma abs_ascPochhammer_eval_le (a : ℝ) (n : ℕ) :
    |(ascPochhammer ℝ n).eval a| ≤ (ascPochhammer ℝ n).eval |a| := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
    have h1 : |a + (k : ℝ)| ≤ |a| + (k : ℝ) := by
      simpa [Nat.abs_cast] using abs_add_le a (k : ℝ)
    exact mul_le_mul ih h1 (abs_nonneg _) (ascPochhammer_eval_nonneg (abs_nonneg a) k)

private lemma ascPochhammer_add_eval (a : ℝ) (r k : ℕ) :
    (ascPochhammer ℝ (k + r)).eval a =
      (ascPochhammer ℝ r).eval a * (ascPochhammer ℝ k).eval (a + (r : ℝ)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have heq : m + 1 + r = (m + r) + 1 := by omega
    rw [heq, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma factorial_add_eq_mul_ascPochhammer (r k : ℕ) :
    ((k + r).factorial : ℝ) = (r.factorial : ℝ) * (ascPochhammer ℝ k).eval ((r : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have heq : m + 1 + r = (m + r) + 1 := by omega
    rw [heq, Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast
    rw [ih]
    ring

private lemma summable_ascPochhammer_div_factorial_mul_pow (a : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ ↦ ((ascPochhammer ℝ p).eval a / (p.factorial : ℝ)) * r ^ p) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun p hp ↦ ?_
    have hp0 : p ≠ 0 := by simpa using hp
    simp [hp0]
  · set q : ℝ := (1 + r) / 2 with hq_def
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have hqr : 0 < q - r := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (|a| / (q - r))
    have hbound : ∀ k : ℕ,
        ‖((ascPochhammer ℝ (k + N)).eval a / ((k + N).factorial : ℝ)) * r ^ (k + N)‖ ≤
          (((ascPochhammer ℝ N).eval |a| / (N.factorial : ℝ)) * r ^ N) * q ^ k := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.zero_add, pow_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_div,
          Nat.abs_cast, abs_pow, abs_of_pos hr_pos]
        gcongr
        exact abs_ascPochhammer_eval_le a N
      | succ m ih =>
        have heq : m + 1 + N = (m + N) + 1 := by omega
        have hstep : ‖((ascPochhammer ℝ (m + 1 + N)).eval a /
            ((m + 1 + N).factorial : ℝ)) * r ^ (m + 1 + N)‖ ≤
            ‖((ascPochhammer ℝ (m + N)).eval a / ((m + N).factorial : ℝ)) * r ^ (m + N)‖ * q := by
          rw [heq, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
          simp only [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, Nat.cast_mul,
            abs_pow, abs_of_pos hr_pos]
          have hterm_nonneg : 0 ≤ |(ascPochhammer ℝ (m + N)).eval a| / ((m + N).factorial : ℝ) *
              r ^ (m + N) := by positivity
          have hratio : |a + ((m + N : ℕ) : ℝ)| / (((m + N) + 1 : ℕ) : ℝ) * r ≤ q := by
            have hnum : |a + ((m + N : ℕ) : ℝ)| ≤ |a| + (m : ℝ) + (N : ℝ) := by
              calc
                |a + ((m + N : ℕ) : ℝ)| ≤ |a| + |((m + N : ℕ) : ℝ)| := abs_add_le _ _
                _ = |a| + (m : ℝ) + (N : ℝ) := by
                  rw [Nat.abs_cast]
                  push_cast
                  ring
            have hden : (0 : ℝ) < (((m + N) + 1 : ℕ) : ℝ) := by positivity
            rw [div_mul_eq_mul_div, div_le_iff₀ hden]
            have haN : |a| < (N : ℝ) * (q - r) := (div_lt_iff₀ hqr).mp hN
            have hcast1 : ((m + N : ℕ) : ℝ) = (m : ℝ) + (N : ℝ) := by push_cast; ring
            have hcast2 : (((m + N) + 1 : ℕ) : ℝ) = (m : ℝ) + (N : ℝ) + 1 := by push_cast; ring
            rw [hcast1, hcast2]
            have h1 : |a + ((m : ℝ) + (N : ℝ))| * r ≤
                |a| * r + (m : ℝ) * r + (N : ℝ) * r := by
              calc
                |a + ((m : ℝ) + (N : ℝ))| * r ≤ (|a| + (m : ℝ) + (N : ℝ)) * r := by
                  gcongr
                  calc
                    |a + ((m : ℝ) + (N : ℝ))| ≤ |a| + |(m : ℝ) + (N : ℝ)| := abs_add_le _ _
                    _ ≤ |a| + (|(m : ℝ)| + |(N : ℝ)|) := by gcongr; exact abs_add_le _ _
                    _ = |a| + (m : ℝ) + (N : ℝ) := by simp [Nat.abs_cast]; ring
                _ = |a| * r + (m : ℝ) * r + (N : ℝ) * r := by ring
            have h2 : |a| * r ≤ |a| := by nlinarith [abs_nonneg a]
            have h3 : (m : ℝ) * r ≤ q * (m : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
            have h4 : (N : ℝ) * r + |a| ≤ q * (N : ℝ) := by nlinarith
            have h5 : |a| + (m : ℝ) * r + (N : ℝ) * r ≤ q * ((m : ℝ) + (N : ℝ) + 1) := by nlinarith
            linarith
          calc
            |(ascPochhammer ℝ (m + N)).eval a| * |a + ((m + N : ℕ) : ℝ)| /
                ((((m + N) + 1 : ℕ) : ℝ) * ((m + N).factorial : ℝ)) * (r ^ (m + N) * r)
                = (|(ascPochhammer ℝ (m + N)).eval a| / ((m + N).factorial : ℝ) * r ^ (m + N)) *
                    (|a + ((m + N : ℕ) : ℝ)| / (((m + N) + 1 : ℕ) : ℝ) * r) := by ring
            _ ≤ (|(ascPochhammer ℝ (m + N)).eval a| / ((m + N).factorial : ℝ) * r ^ (m + N)) * q :=
                  mul_le_mul_of_nonneg_left hratio hterm_nonneg
        calc
          ‖((ascPochhammer ℝ (m + 1 + N)).eval a /
              ((m + 1 + N).factorial : ℝ)) * r ^ (m + 1 + N)‖
              ≤ ‖((ascPochhammer ℝ (m + N)).eval a / ((m + N).factorial : ℝ)) * r ^ (m + N)‖ * q :=
                hstep
          _ ≤ (((ascPochhammer ℝ N).eval |a| / (N.factorial : ℝ)) * r ^ N) * q ^ m * q :=
                mul_le_mul_of_nonneg_right ih hq0.le
          _ = (((ascPochhammer ℝ N).eval |a| / (N.factorial : ℝ)) * r ^ N) * q ^ (m + 1) := by
                rw [pow_succ]; ring
    have hgeom : Summable (fun k : ℕ ↦
        (((ascPochhammer ℝ N).eval |a| / (N.factorial : ℝ)) * r ^ N) * q ^ k) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    rw [← summable_nat_add_iff N]
    exact Summable.of_norm_bounded hgeom hbound

/-- Kummer's confluent hypergeometric function `₁F₁(a; b; x)` on `ℝ`. -/
def kummer1F1 (a b x : ℝ) : ℝ :=
  ∑' n : ℕ, ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ))) * x ^ n

/-- Definitional expansion of `Real.kummer1F1`. -/
theorem kummer1F1_def (a b x : ℝ) :
    kummer1F1 a b x =
      ∑' n : ℕ, ((ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ))) * x ^ n := by
  rfl

/-- Origin value `Real.kummer1F1 a b 0 = 1`. -/
@[simp, grind =]
theorem kummer1F1_zero_right (a b : ℝ) : kummer1F1 a b 0 = 1 := by
  rw [kummer1F1_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Zero numerator parameter `Real.kummer1F1 0 b x = 1`. -/
@[simp, grind =]
theorem kummer1F1_zero_left (b x : ℝ) : kummer1F1 0 b x = 1 := by
  rw [kummer1F1_def, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [ascPochhammer_succ_left]

/-- Equal parameters `Real.kummer1F1 b b x = Real.exp x` whenever `b` is not a nonpositive
integer. -/
theorem kummer1F1_self {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    kummer1F1 b b x = Real.exp x := by
  rw [kummer1F1_def, ← (expSeries_div_hasSum_real_exp x).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hne : (ascPochhammer ℝ n).eval b ≠ 0 := ascPochhammer_eval_ne_zero hb n
  field_simp

/-- Summability of the power series defining `Real.kummer1F1 a b x` whenever `b` is not a
nonpositive integer. -/
theorem summable_kummer1F1 (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    Summable (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ))) * x ^ n) := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [hn0]
  · have hx_pos : 0 < |x| := abs_pos.mpr hx
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|b| + 2 * |x|)
    have hN₀_pos : 0 < |(ascPochhammer ℝ N₀).eval b| :=
      abs_pos.mpr (ascPochhammer_eval_ne_zero hb N₀)
    have hden_ge : ∀ k : ℕ,
        (2 * |x|) ^ k * |(ascPochhammer ℝ N₀).eval b| ≤ |(ascPochhammer ℝ (k + N₀)).eval b| := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have heq : m + 1 + N₀ = (m + N₀) + 1 := by omega
        rw [heq, ascPochhammer_succ_eval, abs_mul, pow_succ]
        have hstep : 2 * |x| ≤ |b + ((m + N₀ : ℕ) : ℝ)| := by
          have htri := abs_sub_abs_le_abs_sub ((m + N₀ : ℕ) : ℝ) (-b)
          rw [Nat.abs_cast, abs_neg, sub_neg_eq_add, add_comm ((m + N₀ : ℕ) : ℝ) b] at htri
          have hcast : (((m + N₀ : ℕ) : ℝ)) = (m : ℝ) + (N₀ : ℝ) := by push_cast; ring
          rw [hcast] at htri ⊢
          linarith
        calc
          (2 * |x|) ^ m * (2 * |x|) * |(ascPochhammer ℝ N₀).eval b|
              = ((2 * |x|) ^ m * |(ascPochhammer ℝ N₀).eval b|) * (2 * |x|) := by ring
          _ ≤ |(ascPochhammer ℝ (m + N₀)).eval b| * |b + ((m + N₀ : ℕ) : ℝ)| :=
                mul_le_mul ih hstep (by positivity) (abs_nonneg _)
    let C : ℝ := (2 * |x|) ^ N₀ / |(ascPochhammer ℝ N₀).eval b|
    have hdom_all : Summable (fun p : ℕ ↦
        C * (((ascPochhammer ℝ p).eval |a| / (p.factorial : ℝ)) * (1 / 2 : ℝ) ^ p)) :=
      (summable_ascPochhammer_div_factorial_mul_pow |a| (by positivity) (by norm_num)).mul_left C
    rw [← summable_nat_add_iff N₀] at hdom_all ⊢
    refine Summable.of_norm_bounded hdom_all fun k ↦ ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow]
    have hnum_le : |(ascPochhammer ℝ (k + N₀)).eval a| ≤ (ascPochhammer ℝ (k + N₀)).eval |a| :=
      abs_ascPochhammer_eval_le a (k + N₀)
    have hpow_x : |x| ^ (k + N₀) ≤ (2 * |x|) ^ (k + N₀) * (1 / 2 : ℝ) ^ (k + N₀) := by
      have : 2 * |x| * (1 / 2 : ℝ) = |x| := by ring
      rw [← mul_pow, this]
    have hden_low_pos : 0 < (2 * |x|) ^ k * |(ascPochhammer ℝ N₀).eval b| *
        ((k + N₀).factorial : ℝ) := by positivity
    have h1 : |(ascPochhammer ℝ (k + N₀)).eval a| /
        (|(ascPochhammer ℝ (k + N₀)).eval b| * ((k + N₀).factorial : ℝ)) * |x| ^ (k + N₀) ≤
        ((ascPochhammer ℝ (k + N₀)).eval |a| /
          ((2 * |x|) ^ k * |(ascPochhammer ℝ N₀).eval b| * ((k + N₀).factorial : ℝ))) *
          ((2 * |x|) ^ (k + N₀) * (1 / 2 : ℝ) ^ (k + N₀)) := by
      refine mul_le_mul ?_ hpow_x (by positivity)
        (div_nonneg (ascPochhammer_eval_nonneg (abs_nonneg a) (k + N₀)) hden_low_pos.le)
      exact div_le_div₀ (ascPochhammer_eval_nonneg (abs_nonneg a) (k + N₀)) hnum_le hden_low_pos
        (mul_le_mul_of_nonneg_right (hden_ge k) (by positivity))
    have hx_ne : 2 * |x| ≠ 0 := by positivity
    have hb_ne : |(ascPochhammer ℝ N₀).eval b| ≠ 0 := hN₀_pos.ne'
    refine h1.trans_eq ?_
    dsimp [C]
    rw [pow_add (2 * |x|) k N₀]
    field_simp

/-- Humbert's bivariate confluent hypergeometric function `Φ₁(a; b; c; x, y)` on `ℝ`. -/
def humbertPhi1 (a b c x y : ℝ) : ℝ :=
  ∑' m : ℕ, ∑' n : ℕ,
    ((ascPochhammer ℝ (m + n)).eval a * (ascPochhammer ℝ m).eval b /
      ((ascPochhammer ℝ (m + n)).eval c * (m.factorial : ℝ) * (n.factorial : ℝ))) *
    x ^ m * y ^ n

/-- Definitional expansion of `Real.humbertPhi1`. -/
theorem humbertPhi1_def (a b c x y : ℝ) :
    humbertPhi1 a b c x y =
      ∑' m : ℕ, ∑' n : ℕ,
        ((ascPochhammer ℝ (m + n)).eval a * (ascPochhammer ℝ m).eval b /
          ((ascPochhammer ℝ (m + n)).eval c * (m.factorial : ℝ) * (n.factorial : ℝ))) *
        x ^ m * y ^ n := by
  rfl

/-- Coordinate-axis specialization `Real.humbertPhi1 a b c 0 y = Real.kummer1F1 a c y`. -/
@[simp, grind =]
theorem humbertPhi1_zero_left (a b c y : ℝ) : humbertPhi1 a b c 0 y = kummer1F1 a c y := by
  rw [humbertPhi1_def, kummer1F1_def, tsum_eq_single 0]
  · simp
  · intro m hm
    simp only [zero_pow hm, mul_zero, zero_mul, tsum_zero]

/-- Origin value `Real.humbertPhi1 a b c 0 0 = 1`. -/
@[grind =]
theorem humbertPhi1_zero_zero (a b c : ℝ) : humbertPhi1 a b c 0 0 = 1 := by
  rw [humbertPhi1_zero_left, kummer1F1_zero_right]

private def antiDiagEquiv : (Σ p : ℕ, Finset.range (p + 1)) ≃ ℕ × ℕ where
  toFun s := (s.1 - s.2.val, s.2.val)
  invFun mn := ⟨mn.1 + mn.2, ⟨mn.2, Finset.mem_range.mpr (by omega)⟩⟩
  left_inv s := by
    rcases s with ⟨p, ⟨n, hn⟩⟩
    have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    ext <;> simp [hnp]
  right_inv mn := by
    rcases mn with ⟨m, n⟩
    ext <;> simp

private lemma antiDiagEquiv_apply (p : ℕ) (n : Finset.range (p + 1)) :
    antiDiagEquiv ⟨p, n⟩ = (p - n.val, n.val) := by
  rfl

/-- Diagonal homogeneous expansion of `Real.humbertPhi1 a 1 1 x y` for `0 ≤ x < 1` and `0 ≤ y`. -/
theorem humbertPhi1_one_one_eq_tsum_pow (a : ℝ) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) :
    humbertPhi1 a 1 1 x y =
      ∑' p : ℕ, ((ascPochhammer ℝ p).eval a / (p.factorial : ℝ)) *
        ∑ n ∈ Finset.range (p + 1), x ^ (p - n) * y ^ n / (n.factorial : ℝ) := by
  let g : ℕ × ℕ → ℝ := fun mn ↦
    ((ascPochhammer ℝ (mn.1 + mn.2)).eval a / ((mn.1 + mn.2).factorial : ℝ)) *
      (x ^ mn.1 * y ^ mn.2 / (mn.2.factorial : ℝ))
  have hterm : ∀ m n : ℕ,
      ((ascPochhammer ℝ (m + n)).eval a * (ascPochhammer ℝ m).eval 1 /
        ((ascPochhammer ℝ (m + n)).eval 1 * (m.factorial : ℝ) * (n.factorial : ℝ))) *
        x ^ m * y ^ n = g (m, n) := by
    intro m n
    dsimp [g]
    rw [ascPochhammer_eval_one m, ascPochhammer_eval_one (m + n)]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  set r : ℝ := (x + 1) / 2 with hr_def
  have hr0 : 0 < r := by linarith
  have hxr : x ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hfiber_bound : ∀ p : ℕ,
      ∑ n : Finset.range (p + 1), ‖g (antiDiagEquiv ⟨p, n⟩)‖ ≤
        Real.exp (y / r) * (((ascPochhammer ℝ p).eval |a| / (p.factorial : ℝ)) * r ^ p) := by
    intro p
    simp_rw [antiDiagEquiv_apply]
    rw [Finset.sum_coe_sort (Finset.range (p + 1)) (fun n : ℕ ↦ ‖g (p - n, n)‖)]
    have hinner :
        (∑ n ∈ Finset.range (p + 1), ‖g (p - n, n)‖) =
        (|(ascPochhammer ℝ p).eval a| / (p.factorial : ℝ)) *
          ∑ n ∈ Finset.range (p + 1), x ^ (p - n) * y ^ n / (n.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      dsimp [g]
      have hfac_nonneg : 0 ≤ x ^ (p - n) * y ^ n / (n.factorial : ℝ) := by positivity
      rw [Nat.sub_add_cancel hnp, abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg hfac_nonneg]
    have hsum_le : ∑ n ∈ Finset.range (p + 1), x ^ (p - n) * y ^ n / (n.factorial : ℝ) ≤
        r ^ p * Real.exp (y / r) := by
      calc
        ∑ n ∈ Finset.range (p + 1), x ^ (p - n) * y ^ n / (n.factorial : ℝ)
            ≤ ∑ n ∈ Finset.range (p + 1), r ^ p * ((y / r) ^ n / (n.factorial : ℝ)) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
              have hr_ne : r ≠ 0 := hr0.ne'
              have h1 : x ^ (p - n) ≤ r ^ (p - n) := pow_le_pow_left₀ hx0 hxr (p - n)
              have h2 : r ^ (p - n) * y ^ n = r ^ p * (y / r) ^ n := by
                have hsplit : r ^ p = r ^ (p - n) * r ^ n := by
                  rw [← pow_add, Nat.sub_add_cancel hnp]
                rw [hsplit, div_pow y r n]
                field_simp
              have h3 : x ^ (p - n) * y ^ n ≤ r ^ p * (y / r) ^ n := by
                calc
                  x ^ (p - n) * y ^ n ≤ r ^ (p - n) * y ^ n :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                  _ = r ^ p * (y / r) ^ n := h2
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg n.factorial)
        _ = r ^ p * ∑ n ∈ Finset.range (p + 1), (y / r) ^ n / (n.factorial : ℝ) := by
              rw [← Finset.mul_sum]
        _ ≤ r ^ p * Real.exp (y / r) := by
              gcongr
              exact Real.sum_le_exp_of_nonneg (by positivity) (p + 1)
    rw [hinner]
    calc
      (|(ascPochhammer ℝ p).eval a| / (p.factorial : ℝ)) *
          ∑ n ∈ Finset.range (p + 1), x ^ (p - n) * y ^ n / (n.factorial : ℝ)
          ≤ ((ascPochhammer ℝ p).eval |a| / (p.factorial : ℝ)) * (r ^ p * Real.exp (y / r)) := by
            refine mul_le_mul ?_ hsum_le
              (Finset.sum_nonneg fun n _ ↦ by positivity)
              (div_nonneg (ascPochhammer_eval_nonneg (abs_nonneg a) p) (Nat.cast_nonneg _))
            exact div_le_div_of_nonneg_right (abs_ascPochhammer_eval_le a p) (Nat.cast_nonneg _)
      _ = Real.exp (y / r) * (((ascPochhammer ℝ p).eval |a| / (p.factorial : ℝ)) * r ^ p) := by
            ring
  have hsigma_norm : Summable (fun s : (Σ p : ℕ, Finset.range (p + 1)) ↦
      ‖g (antiDiagEquiv s)‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun p ↦ (hasSum_fintype _).summable, ?_⟩
    have hdom : Summable (fun p : ℕ ↦
        Real.exp (y / r) * (((ascPochhammer ℝ p).eval |a| / (p.factorial : ℝ)) * r ^ p)) :=
      (summable_ascPochhammer_div_factorial_mul_pow |a| hr0.le hr1).mul_left _
    refine Summable.of_nonneg_of_le (fun p ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hdom
    rw [tsum_fintype]
    exact hfiber_bound p
  have hsigma : Summable (fun s : (Σ p : ℕ, Finset.range (p + 1)) ↦ g (antiDiagEquiv s)) :=
    hsigma_norm.of_norm
  have hg_sum : Summable g := (antiDiagEquiv.summable_iff).mp hsigma
  have hg_row : ∀ m : ℕ, Summable (fun n : ℕ ↦ g (m, n)) := fun m ↦
    hg_sum.comp_injective fun n₁ n₂ h ↦ (Prod.mk.inj h).2
  rw [humbertPhi1_def]
  have hcongr : (∑' m : ℕ, ∑' n : ℕ,
      ((ascPochhammer ℝ (m + n)).eval a * (ascPochhammer ℝ m).eval 1 /
        ((ascPochhammer ℝ (m + n)).eval 1 * (m.factorial : ℝ) * (n.factorial : ℝ))) *
        x ^ m * y ^ n) = ∑' m : ℕ, ∑' n : ℕ, g (m, n) :=
    tsum_congr fun m ↦ tsum_congr fun n ↦ hterm m n
  rw [hcongr, ← hg_sum.tsum_prod' hg_row, ← antiDiagEquiv.tsum_eq g,
    hsigma.tsum_sigma' fun p ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun p ↦ ?_
  rw [tsum_fintype]
  simp_rw [antiDiagEquiv_apply]
  rw [Finset.sum_coe_sort (Finset.range (p + 1)) (fun n : ℕ ↦ g (p - n, n)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  dsimp [g]
  rw [Nat.sub_add_cancel hnp]

/-- Diagonal ratio expansion of `Real.humbertPhi1 a 1 1 x y` for `0 < x < 1` and `0 ≤ y`:
`Φ₁(a; 1; 1; x, y) = ∑_{p=0}^∞ ((a)_p / p!) x^p ∑_{n=0}^p (y / x)^n / n!`. -/
theorem humbertPhi1_one_one_eq_tsum (a : ℝ) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy : 0 ≤ y) :
    humbertPhi1 a 1 1 x y =
      ∑' p : ℕ, ((ascPochhammer ℝ p).eval a / (p.factorial : ℝ)) * x ^ p *
        ∑ n ∈ Finset.range (p + 1), (y / x) ^ n / (n.factorial : ℝ) := by
  rw [humbertPhi1_one_one_eq_tsum_pow a hx0.le hx1 hy]
  refine tsum_congr fun p ↦ ?_
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnp : n ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hx_ne : x ≠ 0 := hx0.ne'
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_pow]
  field_simp
  calc
    x ^ (p - n) * y ^ n * x ^ n = y ^ n * (x ^ (p - n) * x ^ n) := by ring
    _ = y ^ n * x ^ p := by rw [← pow_add, Nat.sub_add_cancel hnp]

/-! ### 4. Gamma-Weighted Marcum Q Integral -/

private lemma integrableOn_gammaPDFReal (N : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (gammaPDFReal N r) (Set.Ioi 0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact integrableOn_zero.congr_fun (fun _ _ ↦ by simp [gammaPDFReal]) measurableSet_Ioi
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlint : ∫⁻ t, ENNReal.ofReal (gammaPDFReal N r t) < ⊤ := by
      have h1 := lintegral_gammaPDF_eq_one hN_pos hr
      dsimp [gammaPDF] at h1
      rw [h1]
      exact ENNReal.one_lt_top
    have hint : Integrable (gammaPDFReal N r) :=
      ⟨(stronglyMeasurable_gammaPDFReal N r).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦ gammaPDFReal_nonneg hN_pos hr t)).mpr
          hlint⟩
    exact hint.integrableOn

private lemma integral_Ioi_gammaPDFReal {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    ∫ t in Set.Ioi (0 : ℝ), gammaPDFReal N r t = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : Set.EqOn (gammaPDFReal N r)
      (fun t ↦ (r ^ (N : ℝ) / Real.Gamma N) * (t ^ ((N : ℝ) - 1) * Real.exp (-(r * t))))
      (Set.Ioi 0) := by
    intro t ht
    simp only [gammaPDFReal, ite_eq_left ht.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi hN_pos hr]
  have hgam : Real.Gamma N ≠ 0 := (Real.Gamma_pos_of_pos hN_pos).ne'
  have hrpow : r ^ (N : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr N).ne'
  rw [one_div, Real.inv_rpow hr.le]
  field_simp

private lemma integrableOn_pow_mul_exp_neg_mul (m : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-(r * t))) (Set.Ioi 0) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpdf := integrableOn_gammaPDFReal (m + 1) hr
  have hscale : IntegrableOn
      (fun t : ℝ ↦ (Real.Gamma ((m + 1 : ℕ) : ℝ) / r ^ ((m + 1 : ℕ) : ℝ)) *
        gammaPDFReal ((m + 1 : ℕ) : ℝ) r t) (Set.Ioi 0) :=
    hpdf.const_mul (Real.Gamma ((m + 1 : ℕ) : ℝ) / r ^ ((m + 1 : ℕ) : ℝ))
  refine hscale.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [gammaPDFReal, ite_eq_left ht.le]
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hpow : t ^ (((m + 1 : ℕ) : ℝ) - 1) = t ^ m := by rw [hsub, Real.rpow_natCast]
  have hgam : Real.Gamma ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  have hrpow : r ^ ((m + 1 : ℕ) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [hpow]
  field_simp

private lemma integral_Ioi_pow_mul_exp_neg_mul (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(r * t)) =
      (m.factorial : ℝ) * (1 / r) ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h := integral_rpow_mul_exp_neg_mul_Ioi hm_pos hr
  have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  have hgam : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial m
  have heq : Set.EqOn (fun t : ℝ ↦ t ^ (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-(r * t)))
      (fun t : ℝ ↦ t ^ m * Real.exp (-(r * t))) (Set.Ioi 0) := by
    intro t _
    dsimp only
    have hpow : t ^ (((m + 1 : ℕ) : ℝ) - 1) = t ^ m := by rw [hsub, Real.rpow_natCast]
    rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi heq] at h
  rw [h, hgam, Real.rpow_natCast, mul_comm]

private lemma ascPochhammer_nat_div_factorial {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    (ascPochhammer ℝ m).eval (N : ℝ) / (m.factorial : ℝ) =
      (((N + m - 1).factorial : ℝ) / (((N - 1).factorial : ℝ) * (m.factorial : ℝ))) := by
  induction m with
  | zero =>
    simp only [ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.add_zero, mul_one]
    have hfac : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (div_self hfac).symm
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ k, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ),
      mul_div_mul_comm, ih]
    have heq1 : N + (k + 1) - 1 = (N + k - 1) + 1 := by omega
    rw [heq1, Nat.factorial_succ (N + k - 1), Nat.cast_mul]
    have hcast : ((N + k - 1 + 1 : ℕ) : ℝ) = (N : ℝ) + (k : ℝ) := by
      have : N + k - 1 + 1 = N + k := by omega
      rw [this]
      push_cast
      ring
    rw [hcast]
    have hfac1 : (((N - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

private lemma tail_series_split {M N : ℕ} {lam x y : ℝ} (hlam : 0 ≤ lam) (hx0 : 0 < x) (hx1 : x < 1)
    (hy : y = lam * x) :
    (∑' k : ℕ, (lam ^ k / (k.factorial : ℝ)) *
      ∑' j : ℕ, ((ascPochhammer ℝ (M + k + j)).eval (N : ℝ) /
        ((M + k + j).factorial : ℝ)) * x ^ (M + k + j)) =
      humbertPhi1 N 1 1 x y -
        ∑ k ∈ Finset.range M, ((ascPochhammer ℝ k).eval (N : ℝ) / (k.factorial : ℝ)) *
          x ^ k * kummer1F1 (N + k) (k + 1) y := by
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy_div_x : y / x = lam := by
    rw [hy]
    exact mul_div_cancel_right₀ lam hx0.ne'
  let a : ℕ → ℝ := fun m ↦ ((ascPochhammer ℝ m).eval (N : ℝ) / (m.factorial : ℝ)) * x ^ m
  have ha_nonneg : ∀ m : ℕ, 0 ≤ a m := fun m ↦ by
    dsimp [a]
    have := ascPochhammer_eval_nonneg (Nat.cast_nonneg N) m
    positivity
  have ha_sum : Summable a :=
    summable_ascPochhammer_div_factorial_mul_pow (N : ℝ) hx0.le hx1
  have hphi_split : humbertPhi1 N 1 1 x y =
      ∑' k : ℕ, (lam ^ k / (k.factorial : ℝ)) * ∑' j : ℕ, a (k + j) := by
    rw [humbertPhi1_one_one_eq_tsum (N : ℝ) hx0 hx1 hy0]
    simp_rw [hy_div_x]
    let g : ℕ × ℕ → ℝ := fun kj ↦ (lam ^ kj.1 / (kj.1.factorial : ℝ)) * a (kj.1 + kj.2)
    have hg_nonneg : ∀ kj : ℕ × ℕ, 0 ≤ g kj := fun kj ↦ by
      dsimp [g]
      have := ha_nonneg (kj.1 + kj.2)
      positivity
    have hinner_k : ∀ k : ℕ, Summable (fun j : ℕ ↦ g (k, j)) := by
      intro k
      have hsh : Summable (fun j : ℕ ↦ a (k + j)) :=
        ((summable_nat_add_iff k).mpr ha_sum).congr fun j ↦ by simp [Nat.add_comm j k]
      exact hsh.mul_left (lam ^ k / (k.factorial : ℝ))
    have houter_k : Summable (fun k : ℕ ↦ ∑' j : ℕ, g (k, j)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun j ↦ hg_nonneg (k, j)) (fun k ↦ ?_)
        ((expSeries_div_hasSum_real_exp lam).summable.mul_right (∑' m, a m))
      dsimp [g]
      rw [tsum_mul_left]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htail : (∑ m ∈ Finset.range k, a m) + ∑' j : ℕ, a (j + k) = ∑' m : ℕ, a m :=
        ha_sum.sum_add_tsum_nat_add k
      have hcomm : ∑' j : ℕ, a (k + j) = ∑' j : ℕ, a (j + k) :=
        tsum_congr fun j ↦ by rw [Nat.add_comm k j]
      rw [hcomm]
      linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range k) ↦ ha_nonneg m]
    have hprod_sum : Summable g :=
      (summable_prod_of_nonneg hg_nonneg).mpr ⟨hinner_k, houter_k⟩
    have hcol_k : ∀ j : ℕ, Summable (fun k : ℕ ↦ g (k, j)) := fun j ↦
      hprod_sum.comp_injective fun k₁ k₂ h ↦ (Prod.mk.inj h).1
    have hswap : (∑' k : ℕ, ∑' j : ℕ, g (k, j)) = ∑' j : ℕ, ∑' k : ℕ, g (k, j) := by
      have hc : Summable (Function.uncurry fun k j ↦ g (k, j)) := hprod_sum
      exact (hc.tsum_comm' hinner_k hcol_k).symm
    have hdiag : (∑' j : ℕ, ∑' k : ℕ, g (k, j)) =
        ∑' p : ℕ, a p * ∑ k ∈ Finset.range (p + 1), lam ^ k / (k.factorial : ℝ) := by
      have hsigma_sum : Summable (fun s : (Σ p : ℕ, Finset.range (p + 1)) ↦
          g (antiDiagEquiv s).swap) :=
        (antiDiagEquiv.summable_iff).mpr hprod_sum.prod_symm
      have heq1 : (∑' j : ℕ, ∑' k : ℕ, g (k, j)) = ∑' jk : ℕ × ℕ, g jk.swap :=
        ((hprod_sum.prod_symm).tsum_prod' hcol_k).symm
      rw [heq1, ← antiDiagEquiv.tsum_eq (fun jk : ℕ × ℕ ↦ g jk.swap),
        hsigma_sum.tsum_sigma' fun p ↦ (hasSum_fintype _).summable]
      refine tsum_congr fun p ↦ ?_
      rw [tsum_fintype]
      simp_rw [antiDiagEquiv_apply]
      dsimp only [Prod.swap]
      rw [Finset.sum_coe_sort (Finset.range (p + 1)) (fun k : ℕ ↦ g (k, p - k)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [g]
      rw [Nat.add_sub_of_le hkp]
      ring
    have heq_swap : (∑' k : ℕ, ∑' j : ℕ, g (k, j)) =
        ∑' p : ℕ, a p * ∑ k ∈ Finset.range (p + 1), lam ^ k / (k.factorial : ℝ) :=
      hswap.trans hdiag
    refine (Eq.symm heq_swap).trans ?_
    refine tsum_congr fun k ↦ ?_
    have hsh : Summable (fun j : ℕ ↦ a (k + j)) :=
      ((summable_nat_add_iff k).mpr ha_sum).congr fun j ↦ by simp [Nat.add_comm j k]
    dsimp [g]
    exact hsh.tsum_mul_left (lam ^ k / (k.factorial : ℝ))
  have hkummer_split :
      (∑ r ∈ Finset.range M, ((ascPochhammer ℝ r).eval (N : ℝ) / (r.factorial : ℝ)) *
        x ^ r * kummer1F1 (N + r) (r + 1) y) =
      ∑' k : ℕ, (lam ^ k / (k.factorial : ℝ)) * ∑ r ∈ Finset.range M, a (k + r) := by
    have hterm_r : ∀ r : ℕ,
        ((ascPochhammer ℝ r).eval (N : ℝ) / (r.factorial : ℝ)) * x ^ r *
          kummer1F1 (N + r) (r + 1) y =
        ∑' k : ℕ, (lam ^ k / (k.factorial : ℝ)) * a (k + r) := by
      intro r
      rw [kummer1F1_def, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp [a]
      rw [hy, ascPochhammer_add_eval (N : ℝ) r k, factorial_add_eq_mul_ascPochhammer r k,
        pow_add x k r, mul_pow lam x k]
      have hcast : ((r : ℝ) + 1 : ℝ) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      ring
    simp_rw [hterm_r]
    have hsum_r : ∀ r ∈ Finset.range M,
        Summable (fun k : ℕ ↦ (lam ^ k / (k.factorial : ℝ)) * a (k + r)) := by
      intro r _
      refine Summable.of_nonneg_of_le (fun k ↦ by have := ha_nonneg (k + r); positivity)
        (fun k ↦ ?_) ((expSeries_div_hasSum_real_exp lam).summable.mul_right (∑' m, a m))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact ha_sum.le_tsum (k + r) (fun m _ ↦ ha_nonneg m)
    rw [← Summable.tsum_finsetSum hsum_r]
    refine tsum_congr fun k ↦ ?_
    rw [Finset.mul_sum]
  have hsum_phi : Summable (fun k : ℕ ↦
      (lam ^ k / (k.factorial : ℝ)) * ∑' j : ℕ, a (k + j)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (tsum_nonneg fun j ↦ ha_nonneg (k + j)))
      (fun k ↦ ?_)
      ((expSeries_div_hasSum_real_exp lam).summable.mul_right (∑' m, a m))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htail : (∑ m ∈ Finset.range k, a m) + ∑' j : ℕ, a (j + k) = ∑' m : ℕ, a m :=
      ha_sum.sum_add_tsum_nat_add k
    have hcomm : ∑' j : ℕ, a (k + j) = ∑' j : ℕ, a (j + k) :=
      tsum_congr fun j ↦ by rw [Nat.add_comm k j]
    rw [hcomm]
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range k) ↦ ha_nonneg m]
  have hsum_kum : Summable (fun k : ℕ ↦
      (lam ^ k / (k.factorial : ℝ)) * ∑ r ∈ Finset.range M, a (k + r)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ ha_nonneg (k + r)))
      (fun k ↦ ?_)
      ((expSeries_div_hasSum_real_exp lam).summable.mul_right (∑' m, a m))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub_sum : ∑ r ∈ Finset.range M, a (k + r) ≤ ∑ m ∈ Finset.range (k + M), a m := by
      rw [Finset.sum_range_add]
      linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range k) ↦ ha_nonneg m]
    exact hsub_sum.trans (ha_sum.sum_le_tsum (Finset.range (k + M)) (fun m _ ↦ ha_nonneg m))
  rw [hphi_split, hkummer_split, ← hsum_phi.tsum_sub hsum_kum]
  refine tsum_congr fun k ↦ ?_
  have hshift_k : Summable (fun j : ℕ ↦ a (k + j)) :=
    ((summable_nat_add_iff k).mpr ha_sum).congr fun j ↦ by simp [Nat.add_comm j k]
  have hsplit_k : (∑ r ∈ Finset.range M, a (k + r)) + ∑' j : ℕ, a (M + k + j) =
      ∑' j : ℕ, a (k + j) := by
    have h := hshift_k.sum_add_tsum_nat_add M
    have htsum_eq : (∑' j : ℕ, a (k + (j + M))) = ∑' j : ℕ, a (M + k + j) := by
      refine tsum_congr fun j ↦ ?_
      congr 1
      omega
    rw [← htsum_eq]
    exact h
  have heq_sub : ∑' j : ℕ, a (M + k + j) =
      (∑' j : ℕ, a (k + j)) - ∑ r ∈ Finset.range M, a (k + r) := by
    rw [← hsplit_k, add_sub_cancel_left]
  rw [← mul_sub, ← heq_sub]

/-- Series representation of the Gamma-weighted integral
`∫ r in Ioi 0, (1 - Q_M(α, β √r)) f_Γ(r; N, θ⁻¹)` for `1 ≤ M, 1 ≤ N, 0 ≤ α, 0 < β, 0 < θ`. -/
theorem integral_one_sub_marcumQ_mul_gammaPDFReal_eq_tsum {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    let lam := α ^ 2 / 2
    let x := β ^ 2 * θ / (2 + β ^ 2 * θ)
    ∫ r in Set.Ioi (0 : ℝ), (1 - marcumQ M α (β * Real.sqrt r)) * gammaPDFReal N θ⁻¹ r =
      (1 - x) ^ N * Real.exp (-lam) *
        ∑' k : ℕ, (lam ^ k / (k.factorial : ℝ)) *
          ∑' j : ℕ, ((ascPochhammer ℝ (M + k + j)).eval (N : ℝ) /
            ((M + k + j).factorial : ℝ)) * x ^ (M + k + j) := by
  dsimp only
  set lam : ℝ := α ^ 2 / 2
  set c : ℝ := β ^ 2 / 2
  set x : ℝ := β ^ 2 * θ / (2 + β ^ 2 * θ)
  have hlam : 0 ≤ lam := by positivity
  have hc : 0 < c := by positivity
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hrate : 0 < θ⁻¹ + c := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_ne : 2 + β ^ 2 * θ ≠ 0 := by positivity
  have hx_eq : x = c / (θ⁻¹ + c) := by
    dsimp [x, c]
    field_simp
  have h1mx_eq : 1 - x = θ⁻¹ / (θ⁻¹ + c) := by
    rw [hx_eq]
    field_simp
    ring
  have hsqrt_arg : ∀ r : ℝ, 0 < r → (β * Real.sqrt r) ^ 2 / 2 = c * r := by
    intro r hr
    dsimp [c]
    rw [mul_pow, Real.sq_sqrt hr.le]
    ring
  let F : ℕ → ℝ → ℝ := fun k r ↦
    poissonWeight lam k * (1 - poissonTruncSum (M + k) (c * r)) * gammaPDFReal N θ⁻¹ r
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi 0)) := by
    intro k
    dsimp [F, poissonWeight, poissonTruncSum]
    fun_prop
  have hF_nonneg : ∀ k : ℕ, ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ F k r := by
    intro k r hr
    dsimp [F]
    have h1 : 0 ≤ poissonWeight lam k := poissonWeight_nonneg hlam k
    have h2 : 0 ≤ 1 - poissonTruncSum (M + k) (c * r) :=
      sub_nonneg.mpr (poissonTruncSum_le_one (M + k) (mul_nonneg hc.le hr.le))
    have h3 : 0 ≤ gammaPDFReal N θ⁻¹ r := gammaPDFReal_nonneg hN_pos hθinv r
    positivity
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioi 0)) := by
    intro k
    refine ((integrableOn_gammaPDFReal N hθinv).const_mul (poissonWeight lam k)).mono'
      (hF_meas k) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (hF_nonneg k r hr)]
    dsimp [F]
    have h1 : 0 ≤ poissonWeight lam k := poissonWeight_nonneg hlam k
    have h2 : 1 - poissonTruncSum (M + k) (c * r) ≤ 1 :=
      sub_le_self 1 (poissonTruncSum_nonneg (M + k) (mul_nonneg hc.le hr.le))
    have h3 : 0 ≤ gammaPDFReal N θ⁻¹ r := gammaPDFReal_nonneg hN_pos hθinv r
    nlinarith [mul_nonneg h1 h3]
  have hF_int_le : ∀ k : ℕ, ∫ r in Set.Ioi (0 : ℝ), ‖F k r‖ ≤ poissonWeight lam k := by
    intro k
    have heq : Set.EqOn (fun r ↦ ‖F k r‖) (F k) (Set.Ioi 0) :=
      fun r hr ↦ Real.norm_of_nonneg (hF_nonneg k r hr)
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    calc
      ∫ r in Set.Ioi (0 : ℝ), F k r
          ≤ ∫ r in Set.Ioi (0 : ℝ), poissonWeight lam k * gammaPDFReal N θ⁻¹ r := by
            refine setIntegral_mono_on (hF_int k)
              ((integrableOn_gammaPDFReal N hθinv).const_mul _) measurableSet_Ioi fun r hr ↦ ?_
            dsimp [F]
            have h1 : 0 ≤ poissonWeight lam k := poissonWeight_nonneg hlam k
            have h2 : 1 - poissonTruncSum (M + k) (c * r) ≤ 1 :=
              sub_le_self 1 (poissonTruncSum_nonneg (M + k) (mul_nonneg hc.le hr.le))
            have h3 : 0 ≤ gammaPDFReal N θ⁻¹ r := gammaPDFReal_nonneg hN_pos hθinv r
            nlinarith [mul_nonneg h1 h3]
      _ = poissonWeight lam k * ∫ r in Set.Ioi (0 : ℝ), gammaPDFReal N θ⁻¹ r :=
            integral_const_mul _ _
      _ = poissonWeight lam k := by rw [integral_Ioi_gammaPDFReal hN hθinv, mul_one]
  have hF_sum : Summable (fun k : ℕ ↦ ∫ r in Set.Ioi (0 : ℝ), ‖F k r‖) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_int_le
      (summable_poissonWeight lam)
  have houter_eq : ∫ r in Set.Ioi (0 : ℝ),
      (1 - marcumQ M α (β * Real.sqrt r)) * gammaPDFReal N θ⁻¹ r =
      ∑' k : ℕ, ∫ r in Set.Ioi (0 : ℝ), F k r := by
    have hcongr : Set.EqOn
        (fun r ↦ (1 - marcumQ M α (β * Real.sqrt r)) * gammaPDFReal N θ⁻¹ r)
        (fun r ↦ ∑' k : ℕ, F k r) (Set.Ioi 0) := by
      intro r hr
      simp only [one_sub_marcumQ_eq_tsum, ← tsum_mul_right]
      refine tsum_congr fun k ↦ ?_
      dsimp [F, poissonWeight, poissonTruncSum, lam]
      rw [hsqrt_arg r hr]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm]
  have hgamN : Real.Gamma (N : ℝ) = ((N - 1).factorial : ℝ) := by
    have hN1 : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      push_cast [hN]
      ring
    rw [hN1, Real.Gamma_nat_eq_factorial]
  have hinner_eval : ∀ k : ℕ,
      ∫ r in Set.Ioi (0 : ℝ), F k r =
        (1 - x) ^ N * Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) *
          ∑' j : ℕ, ((ascPochhammer ℝ (M + k + j)).eval (N : ℝ) /
            ((M + k + j).factorial : ℝ)) * x ^ (M + k + j) := by
    intro k
    let G : ℕ → ℝ → ℝ := fun j r ↦
      poissonWeight lam k * (Real.exp (-(c * r)) *
        ((c * r) ^ (M + k + j) / ((M + k + j).factorial : ℝ))) * gammaPDFReal N θ⁻¹ r
    have hG_meas : ∀ j : ℕ, AEStronglyMeasurable (G j) (volume.restrict (Set.Ioi 0)) := by
      intro j
      dsimp [G, poissonWeight]
      fun_prop
    have hG_nonneg : ∀ j : ℕ, ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ G j r := by
      intro j r hr
      dsimp [G]
      have h1 : 0 ≤ poissonWeight lam k := poissonWeight_nonneg hlam k
      have h2 : 0 ≤ gammaPDFReal N θ⁻¹ r := gammaPDFReal_nonneg hN_pos hθinv r
      have hr0 : 0 ≤ r := hr.le
      positivity
    have hG_term_eq : ∀ (j : ℕ) {r : ℝ}, r ∈ Set.Ioi (0 : ℝ) →
        G j r = (poissonWeight lam k * (c ^ (M + k + j) / ((M + k + j).factorial : ℝ)) *
          ((θ⁻¹) ^ N / Real.Gamma N)) *
            (r ^ (N - 1 + (M + k + j)) * Real.exp (-((θ⁻¹ + c) * r))) := by
      intro j r hr
      dsimp [G]
      simp only [gammaPDFReal, ite_eq_left hr.le]
      have hNsub : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
        push_cast [hN]
        ring
      rw [hNsub, Real.rpow_natCast, Real.rpow_natCast, mul_pow, pow_add r (N - 1) (M + k + j)]
      have hexp : Real.exp (-(c * r)) * Real.exp (-(θ⁻¹ * r)) =
          Real.exp (-((θ⁻¹ + c) * r)) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        poissonWeight lam k * (Real.exp (-(c * r)) *
            (c ^ (M + k + j) * r ^ (M + k + j) / ((M + k + j).factorial : ℝ))) *
            ((θ⁻¹) ^ N / Real.Gamma N * r ^ (N - 1) * Real.exp (-(θ⁻¹ * r)))
            = (poissonWeight lam k * (c ^ (M + k + j) / ((M + k + j).factorial : ℝ)) *
                ((θ⁻¹) ^ N / Real.Gamma N)) *
                (r ^ (N - 1) * r ^ (M + k + j) *
                  (Real.exp (-(c * r)) * Real.exp (-(θ⁻¹ * r)))) := by ring
        _ = (poissonWeight lam k * (c ^ (M + k + j) / ((M + k + j).factorial : ℝ)) *
              ((θ⁻¹) ^ N / Real.Gamma N)) *
              (r ^ (N - 1) * r ^ (M + k + j) * Real.exp (-((θ⁻¹ + c) * r))) := by
            rw [hexp]
    have hG_int : ∀ j : ℕ, Integrable (G j) (volume.restrict (Set.Ioi 0)) := by
      intro j
      let Cj : ℝ := poissonWeight lam k * (c ^ (M + k + j) / ((M + k + j).factorial : ℝ)) *
        ((θ⁻¹) ^ N / Real.Gamma N)
      have hbase : IntegrableOn
          (fun r : ℝ ↦ Cj * (r ^ (N - 1 + (M + k + j)) * Real.exp (-((θ⁻¹ + c) * r))))
          (Set.Ioi 0) :=
        (integrableOn_pow_mul_exp_neg_mul (N - 1 + (M + k + j)) hrate).const_mul Cj
      exact hbase.congr_fun (fun r hr ↦ (hG_term_eq j hr).symm) measurableSet_Ioi
    have hG_eval : ∀ j : ℕ,
        ∫ r in Set.Ioi (0 : ℝ), G j r =
          (1 - x) ^ N * Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) *
            (((ascPochhammer ℝ (M + k + j)).eval (N : ℝ) /
              ((M + k + j).factorial : ℝ)) * x ^ (M + k + j)) := by
      intro j
      rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ hG_term_eq j hr),
        integral_const_mul, integral_Ioi_pow_mul_exp_neg_mul (N - 1 + (M + k + j)) hrate]
      have hidx : N - 1 + (M + k + j) + 1 = N + (M + k + j) := by omega
      have hidx2 : N - 1 + (M + k + j) = N + (M + k + j) - 1 := by omega
      rw [hidx, hidx2, ascPochhammer_nat_div_factorial hN (M + k + j), hgamN, h1mx_eq, hx_eq]
      dsimp [poissonWeight, c]
      have hθ_ne : θ ≠ 0 := hθ.ne'
      have hfac1 : (((N - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : (((M + k + j).factorial : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrate_ne : θ⁻¹ + β ^ 2 / 2 ≠ 0 := by positivity
      have h2b_ne : 2 + β ^ 2 * θ ≠ 0 := by positivity
      rw [div_pow, div_pow, pow_add (1 / (θ⁻¹ + β ^ 2 / 2)) N (M + k + j)]
      field_simp
      rw [one_div, inv_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow]
      field_simp
      rw [div_pow _ _ (M + k + j), mul_pow (β ^ 2) θ (M + k + j)]
      field_simp
    have hG_sum : Summable (fun j : ℕ ↦ ∫ r in Set.Ioi (0 : ℝ), ‖G j r‖) := by
      have heq_norm : ∀ j : ℕ,
          ∫ r in Set.Ioi (0 : ℝ), ‖G j r‖ = ∫ r in Set.Ioi (0 : ℝ), G j r := by
        intro j
        exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦
          Real.norm_of_nonneg (hG_nonneg j r hr)
      simp_rw [heq_norm, hG_eval]
      have hx0 : 0 ≤ x := by rw [hx_eq]; positivity
      have hx1 : x < 1 := by
        rw [hx_eq, div_lt_one hrate]
        linarith
      exact ((summable_ascPochhammer_div_factorial_mul_pow (N : ℝ) hx0 hx1).comp_injective
        (fun _ _ h ↦ Nat.add_left_cancel h)).mul_left _
    have hFk_congr : Set.EqOn (F k) (fun r ↦ ∑' j : ℕ, G j r) (Set.Ioi 0) := by
      intro r _
      dsimp [F, G]
      rw [one_sub_poissonTruncSum_eq_tsum (M + k) (c * r), ← mul_assoc, ← tsum_mul_left,
        ← tsum_mul_right]
      refine tsum_congr fun j ↦ ?_
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hFk_congr,
      (hasSum_integral_of_summable_integral_norm hG_int hG_sum).tsum_eq.symm]
    simp_rw [hG_eval, mul_assoc, tsum_mul_left]
  have _ := hM
  have _ := hα
  rw [houter_eq]
  simp_rw [hinner_eval, mul_assoc, tsum_mul_left]

/-- **Sofotasios–Muhaidat–Karagiannidis–Sharif Gamma-weighted Marcum Q integral**:
for `1 ≤ M`, `1 ≤ N`, `0 ≤ α`, `0 < β`, `0 < θ`, with `lam = α^2 / 2`,
`x = β^2 θ / (2 + β^2 θ)`, and `y = lam * x`,
`∫ r in Ioi 0, (1 - Q_M(α, β √r)) f_Γ(r; N, θ⁻¹) =`
`(1 - x)^N e^{-lam} (Φ₁(N; 1; 1; x, y) - ∑_{k < M} ((N)_k / k!) x^k ₁F₁(N + k; k + 1; y))`. -/
theorem integral_one_sub_marcumQ_mul_gammaPDFReal {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    let lam := α ^ 2 / 2
    let x := β ^ 2 * θ / (2 + β ^ 2 * θ)
    let y := lam * x
    ∫ r in Set.Ioi (0 : ℝ), (1 - marcumQ M α (β * Real.sqrt r)) * gammaPDFReal N θ⁻¹ r =
      (1 - x) ^ N * Real.exp (-lam) *
        (humbertPhi1 N 1 1 x y -
          ∑ k ∈ Finset.range M, ((ascPochhammer ℝ k).eval (N : ℝ) / (k.factorial : ℝ)) *
            x ^ k * kummer1F1 (N + k) (k + 1) y) := by
  dsimp only
  have hlam : 0 ≤ α ^ 2 / 2 := by positivity
  have hdenom : 0 < 2 + β ^ 2 * θ := by positivity
  have hx0 : 0 < β ^ 2 * θ / (2 + β ^ 2 * θ) := by positivity
  have hx1 : β ^ 2 * θ / (2 + β ^ 2 * θ) < 1 := by
    rw [div_lt_one hdenom]
    linarith
  rw [integral_one_sub_marcumQ_mul_gammaPDFReal_eq_tsum hM hN hα hβ hθ,
    tail_series_split hlam hx0 hx1 rfl]

/-- Complementary Sofotasios–Muhaidat–Karagiannidis–Sharif formula for
`∫ r in Ioi 0, Q_M(α, β √r) f_Γ(r; N, θ⁻¹)`. -/
theorem integral_marcumQ_mul_gammaPDFReal {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    let lam := α ^ 2 / 2
    let x := β ^ 2 * θ / (2 + β ^ 2 * θ)
    let y := lam * x
    ∫ r in Set.Ioi (0 : ℝ), marcumQ M α (β * Real.sqrt r) * gammaPDFReal N θ⁻¹ r =
      1 - (1 - x) ^ N * Real.exp (-lam) *
        (humbertPhi1 N 1 1 x y -
          ∑ k ∈ Finset.range M, ((ascPochhammer ℝ k).eval (N : ℝ) / (k.factorial : ℝ)) *
            x ^ k * kummer1F1 (N + k) (k + 1) y) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hint_pdf : IntegrableOn (gammaPDFReal N θ⁻¹) (Set.Ioi 0) :=
    integrableOn_gammaPDFReal N hθinv
  have hint_q : IntegrableOn (fun r ↦ marcumQ M α (β * Real.sqrt r) * gammaPDFReal N θ⁻¹ r)
      (Set.Ioi 0) := by
    refine hint_pdf.mono' ?_ ?_
    · have hmeas_q : Measurable (fun r : ℝ ↦ marcumQ M α (β * Real.sqrt r)) := by
        unfold marcumQ
        fun_prop
      exact (hmeas_q.mul (measurable_gammaPDFReal N θ⁻¹)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      have hq0 : 0 ≤ marcumQ M α (β * Real.sqrt r) := marcumQ_nonneg M α _
      have hq1 : marcumQ M α (β * Real.sqrt r) ≤ 1 := marcumQ_le_one M α _
      have hp0 : 0 ≤ gammaPDFReal N θ⁻¹ r := gammaPDFReal_nonneg hN_pos hθinv r
      rw [Real.norm_of_nonneg (mul_nonneg hq0 hp0)]
      nlinarith
  have hsub : ∫ r in Set.Ioi (0 : ℝ),
      (1 - marcumQ M α (β * Real.sqrt r)) * gammaPDFReal N θ⁻¹ r =
      1 - ∫ r in Set.Ioi (0 : ℝ), marcumQ M α (β * Real.sqrt r) * gammaPDFReal N θ⁻¹ r := by
    have heq : Set.EqOn
        (fun r ↦ (1 - marcumQ M α (β * Real.sqrt r)) * gammaPDFReal N θ⁻¹ r)
        (fun r ↦ gammaPDFReal N θ⁻¹ r - marcumQ M α (β * Real.sqrt r) * gammaPDFReal N θ⁻¹ r)
        (Set.Ioi 0) := fun r _ ↦ by ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hint_pdf hint_q,
      integral_Ioi_gammaPDFReal hN hθinv]
  have hmain := integral_one_sub_marcumQ_mul_gammaPDFReal hM hN hα hβ hθ
  dsimp only at hmain
  linarith

/-- Base-case evaluation at `M = 1`, `N = 1`, `α = 0`, `β = √2`, `θ = 1`, where the integral
equals `1 / 2`. -/
theorem integral_one_sub_marcumQ_mul_gammaPDFReal_one_one_witness :
    ∫ r in Set.Ioi (0 : ℝ),
        (1 - marcumQ 1 0 (Real.sqrt 2 * Real.sqrt r)) * gammaPDFReal 1 (1 : ℝ)⁻¹ r =
      1 / 2 := by
  have h := integral_one_sub_marcumQ_mul_gammaPDFReal (le_refl 1) (le_refl 1)
    (le_refl (0 : ℝ)) (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) zero_lt_one
  dsimp only at h
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : (Real.sqrt 2) ^ 2 * 1 / (2 + (Real.sqrt 2) ^ 2 * 1) = 1 / 2 := by
    rw [hsq2]
    norm_num
  rw [hx] at h
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul] at h
  push_cast at h
  have hphi : humbertPhi1 1 1 1 (1 / 2) 0 = 2 := by
    rw [humbertPhi1_one_one_eq_tsum 1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (le_refl 0)]
    have hterm : (fun p : ℕ ↦ ((ascPochhammer ℝ p).eval 1 / (p.factorial : ℝ)) *
        (1 / 2 : ℝ) ^ p *
        ∑ n ∈ Finset.range (p + 1), ((0 : ℝ) / (1 / 2)) ^ n / (n.factorial : ℝ)) =
        fun p : ℕ ↦ (1 / 2 : ℝ) ^ p := by
      ext p
      rw [ascPochhammer_eval_one p]
      have hfac : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      have hsum0 : ∑ n ∈ Finset.range (p + 1), (0 : ℝ) ^ n / (n.factorial : ℝ) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro n _ hn
          simp [hn]
        · intro h0
          exfalso
          exact h0 (Finset.mem_range.mpr (Nat.succ_pos p))
      simp only [zero_div, hsum0, mul_one]
      field_simp
    rw [hterm, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hphi] at h
  simp only [Finset.range_one, Finset.sum_singleton, ascPochhammer_zero, eval_one,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, kummer1F1_zero_right,
    neg_zero, Real.exp_zero] at h
  norm_num at h
  simp only [marcumQ_zero_left, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one, inv_one]
  exact h

end Real

end
