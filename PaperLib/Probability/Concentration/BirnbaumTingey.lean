module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Joint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Birnbaum–Tingey Exact Linear-Boundary Crossing Probability

Proves Birnbaum and Tingey's (1951) exact finite-sample formula for the probability that the
empirical CDF of $n \ge 1$ i.i.d. $\mathrm{Uniform}(0, 1)$ random variables crosses
$t \mapsto t + \eta$ on $[0, 1]$.

## Main declarations

* `ProbabilityTheory.birnbaumTingeyGeneralized`, `ProbabilityTheory.birnbaumTingeyExact`,
  `ProbabilityTheory.birnbaumTingeyGeneralized_succ_eq_integral`
* `ProbabilityTheory.orderedOpenCube`, `ProbabilityTheory.integral_orderedOpenCube_crossing`
* `ProbabilityTheory.measureReal_exists_empiricalCdf_gt_id_add`,
  `ProbabilityTheory.measureReal_exists_empiricalCdf_gt_id_add_of_pos`,
  `ProbabilityTheory.measureReal_exists_empiricalCdf_gt_id_add_le`,
  `ProbabilityTheory.measureReal_exists_empiricalCdf_gt_id_add_le_of_le_one`,
  `ProbabilityTheory.measureReal_exists_empiricalCdf_ge_id_add`,
  `ProbabilityTheory.measureReal_exists_empiricalCdf_ge_id_add_of_pos`,
  `ProbabilityTheory.measureReal_exists_empiricalCdf_ge_id_add_le`

## References

* Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero, Kaixun Hua, *Which Directions Matter?
  Sparse Design for Affine Robust Optimization*, arXiv:2606.14648 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Generalized and Exact Birnbaum–Tingey Formulas -/

section Formulas

/-- Two-parameter Birnbaum–Tingey crossing polynomial for sample size `n` and linear boundary
parameters `(a, b)`, written with natural-number powers to avoid `0⁻¹` boundary pathologies. -/
def birnbaumTingeyGeneralized (n : ℕ) (a b : ℝ) : ℝ :=
  ((1 - b) / a) ^ n +
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ 0 < j ∧ (j : ℝ) ≤ n * (1 - b)),
      (Nat.choose n j : ℝ) * ((a + b - 1) / a) *
        ((a + b - 1 + (j : ℝ) / n) / a) ^ (j - 1) *
        ((1 - (j : ℝ) / n - b) / a) ^ (n - j)

/-- Definitional unfolding of `birnbaumTingeyGeneralized`. -/
lemma birnbaumTingeyGeneralized_def (n : ℕ) (a b : ℝ) :
    birnbaumTingeyGeneralized n a b = ((1 - b) / a) ^ n +
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ 0 < j ∧ (j : ℝ) ≤ n * (1 - b)),
        (Nat.choose n j : ℝ) * ((a + b - 1) / a) *
          ((a + b - 1 + (j : ℝ) / n) / a) ^ (j - 1) *
          ((1 - (j : ℝ) / n - b) / a) ^ (n - j) := by rfl

/-- Birnbaum–Tingey exact one-sided linear-boundary crossing probability for sample size `n`
and shift `η`, defined as `birnbaumTingeyGeneralized n 1 η`. -/
def birnbaumTingeyExact (n : ℕ) (η : ℝ) : ℝ := birnbaumTingeyGeneralized n 1 η

/-- Definitional unfolding of `birnbaumTingeyExact`. -/
lemma birnbaumTingeyExact_def (n : ℕ) (η : ℝ) :
    birnbaumTingeyExact n η = birnbaumTingeyGeneralized n 1 η := by rfl

/-- Simplified sum formula for `birnbaumTingeyExact n η` with unit slope `a = 1`. -/
lemma birnbaumTingeyExact_eq (n : ℕ) (η : ℝ) :
    birnbaumTingeyExact n η = (1 - η) ^ n +
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ 0 < j ∧ (j : ℝ) ≤ n * (1 - η)),
        (Nat.choose n j : ℝ) * η * (η + (j : ℝ) / n) ^ (j - 1) *
          (1 - (j : ℝ) / n - η) ^ (n - j) := by
  rw [birnbaumTingeyExact_def, birnbaumTingeyGeneralized_def]
  simp only [div_one, add_sub_cancel_left]

private lemma hasDerivAt_linear_div (a c x : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (a * t + c) / a) 1 x := by
  have h := (((hasDerivAt_id x).const_mul a).add_const c).div_const a
  rwa [mul_one, div_self ha] at h

private lemma hasDerivAt_birnbaumTingeyTerm (n j : ℕ) (hj : 1 ≤ j)
    {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    HasDerivAt
      (fun t ↦ ((a * t + b - 1) / a) * ((a * t + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ j)
      ((j + 1 : ℝ) * ((a * x + b - (n : ℝ) / (n + 1)) / a) *
        ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ (j - 1)) x := by
  have hu : HasDerivAt (fun t ↦ (a * t + b - 1) / a) 1 x := by
    simpa [sub_eq_add_neg, add_assoc] using hasDerivAt_linear_div a (b - 1) x ha
  have hv : HasDerivAt (fun t ↦ (a * t + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) 1 x := by
    simpa [sub_eq_add_neg, add_assoc] using
      hasDerivAt_linear_div a (b - 1 + (j + 1 : ℝ) / (n + 1)) x ha
  have hpow : ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ j =
      ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ (j - 1) *
        ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  refine (hu.mul (hv.pow j)).congr_deriv ?_
  change 1 * ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ j + ((a * x + b - 1) / a) *
      ((j : ℝ) * ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ (j - 1) * 1) = _
  rw [hpow]; field_simp; ring

private lemma birnbaumTingeyGeneralized_succ_integrand_eq {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) {x : ℝ} (hx : x ≠ 0) :
    (n + 1 : ℝ) * x ^ n *
      birnbaumTingeyGeneralized n (((n + 1 : ℝ) / n) * a * x) (((n + 1 : ℝ) / n) * b) =
      (n + 1 : ℝ) * ((1 - 1 / ((n : ℝ) + 1) - b) / a) ^ n +
        ∑ j ∈ (Finset.range (n + 1)).filter
          (fun j : ℕ ↦ 0 < j ∧ (j : ℝ) ≤ n * (1 - ((n + 1 : ℝ) / n) * b)),
          (Nat.choose (n + 1) (j + 1) : ℝ) * ((1 - (j + 1 : ℝ) / (n + 1) - b) / a) ^ (n - j) *
            ((j + 1 : ℝ) * ((a * x + b - (n : ℝ) / (n + 1)) / a) *
              ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ (j - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [birnbaumTingeyGeneralized_def, mul_add, Finset.mul_sum]
  congr 1
  · rw [show (1 - ((n + 1 : ℝ) / n) * b) / (((n + 1 : ℝ) / n) * a * x) =
        ((1 - 1 / ((n : ℝ) + 1) - b) / a) / x by field_simp; ring, div_pow]
    field_simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_filter.mp hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
    have hj1 : 1 ≤ j := hj_mem.2.1
    have hchoose : ((n + 1 : ℝ) * (Nat.choose n j : ℝ)) =
        (j + 1 : ℝ) * (Nat.choose (n + 1) (j + 1) : ℝ) := by
      exact_mod_cast (show (n + 1) * Nat.choose n j = (j + 1) * Nat.choose (n + 1) (j + 1) by
        rw [Nat.add_one_mul_choose_eq, mul_comm])
    have hxpow : x ^ n = x * x ^ (j - 1) * x ^ (n - j) := by
      calc x ^ n = x ^ (1 + (j - 1) + (n - j)) := by congr 1; omega
        _ = x * x ^ (j - 1) * x ^ (n - j) := by rw [pow_add, pow_add, pow_one]
    set s := ((n + 1 : ℝ) / n) * a * x
    have hf2 : (s + ((n + 1 : ℝ) / n) * b - 1) / s * x =
        (a * x + b - (n : ℝ) / (n + 1)) / a := by dsimp only [s]; field_simp
    have hf3 : ((s + ((n + 1 : ℝ) / n) * b - 1 + (j : ℝ) / n) / s) ^ (j - 1) * x ^ (j - 1) =
        ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ (j - 1) := by
      rw [← mul_pow]; congr 1; dsimp only [s]; field_simp; ring
    have hf4 : ((1 - (j : ℝ) / n - ((n + 1 : ℝ) / n) * b) / s) ^ (n - j) * x ^ (n - j) =
        ((1 - (j + 1 : ℝ) / (n + 1) - b) / a) ^ (n - j) := by
      rw [← mul_pow]; congr 1; dsimp only [s]; field_simp; ring
    calc (n + 1 : ℝ) * x ^ n * ((Nat.choose n j : ℝ) * ((s + ((n + 1 : ℝ) / n) * b - 1) / s) *
          ((s + ((n + 1 : ℝ) / n) * b - 1 + (j : ℝ) / n) / s) ^ (j - 1) *
          ((1 - (j : ℝ) / n - ((n + 1 : ℝ) / n) * b) / s) ^ (n - j))
        = ((n + 1 : ℝ) * (Nat.choose n j : ℝ)) * (((s + ((n + 1 : ℝ) / n) * b - 1) / s) * x) *
            (((s + ((n + 1 : ℝ) / n) * b - 1 + (j : ℝ) / n) / s) ^ (j - 1) * x ^ (j - 1)) *
            (((1 - (j : ℝ) / n - ((n + 1 : ℝ) / n) * b) / s) ^ (n - j) * x ^ (n - j)) := by
          rw [hxpow]; ring
      _ = _ := by rw [hchoose, hf2, hf3, hf4]; ring

private lemma birnbaumTingeyGeneralized_succ_sum_zero {n : ℕ} (hn : 1 ≤ n)
    (a b : ℝ) (hb' : 1 ≤ ((n + 1 : ℝ) / n) * b) :
    ∑ k ∈ (Finset.range (n + 2)).filter
        (fun k : ℕ ↦ 0 < k ∧ (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 - b)),
      (Nat.choose (n + 1) k : ℝ) * ((a + b - 1) / a) *
        ((a + b - 1 + (k : ℝ) / ((n + 1 : ℕ) : ℝ)) / a) ^ (k - 1) *
        ((1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ) - b) / a) ^ ((n + 1) - k) = 0 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnb : (n : ℝ) ≤ (n + 1 : ℝ) * b := by
    rw [div_mul_eq_mul_div, one_le_div hn0] at hb'; linarith
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_mem := Finset.mem_filter.mp hk
  have hk_le' : (k : ℝ) ≤ (n + 1 : ℝ) * (1 - b) := by simpa using hk_mem.2.2
  have hk_eq : k = 1 := by
    have hk_nat : k ≤ 1 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 1)
    omega
  subst hk_eq
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) * (1 - b) := by simpa using hk_le'
  have hb_eq : b = (n : ℝ) / (n + 1) := by rw [eq_div_iff hn1]; linarith
  rw [show (1 - ((1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - b) / a = 0 by
    rw [hb_eq]; push_cast; field_simp; ring, Nat.add_sub_cancel, zero_pow (by omega), mul_zero]

/-- Integral recurrence for `birnbaumTingeyGeneralized`: for `n ≥ 1`, `a > 0`, `b < 1`, and
`1 ≤ a + b`, `birnbaumTingeyGeneralized (n + 1) a b` equals `((1 - b) / a) ^ (n + 1)` plus an
integral over `((1 - b) / a, 1)` involving the order-`n` generalized formula. -/
lemma birnbaumTingeyGeneralized_succ_eq_integral {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (ha : 0 < a) (hb₁ : b < 1) (hab : 1 ≤ a + b) :
    birnbaumTingeyGeneralized (n + 1) a b =
      ((1 - b) / a) ^ (n + 1) +
        ∫ x in Set.Ioo ((1 - b) / a) 1,
          (n + 1 : ℝ) * x ^ n *
            (if 1 ≤ ((n + 1 : ℝ) / n) * b then 0
             else birnbaumTingeyGeneralized n (((n + 1 : ℝ) / n) * a * x)
               (((n + 1 : ℝ) / n) * b)) := by
  set x₀ : ℝ := (1 - b) / a
  have hx₀_pos : 0 < x₀ := div_pos (sub_pos.mpr hb₁) ha
  have hx₀_le : x₀ ≤ 1 := (div_le_one ha).mpr (by linarith)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx₀_le]
  by_cases hb' : 1 ≤ ((n + 1 : ℝ) / n) * b
  · simp only [hb', ↓reduceIte, mul_zero, intervalIntegral.integral_zero, add_zero]
    rw [birnbaumTingeyGeneralized_def, birnbaumTingeyGeneralized_succ_sum_zero hn a b hb', add_zero]
  · simp only [hb', ↓reduceIte]
    have hb'_lt : ((n + 1 : ℝ) / n) * b < 1 := lt_of_not_ge hb'
    have hnb_lt : (n + 1 : ℝ) * b < n := by
      rw [div_mul_eq_mul_div, div_lt_one hn0] at hb'_lt; linarith
    set S₀ := (Finset.range (n + 1)).filter
      (fun j : ℕ ↦ 0 < j ∧ (j : ℝ) ≤ n * (1 - ((n + 1 : ℝ) / n) * b))
    set S₁ := (Finset.range (n + 2)).filter
      (fun k : ℕ ↦ 0 < k ∧ (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 - b))
    let gTerm : ℕ → ℝ → ℝ := fun j x ↦
      (Nat.choose (n + 1) (j + 1) : ℝ) * ((1 - (j + 1 : ℝ) / (n + 1) - b) / a) ^ (n - j) *
        ((j + 1 : ℝ) * ((a * x + b - (n : ℝ) / (n + 1)) / a) *
          ((a * x + b - 1 + (j + 1 : ℝ) / (n + 1)) / a) ^ (j - 1))
    have hg_int : ∀ j ∈ S₀, IntervalIntegrable (gTerm j) volume x₀ 1 := fun j _ ↦
      (by dsimp only [gTerm]; fun_prop : Continuous (gTerm j)).intervalIntegrable x₀ 1
    rw [intervalIntegral.integral_congr (fun x hx ↦ birnbaumTingeyGeneralized_succ_integrand_eq hn
        ha.ne' b (hx₀_pos.trans_le (Set.uIcc_of_le hx₀_le ▸ hx).1).ne'),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable x₀ 1)
        ((by dsimp only [gTerm]; fun_prop :
          Continuous fun x ↦ ∑ j ∈ S₀, gTerm j x).intervalIntegrable x₀ 1),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum hg_int]
    have hconst : (1 - x₀) * ((n + 1 : ℝ) * ((1 - 1 / ((n : ℝ) + 1) - b) / a) ^ n) =
        (Nat.choose (n + 1) 1 : ℝ) * ((a + b - 1) / a) *
          ((a + b - 1 + ((1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) / a) ^ (1 - 1) *
          ((1 - ((1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - b) / a) ^ ((n + 1) - 1) := by
      rw [show 1 - x₀ = (a + b - 1) / a by dsimp only [x₀]; field_simp; ring]; simp [one_div]; ring
    have hterm : ∀ j ∈ S₀, (∫ x in x₀..1, gTerm j x) =
        (Nat.choose (n + 1) (j + 1) : ℝ) * ((a + b - 1) / a) *
          ((a + b - 1 + ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) / a) ^ ((j + 1) - 1) *
          ((1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - b) / a) ^ ((n + 1) - (j + 1)) := by
      intro j hj
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
          (hasDerivAt_birnbaumTingeyTerm n j (Finset.mem_filter.mp hj).2.1 ha.ne' b x).const_mul _)
          (hg_int j hj),
        show a * x₀ + b - 1 = 0 by dsimp only [x₀]; field_simp; ring]
      simp; ring
    rw [hconst, Finset.sum_congr rfl hterm, birnbaumTingeyGeneralized_def]
    have himg : S₀.image (· + 1) = S₁.erase 1 := by
      ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
        S₀, S₁]
      have h2 : (n : ℝ) * (1 - ((n + 1 : ℝ) / n) * b) = n - (n + 1 : ℝ) * b := by field_simp
      refine ⟨fun ⟨j, ⟨hj1, hj2, hj3⟩, hj4⟩ ↦ by subst hj4; exact ⟨by omega, by omega, by omega,
        by push_cast; linarith⟩, fun ⟨hk1, hk2, hk3, hk4⟩ ↦
        ⟨k - 1, ⟨by omega, by omega, ?_⟩, Nat.sub_add_cancel hk3⟩⟩
      have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk3, Nat.cast_one]
      linarith [show (k : ℝ) ≤ (n + 1 : ℝ) * (1 - b) by simpa using hk4]
    rw [← Finset.add_sum_erase S₁ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.one_pos, by push_cast; linarith⟩), ← himg,
      Finset.sum_image (fun x _ y _ hxy ↦ Nat.succ.inj hxy)]

end Formulas

/-! ### 2. Ordered Open Cube Integral -/

section OrderedCube

/-- The set of strictly increasing `n`-tuples with all entries in `(0, u)`. -/
def orderedOpenCube (n : ℕ) (u : ℝ) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 u}

/-- Definitional unfolding of `orderedOpenCube`. -/
lemma orderedOpenCube_def (n : ℕ) (u : ℝ) :
    orderedOpenCube n u = {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 u} := by
  rfl

/-- Membership characterization for `orderedOpenCube`. -/
@[simp, grind =]
lemma mem_orderedOpenCube_iff {n : ℕ} {u : ℝ} {y : Fin n → ℝ} :
    y ∈ orderedOpenCube n u ↔ StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 u := by
  rfl

private lemma measurableSet_orderedOpenCube (n : ℕ) (u : ℝ) :
    MeasurableSet (orderedOpenCube n u) := by
  have heq : orderedOpenCube n u =
      {y : Fin n → ℝ | StrictMono (y ∘ (1 : Equiv.Perm (Fin n)))} ∩
        Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) u := by
    ext y; simp [orderedOpenCube]
  rw [heq]
  exact (TauCeti.Probability.measurableSet_setOf_strictMono_comp (1 : Equiv.Perm (Fin n))).inter
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)

private lemma volume_orderedOpenCube_le_one (n : ℕ) : volume (orderedOpenCube n 1) ≤ 1 := by
  calc volume (orderedOpenCube n 1) ≤ volume (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) :=
        measure_mono fun _ hy i _ ↦ hy.2 i
    _ = 1 := by rw [volume_pi_pi]; simp

private lemma integral_orderedOpenCube_factorial (n : ℕ) :
    ∫ _ in orderedOpenCube n 1, (n.factorial : ℝ) = 1 := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  let sortMap : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  have hsort : Measurable sortMap := Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  have huniv : (P.map sortMap) Set.univ = 1 := by
    rw [Measure.map_apply hsort MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [TauCeti.Probability.map_orderStatistics_pi_uniformMeasure n,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← orderedOpenCube_def,
    lintegral_indicator (measurableSet_orderedOpenCube n 1), lintegral_const,
    Measure.restrict_apply_univ] at huniv
  have hreal : (n.factorial : ℝ) * (volume (orderedOpenCube n 1)).toReal = 1 := by
    have := congrArg ENNReal.toReal huniv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at this
  rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm, hreal]

private lemma smul_mem_orderedOpenCube_iff {n : ℕ} {x : ℝ} (hx : 0 < x) (z : Fin n → ℝ) :
    (x • z) ∈ orderedOpenCube n x ↔ z ∈ orderedOpenCube n 1 := by
  simp only [mem_orderedOpenCube_iff, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
  exact ⟨fun ⟨hm, h⟩ ↦ ⟨fun i j hij ↦ lt_of_mul_lt_mul_left (hm hij) hx.le,
      fun i ↦ ⟨pos_of_mul_pos_right (h i).1 hx.le, (mul_lt_iff_lt_one_right hx).mp (h i).2⟩⟩,
    fun ⟨hm, h⟩ ↦ ⟨fun i j hij ↦ mul_lt_mul_of_pos_left (hm hij) hx,
      fun i ↦ ⟨mul_pos hx (h i).1, (mul_lt_iff_lt_one_right hx).mpr (h i).2⟩⟩⟩

private lemma integral_orderedOpenCube_smul {n : ℕ} {x : ℝ} (hx : 0 < x) (f : (Fin n → ℝ) → ℝ) :
    ∫ w in orderedOpenCube n x, f w = x ^ n * ∫ z in orderedOpenCube n 1, f (x • z) := by
  rw [← integral_indicator (measurableSet_orderedOpenCube n x),
    ← integral_indicator (measurableSet_orderedOpenCube n 1)]
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
    ((orderedOpenCube n x).indicator f) x (hR := hx.le)
  rw [Module.finrank_fin_fun ℝ, smul_eq_mul, show (fun z : Fin n → ℝ ↦
      (orderedOpenCube n x).indicator f (x • z)) =
      (orderedOpenCube n 1).indicator (fun z ↦ f (x • z)) by
    ext z; by_cases hz : z ∈ orderedOpenCube n 1
    · rw [indicator_of_mem ((smul_mem_orderedOpenCube_iff hx z).mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun h ↦ hz ((smul_mem_orderedOpenCube_iff hx z).mp h)),
        indicator_of_notMem hz]] at hcomp
  rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hx.ne'), one_mul]

private lemma insertNth_last_mem_orderedOpenCube_iff {n : ℕ} (x : ℝ) (w : Fin n → ℝ) :
    ((Fin.last n).insertNth x w : Fin (n + 1) → ℝ) ∈ orderedOpenCube (n + 1) 1 ↔
      x ∈ Set.Ioo (0 : ℝ) 1 ∧ w ∈ orderedOpenCube n x := by
  have hy_last : ((Fin.last n).insertNth x w : Fin (n + 1) → ℝ) (Fin.last n) = x := by simp
  have hy_cast : ∀ i : Fin n,
      ((Fin.last n).insertNth x w : Fin (n + 1) → ℝ) (Fin.castSucc i) = w i := fun _ ↦ by simp
  simp only [mem_orderedOpenCube_iff, Set.mem_Ioo]
  refine ⟨fun ⟨hm, h⟩ ↦ ⟨⟨by simpa [hy_last] using (h (Fin.last n)).1,
      by simpa [hy_last] using (h (Fin.last n)).2⟩,
    ⟨fun i j hij ↦ by simpa [hy_cast] using hm (Fin.castSucc_lt_castSucc_iff.mpr hij),
      fun i ↦ ⟨by simpa [hy_cast] using (h (Fin.castSucc i)).1,
        by simpa [hy_cast, hy_last] using hm (Fin.castSucc_lt_last i)⟩⟩⟩,
    fun ⟨⟨hx0, hx1⟩, ⟨hm, h⟩⟩ ↦ ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩⟩
  · induction j using Fin.lastCases with
    | last => obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hij.ne
              rw [hy_cast, hy_last]; exact (h i').2
    | cast j' => obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
                   (hij.trans (Fin.castSucc_lt_last j')).ne
                 rw [hy_cast, hy_cast]; exact hm (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction j using Fin.lastCases with
    | last => rw [hy_last]; exact ⟨hx0, hx1⟩
    | cast j' => rw [hy_cast]; exact ⟨(h j').1, (h j').2.trans hx1⟩

private lemma integral_orderedOpenCube_succ_and_integrable {n : ℕ}
    (F : (Fin (n + 1) → ℝ) → ℝ) (hFm : Measurable F) {C : ℝ} (hFb : ∀ y, |F y| ≤ C) :
    IntegrableOn (fun x ↦ ∫ w in orderedOpenCube n x, F ((Fin.last n).insertNth x w))
      (Set.Ioo (0 : ℝ) 1) volume ∧
    ∫ y in orderedOpenCube (n + 1) 1, F y =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∫ w in orderedOpenCube n x, F ((Fin.last n).insertNth x w) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have he : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  have hF_int : Integrable ((orderedOpenCube (n + 1) 1).indicator F) volume :=
    (integrable_indicator_iff (measurableSet_orderedOpenCube (n + 1) 1)).mpr
      (IntegrableOn.of_bound
        (lt_of_le_of_lt (volume_orderedOpenCube_le_one (n + 1)) ENNReal.one_lt_top)
        hFm.aestronglyMeasurable C (ae_of_all _ hFb))
  have hslice_eq : ∀ p : ℝ × (Fin n → ℝ),
      (orderedOpenCube (n + 1) 1).indicator F (e.symm p) =
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun x ↦ (orderedOpenCube n x).indicator
            (fun w ↦ F ((Fin.last n).insertNth x w)) p.2) p.1 := by
    rintro ⟨x, w⟩
    rw [show e.symm (x, w) = ((Fin.last n).insertNth x w : Fin (n + 1) → ℝ) by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      by_cases hw : w ∈ orderedOpenCube n x
      · rw [indicator_of_mem ((insertNth_last_mem_orderedOpenCube_iff x w).mpr ⟨hx, hw⟩),
          indicator_of_mem hw]
      · rw [indicator_of_notMem (fun h ↦ hw ((insertNth_last_mem_orderedOpenCube_iff x w).mp h).2),
          indicator_of_notMem hw]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (fun h ↦ hx ((insertNth_last_mem_orderedOpenCube_iff x w).mp h).1)]
  have hcongr_int := (he.integrable_comp_of_integrable hF_int).congr (ae_of_all _ hslice_eq)
  have houter : ∀ x : ℝ, (∫ w : Fin n → ℝ, (Set.Ioo (0 : ℝ) 1).indicator
      (fun x ↦ (orderedOpenCube n x).indicator (fun w ↦ F ((Fin.last n).insertNth x w)) w) x) =
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun x ↦ ∫ w in orderedOpenCube n x, F ((Fin.last n).insertNth x w)) x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;>
      simp [hx, integral_indicator (measurableSet_orderedOpenCube n x)]
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mp
    (hcongr_int.integral_prod_left.congr (ae_of_all _ houter)), ?_⟩
  rw [← integral_indicator (measurableSet_orderedOpenCube (n + 1) 1), ← he.integral_comp']
  simp_rw [hslice_eq]; rw [integral_prod _ hcongr_int, ← integral_indicator measurableSet_Ioo]
  exact integral_congr_ae (ae_of_all _ houter)

private lemma measurableSet_exists_coord_lt {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k)) (c : Fin n → ℝ) :
    MeasurableSet {y : Fin n → ℝ | ∃ k : Fin n, f k (y k) < c k} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k ↦
    measurableSet_lt ((hf k).comp (measurable_pi_apply k)) measurable_const

private lemma measurableSet_exists_coord_le {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k)) (c : Fin n → ℝ) :
    MeasurableSet {y : Fin n → ℝ | ∃ k : Fin n, f k (y k) ≤ c k} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k ↦
    measurableSet_le ((hf k).comp (measurable_pi_apply k)) measurable_const

private lemma measurable_crossing_indicator (n : ℕ) (a b : ℝ) :
    Measurable (fun y : Fin n → ℝ ↦
      if ∃ k : Fin n, ((k.val + 1 : ℝ) / n) > a * y k + b then (n.factorial : ℝ) else 0) :=
  Measurable.ite
    (measurableSet_exists_coord_lt (fun _ t ↦ a * t + b)
      (fun _ ↦ (measurable_const.mul measurable_id).add_const b) (fun k ↦ (k.val + 1 : ℝ) / n))
    measurable_const measurable_const

private lemma abs_crossing_indicator_le (n : ℕ) (a b : ℝ) (y : Fin n → ℝ) :
    |if ∃ k : Fin n, ((k.val + 1 : ℝ) / n) > a * y k + b then (n.factorial : ℝ) else 0| ≤
      (n.factorial : ℝ) := by
  split_ifs <;> simp

private lemma integral_orderedOpenCube_crossing_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    (∫ y in orderedOpenCube n 1,
      if ∃ k : Fin n, ((k.val + 1 : ℝ) / n) > a * y k + b then (n.factorial : ℝ) else 0) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ite_eq_right fun ⟨k, hk⟩ ↦ ?_
  have hk_le : ((k.val + 1 : ℝ) / n) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast k.isLt
  nlinarith [(hy.2 k).1]

private lemma setIntegral_Ioo_split_at {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1))
    {x₀ : ℝ} (hx₀_pos : 0 < x₀) (hx₀_le : x₀ ≤ 1) :
    (∫ x in Set.Ioo (0 : ℝ) 1, g x) =
      (∫ x in Set.Ioo (0 : ℝ) x₀, g x) + (∫ x in Set.Ioo x₀ 1, g x) := by
  have hae : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] Set.Ioo 0 x₀ ∪ Set.Ioo x₀ 1 := by
    refine ae_iff.mpr (measure_mono_null (t := {x₀}) (fun x hx ↦ ?_) volume_singleton)
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union] at hx
    by_contra hx_ne; apply hx
    rcases lt_trichotomy x x₀ with hlt | rfl | hgt
    · exact ⟨fun h ↦ Or.inl ⟨h.1, hlt⟩, fun h ↦ h.elim (fun h ↦ ⟨h.1, hlt.trans_le hx₀_le⟩)
        (fun h ↦ False.elim (lt_asymm hlt h.1))⟩
    · exact False.elim (hx_ne rfl)
    · exact ⟨fun h ↦ Or.inr ⟨hgt, h.2⟩, fun h ↦ h.elim (fun h ↦ False.elim (lt_asymm hgt h.2))
        (fun h ↦ ⟨hx₀_pos.trans hgt, h.2⟩)⟩
  rw [setIntegral_congr_set hae,
    setIntegral_union (Set.Ioo_disjoint_Ioo.mpr ((min_le_left x₀ 1).trans (le_max_right 0 x₀)))
      measurableSet_Ioo (hg.mono_set (Set.Ioo_subset_Ioo_right hx₀_le))
      (hg.mono_set (Set.Ioo_subset_Ioo_left hx₀_pos.le))]

private lemma integral_orderedOpenCube_crossing_one {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a + b) :
    (∫ y in orderedOpenCube 1 1,
      if ∃ k : Fin 1, ((k.val + 1 : ℝ) / (1 : ℕ)) > a * y k + b
      then ((1 : ℕ).factorial : ℝ) else 0) =
      if 1 ≤ b then 0 else birnbaumTingeyGeneralized 1 a b := by
  by_cases hb1 : 1 ≤ b
  · simp only [hb1, ↓reduceIte]; exact integral_orderedOpenCube_crossing_of_one_le le_rfl ha hb1
  · simp only [hb1, ↓reduceIte]
    have hb_lt : b < 1 := lt_of_not_ge hb1
    set e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he : MeasurePreserving e.symm (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hpre : e.symm ⁻¹' orderedOpenCube 1 1 = Set.Ioo (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_preimage, mem_orderedOpenCube_iff, Set.mem_Ioo]
      exact ⟨fun h ↦ h.2 0, fun ht ↦ ⟨fun i j hij ↦
        False.elim (hij.ne (Subsingleton.elim i j)), fun i ↦ by simpa [e] using ht⟩⟩
    rw [← he.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre]
    have hint_eq : ∀ t : ℝ,
        (if ∃ k : Fin 1, ((k.val + 1 : ℝ) / (1 : ℕ)) > a * e.symm t k + b
         then ((1 : ℕ).factorial : ℝ) else 0) =
        (Set.Iio ((1 - b) / a)).indicator (fun _ ↦ (1 : ℝ)) t := by
      intro t; simp_rw [show ∀ k : Fin 1, e.symm t k = t from fun k ↦ by simp [e]]
      have hex : (∃ k : Fin 1, ((k.val + 1 : ℝ) / (1 : ℕ)) > a * t + b) ↔ t < (1 - b) / a := by
        rw [Fin.exists_fin_one, lt_div_iff₀ ha]; norm_num; constructor <;> intro h <;> linarith
      by_cases ht : t < (1 - b) / a
      · rw [indicator_of_mem ht]; split_ifs with h <;> [simp; exact absurd (hex.mpr ht) h]
      · rw [indicator_of_notMem ht]; split_ifs with h <;> [exact absurd (hex.mp h) ht; rfl]
    simp_rw [hint_eq]
    rw [setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real]
    have hx₀_pos : 0 < (1 - b) / a := div_pos (sub_pos.mpr hb_lt) ha
    have hx₀_le : (1 - b) / a ≤ 1 := (div_le_one ha).mpr (by linarith)
    have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio ((1 - b) / a) = Set.Ioo 0 ((1 - b) / a) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_le hx₀_le⟩, h.2⟩⟩
    rw [hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hx₀_pos).le, sub_zero,
      birnbaumTingeyGeneralized_def, pow_one]
    have hsum0 : ∑ j ∈ (Finset.range 2).filter (fun j : ℕ ↦ 0 < j ∧ (j : ℝ) ≤ (1 : ℕ) * (1 - b)),
        (Nat.choose 1 j : ℝ) * ((a + b - 1) / a) * ((a + b - 1 + (j : ℝ) / (1 : ℕ)) / a) ^ (j - 1) *
          ((1 - (j : ℝ) / (1 : ℕ) - b) / a) ^ (1 - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_mem := Finset.mem_filter.mp hj
      have hj_eq : j = 1 := by
        have : j < 2 := Finset.mem_range.mp hj_mem.1
        omega
      subst hj_eq; linarith [show (1 : ℝ) ≤ 1 - b by simpa using hj_mem.2.2]
    rw [hsum0, add_zero]

private lemma integral_orderedOpenCube_crossing_succ {n : ℕ} (hn : 1 ≤ n)
    (ih : ∀ {a b : ℝ}, 0 < a → 0 < b → 1 ≤ a + b →
      (∫ y in orderedOpenCube n 1,
        if ∃ k : Fin n, ((k.val + 1 : ℝ) / n) > a * y k + b then (n.factorial : ℝ) else 0) =
        if 1 ≤ b then 0 else birnbaumTingeyGeneralized n a b)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a + b) :
    (∫ y in orderedOpenCube (n + 1) 1,
      if ∃ k : Fin (n + 1), ((k.val + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) > a * y k + b
      then ((n + 1).factorial : ℝ) else 0) =
      if 1 ≤ b then 0 else birnbaumTingeyGeneralized (n + 1) a b := by
  by_cases hb1 : 1 ≤ b
  · simp only [hb1, ↓reduceIte]; exact integral_orderedOpenCube_crossing_of_one_le (by omega) ha hb1
  · simp only [hb1, ↓reduceIte]
    have hb_lt : b < 1 := lt_of_not_ge hb1
    set x₀ : ℝ := (1 - b) / a
    have hx₀_pos : 0 < x₀ := div_pos (sub_pos.mpr hb_lt) ha
    have hx₀_le : x₀ ≤ 1 := (div_le_one ha).mpr (by linarith)
    let F : (Fin (n + 1) → ℝ) → ℝ := fun y ↦
      if ∃ k : Fin (n + 1), ((k.val + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) > a * y k + b
      then ((n + 1).factorial : ℝ) else 0
    obtain ⟨hg_int, hslice⟩ := integral_orderedOpenCube_succ_and_integrable F
      (measurable_crossing_indicator (n + 1) a b) (abs_crossing_indicator_le (n + 1) a b)
    rw [hslice, setIntegral_Ioo_split_at hg_int hx₀_pos hx₀_le]
    have hpiece1 : (∫ x in Set.Ioo (0 : ℝ) x₀,
          ∫ w in orderedOpenCube n x, F ((Fin.last n).insertNth x w)) = x₀ ^ (n + 1) := by
      have hslice1 : ∀ x ∈ Set.Ioo (0 : ℝ) x₀,
          (∫ w in orderedOpenCube n x, F ((Fin.last n).insertNth x w)) = (n + 1 : ℝ) * x ^ n := by
        intro x hx
        have haxb : 1 > a * x + b := (lt_div_iff₀ ha).mp hx.2 |> fun h ↦ by linarith
        have hF_const : ∀ w : Fin n → ℝ,
            F ((Fin.last n).insertNth x w) = ((n + 1).factorial : ℝ) := fun w ↦ by
          dsimp only [F]; split_ifs with h
          · rfl
          · exfalso; apply h; refine ⟨Fin.last n, ?_⟩
            rw [Fin.insertNth_apply_same, Fin.val_last]; push_cast
            rw [div_self (by positivity : (n : ℝ) + 1 ≠ 0)]; exact haxb
        simp_rw [hF_const]
        rw [integral_orderedOpenCube_smul hx.1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one, integral_const_mul, integral_orderedOpenCube_factorial n]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hslice1,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx₀_pos.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ by simpa using hasDerivAt_pow (n + 1) x)
          (Continuous.intervalIntegrable (by fun_prop) 0 x₀)]
      simp
    have hpiece2 : (∫ x in Set.Ioo x₀ 1,
          ∫ w in orderedOpenCube n x, F ((Fin.last n).insertNth x w)) =
        ∫ x in Set.Ioo x₀ 1, (n + 1 : ℝ) * x ^ n *
          (if 1 ≤ ((n + 1 : ℝ) / n) * b then 0
           else birnbaumTingeyGeneralized n (((n + 1 : ℝ) / n) * a * x)
             (((n + 1 : ℝ) / n) * b)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx_pos : 0 < x := hx₀_pos.trans hx.1
      have haxb_le : 1 ≤ a * x + b := (div_lt_iff₀ ha).mp hx.1 |> fun h ↦ by linarith
      have hF_eq : ∀ w : Fin n → ℝ, F ((Fin.last n).insertNth x w) = (n + 1 : ℝ) *
          (if ∃ k' : Fin n, ((k'.val + 1 : ℝ) / n) >
              (((n + 1 : ℝ) / n) * a * x) * (x⁻¹ * w k') + (((n + 1 : ℝ) / n) * b)
           then (n.factorial : ℝ) else 0) := by
        intro w; let y : Fin (n + 1) → ℝ := (Fin.last n).insertNth x w
        have hex_iff : (∃ k : Fin (n + 1),
            ((k.val + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) > a * y k + b) ↔
            (∃ k' : Fin n, ((k'.val + 1 : ℝ) / n) >
              (((n + 1 : ℝ) / n) * a * x) * (x⁻¹ * w k') + (((n + 1 : ℝ) / n) * b)) := by
          rw [Fin.exists_fin_succ']
          have hlast : ¬ (((Fin.last n).val + 1 : ℝ) / ((n + 1 : ℕ) : ℝ) >
              a * y (Fin.last n) + b) := by
            rw [show y (Fin.last n) = x by simp [y], Fin.val_last]; push_cast
            rw [div_self (by positivity : (n : ℝ) + 1 ≠ 0)]; linarith
          simp only [hlast, or_false]; refine exists_congr fun k' ↦ ?_
          rw [Fin.val_castSucc, show y (Fin.castSucc k') = w k' by simp [y]]; push_cast
          rw [show ((k'.val + 1 : ℝ) / n) =
              ((k'.val + 1 : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / n) by field_simp,
            show (((n + 1 : ℝ) / n) * a * x) * (x⁻¹ * w k') + (((n + 1 : ℝ) / n) * b) =
              (a * w k' + b) * (((n : ℝ) + 1) / n) by field_simp]
          exact (mul_lt_mul_iff_left₀ (div_pos (by positivity) (Nat.cast_pos.mpr hn) :
            0 < ((n : ℝ) + 1) / n)).symm
        dsimp only [F]; split_ifs with h1 h2 h2
        · simp [Nat.factorial_succ]
        · exact absurd (hex_iff.mp h1) h2
        · exact absurd (hex_iff.mpr h2) h1
        · simp
      simp_rw [hF_eq]; rw [integral_orderedOpenCube_smul hx_pos, integral_const_mul]
      simp_rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hx_pos.ne']
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [ih (mul_pos (mul_pos (div_pos hn1 hn0) ha) hx_pos) (mul_pos (div_pos hn1 hn0) hb)
          (by have := mul_le_mul ((one_le_div hn0).mpr (by linarith)) haxb_le (by norm_num)
                (div_pos hn1 hn0).le
              linarith)]; ring
    rw [hpiece1, hpiece2, birnbaumTingeyGeneralized_succ_eq_integral hn ha hb_lt hab]

/-- **Birnbaum–Tingey ordered-simplex linear-crossing integral**: for every sample size `n ≥ 1`
and linear parameters `a > 0`, `b > 0` with `a + b ≥ 1`, integrating the `n!`-weighted indicator
of the crossing event `∃ k : Fin n, (k + 1 : ℝ) / n > a * y k + b` over the strictly increasing
open unit cube `{y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 1}` yields
`if 1 ≤ b then 0 else birnbaumTingeyGeneralized n a b`. -/
theorem integral_orderedOpenCube_crossing {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : 1 ≤ a + b) :
    (∫ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 1},
      if ∃ k : Fin n, ((k.val + 1 : ℝ) / n) > a * y k + b then (n.factorial : ℝ) else 0) =
      if 1 ≤ b then 0 else birnbaumTingeyGeneralized n a b := by
  rw [← orderedOpenCube_def]
  induction n, hn using Nat.le_induction generalizing a b with
  | base => exact integral_orderedOpenCube_crossing_one ha hb hab
  | succ n hn ih => exact integral_orderedOpenCube_crossing_succ hn ih ha hb hab

end OrderedCube

/-! ### 3. Empirical CDF Boundary-Crossing Probability -/

section EmpiricalCdfBridge

private lemma exists_card_filter_div_rel_iff {n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → ℝ) {η : ℝ} (hη : 0 < η) (R : ℝ → ℝ → Prop)
    (hR_pos : ∀ {x y : ℝ}, R x y → 0 < x → 0 < y)
    (hR_le : ∀ {x y z : ℝ}, R x y → y ≤ z → R x z)
    (hR_trans_le : ∀ {x y z : ℝ}, x ≤ y → R y z → R x z)
    (hR_lt_one : ∀ {x y : ℝ}, R (x + η) y → y ≤ 1 → x ≤ 1) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1,
      R (t + η) (((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n)) ↔
      ∃ k : Fin n, R (max 0 (TauCeti.orderStatistic k u) + η) ((k.val + 1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · rintro ⟨t, ht, hrel⟩
    set m : ℕ := (Finset.univ.filter fun i ↦ u i ≤ t).card
    have hm_pos : 0 < m := by
      have hdiv_pos : 0 < ((m : ℕ) : ℝ) / n := hR_pos hrel (by linarith [ht.1])
      by_contra hm0; have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0; simp [hm_eq] at hdiv_pos
    have hm_le : m ≤ n := by
      simpa [m] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ u i ≤ t)
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    have hord : TauCeti.orderStatistic ⟨m - 1, by omega⟩ u ≤ t := by
      rw [TauCeti.orderStatistic_le_iff]; exact Nat.sub_lt hm_pos Nat.one_pos
    have hcast : (((⟨m - 1, by omega⟩ : Fin n).val + 1 : ℝ) / n) = ((m : ℕ) : ℝ) / n := by
      dsimp only; rw [Nat.cast_sub hm_pos, Nat.cast_one, sub_add_cancel]
    rw [hcast]; exact hR_trans_le (by gcongr; exact max_le ht.1 hord) hrel
  · rintro ⟨k, hrel⟩
    have hk_le : ((k.val + 1 : ℝ) / n) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast k.isLt
    refine ⟨max 0 (TauCeti.orderStatistic k u), ⟨le_max_left _ _, hR_lt_one hrel hk_le⟩, ?_⟩
    have hord : TauCeti.orderStatistic k u ≤ max 0 (TauCeti.orderStatistic k u) := le_max_right _ _
    rw [TauCeti.orderStatistic_le_iff] at hord
    exact hR_le hrel (div_le_div_of_nonneg_right (by exact_mod_cast hord) hn_pos.le)

private lemma volume_setOf_exists_coord_eq_zero (n : ℕ) (c : Fin n → ℝ) :
    volume {y : Fin n → ℝ | ∃ k : Fin n, y k = c k} = 0 := by
  rw [Set.ofPred_exists]; refine measure_iUnion_null fun k ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have he : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have hpre : {y : Fin (m + 1) → ℝ | y k = c k} = e ⁻¹' ({c k} ×ˢ Set.univ) := by
    ext y; simp [e, MeasurableEquiv.piFinSuccAbove_apply]
  rw [hpre, he.measure_preimage
      ((MeasurableSet.singleton _).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, volume_singleton, zero_mul]

private lemma measureReal_pi_uniform_order_event {n : ℕ}
    (η : ℝ) (B : Set (Fin n → ℝ)) (hBm : MeasurableSet B)
    (hB_eq : ∀ y ∈ orderedOpenCube n 1,
      (y ∈ B) ↔ (∃ k : Fin n, ((k.val + 1 : ℝ) / n) > 1 * y k + η)) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      ((fun u i ↦ TauCeti.orderStatistic i u) ⁻¹' B)).toReal =
      ∫ y in orderedOpenCube n 1,
        if ∃ k : Fin n, ((k.val + 1 : ℝ) / n) > 1 * y k + η then (n.factorial : ℝ) else 0 := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  let sortMap : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  have hsort : Measurable sortMap := Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  have hmeas : P (sortMap ⁻¹' B) =
      ∫⁻ y in orderedOpenCube n 1, B.indicator (fun _ ↦ (n.factorial : ℝ≥0∞)) y := by
    rw [← Measure.map_apply hsort hBm, TauCeti.Probability.map_orderStatistics_pi_uniformMeasure n,
      withDensity_apply _ hBm, ← lintegral_indicator hBm, ← orderedOpenCube_def,
      ← lintegral_indicator (measurableSet_orderedOpenCube n 1)]
    refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ orderedOpenCube n 1 <;> by_cases hyB : y ∈ B <;> simp [hy, hyB]
  have hcongr : (∫⁻ y in orderedOpenCube n 1, B.indicator (fun _ ↦ (n.factorial : ℝ≥0∞)) y) =
      ∫⁻ y in orderedOpenCube n 1, ENNReal.ofReal
        (if ∃ k : Fin n, ((k.val + 1 : ℝ) / n) > 1 * y k + η then (n.factorial : ℝ) else 0) := by
    refine setLIntegral_congr_fun (measurableSet_orderedOpenCube n 1) (fun y hy ↦ ?_)
    by_cases hyB : y ∈ B
    · rw [indicator_of_mem hyB]; split_ifs with h <;> [simp; exact absurd ((hB_eq y hy).mp hyB) h]
    · rw [indicator_of_notMem hyB]
      split_ifs with h <;> [exact absurd ((hB_eq y hy).mpr h) hyB; simp]
  rw [hmeas, hcongr, ← ofReal_integral_eq_lintegral_ofReal (IntegrableOn.of_bound
        (lt_of_le_of_lt (volume_orderedOpenCube_le_one n) ENNReal.one_lt_top)
        (measurable_crossing_indicator n 1 η).aestronglyMeasurable
        (n.factorial : ℝ) (ae_of_all _ (abs_crossing_indicator_le n 1 η)))
      (ae_of_all _ fun y ↦ by dsimp only; split_ifs <;> positivity), ENNReal.toReal_ofReal]
  exact setIntegral_nonneg (measurableSet_orderedOpenCube n 1) fun y _ ↦ by split_ifs <;> positivity

private def orderCrossingGt (n : ℕ) (η : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ k : Fin n, ((k.val + 1 : ℝ) / n) > max 0 (y k) + η}

private def orderCrossingGe (n : ℕ) (η : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ k : Fin n, ((k.val + 1 : ℝ) / n) ≥ max 0 (y k) + η}

private lemma measurableSet_orderCrossingGt (n : ℕ) (η : ℝ) : MeasurableSet (orderCrossingGt n η) :=
  measurableSet_exists_coord_lt (fun _ t ↦ max 0 t + η)
    (fun _ ↦ (measurable_const.max measurable_id).add_const η) (fun k ↦ (k.val + 1 : ℝ) / n)

private lemma measurableSet_orderCrossingGe (n : ℕ) (η : ℝ) : MeasurableSet (orderCrossingGe n η) :=
  measurableSet_exists_coord_le (fun _ t ↦ max 0 t + η)
    (fun _ ↦ (measurable_const.max measurable_id).add_const η) (fun k ↦ (k.val + 1 : ℝ) / n)

private lemma preimage_orderCrossingGt {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    (fun u i ↦ TauCeti.orderStatistic i u) ⁻¹' orderCrossingGt n η =
      {u : Fin n → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η} := by
  ext u; exact (exists_card_filter_div_rel_iff hn u hη (· < ·)
    (fun h h0 ↦ h0.trans h) (fun h1 h2 ↦ lt_of_lt_of_le h1 h2)
    (fun h1 h2 ↦ lt_of_le_of_lt h1 h2) (fun h1 h2 ↦ by linarith)).symm

private lemma preimage_orderCrossingGe {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    (fun u i ↦ TauCeti.orderStatistic i u) ⁻¹' orderCrossingGe n η =
      {u : Fin n → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n ≥ t + η} := by
  ext u; exact (exists_card_filter_div_rel_iff hn u hη (· ≤ ·)
    (fun h h0 ↦ h0.trans_le h) (fun h1 h2 ↦ h1.trans h2)
    (fun h1 h2 ↦ h1.trans h2) (fun h1 h2 ↦ by linarith)).symm

/-- **Birnbaum–Tingey exact boundary-crossing theorem**: for any sample size `n ≥ 1` and
shift `0 < η < 1`, under i.i.d. `uniformMeasure 0 1` coordinates, the probability that the
empirical distribution function exceeds `t + η` for some `t ∈ [0, 1]` equals
`birnbaumTingeyExact n η`. -/
theorem measureReal_exists_empiricalCdf_gt_id_add {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η}).toReal =
      birnbaumTingeyExact n η := by
  rw [← preimage_orderCrossingGt hn hη₀, measureReal_pi_uniform_order_event η _
      (measurableSet_orderCrossingGt n η) (fun y hy ↦ exists_congr fun k ↦ by
        rw [max_eq_right (hy.2 k).1.le, one_mul])]
  have hcross := integral_orderedOpenCube_crossing hn zero_lt_one hη₀ (by linarith)
  rw [← orderedOpenCube_def] at hcross
  rw [hcross, ite_eq_right (fun h ↦ absurd h (not_le.mpr hη₁)), birnbaumTingeyExact_def]

/-- Exact Birnbaum–Tingey crossing probability for all positive shifts `η > 0`, vanishing for
`η ≥ 1`. -/
theorem measureReal_exists_empiricalCdf_gt_id_add_of_pos {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη : 0 < η) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η}).toReal =
      if 1 ≤ η then 0 else birnbaumTingeyExact n η := by
  by_cases hη₁ : 1 ≤ η
  · simp only [hη₁, ↓reduceIte]
    have hemp : {u : Fin n → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht hgt
      have hcard_le : ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hn)]
        exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n))
          (fun i ↦ u i ≤ t)).trans (by simp)
      linarith [ht.1]
    rw [hemp, measure_empty, ENNReal.toReal_zero]
  · simp only [hη₁, ↓reduceIte]
    exact measureReal_exists_empiricalCdf_gt_id_add hn hη (lt_of_not_ge hη₁)

/-- Universal Birnbaum–Tingey upper bound for all `η > 0` (using the zero cutoff for `η ≥ 1`). -/
theorem measureReal_exists_empiricalCdf_gt_id_add_le {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η}).toReal ≤
      if 1 ≤ η then 0 else birnbaumTingeyExact n η :=
  (measureReal_exists_empiricalCdf_gt_id_add_of_pos hn hη).le

/-- Birnbaum–Tingey upper bound for `0 < η ≤ 1`. -/
theorem measureReal_exists_empiricalCdf_gt_id_add_le_of_le_one {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η}).toReal ≤
      birnbaumTingeyExact n η := by
  rcases hη₁.eq_or_lt with rfl | hlt
  · rw [measureReal_exists_empiricalCdf_gt_id_add_of_pos hn zero_lt_one]
    simp only [le_rfl, ↓reduceIte, birnbaumTingeyExact_eq, sub_self]
    rw [zero_pow (by omega), Finset.sum_eq_zero (fun j hj ↦ by
      have hj_mem := Finset.mem_filter.mp hj
      linarith [show (j : ℝ) ≤ 0 by simpa using hj_mem.2.2,
        show (0 : ℝ) < j from Nat.cast_pos.mpr hj_mem.2.1]), add_zero]
  · exact (measureReal_exists_empiricalCdf_gt_id_add hn hη₀ hlt).le

private lemma measureReal_pi_uniform_ge_eq_gt {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n ≥ t + η}).toReal =
      ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
        {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
          ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η}).toReal := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
  let sortMap : (Fin n → ℝ) → (Fin n → ℝ) := fun x i ↦ TauCeti.orderStatistic i x
  have hsort : Measurable sortMap := Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  have hnull : P (sortMap ⁻¹' (orderCrossingGe n η \ orderCrossingGt n η)) = 0 := by
    have hm_diff := (measurableSet_orderCrossingGe n η).diff (measurableSet_orderCrossingGt n η)
    rw [← Measure.map_apply hsort hm_diff,
      TauCeti.Probability.map_orderStatistics_pi_uniformMeasure n,
      withDensity_apply _ hm_diff, ← lintegral_indicator hm_diff, ← orderedOpenCube_def]
    let N : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∃ k : Fin n, y k = ((k.val + 1 : ℝ) / n) - η}
    have hNm : MeasurableSet N := by
      rw [show N = ⋃ k : Fin n, {y : Fin n → ℝ | y k = ((k.val + 1 : ℝ) / n) - η} by
        ext y; simp [N]]
      exact MeasurableSet.iUnion fun k ↦
        measurableSet_eq_fun (measurable_pi_apply k) measurable_const
    refine nonpos_iff_eq_zero.mp ((lintegral_mono (g := N.indicator fun _ ↦ (n.factorial : ℝ≥0∞))
        fun y ↦ ?_).trans_eq ?_)
    · by_cases h2 : y ∈ orderCrossingGe n η \ orderCrossingGt n η
      · by_cases h1 : y ∈ orderedOpenCube n 1
        · have hN : y ∈ N := by
            obtain ⟨k, hk⟩ := h2.1; have hle := (not_exists.mp h2.2) k
            rw [max_eq_right (h1.2 k).1.le] at hk hle; exact ⟨k, by linarith⟩
          rw [indicator_of_mem h2, indicator_of_mem h1, indicator_of_mem hN]
        · rw [indicator_of_mem h2, indicator_of_notMem h1]; exact bot_le
      · rw [indicator_of_notMem h2]; exact bot_le
    · rw [lintegral_indicator hNm, lintegral_const, Measure.restrict_apply_univ,
        volume_setOf_exists_coord_eq_zero, mul_zero]
  have hmeas_eq : P (sortMap ⁻¹' orderCrossingGe n η) = P (sortMap ⁻¹' orderCrossingGt n η) :=
    le_antisymm ((measure_mono (t := sortMap ⁻¹' orderCrossingGt n η ∪
        sortMap ⁻¹' (orderCrossingGe n η \ orderCrossingGt n η)) fun u hu ↦ by
      by_cases h : sortMap u ∈ orderCrossingGt n η
      · exact Or.inl h
      · exact Or.inr ⟨hu, h⟩).trans
      ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
      (measure_mono (Set.preimage_mono fun y ⟨k, hk⟩ ↦ ⟨k, hk.le⟩))
  rw [← preimage_orderCrossingGe hn hη, ← preimage_orderCrossingGt hn hη, hmeas_eq]

/-- Non-strict (`≥`) Birnbaum–Tingey crossing probability for all positive shifts `η > 0`. -/
theorem measureReal_exists_empiricalCdf_ge_id_add_of_pos {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n ≥ t + η}).toReal =
      if 1 ≤ η then 0 else birnbaumTingeyExact n η := by
  rw [measureReal_pi_uniform_ge_eq_gt hn hη, measureReal_exists_empiricalCdf_gt_id_add_of_pos hn hη]

/-- Non-strict (`≥`) Birnbaum–Tingey exact boundary-crossing theorem for `0 < η < 1`. -/
theorem measureReal_exists_empiricalCdf_ge_id_add {n : ℕ} (hn : 1 ≤ n)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n ≥ t + η}).toReal =
      birnbaumTingeyExact n η := by
  rw [measureReal_pi_uniform_ge_eq_gt hn hη₀, measureReal_exists_empiricalCdf_gt_id_add hn hη₀ hη₁]

/-- Non-strict (`≥`) universal Birnbaum–Tingey upper bound for all `η > 0`. -/
theorem measureReal_exists_empiricalCdf_ge_id_add_le {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n ≥ t + η}).toReal ≤
      if 1 ≤ η then 0 else birnbaumTingeyExact n η :=
  (measureReal_exists_empiricalCdf_ge_id_add_of_pos hn hη).le

end EmpiricalCdfBridge

end ProbabilityTheory
