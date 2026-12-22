/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.SpecialFunctions.SimplexBeta.Basic
import PaperLib.LinearAlgebra.Determinant.Cauchy
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Dixon's Interlacing Integral and Selberg's Integral

This module proves **Dixon's interlacing integral** and **Selberg's integral** under standard Lean
axioms via G. W. Anderson's Lagrange-interpolation and Cauchy-determinant diffeomorphism onto
$(0, \infty)^n$. For strictly increasing nodes $a_0 < \dots < a_n$, the weight ratios
$\Psi_j(y) = \Phi_j(y) / \Phi_n(y)$ map $U(a) = \prod_{i=0}^{n-1} (a_i, a_{i+1})$ onto
$(0, \infty)^n$, pulling `Real.simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum` back to Dixon's
integral via `Matrix.det_cauchySubMatrix`. Applying Tonelli's theorem to Anderson's interlacing
kernel gives the dimension recurrence for Selberg's integral when $c > 0$, while $c = 0$ reduces
to product-measure Beta factorization.

## Main declarations

* `Real.beta_eq_Gamma_mul_div`, `Real.integrableOn_Ioo_rpow_one_sub_rpow`,
  `Real.integrableOn_Icc_rpow_one_sub_rpow`, `Real.integral_Ioo_rpow_one_sub_rpow`,
  `Real.integral_Icc_rpow_one_sub_rpow`: real Beta-to-Gamma identity and $(0, 1)$ / $[0, 1]$
  Lebesgue integral bridges.
* `Real.dixonInterlacingBox`, `Real.dixonIntegrand`, `Real.dixon_lintegral`,
  `Real.integrableOn_dixon`, `Real.dixon_integral`: Dixon's interlacing integral.
* `Real.integrableOn_selberg_Icc`, `Real.selberg_integral_Icc`, `Real.selberg_integral_pi_Icc`:
  integrability and Gamma-product evaluation of Selberg's integral on $[0, 1]^M$.
* `Real.selberg_integral_two_one_one_one`, `Real.selberg_integral_three_one_one_one`,
  `Real.not_integrableOn_selberg_Icc_of_nonpos_left`: concrete witnesses and endpoint sharpness.

## References

* Christopher D. Sinclair, Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles:
  Beta an Even Square Integer*, arXiv:2509.05487 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators ENNReal Nat

namespace Real

/-! ### One-dimensional real Beta integral bridges -/

/-- For positive real shape parameters `a` and `b`, `ProbabilityTheory.beta a b` equals the
Gamma quotient `Gamma a * Gamma b / Gamma (a + b)`. -/
theorem beta_eq_Gamma_mul_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Gamma a * Gamma b / Gamma (a + b) := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

/-- The real Beta integrand `x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)` is integrable on `(0, 1)`
for `0 < a` and `0 < b`. -/
theorem integrableOn_Ioo_rpow_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo (0 : ℝ) 1) :=
  TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, hb⟩

/-- The real Beta integrand `x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)` is integrable on `[0, 1]`
for `0 < a` and `0 < b`. -/
theorem integrableOn_Icc_rpow_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) (Icc (0 : ℝ) 1) :=
  (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp (integrableOn_Ioo_rpow_one_sub_rpow ha hb)

/-- The Lebesgue integral of `x ^ (a - 1) * (1 - x) ^ (b - 1)` over `(0, 1)` equals
`ProbabilityTheory.beta a b` when `0 < a` and `0 < b`. -/
theorem integral_Ioo_rpow_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) = ProbabilityTheory.beta a b := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb

/-- The Lebesgue integral of `x ^ (a - 1) * (1 - x) ^ (b - 1)` over `[0, 1]` equals
`ProbabilityTheory.beta a b` when `0 < a` and `0 < b`. -/
theorem integral_Icc_rpow_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Icc (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) = ProbabilityTheory.beta a b := by
  rw [integral_Icc_eq_integral_Ioo, integral_Ioo_rpow_one_sub_rpow ha hb]

/-! ### Dixon's interlacing domain and integrand -/

/-- The open interlacing box $\prod_{i=0}^{n-1} (a_i, a_{i+1}) \subset \mathbb{R}^n$ associated
with a node vector `a : Fin (n + 1) → ℝ`. -/
def dixonInterlacingBox {n : ℕ} (a : Fin (n + 1) → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i : Fin n ↦ Ioo (a i.castSucc) (a i.succ)

/-- Definitional unfolding of `Real.dixonInterlacingBox`. -/
theorem dixonInterlacingBox_def {n : ℕ} (a : Fin (n + 1) → ℝ) :
    dixonInterlacingBox a = Set.pi Set.univ fun i : Fin n ↦ Ioo (a i.castSucc) (a i.succ) := by
  rfl

@[simp, grind =]
theorem mem_dixonInterlacingBox_iff {n : ℕ} {a : Fin (n + 1) → ℝ} {y : Fin n → ℝ} :
    y ∈ dixonInterlacingBox a ↔ ∀ i : Fin n, a i.castSucc < y i ∧ y i < a i.succ := by
  simp [dixonInterlacingBox]

private lemma measurableSet_dixonInterlacingBox {n : ℕ} (a : Fin (n + 1) → ℝ) :
    MeasurableSet (dixonInterlacingBox a) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- The integrand of Dixon's interlacing integral at nodes `a : Fin (n + 1) → ℝ` and exponent
parameters `s : Fin (n + 1) → ℝ`. -/
noncomputable def dixonIntegrand {n : ℕ} (a s : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  (∏ m : Fin (n + 1), (∏ i : Fin n, |y i - a m|) ^ (s m - 1)) *
    (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, |y k - y i|)

/-- Definitional unfolding of `Real.dixonIntegrand`. -/
theorem dixonIntegrand_def {n : ℕ} (a s : Fin (n + 1) → ℝ) :
    dixonIntegrand a s = fun y : Fin n → ℝ ↦
      (∏ m : Fin (n + 1), (∏ i : Fin n, |y i - a m|) ^ (s m - 1)) *
        (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, |y k - y i|) := by rfl

@[simp, grind =]
theorem dixonIntegrand_apply {n : ℕ} (a s : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    dixonIntegrand a s y =
      (∏ m : Fin (n + 1), (∏ i : Fin n, |y i - a m|) ^ (s m - 1)) *
        (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, |y k - y i|) := by rfl

/-- Normalization of `Real.dixonIntegrand` for `n = 0`. -/
theorem dixonIntegrand_zero (a s : Fin 1 → ℝ) (y : Fin 0 → ℝ) :
    dixonIntegrand a s y = 1 := by simp [dixonIntegrand]

/-! ### Finite-product index helpers -/

private lemma prod_erase_eq_Iio_mul_Ioi {N : ℕ} {M : Type*} [CommMonoid M]
    (j : Fin N) (f : Fin N → M) :
    ∏ k ∈ Finset.univ.erase j, f k = (∏ k ∈ Finset.Iio j, f k) * ∏ k ∈ Finset.Ioi j, f k := by
  have hu : (Finset.univ.erase j : Finset (Fin N)) = Finset.Iio j ∪ Finset.Ioi j := by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  rw [hu, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2))]

private lemma prod_Ioi_zero {N : ℕ} {M : Type*} [CommMonoid M] (g : Fin (N + 1) → M) :
    ∏ l ∈ Finset.Ioi (0 : Fin (N + 1)), g l = ∏ k : Fin N, g k.succ := by
  symm; refine Finset.prod_nbij Fin.succ (fun k _ ↦ Finset.mem_Ioi.mpr (Fin.succ_pos k))
    (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun l hl ↦ ?_) fun _ _ ↦ rfl
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · exact absurd (Finset.mem_Ioi.mp hl) (lt_irrefl 0)
  · exact ⟨k, Finset.mem_univ k, rfl⟩

private lemma prod_Ioi_succ {N : ℕ} {M : Type*} [CommMonoid M] (i : Fin N) (g : Fin (N + 1) → M) :
    ∏ l ∈ Finset.Ioi i.succ, g l = ∏ j ∈ Finset.Ioi i, g j.succ := by
  symm; refine Finset.prod_nbij Fin.succ
    (fun j hj ↦ Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)))
    (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun l hl ↦ ?_) fun _ _ ↦ rfl
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
  · exact absurd (Finset.mem_Ioi.mp hl) (Fin.not_lt_zero _)
  · exact ⟨j, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp (Finset.mem_Ioi.mp hl)), rfl⟩

private lemma prod_Ioi_castSucc {N : ℕ} {M : Type*} [CommMonoid M] (i : Fin N)
    (g : Fin (N + 1) → M) :
    ∏ l ∈ Finset.Ioi i.castSucc, g l = g (Fin.last N) * ∏ j ∈ Finset.Ioi i, g j.castSucc := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_Ioi.mpr (Fin.castSucc_lt_last i))]
  congr 1; symm; refine Finset.prod_nbij Fin.castSucc
    (fun k hk ↦ Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last k).ne,
      Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hk))⟩)
    (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) (fun l hl ↦ ?_) fun _ _ ↦ rfl
  rcases Fin.eq_castSucc_or_eq_last l with ⟨k, rfl⟩ | rfl
  · exact ⟨k, Finset.mem_Ioi.mpr
      (Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_Ioi.mp (Finset.mem_of_mem_erase hl))), rfl⟩
  · exact absurd rfl (Finset.ne_of_mem_erase hl)

/-! ### Anderson's Lagrange-interpolation diffeomorphism -/

private noncomputable def nodalPoly {n : ℕ} (y : Fin n → ℝ) : ℝ[X] := ∏ i : Fin n, (X - C (y i))

private lemma nodalPoly_eval {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    (nodalPoly y).eval t = ∏ i : Fin n, (t - y i) := by simp [nodalPoly, eval_prod]

private lemma monic_nodalPoly {n : ℕ} (y : Fin n → ℝ) : (nodalPoly y).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

private lemma natDegree_nodalPoly {n : ℕ} (y : Fin n → ℝ) : (nodalPoly y).natDegree = n := by
  rw [nodalPoly, natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp

private lemma degree_nodalPoly {n : ℕ} (y : Fin n → ℝ) : (nodalPoly y).degree = n := by
  rw [degree_eq_natDegree (Monic.ne_zero (monic_nodalPoly y)), natDegree_nodalPoly]

private noncomputable def lagrangeWeight {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (y : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, (a j - y i)) / (∏ k ∈ Finset.univ.erase j, (a j - a k))

private lemma prod_erase_sub_ne_zero {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (j : Fin (n + 1)) : ∏ k ∈ Finset.univ.erase j, (a j - a k) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hk ↦
    sub_ne_zero.mpr (ha.injective.ne (Finset.ne_of_mem_erase hk).symm)

private lemma prod_erase_eq_prod_succAbove {n : ℕ} {M : Type*} [CommMonoid M]
    (j : Fin (n + 1)) (f : Fin (n + 1) → M) :
    ∏ k ∈ Finset.univ.erase j, f k = ∏ i : Fin n, f (j.succAbove i) := by
  symm; refine Finset.prod_nbij j.succAbove
    (fun i _ ↦ Finset.mem_erase.mpr ⟨j.succAbove_ne i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun k hk ↦ ?_) fun _ _ ↦ rfl
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hk)
  exact ⟨i, Finset.mem_univ i, rfl⟩

private lemma lagrangeWeight_term_pos_and_abs {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a) (j : Fin (n + 1)) (i : Fin n) :
    0 < (a j - y i) / (a j - a (j.succAbove i)) ∧
      (a j - y i) / (a j - a (j.succAbove i)) = |y i - a j| / |a j - a (j.succAbove i)| := by
  have hyi := mem_dixonInterlacingBox_iff.mp hy i
  by_cases hij : i.castSucc < j
  · have hnum : 0 < a j - y i := sub_pos.mpr (lt_of_lt_of_le hyi.2 (ha.monotone hij))
    have hden : 0 < a j - a (j.succAbove i) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hij]; exact sub_pos.mpr (ha hij)
    exact ⟨div_pos hnum hden, by rw [abs_sub_comm (y i) (a j), abs_of_pos hnum, abs_of_pos hden]⟩
  · have hj_le : j ≤ i.castSucc := le_of_not_gt hij
    have hnum : a j - y i < 0 := sub_neg.mpr (lt_of_le_of_lt (ha.monotone hj_le) hyi.1)
    have hden : a j - a (j.succAbove i) < 0 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hj_le]
      exact sub_neg.mpr (ha (lt_of_le_of_lt hj_le i.castSucc_lt_succ))
    exact ⟨div_pos_of_neg_of_neg hnum hden,
      by rw [abs_sub_comm (y i) (a j), abs_of_neg hnum, abs_of_neg hden, neg_div_neg_eq]⟩

private lemma lagrangeWeight_pos {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a) (j : Fin (n + 1)) :
    0 < lagrangeWeight a j y := by
  rw [lagrangeWeight, prod_erase_eq_prod_succAbove, ← Finset.prod_div_distrib]
  exact Finset.prod_pos fun i _ ↦ (lagrangeWeight_term_pos_and_abs ha hy j i).1

private lemma lagrangeWeight_eq_abs {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a) (j : Fin (n + 1)) :
    lagrangeWeight a j y =
      (∏ i : Fin n, |y i - a j|) / (∏ k ∈ Finset.univ.erase j, |a j - a k|) := by
  rw [lagrangeWeight, prod_erase_eq_prod_succAbove j (fun k ↦ a j - a k),
    prod_erase_eq_prod_succAbove j (fun k ↦ |a j - a k|),
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (lagrangeWeight_term_pos_and_abs ha hy j i).2

private lemma coeff_lagrangeBasis_top {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (j : Fin (n + 1)) :
    (Lagrange.basis Finset.univ a j).coeff n =
      (∏ k ∈ Finset.univ.erase j, (a j - a k))⁻¹ := by
  have hinj : Set.InjOn a (Finset.univ : Finset (Fin (n + 1))) := ha.injective.injOn
  have hdeg : (Lagrange.basis Finset.univ a j).natDegree = n := by
    simpa using Lagrange.natDegree_basis hinj (Finset.mem_univ j)
  have hlc : (Lagrange.basis Finset.univ a j).leadingCoeff =
      (Lagrange.basis Finset.univ a j).coeff n := by rw [leadingCoeff, hdeg]
  rw [← hlc, Lagrange.leadingCoeff_basis hinj (Finset.mem_univ j)]

private lemma sum_lagrangeWeight_eq_one {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (y : Fin n → ℝ) : ∑ j : Fin (n + 1), lagrangeWeight a j y = 1 := by
  have hdeg : (nodalPoly y).degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [degree_nodalPoly, Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have hcoeff :=
    congr_arg (fun p : ℝ[X] ↦ p.coeff n) (Lagrange.eq_interpolate ha.injective.injOn hdeg)
  have hlhs : (nodalPoly y).coeff n = 1 := by
    have hm := Monic.coeff_natDegree (monic_nodalPoly y); rwa [natDegree_nodalPoly] at hm
  rw [hlhs, Lagrange.interpolate_apply, finsetSum_coeff] at hcoeff; rw [hcoeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul, coeff_lagrangeBasis_top ha j, nodalPoly_eval, lagrangeWeight, div_eq_mul_inv]

private noncomputable def andersonMap {n : ℕ} (a : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ := fun j ↦ lagrangeWeight a j.castSucc y / lagrangeWeight a (Fin.last n) y

private lemma strictMono_of_mem_dixonInterlacingBox {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : StrictMono a) {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a) : StrictMono y :=
  fun i j hij ↦ (lt_of_lt_of_le (mem_dixonInterlacingBox_iff.mp hy i).2 (ha.monotone hij)).trans
    (mem_dixonInterlacingBox_iff.mp hy j).1

private lemma one_add_sum_andersonMap {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a) :
    1 + ∑ j : Fin n, andersonMap a y j = (lagrangeWeight a (Fin.last n) y)⁻¹ := by
  have hlast : lagrangeWeight a (Fin.last n) y ≠ 0 := (lagrangeWeight_pos ha hy (Fin.last n)).ne'
  simp only [andersonMap, ← Finset.sum_div]
  rw [one_add_div hlast, add_comm (lagrangeWeight a (Fin.last n) y),
    ← Fin.sum_univ_castSucc (fun j ↦ lagrangeWeight a j y), sum_lagrangeWeight_eq_one ha y,
    one_div]

private lemma injOn_andersonMap {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a) :
    InjOn (andersonMap a) (dixonInterlacingBox a) := by
  intro y hy z hz hyz
  have hlast_eq : lagrangeWeight a (Fin.last n) y = lagrangeWeight a (Fin.last n) z := by
    have h1 := one_add_sum_andersonMap ha hy
    rw [hyz, one_add_sum_andersonMap ha hz] at h1; exact inv_injective h1.symm
  have hw_eq : ∀ j : Fin (n + 1), lagrangeWeight a j y = lagrangeWeight a j z :=
    Fin.lastCases hlast_eq fun j ↦ by
      have hj := congr_fun hyz j
      simp only [andersonMap, hlast_eq,
        div_left_inj₀ (lagrangeWeight_pos ha hz (Fin.last n)).ne'] at hj; exact hj
  have heval : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      (nodalPoly y).eval (a j) = (nodalPoly z).eval (a j) := fun j _ ↦ by
    have hj := hw_eq j
    simp only [lagrangeWeight, div_left_inj₀ (prod_erase_sub_ne_zero ha j)] at hj
    simpa only [nodalPoly_eval] using hj
  have hdeg_lt : ∀ w : Fin n → ℝ,
      (nodalPoly w).degree < (Finset.univ : Finset (Fin (n + 1))).card := fun w ↦ by
    rw [degree_nodalPoly, Finset.card_univ, Fintype.card_fin, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have hpoly : nodalPoly y = nodalPoly z :=
    eq_of_degrees_lt_of_eval_index_eq Finset.univ ha.injective.injOn
      (hdeg_lt y) (hdeg_lt z) heval
  ext i
  have hroot : (nodalPoly y).eval (z i) = 0 := by
    rw [hpoly, nodalPoly_eval]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [nodalPoly_eval, Finset.prod_eq_zero_iff] at hroot; obtain ⟨m, _, hzm⟩ := hroot
  have hzy : z i = y m := sub_eq_zero.mp hzm
  rcases lt_trichotomy m i with hmi | rfl | him
  · have ha_le : a m.succ ≤ a i.castSucc := ha.monotone hmi
    linarith [(mem_dixonInterlacingBox_iff.mp hy m).2, (mem_dixonInterlacingBox_iff.mp hz i).1]
  · exact hzy.symm
  · have ha_le : a i.succ ≤ a m.castSucc := ha.monotone him
    linarith [(mem_dixonInterlacingBox_iff.mp hz i).2, (mem_dixonInterlacingBox_iff.mp hy m).1]

private lemma sign_prod_erase_sub {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    (j : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - j.val) * ∏ k ∈ Finset.univ.erase j, (a j - a k) := by
  rw [prod_erase_eq_Iio_mul_Ioi, ← show (Finset.Ioi j).card = n - j.val by simp [Fin.card_Ioi],
    ← Finset.prod_const, mul_left_comm, ← Finset.prod_mul_distrib]
  exact mul_pos (Finset.prod_pos fun k hk ↦ sub_pos.mpr (ha (Finset.mem_Iio.mp hk)))
    (Finset.prod_pos fun k hk ↦ by
      have := sub_pos.mpr (ha (Finset.mem_Ioi.mp hk))
      linarith [show (-1 : ℝ) * (a j - a k) = a k - a j by ring])

private lemma surjOn_andersonMap {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a) :
    SurjOn (andersonMap a) (dixonInterlacingBox a)
      (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)) := by
  intro t ht
  have ht_pos : ∀ j : Fin n, 0 < t j := fun j ↦ ht j (mem_univ j)
  have hden_pos : 0 < 1 + ∑ i : Fin n, t i :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ (ht_pos i).le)
  let r : Fin (n + 1) → ℝ :=
    Fin.snoc (fun j : Fin n ↦ t j / (1 + ∑ i : Fin n, t i)) (1 / (1 + ∑ i : Fin n, t i))
  have hr_pos : ∀ j : Fin (n + 1), 0 < r j :=
    Fin.lastCases (by simp [r, hden_pos]) fun j ↦ by simp [r, div_pos (ht_pos j) hden_pos]
  have hr_sum : ∑ j : Fin (n + 1), r j = 1 := by
    rw [Fin.sum_univ_castSucc]; simp only [r, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_div]
    rw [← add_div, add_comm (∑ i : Fin n, t i) 1, div_self hden_pos.ne']
  let qVal : Fin (n + 1) → ℝ := fun j ↦ r j * ∏ k ∈ Finset.univ.erase j, (a j - a k)
  let Q : ℝ[X] := Lagrange.interpolate Finset.univ a qVal
  have hinj : Set.InjOn a (Finset.univ : Finset (Fin (n + 1))) := ha.injective.injOn
  have hQ_eval : ∀ j : Fin (n + 1), Q.eval (a j) = qVal j := fun j ↦
    Lagrange.eval_interpolate_at_node qVal hinj (Finset.mem_univ j)
  have hQ_root : ∀ i : Fin n, ∃ yi ∈ Ioo (a i.castSucc) (a i.succ), Q.eval yi = 0 := fun i ↦ by
    have hprod := mul_pos (mul_pos (hr_pos i.castSucc) (sign_prod_erase_sub ha i.castSucc))
      (mul_pos (hr_pos i.succ) (sign_prod_erase_sub ha i.succ))
    have hexp : n - i.castSucc.val = (n - i.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hsq : ((-1 : ℝ) ^ (n - i.succ.val)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact Even.neg_one_pow ⟨n - i.succ.val, two_mul (n - i.succ.val)⟩
    have hmul_neg : Q.eval (a i.castSucc) * Q.eval (a i.succ) < 0 := by
      have hrew : (r i.castSucc * ((-1 : ℝ) ^ (n - i.succ.val) * (-1) *
          ∏ k ∈ Finset.univ.erase i.castSucc, (a i.castSucc - a k))) *
          (r i.succ * ((-1 : ℝ) ^ (n - i.succ.val) *
            ∏ k ∈ Finset.univ.erase i.succ, (a i.succ - a k))) =
          -((-1 : ℝ) ^ (n - i.succ.val)) ^ 2 * (Q.eval (a i.castSucc) * Q.eval (a i.succ)) := by
        rw [hQ_eval, hQ_eval]; dsimp only [qVal]; ring
      rw [hexp, pow_succ] at hprod; rw [hrew, hsq, neg_one_mul] at hprod; linarith
    have hab : a i.castSucc ≤ a i.succ := (ha i.castSucc_lt_succ).le
    rcases lt_or_gt_of_ne (fun h0 : Q.eval (a i.castSucc) = 0 ↦ by
        rw [h0, zero_mul] at hmul_neg; exact lt_irrefl 0 hmul_neg) with hneg | hpos
    · exact intermediate_value_Ioo hab Q.continuous.continuousOn
        ⟨hneg, pos_of_mul_neg_right hmul_neg hneg.le⟩
    · exact intermediate_value_Ioo' hab Q.continuous.continuousOn
        ⟨neg_of_mul_neg_right hmul_neg hpos.le, hpos⟩
  choose y hy_mem hy_root using hQ_root
  have hy_box : y ∈ dixonInterlacingBox a := mem_dixonInterlacingBox_iff.mpr hy_mem
  have hy_inj : Set.InjOn y (Finset.univ : Finset (Fin n)) :=
    (strictMono_of_mem_dixonInterlacingBox ha hy_box).injective.injOn
  have hQ_coeff : Q.coeff n = 1 := by
    change (Lagrange.interpolate Finset.univ a qVal).coeff n = 1
    rw [Lagrange.interpolate_apply, finsetSum_coeff, ← hr_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_C_mul, coeff_lagrangeBasis_top ha j]
    exact mul_inv_cancel_right₀ (prod_erase_sub_ne_zero ha j) (r j)
  have hQ_deg_le : Q.degree ≤ n := by simpa [Q] using Lagrange.degree_interpolate_le qVal hinj
  have hQ_eq_nodal : Q = nodalPoly y := by
    have hsub_deg : (Q - nodalPoly y).degree < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      by_cases h0 : Q - nodalPoly y = 0
      · rw [h0, degree_zero, Nat.cast_withBot]; exact WithBot.bot_lt_coe n
      · rw [degree_eq_natDegree h0, Nat.cast_lt]; by_contra! hge
        have hle : (Q - nodalPoly y).natDegree ≤ n :=
          natDegree_le_iff_degree_le.mpr ((degree_sub_le Q (nodalPoly y)).trans
            (by rw [degree_nodalPoly]; exact max_le hQ_deg_le le_rfl))
        have hlc : (Q - nodalPoly y).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
        have hm := Monic.coeff_natDegree (monic_nodalPoly y); rw [natDegree_nodalPoly] at hm
        rw [leadingCoeff, le_antisymm hle hge, coeff_sub, hQ_coeff, hm, sub_self] at hlc
        exact hlc rfl
    exact eq_of_degree_sub_lt_of_eval_index_eq Finset.univ hy_inj hsub_deg fun i _ ↦ by
      rw [hy_root i, nodalPoly_eval, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)]
  refine ⟨y, hy_box, ?_⟩
  have hw_r : ∀ j : Fin (n + 1), lagrangeWeight a j y = r j := fun j ↦ by
    have hev := hQ_eval j; rw [hQ_eq_nodal, nodalPoly_eval] at hev; rw [lagrangeWeight, hev]
    exact mul_div_cancel_right₀ (r j) (prod_erase_sub_ne_zero ha j)
  ext j; simp only [andersonMap, hw_r, r, Fin.snoc_castSucc, Fin.snoc_last]
  exact (div_div_div_cancel_right₀ hden_pos.ne' (t j) 1).trans (div_one _)

private lemma image_andersonMap {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a) :
    andersonMap a '' dixonInterlacingBox a = Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ) := by
  refine Subset.antisymm ?_ (surjOn_andersonMap ha)
  rintro _ ⟨y, hy, rfl⟩ j _
  exact div_pos (lagrangeWeight_pos ha hy j.castSucc) (lagrangeWeight_pos ha hy (Fin.last n))

/-! ### Cauchy Jacobian determinant and Dixon's integral -/

private lemma coord_ne_node_of_mem_dixonInterlacingBox {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : StrictMono a) {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a)
    (i : Fin n) (m : Fin (n + 1)) : y i ≠ a m := by
  have hyi := mem_dixonInterlacingBox_iff.mp hy i
  by_cases hm : m ≤ i.castSucc
  · exact (lt_of_le_of_lt (ha.monotone hm) hyi.1).ne'
  · exact (lt_of_lt_of_le hyi.2 (ha.monotone (lt_of_not_ge hm))).ne

private noncomputable def andersonJacMatrix {n : ℕ} (a : Fin (n + 1) → ℝ)
    (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦
    andersonMap a y j * (a j.castSucc - a (Fin.last n)) /
      ((y i - a j.castSucc) * (y i - a (Fin.last n)))

private lemma hasFDerivAt_andersonMap {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : StrictMono a)
    {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a) :
    HasFDerivAt (andersonMap a)
      (LinearMap.toContinuousLinearMap (andersonJacMatrix a y).mulVecLin) y := by
  let proj : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) := fun i ↦ ContinuousLinearMap.proj i
  have hcoord : ∀ j : Fin n, HasFDerivAt (fun z : Fin n → ℝ ↦ andersonMap a z j)
      (∑ i : Fin n, (andersonJacMatrix a y j i) • proj i) y := fun j ↦ by
    let c : ℝ := (∏ k ∈ Finset.univ.erase (Fin.last n), (a (Fin.last n) - a k)) /
      (∏ k ∈ Finset.univ.erase j.castSucc, (a j.castSucc - a k))
    let g : (Fin n → ℝ) → ℝ := fun z ↦
      c * ∏ i : Fin n, ((a j.castSucc - z i) / (a (Fin.last n) - z i))
    have hV_open : IsOpen {z : Fin n → ℝ | ∀ i : Fin n, z i ≠ a (Fin.last n)} := by
      rw [show {z : Fin n → ℝ | ∀ i : Fin n, z i ≠ a (Fin.last n)} =
          ⋂ i : Fin n, (fun z : Fin n → ℝ ↦ z i) ⁻¹' {a (Fin.last n)}ᶜ by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_compl_singleton.preimage (continuous_apply i)
    have heq : (fun z : Fin n → ℝ ↦ andersonMap a z j) =ᶠ[nhds y] g := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hV_open.mem_nhds fun i ↦
        coord_ne_node_of_mem_dixonInterlacingBox ha hy i (Fin.last n), fun z hz ↦ ?_⟩
      have hden_y : ∏ i : Fin n, (a (Fin.last n) - z i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hz i).symm
      simp only [andersonMap, lagrangeWeight, g, c, Finset.prod_div_distrib]
      field_simp [hden_y, prod_erase_sub_ne_zero ha j.castSucc,
        prod_erase_sub_ne_zero ha (Fin.last n)]
    have hfactor : ∀ i : Fin n,
        HasFDerivAt (fun z : Fin n → ℝ ↦ (a j.castSucc - z i) / (a (Fin.last n) - z i))
          (((a j.castSucc - a (Fin.last n)) / (a (Fin.last n) - y i) ^ 2) • proj i) y := fun i ↦ by
      have hβ : a (Fin.last n) - y i ≠ 0 :=
        sub_ne_zero.mpr (coord_ne_node_of_mem_dixonInterlacingBox ha hy i (Fin.last n)).symm
      have h1d : HasDerivAt (fun u : ℝ ↦ (a j.castSucc - u) / (a (Fin.last n) - u))
          ((a j.castSucc - a (Fin.last n)) / (a (Fin.last n) - y i) ^ 2) (y i) :=
        (((hasDerivAt_id (y i)).const_sub (a j.castSucc)).div
          ((hasDerivAt_id (y i)).const_sub (a (Fin.last n))) hβ).congr_deriv (by dsimp; ring)
      exact h1d.comp_hasFDerivAt y (proj i).hasFDerivAt
    refine (((HasFDerivAt.finsetProd fun i _ ↦ hfactor i).const_mul c).congr_of_eventuallyEq
      heq).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, proj,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, andersonJacMatrix,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hα : a j.castSucc - y i ≠ 0 :=
      sub_ne_zero.mpr (coord_ne_node_of_mem_dixonInterlacingBox ha hy i j.castSucc).symm
    have hβ : a (Fin.last n) - y i ≠ 0 :=
      sub_ne_zero.mpr (coord_ne_node_of_mem_dixonInterlacingBox ha hy i (Fin.last n)).symm
    have hand_eq : andersonMap a y j =
        c * ∏ m : Fin n, ((a j.castSucc - y m) / (a (Fin.last n) - y m)) := heq.eq_of_nhds
    rw [hand_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hsub1 : y i - a j.castSucc ≠ 0 := sub_ne_zero.mpr (by intro h; apply hα; linarith)
    have hsub2 : y i - a (Fin.last n) ≠ 0 := sub_ne_zero.mpr (by intro h; apply hβ; linarith)
    field_simp [hα, hβ, hsub1, hsub2]; ring
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext v j; simp [proj, Matrix.mulVec, dotProduct]

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_const_rpow_of_pos {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (g : ι → ℝ) : ∏ i ∈ s, x ^ (g i) = x ^ (∑ i ∈ s, g i) :=
  (Real.rpow_sum_of_pos hx g s).symm

private lemma prod_univ_erase_abs_sub_rpow {N : ℕ} {f : Fin N → ℝ} (hf : StrictMono f)
    (e : Fin N → ℝ) :
    ∏ m : Fin N, ∏ k ∈ Finset.univ.erase m, |f m - f k| ^ (e m) =
      ∏ m : Fin N, ∏ l ∈ Finset.Ioi m, (f l - f m) ^ (e m + e l) := by
  simp_rw [prod_erase_eq_Iio_mul_Ioi, Finset.prod_mul_distrib]
  have hswap : ∏ m : Fin N, ∏ k ∈ Finset.Iio m, |f m - f k| ^ (e m) =
      ∏ m : Fin N, ∏ l ∈ Finset.Ioi m, |f l - f m| ^ (e l) := Finset.prod_comm' fun _ _ ↦ by simp
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ ↦ ?_; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hpos : 0 < f l - f m := sub_pos.mpr (hf (Finset.mem_Ioi.mp hl))
  rw [abs_of_pos hpos, abs_sub_comm (f m) (f l), abs_of_pos hpos, ← rpow_add hpos, add_comm]

private lemma simplexBetaIntegrand_andersonMap {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : StrictMono a) (s : Fin (n + 1) → ℝ) {y : Fin n → ℝ}
    (hy : y ∈ dixonInterlacingBox a) :
    simplexBetaIntegrand s (andersonMap a y) =
      (∏ m : Fin (n + 1), (lagrangeWeight a m y) ^ (s m - 1)) *
        (lagrangeWeight a (Fin.last n) y) ^ (n + 1) := by
  have hw_pos : ∀ m : Fin (n + 1), 0 < lagrangeWeight a m y := lagrangeWeight_pos ha hy
  have hwn_pos : 0 < lagrangeWeight a (Fin.last n) y := hw_pos (Fin.last n)
  rw [simplexBetaIntegrand_def, one_add_sum_andersonMap ha hy]
  have hnum : ∏ i : Fin n, (andersonMap a y i) ^ (s i.castSucc - 1) =
      (∏ i : Fin n, (lagrangeWeight a i.castSucc y) ^ (s i.castSucc - 1)) /
        ∏ i : Fin n, (lagrangeWeight a (Fin.last n) y) ^ (s i.castSucc - 1) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ div_rpow (hw_pos i.castSucc).le hwn_pos.le _
  rw [hnum, prod_const_rpow_of_pos Finset.univ hwn_pos, inv_rpow hwn_pos.le, div_inv_eq_mul,
    div_mul_eq_mul_div, mul_div_assoc, ← rpow_sub hwn_pos, Fin.prod_univ_castSucc, mul_assoc]
  congr 1; rw [← rpow_natCast (lagrangeWeight a (Fin.last n) y) (n + 1), ← rpow_add hwn_pos]
  congr 1; rw [Fin.sum_univ_castSucc]; simp only [Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]; ring

private lemma abs_det_andersonJacMatrix_mul_pow {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : StrictMono a) {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a) :
    |(andersonJacMatrix a y).det| * (lagrangeWeight a (Fin.last n) y) ^ (n + 1) =
      (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, |y k - y i|) /
        (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m)) := by
  let b : Fin n → ℝ := fun j ↦ a j.castSucc
  have hmat : andersonJacMatrix a y =
      Matrix.diagonal (fun j : Fin n ↦ andersonMap a y j * (a j.castSucc - a (Fin.last n))) *
        (Matrix.cauchySubMatrix y b).transpose *
        Matrix.diagonal (fun i : Fin n ↦ (y i - a (Fin.last n))⁻¹) := by
    ext j i; simp only [andersonJacMatrix, Matrix.of_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.cauchySubMatrix_apply, b, div_eq_mul_inv,
      mul_inv]; ring
  have hyb : ∀ i j : Fin n, y i - b j ≠ 0 := fun i j ↦
    sub_ne_zero.mpr (coord_ne_node_of_mem_dixonInterlacingBox ha hy i j.castSucc)
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
    Matrix.det_diagonal, Matrix.det_cauchySubMatrix hyb]
  have hand_pos : ∀ j : Fin n, 0 < andersonMap a y j := fun j ↦
    div_pos (lagrangeWeight_pos ha hy j.castSucc) (lagrangeWeight_pos ha hy (Fin.last n))
  have hwn_ne : lagrangeWeight a (Fin.last n) y ≠ 0 :=
    (lagrangeWeight_pos ha hy (Fin.last n)).ne'
  have hw_comb : ∏ j : Fin n, andersonMap a y j =
      (∏ m : Fin (n + 1), lagrangeWeight a m y) / (lagrangeWeight a (Fin.last n) y) ^ (n + 1) := by
    simp only [andersonMap, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; rw [Fin.prod_univ_castSucc, pow_succ]; field_simp [pow_ne_zero n hwn_ne]
  simp only [abs_mul, abs_div, Finset.abs_prod, abs_inv]
  have habs_row : ∏ j : Fin n, (|andersonMap a y j| * |a j.castSucc - a (Fin.last n)|) =
      (∏ j : Fin n, andersonMap a y j) * ∏ j : Fin n, (a (Fin.last n) - a j.castSucc) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by
      rw [abs_of_pos (hand_pos j), abs_sub_comm,
        abs_of_pos (sub_pos.mpr (ha (Fin.castSucc_lt_last j)))]
  have habs_num : ∏ i : Fin n, ∏ k ∈ Finset.Ioi i, (|y k - y i| * |b i - b k|) =
      (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, |y k - y i|) *
        (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, (a k.castSucc - a i.castSucc)) := by
    simp_rw [Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k hk ↦ by
      rw [abs_sub_comm (b i) (b k),
        abs_of_pos (sub_pos.mpr (ha (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Ioi.mp hk))))]
  have hw_eq : ∏ m : Fin (n + 1), lagrangeWeight a m y =
      ((∏ i : Fin n, ∏ j : Fin n, |y i - b j|) * ∏ i : Fin n, |y i - a (Fin.last n)|) /
        (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m)) ^ 2 := by
    simp_rw [lagrangeWeight_eq_abs ha hy]
    rw [Finset.prod_div_distrib, Fin.prod_univ_castSucc (fun m ↦ ∏ i : Fin n, |y i - a m|),
      (Finset.prod_comm : (∏ j : Fin n, ∏ i : Fin n, |y i - a j.castSucc|) =
        ∏ i : Fin n, ∏ j : Fin n, |y i - b j|)]
    congr 1; have h1 := prod_univ_erase_abs_sub_rpow ha (fun _ ↦ (1 : ℝ))
    simp only [rpow_one] at h1; rw [h1, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun m _ ↦ ?_; rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun l _ ↦ by
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hvand_split : (∏ j : Fin n, (a (Fin.last n) - a j.castSucc)) *
      (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, (a k.castSucc - a i.castSucc)) =
      ∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) := by
    symm; rw [Fin.prod_univ_castSucc, Finset.prod_eq_one (fun l hl ↦
      absurd (Finset.mem_Ioi.mp hl) (not_lt_of_ge (Fin.le_last l))), mul_one]
    simp_rw [prod_Ioi_castSucc, Finset.prod_mul_distrib]
  have hy1 : ∏ i : Fin n, |y i - a (Fin.last n)| ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    abs_ne_zero.mpr (sub_ne_zero.mpr
      (coord_ne_node_of_mem_dixonInterlacingBox ha hy i (Fin.last n)))
  have hy2 : ∏ i : Fin n, ∏ j : Fin n, |y i - b j| ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ abs_ne_zero.mpr (hyb i j)
  have hvand_ne : ∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ Finset.prod_ne_zero_iff.mpr fun l hl ↦
      sub_ne_zero.mpr (ha (Finset.mem_Ioi.mp hl)).ne'
  rw [habs_row, habs_num, Finset.prod_inv_distrib, hw_comb, hw_eq]
  field_simp [pow_ne_zero (n + 1) hwn_ne, hy1, hy2, hvand_ne]
  linear_combination (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, |y k - y i|) * hvand_split

private lemma pullback_simplexBetaIntegrand_eq {n : ℕ} {a s : Fin (n + 1) → ℝ}
    (ha : StrictMono a) {y : Fin n → ℝ} (hy : y ∈ dixonInterlacingBox a) :
    |(andersonJacMatrix a y).det| * simplexBetaIntegrand s (andersonMap a y) =
      dixonIntegrand a s y /
        (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 1)) := by
  have h1 := simplexBetaIntegrand_andersonMap ha s hy
  have h2 := abs_det_andersonJacMatrix_mul_pow ha hy
  have hprod_w : ∏ m : Fin (n + 1), (lagrangeWeight a m y) ^ (s m - 1) =
      (∏ m : Fin (n + 1), (∏ i : Fin n, |y i - a m|) ^ (s m - 1)) /
        (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 2)) := by
    simp_rw [lagrangeWeight_eq_abs ha hy]
    have hrw : ∏ m : Fin (n + 1),
        ((∏ i : Fin n, |y i - a m|) / (∏ k ∈ Finset.univ.erase m, |a m - a k|)) ^ (s m - 1) =
        (∏ m : Fin (n + 1), (∏ i : Fin n, |y i - a m|) ^ (s m - 1)) /
          (∏ m : Fin (n + 1), (∏ k ∈ Finset.univ.erase m, |a m - a k|) ^ (s m - 1)) := by
      rw [← Finset.prod_div_distrib]; exact Finset.prod_congr rfl fun m _ ↦ div_rpow
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) _
    rw [hrw]; congr 1
    have hinner : ∏ m : Fin (n + 1), (∏ k ∈ Finset.univ.erase m, |a m - a k|) ^ (s m - 1) =
        ∏ m : Fin (n + 1), ∏ k ∈ Finset.univ.erase m, |a m - a k| ^ (s m - 1) :=
      Finset.prod_congr rfl fun m _ ↦
        prod_rpow_of_nonneg (Finset.univ.erase m) (fun _ _ ↦ abs_nonneg _) (s m - 1)
    rw [hinner, prod_univ_erase_abs_sub_rpow ha (fun m ↦ s m - 1)]
    exact Finset.prod_congr rfl fun m _ ↦ Finset.prod_congr rfl fun l _ ↦ by congr 1; ring
  have hvand_comb :
      (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 2)) *
          (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m)) =
        ∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 1) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [← rpow_add_one (sub_pos.mpr (ha (Finset.mem_Ioi.mp hl))).ne']; congr 1; ring
  calc
    |(andersonJacMatrix a y).det| * simplexBetaIntegrand s (andersonMap a y)
      = (|(andersonJacMatrix a y).det| * (lagrangeWeight a (Fin.last n) y) ^ (n + 1)) *
          (∏ m : Fin (n + 1), (lagrangeWeight a m y) ^ (s m - 1)) := by rw [h1]; ring
    _ = dixonIntegrand a s y /
          (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 1)) := by
        rw [h2, hprod_w, dixonIntegrand_apply, ← hvand_comb, div_mul_div_comm,
          mul_comm (∏ i : Fin n, ∏ k ∈ Finset.Ioi i, |y k - y i|),
          mul_comm (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m))]

private lemma measurable_dixonIntegrand {n : ℕ} (a s : Fin (n + 1) → ℝ) :
    Measurable (dixonIntegrand a s) := by
  unfold dixonIntegrand
  refine (Finset.measurable_prod _ fun m _ ↦ ?_).mul
    (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun k _ ↦ ?_)
  · exact (Finset.measurable_prod _ fun i _ ↦
      continuous_abs.measurable.comp ((measurable_pi_apply i).sub measurable_const)).pow_const _
  · exact continuous_abs.measurable.comp ((measurable_pi_apply k).sub (measurable_pi_apply i))

private lemma dixonIntegrand_nonneg {n : ℕ} (a s : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    0 ≤ dixonIntegrand a s y :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) _)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Dixon's interlacing integral** (`ℝ≥0∞`-lintegral form): for strictly increasing nodes
`a : Fin (n + 1) → ℝ` and positive parameters `s : Fin (n + 1) → ℝ`, the Lebesgue `lintegral`
of `Real.dixonIntegrand a s` over `Real.dixonInterlacingBox a` evaluates to the exact node-power
and Gamma quotient. -/
theorem dixon_lintegral {n : ℕ} {a s : Fin (n + 1) → ℝ}
    (ha : StrictMono a) (hs : ∀ m, 0 < s m) :
    ∫⁻ y in dixonInterlacingBox a, ENNReal.ofReal (dixonIntegrand a s y) =
      ENNReal.ofReal
        ((∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 1)) *
          (∏ m : Fin (n + 1), Gamma (s m)) / Gamma (∑ m : Fin (n + 1), s m)) := by
  have hs_box := measurableSet_dixonInterlacingBox a
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := volume) hs_box
    (fun y hy ↦ (hasFDerivAt_andersonMap ha hy).hasFDerivWithinAt) (injOn_andersonMap ha)
    (fun t ↦ ENNReal.ofReal (simplexBetaIntegrand s t))
  rw [image_andersonMap ha] at hcov
  have horth_nn : 0 ≤ᵐ[volume.restrict (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ))]
      simplexBetaIntegrand s := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with t ht
    rw [simplexBetaIntegrand_def]
    exact div_nonneg (Finset.prod_nonneg fun i _ ↦ rpow_nonneg (ht i (mem_univ i)).le _)
      (rpow_nonneg (add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ ↦ (ht i (mem_univ i)).le)) _)
  have hlhs_eval : ∫⁻ t in (Set.pi Set.univ fun _ : Fin n ↦ Ioi (0 : ℝ)),
      ENNReal.ofReal (simplexBetaIntegrand s t) =
      ENNReal.ofReal ((∏ m : Fin (n + 1), Gamma (s m)) / Gamma (∑ m : Fin (n + 1), s m)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_simplexBetaIntegrand hs) horth_nn,
      ← simplexBetaIntegral_def, simplexBetaIntegral_eq_prod_Gamma_div_Gamma_sum hs]
  let V : ℝ := ∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 1)
  have hV_pos : 0 < V := Finset.prod_pos fun m _ ↦ Finset.prod_pos fun l hl ↦
    rpow_pos_of_pos (sub_pos.mpr (ha (Finset.mem_Ioi.mp hl))) _
  have hrhs_congr : ∫⁻ y in dixonInterlacingBox a,
      ENNReal.ofReal
          |(LinearMap.toContinuousLinearMap (andersonJacMatrix a y).mulVecLin).det| *
        ENNReal.ofReal (simplexBetaIntegrand s (andersonMap a y)) =
      ENNReal.ofReal V⁻¹ *
        ∫⁻ y in dixonInterlacingBox a, ENNReal.ofReal (dixonIntegrand a s y) := by
    rw [← lintegral_const_mul _ ((measurable_dixonIntegrand a s).ennreal_ofReal)]
    refine setLIntegral_congr_fun hs_box fun y hy ↦ ?_
    rw [LinearMap.det_toContinuousLinearMap, Matrix.det_mulVecLin (andersonJacMatrix a y),
      ← ENNReal.ofReal_mul (abs_nonneg _), pullback_simplexBetaIntegrand_eq ha hy,
      div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hV_pos.le)]
  rw [hlhs_eval, hrhs_congr] at hcov
  have hmul := congr_arg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal V * z) hcov
  have hVV : ENNReal.ofReal V * ENNReal.ofReal V⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hV_pos.le, mul_inv_cancel₀ hV_pos.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, hVV, one_mul, ← ENNReal.ofReal_mul hV_pos.le, mul_div_assoc'] at hmul
  exact hmul.symm

/-- Dixon's interlacing integrand is Lebesgue integrable on `Real.dixonInterlacingBox a` for
strictly increasing nodes `a` and positive parameters `s`. -/
theorem integrableOn_dixon {n : ℕ} {a s : Fin (n + 1) → ℝ}
    (ha : StrictMono a) (hs : ∀ m, 0 < s m) :
    IntegrableOn (dixonIntegrand a s) (dixonInterlacingBox a) :=
  ⟨(measurable_dixonIntegrand a s).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (dixonIntegrand_nonneg a s))).mpr
      (by rw [dixon_lintegral ha hs]; exact ENNReal.ofReal_lt_top)⟩

/-- **Dixon's interlacing integral**: for strictly increasing nodes `a : Fin (n + 1) → ℝ` and
positive parameters `s : Fin (n + 1) → ℝ`,
$$\int_{U(a)} \left(\prod_{m=0}^{n} \prod_{i=0}^{n-1} |y_i - a_m|^{s_m - 1}\right)
  \prod_{0 \le i < k < n} |y_k - y_i| \, dy
  = \frac{\prod_{0 \le m < l \le n} (a_l - a_m)^{s_m + s_l - 1} \prod_{m=0}^{n} \Gamma(s_m)}
         {\Gamma(\sum_{m=0}^{n} s_m)}.$$ -/
theorem dixon_integral {n : ℕ} {a s : Fin (n + 1) → ℝ}
    (ha : StrictMono a) (hs : ∀ m, 0 < s m) :
    ∫ y in dixonInterlacingBox a, dixonIntegrand a s y =
      (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 1)) *
        (∏ m : Fin (n + 1), Gamma (s m)) / Gamma (∑ m : Fin (n + 1), s m) := by
  have hlint := ofReal_integral_eq_lintegral_ofReal (integrableOn_dixon ha hs)
    (Filter.Eventually.of_forall (dixonIntegrand_nonneg a s))
  rw [dixon_lintegral ha hs] at hlint
  have hrhs_pos : 0 < (∏ m : Fin (n + 1), ∏ l ∈ Finset.Ioi m, (a l - a m) ^ (s m + s l - 1)) *
      (∏ m : Fin (n + 1), Gamma (s m)) / Gamma (∑ m : Fin (n + 1), s m) :=
    div_pos (mul_pos (Finset.prod_pos fun m _ ↦ Finset.prod_pos fun l hl ↦
        rpow_pos_of_pos (sub_pos.mpr (ha (Finset.mem_Ioi.mp hl))) _)
      (Finset.prod_pos fun m _ ↦ Gamma_pos_of_pos (hs m)))
      (Gamma_pos_of_pos (Finset.sum_pos (fun m _ ↦ hs m) Finset.univ_nonempty))
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (measurableSet_dixonInterlacingBox a)
    fun y _ ↦ dixonIntegrand_nonneg a s y) hrhs_pos.le).mp hlint

/-! ### Tonelli interlacing recurrence and Selberg's integral -/

private def orderedUnitSimplex (M : ℕ) : Set (Fin M → ℝ) :=
  {x | (∀ i : Fin M, 0 < x i ∧ x i < 1) ∧ StrictMono x}

private lemma measurableSet_orderedUnitSimplex (M : ℕ) :
    MeasurableSet (orderedUnitSimplex M) := by
  have h1 : MeasurableSet (Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have h2 : MeasurableSet (⋂ i : Fin M, ⋂ j ∈ Finset.Ioi i, {x : Fin M → ℝ | x i < x j}) :=
    MeasurableSet.iInter fun i ↦ MeasurableSet.biInter (Finset.countable_toSet _)
      fun j _ ↦ (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  convert h1.inter h2 using 1; ext x; simp [orderedUnitSimplex, StrictMono]

private noncomputable def selbergIntegrand {M : ℕ} (a b c : ℝ) (x : Fin M → ℝ) : ℝ :=
  (∏ n : Fin M, x n ^ (a - 1) * (1 - x n) ^ (b - 1)) *
    (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c))

private lemma measurable_selbergIntegrand {M : ℕ} (a b c : ℝ) :
    Measurable (selbergIntegrand (M := M) a b c) := by
  unfold selbergIntegrand
  refine (Finset.measurable_prod _ fun n _ ↦ ?_).mul
    (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_prod _ fun k _ ↦ ?_)
  · exact ((measurable_pi_apply n).pow_const _).mul
      ((measurable_const.sub (measurable_pi_apply n)).pow_const _)
  · exact (continuous_abs.measurable.comp
      ((measurable_pi_apply k : Measurable fun x : Fin M → ℝ ↦ x k).sub
        (measurable_pi_apply j))).pow_const _

private lemma selbergIntegrand_nonneg_of_mem_Icc {M : ℕ} (a b c : ℝ) {x : Fin M → ℝ}
    (hx : ∀ n : Fin M, x n ∈ Icc (0 : ℝ) 1) : 0 ≤ selbergIntegrand a b c x :=
  mul_nonneg (Finset.prod_nonneg fun n _ ↦ mul_nonneg (rpow_nonneg (hx n).1 _)
    (rpow_nonneg (sub_nonneg.mpr (hx n).2) _))
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ rpow_nonneg (abs_nonneg _) _)

private lemma vandermonde_mul_abs_eq {N : ℕ} {z : Fin N → ℝ} (hz : StrictMono z) (p : ℝ)
    {q : ℝ} (hq : p + 1 = q) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (z j - z i) ^ p) *
        (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |z j - z i|) =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |z j - z i| ^ q := by
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hpos : 0 < z j - z i := sub_pos.mpr (hz (Finset.mem_Ioi.mp hj))
  rw [abs_of_pos hpos, ← rpow_add_one hpos.ne', hq]

private def augNodes {n : ℕ} (y : Fin n → ℝ) : Fin (n + 2) → ℝ := Fin.cons 0 (Fin.snoc y 1)

private lemma strictMono_augNodes {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ orderedUnitSimplex n) :
    StrictMono (augNodes y) := by
  intro m l hml
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
  · rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
    · exact absurd hml (lt_irrefl 0)
    · simp only [augNodes, Fin.cons_zero, Fin.cons_succ]
      rcases Fin.eq_castSucc_or_eq_last l' with ⟨i, rfl⟩ | rfl
      · simpa using (hy.1 i).1
      · simp
  · rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
    · exact absurd hml (Fin.not_lt_zero _)
    · have hm'l' : m' < l' := Fin.succ_lt_succ_iff.mp hml; simp only [augNodes, Fin.cons_succ]
      rcases Fin.eq_castSucc_or_eq_last m' with ⟨i, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last l' with ⟨j, rfl⟩ | rfl
        · simpa using hy.2 (Fin.castSucc_lt_castSucc_iff.mp hm'l')
        · simpa using (hy.1 i).2
      · exact absurd hm'l' (not_lt_of_ge (Fin.le_last l'))

private lemma interlacing_iff_augNodes {n : ℕ} {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} :
    (x ∈ orderedUnitSimplex (n + 1) ∧ y ∈ dixonInterlacingBox x) ↔
      (y ∈ orderedUnitSimplex n ∧ x ∈ dixonInterlacingBox (augNodes y)) := by
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨⟨fun i ↦ ⟨(hx.1 i.castSucc).1.trans (mem_dixonInterlacingBox_iff.mp hy i).1,
      (mem_dixonInterlacingBox_iff.mp hy i).2.trans (hx.1 i.succ).2⟩,
      strictMono_of_mem_dixonInterlacingBox hx.2 hy⟩,
      mem_dixonInterlacingBox_iff.mpr fun k ↦ ⟨?_, ?_⟩⟩
    · refine Fin.cases (by simpa [augNodes] using (hx.1 0).1) (fun i ↦ ?_) k
      have hidx : i.succ.castSucc = i.castSucc.succ := by ext; simp
      simpa [augNodes, hidx] using (mem_dixonInterlacingBox_iff.mp hy i).2
    · simp only [augNodes, Fin.cons_succ]
      exact Fin.lastCases (by simpa using (hx.1 (Fin.last n)).2)
        (fun i ↦ by simpa using (mem_dixonInterlacingBox_iff.mp hy i).1) k
  · rintro ⟨hy, hx⟩
    have haug := strictMono_augNodes hy
    refine ⟨⟨fun k ↦ ?_, strictMono_of_mem_dixonInterlacingBox haug hx⟩,
      mem_dixonInterlacingBox_iff.mpr fun i ↦ ⟨?_, ?_⟩⟩
    · have hxk := mem_dixonInterlacingBox_iff.mp hx k
      have h0 : (0 : ℝ) ≤ augNodes y k.castSucc := by
        simpa [augNodes] using haug.monotone (Fin.zero_le k.castSucc)
      have hlast : augNodes y (Fin.last n).succ = 1 := by simp [augNodes]
      have h1 : augNodes y k.succ ≤ 1 :=
        hlast ▸ haug.monotone (show k.succ ≤ (Fin.last n).succ from Fin.le_last k.succ)
      exact ⟨lt_of_le_of_lt h0 hxk.1, lt_of_lt_of_le hxk.2 h1⟩
    · simpa [augNodes] using (mem_dixonInterlacingBox_iff.mp hx i.castSucc).2
    · have hidx : i.succ.castSucc = i.castSucc.succ := by ext; simp
      simpa [augNodes, hidx] using (mem_dixonInterlacingBox_iff.mp hx i.succ).1

private noncomputable def selbergOrderedLIntegral (M : ℕ) (a b c : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in orderedUnitSimplex M, ENNReal.ofReal (selbergIntegrand a b c x)

private lemma dixon_augNodes_vandermonde {n : ℕ} {a b c : ℝ} {y : Fin n → ℝ}
    (hy : y ∈ orderedUnitSimplex n) :
    let s' : Fin (n + 2) → ℝ := Fin.cons a (Fin.snoc (fun _ : Fin n ↦ c) b)
    (∏ m : Fin (n + 2), ∏ l ∈ Finset.Ioi m, (augNodes y l - augNodes y m) ^ (s' m + s' l - 1)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |y j - y i|) =
      selbergIntegrand (a + c) (b + c) c y := by
  intro s'; rw [Fin.prod_univ_succ]
  have hm0 : ∏ l ∈ Finset.Ioi (0 : Fin (n + 2)),
      (augNodes y l - augNodes y 0) ^ (s' 0 + s' l - 1) = ∏ i : Fin n, y i ^ (a + c - 1) := by
    rw [prod_Ioi_zero, Fin.prod_univ_castSucc]
    have hlast : (augNodes y (Fin.last n).succ - augNodes y 0) ^
        (s' 0 + s' (Fin.last n).succ - 1) = 1 := by simp [augNodes, s']
    rw [hlast, mul_one]; exact Finset.prod_congr rfl fun i _ ↦ by simp [augNodes, s']
  have hrest : ∏ k : Fin (n + 1), ∏ l ∈ Finset.Ioi k.succ,
      (augNodes y l - augNodes y k.succ) ^ (s' k.succ + s' l - 1) =
      (∏ i : Fin n, (1 - y i) ^ (b + c - 1)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (y j - y i) ^ (2 * c - 1)) := by
    rw [Fin.prod_univ_castSucc, Finset.prod_eq_one (fun l hl ↦
      absurd (Finset.mem_Ioi.mp hl) (not_lt_of_ge (show l ≤ (Fin.last n).succ from Fin.le_last l))),
      mul_one]
    have hk_inner : ∀ i : Fin n,
        ∏ l ∈ Finset.Ioi i.castSucc.succ,
            (augNodes y l - augNodes y i.castSucc.succ) ^ (s' i.castSucc.succ + s' l - 1) =
          (1 - y i) ^ (b + c - 1) * ∏ j ∈ Finset.Ioi i, (y j - y i) ^ (2 * c - 1) := fun i ↦ by
      rw [prod_Ioi_succ, prod_Ioi_castSucc]; congr 1
      · simp only [augNodes, s', Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc]; congr 1; ring
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [augNodes, s', Fin.cons_succ, Fin.snoc_castSucc]; congr 1; ring
    simp_rw [hk_inner, Finset.prod_mul_distrib]
  rw [hm0, hrest, selbergIntegrand, Finset.prod_mul_distrib, mul_assoc, mul_assoc,
    vandermonde_mul_abs_eq hy.2 (2 * c - 1) (q := 2 * c) (by ring)]; ring

private lemma selbergOrderedLIntegral_succ (n : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ENNReal.ofReal (Gamma c ^ (n + 1) / Gamma (((n : ℝ) + 1) * c)) *
        selbergOrderedLIntegral (n + 1) a b c =
      ENNReal.ofReal (Gamma a * Gamma b * Gamma c ^ n / Gamma (a + b + (n : ℝ) * c)) *
        selbergOrderedLIntegral n (a + c) (b + c) c := by
  let Ω : Set ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) :=
    {p | p.1 ∈ orderedUnitSimplex (n + 1) ∧ p.2 ∈ dixonInterlacingBox p.1}
  have hΩ_meas : MeasurableSet Ω := by
    change MeasurableSet (Prod.fst ⁻¹' orderedUnitSimplex (n + 1) ∩
      {p | p.2 ∈ dixonInterlacingBox p.1})
    refine ((measurableSet_orderedUnitSimplex (n + 1)).preimage measurable_fst).inter ?_
    rw [show {p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) | p.2 ∈ dixonInterlacingBox p.1} =
        ⋂ i : Fin n, ({p | p.1 i.castSucc < p.2 i} ∩ {p | p.2 i < p.1 i.succ}) by
      ext p; simp [dixonInterlacingBox, forall_and]]
    exact MeasurableSet.iInter fun i ↦
      ((isOpen_lt ((continuous_apply i.castSucc).comp continuous_fst)
          ((continuous_apply i).comp continuous_snd)).measurableSet).inter
        ((isOpen_lt ((continuous_apply i).comp continuous_snd)
          ((continuous_apply i.succ).comp continuous_fst)).measurableSet)
  let rawK : ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) → ℝ := fun p ↦
    (∏ k : Fin (n + 1), p.1 k ^ (a - 1) * (1 - p.1 k) ^ (b - 1)) *
      (∏ k : Fin (n + 1), (∏ i : Fin n, |p.2 i - p.1 k|) ^ (c - 1)) *
      (∏ k : Fin (n + 1), ∏ l ∈ Finset.Ioi k, |p.1 l - p.1 k|) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |p.2 j - p.2 i|)
  have hraw_meas : Measurable rawK := by
    have mx : ∀ k : Fin (n + 1), Measurable fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ p.1 k :=
      fun k ↦ (measurable_pi_apply k).comp measurable_fst
    have my : ∀ i : Fin n, Measurable fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) ↦ p.2 i :=
      fun i ↦ (measurable_pi_apply i).comp measurable_snd
    exact (((Finset.measurable_prod _ fun k _ ↦
        ((mx k).pow_const _).mul ((measurable_const.sub (mx k)).pow_const _)).mul
      (Finset.measurable_prod _ fun k _ ↦ (Finset.measurable_prod _ fun i _ ↦
          continuous_abs.measurable.comp ((my i).sub (mx k))).pow_const _)).mul
      (Finset.measurable_prod _ fun k _ ↦ Finset.measurable_prod _ fun l _ ↦
        continuous_abs.measurable.comp ((mx l).sub (mx k)))).mul
      (Finset.measurable_prod _ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
        continuous_abs.measurable.comp ((my j).sub (my i)))
  let K : (Fin (n + 1) → ℝ) → (Fin n → ℝ) → ℝ≥0∞ :=
    fun x y ↦ Ω.indicator (fun p ↦ ENNReal.ofReal (rawK p)) (x, y)
  have hswap := lintegral_lintegral_swap (f := K) (μ := (volume : Measure (Fin (n + 1) → ℝ)))
    (ν := (volume : Measure (Fin n → ℝ))) (hraw_meas.ennreal_ofReal.indicator hΩ_meas).aemeasurable
  have hlhs : (∫⁻ x, ∫⁻ y, K x y) =
      ENNReal.ofReal (Gamma c ^ (n + 1) / Gamma (((n : ℝ) + 1) * c)) *
        selbergOrderedLIntegral (n + 1) a b c := by
    have hinner : ∀ x : Fin (n + 1) → ℝ, (∫⁻ y, K x y) =
        (orderedUnitSimplex (n + 1)).indicator
          (fun x ↦ ENNReal.ofReal (Gamma c ^ (n + 1) / Gamma (((n : ℝ) + 1) * c)) *
            ENNReal.ofReal (selbergIntegrand a b c x)) x := fun x ↦ by
      by_cases hx : x ∈ orderedUnitSimplex (n + 1)
      · rw [indicator_of_mem hx]
        have hpx_nn : 0 ≤ (∏ k : Fin (n + 1), x k ^ (a - 1) * (1 - x k) ^ (b - 1)) *
            (∏ k : Fin (n + 1), ∏ l ∈ Finset.Ioi k, |x l - x k|) :=
          mul_nonneg (Finset.prod_nonneg fun k _ ↦ mul_nonneg (rpow_nonneg (hx.1 k).1.le _)
            (rpow_nonneg (sub_nonneg.mpr (hx.1 k).2.le) _))
            (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        have hslice : (fun y ↦ K x y) =
            (dixonInterlacingBox x).indicator (fun y ↦
              ENNReal.ofReal ((∏ k : Fin (n + 1), x k ^ (a - 1) * (1 - x k) ^ (b - 1)) *
                (∏ k : Fin (n + 1), ∏ l ∈ Finset.Ioi k, |x l - x k|)) *
                ENNReal.ofReal (dixonIntegrand x (fun _ ↦ c) y)) := funext fun y ↦ by
          by_cases hy : y ∈ dixonInterlacingBox x
          · have hmem : (x, y) ∈ Ω := ⟨hx, hy⟩
            simp only [K, indicator_of_mem hmem, indicator_of_mem hy, ← ENNReal.ofReal_mul hpx_nn,
              rawK, dixonIntegrand_apply]; congr 1; ring
          · simp [K, indicator_of_notMem (fun h : (x, y) ∈ Ω ↦ hy h.2), indicator_of_notMem hy]
        rw [hslice, lintegral_indicator (measurableSet_dixonInterlacingBox x),
          lintegral_const_mul _ (measurable_dixonIntegrand x _).ennreal_ofReal,
          dixon_lintegral hx.2 (fun _ ↦ hc), ← ENNReal.ofReal_mul hpx_nn,
          ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (Gamma_pos_of_pos hc).le _)
            (Gamma_pos_of_pos (by positivity)).le)]
        congr 1; simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [selbergIntegrand, ← vandermonde_mul_abs_eq hx.2 (c + c - 1) (by ring)]; ring
      · rw [indicator_of_notMem hx, show (fun y ↦ K x y) = fun _ ↦ 0 from funext fun y ↦
          indicator_of_notMem (fun h : (x, y) ∈ Ω ↦ hx h.1) _, lintegral_zero]
    simp_rw [hinner]
    rw [lintegral_indicator (measurableSet_orderedUnitSimplex (n + 1)),
      lintegral_const_mul _ (measurable_selbergIntegrand a b c).ennreal_ofReal,
      selbergOrderedLIntegral]
  have hrhs : (∫⁻ y, ∫⁻ x, K x y) =
      ENNReal.ofReal (Gamma a * Gamma b * Gamma c ^ n / Gamma (a + b + (n : ℝ) * c)) *
        selbergOrderedLIntegral n (a + c) (b + c) c := by
    let s' : Fin (n + 2) → ℝ := Fin.cons a (Fin.snoc (fun _ : Fin n ↦ c) b)
    have hs'_pos : ∀ m : Fin (n + 2), 0 < s' m :=
      Fin.cases ha (Fin.lastCases (by simpa [s'] using hb) fun _ ↦ by simpa [s'] using hc)
    have hs'_prod : ∏ m : Fin (n + 2), Gamma (s' m) = Gamma a * Gamma b * Gamma c ^ n := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      simp only [s', Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    have hs'_sum : ∑ m : Fin (n + 2), s' m = a + b + (n : ℝ) * c := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [s', Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hinner : ∀ y : Fin n → ℝ, (∫⁻ x, K x y) =
        (orderedUnitSimplex n).indicator
          (fun y ↦
            ENNReal.ofReal (Gamma a * Gamma b * Gamma c ^ n / Gamma (a + b + (n : ℝ) * c)) *
              ENNReal.ofReal (selbergIntegrand (a + c) (b + c) c y)) y := fun y ↦ by
      by_cases hy : y ∈ orderedUnitSimplex n
      · rw [indicator_of_mem hy]
        have hpy_nn : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |y j - y i| :=
          Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
        have hslice : (fun x ↦ K x y) =
            (dixonInterlacingBox (augNodes y)).indicator (fun x ↦
              ENNReal.ofReal (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |y j - y i|) *
                ENNReal.ofReal (dixonIntegrand (augNodes y) s' x)) := funext fun x ↦ by
          by_cases hx : x ∈ dixonInterlacingBox (augNodes y)
          · have hmem : (x, y) ∈ Ω := interlacing_iff_augNodes.mpr ⟨hy, hx⟩
            simp only [K, indicator_of_mem hmem, indicator_of_mem hx, ← ENNReal.ofReal_mul hpy_nn,
              rawK, dixonIntegrand_apply]; congr 1
            have hdix_prod :
                ∏ m : Fin (n + 2), (∏ k : Fin (n + 1), |x k - augNodes y m|) ^ (s' m - 1) =
                  (∏ k : Fin (n + 1), x k ^ (a - 1) * (1 - x k) ^ (b - 1)) *
                    (∏ k : Fin (n + 1), (∏ i : Fin n, |y i - x k|) ^ (c - 1)) := by
              rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun i : Fin (n + 1) ↦
                (∏ k : Fin (n + 1), |x k - augNodes y i.succ|) ^ (s' i.succ - 1))]
              simp only [augNodes, s', Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc,
                Fin.snoc_last]
              have hm0 : (∏ k : Fin (n + 1), |x k - 0|) ^ (a - 1) =
                  ∏ k : Fin (n + 1), x k ^ (a - 1) := by
                rw [prod_rpow_of_nonneg _ (fun _ _ ↦ abs_nonneg _)]
                exact Finset.prod_congr rfl fun k _ ↦ by rw [sub_zero, abs_of_pos (hmem.1.1 k).1]
              have hmlast : (∏ k : Fin (n + 1), |x k - 1|) ^ (b - 1) =
                  ∏ k : Fin (n + 1), (1 - x k) ^ (b - 1) := by
                rw [prod_rpow_of_nonneg _ (fun _ _ ↦ abs_nonneg _)]
                exact Finset.prod_congr rfl fun k _ ↦ by
                  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hmem.1.1 k).2)]
              have hmid : ∏ i : Fin n, (∏ k : Fin (n + 1), |x k - y i|) ^ (c - 1) =
                  ∏ k : Fin (n + 1), (∏ i : Fin n, |y i - x k|) ^ (c - 1) := by
                simp_rw [prod_rpow_of_nonneg _ (fun _ _ ↦ abs_nonneg _)]; rw [Finset.prod_comm]
                exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦
                  by rw [abs_sub_comm]
              rw [hm0, hmlast, hmid, Finset.prod_mul_distrib]; ring
            rw [hdix_prod]; ring
          · have hn : (x, y) ∉ Ω := fun h ↦ hx (interlacing_iff_augNodes.mp h).2
            simp [K, indicator_of_notMem hn, indicator_of_notMem hx]
        rw [hslice, lintegral_indicator (measurableSet_dixonInterlacingBox (augNodes y)),
          lintegral_const_mul _ (measurable_dixonIntegrand _ _).ennreal_ofReal,
          dixon_lintegral (strictMono_augNodes hy) hs'_pos, hs'_prod, hs'_sum,
          ← ENNReal.ofReal_mul hpy_nn,
          ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (mul_nonneg (Gamma_pos_of_pos ha).le
            (Gamma_pos_of_pos hb).le) (pow_nonneg (Gamma_pos_of_pos hc).le _))
            (Gamma_pos_of_pos (by positivity)).le)]
        congr 1; have hv := dixon_augNodes_vandermonde (a := a) (b := b) (c := c) hy
        dsimp only at hv; rw [← hv]; ring
      · rw [indicator_of_notMem hy, show (fun x ↦ K x y) = fun _ ↦ 0 from funext fun x ↦
          indicator_of_notMem (fun h : (x, y) ∈ Ω ↦ hy (interlacing_iff_augNodes.mp h).1) _,
          lintegral_zero]
    simp_rw [hinner]
    rw [lintegral_indicator (measurableSet_orderedUnitSimplex n),
      lintegral_const_mul _ (measurable_selbergIntegrand (a + c) (b + c) c).ennreal_ofReal,
      selbergOrderedLIntegral]
  rwa [hlhs, hrhs] at hswap

private noncomputable def selbergGammaProd (M : ℕ) (a b c : ℝ) : ℝ :=
  ∏ n : Fin M,
    (Gamma (a + n * c) * Gamma (b + n * c) * Gamma (((n : ℝ) + 1) * c + 1)) /
      (Gamma (a + b + ((M : ℝ) + n - 1) * c) * Gamma (1 + c))

private lemma selbergGammaProd_pos (M : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) : 0 < selbergGammaProd M a b c := by
  refine Finset.prod_pos fun n _ ↦ ?_
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n.val
  have hlt : (n : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast n.isLt
  exact div_pos (mul_pos (mul_pos (Gamma_pos_of_pos (by nlinarith))
    (Gamma_pos_of_pos (by nlinarith))) (Gamma_pos_of_pos (by nlinarith)))
    (mul_pos (Gamma_pos_of_pos (by nlinarith)) (Gamma_pos_of_pos (by linarith)))

private lemma selbergOrderedLIntegral_eq_of_pos (M : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    selbergOrderedLIntegral M a b c =
      ENNReal.ofReal (selbergGammaProd M a b c / (M.factorial : ℝ)) := by
  induction M generalizing a b with
  | zero =>
    have huniv : orderedUnitSimplex 0 = Set.univ := by ext x; simp [orderedUnitSimplex, StrictMono]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [MeasureTheory.volume_pi]; simp
    simp [selbergOrderedLIntegral, huniv, selbergIntegrand, selbergGammaProd, hvol]
  | succ n ih =>
    have hrec := selbergOrderedLIntegral_succ n ha hb hc
    rw [ih (by linarith : 0 < a + c) (by linarith : 0 < b + c)] at hrec
    have hA_pos : 0 < Gamma c ^ (n + 1) / Gamma (((n : ℝ) + 1) * c) :=
      div_pos (pow_pos (Gamma_pos_of_pos hc) _) (Gamma_pos_of_pos (by positivity))
    have hB_pos : 0 < Gamma a * Gamma b * Gamma c ^ n / Gamma (a + b + (n : ℝ) * c) :=
      div_pos (mul_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb))
        (pow_pos (Gamma_pos_of_pos hc) _)) (Gamma_pos_of_pos (by positivity))
    rw [← ENNReal.ofReal_mul hB_pos.le] at hrec
    have hstep_alg :
        (Gamma a * Gamma b * Gamma c ^ n / Gamma (a + b + (n : ℝ) * c)) *
            (selbergGammaProd n (a + c) (b + c) c / (n.factorial : ℝ)) =
          (Gamma c ^ (n + 1) / Gamma (((n : ℝ) + 1) * c)) *
            (selbergGammaProd (n + 1) a b c / ((n + 1).factorial : ℝ)) := by
      have hprod_succ : selbergGammaProd (n + 1) a b c =
          ((Gamma a * Gamma b * Gamma (((n : ℝ) + 1) * c + 1)) /
            (Gamma (a + b + (n : ℝ) * c) * Gamma (1 + c))) *
            selbergGammaProd n (a + c) (b + c) c := by
        unfold selbergGammaProd
        simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        have hshift_prod : ∀ x : ℝ, ∏ k : Fin (n + 1), Gamma (x + (k : ℝ) * c) =
            Gamma x * ∏ i : Fin n, Gamma (x + c + (i : ℝ) * c) := fun x ↦ by
          rw [Fin.prod_univ_succ]; simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod,
            CharP.cast_eq_zero, zero_mul, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
        have hc_prod : ∏ k : Fin (n + 1), Gamma (((k : ℝ) + 1) * c + 1) =
            (∏ i : Fin n, Gamma (((i : ℝ) + 1) * c + 1)) * Gamma (((n : ℝ) + 1) * c + 1) := by
          rw [Fin.prod_univ_castSucc]; simp [Fin.val_castSucc]
        have hab_prod :
            ∏ k : Fin (n + 1), Gamma (a + b + (((n + 1 : ℕ) : ℝ) + (k : ℝ) - 1) * c) =
              Gamma (a + b + (n : ℝ) * c) *
                ∏ i : Fin n, Gamma (a + c + (b + c) + ((n : ℝ) + (i : ℝ) - 1) * c) := by
          rw [Fin.prod_univ_succ]; congr 1
          · simp
          · refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; simp [Fin.val_succ]; ring
        rw [hshift_prod a, hshift_prod b, hc_prod, hab_prod, pow_succ]
        have hd1 : Gamma (1 + c) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
        have hd2 : Gamma (a + b + (n : ℝ) * c) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
        have hd3 : ∏ i : Fin n, Gamma (a + c + (b + c) + ((n : ℝ) + (i : ℝ) - 1) * c) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
            have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
            have hlt : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
            exact (Gamma_pos_of_pos (by nlinarith)).ne'
        field_simp [hd1, hd2, hd3, pow_ne_zero n hd1]
      rw [hprod_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hnc_pos : 0 < ((n : ℝ) + 1) * c := by positivity
      rw [Gamma_add_one hnc_pos.ne', show Gamma (1 + c) = c * Gamma c by
        rw [add_comm, Gamma_add_one hc.ne'], pow_succ]
      have hgc_ne : Gamma c ≠ 0 := (Gamma_pos_of_pos hc).ne'
      field_simp [hc.ne', hgc_ne, pow_ne_zero n hgc_ne, (Gamma_pos_of_pos hnc_pos).ne',
        (Gamma_pos_of_pos (by positivity : 0 < a + b + (n : ℝ) * c)).ne',
        (by positivity : (n : ℝ) + 1 ≠ 0),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℝ) ≠ 0)]
    rw [hstep_alg, ENNReal.ofReal_mul hA_pos.le] at hrec
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hA_pos)
      ENNReal.ofReal_ne_top).mp hrec

private lemma strictMono_perm_fin_eq_one {M : ℕ} {σ : Equiv.Perm (Fin M)}
    (hσ : StrictMono σ) : σ = 1 := by
  have hge : ∀ k : ℕ, (hk : k < M) → k ≤ (σ ⟨k, hk⟩).val := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm; exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm))
        (hσ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
  have hsum : ∑ i : Fin M, ((σ i).val - i.val) = 0 := by
    have h1 : ∑ i : Fin M, ((σ i).val - i.val) + ∑ i : Fin M, i.val = ∑ i : Fin M, (σ i).val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hge i.val i.isLt)
    have h2 : ∑ i : Fin M, (σ i).val = ∑ i : Fin M, i.val := Equiv.sum_comp σ Fin.val
    omega
  ext i
  have hi0 : (σ i).val - i.val = 0 := Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hsum.le)
  have hge_i : i.val ≤ (σ i).val := hge i.val i.isLt; change (σ i).val = i.val; omega

private lemma selbergIntegrand_comp_perm {M : ℕ} (a b c : ℝ)
    (σ : Equiv.Perm (Fin M)) (x : Fin M → ℝ) :
    selbergIntegrand a b c (x ∘ σ) = selbergIntegrand a b c x := by
  unfold selbergIntegrand; congr 1
  · exact Equiv.prod_comp σ (fun n ↦ x n ^ (a - 1) * (1 - x n) ^ (b - 1))
  · have hnn : ∀ z : Fin M → ℝ, 0 ≤ ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |z k - z j| ^ (2 * c) :=
      fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        rpow_nonneg (abs_nonneg _) _
    have hsq_eq : ∀ z : Fin M → ℝ,
        (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |z k - z j| ^ (2 * c)) ^ 2 =
          ∏ j : Fin M, ∏ k ∈ Finset.univ.erase j, |z k - z j| ^ (2 * c) := fun z ↦ by
      simp_rw [prod_erase_eq_Iio_mul_Ioi, Finset.prod_mul_distrib]
      have hswap1 : ∏ j : Fin M, ∏ k ∈ Finset.Iio j, |z k - z j| ^ (2 * c) =
          ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |z j - z k| ^ (2 * c) :=
        Finset.prod_comm' fun _ _ ↦ by simp
      have hswap2 : ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |z j - z k| ^ (2 * c) =
          ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |z k - z j| ^ (2 * c) :=
        Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [abs_sub_comm]
      rw [hswap1, hswap2, sq]
    refine (sq_eq_sq₀ (hnn (x ∘ σ)) (hnn x)).mp ?_
    rw [hsq_eq (x ∘ σ), hsq_eq x]; simp only [Function.comp_apply]
    rw [← Equiv.prod_comp σ (fun j ↦ ∏ k ∈ Finset.univ.erase j, |x k - x j| ^ (2 * c))]
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_nbij σ
      (fun k hk ↦ Finset.mem_erase.mpr
        ⟨σ.injective.ne (Finset.ne_of_mem_erase hk), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun l hl ↦ ⟨σ.symm l, Finset.mem_erase.mpr
        ⟨fun h ↦ Finset.ne_of_mem_erase hl (by simpa using congr_arg σ h), Finset.mem_univ _⟩,
        σ.apply_symm_apply l⟩) fun _ _ ↦ rfl

private lemma volume_diag_hyperplane_eq_zero {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    (volume : Measure (Fin M → ℝ)) {x | x i = x j} = 0 := by
  let L : (Fin M → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (Fin M → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin M → ℝ) →ₗ[ℝ] ℝ)
  have hsub : {x : Fin M → ℝ | x i = x j} = (LinearMap.ker L : Set (Fin M → ℝ)) := by
    ext x; simp [L, sub_eq_zero]
  rw [hsub]; exact Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ by
    have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    simp [L, Pi.single_eq_of_ne hij.symm] at hmem

private lemma selberg_lintegral_Ioo_of_pos (M : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫⁻ x in (Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1),
        ENNReal.ofReal (selbergIntegrand a b c x) =
      ENNReal.ofReal (selbergGammaProd M a b c) := by
  let chamber : Equiv.Perm (Fin M) → Set (Fin M → ℝ) := fun σ ↦ {x | x ∘ σ ∈ orderedUnitSimplex M}
  let e : Equiv.Perm (Fin M) → (Fin M → ℝ) ≃ᵐ (Fin M → ℝ) :=
    fun σ ↦ (MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ ℝ) σ).symm
  have he_apply : ∀ σ (x : Fin M → ℝ), e σ x = x ∘ σ := fun σ x ↦ by
    ext i; exact Equiv.piCongrLeft_symm_apply _ _ _ i
  have hpre : ∀ σ, chamber σ = e σ ⁻¹' orderedUnitSimplex M := fun σ ↦ by
    ext x; simp [chamber, he_apply]
  have hch_meas : ∀ σ, MeasurableSet (chamber σ) := fun σ ↦ by
    rw [hpre σ]; exact (measurableSet_orderedUnitSimplex M).preimage (e σ).measurable
  have hch_disj : Pairwise (Function.onFun Disjoint chamber) := fun σ τ hne ↦
    Set.disjoint_left.mpr fun x hxσ hxτ ↦ hne <| inv_mul_eq_one.mp <|
      strictMono_perm_fin_eq_one fun i j hij ↦ by
        by_contra! hle; rcases eq_or_lt_of_le hle with heq | hlt
        · exact hij.ne ((σ⁻¹ * τ).injective heq.symm)
        · have h1 : (x ∘ σ) ((σ⁻¹ * τ) j) < (x ∘ σ) ((σ⁻¹ * τ) i) := hxσ.2 hlt
          have h2 : (x ∘ τ) i < (x ∘ τ) j := hxτ.2 hij
          simp only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
            Equiv.apply_symm_apply] at h1 h2; exact lt_asymm h1 h2
  have hch_sub : (⋃ σ : Equiv.Perm (Fin M), chamber σ) ⊆
      Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1 := by
    rintro x ⟨_, ⟨σ, rfl⟩, hxσ⟩ i _; simpa [Function.comp_apply] using hxσ.1 (σ.symm i)
  have hdiff_null : volume ((Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1) \
      ⋃ σ : Equiv.Perm (Fin M), chamber σ) = 0 := by
    refine measure_mono_null (t := ⋃ i : Fin M, ⋃ j ∈ Finset.univ.erase i, {x | x i = x j})
      (fun x ⟨hx_box, hx_not⟩ ↦ ?_)
      (measure_iUnion_null fun i ↦ (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
        fun j hj ↦ volume_diag_hyperplane_eq_zero (Finset.ne_of_mem_erase hj).symm)
    by_contra hno_eq
    have hinj : Function.Injective x := fun i j hij ↦ by
      by_contra hne; exact hno_eq (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr
        ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, hij⟩⟩)
    exact hx_not (mem_iUnion.mpr ⟨Tuple.sort x, fun i ↦ hx_box (Tuple.sort x i) (mem_univ _),
      (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)⟩)
  have hae_eq : (⋃ σ : Equiv.Perm (Fin M), chamber σ) =ᵐ[volume]
      Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1 :=
    ae_eq_set.mpr ⟨measure_mono_null (sdiff_subset_iff.mpr (by simp [hch_sub])) measure_empty,
      hdiff_null⟩
  have hperm_eq : ∀ σ : Equiv.Perm (Fin M),
      ∫⁻ x in chamber σ, ENNReal.ofReal (selbergIntegrand a b c x) =
        selbergOrderedLIntegral M a b c := fun σ ↦ by
    have hmp : MeasurePreserving (e σ) volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : Fin M ↦ ℝ) σ).symm
    have hcongr : ∫⁻ x in e σ ⁻¹' orderedUnitSimplex M, ENNReal.ofReal (selbergIntegrand a b c x) =
        ∫⁻ x in e σ ⁻¹' orderedUnitSimplex M, ENNReal.ofReal (selbergIntegrand a b c (e σ x)) :=
      lintegral_congr fun x ↦ by rw [he_apply, selbergIntegrand_comp_perm]
    rw [hpre σ, hcongr, hmp.setLIntegral_comp_preimage_emb (e σ).measurableEmbedding
      (fun y ↦ ENNReal.ofReal (selbergIntegrand a b c y)) (orderedUnitSimplex M)]; rfl
  have hunion : (⋃ σ : Equiv.Perm (Fin M), chamber σ) =
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), chamber σ := by simp
  rw [← setLIntegral_congr hae_eq, hunion,
    lintegral_biUnion_finset (fun _ _ _ _ hne ↦ hch_disj hne) (fun σ _ ↦ hch_meas σ)]
  simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, selbergOrderedLIntegral_eq_of_pos M ha hb hc]
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_div_cancel₀ _ hfac_pos.ne']

/-- Selberg's integrand is Lebesgue integrable on the closed unit cube $[0, 1]^M$ for
`0 < a`, `0 < b`, and `0 ≤ c`. -/
theorem integrableOn_selberg_Icc (M : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    IntegrableOn
      (fun x : Fin M → ℝ ↦
        (∏ n : Fin M, x n ^ (a - 1) * (1 - x n) ^ (b - 1)) *
          (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c)))
      (Set.pi Set.univ fun _ : Fin M ↦ Icc (0 : ℝ) 1) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [mul_zero, rpow_zero, Finset.prod_const_one, mul_one]
    rw [IntegrableOn, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ ↦ integrableOn_Icc_rpow_one_sub_rpow ha hb
  · change IntegrableOn (selbergIntegrand a b c) _
    have hae : (Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1) =ᵐ[volume]
        (Set.pi Set.univ fun _ : Fin M ↦ Icc (0 : ℝ) 1) := by
      rw [MeasureTheory.volume_pi]; exact Measure.pi_Ioo_ae_eq_pi_Icc
    refine (integrableOn_congr_set_ae hae).mp
      ⟨(measurable_selbergIntegrand a b c).aestronglyMeasurable, ?_⟩
    have hnn : 0 ≤ᵐ[volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1)]
        selbergIntegrand a b c := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with x hx
      exact selbergIntegrand_nonneg_of_mem_Icc a b c fun n ↦ Ioo_subset_Icc_self (hx n (mem_univ n))
    rw [hasFiniteIntegral_iff_ofReal hnn, selberg_lintegral_Ioo_of_pos M ha hb hc_pos]
    exact ENNReal.ofReal_lt_top

/-- **Selberg's integral** on $[0, 1]^M$: for every $M \in \mathbb{N}$ and real parameters
$a > 0$, $b > 0$, and $c \ge 0$,
$$\int_{[0, 1]^M} \left(\prod_{n=0}^{M-1} x_n^{a - 1}(1 - x_n)^{b - 1}\right)
  \prod_{0 \le j < k < M} |x_k - x_j|^{2c} \, dx
  = \prod_{n=0}^{M-1}
      \frac{\Gamma(a + n c)\,\Gamma(b + n c)\,\Gamma((n + 1)c + 1)}
           {\Gamma(a + b + (M + n - 1)c)\,\Gamma(1 + c)}.$$ -/
theorem selberg_integral_Icc (M : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    ∫ x in Set.pi Set.univ (fun _ : Fin M ↦ Icc (0 : ℝ) 1),
        (∏ n : Fin M, x n ^ (a - 1) * (1 - x n) ^ (b - 1)) *
          (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c)) =
      ∏ n : Fin M,
        (Gamma (a + n * c) * Gamma (b + n * c) * Gamma (((n : ℝ) + 1) * c + 1)) /
          (Gamma (a + b + ((M : ℝ) + n - 1) * c) * Gamma (1 + c)) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [mul_zero, rpow_zero, Finset.prod_const_one, mul_one, add_zero, zero_add, Gamma_one]
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_pow (f := fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)),
      Fintype.card_fin, integral_Icc_rpow_one_sub_rpow ha hb, beta_eq_Gamma_mul_div ha hb,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hae : (Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1) =ᵐ[volume]
        (Set.pi Set.univ fun _ : Fin M ↦ Icc (0 : ℝ) 1) := by
      rw [MeasureTheory.volume_pi]; exact Measure.pi_Ioo_ae_eq_pi_Icc
    rw [← setIntegral_congr_set hae]
    have hint_ioo : IntegrableOn (selbergIntegrand a b c)
        (Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1) :=
      (integrableOn_congr_set_ae hae).mpr (integrableOn_selberg_Icc M ha hb hc)
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Ioo (0 : ℝ) 1)]
        selbergIntegrand a b c := by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)] with x hx
      exact selbergIntegrand_nonneg_of_mem_Icc a b c fun n ↦ Ioo_subset_Icc_self (hx n (mem_univ n))
    have hlint := ofReal_integral_eq_lintegral_ofReal hint_ioo hnn_ae
    rw [selberg_lintegral_Ioo_of_pos M ha hb hc_pos] at hlint
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x hx ↦
        selbergIntegrand_nonneg_of_mem_Icc a b c fun n ↦ Ioo_subset_Icc_self (hx n (mem_univ n)))
      (selbergGammaProd_pos M ha hb hc).le).mp hlint

/-- **Selberg's integral** with respect to the product measure
`Measure.pi (fun _ : Fin M ↦ volume.restrict (Set.Icc 0 1))`. -/
theorem selberg_integral_pi_Icc (M : ℕ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    ∫ x : Fin M → ℝ,
        (∏ n : Fin M, x n ^ (a - 1) * (1 - x n) ^ (b - 1)) *
          (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c))
        ∂Measure.pi (fun _ : Fin M ↦ volume.restrict (Icc (0 : ℝ) 1)) =
      ∏ n : Fin M,
        (Gamma (a + n * c) * Gamma (b + n * c) * Gamma (((n : ℝ) + 1) * c + 1)) /
          (Gamma (a + b + ((M : ℝ) + n - 1) * c) * Gamma (1 + c)) := by
  rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]; exact selberg_integral_Icc M ha hb hc

/-! ### Concrete witnesses and endpoint sharpness -/

/-- Concrete evaluation of Selberg's integral for $M = 2$ and $a = b = c = 1$:
$$\int_{[0, 1]^2} |x_1 - x_0|^2 \, dx = \frac{1}{6}.$$ -/
theorem selberg_integral_two_one_one_one :
    ∫ x in Set.pi Set.univ (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1),
        (∏ n : Fin 2, x n ^ ((1 : ℝ) - 1) * (1 - x n) ^ ((1 : ℝ) - 1)) *
          (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * (1 : ℝ))) = 1 / 6 := by
  rw [selberg_integral_Icc 2 one_pos one_pos zero_le_one, Fin.prod_univ_two]
  norm_num [Gamma_one, show Gamma 2 = 1 by simp, show Gamma 3 = 2 by simp [Nat.factorial],
    show Gamma 4 = 6 by simp [Nat.factorial]]

/-- Concrete evaluation of Selberg's integral for $M = 3$ and $a = b = c = 1$, yielding
$\frac{1}{360}$. -/
theorem selberg_integral_three_one_one_one :
    ∫ x in Set.pi Set.univ (fun _ : Fin 3 ↦ Icc (0 : ℝ) 1),
        (∏ n : Fin 3, x n ^ ((1 : ℝ) - 1) * (1 - x n) ^ ((1 : ℝ) - 1)) *
          (∏ j : Fin 3, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * (1 : ℝ))) = 1 / 360 := by
  rw [selberg_integral_Icc 3 one_pos one_pos zero_le_one, Fin.prod_univ_three]
  norm_num [Gamma_one, show Gamma 2 = 1 by simp, show Gamma 3 = 2 by simp [Nat.factorial],
    show Gamma 4 = 6 by simp [Nat.factorial], show Gamma 5 = 24 by simp [Nat.factorial],
    show Gamma 6 = 120 by simp [Nat.factorial]]

private lemma min_rpow_one_le_of_mem_Ioo {δ u : ℝ} (hδ : 0 < δ) (hu : u ∈ Ioo δ 1) (p : ℝ) :
    min (δ ^ p) 1 ≤ u ^ p := by
  rcases le_or_gt 0 p with hp | hp
  · exact (min_le_left _ _).trans (rpow_le_rpow hδ.le hu.1.le hp)
  · exact (min_le_right _ _).trans
      (by simpa using rpow_le_rpow_of_exponent_ge (hδ.trans hu.1) hu.2.le hp.le)

/-- Sharpness of the hypothesis `0 < a` in `Real.integrableOn_selberg_Icc`: for every $M \ge 1$
and every $a \le 0$, $b, c \in \mathbb{R}$, Selberg's integrand fails to be Lebesgue integrable
on $[0, 1]^M$. -/
theorem not_integrableOn_selberg_Icc_of_nonpos_left {M : ℕ} (hM : 1 ≤ M) {a b c : ℝ}
    (ha : a ≤ 0) :
    ¬ IntegrableOn
      (fun x : Fin M → ℝ ↦
        (∏ n : Fin M, x n ^ (a - 1) * (1 - x n) ^ (b - 1)) *
          (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c)))
      (Set.pi Set.univ fun _ : Fin M ↦ Icc (0 : ℝ) 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM; intro hint
  let δ : ℝ := 1 / (4 * ((m : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_mul : 4 * ((m : ℝ) + 1) * δ = 1 := by dsimp [δ]; field_simp
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hδ_le : δ ≤ 1 / 4 := by nlinarith
  let B : Fin (m + 1) → Set ℝ := Fin.cons (Ioo (0 : ℝ) (1 / 4)) fun i : Fin m ↦
    Ioo (1 / 2 + (2 * (i.val : ℝ)) * δ) (1 / 2 + (2 * (i.val : ℝ) + 1) * δ)
  have hB_meas : ∀ k, MeasurableSet (B k) := Fin.cases measurableSet_Ioo fun _ ↦ measurableSet_Ioo
  have hB_succ : ∀ {x : Fin (m + 1) → ℝ}, x ∈ Set.pi Set.univ B → ∀ i : Fin m,
      1 / 2 + 2 * (i.val : ℝ) * δ < x i.succ ∧ x i.succ < 1 / 2 + (2 * (i.val : ℝ) + 1) * δ ∧
        δ < x i.succ ∧ x i.succ < 1 - δ := fun hx i ↦ by
    have hi := hx i.succ (mem_univ i.succ); simp only [B, Fin.cons_succ, Set.mem_Ioo] at hi
    have hilt : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
    have hlo : 0 ≤ 2 * (i.val : ℝ) * δ := by positivity
    have hhi : (2 * (i.val : ℝ) + 1) * δ ≤ 1 / 2 - δ := by nlinarith
    exact ⟨hi.1, hi.2, by linarith, by linarith⟩
  have hB_sub : Set.pi Set.univ B ⊆ Set.pi Set.univ fun _ : Fin (m + 1) ↦ Icc (0 : ℝ) 1 := by
    intro x hx k _; refine Fin.cases ?_ (fun i ↦ ?_) k
    · have h0 := hx 0 (mem_univ 0); simp only [B, Fin.cons_zero, Set.mem_Ioo] at h0
      exact ⟨h0.1.le, by linarith [h0.2]⟩
    · exact ⟨by linarith [(hB_succ hx i).2.2.1], by linarith [(hB_succ hx i).2.2.2]⟩
  let ma : ℝ := min (δ ^ (a - 1)) 1
  let mb : ℝ := min (δ ^ (b - 1)) 1
  let mc : ℝ := min (δ ^ (2 * c)) 1
  let C : ℝ := mb * (∏ _ : Fin m, (ma * mb)) * (∏ j : Fin (m + 1), ∏ _ ∈ Finset.Ioi j, mc)
  have hC_pos : 0 < C := mul_pos (mul_pos (lt_min (rpow_pos_of_pos hδ_pos _) one_pos)
      (Finset.prod_pos fun _ _ ↦ mul_pos (lt_min (rpow_pos_of_pos hδ_pos _) one_pos)
        (lt_min (rpow_pos_of_pos hδ_pos _) one_pos)))
    (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ lt_min (rpow_pos_of_pos hδ_pos _) one_pos)
  have hdom : IntegrableOn (fun x : Fin (m + 1) → ℝ ↦ C * (x 0) ^ (-1 : ℝ))
      (Set.pi Set.univ B) := by
    refine (hint.mono_set hB_sub).mono' ((((measurable_pi_apply (0 : Fin (m + 1)) :
        Measurable fun x : Fin (m + 1) → ℝ ↦ x 0).pow_const (-1 : ℝ)).const_mul C
        ).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hB_meas)] with x hx
    have hx0 := hx 0 (mem_univ 0); simp only [B, Fin.cons_zero, Set.mem_Ioo] at hx0
    rw [Real.norm_of_nonneg (mul_nonneg hC_pos.le (rpow_nonneg hx0.1.le _))]
    have h1x0 : 1 - x 0 ∈ Ioo δ 1 := ⟨by linarith [hx0.2], by linarith [hx0.1]⟩
    have hxi : ∀ i : Fin m, x i.succ ∈ Ioo δ 1 ∧ 1 - x i.succ ∈ Ioo δ 1 := fun i ↦
      ⟨⟨(hB_succ hx i).2.2.1, by linarith [(hB_succ hx i).2.2.2]⟩,
        ⟨by linarith [(hB_succ hx i).2.2.2], by linarith [(hB_succ hx i).2.2.1]⟩⟩
    have hdiff : ∀ j : Fin (m + 1), ∀ k ∈ Finset.Ioi j, |x k - x j| ∈ Ioo δ 1 := fun j k hjk ↦ by
      have hjlt : j < k := Finset.mem_Ioi.mp hjk
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i₂, rfl⟩
        · exact absurd hjlt (lt_irrefl 0)
        · have hb₂ := hB_succ hx i₂; have hlo : 0 ≤ 2 * (i₂.val : ℝ) * δ := by positivity
          rw [abs_of_pos (by linarith [hb₂.1, hx0.2])]
          exact ⟨by linarith [hb₂.1, hx0.2], by linarith [hb₂.2.2.2, hx0.1]⟩
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i₂, rfl⟩
        · exact absurd hjlt (Fin.not_lt_zero _)
        · have hb₁ := hB_succ hx i₁; have hb₂ := hB_succ hx i₂
          have hi₁₂ : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) :=
            by exact_mod_cast Fin.succ_lt_succ_iff.mp hjlt
          have hgap : 1 * δ ≤ (2 * (i₂.val : ℝ) - (2 * (i₁.val : ℝ) + 1)) * δ :=
            mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
          rw [abs_of_pos (by linarith [hb₁.2.1, hb₂.1])]
          exact ⟨by linarith [hb₁.2.1, hb₂.1], by linarith [hb₁.2.2.1, hb₂.2.2.2]⟩
    have hma_nn : 0 ≤ ma := le_min (rpow_nonneg hδ_pos.le _) zero_le_one
    have hmb_nn : 0 ≤ mb := le_min (rpow_nonneg hδ_pos.le _) zero_le_one
    have hmc_nn : 0 ≤ mc := le_min (rpow_nonneg hδ_pos.le _) zero_le_one
    have h0_le : (x 0) ^ (-1 : ℝ) * mb ≤ (x 0) ^ (a - 1) * (1 - x 0) ^ (b - 1) :=
      mul_le_mul (rpow_le_rpow_of_exponent_ge hx0.1 (by linarith [hx0.2]) (by linarith))
        (min_rpow_one_le_of_mem_Ioo hδ_pos h1x0 _) hmb_nn (rpow_nonneg hx0.1.le _)
    have htail_le : (∏ _ : Fin m, (ma * mb)) ≤
        ∏ i : Fin m, ((x i.succ) ^ (a - 1) * (1 - x i.succ) ^ (b - 1)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hma_nn hmb_nn) fun i _ ↦
        mul_le_mul (min_rpow_one_le_of_mem_Ioo hδ_pos (hxi i).1 _)
          (min_rpow_one_le_of_mem_Ioo hδ_pos (hxi i).2 _) hmb_nn
          (rpow_nonneg (hδ_pos.trans (hxi i).1.1).le _)
    have hvand_le : (∏ j : Fin (m + 1), ∏ _ ∈ Finset.Ioi j, mc) ≤
        ∏ j : Fin (m + 1), ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * c) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hmc_nn) fun j _ ↦
        Finset.prod_le_prod₀ (fun _ _ ↦ hmc_nn) fun k hk ↦
          min_rpow_one_le_of_mem_Ioo hδ_pos (hdiff j k hk) _
    have hp0_nn : 0 ≤ x 0 ^ (a - 1) * (1 - x 0) ^ (b - 1) :=
      mul_nonneg (rpow_nonneg hx0.1.le _) (rpow_nonneg (by linarith [hx0.2]) _)
    have hpt_nn : 0 ≤ ∏ i : Fin m, ((x i.succ) ^ (a - 1) * (1 - x i.succ) ^ (b - 1)) :=
      Finset.prod_nonneg fun i _ ↦ mul_nonneg (rpow_nonneg (hδ_pos.trans (hxi i).1.1).le _)
        (rpow_nonneg (hδ_pos.trans (hxi i).2.1).le _)
    rw [Fin.prod_univ_succ, show C * (x 0) ^ (-1 : ℝ) =
      (((x 0) ^ (-1 : ℝ) * mb) * ∏ _ : Fin m, (ma * mb)) *
        (∏ j : Fin (m + 1), ∏ _ ∈ Finset.Ioi j, mc) by dsimp [C]; ring]
    exact mul_le_mul (mul_le_mul h0_le htail_le
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg hma_nn hmb_nn) hp0_nn) hvand_le
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hmc_nn) (mul_nonneg hp0_nn hpt_nn)
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.pi Set.univ B)]
      fun x : Fin (m + 1) → ℝ ↦ C * (x 0) ^ (-1 : ℝ) := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi hB_meas)] with x hx
    have hx0 := hx 0 (mem_univ 0); simp only [B, Fin.cons_zero, Set.mem_Ioo] at hx0
    exact mul_nonneg hC_pos.le (rpow_nonneg hx0.1.le _)
  have hfin := (hasFiniteIntegral_iff_ofReal hnn_ae).mp hdom.2
  let f : Fin (m + 1) → ℝ → ℝ≥0∞ :=
    Fin.cons (fun t ↦ ENNReal.ofReal (C * t ^ (-1 : ℝ))) (fun _ _ ↦ 1)
  have hf_meas : ∀ k, Measurable (f k) :=
    Fin.cases ((measurable_id.pow_const (-1 : ℝ)).const_mul C).ennreal_ofReal
      fun _ ↦ measurable_const
  have hprod_eq : ∫⁻ x in Set.pi Set.univ B, ENNReal.ofReal (C * (x 0) ^ (-1 : ℝ)) =
      (∫⁻ t in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (C * t ^ (-1 : ℝ))) *
        ∏ i : Fin m, volume (B i.succ) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    have hfun : (fun x : Fin (m + 1) → ℝ ↦ ENNReal.ofReal (C * (x 0) ^ (-1 : ℝ))) =
        fun x ↦ ∏ k : Fin (m + 1), f k (x k) := by ext x; rw [Fin.prod_univ_succ]; simp [f]
    rw [hfun, TauCeti.lintegral_fintype_prod_eq_prod _ hf_meas, Fin.prod_univ_succ]; simp [f, B]
  rw [hprod_eq] at hfin
  have hvol_ne0 : ∏ i : Fin m, volume (B i.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      simp only [B, Fin.cons_succ, Real.volume_Ioo]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have h1d_fin : ∫⁻ t in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (C * t ^ (-1 : ℝ)) < ⊤ := by
    by_contra! htop; rw [top_unique htop, ENNReal.top_mul hvol_ne0] at hfin; exact lt_irrefl ⊤ hfin
  have h1d_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 4)) := by
    have hC1d : IntegrableOn (fun t : ℝ ↦ C * t ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 4)) := by
      refine ⟨((measurable_id.pow_const (-1 : ℝ)).const_mul C).aestronglyMeasurable, ?_⟩
      have hnn1d : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 4))]
          fun t : ℝ ↦ C * t ^ (-1 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact mul_nonneg hC_pos.le (rpow_nonneg ht.1.le _)
      exact (hasFiniteIntegral_iff_ofReal hnn1d).mpr h1d_fin
    exact IntegrableOn.congr_fun (hC1d.const_mul C⁻¹)
      (fun t _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]) measurableSet_Ioo
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp h1d_int]

end Real
