module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiProduct.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Koornwinder's Positive Jacobi Product Formula

Proves Koornwinder's positive Jacobi product formula
`Polynomial.jacobiPoly_div_eval_one_mul_eq_integral` for `-1 / 2 < β`, `β < α`, `n : ℕ`, and
`x, y ∈ [-1, 1]` by constructing the bivariate polynomial averaging kernel `koornwinderAvgPoly`,
verifying the radial and angular boundary terms vanish via integration by parts, and matching the
Jacobi ODE on `(-1, 1)` followed by closure to `[-1, 1]`.

## Main declarations

* `Polynomial.jacobiPoly_div_eval_one_mul_eq_integral`.

## References

* K. Castillo, P.-C. Hang, *Equal-Phase Monotonicity for Weighted Jacobi-Radau Functions and
  Jacobi Lebesgue Constants*, arXiv:2609.13030 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

private lemma sum_triple_sigma {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → ℕ → ℕ → α) :
    ∑ k ∈ range n, ∑ j ∈ range (k + 1), ∑ i ∈ range (k - j + 1), f k j i =
      ∑ t ∈ (range n).sigma (fun k ↦ (range (k + 1)).sigma fun j ↦ range (k - j + 1)),
        f t.1 t.2.1 t.2.2 := by
  simp_rw [fun k ↦ Finset.sum_sigma' (s := range (k + 1)) (t := fun j ↦ range (k - j + 1))
    (f := fun j i ↦ f k j i)]
  exact Finset.sum_sigma' (s := range n)
    (t := fun k ↦ (range (k + 1)).sigma fun j ↦ range (k - j + 1)) (f := fun k s ↦ f k s.1 s.2)

private lemma hasDerivAt_eval_two_sub_one_comp (P : ℝ[X]) (f : ℝ → ℝ) {f' s : ℝ}
    (hf : HasDerivAt f f' s) :
    HasDerivAt (fun v ↦ P.eval (2 * f v - 1)) (2 * P.derivative.eval (2 * f s - 1) * f') s := by
  have hf2 : HasDerivAt (fun v ↦ 2 * f v - 1) (2 * f') s :=
    ((hf.const_mul 2).sub_const 1).congr_deriv (by ring)
  refine ((P.hasDerivAt (2 * f s - 1)).comp s hf2).congr_deriv ?_; ring

private lemma hasDerivAt_cos_two_mul (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.cos (2 * v)) (-2 * Real.sin (2 * u)) u := by
  have h : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  refine ((Real.hasDerivAt_cos (2 * u)).comp u h).congr_deriv ?_; ring

private lemma hasDerivAt_sin_two_mul (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.sin (2 * v)) (2 * Real.cos (2 * u)) u := by
  have h : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  refine ((Real.hasDerivAt_sin (2 * u)).comp u h).congr_deriv ?_; ring

section KoornwinderProduct

private def kw (phi u r ψ : ℝ) : ℝ :=
  Real.cos u ^ 2 * Real.cos phi ^ 2 + r ^ 2 * Real.sin u ^ 2 * Real.sin phi ^ 2 +
    2 * r * Real.sin u * Real.cos u * Real.sin phi * Real.cos phi * Real.cos ψ

private def kwθ (phi u r ψ : ℝ) : ℝ :=
  2 * Real.sin u * Real.cos u * (r ^ 2 * Real.sin phi ^ 2 - Real.cos phi ^ 2) +
    2 * r * Real.sin phi * Real.cos phi * (Real.cos u ^ 2 - Real.sin u ^ 2) * Real.cos ψ

private def kwθθ (phi u r ψ : ℝ) : ℝ :=
  2 * (Real.cos u ^ 2 - Real.sin u ^ 2) * (r ^ 2 * Real.sin phi ^ 2 - Real.cos phi ^ 2) -
    8 * r * Real.sin u * Real.cos u * Real.sin phi * Real.cos phi * Real.cos ψ

private def kwr (phi u r ψ : ℝ) : ℝ :=
  2 * r * Real.sin u ^ 2 * Real.sin phi ^ 2 +
    2 * Real.sin u * Real.cos u * Real.sin phi * Real.cos phi * Real.cos ψ

private lemma continuous_kw (phi u : ℝ) : Continuous (fun p : ℝ × ℝ ↦ kw phi u p.1 p.2) := by
  dsimp only [kw]; fun_prop

private lemma continuous_kwθ (phi u : ℝ) : Continuous (fun p : ℝ × ℝ ↦ kwθ phi u p.1 p.2) := by
  dsimp only [kwθ]; fun_prop

private lemma continuous_kwr (phi u : ℝ) : Continuous (fun p : ℝ × ℝ ↦ kwr phi u p.1 p.2) := by
  dsimp only [kwr]; fun_prop

private noncomputable def koornwinderArg0 (y : ℝ) : ℝ[X] :=
  C ((1 + y) / 2 - 1) + C ((1 + y) / 2) * X

private noncomputable def koornwinderArg1 (y : ℝ) : ℝ[X] :=
  C ((1 - y) / 2) - C ((1 - y) / 2) * X

private noncomputable def koornwinderAvgPoly (α β : ℝ) (P : ℝ[X]) (y : ℝ) : ℝ[X] :=
  ∑ k ∈ range (P.natDegree + 1), ∑ j ∈ range (k + 1), ∑ i ∈ range (k - j + 1),
    if Even j then
      C (P.coeff k * (k.choose j : ℝ) * ((k - j).choose i : ℝ) * (1 - y ^ 2) ^ (j / 2) *
        (jacobiProductNormConst α β *
          ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
            p.1 ^ (2 * i + j) * (Real.cos p.2) ^ j * jacobiProductWeight α β p)) *
        koornwinderArg0 y ^ (k - j - i) * koornwinderArg1 y ^ i * (1 - X ^ 2) ^ (j / 2)
    else 0

private lemma natDegree_koornwinderAvgPoly_le (α β : ℝ) (P : ℝ[X]) (y : ℝ) :
    (koornwinderAvgPoly α β P y).natDegree ≤ P.natDegree := by
  have hd0 : (koornwinderArg0 y).natDegree ≤ 1 := (natDegree_add_le _ _).trans
    (max_le ((natDegree_C _).le.trans (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hd1 : (koornwinderArg1 y).natDegree ≤ 1 := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C _).le.trans (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    natDegree_sum_le_of_forall_le _ _ fun j hj ↦ natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hkP := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hjk := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hik := Nat.lt_succ_iff.mp (mem_range.mp hi)
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev
    rw [Nat.mul_div_cancel_left m zero_lt_two]
    have h0 : (C (P.coeff k * (k.choose (2 * m) : ℝ) * ((k - 2 * m).choose i : ℝ) *
          (1 - y ^ 2) ^ m * (jacobiProductNormConst α β *
            ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
              p.1 ^ (2 * i + 2 * m) * (Real.cos p.2) ^ (2 * m) *
                jacobiProductWeight α β p)) *
          koornwinderArg0 y ^ (k - 2 * m - i)).natDegree ≤ k - 2 * m - i :=
      (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by nlinarith [hd0]))
    have h1 : (koornwinderArg1 y ^ i).natDegree ≤ i := natDegree_pow_le.trans (by nlinarith [hd1])
    have h2 : ((1 - X ^ 2 : ℝ[X]) ^ m).natDegree ≤ 2 * m := natDegree_pow_le.trans (by
      have hsq : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      nlinarith)
    refine (natDegree_mul_le).trans
      ((add_le_add ((natDegree_mul_le).trans (add_le_add h0 h1)) h2).trans ?_)
    omega
  · simp

private lemma integrableOn_monomial_mul_jacobiProductWeight {α β : ℝ} (hβ : -1 / 2 < β)
    (hβα : β < α) (a b : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ a * (Real.cos p.2) ^ b * jacobiProductWeight α β p)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) volume := by
  refine (integrableOn_jacobiProductWeight hβ hβα).bdd_mul (c := 1) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_nonneg hp.1.1.le]
  exact (mul_le_mul (pow_le_one₀ hp.1.1.le hp.1.2.le)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one p.2)) (by positivity) zero_le_one).trans_eq
    (one_mul _)

private lemma koornwinderAvgPoly_eval {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) (P : ℝ[X])
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    (koornwinderAvgPoly α β P y).eval x =
      jacobiProductNormConst α β * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
        P.eval (jacobiProductArg x y p.1 p.2) * jacobiProductWeight α β p := by
  have hxsq : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hysq : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hint : ∀ k j i : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦
      (P.coeff k * (k.choose j : ℝ) * ((k - j).choose i : ℝ) *
        ((1 + x) * (1 + y) / 2 - 1) ^ (k - j - i) * ((1 - x) * (1 - y) / 2) ^ i *
        Real.sqrt (1 - x ^ 2) ^ j * Real.sqrt (1 - y ^ 2) ^ j) *
      (p.1 ^ (2 * i + j) * (Real.cos p.2) ^ j * jacobiProductWeight α β p))
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) volume := fun k j i ↦
    (integrableOn_monomial_mul_jacobiProductWeight hβ hβα (2 * i + j) j).const_mul _
  have hpt : ∀ p : ℝ × ℝ, P.eval (jacobiProductArg x y p.1 p.2) * jacobiProductWeight α β p =
      ∑ k ∈ range (P.natDegree + 1), ∑ j ∈ range (k + 1), ∑ i ∈ range (k - j + 1),
        (P.coeff k * (k.choose j : ℝ) * ((k - j).choose i : ℝ) *
          ((1 + x) * (1 + y) / 2 - 1) ^ (k - j - i) * ((1 - x) * (1 - y) / 2) ^ i *
          Real.sqrt (1 - x ^ 2) ^ j * Real.sqrt (1 - y ^ 2) ^ j) *
        (p.1 ^ (2 * i + j) * (Real.cos p.2) ^ j * jacobiProductWeight α β p) := by
    intro p
    rw [jacobiProductArg_def,
      show (1 + x) * (1 + y) / 2 + p.1 ^ 2 * ((1 - x) * (1 - y) / 2) +
          p.1 * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos p.2 - 1 =
        (((1 + x) * (1 + y) / 2 - 1) + p.1 ^ 2 * ((1 - x) * (1 - y) / 2)) +
          p.1 * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) * Real.cos p.2 by ring,
      JacobiProduct.poly_eval_add_eq_sum, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_; rw [sum_mul]; refine sum_congr rfl fun j _ ↦ ?_
    rw [add_comm ((1 + x) * (1 + y) / 2 - 1), add_pow, mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul p.1 2 i, pow_add p.1 (2 * i) j]; ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum (range (P.natDegree + 1)) fun k _ ↦
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint k j i,
    mul_sum, koornwinderAvgPoly, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum (range (k + 1)) fun j _ ↦
      integrable_finsetSum _ fun i _ ↦ hint k j i, mul_sum, eval_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum (range (k - j + 1)) fun i _ ↦ hint k j i,
    mul_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_; rw [integral_const_mul]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    simp only [hev, ↓reduceIte, eval_mul, eval_C, eval_pow, koornwinderArg0, koornwinderArg1,
      eval_add, eval_sub, eval_X, eval_one]
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega,
      pow_mul (Real.sqrt (1 - x ^ 2)), Real.sq_sqrt hxsq,
      pow_mul (Real.sqrt (1 - y ^ 2)), Real.sq_sqrt hysq]; ring
  · have hodd : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte, eval_zero]
    have hcongr : ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
          p.1 ^ (2 * i + (2 * m + 1)) * (Real.cos p.2) ^ (2 * m + 1) *
            jacobiProductWeight α β p =
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
          ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β + 1 + (2 * i + (2 * m + 1) : ℕ))) *
            ((Real.sin p.2) ^ (2 * β) * (Real.cos p.2) ^ (2 * m + 1)) := by
      refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hrp : p.1 ^ (2 * i + (2 * m + 1)) * p.1 ^ (2 * β + 1) =
          p.1 ^ (2 * β + 1 + ((2 * i + (2 * m + 1) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast p.1 (2 * i + (2 * m + 1)), ← Real.rpow_add hp.1.1,
          add_comm (2 * β + 1)]
      rw [jacobiProductWeight_def]
      linear_combination (1 - p.1 ^ 2) ^ (α - β - 1) * (Real.sin p.2) ^ (2 * β) *
        (Real.cos p.2) ^ (2 * m + 1) * hrp
    have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun r ↦ (1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β + 1 + (2 * i + (2 * m + 1) : ℕ)))
      (fun ψ ↦ (Real.sin ψ) ^ (2 * β) * (Real.cos ψ) ^ (2 * m + 1))
      (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) Real.pi)
    rw [← Measure.volume_eq_prod] at hprod
    rw [hcongr, hprod, JacobiProduct.integral_Ioo_sin_rpow_mul_cos_pow_odd (2 * β) m, mul_zero]
    ring

private lemma koornwinder_algebraic_gdd (s₁ c₁ s₂ c₂ r cψ sψ : ℝ)
    (h1 : s₁ ^ 2 + c₁ ^ 2 = 1) (h2 : s₂ ^ 2 + c₂ ^ 2 = 1) (hψ : cψ ^ 2 + sψ ^ 2 = 1) :
    s₁ ^ 2 * c₁ ^ 2 * r * (2 * s₁ * c₁ * (r ^ 2 * s₂ ^ 2 - c₂ ^ 2) +
        2 * r * s₂ * c₂ * (c₁ ^ 2 - s₁ ^ 2) * cψ) ^ 2 +
      c₁ ^ 2 * (1 - r ^ 2) * r * (2 * r * s₁ ^ 2 * s₂ ^ 2 + 2 * s₁ * c₁ * s₂ * c₂ * cψ) ^ 2 +
      (c₁ ^ 2 + r ^ 2 * s₁ ^ 2) * (4 * r * s₁ ^ 2 * c₁ ^ 2 * s₂ ^ 2 * c₂ ^ 2 * sψ ^ 2) =
      4 * r * s₁ ^ 2 * c₁ ^ 2 *
        (c₁ ^ 2 * c₂ ^ 2 + r ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 2 * r * s₁ * c₁ * s₂ * c₂ * cψ) *
        (1 - (c₁ ^ 2 * c₂ ^ 2 + r ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 2 * r * s₁ * c₁ * s₂ * c₂ * cψ)) := by
  have hd1 : s₁ ^ 2 + c₁ ^ 2 - 1 = 0 := by linear_combination h1
  have hd2 : s₂ ^ 2 + c₂ ^ 2 - 1 = 0 := by linear_combination h2
  have hdψ : cψ ^ 2 + sψ ^ 2 - 1 = 0 := by linear_combination hψ
  have hcore : (s₁ * c₁ * (r ^ 2 * s₂ ^ 2 - c₂ ^ 2) + r * s₂ * c₂ * (c₁ ^ 2 - s₁ ^ 2) * cψ) ^ 2 +
      (1 - r ^ 2) * (r * s₁ * s₂ ^ 2 + c₁ * s₂ * c₂ * cψ) ^ 2 +
      (c₁ ^ 2 + r ^ 2 * s₁ ^ 2) * s₂ ^ 2 * c₂ ^ 2 * sψ ^ 2 =
      (c₁ ^ 2 * c₂ ^ 2 + r ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 2 * r * s₁ * c₁ * s₂ * c₂ * cψ) *
        (1 - (c₁ ^ 2 * c₂ ^ 2 + r ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 2 * r * s₁ * c₁ * s₂ * c₂ * cψ)) := by
    linear_combination (-s₂ ^ 2 * r ^ 2 + s₂ ^ 2 * c₂ ^ 2 * r ^ 2 * (cψ ^ 2 + sψ ^ 2) +
      s₂ ^ 4 * r ^ 2 + c₁ ^ 2 * c₂ ^ 4 + c₁ ^ 2 * s₂ ^ 2 * c₂ ^ 2 * r ^ 2 * cψ ^ 2 +
      2 * s₁ * c₁ * s₂ * c₂ ^ 3 * r * cψ + 2 * s₁ * c₁ * s₂ ^ 3 * c₂ * r ^ 3 * cψ +
      s₁ ^ 2 * s₂ ^ 2 * c₂ ^ 2 * r ^ 2 * cψ ^ 2 + s₁ ^ 2 * s₂ ^ 4 * r ^ 4) * hd1 +
      (-c₂ ^ 2 * r ^ 2 + c₂ ^ 2 * r ^ 2 * (cψ ^ 2 + sψ ^ 2) + s₂ ^ 2 * r ^ 2 +
      c₁ ^ 2 * c₂ ^ 2 * (cψ ^ 2 + sψ ^ 2) + c₁ ^ 2 * c₂ ^ 2 * r ^ 2 * (1 - cψ ^ 2 - sψ ^ 2) -
      c₁ ^ 2 * s₂ ^ 2 * r ^ 2 + 2 * s₁ * c₁ * s₂ * c₂ * r * cψ) * hd2 +
      (c₂ ^ 2 * r ^ 2 - c₂ ^ 4 * r ^ 2 + c₁ ^ 2 * c₂ ^ 2 - c₁ ^ 2 * c₂ ^ 2 * r ^ 2 -
      c₁ ^ 2 * c₂ ^ 4 + c₁ ^ 2 * c₂ ^ 4 * r ^ 2) * hdψ
  linear_combination 4 * r * s₁ ^ 2 * c₁ ^ 2 * hcore

private lemma koornwinder_algebraic_gd (α β s₁ c₁ s₂ c₂ r cψ : ℝ)
    (h1 : s₁ ^ 2 + c₁ ^ 2 = 1) (h2 : s₂ ^ 2 + c₂ ^ 2 = 1) :
    s₁ ^ 2 * c₁ ^ 2 * r *
        (2 * (c₁ ^ 2 - s₁ ^ 2) * (r ^ 2 * s₂ ^ 2 - c₂ ^ 2) -
          8 * r * s₁ * c₁ * s₂ * c₂ * cψ) +
      s₁ * c₁ * r * ((2 * α + 1) * c₁ ^ 2 - (2 * β + 1) * s₁ ^ 2) *
        (2 * s₁ * c₁ * (r ^ 2 * s₂ ^ 2 - c₂ ^ 2) + 2 * r * s₂ * c₂ * (c₁ ^ 2 - s₁ ^ 2) * cψ) +
      c₁ ^ 2 * ((1 - r ^ 2) * r * (2 * s₁ ^ 2 * s₂ ^ 2) + ((2 * β + 1) - (2 * α + 1) * r ^ 2) *
        (2 * r * s₁ ^ 2 * s₂ ^ 2 + 2 * s₁ * c₁ * s₂ * c₂ * cψ)) +
      (c₁ ^ 2 + r ^ 2 * s₁ ^ 2) * (-2 * (2 * β + 1) * s₁ * c₁ * s₂ * c₂ * cψ) =
      4 * r * s₁ ^ 2 * c₁ ^ 2 * ((β + 1) - (α + β + 2) *
        (c₁ ^ 2 * c₂ ^ 2 + r ^ 2 * s₁ ^ 2 * s₂ ^ 2 + 2 * r * s₁ * c₁ * s₂ * c₂ * cψ)) := by
  have hd1 : s₁ ^ 2 + c₁ ^ 2 - 1 = 0 := by linear_combination h1
  have hd2 : s₂ ^ 2 + c₂ ^ 2 - 1 = 0 := by linear_combination h2
  linear_combination (-4 * c₁ ^ 2 * r - 4 * c₁ ^ 2 * r * β + 4 * c₁ ^ 2 * c₂ ^ 2 * r +
      4 * c₁ ^ 2 * c₂ ^ 2 * r * β + 4 * c₁ ^ 2 * s₂ ^ 2 * r + 4 * c₁ ^ 2 * s₂ ^ 2 * r * β +
      2 * s₁ * c₁ ^ 3 * s₂ * c₂ * r ^ 2 * cψ + 4 * s₁ * c₁ ^ 3 * s₂ * c₂ * r ^ 2 * cψ * α +
      4 * s₁ ^ 2 * c₁ ^ 2 * c₂ ^ 2 * r + 4 * s₁ ^ 2 * c₁ ^ 2 * c₂ ^ 2 * r * β +
      4 * s₁ ^ 2 * c₁ ^ 2 * s₂ ^ 2 * r ^ 3 + 4 * s₁ ^ 2 * c₁ ^ 2 * s₂ ^ 2 * r ^ 3 * α +
      2 * s₁ ^ 3 * c₁ * s₂ * c₂ * r ^ 2 * cψ +
      4 * s₁ ^ 3 * c₁ * s₂ * c₂ * r ^ 2 * cψ * β) * hd1 +
    (4 * c₁ ^ 2 * r + 4 * c₁ ^ 2 * r * β - 4 * c₁ ^ 4 * r - 4 * c₁ ^ 4 * r * β) * hd2

private noncomputable def kwBr (P : ℝ[X]) (α β θ phi : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - p.1 ^ 2) * p.1 * (4 * P.derivative.derivative.eval (2 * kw phi θ p.1 p.2 - 1) *
      kwr phi θ p.1 p.2 ^ 2 + 2 * P.derivative.eval (2 * kw phi θ p.1 p.2 - 1) *
      (2 * Real.sin θ ^ 2 * Real.sin phi ^ 2)) +
    ((2 * β + 1) - (2 * α + 1) * p.1 ^ 2) * (2 * P.derivative.eval (2 * kw phi θ p.1 p.2 - 1)) *
      kwr phi θ p.1 p.2

private noncomputable def kwBψ (P : ℝ[X]) (β θ phi : ℝ) (p : ℝ × ℝ) : ℝ :=
  4 * p.1 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * Real.sin phi ^ 2 * Real.cos phi ^ 2 *
      Real.sin p.2 ^ 2 * (4 * P.derivative.derivative.eval (2 * kw phi θ p.1 p.2 - 1)) -
    2 * (2 * β + 1) * Real.sin θ * Real.cos θ * Real.sin phi * Real.cos phi * Real.cos p.2 *
      (2 * P.derivative.eval (2 * kw phi θ p.1 p.2 - 1))

private lemma continuous_kwBr (P : ℝ[X]) (α β θ phi : ℝ) : Continuous (kwBr P α β θ phi) := by
  have := continuous_kw phi θ; have := continuous_kwr phi θ
  change Continuous fun p : ℝ × ℝ ↦ _; dsimp only [kwBr]; fun_prop

private lemma continuous_kwBψ (P : ℝ[X]) (β θ phi : ℝ) : Continuous (kwBψ P β θ phi) := by
  have := continuous_kw phi θ; change Continuous fun p : ℝ × ℝ ↦ _; dsimp only [kwBψ]; fun_prop

private lemma koornwinder_Br_zero {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) (P : ℝ[X])
    {θ phi : ℝ} : ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, (Real.sin θ)⁻¹ ^ 2 *
      kwBr P α β θ phi p * ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) * (Real.sin p.2) ^ (2 * β))
      = 0 := by
  have hint_B := JacobiProduct.integrableOn_cont_mul_weight hβ hβα (2 * β) (by linarith)
    (g := fun p : ℝ × ℝ ↦ (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi p)
    (continuous_const.mul (continuous_kwBr P α β θ phi))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_B
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint_B]
  have hae : (fun ψ ↦ ∫ r in Ioo (0 : ℝ) 1, (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi (r, ψ) *
      ((1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β) * (Real.sin ψ) ^ (2 * β))) =ᵐ[volume.restrict
      (Ioo 0 Real.pi)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ _
    let Fr : ℝ → ℝ := fun r ↦ (1 - r ^ 2) ^ (α - β) * r ^ (2 * β + 1) *
      (2 * P.derivative.eval (2 * kw phi θ r ψ - 1)) * kwr phi θ r ψ
    have hFr_cont : ContinuousOn Fr (Icc 0 1) := by
      have h1 : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α - β)) (Icc 0 1) :=
        (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦
          Or.inr (by linarith)
      have h2 : ContinuousOn (fun r : ℝ ↦ r ^ (2 * β + 1)) (Icc 0 1) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
      have h3 : ContinuousOn (fun r : ℝ ↦ (2 * P.derivative.eval (2 * kw phi θ r ψ - 1)) *
          kwr phi θ r ψ) (Icc 0 1) := Continuous.continuousOn
        (by have := continuous_kw phi θ; have := continuous_kwr phi θ; fun_prop)
      exact ((h1.mul h2).mul h3).congr fun r _ ↦ by dsimp only [Fr, Pi.mul_apply]; ring
    have hFr_d : ∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt Fr (kwBr P α β θ phi (r, ψ) * ((1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β))) r := by
      intro r hr
      have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hrp1 : r ^ (2 * β + 1) = r * r ^ (2 * β) := by rw [Real.rpow_add_one hr.1.ne']; ring
      have h1rp : (1 - r ^ 2) ^ (α - β) = (1 - r ^ 2) * (1 - r ^ 2) ^ (α - β - 1) := by
        nth_rw 1 [show α - β = (α - β - 1) + 1 by ring]
        rw [Real.rpow_add_one h1r2.ne', mul_comm]
      have hd12 : HasDerivAt (fun s ↦ (1 - s ^ 2) ^ (α - β) * s ^ (2 * β + 1))
          ((1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β) * ((2 * β + 1) - (2 * α + 1) * r ^ 2)) r := by
        have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r := by
          convert (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r) using 1; ring
        have hd1 : HasDerivAt (fun s ↦ (1 - s ^ 2) ^ (α - β))
            (-2 * (α - β) * r * (1 - r ^ 2) ^ (α - β - 1)) r :=
          (h1s.rpow_const (Or.inl h1r2.ne')).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun s ↦ s ^ (2 * β + 1)) ((2 * β + 1) * r ^ (2 * β)) r :=
          (Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).congr_deriv (by rw [add_sub_cancel_right])
        refine (hd1.mul hd2).congr_deriv ?_; rw [hrp1, h1rp]; ring
      have hdw_r : HasDerivAt (fun s ↦ kw phi θ s ψ) (kwr phi θ r ψ) r := by
        convert (((hasDerivAt_pow 2 r).mul_const (Real.sin θ ^ 2)).mul_const (Real.sin phi ^ 2)).add
          ((hasDerivAt_id r).const_mul (2 * Real.sin θ * Real.cos θ * Real.sin phi * Real.cos phi *
            Real.cos ψ)) |>.add_const (Real.cos θ ^ 2 * Real.cos phi ^ 2) using 1
        · ext s; dsimp only [kw]; simp only [Pi.add_apply, id_eq]; ring
        · dsimp only [kwr]; ring
      have hdg' : HasDerivAt (fun s ↦ 2 * P.derivative.eval (2 * kw phi θ s ψ - 1))
          (4 * P.derivative.derivative.eval (2 * kw phi θ r ψ - 1) * kwr phi θ r ψ) r := by
        refine ((hasDerivAt_eval_two_sub_one_comp P.derivative (fun s ↦ kw phi θ s ψ)
          hdw_r).const_mul 2 |>.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_; ring
      have hdwr : HasDerivAt (fun s ↦ kwr phi θ s ψ) (2 * Real.sin θ ^ 2 * Real.sin phi ^ 2) r := by
        convert ((hasDerivAt_id r).const_mul (2 * Real.sin θ ^ 2 * Real.sin phi ^ 2)).add_const
          (2 * Real.sin θ * Real.cos θ * Real.sin phi * Real.cos phi * Real.cos ψ) using 1
        · ext s; dsimp only [kwr]; simp only [id_eq]; ring
        · ring
      refine ((hd12.mul (hdg'.mul hdwr)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only [Fr, Pi.mul_apply]; ring)).congr_deriv ?_
      rw [hrp1, h1rp]; dsimp only [kwBr]; simp only [Pi.mul_apply]; ring
    have hint_r : IntervalIntegrable (fun r ↦ kwBr P α β θ phi (r, ψ) *
        ((1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β))) volume 0 1 := by
      have hc : ContinuousOn (fun r ↦ kwBr P α β θ phi (r, ψ)) (uIcc 0 1) :=
        ((continuous_kwBr P α β θ phi).comp (continuous_id.prodMk continuous_const)).continuousOn
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (JacobiProduct.integrableOn_rpow_one_sub_sq_mul_rpow (by linarith)
          (by linarith))).continuousOn_mul hc
    have hz := JacobiProduct.integral_Ioo_eq_zero_of_hasDerivAt zero_le_one Fr _ hFr_cont
      (by simp [Fr, Real.zero_rpow (by linarith : 2 * β + 1 ≠ 0)])
      (by simp [Fr, Real.zero_rpow (by linarith : α - β ≠ 0)]) hFr_d hint_r
    dsimp only [Pi.zero_apply]
    rw [show ∫ r in Ioo (0 : ℝ) 1, (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi (r, ψ) *
          ((1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β) * (Real.sin ψ) ^ (2 * β)) =
        ((Real.sin θ)⁻¹ ^ 2 * (Real.sin ψ) ^ (2 * β)) *
          ∫ r in Ioo (0 : ℝ) 1, kwBr P α β θ phi (r, ψ) * ((1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β))
        by rw [← integral_const_mul]
           exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring, hz, mul_zero]
  rw [integral_congr_ae hae]; simp only [Pi.zero_apply, integral_zero]

private lemma koornwinder_Bψ_zero {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) (P : ℝ[X])
    {θ phi : ℝ} : ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
      ((Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) / (Real.sin θ ^ 2 * Real.cos θ ^ 2)) *
        kwBψ P β θ phi p * ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) * (Real.sin p.2) ^ (2 * β))
      = 0 := by
  have hint_B := JacobiProduct.integrableOn_cont_mul_weight hβ hβα (2 * β) (by linarith)
    (g := fun p : ℝ × ℝ ↦ ((Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) /
      (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * kwBψ P β θ phi p)
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) /
      (Real.sin θ ^ 2 * Real.cos θ ^ 2)).mul (continuous_kwBψ P β θ phi))
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_B]
  have hae : (fun r ↦ ∫ ψ in Ioo (0 : ℝ) Real.pi, ((Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2) /
      (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * kwBψ P β θ phi (r, ψ) * ((1 - r ^ 2) ^ (α - β - 1) *
      r ^ (2 * β) * (Real.sin ψ) ^ (2 * β))) =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
    let Fψ : ℝ → ℝ := fun ψ ↦ (Real.sin ψ) ^ (2 * β + 1) *
      (-2 * Real.sin θ * Real.cos θ * Real.sin phi * Real.cos phi *
        (2 * P.derivative.eval (2 * kw phi θ r ψ - 1)))
    have hFψ_cont : ContinuousOn Fψ (Icc 0 Real.pi) :=
      (Real.continuous_sin.continuousOn.rpow_const (fun _ _ ↦ Or.inr (by linarith))).mul
        (Continuous.continuousOn (by have := continuous_kw phi θ; fun_prop))
    have hFψ_d : ∀ ψ ∈ Ioo (0 : ℝ) Real.pi,
        HasDerivAt Fψ (kwBψ P β θ phi (r, ψ) * (Real.sin ψ) ^ (2 * β)) ψ := by
      intro ψ hψ; have hsψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
      have hd1 : HasDerivAt (fun s ↦ (Real.sin s) ^ (2 * β + 1))
          ((2 * β + 1) * (Real.sin ψ) ^ (2 * β) * Real.cos ψ) ψ :=
        ((Real.hasDerivAt_sin ψ).rpow_const (Or.inl hsψ.ne')).congr_deriv
          (by rw [add_sub_cancel_right]; ring)
      have hdwψ : HasDerivAt (fun s ↦ kw phi θ r s)
          (-2 * r * Real.sin θ * Real.cos θ * Real.sin phi * Real.cos phi * Real.sin ψ) ψ := by
        dsimp only [kw]; refine ((hasDerivAt_const _ _).add
          ((Real.hasDerivAt_cos ψ).const_mul _)).congr_deriv ?_; ring
      have hdg' : HasDerivAt (fun s ↦ 2 * P.derivative.eval (2 * kw phi θ r s - 1))
          (4 * P.derivative.derivative.eval (2 * kw phi θ r ψ - 1) *
            (-2 * r * Real.sin θ * Real.cos θ * Real.sin phi * Real.cos phi * Real.sin ψ)) ψ := by
        refine ((hasDerivAt_eval_two_sub_one_comp P.derivative (fun s ↦ kw phi θ r s)
          hdwψ).const_mul 2 |>.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_; ring
      refine (hd1.mul (hdg'.const_mul _)).congr_deriv ?_
      rw [show (Real.sin ψ) ^ (2 * β + 1) = Real.sin ψ * (Real.sin ψ) ^ (2 * β) by
        rw [Real.rpow_add_one hsψ.ne']; ring]
      dsimp only [kwBψ]; ring
    have hint_ψ : IntervalIntegrable (fun ψ ↦ kwBψ P β θ phi (r, ψ) * (Real.sin ψ) ^ (2 * β))
        volume 0 Real.pi := by
      have hc : ContinuousOn (fun ψ ↦ kwBψ P β θ phi (r, ψ)) (uIcc 0 Real.pi) :=
        ((continuous_kwBψ P β θ phi).comp (continuous_const.prodMk continuous_id)).continuousOn
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr
        (JacobiProduct.integrableOn_Ioo_sin_rpow hβ)).continuousOn_mul hc
    have hz := JacobiProduct.integral_Ioo_eq_zero_of_hasDerivAt Real.pi_pos.le Fψ _ hFψ_cont
      (by simp [Fψ, Real.zero_rpow (by linarith : 2 * β + 1 ≠ 0)])
      (by simp [Fψ, Real.zero_rpow (by linarith : 2 * β + 1 ≠ 0)]) hFψ_d hint_ψ
    dsimp only [Pi.zero_apply]
    rw [show ∫ ψ in Ioo (0 : ℝ) Real.pi, ((Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2) /
          (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * kwBψ P β θ phi (r, ψ) * ((1 - r ^ 2) ^ (α - β - 1) *
          r ^ (2 * β) * (Real.sin ψ) ^ (2 * β)) = (((Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2) /
          (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * (1 - r ^ 2) ^ (α - β - 1) * r ^ (2 * β)) *
          ∫ ψ in Ioo (0 : ℝ) Real.pi, kwBψ P β θ phi (r, ψ) * (Real.sin ψ) ^ (2 * β) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun ψ _ ↦ by ring,
      hz, mul_zero]
  rw [integral_congr_ae hae]; simp only [Pi.zero_apply, integral_zero]

private lemma hasDerivAt_kw_theta (phi s r ψ : ℝ) :
    HasDerivAt (fun v ↦ kw phi v r ψ) (kwθ phi s r ψ) s := by
  have h1 : HasDerivAt (fun v ↦ Real.cos v ^ 2) (-2 * Real.sin s * Real.cos s) s :=
    ((hasDerivAt_pow 2 (Real.cos s)).comp s (Real.hasDerivAt_cos s)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun v ↦ Real.sin v ^ 2) (2 * Real.sin s * Real.cos s) s :=
    ((hasDerivAt_pow 2 (Real.sin s)).comp s (Real.hasDerivAt_sin s)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun v ↦ Real.sin v * Real.cos v) (Real.cos s ^ 2 - Real.sin s ^ 2) s :=
    ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s)).congr_deriv (by ring)
  convert (((h1.mul_const (Real.cos phi ^ 2)).add
    ((h2.mul_const (Real.sin phi ^ 2)).const_mul (r ^ 2))).add
    ((h3.const_mul (2 * r)).mul_const (Real.sin phi * Real.cos phi * Real.cos ψ))).congr_deriv ?_
    using 1
  · ext v; dsimp only [kw]; simp only [Pi.add_apply]; ring
  · dsimp only [kwθ]; ring

private lemma hasDerivAt_kwθ_theta (phi s r ψ : ℝ) :
    HasDerivAt (fun v ↦ kwθ phi v r ψ) (kwθθ phi s r ψ) s := by
  have h1 : HasDerivAt (fun v ↦ Real.sin v * Real.cos v) (Real.cos s ^ 2 - Real.sin s ^ 2) s :=
    ((Real.hasDerivAt_sin s).mul (Real.hasDerivAt_cos s)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun v ↦ Real.cos v ^ 2 - Real.sin v ^ 2) (-4 * Real.sin s * Real.cos s) s :=
    (((hasDerivAt_pow 2 (Real.cos s)).comp s (Real.hasDerivAt_cos s)).sub
      ((hasDerivAt_pow 2 (Real.sin s)).comp s (Real.hasDerivAt_sin s))).congr_deriv (by ring)
  convert (((h1.const_mul 2).mul_const (r ^ 2 * Real.sin phi ^ 2 - Real.cos phi ^ 2)).add
    ((h2.const_mul (2 * r * Real.sin phi * Real.cos phi)).mul_const (Real.cos ψ))).congr_deriv ?_
    using 1
  · ext v; dsimp only [kwθ]; simp only [Pi.add_apply]; ring
  · dsimp only [kwθθ]; ring

private lemma koornwinder_hid {α β θ phi : ℝ} (hs1 : Real.sin θ ≠ 0) (hc1 : Real.cos θ ≠ 0)
    (P : ℝ[X]) (p : ℝ × ℝ) :
    let A := 4 * P.derivative.derivative.eval (2 * kw phi θ p.1 p.2 - 1)
    let B := 2 * P.derivative.eval (2 * kw phi θ p.1 p.2 - 1)
    (A * kwθ phi θ p.1 p.2 ^ 2 + B * kwθθ phi θ p.1 p.2 +
        ((2 * α + 1) * Real.cos θ / Real.sin θ - (2 * β + 1) * Real.sin θ / Real.cos θ) *
          (B * kwθ phi θ p.1 p.2)) * p.1 +
      (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi p +
      ((Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) / (Real.sin θ ^ 2 * Real.cos θ ^ 2)) *
        kwBψ P β θ phi p =
      4 * p.1 * (kw phi θ p.1 p.2 * (1 - kw phi θ p.1 p.2) * A +
        ((β + 1) - (α + β + 2) * kw phi θ p.1 p.2) * B) := by
  intro A B; dsimp only [kwBr, kwBψ]
  have h_alg1 := koornwinder_algebraic_gdd (Real.sin θ) (Real.cos θ) (Real.sin phi)
    (Real.cos phi) p.1 (Real.cos p.2) (Real.sin p.2) (Real.sin_sq_add_cos_sq θ)
    (Real.sin_sq_add_cos_sq phi) (Real.cos_sq_add_sin_sq p.2)
  have h_alg2 := koornwinder_algebraic_gd α β (Real.sin θ) (Real.cos θ) (Real.sin phi)
    (Real.cos phi) p.1 (Real.cos p.2) (Real.sin_sq_add_cos_sq θ) (Real.sin_sq_add_cos_sq phi)
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hs1) (pow_ne_zero 2 hc1))
  have ht1 : (Real.sin θ ^ 2 * Real.cos θ ^ 2) * (((2 * α + 1) * Real.cos θ / Real.sin θ -
      (2 * β + 1) * Real.sin θ / Real.cos θ) * (B * kwθ phi θ p.1 p.2) * p.1) =
      Real.sin θ * Real.cos θ * p.1 * ((2 * α + 1) * Real.cos θ ^ 2 -
        (2 * β + 1) * Real.sin θ ^ 2) * kwθ phi θ p.1 p.2 * B := by field_simp [hs1, hc1]
  have ht2 : (Real.sin θ ^ 2 * Real.cos θ ^ 2) * ((Real.sin θ)⁻¹ ^ 2 * ((1 - p.1 ^ 2) * p.1 *
      (A * kwr phi θ p.1 p.2 ^ 2 + B * (2 * Real.sin θ ^ 2 * Real.sin phi ^ 2)) +
      ((2 * β + 1) - (2 * α + 1) * p.1 ^ 2) * B * kwr phi θ p.1 p.2)) =
      Real.cos θ ^ 2 * ((1 - p.1 ^ 2) * p.1 * (A * kwr phi θ p.1 p.2 ^ 2 +
        B * (2 * Real.sin θ ^ 2 * Real.sin phi ^ 2)) +
        ((2 * β + 1) - (2 * α + 1) * p.1 ^ 2) * B * kwr phi θ p.1 p.2) := by field_simp [hs1]
  have ht3 : (Real.sin θ ^ 2 * Real.cos θ ^ 2) * (((Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) /
      (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * (4 * p.1 * Real.sin θ ^ 2 * Real.cos θ ^ 2 *
        Real.sin phi ^ 2 * Real.cos phi ^ 2 * Real.sin p.2 ^ 2 * A -
        2 * (2 * β + 1) * Real.sin θ * Real.cos θ * Real.sin phi * Real.cos phi * Real.cos p.2 *
          B)) = (Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) * (4 * p.1 * Real.sin θ ^ 2 *
        Real.cos θ ^ 2 * Real.sin phi ^ 2 * Real.cos phi ^ 2 * Real.sin p.2 ^ 2 * A -
        2 * (2 * β + 1) * Real.sin θ * Real.cos θ * Real.sin phi * Real.cos phi * Real.cos p.2 *
          B) := by field_simp [hs1, hc1]
  rw [show 4 * P.derivative.derivative.eval (2 * kw phi θ p.1 p.2 - 1) = A from rfl,
    show 2 * P.derivative.eval (2 * kw phi θ p.1 p.2 - 1) = B from rfl,
    mul_add, mul_add, ht3, ht2, add_mul, add_mul, mul_add, mul_add, ht1]
  dsimp only [kw, kwr, kwθ, kwθθ] at h_alg1 h_alg2 ⊢; linear_combination A * h_alg1 + B * h_alg2

private lemma koornwinder_ode_on_Ioo {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α) (n : ℕ)
    {phi : ℝ} (hphi : phi ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    let P := jacobiPoly ℝ α β n
    let Q := koornwinderAvgPoly α β P (Real.cos (2 * phi))
    (1 - X ^ 2) * Q.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * Q.derivative +
      C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * Q = 0 := by
  intro P Q; refine JacobiProduct.eq_zero_of_eq_zero_on_Ioo fun z hz ↦ ?_
  set θ : ℝ := Real.arccos z / 2
  have h2θ : 2 * θ ∈ Ioo (0 : ℝ) Real.pi := by
    rw [show 2 * θ = Real.arccos z by ring]
    exact ⟨Real.arccos_pos.mpr hz.2, Real.arccos_lt_pi.mpr hz.1⟩
  have hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [h2θ.1], by linarith [h2θ.2]⟩
  have hz_eq : Real.cos (2 * θ) = z := by
    rw [show 2 * θ = Real.arccos z by ring, Real.cos_arccos hz.1.le hz.2.le]
  have hs1 := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hw_arg : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ r ψ : ℝ,
      2 * kw phi s r ψ - 1 = jacobiProductArg (Real.cos (2 * s)) (Real.cos (2 * phi)) r ψ := by
    intro s hs r ψ
    have hss := Real.sin_pos_of_pos_of_lt_pi (x := 2 * s) (by linarith [hs.1]) (by linarith [hs.2])
    have hsphi := Real.sin_pos_of_pos_of_lt_pi (x := 2 * phi)
      (by linarith [hphi.1]) (by linarith [hphi.2])
    rw [jacobiProductArg_def,
      show Real.sqrt (1 - Real.cos (2 * s) ^ 2) = 2 * Real.sin s * Real.cos s by
        rw [show 1 - Real.cos (2 * s) ^ 2 = Real.sin (2 * s) ^ 2 by
            linarith [Real.sin_sq_add_cos_sq (2 * s)], Real.sqrt_sq hss.le, Real.sin_two_mul],
      show Real.sqrt (1 - Real.cos (2 * phi) ^ 2) = 2 * Real.sin phi * Real.cos phi by
        rw [show 1 - Real.cos (2 * phi) ^ 2 = Real.sin (2 * phi) ^ 2 by
            linarith [Real.sin_sq_add_cos_sq (2 * phi)], Real.sqrt_sq hsphi.le, Real.sin_two_mul],
      Real.cos_two_mul s, Real.cos_two_mul phi]
    have hss1 : Real.sin s ^ 2 + Real.cos s ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq s]
    have hsphi1 : Real.sin phi ^ 2 + Real.cos phi ^ 2 - 1 = 0 := by
      linarith [Real.sin_sq_add_cos_sq phi]
    dsimp only [kw]
    linear_combination 2 * r ^ 2 * Real.sin s ^ 2 * hsphi1 +
      2 * r ^ 2 * (1 - Real.cos phi ^ 2) * hss1
  let g' : ℝ → ℝ := fun z ↦ 2 * P.derivative.eval (2 * z - 1)
  let g'' : ℝ → ℝ := fun z ↦ 4 * P.derivative.derivative.eval (2 * z - 1)
  let u : ℝ → ℝ × ℝ → ℝ := fun s p ↦ P.eval (2 * kw phi s p.1 p.2 - 1) * jacobiProductWeight α β p
  let du : ℝ → ℝ × ℝ → ℝ := fun s p ↦
    g' (kw phi s p.1 p.2) * kwθ phi s p.1 p.2 * jacobiProductWeight α β p
  let ddu : ℝ → ℝ × ℝ → ℝ := fun s p ↦
    (g'' (kw phi s p.1 p.2) * kwθ phi s p.1 p.2 ^ 2 + g' (kw phi s p.1 p.2) * kwθθ phi s p.1 p.2) *
      jacobiProductWeight α β p
  let S := (range (P.natDegree + 1)).sigma fun k ↦ (range (k + 1)).sigma fun j ↦ range (k - j + 1)
  let c : (Σ k : ℕ, Σ j : ℕ, ℕ) → ℝ → ℝ := fun t s ↦
    P.coeff t.1 * (t.1.choose t.2.1 : ℝ) * ((t.1 - t.2.1).choose t.2.2 : ℝ) *
      (2 * Real.cos s ^ 2 * Real.cos phi ^ 2 - 1) ^ (t.1 - t.2.1 - t.2.2) *
      (2 * Real.sin s ^ 2 * Real.sin phi ^ 2) ^ t.2.2 *
      (4 * Real.sin s * Real.cos s * Real.sin phi * Real.cos phi) ^ t.2.1
  let m : (Σ k : ℕ, Σ j : ℕ, ℕ) → ℝ × ℝ → ℝ := fun t p ↦
    p.1 ^ (2 * t.2.2 + t.2.1) * (Real.cos p.2) ^ t.2.1 * jacobiProductWeight α β p
  have hQ_eq : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2), (jacobiProductNormConst α β)⁻¹ *
      Q.eval (Real.cos (2 * s)) = ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, u s p :=
    fun s hs ↦ by
    rw [koornwinderAvgPoly_eval hβ hβα P ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ← mul_assoc,
      inv_mul_cancel₀ (jacobiProductNormConst_pos hβ hβα).ne', one_mul]
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ by
      dsimp only [u]; rw [hw_arg s hs p.1 p.2]
  have hQ1 : ∀ s, HasDerivAt (fun v ↦ (jacobiProductNormConst α β)⁻¹ * Q.eval (Real.cos (2 * v)))
      ((jacobiProductNormConst α β)⁻¹ *
        (Q.derivative.eval (Real.cos (2 * s)) * (-2 * Real.sin (2 * s)))) s := fun s ↦
    (((Q.hasDerivAt (Real.cos (2 * s))).comp s
      (hasDerivAt_cos_two_mul s)).const_mul _).congr_deriv (by ring)
  have hQ2 : HasDerivAt (fun v ↦ deriv (fun s ↦ (jacobiProductNormConst α β)⁻¹ *
        Q.eval (Real.cos (2 * s))) v) ((jacobiProductNormConst α β)⁻¹ *
      (Q.derivative.derivative.eval (Real.cos (2 * θ)) * (4 * Real.sin (2 * θ) ^ 2) +
        Q.derivative.eval (Real.cos (2 * θ)) * (-4 * Real.cos (2 * θ)))) θ := by
    have h_eq : (fun v ↦ deriv (fun s ↦ (jacobiProductNormConst α β)⁻¹ *
          Q.eval (Real.cos (2 * s))) v) = fun v ↦ (jacobiProductNormConst α β)⁻¹ *
          (Q.derivative.eval (Real.cos (2 * v)) * (-2 * Real.sin (2 * v))) := by
      ext v; exact (hQ1 v).deriv
    rw [h_eq]
    have hd1 : HasDerivAt (fun v ↦ Q.derivative.eval (Real.cos (2 * v)))
        (Q.derivative.derivative.eval (Real.cos (2 * θ)) * (-2 * Real.sin (2 * θ))) θ := by
      refine ((Q.derivative.hasDerivAt (Real.cos (2 * θ))).comp θ
        (hasDerivAt_cos_two_mul θ)).congr_deriv ?_; ring
    have hd2 : HasDerivAt (fun v ↦ -2 * Real.sin (2 * v)) (-4 * Real.cos (2 * θ)) θ := by
      refine ((hasDerivAt_sin_two_mul θ).const_mul (-2 : ℝ)).congr_deriv ?_; ring
    refine ((hd1.mul hd2).const_mul _).congr_deriv ?_; ring
  obtain ⟨hQd1, hQd2⟩ := JacobiProduct.integral_first_second_deriv_of_sep_eq
    (μ := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi)) S c m u du ddu
    (fun t _ ↦ by dsimp only [c]; fun_prop)
    (fun t _ ↦ integrableOn_monomial_mul_jacobiProductWeight hβ hβα (2 * t.2.2 + t.2.1) t.2.1)
    (fun s p ↦ by
      dsimp only [u, c, m]
      rw [show 2 * kw phi s p.1 p.2 - 1 = ((2 * Real.cos s ^ 2 * Real.cos phi ^ 2 - 1) +
            p.1 ^ 2 * (2 * Real.sin s ^ 2 * Real.sin phi ^ 2)) + p.1 * (4 * Real.sin s *
            Real.cos s * Real.sin phi * Real.cos phi) * Real.cos p.2 by dsimp only [kw]; ring,
        JacobiProduct.poly_eval_add_eq_sum]
      simp_rw [add_comm (2 * Real.cos s ^ 2 * Real.cos phi ^ 2 - 1), add_pow, mul_sum, sum_mul]
      rw [sum_triple_sigma]; refine sum_congr rfl fun t _ ↦ ?_
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul p.1 2 t.2.2, pow_add p.1 (2 * t.2.2) t.2.1]; ring)
    (fun s p ↦ ((hasDerivAt_eval_two_sub_one_comp P (fun v ↦ kw phi v p.1 p.2)
      (hasDerivAt_kw_theta phi s p.1 p.2)).mul_const (jacobiProductWeight α β p)).congr_deriv
      (by dsimp only [g', du]))
    (fun s p ↦ by
      have hdg' : HasDerivAt (fun v ↦ g' (kw phi v p.1 p.2))
          (g'' (kw phi s p.1 p.2) * kwθ phi s p.1 p.2) s := by
        refine ((hasDerivAt_eval_two_sub_one_comp P.derivative (fun v ↦ kw phi v p.1 p.2)
          (hasDerivAt_kw_theta phi s p.1 p.2)).const_mul 2
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        dsimp only [g'']; ring
      refine ((hdg'.mul (hasDerivAt_kwθ_theta phi s p.1 p.2)).mul_const
        (jacobiProductWeight α β p)).congr_deriv ?_; dsimp only [ddu]; ring)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ) hQ_eq) (hQ1 θ) hQ2
  have hBr := koornwinder_Br_zero hβ hβα P (θ := θ) (phi := phi)
  have hBψ := koornwinder_Bψ_zero hβ hβα P (θ := θ) (phi := phi)
  set lamθ : ℝ := (2 * α + 1) * Real.cos θ / Real.sin θ - (2 * β + 1) * Real.sin θ / Real.cos θ
  have hint_L : IntegrableOn (fun p ↦ ddu θ p + lamθ * du θ p)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) volume := by
    refine (JacobiProduct.integrableOn_cont_mul_weight hβ hβα (2 * β + 1) (by linarith)
      (g := fun p ↦ (g'' (kw phi θ p.1 p.2) * kwθ phi θ p.1 p.2 ^ 2 +
        g' (kw phi θ p.1 p.2) * kwθθ phi θ p.1 p.2) +
        lamθ * (g' (kw phi θ p.1 p.2) * kwθ phi θ p.1 p.2)) (by
      have := continuous_kw phi θ; have := continuous_kwθ phi θ
      dsimp only [g'', g', kwθθ]; fun_prop)).congr_fun (fun p _ ↦ ?_)
      (measurableSet_Ioo.prod measurableSet_Ioo)
    dsimp only [ddu, du]; rw [jacobiProductWeight_def]; ring
  have hint_Br := JacobiProduct.integrableOn_cont_mul_weight hβ hβα (2 * β) (by linarith)
    (g := fun p : ℝ × ℝ ↦ (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi p)
    (continuous_const.mul (continuous_kwBr P α β θ phi))
  have hint_Bψ := JacobiProduct.integrableOn_cont_mul_weight hβ hβα (2 * β) (by linarith)
    (g := fun p : ℝ × ℝ ↦ ((Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) /
      (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * kwBψ P β θ phi p)
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ (Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) /
      (Real.sin θ ^ 2 * Real.cos θ ^ 2)).mul (continuous_kwBψ P β θ phi))
  have hpt_comb : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
      (ddu θ p + lamθ * du θ p) + (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi p *
        ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) * (Real.sin p.2) ^ (2 * β)) +
        ((Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) / (Real.sin θ ^ 2 * Real.cos θ ^ 2)) *
        kwBψ P β θ phi p * ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) *
        (Real.sin p.2) ^ (2 * β)) = (-4 * (n : ℝ) * ((n : ℝ) + α + β + 1)) * u θ p := by
    intro p hp
    have hP_ode := congrArg (eval (2 * kw phi θ p.1 p.2 - 1)) (jacobiPoly_ode ℝ α β n)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
      at hP_ode
    rw [show 1 - (2 * kw phi θ p.1 p.2 - 1) ^ 2 = 4 * kw phi θ p.1 p.2 * (1 - kw phi θ p.1 p.2)
        by ring, show (β - α) - (α + β + 2) * (2 * kw phi θ p.1 p.2 - 1) =
        2 * ((β + 1) - (α + β + 2) * kw phi θ p.1 p.2) by ring] at hP_ode
    have hLw : kw phi θ p.1 p.2 * (1 - kw phi θ p.1 p.2) * g'' (kw phi θ p.1 p.2) +
        ((β + 1) - (α + β + 2) * kw phi θ p.1 p.2) * g' (kw phi θ p.1 p.2) =
        -((n : ℝ) * ((n : ℝ) + α + β + 1)) * P.eval (2 * kw phi θ p.1 p.2 - 1) := by
      dsimp only [g'', g']; linear_combination hP_ode
    have hrp : p.1 ^ (2 * β + 1) = p.1 * p.1 ^ (2 * β) := by
      rw [Real.rpow_add_one hp.1.1.ne']; ring
    dsimp only [ddu, du, u]; rw [jacobiProductWeight_def, hrp]
    set wt := (1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) * (Real.sin p.2) ^ (2 * β)
    have hid := koornwinder_hid (α := α) (β := β) (phi := phi) hs1.ne' hc1.ne' P p
    dsimp only [lamθ, g'', g'] at hid ⊢
    calc _ = ((4 * P.derivative.derivative.eval (2 * kw phi θ p.1 p.2 - 1) * kwθ phi θ p.1 p.2 ^ 2 +
            2 * P.derivative.eval (2 * kw phi θ p.1 p.2 - 1) * kwθθ phi θ p.1 p.2 +
            lamθ * (2 * P.derivative.eval (2 * kw phi θ p.1 p.2 - 1) * kwθ phi θ p.1 p.2)) * p.1 +
          (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi p + ((Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) /
          (Real.sin θ ^ 2 * Real.cos θ ^ 2)) * kwBψ P β θ phi p) * wt := by ring
      _ = 4 * p.1 * (kw phi θ p.1 p.2 * (1 - kw phi θ p.1 p.2) *
          (4 * P.derivative.derivative.eval (2 * kw phi θ p.1 p.2 - 1)) +
          ((β + 1) - (α + β + 2) * kw phi θ p.1 p.2) *
          (2 * P.derivative.eval (2 * kw phi θ p.1 p.2 - 1))) * wt := by rw [hid]
      _ = _ := by linear_combination 4 * p.1 * wt * hLw
  have hsum_int : (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, ddu θ p) +
        lamθ * (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, du θ p) =
      (-4 * (n : ℝ) * ((n : ℝ) + α + β + 1)) *
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, u θ p := by
    have hint_du : IntegrableOn (du θ) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi) volume := by
      refine (JacobiProduct.integrableOn_cont_mul_weight hβ hβα (2 * β + 1) (by linarith)
        (g := fun p ↦ g' (kw phi θ p.1 p.2) * kwθ phi θ p.1 p.2) (by
        have := continuous_kw phi θ; have := continuous_kwθ phi θ; dsimp only [g']
        fun_prop)).congr_fun (fun p _ ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
      dsimp only [du]; rw [jacobiProductWeight_def]
    have hint_ddu : IntegrableOn (ddu θ) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi) volume := by
      refine (JacobiProduct.integrableOn_cont_mul_weight hβ hβα (2 * β + 1) (by linarith)
        (g := fun p ↦ g'' (kw phi θ p.1 p.2) * kwθ phi θ p.1 p.2 ^ 2 +
          g' (kw phi θ p.1 p.2) * kwθθ phi θ p.1 p.2) (by
        have := continuous_kw phi θ; have := continuous_kwθ phi θ
        dsimp only [g'', g', kwθθ]; fun_prop)).congr_fun (fun p _ ↦ ?_)
        (measurableSet_Ioo.prod measurableSet_Ioo)
      dsimp only [ddu]; rw [jacobiProductWeight_def]
    have h0a : (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi, ddu θ p + lamθ * du θ p) =
        (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi, ddu θ p + lamθ * du θ p) +
          ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi, (Real.sin θ)⁻¹ ^ 2 *
            kwBr P α β θ phi p * ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) *
              (Real.sin p.2) ^ (2 * β)) := by rw [hBr, add_zero]
    have h0b : (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi, (ddu θ p + lamθ * du θ p) +
          (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi p *
            ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) * (Real.sin p.2) ^ (2 * β))) =
        (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi, (ddu θ p + lamθ * du θ p) +
          (Real.sin θ)⁻¹ ^ 2 * kwBr P α β θ phi p *
            ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) * (Real.sin p.2) ^ (2 * β))) +
          ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi,
            ((Real.cos θ ^ 2 + p.1 ^ 2 * Real.sin θ ^ 2) / (Real.sin θ ^ 2 * Real.cos θ ^ 2)) *
              kwBψ P β θ phi p * ((1 - p.1 ^ 2) ^ (α - β - 1) * p.1 ^ (2 * β) *
                (Real.sin p.2) ^ (2 * β)) := by rw [hBψ, add_zero]
    rw [← integral_const_mul lamθ, ← integral_add hint_ddu (hint_du.const_mul lamθ), h0a,
      ← integral_add hint_L hint_Br, h0b]
    exact (integral_add (hint_L.add hint_Br) hint_Bψ).symm.trans
      ((setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hpt_comb).trans
        (integral_const_mul _ _))
  rw [← hQd2, ← hQd1, ← hQ_eq θ hθ] at hsum_int
  have hLθ_eq := mul_left_cancel₀ (inv_ne_zero (jacobiProductNormConst_pos hβ hβα).ne')
    (by linear_combination hsum_int : (jacobiProductNormConst α β)⁻¹ *
      (Q.derivative.derivative.eval (Real.cos (2 * θ)) * (4 * Real.sin (2 * θ) ^ 2) +
        Q.derivative.eval (Real.cos (2 * θ)) * (-4 * Real.cos (2 * θ)) +
        lamθ * (Q.derivative.eval (Real.cos (2 * θ)) * (-2 * Real.sin (2 * θ)))) =
      (jacobiProductNormConst α β)⁻¹ *
        ((-4 * (n : ℝ) * ((n : ℝ) + α + β + 1)) * Q.eval (Real.cos (2 * θ))))
  have h3 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by linarith [Real.cos_two_mul θ]
  have h4 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
  have hLθ_simp : Q.derivative.derivative.eval (Real.cos (2 * θ)) * (4 * Real.sin (2 * θ) ^ 2) +
      Q.derivative.eval (Real.cos (2 * θ)) * (-4 * Real.cos (2 * θ)) +
      lamθ * (Q.derivative.eval (Real.cos (2 * θ)) * (-2 * Real.sin (2 * θ))) =
      4 * ((1 - Real.cos (2 * θ) ^ 2) * Q.derivative.derivative.eval (Real.cos (2 * θ)) +
        ((β - α) - (α + β + 2) * Real.cos (2 * θ)) * Q.derivative.eval (Real.cos (2 * θ))) := by
    rw [show Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq (2 * θ)], Real.sin_two_mul θ]
    dsimp only [lamθ]; field_simp [hs1.ne', hc1.ne']
    linear_combination 4 * Q.derivative.eval (Real.cos (2 * θ)) *
      ((2 * β + 1) * h4 - (2 * α + 1) * h3)
  rw [hLθ_simp] at hLθ_eq
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, ← hz_eq]; linarith

/-- **Koornwinder's positive Jacobi product formula**: for all `-1 / 2 < β`, `β < α`, `n : ℕ`,
and `x, y ∈ [-1, 1]`,
`(P_n^{(α,β)}(x) / P_n^{(α,β)}(1)) * (P_n^{(α,β)}(y) / P_n^{(α,β)}(1))` equals
`C_{α,β} ∫_{(0,1) × (0,π)} (P_n^{(α,β)}(Z(x,y,r,ψ)) / P_n^{(α,β)}(1)) * W_{α,β}(r,ψ)`. -/
theorem jacobiPoly_div_eval_one_mul_eq_integral {α β : ℝ} (hβ : -1 / 2 < β) (hβα : β < α)
    (n : ℕ) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    ((jacobiPoly ℝ α β n).eval x / (jacobiPoly ℝ α β n).eval 1) *
        ((jacobiPoly ℝ α β n).eval y / (jacobiPoly ℝ α β n).eval 1) =
      jacobiProductNormConst α β * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
        ((jacobiPoly ℝ α β n).eval (jacobiProductArg x y p.1 p.2) /
          (jacobiPoly ℝ α β n).eval 1) * jacobiProductWeight α β p := by
  let P := jacobiPoly ℝ α β n
  have hP1 : 0 < P.eval 1 := eval_one_jacobiPoly_pos (by linarith) β n
  rw [show jacobiProductNormConst α β * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
      (P.eval (jacobiProductArg x y p.1 p.2) / P.eval 1) * jacobiProductWeight α β p =
      (P.eval 1)⁻¹ * (jacobiProductNormConst α β * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
        P.eval (jacobiProductArg x y p.1 p.2) * jacobiProductWeight α β p) by
    rw [show (fun p : ℝ × ℝ ↦ (P.eval (jacobiProductArg x y p.1 p.2) / P.eval 1) *
        jacobiProductWeight α β p) = fun p ↦ (P.eval 1)⁻¹ *
        (P.eval (jacobiProductArg x y p.1 p.2) * jacobiProductWeight α β p) by ext p; ring,
      integral_const_mul]; ring]
  suffices hmul : ∀ u v : ℝ, u ∈ Icc (-1 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      (P.eval u / P.eval 1) * P.eval v = jacobiProductNormConst α β *
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
          P.eval (jacobiProductArg u v p.1 p.2) * jacobiProductWeight α β p by
    rw [← hmul x y hx hy]; ring
  have hIoo : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Ioo (-1 : ℝ) 1, (P.eval u / P.eval 1) * P.eval v =
      jacobiProductNormConst α β * ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
        P.eval (jacobiProductArg u v p.1 p.2) * jacobiProductWeight α β p := by
    intro u hu v hv; set phi : ℝ := Real.arccos v / 2
    have h2phi : 2 * phi ∈ Ioo (0 : ℝ) Real.pi := by
      rw [show 2 * phi = Real.arccos v by ring]
      exact ⟨Real.arccos_pos.mpr hv.2, Real.arccos_lt_pi.mpr hv.1⟩
    have hphi : phi ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [h2phi.1], by linarith [h2phi.2]⟩
    have hv_eq : Real.cos (2 * phi) = v := by
      rw [show 2 * phi = Real.arccos v by ring, Real.cos_arccos hv.1.le hv.2.le]
    let Q := koornwinderAvgPoly α β P (Real.cos (2 * phi))
    have hreg : ∀ k < n, (k : ℝ) + n + α + β + 1 ≠ 0 := fun k _ ↦ by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have huniq := eq_C_mul_jacobiPoly_of_ode α β n hreg
      ((natDegree_koornwinderAvgPoly_le α β P (Real.cos (2 * phi))).trans
        (natDegree_jacobiPoly_le ℝ α β n)) (koornwinder_ode_on_Ioo hβ hβα n hphi)
    have hQ1 : Q.eval 1 = P.eval v := by
      rw [← hv_eq, koornwinderAvgPoly_eval hβ hβα P ⟨by norm_num, le_rfl⟩
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩]
      simp_rw [jacobiProductArg_one_left]
      rw [integral_const_mul, integral_jacobiProductWeight hβ hβα]
      field_simp [(jacobiProductNormConst_pos hβ hβα).ne']
    have hev1 := congrArg (eval (1 : ℝ)) huniq; rw [eval_mul, eval_C, hQ1] at hev1
    have hQu := congrArg (eval u) huniq
    rw [eval_mul, eval_C, (eq_div_iff hP1.ne').mpr hev1.symm] at hQu
    have hQ_rhs : Q.eval u = jacobiProductNormConst α β *
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
          P.eval (jacobiProductArg u v p.1 p.2) * jacobiProductWeight α β p := by
      dsimp only [Q]; rw [hv_eq]; exact koornwinderAvgPoly_eval hβ hβα P hu (Ioo_subset_Icc_self hv)
    rw [← hQ_rhs, hQu]; ring
  intro u v hu hv
  have heq : EqOn (fun t ↦ (P.eval u / P.eval 1) * P.eval t)
      (fun t ↦ (koornwinderAvgPoly α β P u).eval t) (Ioo (-1 : ℝ) 1) := fun t ht ↦ by
    dsimp only; rw [hIoo u hu t ht, koornwinderAvgPoly_eval hβ hβα P (Ioo_subset_Icc_self ht) hu]
    congr 1; exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ by
      rw [jacobiProductArg_comm]
  have hcl := heq.closure (by fun_prop) (by fun_prop)
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hcl
  have hvt := hcl hv; dsimp only at hvt; rw [koornwinderAvgPoly_eval hβ hβα P hv hu] at hvt
  rw [hvt]; congr 1
  exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ ↦ by
    rw [jacobiProductArg_comm]

end KoornwinderProduct

end Polynomial
