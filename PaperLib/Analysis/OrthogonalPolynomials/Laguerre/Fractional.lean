module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fractional Calculus and Exponential-Weight Derivatives of Laguerre Polynomials

Develops algebraic reflection, Taylor shift, exponential-weight and power-weight iterated
derivatives, left-sided Riemann–Liouville fractional integrals and derivatives, and right-sided
improper Weyl/Riemann–Liouville integrals and derivatives for generalized Laguerre polynomials
`Polynomial.genLaguerre`:

1. **Negative-integer reflection, iterated derivatives, and Taylor shift**:
   `Polynomial.genLaguerre_neg_natCast`, `Polynomial.iterate_derivative_genLaguerre`,
   `Polynomial.iterate_derivative_genLaguerre_of_lt`, `Polynomial.iteratedDeriv_eval_genLaguerre`,
   `Polynomial.eval_genLaguerre_add`, and the algebraic ladder/difference identities
   `Polynomial.C_mul_genLaguerre_add_X_mul_derivative`,
   `Polynomial.genLaguerre_sub_derivative`, `Polynomial.sum_choose_mul_genLaguerre`.
2. **Exponential-weight and power-weight derivatives**:
   `Polynomial.iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre` (and the Rodrigues formula
   `Polynomial.rodrigues_genLaguerre`), `Polynomial.deriv_rpow_mul_genLaguerre`,
   `Polynomial.deriv_mul_genLaguerre_one`, `Polynomial.deriv_sq_mul_genLaguerre_two`,
   `Polynomial.iteratedDeriv_two_sq_mul_genLaguerre_two`, and
   `Polynomial.iteratedDeriv_rpow_mul_genLaguerre`.
3. **Left-sided Riemann–Liouville fractional calculus on `(0, ∞)`**:
   integrability and smoothness of `t ^ α * p.eval t` (`riemannLiouvilleIntegrable_rpow_mul_poly`,
   `contDiffAt_riemannLiouvilleIntegral_rpow_mul_poly`), together with the exact parameter-shifting
   formulas `Polynomial.riemannLiouvilleIntegral_rpow_mul_genLaguerre`,
   `Polynomial.riemannLiouvilleDerivOrder_rpow_mul_genLaguerre`, and
   `Polynomial.riemannLiouvilleDeriv_rpow_mul_genLaguerre`.
4. **Right-sided improper Weyl/Riemann–Liouville integrals and derivatives on `(x, ∞)`**:
   `Polynomial.integrableOn_Ioi_sub_rpow_mul_exp_neg_genLaguerre`,
   `Polynomial.integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre`,
   `Polynomial.iteratedDeriv_exp_neg_mul_genLaguerre`, and
   `Polynomial.iteratedDeriv_integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre`.
5. **Concrete witnesses**: evaluations at `n = 0` and `n = 1` with `μ = 1 / 2`.

## Main declarations

* `Polynomial.genLaguerre_neg_natCast`, `Polynomial.iterate_derivative_genLaguerre`,
  `Polynomial.iterate_derivative_genLaguerre_of_lt`,
  `Polynomial.iteratedDeriv_eval_genLaguerre_of_le`,
  `Polynomial.iteratedDeriv_eval_genLaguerre_of_lt`, `Polynomial.iteratedDeriv_eval_genLaguerre`,
  `Polynomial.eval_genLaguerre_add`, `Polynomial.C_mul_genLaguerre_add_X_mul_derivative`,
  `Polynomial.derivative_X_mul_genLaguerre_one`, `Polynomial.derivative_X_sq_mul_genLaguerre_two`,
  `Polynomial.iterate_derivative_two_X_sq_mul_genLaguerre_two`,
  `Polynomial.genLaguerre_sub_derivative`, `Polynomial.sum_choose_mul_genLaguerre`.
* `Polynomial.iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre`, `Polynomial.rodrigues_genLaguerre`,
  `Polynomial.deriv_rpow_mul_genLaguerre`, `Polynomial.deriv_mul_genLaguerre_one`,
  `Polynomial.deriv_sq_mul_genLaguerre_two`, `Polynomial.iteratedDeriv_two_sq_mul_genLaguerre_two`,
  `Polynomial.iteratedDeriv_rpow_mul_genLaguerre`,
  `Polynomial.iteratedDeriv_rpow_mul_genLaguerre_eq_gamma_div`.
* `Polynomial.riemannLiouvilleIntegrable_rpow_mul_poly`,
  `Polynomial.contDiffAt_riemannLiouvilleIntegral_rpow_mul_poly`,
  `Polynomial.riemannLiouvilleIntegral_rpow_mul_genLaguerre`,
  `Polynomial.riemannLiouvilleDerivOrder_rpow_mul_genLaguerre`,
  `Polynomial.riemannLiouvilleDeriv_rpow_mul_genLaguerre`.
* `Polynomial.integrableOn_Ioi_sub_rpow_mul_exp_neg_genLaguerre`,
  `Polynomial.integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre`,
  `Polynomial.iteratedDeriv_exp_neg_mul_genLaguerre`,
  `Polynomial.iteratedDeriv_integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre`.
* `Polynomial.riemannLiouvilleIntegral_half_genLaguerre_zero_at_one`,
  `Polynomial.riemannLiouvilleDeriv_half_genLaguerre_one_at_two`,
  `Polynomial.integral_Ioi_half_exp_neg_mul_genLaguerre_one_at_zero`,
  `Polynomial.iteratedDeriv_one_rpow_mul_exp_neg_mul_genLaguerre_one_at_one`.

## References

* Sheng Chen, Jie Shen, Li-Lian Wang, *Laguerre Functions and Their Applications to Tempered
  Fractional Differential Equations on Infinite Intervals*, arXiv:1703.04942 (2017) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ContDiff Nat Topology

namespace Polynomial

section Helpers

private lemma negOnePow_smul_eq {K : Type*} [Ring K] (m : ℕ) (x : K) :
    Int.negOnePow m • x = (-1 : K) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma gamma_add_nat_eq_ascPochhammer_mul_gamma {s : ℝ}
    (hs : ∀ k : ℕ, s ≠ -(k : ℝ)) (m : ℕ) :
    Real.Gamma (s + (m : ℝ)) = (ascPochhammer ℝ m).eval s * Real.Gamma s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsm : s + (m : ℝ) ≠ 0 := fun h ↦ hs m (eq_neg_of_add_eq_zero_left h)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hsm, ih,
      ascPochhammer_succ_eval]
    ring

private lemma choose_mul_gamma_of_pos {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Ring.choose (s + (m : ℝ) - 1) m * Real.Gamma s = Real.Gamma (s + (m : ℝ)) / (m ! : ℝ) := by
  have hs_ne : ∀ k : ℕ, s ≠ -(k : ℝ) :=
    fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := factorial_mul_choose_eq_ascPochhammer s m
  have h2 := gamma_add_nat_eq_ascPochhammer_mul_gamma hs_ne m
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [← h1] at h2
  field_simp [hm]
  linarith

private lemma choose_mul_gamma_div_gamma {α δ : ℝ} {j n : ℕ} (hjn : j ≤ n)
    (hα : -1 < α) (hαδ : 0 < α + 1 + δ) :
    Ring.choose (α + (n : ℝ)) (n - j) *
        (Real.Gamma (α + (j : ℝ) + 1) / Real.Gamma (α + (j : ℝ) + 1 + δ)) =
      (Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma (α + (n : ℝ) + δ + 1)) *
        Ring.choose ((α + δ) + (n : ℝ)) (n - j) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hs1 : 0 < α + (j : ℝ) + 1 := by linarith
  have hs2 : 0 < α + (j : ℝ) + 1 + δ := by linarith
  have h1 := choose_mul_gamma_of_pos hs1 (n - j)
  have h2 := choose_mul_gamma_of_pos hs2 (n - j)
  rw [Nat.cast_sub hjn] at h1 h2
  rw [show α + (j : ℝ) + 1 + ((n : ℝ) - (j : ℝ)) - 1 = α + (n : ℝ) by ring,
    show α + (j : ℝ) + 1 + ((n : ℝ) - (j : ℝ)) = α + (n : ℝ) + 1 by ring] at h1
  rw [show α + (j : ℝ) + 1 + δ + ((n : ℝ) - (j : ℝ)) - 1 = (α + δ) + (n : ℝ) by ring,
    show α + (j : ℝ) + 1 + δ + ((n : ℝ) - (j : ℝ)) = α + (n : ℝ) + δ + 1 by ring] at h2
  have hG2 : Real.Gamma (α + (j : ℝ) + 1 + δ) ≠ 0 := (Real.Gamma_pos_of_pos hs2).ne'
  have hGn : Real.Gamma (α + (n : ℝ) + δ + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  field_simp [hG2, hGn]
  have hmul : Ring.choose (α + (n : ℝ)) (n - j) * Real.Gamma (α + (j : ℝ) + 1) *
      Real.Gamma (α + (n : ℝ) + δ + 1) =
      Real.Gamma (α + (n : ℝ) + 1) *
        (Ring.choose ((α + δ) + (n : ℝ)) (n - j) * Real.Gamma (α + (j : ℝ) + 1 + δ)) := by
    rw [h1, h2]; ring
  linarith

private lemma riemannLiouvilleIntegrable_congr {α a x : ℝ} {f g : ℝ → ℝ}
    (h : Set.EqOn f g (Set.Ioo a x)) (hf : RiemannLiouvilleIntegrable α a f x) :
    RiemannLiouvilleIntegrable α a g x := by
  rw [riemannLiouvilleIntegrable_iff] at hf ⊢
  exact hf.congr_fun (fun t ht ↦ by simp [h ht]) measurableSet_Ioo

private lemma riemannLiouvilleIntegrable_and_integral_sum {ι : Type*} (s : Finset ι)
    {α a x : ℝ} {f : ι → ℝ → ℝ}
    (hint : ∀ i ∈ s, RiemannLiouvilleIntegrable α a (f i) x) :
    RiemannLiouvilleIntegrable α a (fun t ↦ ∑ i ∈ s, f i t) x ∧
      riemannLiouvilleIntegral α a (fun t ↦ ∑ i ∈ s, f i t) x =
        ∑ i ∈ s, riemannLiouvilleIntegral α a (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨riemannLiouvilleIntegrable_zero (E := ℝ) α a x,
      riemannLiouvilleIntegral_zero (E := ℝ) α a x⟩
  | insert i s hi ih =>
    have hi_int := hint i (Finset.mem_insert_self i s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t from
      _root_.funext fun t ↦ by simp [Finset.sum_insert hi]]
    exact ⟨hi_int.add hs_int, by
      rw [riemannLiouvilleIntegral_add hi_int hs_int, hs_eq, Finset.sum_insert hi]⟩

private lemma rpow_mul_poly_eq_sum (α : ℝ) (p : ℝ[X]) {t : ℝ} (ht : 0 < t) :
    t ^ α * p.eval t =
      ∑ j ∈ range (p.natDegree + 1), p.coeff j * (t - 0) ^ (α + (j : ℝ)) := by
  rw [eval_eq_sum_range, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sub_zero, Real.rpow_add ht, Real.rpow_natCast]
  ring

private lemma riemannLiouvilleIntegral_rpow_mul_poly_eq {σ α x : ℝ}
    (hσ : 0 < σ) (hα : -1 < α) (p : ℝ[X]) (hx : 0 < x) :
    riemannLiouvilleIntegral σ 0 (fun t ↦ t ^ α * p.eval t) x =
      ∑ j ∈ range (p.natDegree + 1),
        p.coeff j * (Real.Gamma (α + (j : ℝ) + 1) / Real.Gamma (σ + (α + (j : ℝ)) + 1)) *
          x ^ (σ + (α + (j : ℝ))) := by
  rw [riemannLiouvilleIntegral_congr
    (g := fun t ↦ ∑ j ∈ range (p.natDegree + 1), p.coeff j * (t - 0) ^ (α + (j : ℝ)))
    fun t ht ↦ rpow_mul_poly_eq_sum α p ht.1]
  have hint : ∀ j ∈ range (p.natDegree + 1),
      RiemannLiouvilleIntegrable σ 0 (fun t ↦ p.coeff j * (t - 0) ^ (α + (j : ℝ))) x := fun j _ ↦
    (riemannLiouvilleIntegrable_sub_rpow hσ (by linarith [Nat.cast_nonneg (α := ℝ) j]) 0 x).smul _
  rw [(riemannLiouvilleIntegrable_and_integral_sum _ hint).2]
  refine sum_congr rfl fun j _ ↦ ?_
  change riemannLiouvilleIntegral σ 0 (p.coeff j • fun t : ℝ ↦ (t - 0) ^ (α + (j : ℝ))) x = _
  rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow hσ (by linarith [Nat.cast_nonneg (α := ℝ) j]) hx, sub_zero]
  ring

private lemma integrableOn_Ioi_comp_add_right_iff (f : ℝ → ℝ) (x : ℝ) :
    IntegrableOn (fun u ↦ f (x + u)) (Set.Ioi 0) ↔ IntegrableOn f (Set.Ioi x) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi]
  have hkey : (fun u ↦ (Set.Ioi 0).indicator (fun t ↦ f (x + t)) u) =
      fun u ↦ (Set.Ioi x).indicator f (u + x) := by
    ext u
    simp only [Set.indicator, Set.mem_Ioi]
    split_ifs with h1 h2 h2
    · rw [add_comm]
    · linarith
    · linarith
    · rfl
  change Integrable (fun u ↦ (Set.Ioi 0).indicator (fun t ↦ f (x + t)) u) volume ↔
    Integrable ((Set.Ioi x).indicator f) volume
  rw [hkey]
  have hmap : Measure.map (· + x) (volume : Measure ℝ) = volume := map_add_right_eq_self volume x
  have hemb : MeasurableEmbedding (· + x : ℝ → ℝ) :=
    (Homeomorph.addRight x).isClosedEmbedding.measurableEmbedding
  have h := (hemb.integrable_map_iff (g := (Set.Ioi x).indicator f)
    (μ := (volume : Measure ℝ))).symm
  simpa [hmap, Function.comp_def] using h

private lemma integral_Ioi_comp_add_right (f : ℝ → ℝ) (x : ℝ) :
    ∫ u in Set.Ioi 0, f (x + u) = ∫ t in Set.Ioi x, f t := by
  simp_rw [← integral_indicator measurableSet_Ioi]
  have hkey : (fun u ↦ (Set.Ioi 0).indicator (fun t ↦ f (x + t)) u) =
      fun u ↦ (Set.Ioi x).indicator f (u + x) := by
    ext u
    simp only [Set.indicator, Set.mem_Ioi]
    split_ifs with h1 h2 h2
    · rw [add_comm]
    · linarith
    · linarith
    · rfl
  change ∫ u, (Set.Ioi 0).indicator (fun t ↦ f (x + t)) u = ∫ t, (Set.Ioi x).indicator f t
  rw [hkey]
  exact integral_add_right_eq_self _ x

end Helpers

/-! ### Section 1: Algebraic Identities, Negative-Integer Reflection, and Taylor Shift -/

section Algebraic

/-- Negative-integer parameter reflection for generalized Laguerre polynomials: for `k ≤ n`,
`L_n^{(-k)}(X) = ((-1)^k (n - k)! / n!) X^k L_{n - k}^{(k)}(X)`. -/
theorem genLaguerre_neg_natCast {K : Type*} [Field K] [CharZero K] {k n : ℕ} (hk : k ≤ n) :
    genLaguerre K (-(k : K)) n =
      C ((-1 : K) ^ k * ((n - k)! : K) / (n ! : K)) * X ^ k * genLaguerre K (k : K) (n - k) := by
  ext m
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_genLaguerre]
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm, coeff_genLaguerre]
    by_cases hmn : m ≤ n
    · have hmknk : m - k ≤ n - k := by omega
      rw [ite_eq_left hmn, ite_eq_left hmknk]
      have hargL : -(k : K) + (n : K) = ((n - k : ℕ) : K) := by rw [Nat.cast_sub hk]; ring
      have hargR : (k : K) + ((n - k : ℕ) : K) = (n : K) := by rw [Nat.cast_sub hk]; ring
      have hsub : n - k - (m - k) = n - m := by omega
      rw [hargL, hargR, hsub, Ring.choose_natCast, Ring.choose_natCast]
      have hfacL : ((n - k).choose (n - m) : K) * ((n - m)! : K) * ((m - k)! : K) =
          ((n - k)! : K) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show n - m ≤ n - k by omega)
        rw [show n - k - (n - m) = m - k by omega] at h
        exact_mod_cast h
      have hfacR : (n.choose (n - m) : K) * ((n - m)! : K) * (m ! : K) = (n ! : K) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show n - m ≤ n by omega)
        rw [show n - (n - m) = m by omega] at h
        exact_mod_cast h
      have hpow : (-1 : K) ^ k * (-1 : K) ^ (m - k) = (-1 : K) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hmk_ne : ((m - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
      have hn_ne : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hnm_ne : ((n - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
      field_simp [hm_ne, hmk_ne, hn_ne]
      refine mul_right_cancel₀ hnm_ne ?_
      calc (-1 : K) ^ m * ((n - k).choose (n - m) : K) * (n ! : K) * ((m - k)! : K) *
            ((n - m)! : K)
          = (-1 : K) ^ m *
              (((n - k).choose (n - m) : K) * ((n - m)! : K) * ((m - k)! : K)) * (n ! : K) := by
            ring
        _ = (-1 : K) ^ m * ((n - k)! : K) * (n ! : K) := by rw [hfacL]
        _ = (-1 : K) ^ m * ((n - k)! : K) *
              ((n.choose (n - m) : K) * ((n - m)! : K) * (m ! : K)) := by rw [hfacR]
        _ = (m ! : K) * (-1 : K) ^ k * ((n - k)! : K) *
              (-1 : K) ^ (m - k) * (n.choose (n - m) : K) * ((n - m)! : K) := by
            rw [← hpow]; ring
    · have hmknk : ¬ m - k ≤ n - k := by omega
      rw [ite_eq_right hmn, ite_eq_right hmknk, mul_zero]
  · rw [ite_eq_right hkm, mul_zero]
    by_cases hmn : m ≤ n
    · rw [ite_eq_left hmn]
      have hargL : -(k : K) + (n : K) = ((n - k : ℕ) : K) := by rw [Nat.cast_sub hk]; ring
      have hlt : n - k < n - m := by omega
      rw [hargL, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero,
        zero_div]
    · rw [ite_eq_right hmn]

/-- Iterated formal derivative of `genLaguerre K α n` for `k ≤ n`:
`derivative^[k] (L_n^{(α)}) = (-1)^k L_{n - k}^{(α + k)}`. -/
theorem iterate_derivative_genLaguerre (K : Type*) [Field K] [CharZero K] (α : K)
    {k n : ℕ} (hk : k ≤ n) :
    Polynomial.derivative^[k] (genLaguerre K α n) =
      C ((-1 : K) ^ k) * genLaguerre K (α + k) (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), derivative_C_mul]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [hsub, derivative_genLaguerre_succ, mul_neg, ← neg_mul, ← map_neg]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show -((-1 : K) ^ k) = (-1 : K) ^ (k + 1) by rw [pow_succ]; ring, add_assoc]

/-- Above degree `n`, iterated formal derivatives of `genLaguerre K α n` vanish identically. -/
theorem iterate_derivative_genLaguerre_of_lt (K : Type*) [Field K] [CharZero K] (α : K)
    {k n : ℕ} (hk : n < k) :
    Polynomial.derivative^[k] (genLaguerre K α n) = 0 := by
  refine iterate_derivative_eq_zero_of_degree_lt ?_
  rw [degree_genLaguerre]
  exact_mod_cast hk

/-- Real `k`-th iterated derivative of `t ↦ (genLaguerre ℝ α n).eval t` when `k ≤ n`. -/
theorem iteratedDeriv_eval_genLaguerre_of_le (α : ℝ) {k n : ℕ} (hk : k ≤ n) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (genLaguerre ℝ α n).eval t) x =
      (-1 : ℝ) ^ k * (genLaguerre ℝ (α + k) (n - k)).eval x := by
  rw [Polynomial.iteratedDeriv, iterate_derivative_genLaguerre ℝ α hk]
  simp only [eval_mul, eval_C]

/-- Real `k`-th iterated derivative of `t ↦ (genLaguerre ℝ α n).eval t` vanishes when `n < k`. -/
theorem iteratedDeriv_eval_genLaguerre_of_lt (α : ℝ) {k n : ℕ} (hk : n < k) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (genLaguerre ℝ α n).eval t) x = 0 := by
  rw [Polynomial.iteratedDeriv, iterate_derivative_genLaguerre_of_lt ℝ α hk]
  simp only [eval_zero]

/-- Real `k`-th iterated derivative of `t ↦ (genLaguerre ℝ α n).eval t` for arbitrary `k, n : ℕ`. -/
theorem iteratedDeriv_eval_genLaguerre (α : ℝ) (k n : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (genLaguerre ℝ α n).eval t) x =
      if k ≤ n then (-1 : ℝ) ^ k * (genLaguerre ℝ (α + k) (n - k)).eval x else 0 := by
  split_ifs with hk
  · exact iteratedDeriv_eval_genLaguerre_of_le α hk x
  · exact iteratedDeriv_eval_genLaguerre_of_lt α (Nat.lt_of_not_le hk) x

/-- Taylor shift expansion of `genLaguerre K α n`:
`L_n^{(α)}(x + u) = ∑ k ≤ n, (-1)^k L_{n - k}^{(α + k)}(x) u^k / k!`. -/
theorem eval_genLaguerre_add (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) (x u : K) :
    (genLaguerre K α n).eval (x + u) =
      ∑ k ∈ range (n + 1),
        (-1 : K) ^ k * (genLaguerre K (α + k) (n - k)).eval x * u ^ k / (k ! : K) := by
  rw [add_comm, ← taylor_eval x (genLaguerre K α n) u, eval_eq_sum_range,
    natDegree_taylor, natDegree_genLaguerre]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hhd := congrArg (fun p : K[X] ↦ p.eval x)
    (congrFun (factorial_smul_hasseDeriv (R := K) k) (genLaguerre K α n))
  rw [LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at hhd
  rw [taylor_coeff]
  have hiter : (derivative^[k] (genLaguerre K α n)).eval x =
      (-1 : K) ^ k * (genLaguerre K (α + k) (n - k)).eval x := by
    rw [iterate_derivative_genLaguerre K α hkn, eval_mul, eval_C]
  rw [hiter] at hhd
  field_simp [hk_ne]
  linear_combination (u ^ k) * hhd

/-- Algebraic parameter-lowering identity in `K[X]`:
`C α * L_n^{(α)} + X * (L_n^{(α)})' = C (α + n) * L_n^{(α - 1)}`. -/
theorem C_mul_genLaguerre_add_X_mul_derivative (K : Type*) [Field K] [CharZero K]
    (α : K) (n : ℕ) :
    C α * genLaguerre K α n + X * (genLaguerre K α n).derivative =
      C (α + (n : K)) * genLaguerre K (α - 1) n := by
  cases n with
  | zero => simp
  | succ m =>
    have hX := X_mul_derivative_genLaguerre_succ K α m
    have hsub := genLaguerre_succ_eq_sub K (α - 1) m
    rw [sub_add_cancel] at hsub
    rw [hX, hsub]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- Polynomial weighted derivative identity for `α = 1`:
`(X * L_n^{(1)})' = C (n + 1) * L_n^{(0)}`. -/
theorem derivative_X_mul_genLaguerre_one (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (X * genLaguerre K 1 n).derivative = C ((n : K) + 1) * genLaguerre K 0 n := by
  rw [derivative_mul, derivative_X, one_mul, add_comm]
  have h := C_mul_genLaguerre_add_X_mul_derivative K 1 n
  simp only [map_one, one_mul, sub_self] at h
  rw [add_comm, h, add_comm (1 : K) (n : K)]

/-- Polynomial first weighted derivative identity for `α = 2`:
`(X^2 * L_n^{(2)})' = C (n + 2) * X * L_n^{(1)}`. -/
theorem derivative_X_sq_mul_genLaguerre_two (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (X ^ 2 * genLaguerre K 2 n).derivative = C ((n : K) + 2) * X * genLaguerre K 1 n := by
  have h := C_mul_genLaguerre_add_X_mul_derivative K 2 n
  rw [show (2 : K) - 1 = 1 by ring, show (2 : K) + (n : K) = (n : K) + 2 by ring] at h
  calc (X ^ 2 * genLaguerre K 2 n).derivative
      = X * (C (2 : K) * genLaguerre K 2 n + X * (genLaguerre K 2 n).derivative) := by
        rw [derivative_mul, derivative_X_pow]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring
    _ = X * (C ((n : K) + 2) * genLaguerre K 1 n) := by rw [h]
    _ = C ((n : K) + 2) * X * genLaguerre K 1 n := by ring

/-- Polynomial second weighted derivative identity for `α = 2`:
`derivative^[2] (X^2 * L_n^{(2)}) = C ((n + 2)(n + 1)) * L_n^{(0)}`. -/
theorem iterate_derivative_two_X_sq_mul_genLaguerre_two (K : Type*) [Field K] [CharZero K]
    (n : ℕ) :
    Polynomial.derivative^[2] (X ^ 2 * genLaguerre K 2 n) =
      C (((n : K) + 2) * ((n : K) + 1)) * genLaguerre K 0 n := by
  rw [Function.iterate_succ_apply', Function.iterate_one, derivative_X_sq_mul_genLaguerre_two,
    mul_assoc, derivative_C_mul, derivative_X_mul_genLaguerre_one, ← mul_assoc, ← map_mul]

/-- Algebraic backward-difference identity in `K[X]`:
`L_n^{(β)} - (L_n^{(β)})' = L_n^{(β + 1)}`. -/
theorem genLaguerre_sub_derivative (K : Type*) [Field K] [CharZero K] (β : K) (n : ℕ) :
    genLaguerre K β n - (genLaguerre K β n).derivative = genLaguerre K (β + 1) n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [derivative_genLaguerre_succ, genLaguerre_succ_eq_sub K β m]
    ring

/-- Chu–Vandermonde parameter-shift identity for generalized Laguerre polynomials:
`∑ k ≤ n, choose δ k * L_{n - k}^{(α + k)} = L_n^{(α + δ)}`. -/
theorem sum_choose_mul_genLaguerre (K : Type*) [Field K] [CharZero K] (α δ : K) (n : ℕ) :
    ∑ k ∈ range (n + 1), C (Ring.choose δ k) * genLaguerre K (α + k) (n - k) =
      genLaguerre K (α + δ) n := by
  ext j
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_genLaguerre]
  by_cases hjn : j ≤ n
  · rw [ite_eq_left hjn]
    have hsplit : ∑ k ∈ range (n + 1), Ring.choose δ k *
          (if j ≤ n - k then (-1 : K) ^ j * Ring.choose (α + k + ↑(n - k)) (n - k - j) / (j ! : K)
            else 0) =
        ((-1 : K) ^ j / (j ! : K)) *
          ∑ k ∈ range (n - j + 1), Ring.choose δ k * Ring.choose (α + n) ((n - j) - k) := by
      have hcut : ∀ k ∈ range (n + 1),
          Ring.choose δ k *
            (if j ≤ n - k then (-1 : K) ^ j * Ring.choose (α + k + ↑(n - k)) (n - k - j) /
              (j ! : K) else 0) =
          if k ∈ range (n - j + 1) then
            ((-1 : K) ^ j / (j ! : K)) * (Ring.choose δ k * Ring.choose (α + n) ((n - j) - k))
          else 0 := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        by_cases hk_nj : k ≤ n - j
        · have hj_nk : j ≤ n - k := by omega
          rw [ite_eq_left hj_nk, ite_eq_left (mem_range.mpr (by omega)),
            show α + (k : K) + ((n - k : ℕ) : K) = α + (n : K) by rw [Nat.cast_sub hkn]; ring,
            show n - k - j = n - j - k by omega]
          ring
        · have hj_nk : ¬ j ≤ n - k := by omega
          rw [ite_eq_right hj_nk, ite_eq_right (by simp [mem_range]; omega), mul_zero]
      rw [sum_congr rfl hcut, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (range_subset_range.mpr (by omega)), ← mul_sum]
    rw [hsplit, ← Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ Ring.choose δ a * Ring.choose (α + (n : K)) b),
      ← Ring.add_choose_eq (n - j) (Commute.all δ (α + (n : K))),
      show δ + (α + (n : K)) = α + δ + (n : K) by ring]
    ring
  · rw [ite_eq_right hjn]
    refine sum_eq_zero fun k _ ↦ ?_
    have hj_nk : ¬ j ≤ n - k := by omega
    rw [ite_eq_right hj_nk, mul_zero]

end Algebraic

/-! ### Section 2: Exponential-Weight and Power-Weight Iterated Derivatives -/

section ExponentialAndPowerDerivatives

private lemma hasDerivAt_rpow_mul_exp_neg_mul_genLaguerre (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ α * Real.exp (-t) * (genLaguerre ℝ α n).eval t)
      (((n : ℝ) + 1) * x ^ (α - 1) * Real.exp (-x) * (genLaguerre ℝ (α - 1) (n + 1)).eval x)
      x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (genLaguerre ℝ α n).eval t)
      ((genLaguerre ℝ α n).derivative.eval x) x := (genLaguerre ℝ α n).hasDerivAt x
  refine ((hd_pow.mul hd_exp).mul hd_poly).congr_deriv ?_
  have hpow : x ^ α = x * x ^ (α - 1) := by
    calc x ^ α = x ^ ((α - 1) + 1) := by ring_nf
      _ = x ^ (α - 1) * x := by rw [Real.rpow_add hx, Real.rpow_one]
      _ = x * x ^ (α - 1) := mul_comm _ _
  have hlad := congrArg (eval x) (X_mul_derivative_genLaguerre_add_mul ℝ (α - 1) n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, sub_add_cancel] at hlad
  dsimp only [Pi.mul_apply]
  rw [hpow]
  linear_combination x ^ (α - 1) * Real.exp (-x) * hlad

/-- **Exponential-weight Rodrigues differentiation identity**: for all `k, n : ℕ`, `α : ℝ`, and
`0 < x`,
`iteratedDeriv k (t ↦ t ^ α * exp (-t) * L_n^{(α)}(t)) x =
((n + k)! / n!) * x ^ (α - k) * exp (-x) * L_{n + k}^{(α - k)}(x)`. -/
theorem iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre (k n : ℕ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ α * Real.exp (-t) * (genLaguerre ℝ α n).eval t) x =
      ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
        x ^ (α - k) * Real.exp (-x) * (genLaguerre ℝ (α - k) (n + k)).eval x := by
  induction k generalizing x with
  | zero =>
    have hn_ne : ((n ! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp [div_self hn_ne]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k
        (fun t : ℝ ↦ t ^ α * Real.exp (-t) * (genLaguerre ℝ α n).eval t) =ᶠ[𝓝 x]
        fun y ↦ ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
          (y ^ (α - k) * Real.exp (-y) * (genLaguerre ℝ (α - k) (n + k)).eval y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [ih (Set.mem_Ioi.mp hy)]
      ring
    have hd := (hasDerivAt_rpow_mul_exp_neg_mul_genLaguerre (α - k) (n + k) hx).const_mul
      ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ))
    rw [(hd.congr_of_eventuallyEq hev).deriv,
      show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ (n + k)]
    push_cast
    rw [show α - ((k : ℝ) + 1) = α - (k : ℝ) - 1 by ring]
    ring

/-- **Rodrigues formula** for generalized Laguerre polynomials (`n = 0` specialization):
for `0 < x`,
`iteratedDeriv k (t ↦ t ^ (α + k) * exp (-t)) x = k! * x ^ α * exp (-x) * L_k^{(α)}(x)`. -/
theorem rodrigues_genLaguerre (k : ℕ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ (α + k) * Real.exp (-t)) x =
      (k ! : ℝ) * x ^ α * Real.exp (-x) * (genLaguerre ℝ α k).eval x := by
  have h := iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre k 0 (α + k) hx
  simpa only [genLaguerre_zero, eval_one, mul_one, zero_add, Nat.factorial_zero, Nat.cast_one,
    div_one, add_sub_cancel_right] using h

/-- First derivative of the power-weighted Laguerre function for `0 < x`:
`deriv (t ↦ t ^ α * L_n^{(α)}(t)) x = (α + n) * x ^ (α - 1) * L_n^{(α - 1)}(x)`. -/
theorem deriv_rpow_mul_genLaguerre (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t) x =
      (α + (n : ℝ)) * x ^ (α - 1) * (genLaguerre ℝ (α - 1) n).eval x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (genLaguerre ℝ α n).eval t)
      ((genLaguerre ℝ α n).derivative.eval x) x := (genLaguerre ℝ α n).hasDerivAt x
  have hmul := hd_pow.mul hd_poly
  change HasDerivAt (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t) _ x at hmul
  rw [hmul.deriv]
  have hpow : x ^ α = x * x ^ (α - 1) := by
    calc x ^ α = x ^ ((α - 1) + 1) := by ring_nf
      _ = x ^ (α - 1) * x := by rw [Real.rpow_add hx, Real.rpow_one]
      _ = x * x ^ (α - 1) := mul_comm _ _
  have halg := congrArg (eval x) (C_mul_genLaguerre_add_X_mul_derivative ℝ α n)
  simp only [eval_add, eval_mul, eval_C, eval_X] at halg
  rw [hpow]
  linear_combination x ^ (α - 1) * halg

/-- Global derivative identity for `x * L_n^{(1)}(x)`:
`deriv (t ↦ t * L_n^{(1)}(t)) x = (n + 1) * L_n^{(0)}(x)` for all `x : ℝ`. -/
theorem deriv_mul_genLaguerre_one (n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ t * (genLaguerre ℝ 1 n).eval t) x =
      ((n : ℝ) + 1) * (genLaguerre ℝ 0 n).eval x := by
  have heq : (fun t : ℝ ↦ t * (genLaguerre ℝ 1 n).eval t) =
      fun t ↦ (X * genLaguerre ℝ 1 n).eval t := by
    ext t; simp
  rw [heq, Polynomial.deriv, derivative_X_mul_genLaguerre_one, eval_mul, eval_C]

/-- Global first derivative identity for `x^2 * L_n^{(2)}(x)`:
`deriv (t ↦ t^2 * L_n^{(2)}(t)) x = (n + 2) * x * L_n^{(1)}(x)` for all `x : ℝ`. -/
theorem deriv_sq_mul_genLaguerre_two (n : ℕ) (x : ℝ) :
    deriv (fun t : ℝ ↦ t ^ 2 * (genLaguerre ℝ 2 n).eval t) x =
      ((n : ℝ) + 2) * x * (genLaguerre ℝ 1 n).eval x := by
  have heq : (fun t : ℝ ↦ t ^ 2 * (genLaguerre ℝ 2 n).eval t) =
      fun t ↦ (X ^ 2 * genLaguerre ℝ 2 n).eval t := by
    ext t; simp
  rw [heq, Polynomial.deriv, derivative_X_sq_mul_genLaguerre_two, eval_mul, eval_mul, eval_C,
    eval_X]

/-- Global second derivative identity for `x^2 * L_n^{(2)}(x)`:
`iteratedDeriv 2 (t ↦ t^2 * L_n^{(2)}(t)) x = (n + 2) * (n + 1) * L_n^{(0)}(x)` for all `x : ℝ`. -/
theorem iteratedDeriv_two_sq_mul_genLaguerre_two (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 * (genLaguerre ℝ 2 n).eval t) x =
      (((n : ℝ) + 2) * ((n : ℝ) + 1)) * (genLaguerre ℝ 0 n).eval x := by
  have heq : (fun t : ℝ ↦ t ^ 2 * (genLaguerre ℝ 2 n).eval t) =
      fun t ↦ (X ^ 2 * genLaguerre ℝ 2 n).eval t := by
    ext t; simp
  rw [heq, Polynomial.iteratedDeriv, iterate_derivative_two_X_sq_mul_genLaguerre_two]
  simp only [eval_mul, eval_C]

/-- Integer-order iterated derivative of `t ↦ t ^ α * L_n^{(α)}(t)` for `0 < x`:
`iteratedDeriv k (t ↦ t ^ α * L_n^{(α)}(t)) x =
(∏ r < k, (α + n - r)) * x ^ (α - k) * L_n^{(α - k)}(x)`. -/
theorem iteratedDeriv_rpow_mul_genLaguerre (k n : ℕ) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t) x =
      (∏ r ∈ range k, (α + (n : ℝ) - (r : ℝ))) *
        x ^ (α - k) * (genLaguerre ℝ (α - k) n).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t) =ᶠ[𝓝 x]
        fun y ↦ (∏ r ∈ range k, (α + (n : ℝ) - (r : ℝ))) *
          (y ^ (α - k) * (genLaguerre ℝ (α - k) n).eval y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [ih (Set.mem_Ioi.mp hy)]
      ring
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ (α - k) * (genLaguerre ℝ (α - k) n).eval y)
        ((α - (k : ℝ) + (n : ℝ)) * x ^ (α - (k : ℝ) - 1) *
          (genLaguerre ℝ (α - (k : ℝ) - 1) n).eval x) x := by
      have hd_diff : DifferentiableAt ℝ
          (fun y : ℝ ↦ y ^ (α - k) * (genLaguerre ℝ (α - k) n).eval y) x :=
        ((Real.hasDerivAt_rpow_const (p := α - k) (Or.inl hx.ne')).differentiableAt).mul
          (genLaguerre ℝ (α - k) n).differentiableAt
      have hderiv := deriv_rpow_mul_genLaguerre (α - k) n hx
      rw [← hderiv]
      exact hd_diff.hasDerivAt
    rw [(hd.const_mul (∏ r ∈ range k, (α + (n : ℝ) - (r : ℝ)))).congr_of_eventuallyEq hev |>.deriv,
      prod_range_succ, Nat.cast_add, Nat.cast_one]
    rw [show α - ((k : ℝ) + 1) = α - (k : ℝ) - 1 by ring]
    ring

/-- Gamma-ratio form of `iteratedDeriv_rpow_mul_genLaguerre` when `(k : ℝ) - 1 < α`:
`iteratedDeriv k (t ↦ t ^ α * L_n^{(α)}(t)) x =
(Γ(α + n + 1) / Γ(α + n - k + 1)) * x ^ (α - k) * L_n^{(α - k)}(x)`. -/
theorem iteratedDeriv_rpow_mul_genLaguerre_eq_gamma_div (k n : ℕ) {α : ℝ}
    (hαk : (k : ℝ) - 1 < α) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t) x =
      (Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma (α + (n : ℝ) - (k : ℝ) + 1)) *
        x ^ (α - k) * (genLaguerre ℝ (α - k) n).eval x := by
  rw [iteratedDeriv_rpow_mul_genLaguerre k n α hx]
  have hz : 0 < α + (n : ℝ) - (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hprod := Real.prod_range_add_mul_Gamma hz k
  have hrefl : (∏ r ∈ range k, (α + (n : ℝ) - (r : ℝ))) =
      ∏ r ∈ range k, ((α + (n : ℝ) - (k : ℝ) + 1) + (r : ℝ)) := by
    rw [← prod_range_reflect (fun r ↦ (α + (n : ℝ) - (k : ℝ) + 1) + (r : ℝ)) k]
    refine prod_congr rfl fun r hr ↦ ?_
    rw [Nat.cast_sub (Nat.le_sub_one_of_lt (mem_range.mp hr)),
      Nat.cast_sub (Nat.one_le_of_lt (mem_range.mp hr)), Nat.cast_one]
    ring
  rw [show (α + (n : ℝ) - (k : ℝ) + 1) + (k : ℝ) = α + (n : ℝ) + 1 by ring] at hprod
  have hGne : Real.Gamma (α + (n : ℝ) - (k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hz).ne'
  rw [hrefl, ← hprod, mul_div_cancel_right₀ _ hGne]

end ExponentialAndPowerDerivatives

/-! ### Section 3: Left-Sided Riemann–Liouville Fractional Integrals and Derivatives -/

section LeftFractional

/-- For `0 < σ` and `-1 < α`, every weighted polynomial `t ↦ t ^ α * p.eval t` is
Riemann–Liouville integrable of order `σ` anchored at `0` at every `x : ℝ`. -/
theorem riemannLiouvilleIntegrable_rpow_mul_poly {σ α : ℝ}
    (hσ : 0 < σ) (hα : -1 < α) (p : ℝ[X]) (x : ℝ) :
    RiemannLiouvilleIntegrable σ 0 (fun t ↦ t ^ α * p.eval t) x := by
  have heq : Set.EqOn
      (fun t ↦ ∑ j ∈ range (p.natDegree + 1), p.coeff j * (t - 0) ^ (α + (j : ℝ)))
      (fun t ↦ t ^ α * p.eval t) (Set.Ioo 0 x) :=
    fun t ht ↦ (rpow_mul_poly_eq_sum α p ht.1).symm
  refine riemannLiouvilleIntegrable_congr heq (riemannLiouvilleIntegrable_and_integral_sum _ ?_).1
  intro j _
  exact (riemannLiouvilleIntegrable_sub_rpow hσ (by linarith [Nat.cast_nonneg (α := ℝ) j])
    0 x).smul _

/-- Smoothness of `riemannLiouvilleIntegral σ 0 (fun t ↦ t ^ α * p.eval t)` at every `x > 0`. -/
theorem contDiffAt_riemannLiouvilleIntegral_rpow_mul_poly {m : WithTop ℕ∞}
    {σ α x : ℝ} (hσ : 0 < σ) (hα : -1 < α) (p : ℝ[X]) (hx : 0 < x) :
    ContDiffAt ℝ m (riemannLiouvilleIntegral σ 0 (fun t ↦ t ^ α * p.eval t)) x := by
  have hev : riemannLiouvilleIntegral σ 0 (fun t ↦ t ^ α * p.eval t) =ᶠ[𝓝 x]
      fun y ↦ ∑ j ∈ range (p.natDegree + 1),
        p.coeff j * (Real.Gamma (α + (j : ℝ) + 1) / Real.Gamma (σ + (α + (j : ℝ)) + 1)) *
          y ^ (σ + (α + (j : ℝ))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact riemannLiouvilleIntegral_rpow_mul_poly_eq hσ hα p (Set.mem_Ioi.mp hy)
  refine (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul ?_).congr_of_eventuallyEq hev
  simpa using contDiffAt_sub_rpow (n := m) (a := (0 : ℝ)) (γ := σ + (α + (j : ℝ))) hx

/-- **Left-sided Riemann–Liouville fractional integral of Laguerre polynomials**:
for `0 < μ`, `-1 < α`, `n : ℕ`, and `0 < x`,
`I_{0^+}^μ (t ↦ t^α L_n^{(α)}(t)) x =
(Γ(α + n + 1) / Γ(α + n + μ + 1)) x^{α + μ} L_n^{(α + μ)}(x)`. -/
theorem riemannLiouvilleIntegral_rpow_mul_genLaguerre {μ α : ℝ} (hμ : 0 < μ) (hα : -1 < α)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleIntegral μ 0 (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t) x =
      (Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma (α + (n : ℝ) + μ + 1)) *
        x ^ (α + μ) * (genLaguerre ℝ (α + μ) n).eval x := by
  have heq : Set.EqOn
      (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t)
      (fun t : ℝ ↦ ∑ j ∈ range (n + 1),
        ((-1 : ℝ) ^ j * Ring.choose (α + (n : ℝ)) (n - j) / (j ! : ℝ)) *
          (t - 0) ^ (α + (j : ℝ)))
      (Set.Ioo 0 x) := by
    intro t ht
    dsimp only
    rw [genLaguerre_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [sub_zero, Real.rpow_add ht.1, Real.rpow_natCast]
    ring
  have hint : ∀ j ∈ range (n + 1),
      RiemannLiouvilleIntegrable μ 0 (fun t : ℝ ↦
        ((-1 : ℝ) ^ j * Ring.choose (α + (n : ℝ)) (n - j) / (j ! : ℝ)) *
          (t - 0) ^ (α + (j : ℝ))) x := fun j _ ↦
    (riemannLiouvilleIntegrable_sub_rpow hμ (by linarith [Nat.cast_nonneg (α := ℝ) j]) 0 x).smul _
  rw [riemannLiouvilleIntegral_congr heq, (riemannLiouvilleIntegrable_and_integral_sum _ hint).2]
  rw [genLaguerre_def, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  change riemannLiouvilleIntegral μ 0
      (((-1 : ℝ) ^ j * Ring.choose (α + (n : ℝ)) (n - j) / (j ! : ℝ)) •
        fun t : ℝ ↦ (t - 0) ^ (α + (j : ℝ))) x = _
  rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow hμ (by linarith [Nat.cast_nonneg (α := ℝ) j]) hx, sub_zero]
  have hG := choose_mul_gamma_div_gamma (δ := μ) hjn hα (by linarith)
  have hpow : x ^ (μ + (α + (j : ℝ))) = x ^ (α + μ) * x ^ j := by
    rw [show μ + (α + (j : ℝ)) = (α + μ) + (j : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [hpow, show μ + (α + (j : ℝ)) + 1 = α + (j : ℝ) + 1 + μ by ring]
  linear_combination
    ((-1 : ℝ) ^ j / (j ! : ℝ) * (x ^ (α + μ) * x ^ j)) * hG

/-- **Arbitrary-order left-sided Riemann–Liouville fractional derivative of Laguerre polynomials**:
for `μ < k`, `-1 < α`, `μ - 1 < α`, `n : ℕ`, and `0 < x`,
`D_{0^+}^{k, μ} (t ↦ t^α L_n^{(α)}(t)) x =
(Γ(α + n + 1) / Γ(α + n - μ + 1)) x^{α - μ} L_n^{(α - μ)}(x)`. -/
theorem riemannLiouvilleDerivOrder_rpow_mul_genLaguerre (k : ℕ) {μ α : ℝ}
    (hμ : μ < k) (hα : -1 < α) (hαμ : μ - 1 < α) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDerivOrder k μ 0 (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t) x =
      (Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma (α + (n : ℝ) - μ + 1)) *
        x ^ (α - μ) * (genLaguerre ℝ (α - μ) n).eval x := by
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Ring.choose (α + (n : ℝ)) (n - j) / (j ! : ℝ)
  let g : ℕ → ℝ → ℝ := fun j t ↦ c j * (t - 0) ^ (α + (j : ℝ))
  have heq : Set.EqOn
      (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t)
      (fun t : ℝ ↦ ∑ j ∈ range (n + 1), g j t) (Set.Ioo 0 (x + 1)) := by
    intro t ht
    dsimp only
    rw [genLaguerre_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [g, c, eval_mul, eval_C, eval_pow, eval_X]
    rw [sub_zero, Real.rpow_add ht.1, Real.rpow_natCast]
    ring
  have hσ : 0 < (k : ℝ) - μ := sub_pos.mpr hμ
  have hint : ∀ j ∈ range (n + 1), ∀ᶠ y in 𝓝 x,
      RiemannLiouvilleIntegrable ((k : ℝ) - μ) 0 (g j) y := fun j _ ↦
    Filter.Eventually.of_forall fun y ↦
      (riemannLiouvilleIntegrable_sub_rpow hσ
        (by linarith [Nat.cast_nonneg (α := ℝ) j]) 0 y).smul (c j)
  have hcd : ∀ j ∈ range (n + 1),
      ContDiffAt ℝ k (riemannLiouvilleIntegral ((k : ℝ) - μ) 0 (g j)) x := fun j _ ↦ by
    have hfun : riemannLiouvilleIntegral ((k : ℝ) - μ) 0 (g j) =
        c j • riemannLiouvilleIntegral ((k : ℝ) - μ) 0 (fun t : ℝ ↦ (t - 0) ^ (α + (j : ℝ))) :=
      _root_.funext fun y ↦ riemannLiouvilleIntegral_const_smul _ _ _ _ y
    rw [hfun]
    exact contDiffAt_const.smul (contDiffAt_riemannLiouvilleIntegral_sub_rpow hσ
      (by linarith [Nat.cast_nonneg (α := ℝ) j]) hx)
  rw [riemannLiouvilleDerivOrder_congr (b := x + 1) ⟨hx, by linarith⟩ heq,
    riemannLiouvilleDerivOrder_sum (range (n + 1)) hint hcd,
    genLaguerre_def, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  change riemannLiouvilleDerivOrder k μ 0 (c j • fun t : ℝ ↦ (t - 0) ^ (α + (j : ℝ))) x = _
  rw [riemannLiouvilleDerivOrder_smul, smul_eq_mul,
    riemannLiouvilleDerivOrder_sub_rpow_of_pos hx (by linarith [Nat.cast_nonneg (α := ℝ) j])
      hμ (by linarith [Nat.cast_nonneg (α := ℝ) j]),
    sub_zero]
  have hG := choose_mul_gamma_div_gamma (δ := -μ) hjn hα (by linarith)
  have hpow : x ^ (α + (j : ℝ) - μ) = x ^ (α - μ) * x ^ j := by
    rw [show α + (j : ℝ) - μ = (α - μ) + (j : ℝ) by ring, Real.rpow_add hx, Real.rpow_natCast]
  simp only [c, eval_mul, eval_C, eval_pow, eval_X]
  rw [hpow]
  rw [show α + (j : ℝ) + 1 + -μ = α + (j : ℝ) + 1 - μ by ring,
    show α + (n : ℝ) + -μ + 1 = α + (n : ℝ) - μ + 1 by ring,
    show α + -μ = α - μ by ring] at hG
  linear_combination
    ((-1 : ℝ) ^ j / (j ! : ℝ) * (x ^ (α - μ) * x ^ j)) * hG

/-- First-order left-sided Riemann–Liouville fractional derivative of Laguerre polynomials:
for `μ < 1`, `-1 < α`, `μ - 1 < α`, `n : ℕ`, and `0 < x`,
`D_{0^+}^μ (t ↦ t^α L_n^{(α)}(t)) x =
(Γ(α + n + 1) / Γ(α + n - μ + 1)) x^{α - μ} L_n^{(α - μ)}(x)`. -/
theorem riemannLiouvilleDeriv_rpow_mul_genLaguerre {μ α : ℝ}
    (hμ : μ < 1) (hα : -1 < α) (hαμ : μ - 1 < α) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleDeriv μ 0 (fun t : ℝ ↦ t ^ α * (genLaguerre ℝ α n).eval t) x =
      (Real.Gamma (α + (n : ℝ) + 1) / Real.Gamma (α + (n : ℝ) - μ + 1)) *
        x ^ (α - μ) * (genLaguerre ℝ (α - μ) n).eval x := by
  rw [← riemannLiouvilleDerivOrder_one]
  exact riemannLiouvilleDerivOrder_rpow_mul_genLaguerre 1 (by simpa using hμ) hα hαμ n hx

end LeftFractional

/-! ### Section 4: Right-Sided Improper Weyl / Riemann–Liouville Calculus on `(x, ∞)` -/

section RightFractional

/-- Integrability on `(x, ∞)` of the right-sided Weyl/Riemann–Liouville fractional integral of
`t ↦ exp (-t) L_n^{(α)}(t)` for `0 < μ`. -/
theorem integrableOn_Ioi_sub_rpow_mul_exp_neg_genLaguerre {μ : ℝ} (hμ : 0 < μ)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ ((t - x) ^ (μ - 1) / Real.Gamma μ) *
        (Real.exp (-t) * (genLaguerre ℝ α n).eval t)) (Set.Ioi x) := by
  rw [← integrableOn_Ioi_comp_add_right_iff]
  have hsum : IntegrableOn
      (fun u : ℝ ↦ ∑ k ∈ range (n + 1),
        (Real.exp (-x) / Real.Gamma μ *
          ((-1 : ℝ) ^ k * (genLaguerre ℝ (α + k) (n - k)).eval x / (k ! : ℝ))) *
          (u ^ (μ + (k : ℝ) - 1) * Real.exp (-(1 * u)))) (Set.Ioi 0) :=
    integrable_finsetSum (range (n + 1)) fun k _ ↦
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := μ + (k : ℝ)) (r := 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos).const_mul _
  refine hsum.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_left, eval_genLaguerre_add, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show -(x + u) = -x + -u by ring, Real.exp_add,
    show μ + (k : ℝ) - 1 = (μ - 1) + (k : ℝ) by ring, Real.rpow_add hu, Real.rpow_natCast,
    one_mul]
  ring

/-- **Right-sided improper Weyl/Riemann–Liouville fractional integral of `e^{-t} L_n^{(α)}(t)`**:
for `0 < μ`, `α : ℝ`, `n : ℕ`, and `x : ℝ`,
`∫_{x}^∞ ((t - x)^{μ - 1} / Γ(μ)) e^{-t} L_n^{(α)}(t) dt = e^{-x} L_n^{(α - μ)}(x)`. -/
theorem integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre {μ : ℝ} (hμ : 0 < μ)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    ∫ t in Set.Ioi x, ((t - x) ^ (μ - 1) / Real.Gamma μ) *
        (Real.exp (-t) * (genLaguerre ℝ α n).eval t) =
      Real.exp (-x) * (genLaguerre ℝ (α - μ) n).eval x := by
  rw [← integral_Ioi_comp_add_right]
  have hcongr : ∫ u in Set.Ioi 0,
      ((x + u - x) ^ (μ - 1) / Real.Gamma μ) *
        (Real.exp (-(x + u)) * (genLaguerre ℝ α n).eval (x + u)) =
      ∫ u in Set.Ioi 0, ∑ k ∈ range (n + 1),
        (Real.exp (-x) / Real.Gamma μ *
          ((-1 : ℝ) ^ k * (genLaguerre ℝ (α + k) (n - k)).eval x / (k ! : ℝ))) *
          (u ^ (μ + (k : ℝ) - 1) * Real.exp (-(1 * u))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [add_sub_cancel_left, eval_genLaguerre_add, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show -(x + u) = -x + -u by ring, Real.exp_add,
      show μ + (k : ℝ) - 1 = (μ - 1) + (k : ℝ) by ring, Real.rpow_add hu, Real.rpow_natCast,
      one_mul]
    ring
  have hint : ∀ k ∈ range (n + 1), IntegrableOn (fun u : ℝ ↦
      (Real.exp (-x) / Real.Gamma μ *
        ((-1 : ℝ) ^ k * (genLaguerre ℝ (α + k) (n - k)).eval x / (k ! : ℝ))) *
        (u ^ (μ + (k : ℝ) - 1) * Real.exp (-(1 * u)))) (Set.Ioi 0) := fun k _ ↦
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := μ + (k : ℝ)) (r := 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos).const_mul _
  rw [hcongr, integral_finsetSum (range (n + 1)) hint]
  have hterm : ∀ k ∈ range (n + 1),
      (∫ u in Set.Ioi 0, (Real.exp (-x) / Real.Gamma μ *
        ((-1 : ℝ) ^ k * (genLaguerre ℝ (α + k) (n - k)).eval x / (k ! : ℝ))) *
        (u ^ (μ + (k : ℝ) - 1) * Real.exp (-(1 * u)))) =
      Real.exp (-x) * (Ring.choose (-μ) k * (genLaguerre ℝ (α + k) (n - k)).eval x) := by
    intro k _
    rw [integral_const_mul]
    have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := μ + (k : ℝ)) (r := 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos
    rw [div_one, Real.one_rpow, one_mul] at hgam
    rw [hgam]
    have hch := choose_mul_gamma_of_pos hμ k
    have hneg := Ring.choose_neg μ k
    rw [negOnePow_smul_eq] at hneg
    have hGne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    calc Real.exp (-x) / Real.Gamma μ *
          ((-1 : ℝ) ^ k * (genLaguerre ℝ (α + ↑k) (n - k)).eval x / ↑k !) * Real.Gamma (μ + ↑k)
        = Real.exp (-x) * (genLaguerre ℝ (α + ↑k) (n - k)).eval x *
            ((-1 : ℝ) ^ k * (Real.Gamma (μ + ↑k) / ↑k !)) / Real.Gamma μ := by ring
      _ = Real.exp (-x) * (genLaguerre ℝ (α + ↑k) (n - k)).eval x *
            ((-1 : ℝ) ^ k * (Ring.choose (μ + ↑k - 1) k * Real.Gamma μ)) / Real.Gamma μ := by
          rw [← hch]
      _ = Real.exp (-x) * (genLaguerre ℝ (α + ↑k) (n - k)).eval x *
            (((-1 : ℝ) ^ k * Ring.choose (μ + ↑k - 1) k) * Real.Gamma μ) / Real.Gamma μ := by
          ring
      _ = Real.exp (-x) * (Ring.choose (-μ) k * (genLaguerre ℝ (α + ↑k) (n - k)).eval x) *
            (Real.Gamma μ / Real.Gamma μ) := by rw [← hneg]; ring
      _ = Real.exp (-x) * (Ring.choose (-μ) k * (genLaguerre ℝ (α + ↑k) (n - k)).eval x) := by
          rw [div_self hGne, mul_one]
  rw [sum_congr rfl hterm, ← mul_sum, show α - μ = α + (-μ) by ring,
    ← sum_choose_mul_genLaguerre ℝ α (-μ) n, eval_finsetSum]
  simp only [eval_mul, eval_C]

private lemma hasDerivAt_exp_neg_mul_genLaguerre (β : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t) * (genLaguerre ℝ β n).eval t)
      (-(Real.exp (-x) * (genLaguerre ℝ (β + 1) n).eval x)) x := by
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (genLaguerre ℝ β n).eval t)
      ((genLaguerre ℝ β n).derivative.eval x) x := (genLaguerre ℝ β n).hasDerivAt x
  refine (hd_exp.mul hd_poly).congr_deriv ?_
  have hsub := congrArg (eval x) (genLaguerre_sub_derivative ℝ β n)
  simp only [eval_sub] at hsub
  rw [← hsub]
  ring

/-- Iterated exponential-weight derivative of `e^{-t} L_n^{(β)}(t)` on all of `ℝ`:
`(-1)^k (d^k / dx^k) (e^{-x} L_n^{(β)}(x)) = e^{-x} L_n^{(β + k)}(x)`. -/
theorem iteratedDeriv_exp_neg_mul_genLaguerre (k : ℕ) (β : ℝ) (n : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ k * iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * (genLaguerre ℝ β n).eval t) x =
      Real.exp (-x) * (genLaguerre ℝ (β + k) n).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * (genLaguerre ℝ β n).eval t) =
        fun y ↦ (-1 : ℝ) ^ k * (Real.exp (-y) * (genLaguerre ℝ (β + k) n).eval y) := by
      ext y
      have h := ih y
      calc iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * (genLaguerre ℝ β n).eval t) y
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * (genLaguerre ℝ β n).eval t) y := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        _ = (-1 : ℝ) ^ k *
              ((-1 : ℝ) ^ k *
                iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * (genLaguerre ℝ β n).eval t) y) := by
            ring
        _ = (-1 : ℝ) ^ k * (Real.exp (-y) * (genLaguerre ℝ (β + k) n).eval y) := by rw [h]
    rw [hfun, (hasDerivAt_exp_neg_mul_genLaguerre (β + k) n x |>.const_mul ((-1 : ℝ) ^ k)).deriv]
    have hsq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k * (-1 : ℝ) = 1 := by
      rw [pow_succ ((-1 : ℝ)) k]
      have hkk : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination hkk
    rw [show (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ k *
          -(Real.exp (-x) * (genLaguerre ℝ (β + ↑k + 1) n).eval x)) =
        ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k * (-1 : ℝ)) *
          (Real.exp (-x) * (genLaguerre ℝ (β + ↑k + 1) n).eval x) by ring, hsq, one_mul]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-- **Right-sided improper Weyl/Riemann–Liouville fractional derivative of `e^{-t} L_n^{(α)}(t)`**:
for `k : ℕ`, `μ < k`, `α : ℝ`, `n : ℕ`, and `x : ℝ`,
`(-1)^k (d^k / dx^k) ∫_x^∞ ((t - x)^{k - μ - 1} / Γ(k - μ)) e^{-t} L_n^{(α)}(t) dt =
e^{-x} L_n^{(α + μ)}(x)`. -/
theorem iteratedDeriv_integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre (k : ℕ) {μ : ℝ} (hμ : μ < k)
    (α : ℝ) (n : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ k * iteratedDeriv k
        (fun y : ℝ ↦ ∫ t in Set.Ioi y,
          ((t - y) ^ ((k : ℝ) - μ - 1) / Real.Gamma ((k : ℝ) - μ)) *
            (Real.exp (-t) * (genLaguerre ℝ α n).eval t)) x =
      Real.exp (-x) * (genLaguerre ℝ (α + μ) n).eval x := by
  have hfun : (fun y : ℝ ↦ ∫ t in Set.Ioi y,
        ((t - y) ^ ((k : ℝ) - μ - 1) / Real.Gamma ((k : ℝ) - μ)) *
          (Real.exp (-t) * (genLaguerre ℝ α n).eval t)) =
      fun y ↦ Real.exp (-y) * (genLaguerre ℝ (α - ((k : ℝ) - μ)) n).eval y :=
    _root_.funext fun y ↦ integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre (sub_pos.mpr hμ) α n y
  rw [hfun, iteratedDeriv_exp_neg_mul_genLaguerre]
  rw [show α - ((k : ℝ) - μ) + (k : ℝ) = α + μ by ring]

end RightFractional

/-! ### Section 5: Concrete Evaluation Witnesses -/

section Witnesses

/-- Concrete witness (`n = 0`, `α = 0`, `μ = 1 / 2`, `x = 1`):
`I_{0^+}^{1/2} (t ↦ t^0 L_0^{(0)}(t)) 1 = 2 / √π`. -/
theorem riemannLiouvilleIntegral_half_genLaguerre_zero_at_one :
    riemannLiouvilleIntegral (1 / 2) 0
        (fun t : ℝ ↦ t ^ (0 : ℝ) * (genLaguerre ℝ 0 0).eval t) 1 =
      2 / Real.sqrt Real.pi := by
  rw [riemannLiouvilleIntegral_rpow_mul_genLaguerre (by norm_num) (by norm_num) 0 (by norm_num)]
  simp only [Nat.cast_zero, zero_add, add_zero, Real.one_rpow, mul_one, genLaguerre_zero, eval_one,
    Real.Gamma_one]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  field_simp

/-- Concrete witness (`n = 1`, `α = 1 / 2`, `μ = 1 / 2`, `x = 2`):
`D_{0^+}^{1/2} (t ↦ t^{1/2} L_1^{(1/2)}(t)) 2 = -3 √π / 4`. -/
theorem riemannLiouvilleDeriv_half_genLaguerre_one_at_two :
    riemannLiouvilleDeriv (1 / 2) 0
        (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (genLaguerre ℝ (1 / 2) 1).eval t) 2 =
      -(3 * Real.sqrt Real.pi / 4) := by
  rw [riemannLiouvilleDeriv_rpow_mul_genLaguerre (by norm_num) (by norm_num) (by norm_num) 1
    (by norm_num)]
  simp only [Nat.cast_one, sub_self, Real.rpow_zero, mul_one, genLaguerre_one, eval_sub, eval_C,
    eval_X, zero_add]
  rw [show (1 / 2 : ℝ) + 1 + 1 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + 1 - 1 / 2 + 1 = 2 by norm_num,
    show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one]
  ring

/-- Concrete witness (`n = 1`, `α = 1`, `μ = 1 / 2`, `x = 0`):
`∫_0^∞ (t^{-1/2} / Γ(1/2)) e^{-t} L_1^{(1)}(t) dt = 3 / 2`. -/
theorem integral_Ioi_half_exp_neg_mul_genLaguerre_one_at_zero :
    ∫ t in Set.Ioi (0 : ℝ),
        ((t - 0) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) *
          (Real.exp (-t) * (genLaguerre ℝ 1 1).eval t) =
      3 / 2 := by
  rw [integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre (by norm_num) 1 1 0, neg_zero, Real.exp_zero,
    one_mul, genLaguerre_one]
  simp only [eval_sub, eval_C, eval_X]
  norm_num

/-- Concrete witness (`k = 1`, `n = 1`, `α = 1`, `x = 1`):
`d/dt (t e^{-t} L_1^{(1)}(t))|_{t = 1} = -e^{-1}`. -/
theorem iteratedDeriv_one_rpow_mul_exp_neg_mul_genLaguerre_one_at_one :
    iteratedDeriv 1 (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-t) * (genLaguerre ℝ 1 1).eval t) 1 =
      -Real.exp (-1) := by
  rw [iteratedDeriv_rpow_mul_exp_neg_mul_genLaguerre 1 1 1 (by norm_num)]
  simp only [Nat.add_one, Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one,
    div_one, sub_self, Real.rpow_zero, mul_one]
  rw [genLaguerre_def, eval_finsetSum, sum_range_succ, sum_range_succ, sum_range_one]
  norm_num
  have h22 : Ring.choose (2 : ℝ) 2 = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast, Nat.choose_self,
      Nat.cast_one]
  rw [h22]
  ring

end Witnesses

end Polynomial
