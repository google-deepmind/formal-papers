/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.NumberTheory.Analytic.RomanoffSumset.GaussSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import PaperLib.NumberTheory.Analytic.RomanoffSumset.FareyDissection
import PaperLib.NumberTheory.Analytic.GaussianTheta

/-!
# Diagonal Quaternary Theta Series and Signed Circle-Method Bounds

This module develops circle-method infrastructure for general diagonal quaternary quadratic forms
$\sum_{j=0}^{3} a_j x_j^2$ with arbitrary nonzero integer coefficients $a_j \in \mathbb{Z} \setminus
\{0\}$ of any signature:
1. **Nonzero integer sign** (`intSign`) and Gaussian-weighted diagonal quadratic theta series
   `diagQuadTheta` and quaternary representation count `weightedQuatCount`, together with
   continuity, $1$-periodicity, and the Parseval identity.
2. **Poisson transformation** (`diagQuadTheta_poisson_at_rational`) at rational points
   $c / q + \beta$ in terms of `quadGaussSum q (c * b) h`.
3. **Signed Lorentzian kernel** (`signedLorentzian`, `signedSingularIntegral`): coefficient
   factorization separating $|a_j|$ from $\beta$, exact Lorentzian norm for any sign vector
   $s \in \{\pm 1\}^4$, balanced signature $(2, 2)$ evaluation, integrability, asymmetric outer/core
   tail bounds, and general nonzero-frequency Gaussian decay bounds for $Y \ge 1$.
4. **General divisor-sum power bound** (`sum_divisors_rpow_neg_three_fourths_le_rpow`):
   $\sum_{d \mid m} d^{-3/4} \le C(\theta) m^{\theta}$ for every $\theta > 0$.

## Main definitions

- `PaperLib.NumberTheory.Analytic.CircleMethod.intSign`
- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadTheta`
- `PaperLib.NumberTheory.Analytic.CircleMethod.weightedQuatCount`
- `PaperLib.NumberTheory.Analytic.CircleMethod.signedLorentzian`
- `PaperLib.NumberTheory.Analytic.CircleMethod.signedSingularIntegral`

## Main results

- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadTheta_continuous`
- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadTheta_periodic`
- `PaperLib.NumberTheory.Analytic.CircleMethod.integral_diagQuadTheta_prod_eq_weightedQuatCount`
- `PaperLib.NumberTheory.Analytic.CircleMethod.diagQuadTheta_poisson_at_rational`
- `PaperLib.NumberTheory.Analytic.CircleMethod.prod_cpow_half_diagQuad_eq`
- `PaperLib.NumberTheory.Analytic.CircleMethod.norm_prod_four_cpow_half_eq_lorentzian`
- `PaperLib.NumberTheory.Analytic.CircleMethod.prod_four_cpow_half_eq_lorentzian_of_balanced`
- `PaperLib.NumberTheory.Analytic.CircleMethod.signedSingularIntegral_eq_of_balanced`
- `PaperLib.NumberTheory.Analytic.CircleMethod.signedLorentzian_outer_int_le`
- `PaperLib.NumberTheory.Analytic.CircleMethod.signedLorentzian_main_err_le`
- `PaperLib.NumberTheory.Analytic.CircleMethod.lorentzian_nonzero_h_int_le_gen`
- `PaperLib.NumberTheory.Analytic.CircleMethod.sum_divisors_rpow_neg_three_fourths_le_rpow`

## References

- H. D. Kloosterman, *On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$*,
  Acta Math. **49** (1926), 407–464. DOI: `10.1007/BF02564120`.
- R. C. Vaughan, *The Hardy-Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  Cambridge University Press, 1997 (DOI: `10.1017/cbo9780511470929`).

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
* Xiao-Hui Yan, Ya-Ting Xu, *A necessary condition for a Romanoff type theorem*,
  arXiv:2610.28237 (2026) (CC BY 4.0).
-/

public section

namespace PaperLib.NumberTheory.Analytic.CircleMethod

open Filter Finset MeasureTheory Real
open PaperLib.NumberTheory.RomanoffSumset
open PaperLib.NumberTheory.Analytic
  (lorentzian_outer_int_le summable_exp_neg_mul_int_sq tsum_exp_neg_sq_div_le)
open scoped Topology

/-! ### 1. Integer Sign, Diagonal Quadratic Theta Series, and Parseval Identity -/

/-- Nonzero sign on `ℤ`: `1` for `b ≥ 0` and `-1` for `b < 0`. -/
def intSign (b : ℤ) : ℤ :=
  if 0 ≤ b then 1 else -1

/-- Definitional unfolding of `intSign`. -/
theorem intSign_def (b : ℤ) : intSign b = if 0 ≤ b then 1 else -1 := by rfl

/-- The square of `intSign b` is always `1`. -/
@[simp]
theorem intSign_sq (b : ℤ) : intSign b ^ 2 = 1 := by
  unfold intSign
  split_ifs <;> norm_num

/-- Multiplying `intSign b` by `(b.natAbs : ℤ)` recovers `b`. -/
theorem intSign_mul_abs (b : ℤ) : intSign b * (b.natAbs : ℤ) = b := by
  unfold intSign
  split_ifs with hb
  · rw [one_mul, Int.natAbs_of_nonneg hb]
  · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]

/-- For `0 < b`, `intSign b = 1`. -/
theorem intSign_eq_one_of_pos {b : ℤ} (hb : 0 < b) : intSign b = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hb.le h

/-- For `b < 0`, `intSign b = -1`. -/
theorem intSign_eq_neg_one_of_neg {b : ℤ} (hb : b < 0) : intSign b = -1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb)

/-- Gaussian-weighted diagonal quadratic theta series
$\vartheta_b(Y; \alpha) = \sum_{n \in \mathbb{Z}}
  \exp(-n^2 |b| / Y^2 + 2\pi i n^2 b \alpha)$. -/
noncomputable def diagQuadTheta (b : ℤ) (Y α : ℝ) : ℂ :=
  ∑' n : ℤ,
    Complex.exp (-((n : ℂ) ^ 2) * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2) +
      2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (b : ℂ) * (α : ℂ))

/-- Definitional unfolding of `diagQuadTheta`. -/
theorem diagQuadTheta_def (b : ℤ) (Y α : ℝ) :
    diagQuadTheta b Y α =
      ∑' n : ℤ,
        Complex.exp (-((n : ℂ) ^ 2) * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2) +
          2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (b : ℂ) * (α : ℂ)) := by rfl

/-- Gaussian-weighted quaternary representation count
$N_w(a; m; Y) = \sum_{x \in \mathbb{Z}^4,\; \sum_j a_j x_j^2 = m}
  \exp(-(\sum_j |a_j| x_j^2) / Y^2)$. -/
noncomputable def weightedQuatCount (a : Fin 4 → ℤ) (m : ℤ) (Y : ℝ) : ℝ :=
  ∑' x : Fin 4 → ℤ,
    if ∑ j : Fin 4, a j * x j ^ 2 = m then
      Real.exp (-(∑ j : Fin 4, ((a j).natAbs : ℝ) * (x j : ℝ) ^ 2) / Y ^ 2)
    else 0

/-- Definitional unfolding of `weightedQuatCount`. -/
theorem weightedQuatCount_def (a : Fin 4 → ℤ) (m : ℤ) (Y : ℝ) :
    weightedQuatCount a m Y =
      ∑' x : Fin 4 → ℤ,
        if ∑ j : Fin 4, a j * x j ^ 2 = m then
          Real.exp (-(∑ j : Fin 4, ((a j).natAbs : ℝ) * (x j : ℝ) ^ 2) / Y ^ 2)
        else 0 := by rfl

private lemma re_div_sq_sub_two_pi_I (a : ℝ) (Y b β : ℝ) :
    ((a : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)).re = a / Y ^ 2 := by
  rw [show ((a : ℂ) / (Y : ℂ) ^ 2) = (((a / Y ^ 2 : ℝ) : ℂ)) by push_cast; rfl]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im]; ring

private lemma im_div_sq_sub_two_pi_I (a : ℝ) (Y b β : ℝ) :
    ((a : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)).im =
      -(2 * Real.pi * b * β) := by
  rw [show ((a : ℂ) / (Y : ℂ) ^ 2) = (((a / Y ^ 2 : ℝ) : ℂ)) by push_cast; rfl]
  simp only [Complex.sub_im, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im]; ring

private lemma norm_diagQuadTheta_term (b : ℤ) (Y α : ℝ) (n : ℤ) :
    ‖Complex.exp (-((n : ℂ) ^ 2) * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2) +
        2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (b : ℂ) * (α : ℂ))‖ =
      Real.exp (-((b.natAbs : ℝ) / Y ^ 2) * (n : ℝ) ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  rw [show (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2) = (((b.natAbs : ℝ) / Y ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show ((n : ℂ) ^ 2) = ((((n : ℝ) ^ 2 : ℝ) : ℂ)) by push_cast; rfl]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring

private lemma summable_diagQuadTheta_bound {b : ℤ} (hb : b ≠ 0) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun n : ℤ ↦ Real.exp (-((b.natAbs : ℝ) / Y ^ 2) * (n : ℝ) ^ 2)) :=
  summable_exp_neg_mul_int_sq
    (div_pos (by exact_mod_cast Int.natAbs_pos.mpr hb) (sq_pos_of_pos hY))

private lemma summable_diagQuadTheta_term {b : ℤ} (hb : b ≠ 0) {Y : ℝ} (hY : 0 < Y)
    (α : ℝ) :
    Summable (fun n : ℤ ↦
      Complex.exp (-((n : ℂ) ^ 2) * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2) +
        2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (b : ℂ) * (α : ℂ))) := by
  refine Summable.of_norm_bounded (summable_diagQuadTheta_bound hb hY) (fun n ↦ ?_)
  rw [norm_diagQuadTheta_term]

/-- Continuity of the diagonal quadratic theta series `diagQuadTheta b Y` for `b ≠ 0`, `Y > 0`. -/
@[fun_prop]
theorem diagQuadTheta_continuous {b : ℤ} (hb : b ≠ 0) {Y : ℝ} (hY : 0 < Y) :
    Continuous (diagQuadTheta b Y) := by
  refine continuous_tsum (fun n ↦ ?_) (summable_diagQuadTheta_bound hb hY) (fun n α ↦ ?_)
  · fun_prop
  · rw [norm_diagQuadTheta_term]

/-- $1$-periodicity of `diagQuadTheta b Y`. -/
theorem diagQuadTheta_periodic (b : ℤ) (Y : ℝ) :
    Function.Periodic (diagQuadTheta b Y) 1 := by
  intro α
  unfold diagQuadTheta
  refine tsum_congr (fun n ↦ ?_)
  have hexp :
      -((n : ℂ) ^ 2) * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2) +
          2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (b : ℂ) * ((α + 1 : ℝ) : ℂ) =
        (-((n : ℂ) ^ 2) * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2) +
          2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (b : ℂ) * (α : ℂ)) +
          ((n ^ 2 * b : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma integral_cexp_two_pi_I_int (k : ℤ) :
    (∫ α in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h1
      have h3 := h2.div_const c
      rwa [mul_div_cancel_right₀ _ hc] at h3
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (c * (t : ℂ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp c = 1 := by
      have hEq : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by simp only [c]; ring
      rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

private def equivFin4Int : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
  { toFun := fun x ↦ ((x 0, x 1), (x 2, x 3))
    invFun := fun p j ↦ match j with
      | ⟨0, _⟩ => p.1.1
      | ⟨1, _⟩ => p.1.2
      | ⟨2, _⟩ => p.2.1
      | ⟨3, _⟩ => p.2.2
    left_inv := fun x ↦ by ext j; fin_cases j <;> rfl
    right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }

private lemma hasSum_fin4_prod {R : Type*} [NormedCommRing R] [NormMulClass R] [CompleteSpace R]
    {f : Fin 4 → ℤ → R} {s : Fin 4 → R}
    (hnorm : ∀ j, Summable (fun n ↦ ‖f j n‖)) (hs : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun x : Fin 4 → ℤ ↦ ∏ j : Fin 4, f j (x j)) (∏ j : Fin 4, s j) := by
  have hnn : ∀ j, Summable (fun n ↦ ‖‖f j n‖‖) := fun j ↦
    (hnorm j).congr fun n ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  have h01_hs : HasSum (fun p : ℤ × ℤ ↦ f 0 p.1 * f 1 p.2) (s 0 * s 1) :=
    (hs 0).mul (hs 1) (summable_mul_of_summable_norm (hnorm 0) (hnorm 1))
  have h23_hs : HasSum (fun p : ℤ × ℤ ↦ f 2 p.1 * f 3 p.2) (s 2 * s 3) :=
    (hs 2).mul (hs 3) (summable_mul_of_summable_norm (hnorm 2) (hnorm 3))
  have h01_norm : Summable (fun p : ℤ × ℤ ↦ ‖f 0 p.1 * f 1 p.2‖) :=
    (summable_mul_of_summable_norm (hnn 0) (hnn 1)).congr fun p ↦ (norm_mul _ _).symm
  have h23_norm : Summable (fun p : ℤ × ℤ ↦ ‖f 2 p.1 * f 3 p.2‖) :=
    (summable_mul_of_summable_norm (hnn 2) (hnn 3)).congr fun p ↦ (norm_mul _ _).symm
  have h0123_hs : HasSum
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ (f 0 p.1.1 * f 1 p.1.2) * (f 2 p.2.1 * f 3 p.2.2))
      ((s 0 * s 1) * (s 2 * s 3)) :=
    h01_hs.mul h23_hs (summable_mul_of_summable_norm h01_norm h23_norm)
  have hprod_s : (s 0 * s 1) * (s 2 * s 3) = ∏ j : Fin 4, s j := by rw [Fin.prod_univ_four]; ring
  rw [hprod_s] at h0123_hs
  refine ((equivFin4Int.hasSum_iff).mpr h0123_hs).congr_fun fun x ↦ ?_
  rw [Fin.prod_univ_four]; simp only [Function.comp_apply, equivFin4Int, Equiv.coe_fn_mk]; ring

private lemma hasSum_fin4_prod_real {f : Fin 4 → ℤ → ℝ} {s : Fin 4 → ℝ}
    (hnn : ∀ j n, 0 ≤ f j n) (hs : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun x : Fin 4 → ℤ ↦ ∏ j : Fin 4, f j (x j)) (∏ j : Fin 4, s j) :=
  hasSum_fin4_prod (fun j ↦ (hs j).summable.congr fun n ↦ (Real.norm_of_nonneg (hnn j n)).symm) hs

private lemma summable_fin4_prod_real {f : Fin 4 → ℤ → ℝ}
    (hf_nn : ∀ j n, 0 ≤ f j n) (hf : ∀ j, Summable (f j)) :
    Summable (fun x : Fin 4 → ℤ ↦ ∏ j : Fin 4, f j (x j)) :=
  (hasSum_fin4_prod_real hf_nn fun j ↦ (hf j).hasSum).summable

private lemma hasSum_fin4_prod_complex {f : Fin 4 → ℤ → ℂ} {s : Fin 4 → ℂ}
    (hnorm : ∀ j, Summable (fun n ↦ ‖f j n‖)) (hs : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun x : Fin 4 → ℤ ↦ ∏ j : Fin 4, f j (x j)) (∏ j : Fin 4, s j) :=
  hasSum_fin4_prod hnorm hs

private lemma summable_diagQuad_weight {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun x : Fin 4 → ℤ ↦
      Real.exp (-(∑ j : Fin 4, ((a j).natAbs : ℝ) * (x j : ℝ) ^ 2) / Y ^ 2)) := by
  have hprod :
      (fun x : Fin 4 → ℤ ↦
        Real.exp (-(∑ j : Fin 4, ((a j).natAbs : ℝ) * (x j : ℝ) ^ 2) / Y ^ 2)) =
      fun x : Fin 4 → ℤ ↦
        ∏ j : Fin 4, Real.exp (-(((a j).natAbs : ℝ) / Y ^ 2) * (x j : ℝ) ^ 2) := by
    ext x; rw [← Real.exp_sum]; congr 1; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hprod]
  exact summable_fin4_prod_real
    (f := fun j n ↦ Real.exp (-(((a j).natAbs : ℝ) / Y ^ 2) * (n : ℝ) ^ 2))
    (fun _ _ ↦ (Real.exp_pos _).le) (fun j ↦ summable_diagQuadTheta_bound (ha j) hY)

/-- **Parseval identity** for the diagonal quaternary quadratic form:
$$\int_{0}^{1} \left(\prod_{j=0}^{3} \vartheta_{a_j}(Y; \alpha)\right)
  \exp(-2\pi i m \alpha)\,d\alpha = N_w(a; m; Y).$$ -/
theorem integral_diagQuadTheta_prod_eq_weightedQuatCount (a : Fin 4 → ℤ) (ha : ∀ j, a j ≠ 0)
    (m : ℤ) {Y : ℝ} (hY : 0 < Y) :
    (∫ α in (0 : ℝ)..1,
      (∏ j : Fin 4, diagQuadTheta (a j) Y α) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) =
      (weightedQuatCount a m Y : ℂ) := by
  let F : (Fin 4 → ℤ) → ℝ → ℂ := fun x α ↦
    (∏ j : Fin 4,
      Complex.exp (-((x j : ℂ) ^ 2) * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2) +
        2 * Real.pi * Complex.I * ((x j : ℂ) ^ 2) * (a j : ℂ) * (α : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))
  let B : (Fin 4 → ℤ) → ℝ := fun x ↦
    Real.exp (-(∑ j : Fin 4, ((a j).natAbs : ℝ) * (x j : ℝ) ^ 2) / Y ^ 2)
  have hnorm : ∀ x α, ‖F x α‖ = B x := fun x α ↦ by
    simp only [F, B, norm_mul, norm_prod]
    have hce : ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, show (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)).re = 0 by
        simp [Complex.mul_re, Complex.mul_im], Real.exp_zero]
    have hp : (∏ j : Fin 4,
        ‖Complex.exp (-((x j : ℂ) ^ 2) * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2) +
          2 * Real.pi * Complex.I * ((x j : ℂ) ^ 2) * (a j : ℂ) * (α : ℂ))‖) =
        ∏ j : Fin 4, Real.exp (-(((a j).natAbs : ℝ) / Y ^ 2) * (x j : ℝ) ^ 2) :=
      Finset.prod_congr rfl fun j _ ↦ norm_diagQuadTheta_term (a j) Y α (x j)
    rw [hce, mul_one, hp, ← Real.exp_sum]
    congr 2; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hhasSum : ∀ α : ℝ, HasSum (fun x ↦ F x α)
      ((∏ j : Fin 4, diagQuadTheta (a j) Y α) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) := fun α ↦ by
    have hnorm_j : ∀ j : Fin 4, Summable (fun n : ℤ ↦
        ‖Complex.exp (-((n : ℂ) ^ 2) * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2) +
          2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (a j : ℂ) * (α : ℂ))‖) := fun j ↦
      (summable_diagQuadTheta_bound (ha j) hY).congr
        fun n ↦ (norm_diagQuadTheta_term (a j) Y α n).symm
    have hhs_j : ∀ j : Fin 4, HasSum (fun n : ℤ ↦
        Complex.exp (-((n : ℂ) ^ 2) * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2) +
          2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (a j : ℂ) * (α : ℂ)))
        (diagQuadTheta (a j) Y α) := fun j ↦ by
      unfold diagQuadTheta
      exact (summable_diagQuadTheta_term (ha j) hY α).hasSum
    exact (hasSum_fin4_prod_complex hnorm_j hhs_j).mul_right _
  have hint_hs : HasSum (fun x ↦ ∫ α in (0 : ℝ)..1, F x α)
      (∫ α in (0 : ℝ)..1,
        (∏ j : Fin 4, diagQuadTheta (a j) Y α) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun x _ ↦ B x)
      (fun x ↦ (by fun_prop : Continuous fun α ↦ F x α).aestronglyMeasurable)
      (fun x ↦ Filter.Eventually.of_forall fun α _ ↦ (hnorm x α).le)
      (Filter.Eventually.of_forall fun _ _ ↦ summable_diagQuad_weight ha hY)
      intervalIntegrable_const (Filter.Eventually.of_forall fun α _ ↦ hhasSum α)
  have hterm : ∀ x : Fin 4 → ℤ, (∫ α in (0 : ℝ)..1, F x α) =
      ((if (∑ j : Fin 4, a j * x j ^ 2) = m then B x else 0 : ℝ) : ℂ) := fun x ↦ by
    let k : ℤ := (∑ j : Fin 4, a j * x j ^ 2) - m
    have hFx : (fun α : ℝ ↦ F x α) = fun α : ℝ ↦
        (B x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) := by
      ext α; simp only [F, B, ← Complex.exp_sum, ← Complex.exp_add, Complex.ofReal_exp]; congr 1
      have hterm_j : ∀ j : Fin 4,
          -((x j : ℂ) ^ 2) * (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2) +
              2 * Real.pi * Complex.I * ((x j : ℂ) ^ 2) * (a j : ℂ) * (α : ℂ) =
            -(((a j).natAbs : ℝ) : ℂ) * ((x j : ℝ) : ℂ) ^ 2 / (Y : ℂ) ^ 2 +
              2 * Real.pi * Complex.I * ((a j * x j ^ 2 : ℤ) : ℂ) * (α : ℂ) := fun j ↦ by
        push_cast; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hterm_j j, Finset.sum_add_distrib]
      have hcastB : (((-(∑ j : Fin 4, ((a j).natAbs : ℝ) * (x j : ℝ) ^ 2) / Y ^ 2 : ℝ) : ℂ)) =
          ∑ j : Fin 4, -(((a j).natAbs : ℝ) : ℂ) * ((x j : ℝ) : ℂ) ^ 2 / (Y : ℂ) ^ 2 := by
        push_cast; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hcastK : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (α : ℂ) =
          (∑ j : Fin 4, 2 * (Real.pi : ℂ) * Complex.I * ((a j * x j ^ 2 : ℤ) : ℂ) * (α : ℂ)) +
          -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ) := by
        simp only [k, Int.cast_sub, Int.cast_sum]
        rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        ring
      rw [hcastB, hcastK]; ring
    rw [hFx, intervalIntegral.integral_const_mul, integral_cexp_two_pi_I_int k]
    by_cases h : (∑ j : Fin 4, a j * x j ^ 2) = m
    · simp [show k = 0 from sub_eq_zero.mpr h, h]
    · simp [show k ≠ 0 from mt sub_eq_zero.mp h, h]
  rw [← hint_hs.tsum_eq, tsum_congr hterm, ← Complex.ofReal_tsum]; rfl

/-! ### 2. Poisson Transformation at Rational Points -/

private lemma cpow_half_pi_div_eq_inv_cpow {z : ℂ} (hz : 0 < z.re) :
    1 / (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) = ((Real.pi : ℂ) / z) ^ ((1 : ℂ) / 2) := by
  have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hw1_re : 0 < (z / (Real.pi : ℂ)).re := by
    rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.re_ofReal_mul]; positivity
  have hw2_re : 0 < ((Real.pi : ℂ) / z).re := by
    rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
    have := Complex.normSq_pos.mpr hz_ne; positivity
  have harg_sum :
      (z / (Real.pi : ℂ)).arg + ((Real.pi : ℂ) / z).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1_re)
    have h2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw2_re)
    rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
  have hmul : (z / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) * ((Real.pi : ℂ) / z) ^ ((1 : ℂ) / 2) = 1 := by
    rw [← Complex.mul_cpow harg_sum, div_mul_div_cancel₀ hpi_ne, div_self hz_ne, Complex.one_cpow]
  rw [one_div]; exact inv_eq_of_mul_eq_one_right hmul

/-- **Poisson transformation** of `diagQuadTheta b Y` at rational points `c / q + β`:
for `b ≠ 0`, `q ≥ 1`, `c : ℤ`, `Y > 0`, and `β : ℝ`,
$$\vartheta_b\!\left(Y; \frac{c}{q} + \beta\right) =
  \frac{(\pi / (|b|/Y^2 - 2\pi i b \beta))^{1/2}}{q}
  \sum_{h \in \mathbb{Z}} G(q, c b, h)
  \exp\!\left(-\frac{(\pi h)^2}{q^2 (|b|/Y^2 - 2\pi i b \beta)}\right).$$ -/
theorem diagQuadTheta_poisson_at_rational {b : ℤ} (hb : b ≠ 0) {q : ℕ} (hq : 0 < q) (c : ℤ)
    {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    diagQuadTheta b Y ((c : ℝ) / q + β) =
      ((Real.pi / (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2) / q) *
        ∑' h : ℤ,
          quadGaussSum q (c * b) h *
            Complex.exp (-((Real.pi * (h : ℂ)) ^ 2) /
              ((q : ℂ) ^ 2 * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2 -
                2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)))) := by
  let z : ℂ := ↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)
  let w : ℂ := z / (Real.pi : ℂ)
  have hb_pos : (0 : ℝ) < (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
  have hz_re : 0 < z.re := by
    rw [show z.re = (b.natAbs : ℝ) / Y ^ 2 from re_div_sq_sub_two_pi_I (b.natAbs : ℝ) Y b β]
    positivity
  have hw_re : 0 < w.re := by
    rw [show w = (((Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * z by
      simp only [w, div_eq_mul_inv, Complex.ofReal_inv, mul_comm], Complex.re_ofReal_mul]
    positivity
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqC0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hterm_eq : ∀ n : ℤ,
      Complex.exp (-((n : ℂ) ^ 2) * (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2) +
          2 * Real.pi * Complex.I * ((n : ℂ) ^ 2) * (b : ℂ) * (((c : ℝ) / q + β : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((c * b * n ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * w * (n : ℂ) ^ 2) := fun n ↦ by
    rw [← Complex.exp_add]; congr 1
    simp only [w, z, Int.cast_mul, Int.cast_pow, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    field_simp [hpi]; ring
  let e : ℤ ≃ Fin q × ℤ :=
    { toFun := fun n ↦ (⟨(n % (q : ℤ)).toNat, by
        have := Int.emod_lt_of_pos n (by exact_mod_cast hq : (0 : ℤ) < (q : ℤ))
        have := Int.emod_nonneg n hq0; omega⟩, n / (q : ℤ))
      invFun := fun p ↦ (q : ℤ) * p.2 + (p.1.val : ℤ)
      left_inv := fun n ↦ by
        simpa only [Int.toNat_of_nonneg (Int.emod_nonneg n hq0)] using Int.mul_ediv_add_emod n q
      right_inv := fun ⟨⟨r, hr⟩, k⟩ ↦ by
        have hdiv : ((q : ℤ) * k + (r : ℤ)) / (q : ℤ) = k := by
          rw [add_comm, Int.add_mul_ediv_left _ _ hq0,
            Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr), zero_add]
        have hmod : ((q : ℤ) * k + (r : ℤ)) % (q : ℤ) = (r : ℤ) := by
          rw [add_comm, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
        ext <;> simp [hmod, hdiv] }
  have hsplit : diagQuadTheta b Y ((c : ℝ) / q + β) =
      ∑ r ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * ((c * b * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
        ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2) := by
    unfold diagQuadTheta; rw [tsum_congr hterm_eq, ← e.symm.tsum_eq]
    have hprod_sum : Summable (fun p : Fin q × ℤ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((c * b * (e.symm p) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * w * ((e.symm p : ℤ) : ℂ) ^ 2)) :=
      e.symm.summable_iff.mpr ((summable_diagQuadTheta_term hb hY ((c : ℝ) / q + β)).congr hterm_eq)
    rw [hprod_sum.tsum_prod' (fun r ↦ hprod_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
      tsum_fintype, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_range.mp hr, ↓reduceDIte, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    have hexp : 2 * Real.pi * Complex.I *
        ((c * b * ((q : ℤ) * k + (r : ℤ)) ^ 2 : ℤ) : ℂ) / (q : ℂ) =
        2 * Real.pi * Complex.I * ((c * b * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ) +
        ((c * b * ((q : ℤ) * k ^ 2 + 2 * k * (r : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hqC0]; ring
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; push_cast; rfl
  have hpois : ∀ r ∈ Finset.range q,
      (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2)) =
        ((Real.pi : ℂ) / z) ^ ((1 : ℂ) / 2) / (q : ℂ) *
          ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
            ((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z)) := fun r _ ↦ by
    have hp : (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2)) =
        (1 / ((q : ℂ) * w ^ ((1 : ℂ) / 2))) *
          ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
            (Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) := by
      simpa only [Int.cast_natCast] using shiftedTheta_poisson hw_re hq (r : ℤ)
    rw [show 1 / ((q : ℂ) * w ^ ((1 : ℂ) / 2)) = ((Real.pi : ℂ) / z) ^ ((1 : ℂ) / 2) / (q : ℂ) by
      rw [show 1 / ((q : ℂ) * w ^ ((1 : ℂ) / 2)) = (1 / w ^ ((1 : ℂ) / 2)) / (q : ℂ) by ring]
      congr 1; exact cpow_half_pi_div_eq_inv_cpow hz_re] at hp
    rw [hp]; congr 1; refine tsum_congr fun h ↦ ?_; congr 1
    simp only [w]; field_simp [hpi, hqC0]
  have hsum_h : ∀ r : ℕ, Summable (fun h : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((c * b * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) /
        (q : ℂ)) * Complex.exp (-((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z))) := fun r ↦ by
    have hq2z_re : 0 < ((q : ℂ) ^ 2 * z).re := by
      rw [show (q : ℂ) ^ 2 = (((q : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      exact mul_pos (sq_pos_of_pos (by exact_mod_cast hq : (0 : ℝ) < (q : ℝ))) hz_re
    have hne : ((q : ℂ) ^ 2 * z) ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hq2z_re; exact lt_irrefl 0 hq2z_re
    have hinv_re : 0 < ((Real.pi : ℂ) ^ 2 / ((q : ℂ) ^ 2 * z)).re := by
      rw [div_eq_mul_inv, show (Real.pi : ℂ) ^ 2 = (((Real.pi ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.inv_re]
      exact mul_pos (pow_pos Real.pi_pos 2) (div_pos hq2z_re (Complex.normSq_pos.mpr hne))
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq hinv_re) (fun h ↦ ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, show (2 * Real.pi * Complex.I *
        ((c * b * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ)).re = 0 by
      rw [mul_div_assoc, show ((c * b * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ) =
          ((((c * b * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℝ) / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring,
      Real.exp_zero, one_mul, show (-((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z)).re =
        -((Real.pi : ℂ) ^ 2 / ((q : ℂ) ^ 2 * z)).re * (h : ℝ) ^ 2 by
      rw [show (-((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z)) =
          -(((h : ℝ) ^ 2 : ℝ) : ℂ) * ((Real.pi : ℂ) ^ 2 / ((q : ℂ) ^ 2 * z)) by push_cast; ring,
        neg_mul, Complex.neg_re, Complex.re_ofReal_mul]; ring]
  have hrewrite :
      (∑ r ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * ((c * b * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
        ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2)) =
      ((Real.pi : ℂ) / z) ^ ((1 : ℂ) / 2) / (q : ℂ) *
        ∑ r ∈ Finset.range q, ∑' h : ℤ,
          Complex.exp (2 * Real.pi * Complex.I *
            ((c * b * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
          Complex.exp (-((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [hpois r hr]
    rw [show Complex.exp (2 * Real.pi * Complex.I * ((c * b * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
          (((Real.pi : ℂ) / z) ^ ((1 : ℂ) / 2) / (q : ℂ) *
            ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
              ((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z))) =
        ((Real.pi : ℂ) / z) ^ ((1 : ℂ) / 2) / (q : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * ((c * b * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
          ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
            ((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z))) by ring]
    congr 1; rw [← tsum_mul_left]; refine tsum_congr fun h ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsplit, hrewrite, ← Summable.tsum_finsetSum (fun r _ ↦ hsum_h r)]
  dsimp only [z]
  congr 1; refine tsum_congr fun h ↦ ?_; rw [← Finset.sum_mul, quadGaussSum_def]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [addCharZMod_def]

/-! ### 3. Signed Lorentzian Kernel, Singular Integral, and Nonzero-Frequency Bounds -/

/-- Signed Lorentzian product of four half-power factors:
$L_s(Y; \beta) = \prod_{j=0}^{3} (\pi / (Y^{-2} - 2\pi i s_j \beta))^{1/2}$. -/
noncomputable def signedLorentzian (s : Fin 4 → ℤ) (Y β : ℝ) : ℂ :=
  ∏ j : Fin 4,
    ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) ^
      ((1 : ℂ) / 2)

/-- Signed quaternary singular integral
$I_s(Y; m) = \int_{-\infty}^{\infty} L_s(Y; \beta) \exp(-2\pi i m \beta)\,d\beta$. -/
noncomputable def signedSingularIntegral (s : Fin 4 → ℤ) (Y m : ℝ) : ℂ :=
  ∫ β : ℝ, signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))

private lemma cpow_half_pi_div_coeff_one {b : ℤ} (hb : b ≠ 0) {Y : ℝ} (_hY : 0 < Y) (β : ℝ) :
    ((Real.pi : ℂ) / (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2) =
      (((Real.sqrt (b.natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
        ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (intSign b : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2) := by
  have hb_pos : (0 : ℝ) < (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
  let z_s : ℂ := (1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (intSign b : ℂ) * (β : ℂ)
  have hden_eq : (↑(b.natAbs : ℝ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)) =
      (b.natAbs : ℂ) * z_s := by
    have hsign : (b : ℂ) = (intSign b : ℂ) * (b.natAbs : ℂ) := by
      rw [← Int.cast_natCast b.natAbs, ← Int.cast_mul, intSign_mul_abs]
    rw [show (↑(b.natAbs : ℝ) : ℂ) = (b.natAbs : ℂ) by push_cast; rfl, hsign]
    simp only [z_s]; ring
  rw [hden_eq, show (Real.pi : ℂ) / ((b.natAbs : ℂ) * z_s) =
      (((b.natAbs : ℝ)⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) / z_s) by
    rw [Complex.ofReal_inv, Complex.ofReal_natCast]; ring_nf]
  have harg : (((b.natAbs : ℝ)⁻¹ : ℝ) : ℂ).arg + ((Real.pi : ℂ) / z_s).arg ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (inv_nonneg.mpr hb_pos.le), zero_add]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  rw [Complex.mul_cpow harg]
  congr 1
  have hhalf : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hhalf, ← Complex.ofReal_cpow (inv_nonneg.mpr hb_pos.le)]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]

/-- Factor out the coefficient magnitudes `(∏ j, √|a_j|)⁻¹` from the four Poisson square-root
prefactors, decoupling `|a_j|` from `β`. -/
theorem prod_cpow_half_diagQuad_eq {a : Fin 4 → ℤ} (ha : ∀ j, a j ≠ 0) {Y : ℝ} (hY : 0 < Y)
    (β : ℝ) :
    (∏ j : Fin 4,
      ((Real.pi : ℂ) / (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) =
      (((∏ j : Fin 4, Real.sqrt ((a j).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
        signedLorentzian (fun j ↦ intSign (a j)) Y β := by
  have h1 : (∏ j : Fin 4,
      ((Real.pi : ℂ) / (↑((a j).natAbs : ℝ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (a j : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) =
      ∏ j : Fin 4,
        ((((Real.sqrt ((a j).natAbs : ℝ))⁻¹ : ℝ) : ℂ) *
          ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (intSign (a j) : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) :=
    Finset.prod_congr rfl fun j _ ↦ cpow_half_pi_div_coeff_one (ha j) hY β
  rw [h1, Finset.prod_mul_distrib]
  congr 1
  push_cast
  rw [Finset.prod_inv_distrib]

private lemma signedLorentzian_factor_re_pos {s : ℤ} {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    0 < ((Real.pi : ℂ) /
      ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s : ℂ) * (β : ℂ))).re := by
  let z : ℂ := (1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s : ℂ) * (β : ℂ)
  have hz_re : z.re = 1 / Y ^ 2 := by
    dsimp only [z]
    simpa only [Complex.ofReal_one, Complex.ofReal_intCast] using re_div_sq_sub_two_pi_I 1 Y s β
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hz_re
    exact (by positivity : (0 : ℝ) < 1 / Y ^ 2).ne hz_re
  rw [show (Real.pi : ℂ) / z = ((Real.pi : ℝ) : ℂ) * z⁻¹ from by rw [div_eq_mul_inv],
    Complex.re_ofReal_mul, Complex.inv_re, hz_re]
  have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  positivity

private lemma norm_sq_signedLorentzian_factor {s : ℤ} (hs : s ^ 2 = 1) {Y : ℝ} (hY : 0 < Y)
    (β : ℝ) :
    ‖(Real.pi : ℂ) /
      ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s : ℂ) * (β : ℂ))‖ ^ 2 =
      Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) := by
  let z : ℂ := (1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s : ℂ) * (β : ℂ)
  have hz_re : z.re = Y ^ (-2 : ℤ) := by
    have h1 : z.re = 1 / Y ^ 2 := by
      dsimp only [z]
      simpa only [Complex.ofReal_one, Complex.ofReal_intCast] using re_div_sq_sub_two_pi_I 1 Y s β
    rw [h1, zpow_neg, zpow_ofNat, one_div]
  have hz_im : z.im = -(2 * Real.pi * (s : ℝ) * β) := by
    dsimp only [z]
    simpa only [Complex.ofReal_one, Complex.ofReal_intCast] using im_div_sq_sub_two_pi_I 1 Y s β
  have hs_real : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
  have hz_ns : Complex.normSq z = Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2 := by
    rw [Complex.normSq_apply, hz_re, hz_im]
    have hY4 : Y ^ (-2 : ℤ) * Y ^ (-2 : ℤ) = Y ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hY.ne']; norm_num
    calc Y ^ (-2 : ℤ) * Y ^ (-2 : ℤ) +
          -(2 * Real.pi * (s : ℝ) * β) * -(2 * Real.pi * (s : ℝ) * β)
        = Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * (s : ℝ) ^ 2 * β ^ 2 := by rw [hY4]; ring
      _ = Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2 := by rw [hs_real]; ring
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_pow,
    ← Complex.normSq_eq_norm_sq, hz_ns]

/-- Exact Lorentzian norm of the product of four signed half-power factors for any sign vector
`s : Fin 4 → ℤ` with `s j ^ 2 = 1`. -/
theorem norm_prod_four_cpow_half_eq_lorentzian {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    ‖∏ j : Fin 4,
      ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) ^
        ((1 : ℂ) / 2)‖ =
      Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) := by
  let L : ℝ := Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)
  have hfactor4 : ∀ j : Fin 4,
      ‖((Real.pi : ℂ) /
        ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) ^
          ((1 : ℂ) / 2)‖ ^ 4 = L := fun j ↦ by
    let w : ℂ := (Real.pi : ℂ) /
      ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hre := signedLorentzian_factor_re_pos (s := s j) hY β
      change 0 < w.re at hre; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have hsq : ‖w ^ ((1 : ℂ) / 2)‖ ^ 2 = ‖w‖ := by
      rw [← norm_pow, sq, ← Complex.cpow_add _ _ hw_ne]; norm_num
    calc ‖w ^ ((1 : ℂ) / 2)‖ ^ 4 = (‖w ^ ((1 : ℂ) / 2)‖ ^ 2) ^ 2 := by ring
      _ = ‖w‖ ^ 2 := by rw [hsq]
      _ = L := norm_sq_signedLorentzian_factor (hs j) hY β
  have hpow4 : ‖∏ j : Fin 4,
      ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) ^
        ((1 : ℂ) / 2)‖ ^ 4 = L ^ 4 := by
    rw [norm_prod, ← Finset.prod_pow]; simp_rw [hfactor4]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp hpow4

/-- Norm bound `‖signedLorentzian s Y β‖ ≤ π² / (Y⁻⁴ + 4π²β²)`. -/
theorem norm_signedLorentzian_le {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    ‖signedLorentzian s Y β‖ ≤ Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) :=
  (norm_prod_four_cpow_half_eq_lorentzian hs hY β).le

/-- Pointwise inverse-square tail bound `‖signedLorentzian s Y β‖ ≤ (4β²)⁻¹` for `β ≠ 0`. -/
theorem norm_signedLorentzian_le_inv_sq {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y : ℝ} (hY : 0 < Y) {β : ℝ} (hβ : β ≠ 0) :
    ‖signedLorentzian s Y β‖ ≤ (4 * β ^ 2)⁻¹ := by
  rw [signedLorentzian, norm_prod_four_cpow_half_eq_lorentzian hs hY β]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 4 * Real.pi ^ 2 * β ^ 2 ≤ Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2 := by
    linarith [show (0 : ℝ) < Y ^ (-4 : ℤ) by positivity]
  calc Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)
      ≤ Real.pi ^ 2 / (4 * Real.pi ^ 2 * β ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    _ = (4 * β ^ 2)⁻¹ := by field_simp [hpi.ne', hβ]

/-- For any balanced sign vector `s : Fin 4 → ℤ` (signature `(2, 2)`, i.e., `s j ^ 2 = 1` and
`∑ j, s j = 0`), `signedLorentzian s Y β` equals the real Lorentzian
`π² / (Y⁻⁴ + 4π²β²)`. -/
theorem prod_four_cpow_half_eq_lorentzian_of_balanced {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    (hbal : ∑ j : Fin 4, s j = 0) {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    signedLorentzian s Y β =
      ((Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) : ℝ) : ℂ) := by
  let zPlus : ℂ := (1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (β : ℂ)
  let zMinus : ℂ := (1 : ℂ) / (Y : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (β : ℂ)
  let wPlus : ℂ := (Real.pi : ℂ) / zPlus
  let wMinus : ℂ := (Real.pi : ℂ) / zMinus
  have hwP_ne : wPlus ≠ 0 := fun h0 ↦ by
    have hre := signedLorentzian_factor_re_pos (s := 1) hY β
    rw [show ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (β : ℂ))) = wPlus by simp [wPlus, zPlus],
      h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hwM_ne : wMinus ≠ 0 := fun h0 ↦ by
    have hre := signedLorentzian_factor_re_pos (s := -1) hY β
    rw [show ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * (β : ℂ))) = wMinus by
      simp only [wMinus, zMinus, Int.cast_neg, Int.cast_one]; ring_nf, h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hsqP : wPlus ^ ((1 : ℂ) / 2) * wPlus ^ ((1 : ℂ) / 2) = wPlus := by
    rw [← Complex.cpow_add _ _ hwP_ne]; norm_num
  have hsqM : wMinus ^ ((1 : ℂ) / 2) * wMinus ^ ((1 : ℂ) / 2) = wMinus := by
    rw [← Complex.cpow_add _ _ hwM_ne]; norm_num
  have hprod_pair : wPlus * wMinus =
      ((Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) : ℝ) : ℂ) := by
    have hY4 : ((1 : ℂ) / (Y : ℂ) ^ 2) ^ 2 = ((Y ^ (-4 : ℤ) : ℝ) : ℂ) := by
      push_cast; rw [zpow_neg, zpow_ofNat, one_div]; ring
    have hz_prod : zPlus * zMinus = ((Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2 : ℝ) : ℂ) := by
      calc zPlus * zMinus = ((1 : ℂ) / (Y : ℂ) ^ 2) ^ 2 -
              4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (β : ℂ) ^ 2 := by
            simp only [zPlus, zMinus]; ring
        _ = _ := by rw [hY4, Complex.I_sq]; push_cast; ring
    calc wPlus * wMinus = (Real.pi : ℂ) ^ 2 / (zPlus * zMinus) := by
          simp only [wPlus, wMinus]; ring_nf
      _ = _ := by rw [hz_prod]; push_cast; rfl
  have hf_val : ∀ j : Fin 4,
      ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) ^
          ((1 : ℂ) / 2) = if s j = 1 then wPlus ^ ((1 : ℂ) / 2) else wMinus ^ ((1 : ℂ) / 2) :=
    fun j ↦ by
      rcases sq_eq_one_iff.mp (hs j) with hj | hj
      · simp [hj, wPlus, zPlus]
      · simp only [hj, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, wMinus, zMinus, Int.cast_neg,
          Int.cast_one]; congr 2; ring
  unfold signedLorentzian; rw [Fin.prod_univ_four]; simp_rw [hf_val]; rw [Fin.sum_univ_four] at hbal
  rcases sq_eq_one_iff.mp (hs 0) with h0 | h0 <;> rcases sq_eq_one_iff.mp (hs 1) with h1 | h1 <;>
  rcases sq_eq_one_iff.mp (hs 2) with h2 | h2 <;> rcases sq_eq_one_iff.mp (hs 3) with h3 | h3 <;>
  first | omega |
    (simp only [h0, h1, h2, h3, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide]
     calc _ = (wPlus ^ ((1 : ℂ) / 2) * wPlus ^ ((1 : ℂ) / 2)) *
              (wMinus ^ ((1 : ℂ) / 2) * wMinus ^ ((1 : ℂ) / 2)) := by ring
       _ = _ := by rw [hsqP, hsqM, hprod_pair])

private lemma lorentzian_pi_eq_rescaled {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) =
      ((Real.sqrt Real.pi * Y) ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (Real.sqrt Real.pi * Y) ^ (-4 : ℤ) = Real.pi ^ (-2 : ℤ) * Y ^ (-4 : ℤ) := by
    rw [mul_zpow, show (Real.sqrt Real.pi) ^ (-4 : ℤ) = ((Real.sqrt Real.pi ^ 2) ^ 2)⁻¹ by
      rw [zpow_neg, zpow_ofNat]; ring, Real.sq_sqrt hpi.le, ← zpow_ofNat, ← zpow_neg]
  rw [hsq, ← one_div]
  have hden1 : Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2 ≠ 0 := by positivity
  have hden2 : Real.pi ^ (-2 : ℤ) * Y ^ (-4 : ℤ) + 4 * β ^ 2 ≠ 0 := by positivity
  have hpi2 : Real.pi ^ (-2 : ℤ) * Real.pi ^ 2 = 1 := by
    rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero 2 hpi.ne')]
  field_simp [hden1, hden2]

private lemma continuous_signedLorentzian {s : Fin 4 → ℤ} {Y : ℝ} (hY : 0 < Y) :
    Continuous (signedLorentzian s Y) := by
  have hfac : ∀ j : Fin 4, Continuous (fun β : ℝ ↦
      ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) := fun j ↦ by
    have hw_cont : Continuous (fun β : ℝ ↦ (Real.pi : ℂ) /
        ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ))) :=
      Continuous.div continuous_const (by fun_prop) fun β h0 ↦ by
        have hre : ((1 : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (s j : ℂ) * (β : ℂ)).re =
            1 / Y ^ 2 := by simpa using re_div_sq_sub_two_pi_I 1 Y (s j : ℝ) β
        rw [h0, Complex.zero_re] at hre
        exact (by positivity : (0 : ℝ) < 1 / Y ^ 2).ne hre
    rw [continuous_iff_continuousAt]
    exact fun β ↦ hw_cont.continuousAt.cpow continuousAt_const
      (Or.inl (signedLorentzian_factor_re_pos (s := s j) hY β))
  have hfn : signedLorentzian s Y = fun β : ℝ ↦
      (((fun β : ℝ ↦ ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (s 0 : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) β *
        (fun β : ℝ ↦ ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (s 1 : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) β) *
       ((fun β : ℝ ↦ ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (s 2 : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) β *
        (fun β : ℝ ↦ ((Real.pi : ℂ) / ((1 : ℂ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (s 3 : ℂ) * (β : ℂ))) ^ ((1 : ℂ) / 2)) β)) := by
    ext β; unfold signedLorentzian; rw [Fin.prod_univ_four]; ring
  rw [hfn]
  exact ((hfac 0).mul (hfac 1)).mul ((hfac 2).mul (hfac 3))

/-- Integrability of `signedLorentzian s Y` on `ℝ` for any sign vector `s` with `s j ^ 2 = 1`
and `Y > 0`. -/
theorem integrable_signedLorentzian {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y : ℝ} (hY : 0 < Y) :
    Integrable (signedLorentzian s Y) volume := by
  let Y' : ℝ := Real.sqrt Real.pi * Y
  have hY' : 0 < Y' := by positivity
  have hdom : Integrable (fun β : ℝ ↦ (Y' ^ (-4 : ℤ))⁻¹ * (1 + (2 * Y' ^ 2 * β) ^ 2)⁻¹) volume := by
    have h1 : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    exact (h1.comp_mul_left' (show 2 * Y' ^ 2 ≠ 0 by positivity)).const_mul (Y' ^ (-4 : ℤ))⁻¹
  refine hdom.mono' (continuous_signedLorentzian hY).aestronglyMeasurable
    (Filter.Eventually.of_forall fun β ↦ ?_)
  rw [signedLorentzian, norm_prod_four_cpow_half_eq_lorentzian hs hY β,
    lorentzian_pi_eq_rescaled hY β]
  have hEq : (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ =
      (Y' ^ (-4 : ℤ))⁻¹ * (1 + (2 * Y' ^ 2 * β) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat, inv_inv]
    have hY'ne : Y' ≠ 0 := hY'.ne'
    have hd1 : (Y' ^ 4)⁻¹ + 4 * β ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + (2 * Y' ^ 2 * β) ^ 2 ≠ 0 := by positivity
    field_simp [hY'ne, hd1, hd2]
    ring
  exact hEq.le

/-- Integrability of `β ↦ signedLorentzian s Y β * exp(-2π i m β)` on `ℝ`. -/
theorem integrable_signedLorentzian_cexp {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y : ℝ} (hY : 0 < Y) (m : ℝ) :
    Integrable (fun β : ℝ ↦
      signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)))
      volume := by
  refine (integrable_signedLorentzian hs hY).mono
    (((continuous_signedLorentzian hY).mul (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun β ↦ le_of_eq ?_)
  rw [norm_mul, Complex.norm_exp, show (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)).re = 0 by
    simp [Complex.mul_re, Complex.mul_im], Real.exp_zero, mul_one]

/-- Exact evaluation of `signedSingularIntegral s Y m` in balanced signature `(2, 2)`
(`∑ j, s j = 0`):
$$I_s(Y; m) = \frac{\pi^2}{2} Y^2 \exp\!\left(-\frac{|m|}{Y^2}\right).$$ -/
theorem signedSingularIntegral_eq_of_balanced {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    (hbal : ∑ j : Fin 4, s j = 0) {Y : ℝ} (hY : 0 < Y) (m : ℝ) :
    signedSingularIntegral s Y m =
      ((Real.pi ^ 2 / 2 * Y ^ 2 * Real.exp (-|m| / Y ^ 2) : ℝ) : ℂ) := by
  let Y' : ℝ := Real.sqrt Real.pi * Y
  have hY' : 0 < Y' := by positivity
  have hfn : (fun β : ℝ ↦
      signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))) =
      fun β : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) /
          (((Y' ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ)) := by
    ext β
    rw [prod_four_cpow_half_eq_lorentzian_of_balanced hs hbal hY β,
      lorentzian_pi_eq_rescaled hY β, Complex.ofReal_inv, inv_eq_one_div]
    ring
  unfold signedSingularIntegral
  rw [hfn, integral_lorentzian_cexp hY' m]
  congr 1
  have hY'2 : Y' ^ 2 = Real.pi * Y ^ 2 := by
    simp only [Y', mul_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hY'2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hYne : Y ≠ 0 := hY.ne'
  have harg : -Real.pi * |m| / (Real.pi * Y ^ 2) = -|m| / Y ^ 2 := by field_simp [hpi, hYne]
  rw [harg]
  ring

/-- Outer tail integral bound for `‖signedLorentzian s Y β‖` on `[A, B]` (`0 < A ≤ B`):
$\int_A^B \|L_s(Y; \beta)\|\,d\beta \le 1 / (4 A)$. -/
theorem signedLorentzian_outer_int_le {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y A B : ℝ} (hY : 0 < Y) (hA : 0 < A) (hAB : A ≤ B) :
    (∫ β in A..B, ‖signedLorentzian s Y β‖) ≤ 1 / (4 * A) := by
  let Y' : ℝ := Real.sqrt Real.pi * Y
  have hY' : 0 < Y' := by positivity
  have hfn : (fun β : ℝ ↦ ‖signedLorentzian s Y β‖) =
      fun β : ℝ ↦ (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ := by
    ext β
    rw [signedLorentzian, norm_prod_four_cpow_half_eq_lorentzian hs hY β,
      lorentzian_pi_eq_rescaled hY β]
  rw [hfn]
  exact lorentzian_outer_int_le hY' hA hAB

/-- Left outer tail integral bound for `‖signedLorentzian s Y β‖` on `[-B, -A]` (`0 < A ≤ B`):
$\int_{-B}^{-A} \|L_s(Y; \beta)\|\,d\beta \le 1 / (4 A)$. -/
theorem signedLorentzian_outer_int_neg_le {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y A B : ℝ} (hY : 0 < Y) (hA : 0 < A) (hAB : A ≤ B) :
    (∫ β in (-B)..(-A), ‖signedLorentzian s Y β‖) ≤ 1 / (4 * A) := by
  have hneg : (∫ β in (-B)..(-A), ‖signedLorentzian s Y β‖) =
      ∫ β in A..B, ‖signedLorentzian s Y (-β)‖ := by
    simpa [neg_neg] using
      (intervalIntegral.integral_comp_neg (f := fun β ↦ ‖signedLorentzian s Y β‖) (a := A)
        (b := B)).symm
  have heven :
      (fun β : ℝ ↦ ‖signedLorentzian s Y (-β)‖) = fun β : ℝ ↦ ‖signedLorentzian s Y β‖ := by
    ext β
    simp only [signedLorentzian, norm_prod_four_cpow_half_eq_lorentzian hs hY]
    ring_nf
  rw [hneg, heven]
  exact signedLorentzian_outer_int_le hs hY hA hAB

/-- Asymmetric core truncation error bound for `signedLorentzian`:
for any sign vector `s` with `s j ^ 2 = 1`, `Y > 0`, `δ₁, δ₂ > 0`, and `m : ℝ`,
$$\left\|\int_{-\delta_1}^{\delta_2} L_s(Y; \beta) e^{-2\pi i m \beta}\,d\beta - I_s(Y; m)\right\|
  \le \frac{1}{4\delta_1} + \frac{1}{4\delta_2}.$$ -/
theorem signedLorentzian_main_err_le {s : Fin 4 → ℤ} (hs : ∀ j, s j ^ 2 = 1)
    {Y δ₁ δ₂ : ℝ} (hY : 0 < Y) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (m : ℝ) :
    ‖(∫ β in (-δ₁)..δ₂,
        signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))) -
      signedSingularIntegral s Y m‖ ≤
      1 / (4 * δ₁) + 1 / (4 * δ₂) := by
  let f : ℝ → ℂ := fun β ↦
    signedLorentzian s Y β * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))
  let Y' : ℝ := Real.sqrt Real.pi * Y
  have hY' : 0 < Y' := by positivity
  have hf_int : Integrable f volume := integrable_signedLorentzian_cexp hs hY m
  have hf_norm : ∀ β : ℝ, ‖f β‖ = (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ := fun β ↦ by
    simp only [f, norm_mul, Complex.norm_exp]
    have hre : (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, mul_one, signedLorentzian,
      norm_prod_four_cpow_half_eq_lorentzian hs hY β, lorentzian_pi_eq_rescaled hY β]
  have hIoc : (∫ β in (-δ₁)..δ₂, f β) = ∫ β in Set.Ioc (-δ₁) δ₂, f β :=
    intervalIntegral.integral_of_le (by linarith)
  have hdiff : (∫ β in Set.Ioc (-δ₁) δ₂, f β) - signedSingularIntegral s Y m =
      -(∫ β in (Set.Ioc (-δ₁) δ₂)ᶜ, f β) := by
    have hadd : (∫ β in Set.Ioc (-δ₁) δ₂, f β) + (∫ β in (Set.Ioc (-δ₁) δ₂)ᶜ, f β) =
        signedSingularIntegral s Y m :=
      integral_add_compl (s := Set.Ioc (-δ₁) δ₂) measurableSet_Ioc hf_int
    rw [← hadd]
    ring
  rw [hIoc, hdiff, norm_neg]
  have hcompl_eq : (Set.Ioc (-δ₁) δ₂)ᶜ = Set.Iic (-δ₁) ∪ Set.Ioi δ₂ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro hx
      by_cases h1 : x ≤ -δ₁
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge fun h2 ↦ hx ⟨lt_of_not_ge h1, h2⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic (-δ₁)) (Set.Ioi δ₂) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2]
  have hlor_int : Integrable (fun β : ℝ ↦ (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) volume :=
    (integrable_signedLorentzian hs hY).norm.congr (Filter.Eventually.of_forall fun β ↦ by
      dsimp only [signedLorentzian]
      rw [norm_prod_four_cpow_half_eq_lorentzian hs hY β, lorentzian_pi_eq_rescaled hY β])
  have hbound : ‖∫ β in (Set.Ioc (-δ₁) δ₂)ᶜ, f β‖ ≤
      ∫ β in (Set.Ioc (-δ₁) δ₂)ᶜ, (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ := by
    calc ‖∫ β in (Set.Ioc (-δ₁) δ₂)ᶜ, f β‖
        ≤ ∫ β in (Set.Ioc (-δ₁) δ₂)ᶜ, ‖f β‖ := norm_integral_le_integral_norm _
      _ = ∫ β in (Set.Ioc (-δ₁) δ₂)ᶜ, (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ :=
          setIntegral_congr_fun measurableSet_Ioc.compl (fun β _ ↦ hf_norm β)
  have hsplit : (∫ β in (Set.Ioc (-δ₁) δ₂)ᶜ, (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) =
      (∫ β in Set.Iic (-δ₁), (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) +
        (∫ β in Set.Ioi δ₂, (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) := by
    rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ioi
      hlor_int.integrableOn hlor_int.integrableOn]
  have hIoi_bound : ∀ {δ : ℝ}, 0 < δ →
      (∫ β in Set.Ioi δ, (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) ≤ 1 / (4 * δ) := fun {δ} hδ ↦ by
    have hcomp : IntegrableOn (fun β : ℝ ↦ (4 * β ^ 2)⁻¹) (Set.Ioi δ) volume := by
      refine IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hδ).const_mul (4 : ℝ)⁻¹)
        (fun β hβ ↦ ?_) measurableSet_Ioi
      rw [mul_inv, ← Real.rpow_natCast β 2, ← Real.rpow_neg (lt_trans hδ hβ).le]; norm_num
    have hmono : (∫ β in Set.Ioi δ, (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) ≤
        ∫ β in Set.Ioi δ, (4 * β ^ 2)⁻¹ := by
      refine setIntegral_mono_on hlor_int.integrableOn hcomp measurableSet_Ioi fun β hβ ↦ ?_
      exact inv_anti₀ (mul_pos (by norm_num) (sq_pos_of_pos (lt_trans hδ hβ)))
        (by linarith [zpow_pos hY' (-4)])
    have heval : (∫ β in Set.Ioi δ, (4 * β ^ 2)⁻¹) = 1 / (4 * δ) := by
      have h1 : (fun β : ℝ ↦ (4 * β ^ 2)⁻¹) = fun β : ℝ ↦ (4 : ℝ)⁻¹ * β ^ (-2 : ℝ) := by
        ext β; by_cases h0 : β = 0
        · subst h0; simp [Real.zero_rpow (show (-2 : ℝ) ≠ 0 by norm_num)]
        · rw [mul_inv, show (β ^ 2)⁻¹ = β ^ (-2 : ℝ) by
            rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
              zpow_ofNat]]
      rw [h1, integral_const_mul, integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hδ,
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    exact hmono.trans heval.le
  have hleft : (∫ β in Set.Iic (-δ₁), (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) =
      ∫ β in Set.Ioi δ₁, (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ :=
    (integral_comp_neg_Ioi (f := fun β : ℝ ↦ (Y' ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) δ₁).symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun β _ ↦ by ring_nf)
  linarith [hbound, hsplit, hleft, hIoi_bound hδ₁, hIoi_bound hδ₂]

private lemma re_neg_pi_sq_div {q : ℕ} (hq : 0 < q) {b : ℤ} (hb : b ≠ 0) {Y : ℝ} (hY : 0 < Y)
    (h : ℤ) (β : ℝ) :
    (-((Real.pi * (h : ℂ)) ^ 2) /
      ((q : ℂ) ^ 2 * (((b.natAbs : ℝ) : ℂ) / (Y : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)))).re =
      -(Real.pi ^ 2 * (h : ℝ) ^ 2 * Y ^ (-2 : ℤ)) /
        ((q : ℝ) ^ 2 * (b.natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let z : ℂ := ((b.natAbs : ℝ) : ℂ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b : ℂ) * (β : ℂ)
  rw [show -((Real.pi * (h : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * z) =
      ((-(Real.pi ^ 2 * (h : ℝ) ^ 2 / (q : ℝ) ^ 2) : ℝ) : ℂ) * z⁻¹ by
    push_cast; simp only [div_eq_mul_inv, mul_inv]; ring, Complex.re_ofReal_mul, Complex.inv_re]
  have hzre : z.re = (b.natAbs : ℝ) * Y ^ (-2 : ℤ) := by
    have h1 : z.re = (b.natAbs : ℝ) / Y ^ 2 := by
      dsimp only [z]; simpa only [Complex.ofReal_intCast] using
        re_div_sq_sub_two_pi_I (b.natAbs : ℝ) Y b β
    rw [h1, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hzim : z.im = -(2 * Real.pi * (b : ℝ) * β) := by
    dsimp only [z]; simpa only [Complex.ofReal_intCast] using
      im_div_sq_sub_two_pi_I (b.natAbs : ℝ) Y b β
  have hb_sq : (b : ℝ) ^ 2 = (b.natAbs : ℝ) ^ 2 := by simp
  have hY4 : Y ^ (-2 : ℤ) * Y ^ (-2 : ℤ) = Y ^ (-4 : ℤ) := by rw [← zpow_add₀ hY.ne']; norm_num
  have hns : Complex.normSq z =
      (b.natAbs : ℝ) ^ 2 * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) := by
    rw [Complex.normSq_apply, hzre, hzim]
    calc ((b.natAbs : ℝ) * Y ^ (-2 : ℤ)) * ((b.natAbs : ℝ) * Y ^ (-2 : ℤ)) +
          -(2 * Real.pi * (b : ℝ) * β) * -(2 * Real.pi * (b : ℝ) * β)
        = (b.natAbs : ℝ) ^ 2 * (Y ^ (-2 : ℤ) * Y ^ (-2 : ℤ)) +
            4 * Real.pi ^ 2 * (b : ℝ) ^ 2 * β ^ 2 := by ring
      _ = _ := by rw [hY4, hb_sq]; ring
  have hb_ne : (b.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hb
  rw [hzre, hns]; field_simp [hb_ne, hq_pos.ne']

private lemma lorentzian_half_re_ge {Y β : ℝ} (hY : 1 ≤ Y) {q : ℕ} (hq1 : 1 ≤ q)
    (hqQ : q ≤ Nat.floor Y) {b : ℤ} (hb : b ≠ 0) (h : ℤ)
    (hβ : |β| ≤ 1 / ((q : ℝ) * ((Nat.floor Y : ℝ) + 1))) :
    (h : ℝ) ^ 2 / (9 * (b.natAbs : ℝ)) ≤
      (Real.pi ^ 2 / 2) * (h : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
        ((q : ℝ) ^ 2 * (b.natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)) := by
  have hY_pos : 0 < Y := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hb_pos : (0 : ℝ) < (b.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hb
  have hqY : (q : ℝ) ≤ Y :=
    (by exact_mod_cast hqQ : (q : ℝ) ≤ (Nat.floor Y : ℝ)).trans (Nat.floor_le hY_pos.le)
  have hβ_abs : |β| ≤ 1 / ((q : ℝ) * Y) := hβ.trans
    (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one Y).le hq_pos.le))
  have hβ_sq : β ^ 2 ≤ 1 / ((q : ℝ) ^ 2 * Y ^ 2) := by
    simpa [sq_abs, one_div, mul_pow] using pow_le_pow_left₀ (abs_nonneg β) hβ_abs 2
  have hY4 : Y ^ (-4 : ℤ) ≤ 1 / ((q : ℝ) ^ 2 * Y ^ 2) := by
    rw [zpow_neg, zpow_ofNat, one_div]; refine inv_anti₀ (by positivity) ?_
    calc (q : ℝ) ^ 2 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_pos.le hqY 2) (sq_nonneg Y)
      _ = Y ^ 4 := by ring
  have hden_le : Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2 ≤
      (1 + 4 * Real.pi ^ 2) / ((q : ℝ) ^ 2 * Y ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hβ_sq (by positivity : 0 ≤ 4 * Real.pi ^ 2),
      show 1 / ((q : ℝ) ^ 2 * Y ^ 2) + 4 * Real.pi ^ 2 * (1 / ((q : ℝ) ^ 2 * Y ^ 2)) =
        (1 + 4 * Real.pi ^ 2) / ((q : ℝ) ^ 2 * Y ^ 2) by ring]
  have hmul_den :
      (q : ℝ) ^ 2 * (b.natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2) ≤
        (1 + 4 * Real.pi ^ 2) * (b.natAbs : ℝ) / Y ^ 2 :=
    (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans_eq
      (by field_simp [hq_pos.ne', hY_pos.ne'])
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show (Real.pi ^ 2 / 2) * (h : ℝ) ^ 2 * Y ^ (-2 : ℤ) * (9 * (b.natAbs : ℝ)) =
      ((9 * Real.pi ^ 2) / 2) * ((h : ℝ) ^ 2 * ((b.natAbs : ℝ) / Y ^ 2)) by
      rw [zpow_neg, zpow_ofNat]; field_simp [hY_pos.ne']]
  have hstep := mul_le_mul_of_nonneg_left hmul_den (sq_nonneg (h : ℝ))
  have hpi2 : 1 + 4 * Real.pi ^ 2 ≤ (9 * Real.pi ^ 2) / 2 := by nlinarith [Real.pi_gt_three]
  calc (h : ℝ) ^ 2 * ((q : ℝ) ^ 2 * (b.natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))
      ≤ (1 + 4 * Real.pi ^ 2) * ((h : ℝ) ^ 2 * ((b.natAbs : ℝ) / Y ^ 2)) := by
        linarith [show (h : ℝ) ^ 2 * ((1 + 4 * Real.pi ^ 2) * (b.natAbs : ℝ) / Y ^ 2) =
          (1 + 4 * Real.pi ^ 2) * ((h : ℝ) ^ 2 * ((b.natAbs : ℝ) / Y ^ 2)) by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hpi2 (by positivity)

private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- General nonzero-frequency exponential-Lorentzian integral bound on any sub-interval
`[c, d] ⊆ [-1/(q(Q+1)), 1/(q(Q+1))]` with `Q = ⌊Y⌋`, `Y ≥ 1`, `1 ≤ q ≤ Q`, `a_k ≠ 0`, and
`h ≠ 0`. -/
theorem lorentzian_nonzero_h_int_le_gen
    {Y : ℝ} (hY : 1 ≤ Y) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Nat.floor Y)
    {a : Fin 4 → ℤ} (ha : ∀ k, a k ≠ 0) {h : Fin 4 → ℤ} (hh : h ≠ 0)
    {c d : ℝ} (hcd : c ≤ d)
    (hc : -(1 / ((q : ℝ) * ((Nat.floor Y : ℝ) + 1))) ≤ c)
    (hd : d ≤ 1 / ((q : ℝ) * ((Nat.floor Y : ℝ) + 1))) :
    (∫ β in c..d,
      ‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ *
        ∏ k : Fin 4,
          ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) /
            ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) / (Y : ℂ) ^ 2 -
              2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖) ≤
      2 * (d - c) * (q : ℝ) ^ 2 * (∏ k : Fin 4, ((a k).natAbs : ℝ)) * Y ^ 2 *
        ∏ k : Fin 4, Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ))) := by
  have hY_pos : 0 < Y := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hs : ∀ k : Fin 4, intSign (a k) ^ 2 = 1 := fun k ↦ intSign_sq (a k)
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, h j ≠ 0 := by
    by_contra hall; push Not at hall; exact hh (funext hall)
  have hpoint : ∀ β ∈ Set.Icc c d,
      ‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ *
        ∏ k : Fin 4,
          ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) /
            ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) / (Y : ℂ) ^ 2 -
              2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖ ≤
      2 * (q : ℝ) ^ 2 * (∏ k : Fin 4, ((a k).natAbs : ℝ)) * Y ^ 2 *
        ∏ k : Fin 4, Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ))) := fun β hβ ↦ by
    have hβ_abs : |β| ≤ 1 / ((q : ℝ) * ((Nat.floor Y : ℝ) + 1)) :=
      abs_le.mpr ⟨hc.trans hβ.1, hβ.2.trans hd⟩
    have hden_pos : 0 < Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2 := by positivity
    have hnorm_split : ∀ k : Fin 4,
        ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) /
          ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖ ≤
        Real.exp (-((Real.pi ^ 2 / 2) * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a k).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)))) *
          Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ))) := fun k ↦ by
      rw [Complex.norm_exp, show (↑((a k).natAbs : ℝ) : ℂ) = (((a k).natAbs : ℝ) : ℂ) from rfl,
        re_neg_pi_sq_div hq1 (ha k) hY_pos (h k) β, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hk := lorentzian_half_re_ge hY hq1 hqQ (ha k) (h k) hβ_abs
      linarith [show -(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ)) =
          -((h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ))) from neg_div _ _,
        show -(Real.pi ^ 2 * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ)) /
            ((q : ℝ) ^ 2 * ((a k).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)) =
          -((Real.pi ^ 2 / 2) * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a k).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))) +
          -((Real.pi ^ 2 / 2) * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a k).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))) by
        ring]
    have hprod_le :
        (∏ k : Fin 4,
          ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) /
            ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) / (Y : ℂ) ^ 2 -
              2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖) ≤
        Real.exp (-((Real.pi ^ 2 / 2) * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)))) *
          ∏ k : Fin 4, Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ))) := by
      have h1 :
          (∏ k : Fin 4,
            ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) /
              ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) / (Y : ℂ) ^ 2 -
                2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖) ≤
          (∏ k : Fin 4, Real.exp (-((Real.pi ^ 2 / 2) * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a k).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))))) *
          (∏ k : Fin 4, Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ)))) := by
        rw [← Finset.prod_mul_distrib]
        exact real_prod_le_prod (fun k _ ↦ norm_nonneg _) (fun k _ ↦ hnorm_split k)
      have h2 : (∏ k : Fin 4, Real.exp (-((Real.pi ^ 2 / 2) * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a k).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))))) ≤
          Real.exp (-((Real.pi ^ 2 / 2) * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)))) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
        have hle1 : (∏ k ∈ Finset.univ.erase j,
            Real.exp (-((Real.pi ^ 2 / 2) * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
              ((q : ℝ) ^ 2 * ((a k).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))))) ≤
            ∏ _k ∈ Finset.univ.erase j, (1 : ℝ) := by
          refine real_prod_le_prod (fun k _ ↦ (Real.exp_pos _).le) fun k _ ↦
            Real.exp_le_one_iff.mpr ?_
          have hak_pos : (0 : ℝ) < ((a k).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha k)
          linarith [show 0 ≤ (Real.pi ^ 2 / 2) * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            ((q : ℝ) ^ 2 * ((a k).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)) by
            positivity]
        simpa using hle1
      exact h1.trans (mul_le_mul_of_nonneg_right h2
        (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le))
    have hkill : ‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ *
        Real.exp (-((Real.pi ^ 2 / 2) * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
          ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)))) ≤
        2 * (q : ℝ) ^ 2 * (∏ k : Fin 4, ((a k).natAbs : ℝ)) * Y ^ 2 := by
      have haj_pos : (0 : ℝ) < ((a j).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha j)
      have hhj_ge : (1 : ℝ) ≤ (h j : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ |(h j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
        nlinarith [sq_abs (h j : ℝ)]
      set t : ℝ := (Real.pi ^ 2 / 2) * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
          ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))
      have hexp_le : Real.exp (-t) ≤ t⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp t])
      have haj_le_prod : ((a j).natAbs : ℝ) ≤ ∏ k : Fin 4, ((a k).natAbs : ℝ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        refine le_mul_of_one_le_right haj_pos.le ?_
        simpa using real_prod_le_prod (s := Finset.univ.erase j) (f := fun _ ↦ (1 : ℝ))
          (fun _ _ ↦ zero_le_one) fun k _ ↦ Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (ha k))
      rw [signedLorentzian, norm_prod_four_cpow_half_eq_lorentzian hs hY_pos β]
      have h1 := mul_le_mul_of_nonneg_left hexp_le
        (by positivity : 0 ≤ Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))
      have h2 : (Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)) * t⁻¹ =
          2 * ((h j : ℝ) ^ 2)⁻¹ * (q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * Y ^ 2 := by
        simp only [t, zpow_neg, zpow_ofNat]
        field_simp [hden_pos.ne', hY_pos.ne', hq_pos.ne', haj_pos.ne', Real.pi_ne_zero]
      have hhj_inv : ((h j : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hhj_ge
      calc (Real.pi ^ 2 / (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)) * Real.exp (-t)
          ≤ 2 * ((h j : ℝ) ^ 2)⁻¹ * (q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * Y ^ 2 := by linarith [h1, h2]
        _ ≤ 2 * 1 * (q : ℝ) ^ 2 * (∏ k : Fin 4, ((a k).natAbs : ℝ)) * Y ^ 2 := by gcongr
        _ = _ := by ring
    calc ‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ *
          ∏ k : Fin 4,
            ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) /
              ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) / (Y : ℂ) ^ 2 -
                2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖
        ≤ ‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ *
            (Real.exp (-((Real.pi ^ 2 / 2) * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
              ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2)))) *
            ∏ k : Fin 4, Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ)))) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ = (‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ *
            Real.exp (-((Real.pi ^ 2 / 2) * (h j : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
              ((q : ℝ) ^ 2 * ((a j).natAbs : ℝ) * (Y ^ (-4 : ℤ) + 4 * Real.pi ^ 2 * β ^ 2))))) *
          ∏ k : Fin 4, Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkill (Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)
  have hcont_k : ∀ k : Fin 4, Continuous (fun β : ℝ ↦
      ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) /
        ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖) := fun k ↦
    Continuous.norm (Continuous.cexp (Continuous.div continuous_const (by fun_prop) fun β h0 ↦
      mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (fun h0' ↦ by
        have hre' : ((((a k).natAbs : ℝ) : ℂ) / (Y : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ)).re = ((a k).natAbs : ℝ) / Y ^ 2 :=
          re_div_sq_sub_two_pi_I ((a k).natAbs : ℝ) Y (a k : ℝ) β
        rw [h0', Complex.zero_re] at hre'
        have hak_pos : (0 : ℝ) < ((a k).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha k)
        exact (by positivity : (0 : ℝ) < ((a k).natAbs : ℝ) / Y ^ 2).ne hre') h0))
  have hint_lhs : IntervalIntegrable (fun β : ℝ ↦ ‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ *
      ∏ k : Fin 4, ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) /
        ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) / (Y : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖) volume c d := by
    have hprod_eq : (fun β : ℝ ↦ ‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ * ∏ k : Fin 4,
        ‖Complex.exp (-((Real.pi * (h k : ℂ)) ^ 2) / ((q : ℂ) ^ 2 * (↑((a k).natAbs : ℝ) /
          (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (a k : ℂ) * (β : ℂ))))‖) =
        fun β : ℝ ↦ ‖signedLorentzian (fun k ↦ intSign (a k)) Y β‖ *
          ((_root_.id (fun β ↦ ‖Complex.exp (-((Real.pi * (h 0 : ℂ)) ^ 2) / ((q : ℂ) ^ 2 *
            (↑((a 0).natAbs : ℝ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (a 0 : ℂ) *
              (β : ℂ))))‖) β * _root_.id (fun β ↦ ‖Complex.exp (-((Real.pi * (h 1 : ℂ)) ^ 2) /
            ((q : ℂ) ^ 2 * (↑((a 1).natAbs : ℝ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I *
              (a 1 : ℂ) * (β : ℂ))))‖) β) *
          (_root_.id (fun β ↦ ‖Complex.exp (-((Real.pi * (h 2 : ℂ)) ^ 2) / ((q : ℂ) ^ 2 *
            (↑((a 2).natAbs : ℝ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (a 2 : ℂ) *
              (β : ℂ))))‖) β * _root_.id (fun β ↦ ‖Complex.exp (-((Real.pi * (h 3 : ℂ)) ^ 2) /
            ((q : ℂ) ^ 2 * (↑((a 3).natAbs : ℝ) / (Y : ℂ) ^ 2 - 2 * Real.pi * Complex.I *
              (a 3 : ℂ) * (β : ℂ))))‖) β)) := by
      ext β; rw [Fin.prod_univ_four]; simp only [id_eq]; ring
    rw [hprod_eq]
    exact ((continuous_signedLorentzian hY_pos).norm.mul
      (((hcont_k 0).mul (hcont_k 1)).mul ((hcont_k 2).mul (hcont_k 3)))).intervalIntegrable c d
  exact (intervalIntegral.integral_mono_on hcd hint_lhs intervalIntegrable_const hpoint).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)

/-- Square-root Gaussian sum bound $\sum_{n \in \mathbb{Z}} \exp(-n^2 / c) \le 1 + 7\sqrt{c}$
valid for all $c > 0$. -/
theorem tsum_exp_neg_sq_div_sqrt_le {c : ℝ} (hc : 0 < c) :
    (∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / c)) ≤ 1 + 7 * Real.sqrt c := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hc4 : c < 4
  · have h1 := tsum_exp_neg_sq_div_le hc
    have hsqrt_lt : Real.sqrt c < 2 := (Real.sqrt_lt_sqrt hc.le hc4).trans_eq hsqrt4
    nlinarith [Real.sqrt_nonneg c, (Real.mul_self_sqrt hc.le).symm]
  · push Not at hc4
    have hsc2 : 2 ≤ Real.sqrt c := hsqrt4.symm.trans_le (Real.sqrt_le_sqrt hc4)
    have hsum_int : Summable (fun n : ℤ ↦ Real.exp (-(n : ℝ) ^ 2 / c)) :=
      (summable_exp_neg_mul_int_sq (inv_pos.mpr hc)).congr fun n ↦ by ring_nf
    have hsum_nat : Summable (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ 2) / c)) :=
      (hsum_int.comp_injective Int.ofNat_injective).congr fun n ↦ by simp
    have hsum_pos : Summable (fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 / c)) :=
      ((summable_nat_add_iff 1).mpr hsum_nat).congr fun n ↦ by simp [Nat.cast_add]
    have hsplit : (∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / c)) =
        1 + 2 * ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 / c) := by
      rw [tsum_of_nat_of_neg_add_one hsum_nat (hsum_pos.congr fun n ↦ by push_cast; ring_nf)]
      have hnat0 : (∑' n : ℕ, Real.exp (-((n : ℤ) : ℝ) ^ 2 / c)) =
          1 + ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 / c) := by
        simpa [Int.cast_natCast] using hsum_nat.tsum_eq_zero_add
      have hneg : (∑' n : ℕ, Real.exp (-((-(↑n + 1 : ℤ) : ℤ) : ℝ) ^ 2 / c)) =
          ∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 / c) :=
        tsum_congr fun n ↦ by push_cast; ring_nf
      rw [hnat0, hneg]; ring
    let K : ℕ := Nat.floor (Real.sqrt c)
    have hhead : (∑ n ∈ Finset.range K, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 / c)) ≤ Real.sqrt c :=
      (Finset.sum_le_sum fun _ _ ↦ Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hc.le)).trans
        (by simpa using Nat.floor_le (Real.sqrt_nonneg c))
    let q : ℝ := Real.exp (-(2 / Real.sqrt c))
    have hq_lt1 : q < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos zero_lt_two (by linarith)))
    have htail_le : (∑' k : ℕ, Real.exp (-((k + K + 1 : ℕ) : ℝ) ^ 2 / c)) ≤ Real.sqrt c := by
      have hterm : ∀ k : ℕ, Real.exp (-((k + K + 1 : ℕ) : ℝ) ^ 2 / c) ≤ q ^ k := fun k ↦ by
        rw [show q ^ k = Real.exp (-((k : ℝ) * (2 / Real.sqrt c))) by
          simp only [q, ← exp_natCast_mul]; congr 1; ring]
        refine Real.exp_le_exp.mpr ?_
        have hK1 : Real.sqrt c < (K : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt c)
        have h1 : 2 * (k : ℝ) * Real.sqrt c ≤ ((k + K + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith [sq_nonneg ((k : ℝ) - ((K : ℝ) + 1))]
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hc]
        have hsc_ne : Real.sqrt c ≠ 0 := by linarith
        calc (k : ℝ) * (2 / Real.sqrt c) * c
            = 2 * (k : ℝ) * (Real.sqrt c * Real.sqrt c / Real.sqrt c) := by
              rw [Real.mul_self_sqrt hc.le]; ring
          _ = 2 * (k : ℝ) * Real.sqrt c := by rw [mul_div_cancel_right₀ _ hsc_ne]
          _ ≤ ((k + K + 1 : ℕ) : ℝ) ^ 2 := h1
      have hts := ((summable_nat_add_iff K).mpr hsum_pos).tsum_le_tsum hterm
        (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt1)
      rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hq_lt1] at hts
      have h2sc : 0 < 2 / Real.sqrt c := div_pos zero_lt_two (by linarith)
      have hq_le : q ≤ (1 + 2 / Real.sqrt c)⁻¹ := by
        simp only [q, Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 / Real.sqrt c)])
      have hden : (2 / Real.sqrt c) / (1 + 2 / Real.sqrt c) ≤ 1 - q := by
        linarith [show 1 - (1 + 2 / Real.sqrt c)⁻¹ = (2 / Real.sqrt c) / (1 + 2 / Real.sqrt c) by
          field_simp [(by linarith : 1 + 2 / Real.sqrt c ≠ 0)]; ring]
      have hinv1 := inv_anti₀ (div_pos h2sc (by linarith)) hden
      have hsimp : ((2 / Real.sqrt c) / (1 + 2 / Real.sqrt c))⁻¹ = Real.sqrt c / 2 + 1 := by
        field_simp [(by linarith : Real.sqrt c ≠ 0)]
      linarith
    have hpos_sum : (∑' n : ℕ, Real.exp (-((n + 1 : ℕ) : ℝ) ^ 2 / c)) ≤ 2 * Real.sqrt c := by
      rw [← hsum_pos.sum_add_tsum_nat_add K]
      have htail'' : (∑' i : ℕ, Real.exp (-(((i + K : ℕ) + 1 : ℕ) : ℝ) ^ 2 / c)) ≤ Real.sqrt c := by
        simpa [Nat.add_assoc] using htail_le
      linarith [hhead, htail'']
    linarith

/-- Fourfold Gaussian sum bound for `∏ k, exp(-h_k^2 / (9 |a_k|))` over `h : Fin 4 → ℤ`. -/
theorem tsum_prod_four_exp_neg_sq_div_le {a : Fin 4 → ℤ} (ha : ∀ k, a k ≠ 0) :
    Summable (fun h : Fin 4 → ℤ ↦
      ∏ k : Fin 4, Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ)))) ∧
    (∑' h : Fin 4 → ℤ, ∏ k : Fin 4, Real.exp (-(h k : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ)))) ≤
      22 ^ 4 * ∏ k : Fin 4, Real.sqrt ((a k).natAbs : ℝ) := by
  have h1d : ∀ k : Fin 4,
      Summable (fun n : ℤ ↦ Real.exp (-(n : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ)))) := fun k ↦ by
    have hak_pos : (0 : ℝ) < ((a k).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha k)
    exact (summable_exp_neg_mul_int_sq
      (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 9) hak_pos))).congr
      fun n ↦ by simp only [div_eq_mul_inv, neg_mul, mul_inv]; ring_nf
  have hhs := hasSum_fin4_prod_real (fun _ _ ↦ (Real.exp_pos _).le) fun k ↦ (h1d k).hasSum
  refine ⟨hhs.summable, ?_⟩; rw [hhs.tsum_eq]
  have h1d_le : ∀ k : Fin 4,
      (∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ)))) ≤
        22 * Real.sqrt ((a k).natAbs : ℝ) := fun k ↦ by
    have hak_pos : (0 : ℝ) < ((a k).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (ha k)
    have hsqrt1 : 1 ≤ Real.sqrt ((a k).natAbs : ℝ) :=
      (by norm_num : (1 : ℝ) = Real.sqrt 1).trans_le
        (Real.sqrt_le_sqrt (by
          exact_mod_cast (by have := Int.natAbs_pos.mpr (ha k); omega : (1 : ℕ) ≤ (a k).natAbs)))
    have hbound := tsum_exp_neg_sq_div_sqrt_le (mul_pos (by norm_num : (0 : ℝ) < 9) hak_pos)
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), hsqrt9] at hbound; linarith
  calc ∏ k : Fin 4, ∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / (9 * ((a k).natAbs : ℝ)))
      ≤ ∏ k : Fin 4, (22 * Real.sqrt ((a k).natAbs : ℝ)) :=
        real_prod_le_prod (fun _ _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le) fun k _ ↦ h1d_le k
    _ = 22 ^ 4 * ∏ k : Fin 4, Real.sqrt ((a k).natAbs : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 4. General Divisor-Sum Power Bound -/

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, (f i) ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_divisors_rpow_eq_prod {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    (∑ d ∈ m.divisors, (d : ℝ) ^ s) =
      ∏ p ∈ m.primeFactors, ∑ e ∈ Finset.range (m.factorization p + 1), ((p : ℝ) ^ s) ^ e := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hne0 : n ≠ 0 := by omega
      let p : ℕ := n.minFac; have hp : p.Prime := Nat.minFac_prime hn1
      let k : ℕ := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hne0 (Nat.minFac_dvd n)
      let r : ℕ := n / p ^ k
      have hn_eq : n = p ^ k * r := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, mul_zero] at hn_eq; omega
      have hcop : Nat.Coprime (p ^ k) r := (Nat.coprime_pow_left_iff hk_pos p r).mpr
        (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
          have hle := (hp.pow_dvd_iff_le_factorization hne0).mp
            (by rw [hn_eq, pow_succ]; exact mul_dvd_mul_left (p ^ k) hd); omega)
      have hr_lt : r < n := (one_mul r).symm.trans_lt
        ((Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hp.one_lt (by omega)) (by omega)).trans_eq
          hn_eq.symm)
      have hdiv_mul : (∑ d ∈ n.divisors, (d : ℝ) ^ s) =
          (∑ d₁ ∈ (p ^ k).divisors, (d₁ : ℝ) ^ s) * (∑ d₂ ∈ r.divisors, (d₂ : ℝ) ^ s) := by
        have hdiv_eq : n.divisors =
            ((p ^ k).divisors ×ˢ r.divisors).image (fun a : ℕ × ℕ ↦ a.1 * a.2) := by
          ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]; constructor
          · rintro ⟨hd, _⟩
            refine ⟨(Nat.gcd d (p ^ k), Nat.gcd d r),
              ⟨⟨Nat.gcd_dvd_right _ _, pow_ne_zero k hp.ne_zero⟩,
               ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩, ?_⟩
            have hg := hcop.gcd_mul d; rw [Nat.gcd_eq_left (hn_eq ▸ hd)] at hg; exact hg.symm
          · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩; exact ⟨hn_eq.symm ▸ mul_dvd_mul ha hb, hne0⟩
        rw [hdiv_eq, Finset.sum_image, Finset.sum_mul_sum, Finset.sum_product]
        · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        · intro a ha b hb hab; dsimp only at hab
          simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at ha hb
          have h1 : a.1 = b.1 := Nat.dvd_antisymm
            ((hcop.coprime_dvd_left ha.1.1 |>.coprime_dvd_right hb.2.1).dvd_of_dvd_mul_right
              (hab ▸ dvd_mul_right a.1 a.2))
            ((hcop.coprime_dvd_left hb.1.1 |>.coprime_dvd_right ha.2.1).dvd_of_dvd_mul_right
              (hab.symm ▸ dvd_mul_right b.1 b.2))
          exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_dvd_of_pos ha.1.1 (pow_pos hp.pos k)) (h1 ▸ hab))
      have hpk_sum : (∑ d₁ ∈ (p ^ k).divisors, (d₁ : ℝ) ^ s) =
          ∑ e ∈ Finset.range (k + 1), ((p : ℝ) ^ s) ^ e := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [Function.Embedding.coeFn_mk, Nat.cast_pow]
        rw [← Real.rpow_natCast ((p : ℝ) ^ s) e, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
      have hp_not_r : p ∉ r.primeFactors := by
        rw [Nat.mem_primeFactors]; intro ⟨_, hd, _⟩
        exact (hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff hk_pos p r).mp hcop)) hd
      rw [hdiv_mul, hpk_sum, ih r hr_lt hr_pos,
        show n.primeFactors = insert p r.primeFactors by
          rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega),
            Nat.primeFactors_pow p (by omega), hp.primeFactors]; simp,
        Finset.prod_insert hp_not_r]
      refine congrArg _ (Finset.prod_congr rfl fun q hq ↦ ?_)
      rw [hn_eq, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega), add_apply,
        hp.factorization_pow, Finsupp.single_apply]
      simp [show q ≠ p from fun h ↦ hp_not_r (h ▸ hq)]

/-- General divisor-sum power bound: for every $\theta > 0$, there exists $C > 0$ such that
for all positive integers $m \ge 1$,
$$\sum_{d \mid m} d^{-3/4} \le C \, m^{\theta}.$$ -/
theorem sum_divisors_rpow_neg_three_fourths_le_rpow {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ m.divisors, (d : ℝ) ^ (-(3 : ℝ) / 4) ≤ C * (m : ℝ) ^ θ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / θ)
  have hNθ : 1 ≤ (N : ℝ) * θ := (div_le_iff₀ hθ).mp hN
  let P₀ : ℕ := max 16 (2 ^ N)
  refine ⟨(3 : ℝ) ^ P₀, by positivity, fun m hm ↦ ?_⟩
  rw [sum_divisors_rpow_eq_prod hm]
  have hfactor : ∀ p ∈ m.primeFactors,
      (∑ e ∈ Finset.range (m.factorization p + 1), ((p : ℝ) ^ (-(3 : ℝ) / 4)) ^ e) ≤
        if p < P₀ then (3 : ℝ) else (p : ℝ) ^ θ := fun p hp ↦ by
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    let r : ℝ := (p : ℝ) ^ (-(3 : ℝ) / 4)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
    have hr_lt1 : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by norm_num)
    have hgeom : (∑ e ∈ Finset.range (m.factorization p + 1), r ^ e) ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt1.ne, div_eq_mul_inv,
        show r ^ (m.factorization p + 1) - 1 = -(1 - r ^ (m.factorization p + 1)) by ring,
        show r - 1 = -(1 - r) by ring, inv_neg, mul_neg, neg_mul, neg_neg]
      have hnum : 1 - r ^ (m.factorization p + 1) ≤ 1 := by
        linarith [pow_nonneg hr_nn (m.factorization p + 1)]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) hnum
    split_ifs with hlt
    · have hr_le : r ≤ (2 : ℝ) / 3 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hstep := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num : -(3 : ℝ) / 4 ≤ 0)
        have hpow : ((2 : ℝ) ^ (-(3 : ℝ) / 4)) ^ (4 : ℕ) ≤ ((2 : ℝ) / 3) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have h23 : (2 : ℝ) ^ (-(3 : ℝ) / 4) ≤ (2 : ℝ) / 3 := by
          by_contra hc; push Not at hc
          linarith [pow_lt_pow_left₀ hc (by norm_num) (by omega : 4 ≠ 0)]
        exact hstep.trans h23
      exact hgeom.trans (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
    · push Not at hlt
      have hp16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_left 16 (2 ^ N)).trans hlt
      have hp2N : ((2 ^ N : ℕ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (le_max_right 16 (2 ^ N)).trans hlt
      have h16 : (16 : ℝ) ^ (-(3 : ℝ) / 4) = 1 / 8 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      have hr_le : r ≤ 1 / 2 :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hp16
          (by norm_num : -(3 : ℝ) / 4 ≤ 0)).trans (by linarith)
      have hp_pow_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ θ := calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) :=
        (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * θ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hNθ
        _ = ((2 : ℝ) ^ (N : ℝ)) ^ θ := Real.rpow_mul (by norm_num) (N : ℝ) θ
        _ = ((2 ^ N : ℕ) : ℝ) ^ θ := by rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (p : ℝ) ^ θ := Real.rpow_le_rpow (by positivity) hp2N hθ.le
      have hp_neg_le : (p : ℝ) ^ (-θ) ≤ 1 / 2 := by
        rw [Real.rpow_neg hp_pos.le]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      refine hgeom.trans (le_trans (inv_anti₀ (Real.rpow_pos_of_pos hp_pos (-θ)) (by linarith)) ?_)
      rw [Real.rpow_neg hp_pos.le, inv_inv]
  have hprod1 : (∏ p ∈ m.primeFactors,
      ∑ e ∈ Finset.range (m.factorization p + 1), ((p : ℝ) ^ (-(3 : ℝ) / 4)) ^ e) ≤
      (∏ _p ∈ m.primeFactors.filter (· < P₀), (3 : ℝ)) *
        (∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), (p : ℝ) ^ θ) := by
    rw [← Finset.prod_ite]
    exact real_prod_le_prod (fun p _ ↦ Finset.sum_nonneg fun e _ ↦
      pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) e) hfactor
  have hsmall : (∏ _p ∈ m.primeFactors.filter (· < P₀), (3 : ℝ)) ≤ (3 : ℝ) ^ P₀ := by
    rw [Finset.prod_const]; exact pow_le_pow_right₀ (by norm_num)
      ((Finset.card_le_card fun p hp ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans (Finset.card_range P₀).le)
  have hlarge : (∏ p ∈ m.primeFactors.filter (fun p ↦ ¬ p < P₀), (p : ℝ) ^ θ) ≤ (m : ℝ) ^ θ := by
    rw [finset_prod_rpow_eq _ _ (fun p _ ↦ Nat.cast_nonneg p)]
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun p _ ↦ Nat.cast_nonneg p) ?_ hθ.le
    rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (by omega)
      ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd m))
  exact hprod1.trans (mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _) (by positivity))

end PaperLib.NumberTheory.Analytic.CircleMethod
