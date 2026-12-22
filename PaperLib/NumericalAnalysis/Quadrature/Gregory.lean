module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gregory Quadrature Rules, Coefficients, and Positivity Threshold

Reusable theory of classical Gregory quadrature on uniform grids: Gregory coefficients
`Quadrature.gregoryCoeff` (Cauchy numbers of the first kind) with their falling-factorial
integral representation and strict sign alternation; general endpoint-corrected trapezoidal weights
`Quadrature.gregoryEndWeight` with exactness on polynomials up to degree `r` (`r ≤ N`); and
minimal-node Gregory rules `Quadrature.gregoryWeight` and `Quadrature.gregoryUnitRule` (`2p - 2`
Lobatto nodes on `[0, 1]` for `p ≥ 2`), including exact order `2..9` weight tables, sharp degree
`2 * (p / 2) - 1` polynomial exactness, Banach-space error estimates, weight positivity for
`2 ≤ p ≤ 9`, and the sharp tenth-order negativity threshold for `p ≥ 10`.

## Main declarations

* `Quadrature.choosePoly`, `Quadrature.derivative_choosePoly_succ`: falling-factorial binomial
  polynomials `\binom{X}{n}` over characteristic-zero fields and their algebraic derivative.
* `Quadrature.gregoryCoeff`, `Quadrature.gregoryCoeff_def`, `Quadrature.gregoryCoeff_zero` ..
  `Quadrature.gregoryCoeff_ten`, `Quadrature.gregoryCoeff_eq_integral_descPochhammer`,
  `Quadrature.gregoryCoeff_alternating_pos`, `Quadrature.gregoryCoeff_alternating_pos_real`:
  classical Gregory coefficients, values `0..10`, integral identity, and strict alternation.
* `Quadrature.gregoryEndWeight`, `Quadrature.gregoryEndWeight_def`,
  `Quadrature.gregoryEndWeight_symm`, `Quadrature.gregoryWeight`, `Quadrature.gregoryWeight_def`,
  `Quadrature.gregoryWeight_symm`, `Quadrature.sum_gregoryWeight_eq`,
  `Quadrature.gregoryWeight_table_two` .. `Quadrature.gregoryWeight_table_nine`: endpoint-corrected
  weights and minimal-node tables for orders `2..9`.
* `Quadrature.UnitRule.cast`, `Quadrature.gregoryUnitRule`,
  `Quadrature.isInUnitInterval_gregoryUnitRule`, `Quadrature.isLobatto_gregoryUnitRule`,
  `Quadrature.isExactOfDegree_gregoryUnitRule_one`, `Quadrature.isExactOfDegree_gregoryUnitRule`,
  `Quadrature.isExactOfDegree_gregoryUnitRule_le_nine`,
  `Quadrature.norm_integral_sub_evalInterval_gregoryUnitRule_le`: unit-interval rules and errors.
* `Quadrature.isPositive_gregoryUnitRule`, `Quadrature.gregoryWeight_four_neg_of_ge_ten`,
  `Quadrature.not_isPositive_gregoryUnitRule_of_ge_ten`,
  `Quadrature.isPositive_gregoryUnitRule_four`, `Quadrature.not_isPositive_gregoryUnitRule_ten`,
  `Quadrature.not_isExactOfDegree_two_gregoryUnitRule_three`: positivity threshold and witnesses.

## References

* Jiuhua Hu, Daniel Appelo, Yingda Cheng, *Gregory Nested Picard Iteration Schemes for Open
  Quantum Systems Governed by the Lindblad Equation*, arXiv:2606.29002 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Quadrature

/-! ### Falling-factorial binomial polynomials and Gregory coefficients -/

private theorem poly_continuous (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

/-- Falling-factorial binomial polynomial `\binom{X}{n} = (n!)^{-1} \mathrm{descPochhammer}_F(n)`
over a field `F`. -/
noncomputable def choosePoly (F : Type*) [Field F] (n : ℕ) : F[X] :=
  Polynomial.C ((n.factorial : F)⁻¹) * _root_.descPochhammer F n

theorem choosePoly_def (F : Type*) [Field F] (n : ℕ) :
    choosePoly F n = Polynomial.C ((n.factorial : F)⁻¹) * _root_.descPochhammer F n := rfl

@[simp, grind =] theorem choosePoly_zero (F : Type*) [Field F] : choosePoly F 0 = 1 := by
  simp [choosePoly]
@[simp, grind =] theorem choosePoly_apply (F : Type*) [Field F] (n : ℕ) (x : F) :
    (choosePoly F n).eval x = (_root_.descPochhammer F n).eval x / (n.factorial : F) := by
  simp [choosePoly, div_eq_inv_mul]

private theorem choosePoly_comp_X_add_one {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    (choosePoly F (n + 1)).comp (Polynomial.X + 1) - choosePoly F (n + 1) = choosePoly F n := by
  have h1 : (_root_.descPochhammer F (n + 1)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * _root_.descPochhammer F n := by
    rw [descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right,
      Polynomial.comp_X]
  have h2 : (_root_.descPochhammer F (n + 1)).comp (Polynomial.X + 1) -
      _root_.descPochhammer F (n + 1) =
      Polynomial.C ((n + 1 : ℕ) : F) * _root_.descPochhammer F n := by
    rw [h1, descPochhammer_succ_right, ← Polynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one,
      Polynomial.C_add, map_one]; ring
  have hn1 : ((n + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [choosePoly_def, Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, h2, choosePoly_def,
    ← mul_assoc, ← Polynomial.C_mul, Nat.factorial_succ, Nat.cast_mul]
  congr 1; congr 1; field_simp [hn1]

private theorem eq_C_of_comp_X_add_one_eq {F : Type*} [Field F] [CharZero F] {q : F[X]}
    (hq : q.comp (Polynomial.X + 1) = q) : q = Polynomial.C (q.eval 0) := by
  classical
  set s : F[X] := q - Polynomial.C (q.eval 0)
  have hs_shift : s.comp (Polynomial.X + 1) = s := by simp [s, hq]
  have hs_zero : ∀ k : ℕ, s.eval (k : F) = 0 := fun k ↦ by
    induction k with
    | zero => simp [s]
    | succ k ih =>
        simpa [Polynomial.eval_comp, Nat.cast_succ] using
          (congrArg (Polynomial.eval (k : F)) hs_shift).trans ih
  by_contra hs0
  have hs_ne : s ≠ 0 := sub_ne_zero.mpr hs0
  let pts : Finset F := (Finset.range (s.natDegree + 1)).image (Nat.cast : ℕ → F)
  have hsub : pts ⊆ s.roots.toFinset := fun x hx ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hs_ne).mpr (hs_zero k))
  have hcard : s.natDegree + 1 ≤ s.roots.toFinset.card :=
    (by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] :
      s.natDegree + 1 = pts.card).trans_le (Finset.card_le_card hsub)
  have hle := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' s)
  omega

private theorem derivative_choosePoly_eval_zero {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    (choosePoly F (n + 1)).derivative.eval 0 = (-1 : F) ^ n / (n + 1 : F) := by
  have hdp : (_root_.descPochhammer F (n + 1)).derivative =
      (_root_.descPochhammer F n).comp (Polynomial.X - 1) +
        Polynomial.X * ((_root_.descPochhammer F n).comp (Polynomial.X - 1)).derivative := by
    rw [descPochhammer_succ_left, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  have hneg : (_root_.descPochhammer F n).eval (-1 : F) = (-1 : F) ^ n * (n.factorial : F) := by
    have ha := ascPochhammer_eval_neg_eq_descPochhammer (R := F) (-1 : F) n
    rw [neg_neg, ascPochhammer_eval_one] at ha
    simpa [← mul_assoc, ← mul_pow] using (congrArg ((-1 : F) ^ n * ·) ha).symm
  have hev : (_root_.descPochhammer F (n + 1)).derivative.eval 0 =
      (-1 : F) ^ n * (n.factorial : F) := by rw [hdp]; simp [Polynomial.eval_comp, hneg]
  have hfac : (n.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [choosePoly_def, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hev,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; field_simp [hfac, hn1]

/-- Algebraic derivative identity for falling-factorial binomial polynomials over a field of
characteristic zero:
`derivative (choosePoly F (n + 1)) = ∑ k ≤ n, ((-1)^k / (k + 1)) • choosePoly F (n - k)`. -/
theorem derivative_choosePoly_succ {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    (choosePoly F (n + 1)).derivative =
      ∑ k ∈ Finset.range (n + 1), ((-1 : F) ^ k / (k + 1 : F)) • choosePoly F (n - k) := by
  induction n with
  | zero => simp [choosePoly]
  | succ n ih =>
    set lhs : F[X] := (choosePoly F (n + 2)).derivative
    set rhs : F[X] :=
      ∑ k ∈ Finset.range (n + 2), ((-1 : F) ^ k / (k + 1 : F)) • choosePoly F (n + 1 - k)
    have hlhs : lhs.comp (Polynomial.X + 1) - lhs = (choosePoly F (n + 1)).derivative := by
      have hd := congrArg Polynomial.derivative (choosePoly_comp_X_add_one (F := F) (n + 1))
      rw [Polynomial.derivative_sub, Polynomial.derivative_comp] at hd; simpa [lhs] using hd
    have hrhs : rhs.comp (Polynomial.X + 1) - rhs = (choosePoly F (n + 1)).derivative := by
      have hcomp : rhs.comp (Polynomial.X + 1) - rhs =
          ∑ k ∈ Finset.range (n + 2), ((-1 : F) ^ k / (k + 1 : F)) •
            ((choosePoly F (n + 1 - k)).comp (Polynomial.X + 1) - choosePoly F (n + 1 - k)) := by
        simp only [rhs, Polynomial.sum_comp, Polynomial.smul_comp, ← Finset.sum_sub_distrib,
          smul_sub]
      rw [hcomp, Finset.sum_range_succ, Nat.sub_self, choosePoly_zero, Polynomial.one_comp,
        sub_self, smul_zero, add_zero, ih]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, choosePoly_comp_X_add_one]
    have hdiff : (lhs - rhs).comp (Polynomial.X + 1) = lhs - rhs := by
      rw [Polynomial.sub_comp, sub_eq_iff_eq_add]; linear_combination hlhs.trans hrhs.symm
    have hev0 : (lhs - rhs).eval 0 = 0 := by
      have hlhs0 : lhs.eval 0 = (-1 : F) ^ (n + 1) / ((n + 1 : ℕ) + 1 : F) := by
        simpa [lhs] using derivative_choosePoly_eval_zero (F := F) (n + 1)
      have hrhs0 : rhs.eval 0 = (-1 : F) ^ (n + 1) / ((n + 1 : ℕ) + 1 : F) := by
        rw [Polynomial.eval_finsetSum, Finset.sum_range_succ,
          Finset.sum_eq_zero fun k hk ↦ by
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            simp [show n + 1 - k ≠ 0 by omega],
          zero_add, Nat.sub_self, choosePoly_zero]; simp [Nat.cast_add]
      rw [Polynomial.eval_sub, hlhs0, hrhs0, sub_self]
    have hconst := eq_C_of_comp_X_add_one_eq hdiff
    rw [hev0, map_zero, sub_eq_zero] at hconst; exact hconst

/-- Classical Gregory coefficients (Cauchy numbers of the first kind), defined by
`gregoryCoeff 0 = 1` and
`gregoryCoeff (n + 1) = -∑ k : Fin (n + 1), ((-1)^(k+1) / (k+2)) * gregoryCoeff (n - k)`. -/
def gregoryCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1), ((-1 : ℚ) ^ (k.val + 1) / (k.val +
    2 : ℚ)) * gregoryCoeff (n - k.val)
termination_by n => n
decreasing_by omega
theorem gregoryCoeff_def (n : ℕ) :
    gregoryCoeff n = match n with
      | 0 => 1
      | m + 1 => -∑ k : Fin (m + 1),
          ((-1 : ℚ) ^ (k.val + 1) / (k.val + 2 : ℚ)) * gregoryCoeff (m - k.val) := by
  cases n <;> rw [gregoryCoeff]
@[simp, grind =] theorem gregoryCoeff_zero : gregoryCoeff 0 = 1 := by rw [gregoryCoeff]
theorem gregoryCoeff_succ (n : ℕ) :
    gregoryCoeff (n + 1) =
      -∑ k : Fin (n + 1), ((-1 : ℚ) ^ (k.val + 1) / (k.val +
        2 : ℚ)) * gregoryCoeff (n - k.val) := by
  rw [gregoryCoeff]
@[simp] theorem gregoryCoeff_one : gregoryCoeff 1 = 1 / 2 := by
  rw [gregoryCoeff_succ, Fin.sum_univ_one]; norm_num
@[simp] theorem gregoryCoeff_two : gregoryCoeff 2 = -1 / 12 := by
  rw [gregoryCoeff_succ, Fin.sum_univ_two]; norm_num
@[simp] theorem gregoryCoeff_three : gregoryCoeff 3 = 1 / 24 := by
  rw [gregoryCoeff_succ, Fin.sum_univ_three]; norm_num
@[simp] theorem gregoryCoeff_four : gregoryCoeff 4 = -19 / 720 := by
  rw [gregoryCoeff_succ, Fin.sum_univ_four]; norm_num
@[simp] theorem gregoryCoeff_five : gregoryCoeff 5 = 3 / 160 := by
  rw [gregoryCoeff_succ, Fin.sum_univ_five]; norm_num
@[simp] theorem gregoryCoeff_six : gregoryCoeff 6 = -863 / 60480 := by
  rw [gregoryCoeff_succ, Fin.sum_univ_six]; norm_num
@[simp] theorem gregoryCoeff_seven : gregoryCoeff 7 = 275 / 24192 := by
  rw [gregoryCoeff_succ, Fin.sum_univ_seven]; norm_num
@[simp] theorem gregoryCoeff_eight : gregoryCoeff 8 = -33953 / 3628800 := by
  rw [gregoryCoeff_succ, Fin.sum_univ_eight]; norm_num
@[simp] theorem gregoryCoeff_nine : gregoryCoeff 9 = 8183 / 1036800 := by
  rw [gregoryCoeff_succ]; simp [Fin.sum_univ_succ]; norm_num
@[simp] theorem gregoryCoeff_ten : gregoryCoeff 10 = -3250433 / 479001600 := by
  rw [gregoryCoeff_succ]; simp [Fin.sum_univ_succ]; norm_num

private theorem integral_choosePoly_eq (n : ℕ) :
    ∫ u in (0 : ℝ)..1, (choosePoly ℝ n).eval u = (gregoryCoeff n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hftc : ∫ u in (0 : ℝ)..1, (choosePoly ℝ (m + 2)).derivative.eval u = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
          (fun x _ ↦ (choosePoly ℝ (m + 2)).hasDerivAt x)
          ((poly_continuous (choosePoly ℝ (m + 2)).derivative).intervalIntegrable _ _),
          choosePoly_apply, ← Nat.cast_one, descPochhammer_eval_natCast_of_lt (by omega), zero_div]
        simp
      have hsplit : (choosePoly ℝ (m + 2)).derivative =
          choosePoly ℝ (m + 1) + ∑ k ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (k + 1) / (k + 2 : ℝ)) • choosePoly ℝ (m - k) := by
        rw [derivative_choosePoly_succ (F := ℝ) (m + 1), Finset.sum_range_succ']
        simp only [Nat.sub_zero, pow_zero, Nat.cast_zero, zero_add, div_one, one_smul, add_comm]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
        simp [Nat.add_sub_add_right, Nat.cast_add]; ring_nf
      have hsplit_int : ∫ u in (0 : ℝ)..1, (choosePoly ℝ (m + 2)).derivative.eval u =
          (∫ u in (0 : ℝ)..1, (choosePoly ℝ (m + 1)).eval u) +
            ∑ k : Fin (m + 1), ((-1 : ℝ) ^ (k.val + 1) / (k.val + 2 : ℝ)) *
              (gregoryCoeff (m - k.val) : ℝ) := by
        rw [hsplit]; simp_rw [Polynomial.eval_add]
        rw [intervalIntegral.integral_add ((poly_continuous _).intervalIntegrable _ _)
          ((poly_continuous _).intervalIntegrable _ _)]
        congr 1; simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
        rw [intervalIntegral.integral_finsetSum (f := fun (k : ℕ) (u : ℝ) ↦
            ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 2)) * (choosePoly ℝ (m - k)).eval u)
          fun k _ ↦ (continuous_const.mul (poly_continuous _)).intervalIntegrable _ _,
          Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
            ((-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 2)) * (gregoryCoeff (m - k) : ℝ))]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [intervalIntegral.integral_const_mul,
            ih (m - k) (by have := Finset.mem_range.mp hk; omega)]
      rw [hsplit_int] at hftc
      rw [gregoryCoeff_succ, Rat.cast_neg, Rat.cast_sum]; push_cast; linarith

/-- **Integral representation of Gregory coefficients**: for every `n : ℕ`,
`(gregoryCoeff n : ℝ) = ∫ u in (0 : ℝ)..1, (descPochhammer ℝ n).eval u / n!`. -/
theorem gregoryCoeff_eq_integral_descPochhammer (n : ℕ) :
    (gregoryCoeff n : ℝ) =
      ∫ u in (0 : ℝ)..1, (_root_.descPochhammer ℝ n).eval u / (n.factorial : ℝ) := by
  simpa [choosePoly_apply] using (integral_choosePoly_eq n).symm

/-- **Strict sign alternation of Gregory coefficients** (real form): for every `n ≥ 1`,
`0 < (-1 : ℝ) ^ (n - 1) * (gregoryCoeff n : ℝ)`. -/
theorem gregoryCoeff_alternating_pos_real {n : ℕ} (hn : 1 ≤ n) :
    0 < (-1 : ℝ) ^ (n - 1) * (gregoryCoeff n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, gregoryCoeff_eq_integral_descPochhammer,
    ← intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun u ↦
    (-1 : ℝ) ^ m * ((_root_.descPochhammer ℝ (m + 1)).eval u / ((m + 1).factorial : ℝ))
  have hg_eq : ∀ u : ℝ, g u =
      (u * ∏ j : Fin m, (((j.val : ℝ) + 1) - u)) / ((m + 1).factorial : ℝ) := fun u ↦ by
    have hprod : (_root_.descPochhammer ℝ (m + 1)).eval u =
        u * ∏ j : Fin m, (u - ((j.val : ℝ) + 1)) := by
      rw [descPochhammer_eval_eq_prod_range, Finset.prod_range_succ',
        Fin.prod_univ_eq_prod_range (fun j ↦ u - ((j : ℝ) + 1))]; simp [mul_comm, Nat.cast_add]
    have hneg_prod : (-1 : ℝ) ^ m * ∏ j : Fin m, (u - ((j.val : ℝ) + 1)) =
        ∏ j : Fin m, (((j.val : ℝ) + 1) - u) := by
      rw [show (-1 : ℝ) ^ m = ∏ _j : Fin m, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    calc g u = (u * ((-1 : ℝ) ^ m * ∏ j : Fin m, (u - ((j.val : ℝ) + 1)))) /
          ((m + 1).factorial : ℝ) := by simp [g, hprod]; ring
      _ = (u * ∏ j : Fin m, (((j.val : ℝ) + 1) - u)) / ((m + 1).factorial : ℝ) := by rw [hneg_prod]
  have hg_cont : Continuous g := continuous_const.mul ((poly_continuous _).div_const _)
  have hg_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u := fun u hu ↦ by
    rw [hg_eq]
    exact div_nonneg (mul_nonneg hu.1 (Finset.prod_nonneg fun j _ ↦ by
      linarith [hu.2, (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)])) (Nat.cast_nonneg _)
  have hg_pos : 0 < g (1 / 2) := by
    rw [hg_eq]
    have hprod : 0 < ∏ j : Fin m, (((j.val : ℝ) + 1) - (1 / 2 : ℝ)) :=
      Finset.prod_pos fun j _ ↦ by linarith [(Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]
    positivity
  simpa [g] using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (0 : ℝ)) (b := 1) zero_lt_one continuousOn_const hg_cont.continuousOn
    (fun u hu ↦ hg_nonneg u (Set.Ioc_subset_Icc_self hu))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hg_pos⟩

/-- **Strict sign alternation of Gregory coefficients** (rational form): for every `n ≥ 1`,
`0 < (-1 : ℚ) ^ (n - 1) * gregoryCoeff n`. -/
theorem gregoryCoeff_alternating_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (-1 : ℚ) ^ (n - 1) * gregoryCoeff n := by
  exact_mod_cast gregoryCoeff_alternating_pos_real hn

/-! ### Endpoint-corrected trapezoidal weights and general polynomial exactness -/

/-- Endpoint-corrected trapezoidal quadrature weights on `0..N` with `r` finite-difference terms.
Returns `0` when `N = 0` or `N < j`. -/
noncomputable def gregoryEndWeight (r N j : ℕ) : ℝ :=
  if N = 0 ∨ N < j then 0
  else
    (if j = 0 ∨ j = N then (1 / 2 : ℝ) else 1) +
      (∑ k ∈ Finset.Icc 1 r,
        if j ≤ k then (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)
        else 0) +
      (∑ k ∈ Finset.Icc 1 r,
        if N - j ≤ k then
          (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - (N - j)) * (Nat.choose k (N - j) : ℝ)
        else 0)

theorem gregoryEndWeight_def (r N j : ℕ) : gregoryEndWeight r N j = if N = 0 ∨ N < j then 0 else
    (if j = 0 ∨ j = N then (1 / 2 : ℝ) else 1) +
      (∑ k ∈ Finset.Icc 1 r,
        if j ≤ k then (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)
        else 0) +
      (∑ k ∈ Finset.Icc 1 r,
        if N - j ≤ k then
          (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - (N - j)) * (Nat.choose k (N - j) : ℝ)
        else 0) := rfl
@[simp, grind =] theorem gregoryEndWeight_zero_N (r j : ℕ) : gregoryEndWeight r 0 j = 0 := by
  simp [gregoryEndWeight]
@[simp, grind =]
theorem gregoryEndWeight_of_lt {r N j : ℕ} (hj : N < j) : gregoryEndWeight r N j = 0 := by
  simp [gregoryEndWeight, hj]
/-- Reflection symmetry of `gregoryEndWeight` for `j ≤ N`: `w_{N - j} = w_j`. -/
theorem gregoryEndWeight_symm (r N j : ℕ) (hj : j ≤ N) :
    gregoryEndWeight r N (N - j) = gregoryEndWeight r N j := by
  by_cases hN : N = 0
  · subst hN; simp
  · simp only [gregoryEndWeight, hN, false_or, not_lt.mpr hj, not_lt.mpr (Nat.sub_le N j),
      ↓reduceIte, Nat.sub_sub_self hj, show (N - j = 0 ∨ N - j = N) ↔ (j = 0 ∨ j = N) by omega]
    ring

private def fwdDiff (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | k + 1, x => fwdDiff f k (x + 1) - fwdDiff f k x

private theorem fwdDiff_const (c : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    fwdDiff (fun _ ↦ c) k x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing x with
  | zero => simp [fwdDiff]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, fwdDiff, ih (x + 1) (by omega),
      ih x (by omega), sub_self]

private theorem sum_Icc_pred_bij {M : Type*} [AddCommMonoid M] {a b : ℕ} (ha : 2 ≤ a)
    (g : ℕ → M) :
    ∑ k ∈ Finset.Ico a (b + 1), g k = ∑ j ∈ Finset.Icc (a - 1) (b - 1), g (j + 1) := by
  by_cases hab : a ≤ b
  · exact Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by have := Finset.mem_Ico.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by
        have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
      (fun j hj ↦ ⟨j + 1, by
        have := Finset.mem_Icc.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by have := Finset.mem_Ico.mp hk; rw [Nat.sub_add_cancel (by omega)])
  · rw [Finset.Ico_eq_empty (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      Finset.sum_empty]

private theorem fwdDiff_eq_sum (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    fwdDiff f k x =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * f (x + j) := by
  induction k generalizing x with
  | zero => simp [fwdDiff]
  | succ k ih =>
    rw [fwdDiff, ih (x + 1), ih x]
    have hshift : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * f (x + 1 + j) =
        (∑ j ∈ Finset.Ico 1 (k + 1),
          (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose k (j - 1) : ℝ) * f (x + j)) +
          f (x + ((k + 1 : ℕ) : ℝ)) := by
      have hsh : ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * f (x + 1 + j) =
          ∑ j ∈ Finset.Ico 1 (k + 2),
            (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose k (j - 1) : ℝ) * f (x + j) :=
        Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun _ _ _ _ _ ↦ by omega)
          (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega),
            by have := Finset.mem_Ico.mp hm; omega⟩)
          (fun j _ ↦ by
            rw [Nat.add_sub_add_right, Nat.add_sub_cancel]
            simp [Nat.cast_add, add_assoc, add_comm (1 : ℝ)])
      rw [hsh, Finset.sum_Ico_succ_top (by omega)]; simp
    have h0 : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * f (x + j) =
        (-1 : ℝ) ^ k * f x + ∑ j ∈ Finset.Ico 1 (k + 1),
          (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * f (x + j) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]; simp
    have hmid : ∑ j ∈ Finset.range (k + 2),
        (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * f (x + j) =
        (-1 : ℝ) ^ (k + 1) * f x + (∑ j ∈ Finset.Ico 1 (k + 1),
          (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * f (x + j)) +
          f (x + ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
        Finset.sum_Ico_succ_top (by omega)]; simp [add_assoc]
    rw [hshift, h0, hmid]
    have hcomb : ∀ j ∈ Finset.Ico 1 (k + 1),
        (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose k (j - 1) : ℝ) * f (x + j) -
          (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * f (x + j) =
        (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) * f (x + j) := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hpow : (-1 : ℝ) ^ (k + 1 - j) = -(-1 : ℝ) ^ (k - j) := by
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ, mul_neg_one]
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
      have hch : (Nat.choose (k + 1) (j' + 1) : ℝ) =
          (Nat.choose k j' : ℝ) + (Nat.choose k (j' + 1) : ℝ) := by norm_cast
      rw [hpow, Nat.add_sub_cancel, hch]; ring
    rw [← Finset.sum_congr rfl hcomb, Finset.sum_sub_distrib, pow_succ]; ring

private theorem sum_gregoryEndWeight_mul {r N : ℕ} (hN : 1 ≤ N) (hr : r ≤ N) (f : ℝ → ℝ) :
    ∑ j : Fin (N + 1), gregoryEndWeight r N j.val * f j.val =
      (∑ i ∈ Finset.range N, (f i + f (i + 1)) / 2) +
        ∑ k ∈ Finset.Icc 1 r, (-gregoryCoeff (k + 1) : ℝ) *
          (fwdDiff f k 0 + fwdDiff (fun x ↦ f (N - x)) k 0) := by
  have hN0 : N ≠ 0 := by omega
  have hbase_eq : ∑ j : Fin (N + 1), (if j.val = 0 ∨ j.val = N then (1 / 2 : ℝ) else 1) * f j.val =
      ∑ i ∈ Finset.range N, (f i + f (i + 1)) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j = 0 ∨ j = N then (1 / 2 : ℝ) else 1) * f j),
      Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N),
      Finset.sum_Ico_succ_top hN]
    have hmid : ∑ j ∈ Finset.Ico 1 N,
        (if j = 0 ∨ j = N then (1 / 2 : ℝ) else 1) * f j = ∑ j ∈ Finset.Ico 1 N, f j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_Ico.mp hj
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), one_mul]
    have htel : ∑ i ∈ Finset.range N, (f ((i : ℝ) + 1) - f (i : ℝ)) = f (N : ℝ) - f 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using Finset.sum_range_sub (fun i ↦ f (i : ℝ)) N
    have hsplit : ∑ i ∈ Finset.range N, f (i : ℝ) = f 0 + ∑ i ∈ Finset.Ico 1 N, f (i : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN]; simp
    have htrap : ∑ i ∈ Finset.range N, (f i + f (i + 1)) / 2 =
        (∑ i ∈ Finset.range N, f i) + (f N - f 0) / 2 := by
      rw [← htel, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Nat.cast_zero, true_or, ↓reduceIte, or_true, hmid, htrap, hsplit]; ring
  have hcorr : ∀ g : ℝ → ℝ, ∑ j ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.Icc 1 r, if j ≤ k then (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - j) *
        (Nat.choose k j : ℝ) else 0) * g j =
      ∑ k ∈ Finset.Icc 1 r, (-gregoryCoeff (k + 1) : ℝ) * fwdDiff g k 0 := fun g ↦ by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2.trans hr
    rw [fwdDiff_eq_sum, Finset.mul_sum]; simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, show Finset.filter (· ≤ k) (Finset.range (N + 1)) =
      Finset.range (k + 1) from by ext j; simp; omega]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [zero_add]; ring
  have hleft_eq : ∑ j : Fin (N + 1), (∑ k ∈ Finset.Icc 1 r,
      if j.val ≤ k then (-gregoryCoeff (k +
        1) : ℝ) * (-1 : ℝ) ^ (k - j.val) * (Nat.choose k j.val : ℝ)
      else 0) * f j.val =
      ∑ k ∈ Finset.Icc 1 r, (-gregoryCoeff (k + 1) : ℝ) * fwdDiff f k 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (∑ k ∈ Finset.Icc 1 r, if j ≤ k then
      (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) else 0) * f j)]
    exact hcorr f
  have hright_eq : ∑ j : Fin (N + 1), (∑ k ∈ Finset.Icc 1 r,
      if N - j.val ≤ k then (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - (N - j.val)) *
        (Nat.choose k (N - j.val) : ℝ) else 0) * f j.val =
      ∑ k ∈ Finset.Icc 1 r, (-gregoryCoeff (k + 1) : ℝ) * fwdDiff (fun x ↦ f (N - x)) k 0 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.val_rev, Nat.add_sub_add_right]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (∑ k ∈ Finset.Icc 1 r, if N - (N - j) ≤ k then
      (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - (N - (N - j))) *
        (Nat.choose k (N - (N - j)) : ℝ) else 0) * f ((N - j : ℕ) : ℝ))]
    have hclean : ∑ j ∈ Finset.range (N + 1),
        (∑ k ∈ Finset.Icc 1 r, if N - (N - j) ≤ k then
          (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - (N - (N - j))) *
            (Nat.choose k (N - (N - j)) : ℝ) else 0) * f ((N - j : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (N + 1),
          (∑ k ∈ Finset.Icc 1 r, if j ≤ k then
            (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - j) *
              (Nat.choose k j : ℝ) else 0) * f ((N : ℝ) - (j : ℝ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.sub_sub_self hjN, Nat.cast_sub hjN]
    rw [hclean]; exact hcorr (fun x ↦ f (N - x))
  have hsum_body : ∑ j : Fin (N + 1), gregoryEndWeight r N j.val * f j.val =
      (∑ j : Fin (N + 1), (if j.val = 0 ∨ j.val = N then (1 / 2 : ℝ) else 1) * f j.val) +
      (∑ j : Fin (N + 1), (∑ k ∈ Finset.Icc 1 r,
        if j.val ≤ k then (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - j.val) *
          (Nat.choose k j.val : ℝ) else 0) * f j.val) +
      (∑ j : Fin (N + 1), (∑ k ∈ Finset.Icc 1 r,
        if N - j.val ≤ k then (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - (N - j.val)) *
          (Nat.choose k (N - j.val) : ℝ) else 0) * f j.val) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjN : ¬ N < j.val := Nat.not_lt.mpr (Nat.lt_succ_iff.mp j.isLt)
    simp only [gregoryEndWeight, hN0, hjN, or_self, ↓reduceIte]; ring
  rw [hsum_body, hbase_eq, hleft_eq, hright_eq]; simp only [mul_add, Finset.sum_add_distrib]; ring

private noncomputable def shiftDiff {F : Type*} [Ring F] (c : F) (p : F[X]) : F[X] :=
  p.comp (Polynomial.X + Polynomial.C c) - p

private theorem iterate_shiftDiff_comp_shift (m : ℕ) (c a : ℝ) (p : ℝ[X]) :
    (shiftDiff c)^[m] (p.comp (Polynomial.X + Polynomial.C a)) =
      ((shiftDiff c)^[m] p).comp (Polynomial.X + Polynomial.C a) := by
  have h1 : ∀ q : ℝ[X], shiftDiff c (q.comp (Polynomial.X + Polynomial.C a)) =
      (shiftDiff c q).comp (Polynomial.X + Polynomial.C a) := fun q ↦ by
    simp only [shiftDiff, Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    rw [show Polynomial.X + Polynomial.C c + Polynomial.C a =
      Polynomial.X + Polynomial.C a + Polynomial.C c by ring]
  induction m generalizing p with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]

private theorem eval_iterate_shiftDiff_one (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    ((shiftDiff (1 : ℝ))^[k] p).eval x = fwdDiff (fun t ↦ p.eval t) k x := by
  induction k generalizing x with
  | zero => simp [fwdDiff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, shiftDiff, Polynomial.eval_sub,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      ih (x + 1), ih x]

private theorem eval_iterate_bwdDiff_neg (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    ((shiftDiff (-1 : ℝ))^[k] p).eval (-x) = fwdDiff (fun t ↦ p.eval (-t)) k x := by
  have hstep : ∀ q : ℝ[X], shiftDiff (1 : ℝ) (q.comp (-Polynomial.X)) =
      (shiftDiff (-1 : ℝ) q).comp (-Polynomial.X) := fun q ↦ by
    simp only [shiftDiff, Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.sub_comp]
    rw [show -(Polynomial.X + Polynomial.C (1 : ℝ)) = -Polynomial.X + Polynomial.C (-1) by
      simp; ring]
  have hiter : ∀ m (q : ℝ[X]), (shiftDiff (1 : ℝ))^[m] (q.comp (-Polynomial.X)) =
      ((shiftDiff (-1 : ℝ))^[m] q).comp (-Polynomial.X) := fun m ↦ by
    induction m with
    | zero => intro q; rfl
    | succ m ih =>
      intro q; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact hstep ((shiftDiff (-1 : ℝ))^[m] q)
  have hev := congrArg (Polynomial.eval x) (hiter k p)
  rw [eval_iterate_shiftDiff_one] at hev; simpa [Polynomial.eval_comp] using hev.symm

private theorem natDegree_shiftDiff_lt {F : Type*} [Field F] {c : F} {p : F[X]}
    (hp : 1 ≤ p.natDegree) : (shiftDiff c p).natDegree < p.natDegree := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hc1 : (Polynomial.X + Polynomial.C c).degree = 1 := Polynomial.degree_X_add_C c
  have hdeg : (p.comp (Polynomial.X + Polynomial.C c)).degree = p.degree := by
    rw [Polynomial.degree_comp (by rw [hc1]; decide), hc1, mul_one]
  have hlc : (p.comp (Polynomial.X + Polynomial.C c)).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hp1_ne : p.comp (Polynomial.X + Polynomial.C c) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.degree_zero] at hdeg
    exact absurd hdeg.symm (Polynomial.degree_ne_bot.mpr hp0)
  have hlt : (shiftDiff c p).degree < p.degree :=
    hdeg ▸ Polynomial.degree_sub_lt_left hdeg hp1_ne hlc
  by_cases hs0 : shiftDiff c p = 0
  · rw [hs0, Polynomial.natDegree_zero]; exact hp
  · exact Polynomial.natDegree_lt_natDegree hs0 hlt

private theorem shiftDiff_iterate_zero {F : Type*} [Ring F] (c : F) (m : ℕ) :
    (shiftDiff c)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [shiftDiff]

private theorem iterate_shiftDiff_natDegree_le {F : Type*} [Field F] (c : F)
    {r : ℕ} (m : ℕ) {s : F[X]} (hs : s.natDegree ≤ r) :
    ((shiftDiff c)^[m] s).natDegree ≤ r := by
  induction m generalizing s with
  | zero => exact hs
  | succ m ihm =>
    rw [Function.iterate_succ_apply]
    by_cases hs0 : s.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hs0,
        show shiftDiff c (Polynomial.C (s.coeff 0)) = 0 by simp [shiftDiff],
        shiftDiff_iterate_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · exact ihm (Nat.le_trans (natDegree_shiftDiff_lt (Nat.pos_of_ne_zero hs0)).le hs)

private theorem iterate_shiftDiff_eq_zero {F : Type*} [Field F] (c : F) :
    ∀ k (p : F[X]), p.natDegree < k → (shiftDiff c)^[k] p = 0
  | 0, _, h => by omega
  | k + 1, p, h => by
    by_cases hp : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hp, Function.iterate_succ_apply,
        show shiftDiff c (Polynomial.C (p.coeff 0)) = 0 by simp [shiftDiff], shiftDiff_iterate_zero]
    · rw [Function.iterate_succ_apply]
      exact iterate_shiftDiff_eq_zero c k (shiftDiff c p)
        (Nat.lt_of_lt_of_le (natDegree_shiftDiff_lt (Nat.pos_of_ne_zero hp)) (by omega))

private theorem newton_poly_expansion (r : ℕ) :
    ∀ p : ℝ[X], p.natDegree ≤ r →
      p = ∑ k ∈ Finset.range (r + 1), fwdDiff (fun t ↦ p.eval t) k 0 • choosePoly ℝ k := by
  induction r with
  | zero =>
    intro p hp
    have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    rw [Finset.sum_range_one, choosePoly_zero, fwdDiff]; conv_lhs => rw [hc]
    rw [hc, Polynomial.eval_C, Polynomial.coeff_C_zero, Polynomial.smul_eq_C_mul, mul_one]
  | succ r ih =>
    intro p hp
    set q : ℝ[X] := ∑ k ∈ Finset.range (r + 2), fwdDiff (fun t ↦ p.eval t) k 0 • choosePoly ℝ k
    have hfq : shiftDiff (1 : ℝ) q = shiftDiff (1 : ℝ) p := by
      have hlin : shiftDiff (1 : ℝ) q = ∑ k ∈ Finset.range (r + 2),
          fwdDiff (fun t ↦ p.eval t) k 0 • shiftDiff (1 : ℝ) (choosePoly ℝ k) := by
        simp only [q, shiftDiff, Polynomial.sum_comp, Polynomial.smul_comp,
          ← Finset.sum_sub_distrib, smul_sub]
      rw [hlin, Finset.sum_range_succ',
        show shiftDiff (1 : ℝ) (choosePoly ℝ 0) = 0 by simp [shiftDiff], smul_zero, add_zero]
      have hdeg_fp : (shiftDiff (1 : ℝ) p).natDegree ≤ r := by
        by_cases hp0 : p.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0]; simp [shiftDiff]
        · exact Nat.lt_succ_iff.mp ((natDegree_shiftDiff_lt (Nat.pos_of_ne_zero hp0)).trans_le hp)
      have hsum : ∑ k ∈ Finset.range (r + 1),
          fwdDiff (fun t ↦ p.eval t) (k + 1) 0 • shiftDiff (1 : ℝ) (choosePoly ℝ (k + 1)) =
          ∑ k ∈ Finset.range (r + 1),
            fwdDiff (fun t ↦ (shiftDiff (1 : ℝ) p).eval t) k 0 • choosePoly ℝ k :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show shiftDiff (1 : ℝ) (choosePoly ℝ (k + 1)) = choosePoly ℝ k by
            simpa [shiftDiff] using choosePoly_comp_X_add_one (F := ℝ) k,
            ← eval_iterate_shiftDiff_one (k + 1), ← eval_iterate_shiftDiff_one k,
            Function.iterate_succ_apply]
      rw [hsum, ← ih (shiftDiff (1 : ℝ) p) hdeg_fp]
    have hdiff_shift : (p - q).comp (Polynomial.X + 1) = p - q := by
      have h0 : shiftDiff (1 : ℝ) (p - q) = 0 := by
        simp only [shiftDiff] at hfq ⊢; rw [Polynomial.sub_comp]; linear_combination -hfq
      simpa [shiftDiff, sub_eq_zero] using h0
    have hconst := eq_C_of_comp_X_add_one_eq hdiff_shift
    have hev0 : (p - q).eval 0 = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Finset.sum_range_succ',
        Finset.sum_eq_zero fun k _ ↦ by simp, zero_add]; simp [fwdDiff]
    rw [hev0, map_zero, sub_eq_zero] at hconst; exact hconst

private noncomputable def bwdDiffEnd : Module.End ℝ (ℝ[X]) where
  toFun p := -shiftDiff (-1 : ℝ) p
  map_add' p q := by simp only [shiftDiff, Polynomial.add_comp]; ring
  map_smul' c p := by
    simp only [shiftDiff, Polynomial.smul_comp, RingHom.id_apply]
    change -(c • p.comp (Polynomial.X + Polynomial.C (-1)) - c • p) =
      c • -(p.comp (Polynomial.X + Polynomial.C (-1)) - p)
    rw [smul_neg, smul_sub, neg_sub]

private theorem neg_bwdDiffEnd_pow_apply (k : ℕ) (p : ℝ[X]) :
    ((-bwdDiffEnd) ^ k) p = (shiftDiff (-1 : ℝ))^[k] p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']; simp [bwdDiffEnd]

private theorem aeval_bwdDiffEnd_eq_zero_of_dvd {r : ℕ} {A : ℝ[X]}
    (hA : Polynomial.X ^ (r + 1) ∣ A) {q : ℝ[X]} (hq : q.natDegree ≤ r) :
    Polynomial.aeval bwdDiffEnd A q = 0 := by
  obtain ⟨B, hB⟩ := hA
  rw [hB, mul_comm, map_mul, map_pow, Polynomial.aeval_X, mul_apply_eq_comp]
  have hzero : (bwdDiffEnd ^ (r + 1)) q = 0 := by
    have h1 : ∀ m s, (bwdDiffEnd ^ m) s = (-1 : ℝ) ^ m • ((shiftDiff (-1 : ℝ))^[m] s) :=
      fun m s ↦ by
        induction m generalizing s with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, ihm, map_smul]
          simp [bwdDiffEnd, pow_succ', Function.iterate_succ_apply']
    rw [h1, iterate_shiftDiff_eq_zero (-1 : ℝ) (r + 1) q (by omega), smul_zero]
  rw [hzero, map_zero]

private theorem dvd_X_pow_cancel {m : ℕ} {P : ℚ[X]}
    (h : Polynomial.X ^ (m + 1) ∣ Polynomial.X * P) : Polynomial.X ^ m ∣ P := by
  obtain ⟨Q, hQ⟩ := h; rw [pow_succ'] at hQ
  exact ⟨Q, mul_left_cancel₀ Polynomial.X_ne_zero (by linear_combination hQ)⟩

private theorem dvd_X_pow_comp {m : ℕ} {P u : ℚ[X]} (hP : Polynomial.X ^ m ∣ P)
    (hu : Polynomial.X ∣ u) : Polynomial.X ^ m ∣ P.comp u := by
  obtain ⟨Q, hQ⟩ := hP
  rw [hQ, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hu m) _

private theorem gregory_poly_GL_dvd (M : ℕ) :
    let G : ℚ[X] := ∑ n ∈ Finset.range (M + 1), Polynomial.C (gregoryCoeff n) * Polynomial.X ^ n
    let L : ℚ[X] :=
      ∑ k ∈ Finset.range (M + 1), Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * Polynomial.X ^ k
    Polynomial.X ^ (M + 1) ∣ G * L - 1 := by
  intro G L
  rw [Polynomial.X_pow_dvd_iff]; intro m hm
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul]
  cases m with
  | zero => simp [G, L]
  | succ m =>
    rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      sub_zero, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ G.coeff a * L.coeff b)]
    have hsum_eq : ∑ j ∈ Finset.range (m + 2), G.coeff j * L.coeff (m + 1 - j) =
        ∑ k ∈ Finset.range (m + 2), L.coeff k * G.coeff (m + 1 - k) :=
      Finset.sum_bij (fun j _ ↦ m + 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ _ ↦ by
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun k hk ↦ ⟨m + 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
          by have := Finset.mem_range.mp hk; omega⟩)
        (fun j hj ↦ by rw [Nat.sub_sub_self (by have := Finset.mem_range.mp hj; omega), mul_comm])
    rw [hsum_eq, Finset.sum_range_succ', Nat.sub_zero]
    have hcoeff_G : ∀ s ≤ m + 1, G.coeff s = gregoryCoeff s := fun s hs ↦ by
      simp [G, Finset.mem_range.mpr (by omega : s < M + 1)]
    have hcoeff_L : ∀ s ≤ m + 1, L.coeff s = (-1 : ℚ) ^ s / (s + 1 : ℚ) := fun s hs ↦ by
      simp [L, Finset.mem_range.mpr (by omega : s < M + 1)]
    rw [hcoeff_L 0 (Nat.zero_le _), hcoeff_G (m + 1) le_rfl]
    simp only [pow_zero, Nat.cast_zero, zero_add, div_one, one_mul]
    rw [gregoryCoeff_succ m, show ∑ k ∈ Finset.range (m + 1),
        L.coeff (k + 1) * G.coeff (m + 1 - (k + 1)) =
      ∑ k : Fin (m + 1), ((-1 : ℚ) ^ (k.val + 1) / (k.val + 2 : ℚ)) * gregoryCoeff (m - k.val) by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
          ((-1 : ℚ) ^ (k + 1) / ((k : ℚ) + 2)) * gregoryCoeff (m - k))]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hcoeff_L (k + 1) (by omega), hcoeff_G (m + 1 - (k + 1)) (by omega),
          Nat.add_sub_add_right, Nat.cast_add]; ring_nf, add_neg_cancel]

private theorem deriv_coeff_pow_succ (k : ℕ) (u : ℚ[X]) :
    (Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * u ^ (k + 1)).derivative =
      (-u) ^ k * u.derivative := by
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Nat.add_sub_cancel]
  have hc : Polynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * Polynomial.C ((k : ℚ) + 1) =
      (-1 : ℚ[X]) ^ k := by
    rw [← Polynomial.C_mul, show (-1 : ℚ) ^ k / ((k : ℚ) + 1) * ((k : ℚ) + 1) = (-1 : ℚ) ^ k by
      field_simp [hk1]]; simp [Polynomial.C_pow]
  have hcast : ((k + 1 : ℕ) : ℚ[X]) = Polynomial.C ((k : ℚ) + 1) := by
    rw [← Polynomial.C_eq_natCast, Nat.cast_add, Nat.cast_one]
  calc Polynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * (((k + 1 : ℕ) : ℚ[X]) * u ^ k * u.derivative)
      = (Polynomial.C ((-1 : ℚ) ^ k / ((k : ℚ) + 1)) * Polynomial.C ((k : ℚ) + 1)) *
          u ^ k * u.derivative := by rw [hcast]; ring
    _ = (-1 : ℚ[X]) ^ k * u ^ k * u.derivative := by rw [hc]
    _ = (-u) ^ k * u.derivative := by rw [neg_pow u k]

private theorem gregory_poly_L_congr (M : ℕ) :
    let L : ℚ[X] :=
      ∑ k ∈ Finset.range (M + 1), Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * Polynomial.X ^ k
    let tZ : ℚ[X] := ∑ j ∈ Finset.Icc 1 M, Polynomial.X ^ j
    Polynomial.X ^ (M + 1) ∣ tZ * L.comp tZ - Polynomial.X * L.comp (-Polynomial.X) := by
  intro L tZ
  have hXtZ : Polynomial.X ∣ tZ :=
    Finset.dvd_sum fun j hj ↦ dvd_pow_self Polynomial.X (by have := (Finset.mem_Icc.mp hj).1; omega)
  have h1XtZ : (1 - Polynomial.X) * (1 + tZ) = 1 - Polynomial.X ^ (M + 1) := by
    rw [show 1 + tZ = ∑ j ∈ Finset.range (M + 1), Polynomial.X ^ j by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]; rfl,
      ← geom_sum_mul_neg Polynomial.X (M + 1)]; ring
  set D : ℚ[X] := tZ * L.comp tZ - Polynomial.X * L.comp (-Polynomial.X)
  have hD_deriv : Polynomial.X ^ M ∣ D.derivative := by
    have hD1 : (tZ * L.comp tZ).derivative =
        tZ.derivative * ∑ k ∈ Finset.range (M + 1), (-tZ) ^ k := by
      rw [show tZ * L.comp tZ =
        ∑ k ∈ Finset.range (M + 1), Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * tZ ^ (k + 1) by
          simp only [L, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
            Polynomial.pow_comp, Polynomial.X_comp, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring, Polynomial.derivative_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [deriv_coeff_pow_succ, mul_comm]
    have hD2 : (Polynomial.X * L.comp (-Polynomial.X)).derivative =
        ∑ k ∈ Finset.range (M + 1), Polynomial.X ^ k := by
      rw [show Polynomial.X * L.comp (-Polynomial.X) = -(∑ k ∈ Finset.range (M + 1),
          Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * (-Polynomial.X) ^ (k + 1)) by
        simp only [L, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring,
        Polynomial.derivative_neg, Polynomial.derivative_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [deriv_coeff_pow_succ, Polynomial.derivative_neg, Polynomial.derivative_X, neg_neg,
          mul_neg, mul_one, neg_neg]
    have hd_rel : (1 - Polynomial.X) * tZ.derivative =
        (1 + tZ) - Polynomial.C ((M + 1 : ℚ)) * Polynomial.X ^ M := by
      have hd := congrArg Polynomial.derivative h1XtZ
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X, zero_sub, Polynomial.derivative_add, Polynomial.derivative_one,
        zero_add, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X_pow, Nat.add_sub_cancel, zero_sub] at hd
      have hd' : -(1 + tZ) + (1 - Polynomial.X) * tZ.derivative =
          -(Polynomial.C ((M + 1 : ℚ)) * Polynomial.X ^ M) := by
        simpa [Nat.cast_add, Nat.cast_one, Polynomial.C_eq_natCast] using hd
      linear_combination hd'
    let S1 : ℚ[X] := ∑ k ∈ Finset.range (M + 1), (-tZ) ^ k
    let S2 : ℚ[X] := ∑ k ∈ Finset.range (M + 1), Polynomial.X ^ k
    have hgeom1 : (1 + tZ) * S1 = 1 - (-tZ) ^ (M + 1) := by
      rw [mul_comm, ← geom_sum_mul_neg (-tZ) (M + 1)]; ring
    have hgeom2 : (1 - Polynomial.X) * S2 = 1 - Polynomial.X ^ (M + 1) := by
      rw [mul_comm, ← geom_sum_mul_neg Polynomial.X (M + 1)]
    have hdiv_prod : Polynomial.X ^ M ∣ (1 - Polynomial.X) * D.derivative := by
      rw [Polynomial.derivative_sub, hD1, hD2, show (1 - Polynomial.X) * (tZ.derivative * S1 - S2) =
        -(Polynomial.C ((M + 1 : ℚ)) * Polynomial.X ^ M * S1) - (-tZ) ^ (M + 1) +
          Polynomial.X ^ (M + 1) by
        rw [mul_sub, ← mul_assoc, hd_rel, sub_mul, hgeom1, hgeom2]; ring]
      exact dvd_add (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
        (dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ M))
          (pow_dvd_pow_of_dvd (dvd_neg.mpr hXtZ) (M + 1))))
        (pow_dvd_pow Polynomial.X (Nat.le_succ M))
    let S : ℚ[X] := ∑ k ∈ Finset.range M, Polynomial.X ^ k
    have hgeomX : S * (1 - Polynomial.X) = 1 - Polynomial.X ^ M := geom_sum_mul_neg Polynomial.X M
    rw [show D.derivative = S * ((1 - Polynomial.X) * D.derivative) +
      Polynomial.X ^ M * D.derivative by rw [← mul_assoc, hgeomX]; ring]
    exact dvd_add (dvd_mul_of_dvd_right hdiv_prod _) (dvd_mul_right _ _)
  rw [Polynomial.X_pow_dvd_iff]; intro m hm
  cases m with
  | zero =>
    have ht0 : tZ.eval 0 = 0 := Polynomial.dvd_iff_isRoot.mp (by simpa using hXtZ)
    simp [D, Polynomial.coeff_zero_eq_eval_zero, ht0]
  | succ m =>
    have hd_coeff := (Polynomial.X_pow_dvd_iff.mp hD_deriv) m (by omega)
    rw [Polynomial.coeff_derivative] at hd_coeff
    exact mul_right_cancel₀ (by positivity : ((m : ℚ) + 1) ≠ 0) (by simpa [mul_comm] using hd_coeff)

private theorem gregory_poly_congruence_step {r : ℕ}
    {GtZ Gneg LtZ Lneg tZ Hneg HtZ : ℚ[X]}
    (h1XtZ : (1 - Polynomial.X) * tZ = Polynomial.X - Polynomial.X ^ (r + 3))
    (hGL_tZ : Polynomial.X ^ (r + 3) ∣ GtZ * LtZ - 1)
    (hGL_neg : Polynomial.X ^ (r + 3) ∣ Gneg * Lneg - 1)
    (hL_congr : Polynomial.X ^ (r + 3) ∣ tZ * LtZ - Polynomial.X * Lneg)
    (hGtZ_eq : GtZ = 1 + Polynomial.C (1 / 2 : ℚ) * tZ + tZ * HtZ +
      Polynomial.C (gregoryCoeff (r + 2)) * tZ ^ (r + 2))
    (hGneg_eq : Gneg = 1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X - Polynomial.X * Hneg +
      Polynomial.C (gregoryCoeff (r + 2)) * (-Polynomial.X) ^ (r + 2))
    (hXtZ : Polynomial.X ∣ tZ) :
    Polynomial.X ^ (r + 1) ∣ HtZ + Hneg := by
  have h1 : Polynomial.X ^ (r + 3) ∣ tZ * Gneg - Polynomial.X * GtZ := by
    rw [show tZ * Gneg - Polynomial.X * GtZ =
      GtZ * (Polynomial.X * (Gneg * Lneg - 1)) - Gneg * (tZ * (GtZ * LtZ - 1)) +
      GtZ * Gneg * (tZ * LtZ - Polynomial.X * Lneg) by ring]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hGL_neg _) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hGL_tZ _) _))
      (dvd_mul_of_dvd_right hL_congr _)
  have h2 : Polynomial.X ^ (r + 3) ∣ Polynomial.X * (Gneg - (1 - Polynomial.X) * GtZ) := by
    rw [show Polynomial.X * (Gneg - (1 - Polynomial.X) * GtZ) =
      (1 - Polynomial.X) * (tZ * Gneg - Polynomial.X * GtZ) + Polynomial.X ^ (r + 3) * Gneg by
        have hmul := congrArg (· * Gneg) h1XtZ; linear_combination -hmul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_right _ _)
  have h3 : Polynomial.X ^ (r + 2) ∣ Gneg - (1 - Polynomial.X) * GtZ := dvd_X_pow_cancel h2
  have hC2 : (1 : ℚ[X]) - 2 * Polynomial.C (1 / 2 : ℚ) = 0 := by
    rw [show (2 : ℚ[X]) = Polynomial.C 2 from rfl, ← Polynomial.C_mul]; norm_num
  have h4 : Polynomial.X ^ (r + 2) ∣ -(Polynomial.X * (HtZ + Hneg)) := by
    rw [show -(Polynomial.X * (HtZ + Hneg)) =
      (Gneg - (1 - Polynomial.X) * GtZ) -
        (Polynomial.C (1 / 2 : ℚ) + HtZ) * Polynomial.X ^ (r + 3) -
      Polynomial.C (gregoryCoeff (r + 2)) * (-Polynomial.X) ^ (r + 2) +
      (1 - Polynomial.X) * Polynomial.C (gregoryCoeff (r + 2)) * tZ ^ (r + 2) by
        rw [hGtZ_eq, hGneg_eq]
        have hmul := congrArg (fun a ↦ (Polynomial.C (1 / 2 : ℚ) + HtZ) * a) h1XtZ
        linear_combination hmul - Polynomial.X * hC2]
    exact dvd_add (dvd_sub (dvd_sub h3
      (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (Nat.le_succ (r + 2))) _))
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_neg.mpr dvd_rfl) (r + 2)) _))
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXtZ (r + 2)) _)
  exact dvd_X_pow_cancel (dvd_neg.mp h4)

private theorem gregory_poly_congruence (r : ℕ) :
    let Hpoly : ℚ[X] := ∑ k ∈ Finset.Icc 1 r, Polynomial.C (gregoryCoeff (k + 1)) * Polynomial.X ^ k
    let tZ : ℚ[X] := ∑ j ∈ Finset.Icc 1 (r + 2), Polynomial.X ^ j
    Polynomial.X ^ (r + 1) ∣ Hpoly.comp tZ + Hpoly.comp (-Polynomial.X) := by
  intro Hpoly tZ
  set G : ℚ[X] := ∑ n ∈ Finset.range (r + 3), Polynomial.C (gregoryCoeff n) * Polynomial.X ^ n
  set L : ℚ[X] :=
    ∑ k ∈ Finset.range (r + 3), Polynomial.C ((-1 : ℚ) ^ k / (k + 1 : ℚ)) * Polynomial.X ^ k
  have hGL : Polynomial.X ^ (r + 3) ∣ G * L - 1 := gregory_poly_GL_dvd (r + 2)
  have hXtZ : Polynomial.X ∣ tZ :=
    Finset.dvd_sum fun j hj ↦ dvd_pow_self Polynomial.X (by have := (Finset.mem_Icc.mp hj).1; omega)
  have hG_decomp : G = 1 + Polynomial.C (1 / 2 : ℚ) * Polynomial.X + Polynomial.X * Hpoly +
      Polynomial.C (gregoryCoeff (r + 2)) * Polynomial.X ^ (r + 2) := by
    rw [show G = (∑ n ∈ Finset.range (r + 2), Polynomial.C (gregoryCoeff n) * Polynomial.X ^ n) +
        Polynomial.C (gregoryCoeff (r + 2)) * Polynomial.X ^ (r + 2) from
      Finset.sum_range_succ _ (r + 2)]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (r + 1)),
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [gregoryCoeff_zero, map_one, pow_zero, mul_one, Nat.zero_add, gregoryCoeff_one,
      pow_one, add_assoc]
    congr 2; rw [Finset.mul_sum, show 1 + 1 = 2 from rfl,
      sum_Icc_pred_bij (a := 2) (b := r + 1) (by omega)
        (fun k ↦ Polynomial.C (gregoryCoeff k) * Polynomial.X ^ k),
      show 2 - 1 = 1 from rfl, show r + 1 - 1 = r from rfl]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  have hGtZ_eq : G.comp tZ = 1 + Polynomial.C (1 / 2 : ℚ) * tZ + tZ * Hpoly.comp tZ +
      Polynomial.C (gregoryCoeff (r + 2)) * tZ ^ (r + 2) := by
    nth_rw 1 [hG_decomp]
    simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp]
  have hGneg_eq : G.comp (-Polynomial.X) = 1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X -
      Polynomial.X * Hpoly.comp (-Polynomial.X) +
      Polynomial.C (gregoryCoeff (r + 2)) * (-Polynomial.X) ^ (r + 2) := by
    nth_rw 1 [hG_decomp]
    simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, sub_eq_add_neg, mul_neg]
  have hGL_tZ : Polynomial.X ^ (r + 3) ∣ G.comp tZ * L.comp tZ - 1 := by
    simpa [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp] using
      dvd_X_pow_comp hGL hXtZ
  have hGL_neg : Polynomial.X ^ (r + 3) ∣ G.comp (-Polynomial.X) * L.comp (-Polynomial.X) - 1 := by
    simpa [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.one_comp] using
      dvd_X_pow_comp hGL (dvd_neg.mpr dvd_rfl)
  have h1XtZ : (1 - Polynomial.X) * tZ = Polynomial.X - Polynomial.X ^ (r + 3) := by
    have hmul : (1 - Polynomial.X) * (1 + tZ) = 1 - Polynomial.X ^ (r + 3) := by
      rw [show 1 + tZ = ∑ j ∈ Finset.range (r + 3), Polynomial.X ^ j by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (r + 2))]; rfl,
        ← geom_sum_mul_neg Polynomial.X (r + 3)]; ring
    linear_combination hmul
  exact gregory_poly_congruence_step h1XtZ hGL_tZ hGL_neg (gregory_poly_L_congr (r + 2))
    hGtZ_eq hGneg_eq hXtZ

private theorem gregory_boundary_diff_vanish {r : ℕ} (hr1 : 1 ≤ r) {p : ℝ[X]}
    (hp : p.natDegree ≤ r) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 r, (gregoryCoeff (k + 1) : ℝ) *
      (fwdDiff (fun t ↦ p.eval t) k (N : ℝ) +
        fwdDiff (fun x ↦ p.eval ((N : ℝ) - x)) k 0) = 0 := by
  let _ := hr1
  let q : ℝ[X] := p.comp (Polynomial.X + Polynomial.C (N : ℝ))
  have hq_deg : q.natDegree ≤ r := Polynomial.natDegree_comp_le.trans
    (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hp)
  let Hpoly : ℚ[X] := ∑ k ∈ Finset.Icc 1 r, Polynomial.C (gregoryCoeff (k + 1)) * Polynomial.X ^ k
  let tZ : ℚ[X] := ∑ j ∈ Finset.Icc 1 (r + 2), Polynomial.X ^ j
  let fQ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hdvdR : Polynomial.X ^ (r + 1) ∣ (Hpoly.comp tZ + Hpoly.comp (-Polynomial.X)).map fQ := by
    simpa only [Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add] using
      Polynomial.map_dvd fQ (gregory_poly_congruence r)
  have hzero := aeval_bwdDiffEnd_eq_zero_of_dvd hdvdR hq_deg
  have htZ_act : ∀ s : ℝ[X], s.natDegree ≤ r →
      Polynomial.aeval bwdDiffEnd (tZ.map fQ) s = shiftDiff (1 : ℝ) s := fun s hs ↦ by
    have h1XtZR : ((1 : ℝ[X]) - Polynomial.X) * (1 + tZ.map fQ) = 1 - Polynomial.X ^ (r + 3) := by
      have h1XtZ : ((1 : ℚ[X]) - Polynomial.X) * (1 + tZ) = 1 - Polynomial.X ^ (r + 3) := by
        rw [show 1 + tZ = ∑ j ∈ Finset.range (r + 3), Polynomial.X ^ j by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (r + 2))]; rfl,
          ← geom_sum_mul_neg Polynomial.X (r + 3)]; ring
      simpa [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.map_pow] using congrArg (Polynomial.map fQ) h1XtZ
    have hstep : Polynomial.aeval bwdDiffEnd ((1 : ℝ[X]) - Polynomial.X)
        (Polynomial.aeval bwdDiffEnd (1 + tZ.map fQ) s) = s := by
      rw [← mul_apply_eq_comp, ← map_mul, h1XtZR, map_sub, map_one, LinearMap.sub_apply,
        one_apply_eq_self, aeval_bwdDiffEnd_eq_zero_of_dvd
          (pow_dvd_pow Polynomial.X (by omega : r + 1 ≤ r + 3)) hs, sub_zero]
    have hbwd_shift : ∀ u : ℝ[X],
        Polynomial.aeval bwdDiffEnd ((1 : ℝ[X]) - Polynomial.X) u = u.comp (Polynomial.X - 1) :=
      fun u ↦ by simp [bwdDiffEnd, shiftDiff, sub_eq_add_neg]
    rw [hbwd_shift] at hstep
    have hcomp := congrArg (·.comp (Polynomial.X + 1)) hstep
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      add_sub_cancel_right, Polynomial.comp_X, map_add, map_one, LinearMap.add_apply,
      one_apply_eq_self] at hcomp
    simpa [shiftDiff] using eq_sub_of_add_eq' hcomp
  have hiter : ∀ m (s : ℝ[X]), s.natDegree ≤ r →
      (Polynomial.aeval bwdDiffEnd (tZ.map fQ) ^ m) s = (shiftDiff (1 : ℝ))^[m] s :=
    fun m s hs ↦ by
      induction m generalizing s with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm s hs,
          htZ_act _ (iterate_shiftDiff_natDegree_le (1 : ℝ) m hs), Function.iterate_succ_apply']
  have hHtZ : Polynomial.aeval bwdDiffEnd ((Hpoly.comp tZ).map fQ) q =
      ∑ k ∈ Finset.Icc 1 r, (gregoryCoeff (k + 1) : ℝ) • ((shiftDiff (1 : ℝ))^[k] q) := by
    simp only [Hpoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, map_sum, LinearMap.coe_sum, Finset.sum_apply,
      map_mul, map_pow, Polynomial.aeval_C]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change (gregoryCoeff (k + 1) : ℝ) • ((Polynomial.aeval bwdDiffEnd (tZ.map fQ) ^ k) q) = _
      rw [hiter k q hq_deg]
  have hHneg : Polynomial.aeval bwdDiffEnd ((Hpoly.comp (-Polynomial.X)).map fQ) q =
      ∑ k ∈ Finset.Icc 1 r, (gregoryCoeff (k + 1) : ℝ) • ((shiftDiff (-1 : ℝ))^[k] q) := by
    simp only [Hpoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X, map_sum,
      LinearMap.coe_sum, Finset.sum_apply, map_mul, map_pow, map_neg, Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change (gregoryCoeff (k + 1) : ℝ) • (((-bwdDiffEnd) ^ k) q) = _
      rw [neg_bwdDiffEnd_pow_apply]
  rw [Polynomial.map_add, map_add, LinearMap.add_apply, hHtZ, hHneg] at hzero
  have hev0 := congrArg (Polynomial.eval 0) hzero
  rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
    Polynomial.eval_zero, ← Finset.sum_add_distrib] at hev0
  have hterm : ∑ k ∈ Finset.Icc 1 r,
      (((gregoryCoeff (k + 1) : ℝ) • ((shiftDiff (1 : ℝ))^[k] q)).eval 0 +
        ((gregoryCoeff (k + 1) : ℝ) • ((shiftDiff (-1 : ℝ))^[k] q)).eval 0) =
      ∑ k ∈ Finset.Icc 1 r, (gregoryCoeff (k + 1) : ℝ) *
        (fwdDiff (fun t ↦ p.eval t) k (N : ℝ) +
          fwdDiff (fun x ↦ p.eval ((N : ℝ) - x)) k 0) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hb := eval_iterate_bwdDiff_neg k q 0; rw [neg_zero] at hb
      rw [Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul, ← mul_add,
        eval_iterate_shiftDiff_one, hb]
      rw [show fwdDiff (fun t ↦ q.eval t) k 0 = fwdDiff (fun t ↦ p.eval t) k (N : ℝ) by
        rw [← eval_iterate_shiftDiff_one, ← eval_iterate_shiftDiff_one,
          iterate_shiftDiff_comp_shift]; simp [Polynomial.eval_comp],
        show fwdDiff (fun t ↦ q.eval (-t)) k 0 = fwdDiff (fun x ↦ p.eval ((N : ℝ) - x)) k 0 by
          refine congrFun (congrArg (fun f ↦ fwdDiff f k) ?_) 0
          ext x; simp [q, Polynomial.eval_comp, sub_eq_add_neg, add_comm]]
  exact hterm.symm.trans hev0

private theorem gregoryEndWeight_poly_exact {r N : ℕ} (hN : 1 ≤ N) (hr : r ≤ N)
    {p : ℝ[X]} (hp : p.natDegree ≤ r) :
    ∑ j : Fin (N + 1), gregoryEndWeight r N j.val * p.eval (j.val : ℝ) =
      ∫ x in (0 : ℝ)..(N : ℝ), p.eval x := by
  rw [sum_gregoryEndWeight_mul hN hr (fun t ↦ p.eval t)]
  by_cases hr0 : r = 0
  · subst hr0; rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]; simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hpanel : ∀ i ∈ Finset.range N, ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), p.eval x =
        ((p.eval (i : ℝ) + p.eval ((i : ℝ) + 1)) / 2) +
          ∑ k ∈ Finset.Icc 1 (r - 1),
            (gregoryCoeff (k + 1) : ℝ) * fwdDiff (fun t ↦ p.eval t) (k + 1) i := by
      intro i _
      let pi : ℝ[X] := p.comp (Polynomial.X + Polynomial.C (i : ℝ))
      have hnewton := newton_poly_expansion r pi (Polynomial.natDegree_comp_le.trans
        (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hp))
      have hs := intervalIntegral.integral_comp_add_right (fun x ↦ p.eval x) (i : ℝ)
        (a := (0 : ℝ)) (b := 1)
      rw [show ∫ x in (i : ℝ)..((i + 1 : ℕ) : ℝ), p.eval x = ∫ u in (0 : ℝ)..1, pi.eval u by
        simpa [pi, Polynomial.eval_comp, Nat.cast_add, Nat.cast_one,
          add_comm (i : ℝ)] using hs.symm]
      have hpi_eval : ∀ u : ℝ, pi.eval u =
          ∑ k ∈ Finset.range (r + 1),
            fwdDiff (fun t ↦ p.eval t) k i * (choosePoly ℝ k).eval u := fun u ↦ by
        conv_lhs => rw [hnewton]
        rw [Polynomial.eval_finsetSum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Polynomial.eval_smul, smul_eq_mul, ← eval_iterate_shiftDiff_one,
            ← eval_iterate_shiftDiff_one, iterate_shiftDiff_comp_shift]; simp [Polynomial.eval_comp]
      simp_rw [hpi_eval]
      rw [intervalIntegral.integral_finsetSum (f := fun k u ↦
          fwdDiff (fun t ↦ p.eval t) k i * (choosePoly ℝ k).eval u) fun k _ ↦
        ((continuous_const.mul (poly_continuous _)).intervalIntegrable _ _)]
      simp_rw [intervalIntegral.integral_const_mul, integral_choosePoly_eq]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos r),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1)]
      simp only [gregoryCoeff_zero, gregoryCoeff_one, Rat.cast_one, mul_one,
        Rat.cast_div, Rat.cast_ofNat]
      rw [show fwdDiff (fun t ↦ p.eval t) 0 i = p.eval (i : ℝ) from rfl,
        show fwdDiff (fun t ↦ p.eval t) 1 i = p.eval ((i : ℝ) + 1) - p.eval (i : ℝ) from rfl,
        show 0 + 1 + 1 = 2 from rfl, sum_Icc_pred_bij (a := 2) (b := r) (by omega)
          (fun k ↦ fwdDiff (fun t ↦ p.eval t) k i * (gregoryCoeff k : ℝ)),
        show 2 - 1 = 1 from rfl, show ∑ j ∈ Finset.Icc 1 (r - 1),
          fwdDiff (fun t ↦ p.eval t) (j + 1) i * (gregoryCoeff (j + 1) : ℝ) =
          ∑ j ∈ Finset.Icc 1 (r - 1),
            (gregoryCoeff (j + 1) : ℝ) * fwdDiff (fun t ↦ p.eval t) (j + 1) i from
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
    have hint_total : ∫ x in (0 : ℝ)..(N : ℝ), p.eval x =
        (∑ i ∈ Finset.range N, (p.eval (i : ℝ) + p.eval ((i : ℝ) + 1)) / 2) +
          ∑ k ∈ Finset.Icc 1 r, (gregoryCoeff (k + 1) : ℝ) *
            (fwdDiff (fun t ↦ p.eval t) k (N : ℝ) - fwdDiff (fun t ↦ p.eval t) k 0) := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := fun x ↦ p.eval x)
        (a := fun i : ℕ ↦ (i : ℝ)) (μ := MeasureTheory.volume) (n := N)
        fun i _ ↦ (poly_continuous p).intervalIntegrable _ _
      simp only [Nat.cast_zero] at hadj
      rw [← hadj, Finset.sum_congr rfl hpanel, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      have htel : ∑ k ∈ Finset.Icc 1 (r - 1), ∑ i ∈ Finset.range N,
          (gregoryCoeff (k + 1) : ℝ) * fwdDiff (fun t ↦ p.eval t) (k + 1) i =
          ∑ k ∈ Finset.Icc 1 (r - 1), (gregoryCoeff (k + 1) : ℝ) *
            (fwdDiff (fun t ↦ p.eval t) k (N : ℝ) - fwdDiff (fun t ↦ p.eval t) k 0) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.mul_sum]; congr 1
          have hsub : ∀ i ∈ Finset.range N, fwdDiff (fun t ↦ p.eval t) (k + 1) i =
              fwdDiff (fun t ↦ p.eval t) k ((i + 1 : ℕ) : ℝ) -
                fwdDiff (fun t ↦ p.eval t) k (i : ℝ) := fun i _ ↦ by
            rw [fwdDiff]; simp [Nat.cast_add, Nat.cast_one]
          rw [Finset.sum_congr rfl hsub,
            Finset.sum_range_sub (fun i ↦ fwdDiff (fun t ↦ p.eval t) k (i : ℝ)) N, Nat.cast_zero]
      rw [htel, show Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) from by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp; omega)]
      have hr_zero : fwdDiff (fun t ↦ p.eval t) r (N : ℝ) - fwdDiff (fun t ↦ p.eval t) r 0 = 0 := by
        rw [← eval_iterate_shiftDiff_one, ← eval_iterate_shiftDiff_one]
        have hlt : ((shiftDiff (1 : ℝ))^[r] p).natDegree = 0 := by
          by_contra hr_pos
          have h0 := iterate_shiftDiff_eq_zero (1 : ℝ) (r + 1) p (by omega)
          rw [Function.iterate_succ_apply'] at h0
          have hdeg_le := iterate_shiftDiff_natDegree_le (1 : ℝ) r (r := r) hp
          have hd1 := natDegree_shiftDiff_lt (c := (1 : ℝ)) (Nat.pos_of_ne_zero hr_pos)
          rw [h0, Polynomial.natDegree_zero] at hd1
          have hconst : ∃ c, (shiftDiff (1 : ℝ))^[r] p = Polynomial.C c := by
            have hstep : shiftDiff (1 : ℝ) ((shiftDiff (1 : ℝ))^[r] p) = 0 := h0
            exact ⟨_, eq_C_of_comp_X_add_one_eq (by simpa [shiftDiff, sub_eq_zero] using hstep)⟩
          obtain ⟨c, hc⟩ := hconst
          rw [hc, Polynomial.natDegree_C] at hr_pos; exact hr_pos rfl
        rw [Polynomial.eq_C_of_natDegree_eq_zero hlt]; simp
      rw [hr_zero, mul_zero, zero_add]
    rw [hint_total]; congr 1
    have hvan := gregory_boundary_diff_vanish hr1 hp N
    refine sub_eq_zero.mp ?_
    rw [← Finset.sum_sub_distrib, show ∑ k ∈ Finset.Icc 1 r,
        ((-↑(gregoryCoeff (k + 1)) : ℝ) *
          (fwdDiff (fun t ↦ p.eval t) k 0 + fwdDiff (fun x ↦ p.eval (↑N - x)) k 0) -
        (↑(gregoryCoeff (k + 1)) : ℝ) *
          (fwdDiff (fun t ↦ p.eval t) k ↑N - fwdDiff (fun t ↦ p.eval t) k 0)) =
        -(∑ k ∈ Finset.Icc 1 r, (↑(gregoryCoeff (k + 1)) : ℝ) *
          (fwdDiff (fun t ↦ p.eval t) k ↑N + fwdDiff (fun x ↦ p.eval (↑N - x)) k 0)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hvan, neg_zero]

/-! ### Minimal-node Gregory weights and exact order `2..9` tables -/

/-- Minimal-node classical Gregory weights on `0..(2p - 3)` with `r = p - 2` endpoint terms. -/
noncomputable def gregoryWeight (p j : ℕ) : ℝ := gregoryEndWeight (p - 2) (2 * p - 3) j

theorem gregoryWeight_def (p j : ℕ) :
    gregoryWeight p j = gregoryEndWeight (p - 2) (2 * p - 3) j := rfl

@[simp, grind =] theorem gregoryWeight_of_lt {p j : ℕ} (hp : p < 2) : gregoryWeight p j = 0 := by
  simp [gregoryWeight, show 2 * p - 3 = 0 by omega]

@[simp, grind =]
theorem gregoryWeight_of_gt {p j : ℕ} (hj : 2 * p - 3 < j) : gregoryWeight p j = 0 := by
  simp [gregoryWeight, hj]

/-- Reflection symmetry of minimal-node Gregory weights for `2 ≤ p` and `j ≤ 2 * p - 3`. -/
theorem gregoryWeight_symm {p j : ℕ} (_hp : 2 ≤ p) (hj : j ≤ 2 * p - 3) :
    gregoryWeight p (2 * p - 3 - j) = gregoryWeight p j :=
  gregoryEndWeight_symm (p - 2) (2 * p - 3) j hj

/-- The minimal-node Gregory weights for any `p ≥ 2` sum to `2 * p - 3`. -/
theorem sum_gregoryWeight_eq {p : ℕ} (hp : 2 ≤ p) :
    ∑ j : Fin (2 * p - 2), gregoryWeight p j.val = (2 * p - 3 : ℝ) := by
  have hcast : 2 * p - 2 = (2 * p - 3) + 1 := by omega
  have hsum : ∑ j : Fin (2 * p - 2), gregoryWeight p j.val =
      ∑ j : Fin ((2 * p - 3) + 1), gregoryEndWeight (p - 2) (2 * p - 3) j.val * 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ gregoryWeight p j),
      Fin.sum_univ_eq_sum_range (fun j ↦ gregoryEndWeight (p - 2) (2 * p - 3) j * 1), hcast]
    simp [gregoryWeight]
  rw [hsum, sum_gregoryEndWeight_mul (by omega) (by omega) (fun _ ↦ 1)]
  have hsum0 : ∑ k ∈ Finset.Icc 1 (p - 2), (-↑(gregoryCoeff (k + 1)) : ℝ) *
      (fwdDiff (fun _ ↦ (1 : ℝ)) k 0 + fwdDiff (fun _ ↦ (1 : ℝ)) k 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [fwdDiff_const 1 (Finset.mem_Icc.mp hk).1 0]
  rw [hsum0, add_zero]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega)]; push_cast; norm_num

private theorem gregoryWeight_eq_left {p j : ℕ} (hp : 2 ≤ p) (hj : j ≤ p - 2) :
    gregoryWeight p j =
      (if j = 0 then (1 / 2 : ℝ) else 1) +
        ∑ k : Fin (p - 2),
          if j ≤ k.val + 1 then
            (-gregoryCoeff (k.val + 2) : ℝ) * (-1 : ℝ) ^ (k.val + 1 - j) *
              (Nat.choose (k.val + 1) j : ℝ)
          else 0 := by
  have hN0 : 2 * p - 3 ≠ 0 := by omega
  have hjN : ¬ 2 * p - 3 < j := by omega
  have hj_lt : j ≠ 2 * p - 3 := by omega
  have hright : ∑ k ∈ Finset.Icc 1 (p - 2),
      (if 2 * p - 3 - j ≤ k then (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - (2 * p - 3 - j)) *
        (Nat.choose k (2 * p - 3 - j) : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have := (Finset.mem_Icc.mp hk).2; simp [show ¬ 2 * p - 3 - j ≤ k by omega]
  have hleft : ∑ k ∈ Finset.Icc 1 (p - 2),
      (if j ≤ k then (-gregoryCoeff (k + 1) : ℝ) * (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)
      else 0) =
      ∑ k : Fin (p - 2),
        if j ≤ k.val + 1 then
          (-gregoryCoeff (k.val + 2) : ℝ) * (-1 : ℝ) ^ (k.val + 1 - j) * (Nat.choose (k.val +
            1) j : ℝ)
        else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ if j ≤ k + 1 then
      (-gregoryCoeff (k + 2) : ℝ) * (-1 : ℝ) ^ (k + 1 - j) * (Nat.choose (k + 1) j : ℝ) else 0)]
    exact Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩,
        by omega⟩)
      (fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        rw [Nat.sub_add_cancel (by omega), show k - 1 + 2 = k + 1 by omega])
  simp only [gregoryWeight, gregoryEndWeight, hN0, hjN, or_self, ↓reduceIte, hj_lt, or_false,
    hright, add_zero, hleft]

/-- Exact left-half Gregory weights for order `p = 2`: `![1 / 2]`. -/
theorem gregoryWeight_table_two :
    (fun j : Fin 1 ↦ gregoryWeight 2 j.val) = ![(1 / 2 : ℝ)] := by
  ext j; fin_cases j; simp [gregoryWeight_eq_left]
/-- Exact left-half Gregory weights for order `p = 3`: `![5 / 12, 13 / 12]`. -/
theorem gregoryWeight_table_three :
    (fun j : Fin 2 ↦ gregoryWeight 3 j.val) = ![(5 / 12 : ℝ), 13 / 12] := by
  ext j; fin_cases j <;> simp [gregoryWeight_eq_left] <;> norm_num
/-- Exact left-half Gregory weights for order `p = 4`: `![3 / 8, 7 / 6, 23 / 24]`. -/
theorem gregoryWeight_table_four :
    (fun j : Fin 3 ↦ gregoryWeight 4 j.val) = ![(3 / 8 : ℝ), 7 / 6, 23 / 24] := by
  ext j; fin_cases j <;> simp [gregoryWeight_eq_left, Fin.sum_univ_two] <;> norm_num
/-- Exact left-half Gregory weights for order `p = 5`. -/
theorem gregoryWeight_table_five :
    (fun j : Fin 4 ↦ gregoryWeight 5 j.val) =
      ![(251 / 720 : ℝ), 299 / 240, 211 / 240, 739 / 720] := by
  ext j; fin_cases j <;> simp [gregoryWeight_eq_left, Fin.sum_univ_three] <;> norm_num
/-- Exact left-half Gregory weights for order `p = 6`. -/
theorem gregoryWeight_table_six :
    (fun j : Fin 5 ↦ gregoryWeight 6 j.val) =
      ![(95 / 288 : ℝ), 317 / 240, 23 / 30, 793 / 720, 157 / 160] := by
  ext j; fin_cases j <;>
    simp [gregoryWeight_eq_left, Fin.sum_univ_four, Nat.choose_succ_succ] <;> norm_num
/-- Exact left-half Gregory weights for order `p = 7`. -/
theorem gregoryWeight_table_seven :
    (fun j : Fin 6 ↦ gregoryWeight 7 j.val) =
      ![(19087 / 60480 : ℝ), 84199 / 60480, 18869 / 30240, 37621 / 30240,
        55031 / 60480, 61343 / 60480] := by
  ext j; fin_cases j <;>
    simp [gregoryWeight_eq_left, Fin.sum_univ_five, Nat.choose_succ_succ] <;> norm_num
/-- Exact left-half Gregory weights for order `p = 8`. -/
theorem gregoryWeight_table_eight :
    (fun j : Fin 7 ↦ gregoryWeight 8 j.val) = ![(5257 / 17280 : ℝ), 22081 / 15120, 54851 / 120960,
      103 / 70, 89437 / 120960, 16367 / 15120, 23917 / 24192] := by
  ext j; fin_cases j <;>
    simp [gregoryWeight_eq_left, Fin.sum_univ_six, Nat.choose_succ_succ] <;> norm_num
/-- Exact left-half Gregory weights for order `p = 9`. -/
theorem gregoryWeight_table_nine :
    (fun j : Fin 8 ↦ gregoryWeight 9 j.val) = ![(1070017 / 3628800 : ℝ), 5537111 / 3628800,
      103613 / 403200, 261115 / 145152, 298951 / 725760, 515677 / 403200, 3349879 / 3628800,
      3662753 / 3628800] := by
  ext j; fin_cases j <;>
    simp [gregoryWeight_eq_left, Fin.sum_univ_seven, Nat.choose_succ_succ] <;> norm_num

/-! ### Unit-interval Gregory quadrature rules, exactness, and positivity threshold -/

/-- Reindexes an `m`-point unit quadrature rule to an `n`-point unit quadrature rule along an
equality `m = n`. -/
def UnitRule.cast {m n : ℕ} (h : m = n) (Q : UnitRule m) : UnitRule n where
  nodes j := Q.nodes (j.cast h.symm)
  weights j := Q.weights (j.cast h.symm)
theorem UnitRule.cast_def {m n : ℕ} (h : m = n) (Q : UnitRule m) :
    Q.cast h = ⟨fun j ↦ Q.nodes (j.cast h.symm), fun j ↦ Q.weights (j.cast h.symm)⟩ := rfl
@[simp, grind =] theorem UnitRule.cast_nodes {m n : ℕ} (h : m = n) (Q : UnitRule m) (j : Fin n) :
    (Q.cast h).nodes j = Q.nodes (j.cast h.symm) := rfl
@[simp, grind =] theorem UnitRule.cast_weights {m n : ℕ} (h : m = n) (Q : UnitRule m) (j : Fin n) :
    (Q.cast h).weights j = Q.weights (j.cast h.symm) := rfl

/-- The `(2p - 2)`-point minimal-node Gregory unit quadrature rule on `[0, 1]` for order
`p ≥ 2`, with equidistant nodes `j / (2p - 3)` and normalized weights
`gregoryWeight p j / (2p - 3)`. -/
noncomputable def gregoryUnitRule (p : ℕ) (_hp : 2 ≤ p) : UnitRule (2 * p - 2) where
  nodes j := (j.val : ℝ) / ((2 * p - 3 : ℕ) : ℝ)
  weights j := gregoryWeight p j.val / ((2 * p - 3 : ℕ) : ℝ)
theorem gregoryUnitRule_def (p : ℕ) (hp : 2 ≤ p) :
    gregoryUnitRule p hp =
      ⟨fun j ↦ (j.val : ℝ) / ((2 * p - 3 : ℕ) : ℝ),
        fun j ↦ gregoryWeight p j.val / ((2 * p - 3 : ℕ) : ℝ)⟩ := rfl
@[simp, grind =] theorem gregoryUnitRule_nodes (p : ℕ) (hp : 2 ≤ p) (j : Fin (2 * p - 2)) :
    (gregoryUnitRule p hp).nodes j = (j.val : ℝ) / ((2 * p - 3 : ℕ) : ℝ) := rfl
@[simp, grind =] theorem gregoryUnitRule_weights (p : ℕ) (hp : 2 ≤ p) (j : Fin (2 * p - 2)) :
    (gregoryUnitRule p hp).weights j = gregoryWeight p j.val / ((2 * p - 3 : ℕ) : ℝ) := rfl
/-- The cast nodes of `gregoryUnitRule p hp` coincide with `equidistantUnitNodes (2 * p - 3)`. -/
theorem gregoryUnitRule_cast_nodes (p : ℕ) (hp : 2 ≤ p) :
    ((gregoryUnitRule p hp).cast (show 2 * p - 2 = (2 * p - 3) + 1 by omega)).nodes =
      equidistantUnitNodes (2 * p - 3) := by
  ext j; simp [equidistantUnitNodes_apply, show 2 * p - 3 ≠ 0 by omega]
/-- Every node of `gregoryUnitRule p hp` (`2 ≤ p`) lies in `[0, 1]`. -/
theorem isInUnitInterval_gregoryUnitRule (p : ℕ) (hp : 2 ≤ p) :
    (gregoryUnitRule p hp).IsInUnitInterval := by
  intro j; have hmem := equidistantUnitNodes_mem_Icc (2 * p - 3) ⟨j.val, by omega⟩
  rw [← gregoryUnitRule_cast_nodes p hp] at hmem; simpa using hmem
/-- For every `p ≥ 2`, `gregoryUnitRule p hp` is of Lobatto type (`nodes 0 = 0`, `nodes last = 1`).
-/
theorem isLobatto_gregoryUnitRule (p : ℕ) (hp : 2 ≤ p) :
    ((gregoryUnitRule p hp).cast (show 2 * p - 2 = (2 * p - 3) + 1 by omega)).IsLobatto := by
  rw [UnitRule.isLobatto_iff, gregoryUnitRule_cast_nodes]
  exact ⟨equidistantUnitNodes_zero (2 * p - 3), equidistantUnitNodes_last (by omega)⟩

private theorem isExactOfDegree_succ_of_symm {n m : ℕ} {Q : UnitRule n}
    (hsymm_nodes : ∀ j : Fin n, Q.nodes j.rev = 1 - Q.nodes j)
    (hsymm_weights : ∀ j : Fin n, Q.weights j.rev = Q.weights j)
    (hQ : Q.IsExactOfDegree (2 * m)) :
    Q.IsExactOfDegree (2 * m + 1) := by
  intro p hp
  set c : ℝ := p.coeff (2 * m + 1)
  let q : ℝ[X] := (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ (2 * m + 1)
  let r : ℝ[X] := p - Polynomial.C c * q
  have hq_monic : q.Monic := (Polynomial.monic_X_sub_C _).pow (2 * m + 1)
  have hq_deg : q.natDegree = 2 * m + 1 := by simp [q, Polynomial.natDegree_pow]
  have hr_deg : r.natDegree ≤ 2 * m := by
    have hr_le : r.natDegree ≤ 2 * m + 1 := (Polynomial.natDegree_sub_le _ _).trans
      (max_le hp ((Polynomial.natDegree_C_mul_le _ _).trans hq_deg.le))
    have hrc : r.coeff (2 * m + 1) = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hq_deg, hq_monic.coeff_natDegree,
        mul_one, hq_deg, sub_self]
    rcases Nat.eq_or_lt_of_le hr_le with heq | hlt
    · exfalso
      by_cases hr0 : r = 0
      · simp [hr0] at heq
      · exact (Polynomial.leadingCoeff_ne_zero.mpr hr0) (by simpa [← heq] using hrc)
    · exact Nat.lt_succ_iff.mp hlt
  have hq_odd : ∀ t : ℝ, q.eval (1 - t) = -q.eval t := fun t ↦ by
    simp only [q, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [show 1 - t - 1 / 2 = -(t - 1 / 2) by ring, Odd.neg_pow ⟨m, rfl⟩]
  have hq_int : ∫ t in (0 : ℝ)..1, q.eval t = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ q.eval t) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self, hq_odd, intervalIntegral.integral_neg] at hcomp; linarith
  have hq_quad : Q.eval (fun t ↦ q.eval t) = 0 := by
    have hev : Q.eval (fun t ↦ q.eval t) = -Q.eval (fun t ↦ q.eval t) := by
      conv_lhs => rw [UnitRule.eval_apply, ← Equiv.sum_comp Fin.revPerm]
      simp_rw [Fin.revPerm_apply, hsymm_weights, hsymm_nodes, hq_odd, smul_eq_mul, mul_neg,
        Finset.sum_neg_distrib]
      simp [UnitRule.eval_apply]
    linarith
  have hp_split : ∀ t : ℝ, p.eval t = c * q.eval t + r.eval t := fun t ↦ by simp [r]
  calc Q.eval (fun t ↦ p.eval t)
      = Q.eval (fun t ↦ c * q.eval t + r.eval t) := Q.eval_congr fun _ ↦ hp_split _
    _ = c * Q.eval (fun t ↦ q.eval t) + Q.eval (fun t ↦ r.eval t) := by
        rw [Q.eval_add, show Q.eval (fun t ↦ c * q.eval t) = c * Q.eval (fun t ↦ q.eval t) from
          Q.eval_smul c _]
    _ = ∫ t in (0 : ℝ)..1, r.eval t := by rw [hq_quad, mul_zero, zero_add, hQ r hr_deg]
    _ = ∫ t in (0 : ℝ)..1, p.eval t := by
        simp_rw [hp_split]
        rw [intervalIntegral.integral_add (f := fun t ↦ c * q.eval t) (g := fun t ↦ r.eval t)
          ((continuous_const.mul (poly_continuous q)).intervalIntegrable _ _)
          ((poly_continuous r).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          hq_int, mul_zero, zero_add]

private theorem gregoryUnitRule_symm (p : ℕ) (hp : 2 ≤ p) (j : Fin (2 * p - 2)) :
    (gregoryUnitRule p hp).nodes j.rev = 1 - (gregoryUnitRule p hp).nodes j ∧
      (gregoryUnitRule p hp).weights j.rev = (gregoryUnitRule p hp).weights j := by
  have hjN : j.val ≤ 2 * p - 3 := by omega
  have hrev : j.rev.val = 2 * p - 3 - j.val := by simp [Fin.val_rev]; omega
  have hN0 : ((2 * p - 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact ⟨by simp only [gregoryUnitRule_nodes, hrev, Nat.cast_sub hjN]; field_simp [hN0],
    by simp only [gregoryUnitRule_weights, hrev, gregoryWeight_symm hp hjN]⟩

/-- **Sharp polynomial exactness of minimal-node Gregory quadrature**: for every `p ≥ 2`,
`gregoryUnitRule p hp` is exact of degree `2 * (p / 2) - 1`. -/
theorem isExactOfDegree_gregoryUnitRule (p : ℕ) (hp : 2 ≤ p) :
    (gregoryUnitRule p hp).IsExactOfDegree (2 * (p / 2) - 1) := by
  have hN1 : 1 ≤ 2 * p - 3 := by omega
  have hrN : p - 2 ≤ 2 * p - 3 := by omega
  have hN_pos : (0 : ℝ) < ((2 * p - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexact_r : (gregoryUnitRule p hp).IsExactOfDegree (p - 2) := by
    intro q hq; let N : ℕ := 2 * p - 3
    let qN : ℝ[X] := q.comp (Polynomial.C ((N : ℝ)⁻¹) * Polynomial.X)
    have hqN_deg : qN.natDegree ≤ p - 2 := Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans
        Polynomial.natDegree_X_le)).trans (by simpa using hq))
    have hqN_exact := gregoryEndWeight_poly_exact hN1 hrN hqN_deg
    have hsum : (gregoryUnitRule p hp).eval (fun t ↦ q.eval t) =
        (N : ℝ)⁻¹ * ∑ j : Fin (N + 1), gregoryEndWeight (p - 2) N j.val * qN.eval (j.val : ℝ) := by
      rw [UnitRule.eval_apply]
      simp only [gregoryUnitRule_nodes, gregoryUnitRule_weights, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
          gregoryWeight p j / ((N : ℕ) : ℝ) * q.eval ((j : ℝ) / ((N : ℕ) : ℝ))),
        Fin.sum_univ_eq_sum_range (fun j ↦ gregoryEndWeight (p - 2) N j * qN.eval (j : ℝ)),
        show 2 * p - 2 = N + 1 by dsimp [N]; omega, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [gregoryWeight, qN, Polynomial.eval_comp, div_eq_inv_mul]; ring
    have hint : ∫ x in (0 : ℝ)..(N : ℝ), qN.eval x = (N : ℝ) * ∫ t in (0 : ℝ)..1, q.eval t := by
      have hsub := intervalIntegral.integral_comp_mul_left (fun t ↦ q.eval t)
        (a := (0 : ℝ)) (b := (N : ℝ)) (inv_ne_zero hN_pos.ne')
      simp only [mul_zero, smul_eq_mul, inv_inv] at hsub
      rw [inv_mul_cancel₀ hN_pos.ne'] at hsub; simpa [qN, Polynomial.eval_comp] using hsub
    rw [hsum, hqN_exact, hint, inv_mul_cancel_left₀ hN_pos.ne']
  rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show 2 * ((m + m) / 2) - 1 = 2 * (m - 1) + 1 by omega]
    exact isExactOfDegree_succ_of_symm (fun j ↦ (gregoryUnitRule_symm (m + m) hp j).1)
      (fun j ↦ (gregoryUnitRule_symm (m + m) hp j).2)
      ((show m + m - 2 = 2 * (m - 1) by omega) ▸ hexact_r)
  · simpa [show 2 * ((2 * m + 1) / 2) - 1 = 2 * m + 1 - 2 by omega] using hexact_r

/-- Every minimal-node Gregory rule `gregoryUnitRule p hp` (`p ≥ 2`) is exact of degree at least
`1`. -/
theorem isExactOfDegree_gregoryUnitRule_one (p : ℕ) (hp : 2 ≤ p) :
    (gregoryUnitRule p hp).IsExactOfDegree 1 :=
  (isExactOfDegree_gregoryUnitRule p hp).mono (by omega)

/-- Exactness degrees for minimal-node Gregory rules of orders `2 ≤ p ≤ 9`
(`1` for `p = 2, 3`; `3` for `p = 4, 5`; `5` for `p = 6, 7`; `7` for `p = 8, 9`). -/
theorem isExactOfDegree_gregoryUnitRule_le_nine {p : ℕ} (hp2 : 2 ≤ p) (_hp9 : p ≤ 9) :
    (gregoryUnitRule p hp2).IsExactOfDegree (2 * (p / 2) - 1) :=
  isExactOfDegree_gregoryUnitRule p hp2

/-- Smooth Banach-space quadrature error estimate for `gregoryUnitRule p hp` (`p ≥ 2`): for
`dt > 0` and `f ∈ C^{2(p/2)}([t₀, t₀ + dt], E)` with `‖f^{(2(p/2))}‖ ≤ B`, the quadrature error
is at most `(1 + Q.weightNorm) * B / (2(p/2))! * dt ^ (2(p/2) + 1)`. -/
theorem norm_integral_sub_evalInterval_gregoryUnitRule_le {p : ℕ} (hp : 2 ≤ p)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f : ℝ → E}
    (hf : ContDiffOn ℝ (((2 * (p / 2) - 1) + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin ((2 * (p / 2) - 1) + 1) f (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖(∫ t in t₀..(t₀ + dt), f t) - (gregoryUnitRule p hp).evalInterval t₀ dt f‖ ≤
      (1 + (gregoryUnitRule p hp).weightNorm) * B /
        (((2 * (p / 2) - 1) + 1).factorial : ℝ) * dt ^ ((2 * (p / 2) - 1) + 2) :=
  UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
    (isInUnitInterval_gregoryUnitRule p hp) (isExactOfDegree_gregoryUnitRule p hp) hdt
    (by simpa [Nat.cast_add, Nat.cast_one] using hf) hB

private theorem pos_of_eq_vec {m : ℕ} {f v : Fin m → ℝ} (heq : f = v) (hpos : ∀ i, 0 < v i)
    (j : Fin m) : 0 < f j := heq ▸ hpos j

private theorem gregoryWeight_pos_left {p j : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) (hj : j ≤ p - 2) :
    0 < gregoryWeight p j := by
  have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pos_of_eq_vec gregoryWeight_table_two (fun i ↦ by fin_cases i; norm_num) ⟨j, by omega⟩
  · exact pos_of_eq_vec gregoryWeight_table_three
      (fun i ↦ by fin_cases i <;> norm_num) ⟨j, by omega⟩
  · exact pos_of_eq_vec gregoryWeight_table_four
      (fun i ↦ by fin_cases i <;> norm_num) ⟨j, by omega⟩
  · exact pos_of_eq_vec gregoryWeight_table_five
      (fun i ↦ by fin_cases i <;> norm_num) ⟨j, by omega⟩
  · exact pos_of_eq_vec gregoryWeight_table_six
      (fun i ↦ by fin_cases i <;> norm_num) ⟨j, by omega⟩
  · exact pos_of_eq_vec gregoryWeight_table_seven
      (fun i ↦ by fin_cases i <;> norm_num) ⟨j, by omega⟩
  · exact pos_of_eq_vec gregoryWeight_table_eight
      (fun i ↦ by fin_cases i <;> norm_num) ⟨j, by omega⟩
  · exact pos_of_eq_vec gregoryWeight_table_nine
      (fun i ↦ by fin_cases i <;> norm_num) ⟨j, by omega⟩

/-- **Strict weight positivity for orders `2 ≤ p ≤ 9`**: every weight of `gregoryUnitRule p hp2`
is strictly positive. -/
theorem isPositive_gregoryUnitRule {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) :
    (gregoryUnitRule p hp2).IsPositive := by
  intro j
  rw [gregoryUnitRule_weights]
  refine div_pos ?_ (Nat.cast_pos.mpr (by omega))
  by_cases hj : j.val ≤ p - 2
  · exact gregoryWeight_pos_left hp2 hp9 hj
  · rw [← gregoryWeight_symm hp2 (by omega : j.val ≤ 2 * p - 3)]
    exact gregoryWeight_pos_left hp2 hp9 (by omega)

/-- For `2 ≤ p ≤ 9`, the `ℓ¹` weight norm of `gregoryUnitRule p hp2` equals `1`. -/
theorem weightNorm_gregoryUnitRule_of_le_nine {p : ℕ} (hp2 : 2 ≤ p) (hp9 : p ≤ 9) :
    (gregoryUnitRule p hp2).weightNorm = 1 := by
  rw [UnitRule.weightNorm_apply, Finset.sum_congr rfl fun j _ ↦
    abs_of_pos (isPositive_gregoryUnitRule hp2 hp9 j),
    (isExactOfDegree_gregoryUnitRule p hp2).sum_weights]

private theorem gregoryWeight_four_succ_lt {p : ℕ} (hp : 6 ≤ p) :
    gregoryWeight (p + 1) 4 < gregoryWeight p 4 := by
  rw [gregoryWeight_eq_left (by omega) (by omega), gregoryWeight_eq_left (by omega) (by omega),
    Fin.sum_univ_eq_sum_range (fun k ↦ if 4 ≤ k + 1 then
      (-↑(gregoryCoeff (k + 2)) : ℝ) * (-1 : ℝ) ^ (k + 1 - 4) * ↑((k + 1).choose 4) else 0),
    Fin.sum_univ_eq_sum_range (fun k ↦ if 4 ≤ k + 1 then
      (-↑(gregoryCoeff (k + 2)) : ℝ) * (-1 : ℝ) ^ (k + 1 - 4) * ↑((k + 1).choose 4) else 0),
    show p + 1 - 2 = (p - 2) + 1 by omega, Finset.sum_range_succ]
  have h4le : 4 ≤ (p - 2) + 1 := by omega
  have hpow : (-1 : ℝ) ^ ((p - 2) + 1 - 4) = (-1 : ℝ) ^ (p - 1) := by
    calc (-1 : ℝ) ^ ((p - 2) + 1 - 4)
        = (-1 : ℝ) ^ ((p - 2) + 1 - 4) * (-1 : ℝ) ^ 4 := by norm_num
      _ = (-1 : ℝ) ^ (((p - 2) + 1 - 4) + 4) := (pow_add (-1 : ℝ) _ 4).symm
      _ = (-1 : ℝ) ^ (p - 1) := by rw [show (p - 2) + 1 - 4 + 4 = p - 1 by omega]
  have hterm_neg : (if 4 ≤ (p - 2) + 1 then
      (-↑(gregoryCoeff ((p - 2) + 2)) : ℝ) * (-1 : ℝ) ^ ((p - 2) + 1 - 4) *
        (Nat.choose ((p - 2) + 1) 4 : ℝ) else 0) < 0 := by
    simp only [h4le, ↓reduceIte, show (p - 2) + 2 = p by omega, hpow]
    have halt := gregoryCoeff_alternating_pos_real (n := p) (by omega)
    have hch : (0 : ℝ) < (Nat.choose ((p - 2) + 1) 4 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h4le)
    nlinarith
  linarith

private theorem gregoryWeight_ten_four : gregoryWeight 10 4 = -797 / 5670 := by
  rw [gregoryWeight_eq_left (by decide) (by decide)]
  simp [Fin.sum_univ_eight, Nat.choose_succ_succ]; norm_num

/-- **Positivity breakdown threshold (`p ≥ 10`)**: for every `p ≥ 10`, the fifth Gregory weight
`gregoryWeight p 4` is strictly negative. -/
theorem gregoryWeight_four_neg_of_ge_ten {p : ℕ} (hp : 10 ≤ p) : gregoryWeight p 4 < 0 := by
  induction p, hp using Nat.le_induction with
  | base => rw [gregoryWeight_ten_four]; norm_num
  | succ k hk ih => exact (gregoryWeight_four_succ_lt (by omega)).trans ih

/-- **Failure of positivity for all orders `p ≥ 10`**: for every `p ≥ 10`, `gregoryUnitRule` is not
positive. -/
theorem not_isPositive_gregoryUnitRule_of_ge_ten {p : ℕ} (hp : 10 ≤ p) :
    ¬ (gregoryUnitRule p (by omega)).IsPositive := by
  rw [UnitRule.isPositive_iff]; push Not; refine ⟨⟨4, by omega⟩, ?_⟩
  rw [gregoryUnitRule_weights]
  exact div_nonpos_of_nonpos_of_nonneg (gregoryWeight_four_neg_of_ge_ten hp).le
    (Nat.cast_pos.mpr (by omega : 0 < 2 * p - 3)).le

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness: the fourth-order (`6`-node) Gregory rule is positive. -/
theorem isPositive_gregoryUnitRule_four : (gregoryUnitRule 4 (by decide)).IsPositive :=
  isPositive_gregoryUnitRule (by decide) (by decide)
/-- Negative non-vacuity witness: the tenth-order (`18`-node) Gregory rule is not positive. -/
theorem not_isPositive_gregoryUnitRule_ten : ¬ (gregoryUnitRule 10 (by decide)).IsPositive :=
  not_isPositive_gregoryUnitRule_of_ge_ten le_rfl
/-- Exactness-degree sharpness witness: the third-order (`4`-node) Gregory rule is exact of degree
`1` (`2 * (3 / 2) - 1 = 1`), not degree `2`. -/
theorem not_isExactOfDegree_two_gregoryUnitRule_three :
    ¬ (gregoryUnitRule 3 (by decide)).IsExactOfDegree 2 := by
  intro h; have h2 := h.eval_pow (k := 2) le_rfl; rw [UnitRule.eval_apply] at h2
  have w0 : gregoryWeight 3 0 = 5 / 12 := by simpa using congrFun gregoryWeight_table_three 0
  have w1 : gregoryWeight 3 1 = 13 / 12 := by simpa using congrFun gregoryWeight_table_three 1
  have w2 : gregoryWeight 3 2 = 13 / 12 := by
    simpa [show 2 * 3 - 3 - 1 = 2 by rfl] using
      (gregoryWeight_symm (p := 3) (j := 1) (by decide) (by decide)).trans w1
  have w3 : gregoryWeight 3 3 = 5 / 12 := by
    simpa [show 2 * 3 - 3 - 0 = 3 by rfl] using
      (gregoryWeight_symm (p := 3) (j := 0) (by decide) (by decide)).trans w0
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd,
    gregoryUnitRule_nodes, gregoryUnitRule_weights, smul_eq_mul, Fin.sum_univ_zero, add_zero] at h2
  rw [w0, w1, w2, w3] at h2; norm_num at h2

end Quadrature
