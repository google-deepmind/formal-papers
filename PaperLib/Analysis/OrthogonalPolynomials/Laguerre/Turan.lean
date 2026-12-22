module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import PaperLib.Analysis.Polynomial.LaguerreInequality
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Laguerre Generating Series, Skovgaard's Turán Identity, and Szegő's Inequality

Formal and real-analytic generating series, Skovgaard's characteristic-zero sum-of-squares Turán
expansion, and Szegő's normalized Turán inequality for `Polynomial.genLaguerre`:

1. **Generating series**: formal negative-binomial series `Polynomial.genLaguerreNegBinomSeries`,
   Chu–Vandermonde shift, formal identity `Polynomial.mk_eval_genLaguerre`, real convergence to
   `(1 - t) ^ (-(α + 1)) * Real.exp (-x * t / (1 - t))` on `|t| < 1`, and divergence at `t = 1`.
2. **Skovgaard's Turán identity**: `Polynomial.genLaguerreTuran`, two-step recurrence, exact
   sum-of-squares expansion in `genLaguerre K (α - 1) k ^ 2`, and real positivity for `0 ≤ α`.
3. **Szegő's normalized Turán inequality**: `Polynomial.normGenLaguerre`, differential ladders,
   Laguerre-expression factorization (`-1 < α`, `1 ≤ n`), global nonnegativity and strictness away
   from `0` (with ratio and `α = 1` corollaries), and sharpness at `α = -5 / 2, n = 1, x = 1`.

## Main declarations

* `Polynomial.genLaguerreNegBinomSeries`, `Polynomial.genLaguerreNegBinomSeries_def`,
  `Polynomial.coeff_genLaguerreNegBinomSeries`,
  `Polynomial.constantCoeff_genLaguerreNegBinomSeries`,
  `Polynomial.genLaguerreNegBinomSeries_eq_rescale_binomialSeries`,
  `Polynomial.genLaguerreNegBinomSeries_zero`, `Polynomial.genLaguerreNegBinomSeries_mul_pow`,
  `Polynomial.mk_eval_genLaguerre`, `Polynomial.summable_abs_eval_genLaguerre_mul_pow`,
  `Polynomial.summable_eval_genLaguerre_mul_pow`, `Polynomial.hasSum_eval_genLaguerre_mul_pow`,
  `Polynomial.tsum_eval_genLaguerre_mul_pow`, `Polynomial.eval_zero_genLaguerre_zero_left`,
  `Polynomial.not_summable_eval_zero_genLaguerre_zero_one`.
* `Polynomial.genLaguerreTuran`, `Polynomial.genLaguerreTuran_def`,
  `Polynomial.genLaguerreTuran_zero`, `Polynomial.genLaguerreTuran_of_one_le`,
  `Polynomial.genLaguerreTuran_succ`, `Polynomial.two_smul_genLaguerreTuran_one`,
  `Polynomial.smul_genLaguerreTuran_sub_smul`, `Polynomial.genLaguerreTuran_eq_sum`,
  `Polynomial.eval_genLaguerreTuran_eq_sum`, `Polynomial.eval_genLaguerreTuran_nonneg`,
  `Polynomial.eval_genLaguerreTuran_pos`, `Polynomial.eval_zero_genLaguerreTuran_zero`,
  `Polynomial.eval_genLaguerreTuran_zero_pos`.
* `Polynomial.eval_zero_genLaguerre_pos`, `Polynomial.eval_zero_genLaguerre_one`,
  `Polynomial.normGenLaguerre`, `Polynomial.normGenLaguerre_def`,
  `Polynomial.normGenLaguerre_zero`, `Polynomial.eval_normGenLaguerre`,
  `Polynomial.eval_zero_normGenLaguerre`, `Polynomial.normGenLaguerre_sub_one`,
  `Polynomial.smul_normGenLaguerre_succ`, `Polynomial.normGenLaguerre_sq_sub_mul`,
  `Polynomial.normGenLaguerre_turan_nonneg`, `Polynomial.normGenLaguerre_turan_pos_iff`,
  `Polynomial.genLaguerre_div_eval_zero_turan_nonneg`,
  `Polynomial.genLaguerre_div_eval_zero_turan_pos_iff`,
  `Polynomial.genLaguerre_one_weighted_turan_nonneg`,
  `Polynomial.genLaguerre_one_weighted_turan_pos_iff`,
  `Polynomial.eval_zero_genLaguerre_neg_five_halves_zero`,
  `Polynomial.eval_zero_genLaguerre_neg_five_halves_one`,
  `Polynomial.eval_zero_genLaguerre_neg_five_halves_two`,
  `Polynomial.normGenLaguerre_turan_neg_five_halves_one`,
  `Polynomial.normGenLaguerre_turan_neg_five_halves_one_neg`.

## References

* Bernhard Heim, Markus Neuhauser, *Turán Inequalities for Infinite Product Generating
  Functions*, arXiv:2207.09409 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Nat PowerSeries

namespace Polynomial

section Helpers

private lemma negOnePow_smul_eq {K : Type*} [Ring K] (m : ℕ) (x : K) :
    Int.negOnePow m • x = (-1 : K) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma neg_one_pow_mul_self {K : Type*} [Ring K] (m : ℕ) :
    (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma mul_ring_choose_eq_mul_pred {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose (a + 1) (k + 1) = (a + 1) * Ring.choose a k := by
  have h : ((k + 1).choose 1 : K) * Ring.choose (a + 1) (k + 1) =
      Ring.choose (a + 1) 1 * Ring.choose (a + 1 - 1) (k + 1 - 1) := by
    simpa [nsmul_eq_mul] using Ring.choose_smul_choose (a + 1) (Nat.succ_le_succ k.zero_le)
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Ring.choose_one_right,
    add_sub_cancel_right, Nat.add_sub_cancel] at h
  exact h

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (m : ℕ) :
    (m ! : K) * Ring.choose (r + m - 1) m = (ascPochhammer K m).eval r := by
  have h1 : (m ! : K) * Ring.multichoose r m = (ascPochhammer ℕ m).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    0 ≤ (ascPochhammer ℝ m).eval r := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    exact mul_nonneg ih (by positivity)

private lemma ring_choose_add_sub_one_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    0 ≤ Ring.choose (r + m - 1) m :=
  nonneg_of_mul_nonneg_right
    ((factorial_mul_choose_eq_ascPochhammer r m).symm ▸ ascPochhammer_eval_nonneg hr m)
    (Nat.cast_pos.mpr m.factorial_pos)

private lemma abs_ascPochhammer_eval_le {a b : ℝ} (hb : 0 ≤ b) (hab : |a| ≤ b) (m : ℕ) :
    |(ascPochhammer ℝ m).eval (a + 1)| ≤ (ascPochhammer ℝ m).eval (b + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, abs_mul,
      eval_mul, eval_add, eval_X, eval_natCast]
    have hk : |a + 1 + (k : ℝ)| ≤ b + 1 + (k : ℝ) := by
      have hk0 : (0 : ℝ) ≤ 1 + (k : ℝ) := by positivity
      calc |a + 1 + (k : ℝ)| = |a + (1 + (k : ℝ))| := by ring_nf
        _ ≤ |a| + |1 + (k : ℝ)| := abs_add_le _ _
        _ = |a| + 1 + (k : ℝ) := by rw [abs_of_nonneg hk0]; ring
        _ ≤ b + 1 + (k : ℝ) := by linarith
    exact mul_le_mul ih hk (abs_nonneg _) (ascPochhammer_eval_nonneg (by positivity) k)

private lemma abs_ring_choose_add_le {a b : ℝ} (hb : 0 ≤ b) (hab : |a| ≤ b) (m : ℕ) :
    |Ring.choose (a + m) m| ≤ Ring.choose (b + m) m := by
  have h1 := factorial_mul_choose_eq_ascPochhammer (a + 1) m
  have h2 := factorial_mul_choose_eq_ascPochhammer (b + 1) m
  rw [show a + 1 + (m : ℝ) - 1 = a + m by ring] at h1
  rw [show b + 1 + (m : ℝ) - 1 = b + m by ring] at h2
  have hfac : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  refine le_of_mul_le_mul_left ?_ hfac
  calc (m ! : ℝ) * |Ring.choose (a + m) m|
      = |(ascPochhammer ℝ m).eval (a + 1)| := by rw [← abs_of_pos hfac, ← abs_mul, h1]
    _ ≤ (ascPochhammer ℝ m).eval (b + 1) := abs_ascPochhammer_eval_le hb hab m
    _ = (m ! : ℝ) * Ring.choose (b + m) m := h2.symm

private lemma hasSum_negBinom_row (α : ℝ) (k : ℕ) {t : ℝ} (ht : |t| < 1) (c : ℝ) :
    HasSum (fun m : ℕ ↦ (c ^ k / (k ! : ℝ)) * (Ring.choose (α + k + m) m * t ^ m))
      ((1 - t) ^ (-(α + 1)) * ((c / (1 - t)) ^ k / (k ! : ℝ))) := by
  have ht1 : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have hbin : HasSum (fun m : ℕ ↦ Ring.choose (α + k + m) m * t ^ m)
      (1 / (1 - t) ^ (α + k + 1)) := by
    refine (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := α + k + 1) ht).congr_fun
      fun m ↦ ?_
    rw [Ring.multichoose_eq, show α + (k : ℝ) + 1 + m - 1 = α + k + m by ring]
  refine (hbin.mul_left (c ^ k / (k ! : ℝ))).trans_eq ?_
  rw [show α + (k : ℝ) + 1 = (α + 1) + (k : ℝ) by ring, Real.rpow_add ht1, Real.rpow_natCast,
    Real.rpow_neg ht1.le, div_pow]
  field_simp [ht1.ne', (Real.rpow_pos_of_pos ht1 (α + 1)).ne',
    Nat.cast_ne_zero.mpr k.factorial_ne_zero]

private lemma hasSum_exp_real (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ k / (k ! : ℝ)) (Real.exp z) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp z

end Helpers

/-! ### Section 1: Formal and Real-Analytic Laguerre Generating Series -/

section GeneratingSeries

section Formal

variable (K : Type*) [Field K] [CharZero K]

/-- The formal negative-binomial power series
`(1 - X) ^ (-(α + 1)) = ∑ m, Ring.choose (α + m) m * X ^ m` in `K⟦X⟧`. -/
def genLaguerreNegBinomSeries (α : K) : K⟦X⟧ :=
  PowerSeries.mk fun m ↦ Ring.choose (α + m) m

/-- Definitional expansion of `Polynomial.genLaguerreNegBinomSeries`. -/
theorem genLaguerreNegBinomSeries_def (α : K) :
    genLaguerreNegBinomSeries K α = PowerSeries.mk fun m ↦ Ring.choose (α + m) m := by
  rfl

/-- Closed-form `m`-th coefficient of `genLaguerreNegBinomSeries K α`. -/
@[simp]
theorem coeff_genLaguerreNegBinomSeries (α : K) (m : ℕ) :
    PowerSeries.coeff m (genLaguerreNegBinomSeries K α) = Ring.choose (α + m) m := by
  rw [genLaguerreNegBinomSeries_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `genLaguerreNegBinomSeries K α`. -/
@[simp]
theorem constantCoeff_genLaguerreNegBinomSeries (α : K) :
    PowerSeries.constantCoeff (genLaguerreNegBinomSeries K α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genLaguerreNegBinomSeries]
  simp

/-- Identification of `genLaguerreNegBinomSeries K α` with
`PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1)))`. -/
theorem genLaguerreNegBinomSeries_eq_rescale_binomialSeries (α : K) :
    genLaguerreNegBinomSeries K α =
      PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(α + 1))) := by
  ext m
  rw [coeff_genLaguerreNegBinomSeries, PowerSeries.coeff_rescale,
    PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.choose_neg, negOnePow_smul_eq,
    show α + 1 + (m : K) - 1 = α + m by ring, ← mul_assoc, neg_one_pow_mul_self, one_mul]

/-- At `α = 0`, `genLaguerreNegBinomSeries K 0` is the geometric series `∑ m, X ^ m`. -/
@[simp]
theorem genLaguerreNegBinomSeries_zero :
    genLaguerreNegBinomSeries K 0 = PowerSeries.mk fun _ ↦ (1 : K) := by
  ext m
  rw [coeff_genLaguerreNegBinomSeries, PowerSeries.coeff_mk, zero_add, Ring.choose_natCast,
    Nat.choose_self, Nat.cast_one]

/-- Chu–Vandermonde multiplication identity: multiplying `genLaguerreNegBinomSeries K α` by the
`k`-th power of the geometric series shifts `α` to `α + k`. -/
theorem genLaguerreNegBinomSeries_mul_pow (α : K) (k : ℕ) :
    genLaguerreNegBinomSeries K α * (PowerSeries.mk fun _ ↦ (1 : K)) ^ k =
      genLaguerreNegBinomSeries K (α + k) := by
  have hk : (PowerSeries.mk fun _ ↦ (1 : K)) ^ k =
      PowerSeries.rescale (-1 : K) (PowerSeries.binomialSeries K (-(k : K))) := by
    induction k with
    | zero => simp [PowerSeries.binomialSeries_zero]
    | succ d ih =>
      rw [pow_succ, ih, ← genLaguerreNegBinomSeries_zero K,
        genLaguerreNegBinomSeries_eq_rescale_binomialSeries K 0, zero_add, ← map_mul,
        ← PowerSeries.binomialSeries_add]
      push_cast; ring_nf
  rw [genLaguerreNegBinomSeries_eq_rescale_binomialSeries K α, hk, ← map_mul,
    ← PowerSeries.binomialSeries_add, genLaguerreNegBinomSeries_eq_rescale_binomialSeries K (α + k)]
  ring_nf

/-- **Formal generating series for generalized Laguerre polynomials** in `K⟦X⟧`:
`∑ n, L_n^{(α)}(x) X^n = (1 - X)^{-(α + 1)} exp(-x X (1 - X)⁻¹)`. -/
theorem mk_eval_genLaguerre (α x : K) :
    PowerSeries.mk (fun n ↦ (genLaguerre K α n).eval x) =
      genLaguerreNegBinomSeries K α *
        (PowerSeries.exp K).subst ((-x) • (PowerSeries.X * PowerSeries.mk fun _ ↦ (1 : K))) := by
  set G : K⟦X⟧ := PowerSeries.mk fun _ ↦ (1 : K)
  set U : K⟦X⟧ := (-x) • (PowerSeries.X * G)
  have hU_const : PowerSeries.constantCoeff U = 0 := by simp [U]
  have hU_pow : ∀ k : ℕ, U ^ k = PowerSeries.C ((-x) ^ k) * (PowerSeries.X ^ k * G ^ k) := fun k ↦
    by rw [show U = PowerSeries.C (-x) * PowerSeries.X * G by
      rw [show U = (-x) • (PowerSeries.X * G) from rfl, PowerSeries.smul_eq_C_mul, mul_assoc],
      mul_pow, mul_pow, ← map_pow, mul_assoc]
  have hU_lt : ∀ {m k : ℕ}, m < k → PowerSeries.coeff m (U ^ k) = 0 := fun hmk ↦ by
    rw [hU_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (not_le.mpr hmk), mul_zero]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : ∀ m ∈ range (n + 1),
      PowerSeries.coeff m ((PowerSeries.exp K).subst U) =
        ∑ k ∈ range (n + 1),
          PowerSeries.coeff k (PowerSeries.exp K) * PowerSeries.coeff m (U ^ k) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp K) hU_const m]
    simp_rw [smul_eq_mul]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun k _ hkm ↦ ?_
    rw [hU_lt (by rw [mem_range] at hkm; omega), mul_zero]
  have hswap :
      ∑ j ∈ range (n + 1),
        PowerSeries.coeff j (genLaguerreNegBinomSeries K α) *
          PowerSeries.coeff (n - j) ((PowerSeries.exp K).subst U) =
      ∑ k ∈ range (n + 1),
        PowerSeries.coeff k (PowerSeries.exp K) *
          ∑ j ∈ range (n + 1),
            PowerSeries.coeff j (genLaguerreNegBinomSeries K α) *
              PowerSeries.coeff (n - j) (U ^ k) := by
    trans ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        PowerSeries.coeff k (PowerSeries.exp K) *
          (PowerSeries.coeff j (genLaguerreNegBinomSeries K α) * PowerSeries.coeff (n - j) (U ^ k))
    · refine sum_congr rfl fun j _ ↦ ?_
      rw [hsub (n - j) (mem_range.mpr (by omega)), mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm
  rw [hswap, genLaguerre_def, eval_finsetSum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hconv : ∑ j ∈ range (n + 1),
      PowerSeries.coeff j (genLaguerreNegBinomSeries K α) * PowerSeries.coeff (n - j) (U ^ k) =
      PowerSeries.coeff n (genLaguerreNegBinomSeries K α * U ^ k) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hprod : genLaguerreNegBinomSeries K α * U ^ k =
      PowerSeries.C ((-x) ^ k) * (PowerSeries.X ^ k * genLaguerreNegBinomSeries K (α + k)) := by
    rw [show genLaguerreNegBinomSeries K α * U ^ k =
      PowerSeries.C ((-x) ^ k) * (PowerSeries.X ^ k * (genLaguerreNegBinomSeries K α * G ^ k)) by
      rw [hU_pow k]; ring, genLaguerreNegBinomSeries_mul_pow K α k]
  rw [hconv, hprod, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hkn,
    coeff_genLaguerreNegBinomSeries, PowerSeries.coeff_exp]
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_div₀, map_one, map_natCast]
  rw [show α + (k : K) + ((n - k : ℕ) : K) = α + (n : K) by rw [Nat.cast_sub hkn]; ring,
    show (-x) ^ k = (-1 : K) ^ k * x ^ k by rw [neg_eq_neg_one_mul, mul_pow]]
  ring

end Formal

section RealAnalytic

private lemma summable_genLaguerre_double_abs (α x : ℝ) {t : ℝ} (ht : |t| < 1) :
    Summable fun km : ℕ × ℕ ↦
      |(-x) ^ km.1 / (km.1 ! : ℝ) * Ring.choose (α + km.1 + km.2) km.2 * t ^ (km.1 + km.2)| := by
  have htabs : |(|t|)| < 1 := by rwa [abs_abs]
  let B : ℕ × ℕ → ℝ := fun km ↦
    ((|x| * |t|) ^ km.1 / (km.1 ! : ℝ)) * (Ring.choose (|α| + km.1 + km.2) km.2 * |t| ^ km.2)
  have hB_nonneg : ∀ km, 0 ≤ B km := fun km ↦ by
    refine mul_nonneg (by positivity) (mul_nonneg ?_ (by positivity))
    have h0 := ring_choose_add_sub_one_nonneg (r := |α| + km.1 + 1) (by positivity) km.2
    rwa [show |α| + (km.1 : ℝ) + 1 + km.2 - 1 = |α| + km.1 + km.2 by ring] at h0
  have hB_row := fun k ↦ hasSum_negBinom_row |α| k htabs (|x| * |t|)
  have hB_sum : Summable B := (summable_prod_of_nonneg hB_nonneg).mpr
    ⟨fun k ↦ (hB_row k).summable, ((hasSum_exp_real (|x| * |t| / (1 - |t|))).summable.mul_left
      _).congr fun k ↦ (hB_row k).tsum_eq.symm⟩
  refine .of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun km ↦ ?_) hB_sum
  have hch : |Ring.choose (α + km.1 + km.2) km.2| ≤ Ring.choose (|α| + km.1 + km.2) km.2 :=
    abs_ring_choose_add_le (by positivity) ((abs_add_le α km.1).trans_eq
      (by rw [abs_of_nonneg (a := (km.1 : ℝ)) (Nat.cast_nonneg km.1)])) km.2
  rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_pow,
    abs_of_pos (a := (km.1 ! : ℝ)) (Nat.cast_pos.mpr km.1.factorial_pos), pow_add]
  dsimp only [B]
  rw [mul_pow]
  calc |x| ^ km.1 / (km.1 ! : ℝ) * |Ring.choose (α + km.1 + km.2) km.2| * (|t| ^ km.1 * |t| ^ km.2)
      = (|x| ^ km.1 * |t| ^ km.1 / (km.1 ! : ℝ)) *
          (|Ring.choose (α + km.1 + km.2) km.2| * |t| ^ km.2) := by ring
    _ ≤ (|x| ^ km.1 * |t| ^ km.1 / (km.1 ! : ℝ)) *
          (Ring.choose (|α| + km.1 + km.2) km.2 * |t| ^ km.2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch (by positivity)) (by positivity)

private lemma eval_genLaguerre_mul_pow_eq_antidiagonal (α x t : ℝ) (n : ℕ) :
    (genLaguerre ℝ α n).eval x * t ^ n =
      ∑ km ∈ antidiagonal n,
        (-x) ^ km.1 / (km.1 ! : ℝ) * Ring.choose (α + km.1 + km.2) km.2 * t ^ (km.1 + km.2) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k m ↦ (-x) ^ k / (k ! : ℝ) * Ring.choose (α + k + m) m * t ^ (k + m)),
    genLaguerre_def, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [Nat.add_sub_of_le hkn, show α + (k : ℝ) + ((n - k : ℕ) : ℝ) = α + n by
    rw [Nat.cast_sub hkn]; ring, show (-x) ^ k = (-1 : ℝ) ^ k * x ^ k by
    rw [neg_eq_neg_one_mul, mul_pow]]
  ring

/-- For all `α, x, t : ℝ` with `|t| < 1`, the Laguerre generating series converges absolutely. -/
theorem summable_abs_eval_genLaguerre_mul_pow {t : ℝ} (α x : ℝ) (ht : |t| < 1) :
    Summable fun n : ℕ ↦ |(genLaguerre ℝ α n).eval x * t ^ n| := by
  let f : ℕ × ℕ → ℝ := fun km ↦
    (-x) ^ km.1 / (km.1 ! : ℝ) * Ring.choose (α + km.1 + km.2) km.2 * t ^ (km.1 + km.2)
  have hsig : Summable fun p : Σ n : ℕ, antidiagonal n ↦ |f p.2.val| :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr
      (summable_genLaguerre_double_abs α x ht)
  have hdiag : Summable fun n : ℕ ↦ ∑ km ∈ antidiagonal n, |f km| := by
    refine (hsig.sigma' fun n ↦ (hasSum_fintype _).summable).congr fun n ↦ ?_
    rw [tsum_fintype]
    dsimp only
    exact Finset.sum_coe_sort (antidiagonal n) fun km ↦ |f km|
  refine .of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hdiag
  rw [eval_genLaguerre_mul_pow_eq_antidiagonal]
  exact abs_sum_le_sum_abs _ _

/-- For all `α, x, t : ℝ` with `|t| < 1`, the Laguerre generating series is summable. -/
theorem summable_eval_genLaguerre_mul_pow {t : ℝ} (α x : ℝ) (ht : |t| < 1) :
    Summable fun n : ℕ ↦ (genLaguerre ℝ α n).eval x * t ^ n :=
  (summable_abs_eval_genLaguerre_mul_pow α x ht).of_abs

/-- **Convergent real Laguerre generating series (`HasSum` form)**: for all `α, x, t : ℝ` with
`|t| < 1`, `∑ n, L_n^{(α)}(x) t^n` has sum `(1 - t) ^ (-(α + 1)) * Real.exp (-x * t / (1 - t))`. -/
private theorem hasSum_eval_genLaguerre_mul_pow {t : ℝ} (α x : ℝ) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (genLaguerre ℝ α n).eval x * t ^ n)
      ((1 - t) ^ (-(α + 1)) * Real.exp (-x * t / (1 - t))) := by
  let f : ℕ × ℕ → ℝ := fun km ↦
    (-x) ^ km.1 / (km.1 ! : ℝ) * Ring.choose (α + km.1 + km.2) km.2 * t ^ (km.1 + km.2)
  have hf_sum : Summable f := (summable_genLaguerre_double_abs α x ht).of_abs
  have hf_row : ∀ k : ℕ, HasSum (fun m : ℕ ↦ f (k, m))
      ((1 - t) ^ (-(α + 1)) * ((-x * t / (1 - t)) ^ k / (k ! : ℝ))) := fun k ↦
    (hasSum_negBinom_row α k ht (-x * t)).congr_fun fun m ↦ by
      dsimp only [f]; rw [pow_add, mul_pow]; ring
  have hf_total : HasSum f ((1 - t) ^ (-(α + 1)) * Real.exp (-x * t / (1 - t))) := by
    have h1 := HasSum.prod_fiberwise hf_sum.hasSum hf_row
    have h2 := (hasSum_exp_real (-x * t / (1 - t))).mul_left ((1 - t) ^ (-(α + 1)))
    exact (h1.unique h2) ▸ hf_sum.hasSum
  have hsig : HasSum (fun p : Σ n : ℕ, antidiagonal n ↦ f p.2.val)
      ((1 - t) ^ (-(α + 1)) * Real.exp (-x * t / (1 - t))) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hf_total
  refine (hsig.sigma fun n ↦ hasSum_fintype _).congr_fun fun n ↦ ?_
  dsimp only
  rw [Finset.sum_coe_sort (antidiagonal n) f, ← eval_genLaguerre_mul_pow_eq_antidiagonal]

/-- **Convergent real Laguerre generating series (`tsum` form)** on `|t| < 1`. -/
theorem tsum_eval_genLaguerre_mul_pow {t : ℝ} (α x : ℝ) (ht : |t| < 1) :
    ∑' n : ℕ, (genLaguerre ℝ α n).eval x * t ^ n =
      (1 - t) ^ (-(α + 1)) * Real.exp (-x * t / (1 - t)) :=
  (hasSum_eval_genLaguerre_mul_pow α x ht).tsum_eq

/-- At `α = 0`, every classical Laguerre polynomial `genLaguerre K 0 n` evaluates to `1` at `0`. -/
theorem eval_zero_genLaguerre_zero_left (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (genLaguerre K 0 n).eval 0 = 1 := by
  rw [eval_zero_genLaguerre, zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- Sharpness of `|t| < 1` at `t = 1, α = 0, x = 0`: `∑ n, L_n^{(0)}(0) * 1^n` diverges. -/
theorem not_summable_eval_zero_genLaguerre_zero_one :
    ¬ Summable fun n : ℕ ↦ (genLaguerre ℝ 0 n).eval 0 * (1 : ℝ) ^ n := by
  simp only [eval_zero_genLaguerre_zero_left, one_pow, mul_one]
  exact fun h ↦
    one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h.tendsto_atTop_zero)

end RealAnalytic

end GeneratingSeries

/-! ### Section 2: Skovgaard's Sum-of-Squares Turán Identity -/

section SkovgaardTuran

section Field

variable (K : Type*) [Field K] [CharZero K]

/-- The unnormalized generalized Laguerre Turán polynomial
`Δ_{n, Lag}^{(α)}(X) = L_n^{(α)}(X)^2 - L_{n - 1}^{(α)}(X) L_{n + 1}^{(α)}(X)` for `n ≥ 1`
(guarded to `0` at `n = 0`). -/
def genLaguerreTuran (α : K) (n : ℕ) : K[X] :=
  if n = 0 then 0 else genLaguerre K α n ^ 2 - genLaguerre K α (n - 1) * genLaguerre K α (n + 1)

/-- Definitional expansion of `Polynomial.genLaguerreTuran`. -/
theorem genLaguerreTuran_def (α : K) (n : ℕ) :
    genLaguerreTuran K α n =
      if n = 0 then 0
      else genLaguerre K α n ^ 2 - genLaguerre K α (n - 1) * genLaguerre K α (n + 1) := by
  rfl

/-- At `n = 0`, `genLaguerreTuran K α 0 = 0`. -/
@[simp]
theorem genLaguerreTuran_zero (α : K) : genLaguerreTuran K α 0 = 0 := by
  rw [genLaguerreTuran_def, ite_eq_left rfl]

/-- Unfolding of `genLaguerreTuran K α n` for `1 ≤ n`. -/
theorem genLaguerreTuran_of_one_le (α : K) {n : ℕ} (hn : 1 ≤ n) :
    genLaguerreTuran K α n =
      genLaguerre K α n ^ 2 - genLaguerre K α (n - 1) * genLaguerre K α (n + 1) := by
  rw [genLaguerreTuran_def, ite_eq_right (by omega)]

/-- Successor formula for `genLaguerreTuran K α (n + 1)`. -/
@[simp]
theorem genLaguerreTuran_succ (α : K) (n : ℕ) :
    genLaguerreTuran K α (n + 1) =
      genLaguerre K α (n + 1) ^ 2 - genLaguerre K α n * genLaguerre K α (n + 2) := by
  rw [genLaguerreTuran_def, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]

/-- Base case `n = 1` of the Skovgaard recurrence:
`2 • Δ_{1, Lag}^{(α)} = α * L_0^{(α - 1)}^2 + L_1^{(α - 1)}^2`. -/
theorem two_smul_genLaguerreTuran_one (α : K) :
    2 • genLaguerreTuran K α 1 =
      C α * genLaguerre K (α - 1) 0 ^ 2 + genLaguerre K (α - 1) 1 ^ 2 := by
  have h2 := genLaguerre_mul_add_two K α 0
  rw [genLaguerreTuran_succ K α 0, nsmul_eq_mul, genLaguerre_zero, genLaguerre_one,
    genLaguerre_zero, genLaguerre_one]
  rw [genLaguerre_zero, genLaguerre_one] at h2
  simp only [Nat.cast_zero, mul_zero, zero_add, sub_add_cancel, one_pow, mul_one, one_mul,
    map_add, map_ofNat, map_one] at h2 ⊢
  linear_combination -h2

/-- Two-step polynomial recurrence for `genLaguerreTuran` (`2 ≤ n`):
`(n + 1) • Δ_n^{(α)} - (α + n - 1) • Δ_{n - 1}^{(α)} = L_n^{(α - 1)}^2`. -/
theorem smul_genLaguerreTuran_sub_smul (α : K) {n : ℕ} (hn : 2 ≤ n) :
    ((n : K) + 1) • genLaguerreTuran K α n -
        (α + (n : K) - 1) • genLaguerreTuran K α (n - 1) =
      genLaguerre K (α - 1) n ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : genLaguerre K (α - 1) (m + 2) =
      genLaguerre K α (m + 2) - genLaguerre K α (m + 1) := by
    simpa [sub_add_cancel] using genLaguerre_succ_eq_sub K (α - 1) (m + 1)
  have h1 := genLaguerre_mul_add_two K α (m + 1)
  have h0 := genLaguerre_mul_add_two K α m
  rw [show m + 2 - 1 = m + 1 by omega, genLaguerreTuran_succ, genLaguerreTuran_succ, hsub,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_add, map_sub, map_mul, map_ofNat,
    map_one] at h1 h0 ⊢
  linear_combination -genLaguerre K α (m + 1) * h1 + genLaguerre K α (m + 2) * h0

/-- **Skovgaard's sum-of-squares Turán identity** in `K[X]` (`1 ≤ n`):
`Δ_n^{(α)} = ∑_{k=0}^n (choose (α + n - 1) (n - k) / ((n + 1) * n.choose k)) * L_k^{(α - 1)}^2`. -/
theorem genLaguerreTuran_eq_sum (α : K) {n : ℕ} (hn : 1 ≤ n) :
    genLaguerreTuran K α n =
      ∑ k ∈ range (n + 1),
        C (Ring.choose (α + (n : K) - 1) (n - k) / (((n : K) + 1) * (n.choose k : K))) *
          genLaguerre K (α - 1) k ^ 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  have hnd : n = d + 1 := by omega
  subst hnd
  clear hn hd
  induction d with
  | zero =>
    have h1 := two_smul_genLaguerreTuran_one K α
    rw [nsmul_eq_mul, Nat.cast_ofNat, ← C_ofNat] at h1
    rw [zero_add, sum_range_succ, sum_range_one]
    simp only [Nat.cast_one, add_sub_cancel_right, Nat.sub_zero, Nat.sub_self,
      Ring.choose_one_right, Ring.choose_zero_right, Nat.choose_zero_right, Nat.choose_self,
      mul_one, one_add_one_eq_two]
    refine mul_left_cancel₀ (C_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0)) ?_
    rw [h1, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
      mul_div_cancel₀ _ (two_ne_zero : (2 : K) ≠ 0),
      mul_div_cancel₀ _ (two_ne_zero : (2 : K) ≠ 0), map_one, one_mul]
  | succ m ih =>
    set n := m + 1
    have hrec0 := smul_genLaguerreTuran_sub_smul K α (n := n + 1) (by omega)
    rw [Nat.add_sub_cancel, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul] at hrec0
    have hrec : C (((n + 1 : ℕ) : K) + 1) * genLaguerreTuran K α (n + 1) =
        C (α + ((n + 1 : ℕ) : K) - 1) * genLaguerreTuran K α n +
          genLaguerre K (α - 1) (n + 1) ^ 2 := by linear_combination hrec0
    have hn2_ne : (((n + 1 : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    refine mul_left_cancel₀ (C_ne_zero.mpr hn2_ne) ?_
    rw [hrec, ih, sum_range_succ (n := n + 1), mul_add, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      congr 2
      have hsub_nk : n + 1 - k = (n - k) + 1 := by omega
      have habs := mul_ring_choose_eq_mul_pred (α + (n : K) - 1) (n - k)
      rw [sub_add_cancel] at habs
      have hnat : ((n - k + 1) * (n + 1).choose k : ℕ) = (n + 1) * n.choose k := by
        have hfac1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hkn)
        have hfac2 := Nat.choose_mul_factorial_mul_factorial hkn
        refine Nat.eq_of_mul_eq_mul_right
          (Nat.pos_of_ne_zero (mul_ne_zero k.factorial_ne_zero (n - k).factorial_ne_zero)) ?_
        calc (n - k + 1) * (n + 1).choose k * (k ! * (n - k)!)
            = (n + 1).choose k * k ! * (n + 1 - k)! := by rw [hsub_nk, Nat.factorial_succ]; ring
          _ = (n + 1)! := hfac1
          _ = (n + 1) * n.choose k * (k ! * (n - k)!) := by rw [Nat.factorial_succ, ← hfac2]; ring
      have hnatK : (((n - k : ℕ) : K) + 1) * ((n + 1).choose k : K) =
          ((n : K) + 1) * (n.choose k : K) := by exact_mod_cast hnat
      have hn1_ne : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hch1_ne : (n.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      have hch2_ne : ((n + 1).choose k : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_succ_of_le hkn)).ne'
      rw [hsub_nk, show α + ((n + 1 : ℕ) : K) - 1 = α + (n : K) by push_cast; ring]
      field_simp [hn1_ne, hn2_ne, hch1_ne, hch2_ne]
      linear_combination Ring.choose (α + (n : K)) (n - k + 1) * hnatK -
        ((n + 1).choose k : K) * habs
    · rw [← mul_assoc, ← C_mul, Nat.sub_self, Ring.choose_zero_right, Nat.choose_self,
        Nat.cast_one, mul_one, mul_div_cancel₀ _ hn2_ne, map_one, one_mul]

/-- Pointwise evaluation form of Skovgaard's sum-of-squares Turán identity over `K` (`1 ≤ n`). -/
theorem eval_genLaguerreTuran_eq_sum (α x : K) {n : ℕ} (hn : 1 ≤ n) :
    (genLaguerreTuran K α n).eval x =
      ∑ k ∈ range (n + 1),
        Ring.choose (α + (n : K) - 1) (n - k) / (((n : K) + 1) * (n.choose k : K)) *
          (genLaguerre K (α - 1) k).eval x ^ 2 := by
  rw [genLaguerreTuran_eq_sum K α hn, eval_finsetSum]
  exact sum_congr rfl fun k _ ↦ by simp [eval_mul, eval_C, eval_pow]

end Field

section RealPositivity

private lemma skovgaard_coeff_nonneg {α : ℝ} (hα : 0 ≤ α) {n k : ℕ} (hk : k ≤ n) :
    0 ≤ Ring.choose (α + (n : ℝ) - 1) (n - k) / (((n : ℝ) + 1) * (n.choose k : ℝ)) := by
  refine div_nonneg ?_ (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  rw [show α + (n : ℝ) - 1 = (α + (k : ℝ)) + ((n - k : ℕ) : ℝ) - 1 by rw [Nat.cast_sub hk]; ring]
  exact ring_choose_add_sub_one_nonneg (by positivity) (n - k)

/-- For `0 ≤ α` and `1 ≤ n`, `(genLaguerreTuran ℝ α n).eval x ≥ 0` for all `x : ℝ`. -/
theorem eval_genLaguerreTuran_nonneg {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 ≤ (genLaguerreTuran ℝ α n).eval x := by
  rw [eval_genLaguerreTuran_eq_sum ℝ α x hn]
  exact sum_nonneg fun k hk ↦
    mul_nonneg (skovgaard_coeff_nonneg hα (Nat.lt_succ_iff.mp (mem_range.mp hk))) (sq_nonneg _)

/-- For `0 < α` and `1 ≤ n`, `(genLaguerreTuran ℝ α n).eval x > 0` for all `x : ℝ`. -/
theorem eval_genLaguerreTuran_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 < (genLaguerreTuran ℝ α n).eval x := by
  rw [eval_genLaguerreTuran_eq_sum ℝ α x hn]
  refine sum_pos' (fun k hk ↦ mul_nonneg
      (skovgaard_coeff_nonneg hα.le (Nat.lt_succ_iff.mp (mem_range.mp hk))) (sq_nonneg _))
    ⟨0, mem_range.mpr (Nat.succ_pos n), ?_⟩
  rw [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, genLaguerre_zero, eval_one,
    one_pow, mul_one, show α + (n : ℝ) - 1 = (n : ℝ) + α - 1 by ring]
  exact div_pos (ring_choose_add_sub_one_pos hα n) (by positivity)

/-- Boundary vanishing at `α = 0, x = 0`: `(genLaguerreTuran ℝ 0 n).eval 0 = 0`. -/
@[simp]
theorem eval_zero_genLaguerreTuran_zero (n : ℕ) :
    (genLaguerreTuran ℝ 0 n).eval 0 = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [genLaguerreTuran_of_one_le ℝ 0 (Nat.one_le_iff_ne_zero.mpr hn0)]
    simp only [eval_sub, eval_pow, eval_mul, eval_zero_genLaguerre_zero_left]
    norm_num

/-- At the boundary `α = 0` (`1 ≤ n`), `(genLaguerreTuran ℝ 0 n).eval x > 0` for every `x ≠ 0`. -/
theorem eval_genLaguerreTuran_zero_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    0 < (genLaguerreTuran ℝ 0 n).eval x := by
  rw [eval_genLaguerreTuran_eq_sum ℝ 0 x hn]
  refine sum_pos' (fun k hk ↦ mul_nonneg
      (skovgaard_coeff_nonneg le_rfl (Nat.lt_succ_iff.mp (mem_range.mp hk))) (sq_nonneg _))
    ⟨1, mem_range.mpr (Nat.lt_succ_of_le hn), ?_⟩
  rw [show (0 : ℝ) + (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; ring,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Nat.choose_one_right, genLaguerre_one,
    zero_sub, neg_add_cancel, map_zero, zero_sub, eval_neg, eval_X, neg_sq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact mul_pos (div_pos one_pos (mul_pos (by positivity) hn_pos)) (sq_pos_of_ne_zero hx)

end RealPositivity

end SkovgaardTuran

/-! ### Section 3: Szegő's Normalized Generalized Laguerre Turán Inequality -/

section SzegoTuran

/-- For `-1 < α`, the constant-term evaluation `(genLaguerre ℝ α m).eval 0` is positive. -/
theorem eval_zero_genLaguerre_pos {α : ℝ} (hα : -1 < α) (m : ℕ) :
    0 < (genLaguerre ℝ α m).eval 0 := by
  rw [eval_zero_genLaguerre, show α + (m : ℝ) = (m : ℝ) + (α + 1) - 1 by ring]
  exact ring_choose_add_sub_one_pos (by linarith) m

/-- At `α = 1`, `(genLaguerre K 1 m).eval 0 = m + 1`. -/
theorem eval_zero_genLaguerre_one (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    (genLaguerre K 1 m).eval 0 = (m : K) + 1 := by
  rw [eval_zero_genLaguerre, show (1 : K) + (m : K) = ((m + 1 : ℕ) : K) by push_cast; ring,
    Ring.choose_natCast, Nat.choose_succ_self_right]
  push_cast; ring

/-- The origin-normalized generalized Laguerre polynomial
`u_m^{(α)}(X) = L_m^{(α)}(X) / L_m^{(α)}(0)` in `ℝ[X]`. -/
def normGenLaguerre (α : ℝ) (m : ℕ) : ℝ[X] :=
  C ((genLaguerre ℝ α m).eval 0)⁻¹ * genLaguerre ℝ α m

/-- Definitional expansion of `Polynomial.normGenLaguerre`. -/
theorem normGenLaguerre_def (α : ℝ) (m : ℕ) :
    normGenLaguerre α m = C ((genLaguerre ℝ α m).eval 0)⁻¹ * genLaguerre ℝ α m := by
  rfl

/-- At degree `0`, `normGenLaguerre α 0 = 1`. -/
@[simp]
theorem normGenLaguerre_zero (α : ℝ) : normGenLaguerre α 0 = 1 := by
  simp [normGenLaguerre_def]

/-- Pointwise evaluation of `normGenLaguerre α m` as `L_m^{(α)}(x) / L_m^{(α)}(0)`. -/
theorem eval_normGenLaguerre (α : ℝ) (m : ℕ) (x : ℝ) :
    (normGenLaguerre α m).eval x = (genLaguerre ℝ α m).eval x / (genLaguerre ℝ α m).eval 0 := by
  rw [normGenLaguerre_def, eval_mul, eval_C, inv_mul_eq_div]

/-- Origin normalization: for `-1 < α`, `(normGenLaguerre α m).eval 0 = 1`. -/
theorem eval_zero_normGenLaguerre {α : ℝ} (hα : -1 < α) (m : ℕ) :
    (normGenLaguerre α m).eval 0 = 1 := by
  rw [eval_normGenLaguerre, div_self (eval_zero_genLaguerre_pos hα m).ne']

private lemma mul_eval_zero_genLaguerre_succ (α : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * (genLaguerre ℝ α (m + 1)).eval 0 =
      ((m : ℝ) + α + 1) * (genLaguerre ℝ α m).eval 0 := by
  rw [eval_zero_genLaguerre, eval_zero_genLaguerre,
    show α + ((m + 1 : ℕ) : ℝ) = (α + (m : ℝ)) + 1 by push_cast; ring,
    mul_ring_choose_eq_mul_pred (α + (m : ℝ)) m]
  ring

private lemma unnormalized_raising_ladder (α : ℝ) (n : ℕ) :
    C ((n : ℝ) + 1) * genLaguerre ℝ α (n + 1) =
      (C ((n : ℝ) + α + 1) - X) * genLaguerre ℝ α n + X * derivative (genLaguerre ℝ α n) := by
  cases n with
  | zero => rw [genLaguerre_zero, genLaguerre_one, derivative_one]; simp
  | succ m =>
    have hrec := genLaguerre_mul_add_two ℝ α m
    have hder := X_mul_derivative_genLaguerre_succ ℝ α m
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one] at hrec hder ⊢
    linear_combination hrec - hder

/-- Lowering differential ladder for `normGenLaguerre` (`-1 < α`, `1 ≤ n`):
`u_{n - 1}^{(α)} = u_n^{(α)} - (1 / n) * X * (u_n^{(α)})'`. -/
theorem normGenLaguerre_sub_one {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) :
    normGenLaguerre α (n - 1) =
      normGenLaguerre α n - C (1 / (n : ℝ)) * X * derivative (normGenLaguerre α n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, normGenLaguerre_def, normGenLaguerre_def, derivative_C_mul]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hc0 : 0 < (genLaguerre ℝ α m).eval 0 := eval_zero_genLaguerre_pos hα m
  have hc1 : 0 < (genLaguerre ℝ α (m + 1)).eval 0 := eval_zero_genLaguerre_pos hα (m + 1)
  have habs := mul_eval_zero_genLaguerre_succ α m
  have hden : ((m : ℝ) + 1) * (genLaguerre ℝ α (m + 1)).eval 0 ≠ 0 :=
    mul_ne_zero hm1.ne' hc1.ne'
  refine mul_left_cancel₀ (C_ne_zero.mpr hden) ?_
  have hlhs : C (((m : ℝ) + 1) * (genLaguerre ℝ α (m + 1)).eval 0) *
      (C ((genLaguerre ℝ α m).eval 0)⁻¹ * genLaguerre ℝ α m) =
      C ((m : ℝ) + α + 1) * genLaguerre ℝ α m := by
    rw [habs, ← mul_assoc, ← C_mul, mul_inv_cancel_right₀ hc0.ne']
  have hrhs1 : C (((m : ℝ) + 1) * (genLaguerre ℝ α (m + 1)).eval 0) *
      (C ((genLaguerre ℝ α (m + 1)).eval 0)⁻¹ * genLaguerre ℝ α (m + 1)) =
      C ((m : ℝ) + 1) * genLaguerre ℝ α (m + 1) := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel_right₀ hc1.ne']
  have hrhs2 : C (((m : ℝ) + 1) * (genLaguerre ℝ α (m + 1)).eval 0) *
      (C (1 / ((m + 1 : ℕ) : ℝ)) * X *
        (C ((genLaguerre ℝ α (m + 1)).eval 0)⁻¹ * derivative (genLaguerre ℝ α (m + 1)))) =
      X * derivative (genLaguerre ℝ α (m + 1)) := by
    have h1 : (((m : ℝ) + 1) * (genLaguerre ℝ α (m + 1)).eval 0) *
        (1 / ((m : ℝ) + 1)) * ((genLaguerre ℝ α (m + 1)).eval 0)⁻¹ = 1 := by
      field_simp [hm1.ne', hc1.ne']
    rw [Nat.cast_add, Nat.cast_one, show C (((m : ℝ) + 1) * (genLaguerre ℝ α (m + 1)).eval 0) *
      (C (1 / ((m : ℝ) + 1)) * X *
        (C ((genLaguerre ℝ α (m + 1)).eval 0)⁻¹ * derivative (genLaguerre ℝ α (m + 1)))) =
      C ((((m : ℝ) + 1) * (genLaguerre ℝ α (m + 1)).eval 0) * (1 / ((m : ℝ) + 1)) *
        ((genLaguerre ℝ α (m + 1)).eval 0)⁻¹) * (X * derivative (genLaguerre ℝ α (m + 1))) by
      simp only [C_mul]; ring, h1, map_one, one_mul]
  rw [mul_sub, hlhs, hrhs1, hrhs2, X_mul_derivative_genLaguerre_succ]; ring

/-- Raising differential ladder for `normGenLaguerre` (`-1 < α`):
`(n + α + 1) • u_{n + 1}^{(α)} = (n + α + 1 - X) * u_n^{(α)} + X * (u_n^{(α)})'`. -/
theorem smul_normGenLaguerre_succ {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ((n : ℝ) + α + 1) • normGenLaguerre α (n + 1) =
      (C ((n : ℝ) + α + 1) - X) * normGenLaguerre α n + X * derivative (normGenLaguerre α n) := by
  rw [Polynomial.smul_eq_C_mul, normGenLaguerre_def, normGenLaguerre_def, derivative_C_mul]
  have hc0 : 0 < (genLaguerre ℝ α n).eval 0 := eval_zero_genLaguerre_pos hα n
  have hc1 : 0 < (genLaguerre ℝ α (n + 1)).eval 0 := eval_zero_genLaguerre_pos hα (n + 1)
  have habs := mul_eval_zero_genLaguerre_succ α n
  have hratio : ((n : ℝ) + α + 1) * ((genLaguerre ℝ α (n + 1)).eval 0)⁻¹ =
      ((genLaguerre ℝ α n).eval 0)⁻¹ * ((n : ℝ) + 1) := by
    field_simp [hc0.ne', hc1.ne']; linarith
  have hscal := congrArg (fun P ↦ C ((genLaguerre ℝ α n).eval 0)⁻¹ * P)
    (unnormalized_raising_ladder α n)
  rw [← mul_assoc, ← C_mul, hratio, C_mul, mul_assoc, hscal]
  ring

/-- **Factorization of the normalized Laguerre Turán polynomial** (`-1 < α`, `1 ≤ n`) in terms of
the second-order Laguerre expression of `normGenLaguerre α n`. -/
theorem normGenLaguerre_sq_sub_mul {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) :
    normGenLaguerre α n ^ 2 - normGenLaguerre α (n - 1) * normGenLaguerre α (n + 1) =
      C (1 / ((n : ℝ) ^ 2 * ((n : ℝ) + α + 1))) * X ^ 2 *
        (C ((n : ℝ) - 1) * derivative (normGenLaguerre α n) ^ 2 -
          C (n : ℝ) * normGenLaguerre α n * (derivative^[2] (normGenLaguerre α n)) +
          derivative (normGenLaguerre α n) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnα_pos : (0 : ℝ) < (n : ℝ) + α + 1 := by linarith
  have hden_ne : (n : ℝ) ^ 2 * ((n : ℝ) + α + 1) ≠ 0 := by positivity
  rw [show derivative^[2] (normGenLaguerre α n) = (normGenLaguerre α n).derivative.derivative
    from rfl]
  set u := normGenLaguerre α n
  have hode : X * u.derivative.derivative + (C (α + 1) - X) * derivative u + C (n : ℝ) * u = 0 := by
    have h0 := congrArg (fun P ↦ C ((genLaguerre ℝ α n).eval 0)⁻¹ * P) (genLaguerre_ode ℝ α n)
    simp only [u, normGenLaguerre_def, derivative_C_mul, mul_zero] at h0 ⊢
    linear_combination h0
  have hlow : C (n : ℝ) * normGenLaguerre α (n - 1) = C (n : ℝ) * u - X * derivative u := by
    rw [normGenLaguerre_sub_one hα hn, mul_sub, ← mul_assoc, ← mul_assoc, ← C_mul, one_div,
      mul_inv_cancel₀ hn_pos.ne', map_one, one_mul]
  have hhigh : C ((n : ℝ) + α + 1) * normGenLaguerre α (n + 1) =
      (C ((n : ℝ) + α + 1) - X) * u + X * derivative u := by
    simpa [Polynomial.smul_eq_C_mul] using smul_normGenLaguerre_succ hα n
  refine mul_left_cancel₀ (C_ne_zero.mpr hden_ne) ?_
  have hprod : C ((n : ℝ) ^ 2 * ((n : ℝ) + α + 1)) *
      (u ^ 2 - normGenLaguerre α (n - 1) * normGenLaguerre α (n + 1)) =
      C (n : ℝ) * u ^ 2 * (C ((n : ℝ) + α + 1) * C (n : ℝ)) -
        C (n : ℝ) * (C (n : ℝ) * normGenLaguerre α (n - 1)) *
          (C ((n : ℝ) + α + 1) * normGenLaguerre α (n + 1)) := by simp only [C_pow, C_mul]; ring
  rw [hprod, hlow, hhigh, ← mul_assoc (C ((n : ℝ) ^ 2 * _)), ← mul_assoc (C ((n : ℝ) ^ 2 * _)),
    ← C_mul (a := (n : ℝ) ^ 2 * ((n : ℝ) + α + 1)), mul_div_cancel₀ _ hden_ne, map_one, one_mul]
  simp only [map_add, map_sub, map_one] at hode ⊢
  linear_combination C (n : ℝ) * X * u * hode

private lemma splits_normGenLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (normGenLaguerre α n).Splits := by
  rw [normGenLaguerre_def]
  exact Splits.mul (Splits.C _) (splits_genLaguerre hα n)

private lemma natDegree_normGenLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (normGenLaguerre α n).natDegree = n := by
  rw [normGenLaguerre_def,
    natDegree_C_mul (inv_ne_zero (eval_zero_genLaguerre_pos hα n).ne'), natDegree_genLaguerre]

/-- **Szegő's normalized generalized Laguerre Turán inequality** (`-1 < α`, `1 ≤ n`). -/
theorem normGenLaguerre_turan_nonneg {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 ≤ (normGenLaguerre α n).eval x ^ 2 -
      (normGenLaguerre α (n - 1)).eval x * (normGenLaguerre α (n + 1)).eval x := by
  have hfac := congrArg (eval x) (normGenLaguerre_sq_sub_mul hα hn)
  rw [show derivative^[2] (normGenLaguerre α n) = (normGenLaguerre α n).derivative.derivative
    from rfl] at hfac
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X] at hfac
  rw [hfac]
  have hlag := laguerre_second_order_ineq_of_splits (splits_normGenLaguerre hα n) x
  rw [natDegree_normGenLaguerre hα n] at hlag
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnα_pos : (0 : ℝ) < (n : ℝ) + α + 1 := by linarith
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg x)) (add_nonneg hlag (sq_nonneg _))

/-- **Strictness in Szegő's normalized Laguerre Turán inequality**: for `-1 < α`, `1 ≤ n`, and
`x : ℝ`, strict Turán positivity holds if and only if `x ≠ 0`. -/
theorem normGenLaguerre_turan_pos_iff {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 < (normGenLaguerre α n).eval x ^ 2 -
        (normGenLaguerre α (n - 1)).eval x * (normGenLaguerre α (n + 1)).eval x ↔
      x ≠ 0 := by
  constructor
  · rintro hpos rfl
    rw [eval_zero_normGenLaguerre hα, eval_zero_normGenLaguerre hα, eval_zero_normGenLaguerre hα]
      at hpos
    norm_num at hpos
  · intro hx
    have hfac := congrArg (eval x) (normGenLaguerre_sq_sub_mul hα hn)
    rw [show derivative^[2] (normGenLaguerre α n) = (normGenLaguerre α n).derivative.derivative
      from rfl] at hfac
    simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X] at hfac
    rw [hfac]
    set u := normGenLaguerre α n
    have hlag := laguerre_second_order_ineq_of_splits (splits_normGenLaguerre hα n) x
    rw [natDegree_normGenLaguerre hα n] at hlag
    change 0 ≤ ((n : ℝ) - 1) * (derivative u).eval x ^ 2 -
      (n : ℝ) * u.eval x * u.derivative.derivative.eval x at hlag
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hnα_pos : (0 : ℝ) < (n : ℝ) + α + 1 := by linarith
    refine mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hx)) ?_
    by_cases hdu : (derivative u).eval x = 0
    · rw [hdu] at hlag ⊢
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub,
        add_zero] at hlag ⊢
      have hc_ne : ((genLaguerre ℝ α n).eval 0)⁻¹ ≠ 0 :=
        inv_ne_zero (eval_zero_genLaguerre_pos hα n).ne'
      have hdL : (genLaguerre ℝ α n).derivative.eval x = 0 := by
        have h1 : (derivative u).eval x =
            ((genLaguerre ℝ α n).eval 0)⁻¹ * (genLaguerre ℝ α n).derivative.eval x := by
          rw [show u = normGenLaguerre α n from rfl, normGenLaguerre_def, derivative_C_mul,
            eval_mul, eval_C]
        exact (mul_eq_zero.mp (h1.symm.trans hdu)).resolve_left hc_ne
      have hL_ne : (genLaguerre ℝ α n).eval x ≠ 0 := fun hLx ↦ by
        obtain ⟨a, b, hab⟩ := separable_genLaguerre hα n
        have hev := congrArg (eval x) hab
        simp only [eval_add, eval_mul, hLx, hdL, mul_zero, add_zero, eval_one] at hev
        exact zero_ne_one hev
      have hu_ne : u.eval x ≠ 0 := by
        rw [show u = normGenLaguerre α n from rfl, normGenLaguerre_def, eval_mul, eval_C]
        exact mul_ne_zero hc_ne hL_ne
      have hode : x * u.derivative.derivative.eval x + (n : ℝ) * u.eval x = 0 := by
        have h0 := congrArg (eval x)
          (congrArg (fun P ↦ C ((genLaguerre ℝ α n).eval 0)⁻¹ * P) (genLaguerre_ode ℝ α n))
        simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at h0
        have h0' : x * u.derivative.derivative.eval x + (α + 1 - x) * (derivative u).eval x +
            (n : ℝ) * u.eval x = 0 := by
          simp only [u, normGenLaguerre_def, derivative_C_mul, eval_mul, eval_C]
          linear_combination h0
        rwa [hdu, mul_zero, add_zero] at h0'
      have hd2u_ne : u.derivative.derivative.eval x ≠ 0 := fun hd2 ↦ by
        rw [hd2, mul_zero, zero_add] at hode
        exact mul_ne_zero hn_pos.ne' hu_ne hode
      exact lt_of_le_of_ne hlag
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hn_pos.ne' hu_ne) hd2u_ne)).symm
    · exact add_pos_of_nonneg_of_pos hlag (sq_pos_of_ne_zero hdu)

/-- Unnormalized ratio form of Szegő's Turán inequality (`-1 < α`, `1 ≤ n`). -/
theorem genLaguerre_div_eval_zero_turan_nonneg {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    0 ≤ ((genLaguerre ℝ α n).eval x / (genLaguerre ℝ α n).eval 0) ^ 2 -
      ((genLaguerre ℝ α (n - 1)).eval x / (genLaguerre ℝ α (n - 1)).eval 0) *
        ((genLaguerre ℝ α (n + 1)).eval x / (genLaguerre ℝ α (n + 1)).eval 0) := by
  simp_rw [← eval_normGenLaguerre]
  exact normGenLaguerre_turan_nonneg hα hn x

/-- Unnormalized ratio form of strict Szegő Turán positivity (`-1 < α`, `1 ≤ n`). -/
theorem genLaguerre_div_eval_zero_turan_pos_iff {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    0 < ((genLaguerre ℝ α n).eval x / (genLaguerre ℝ α n).eval 0) ^ 2 -
        ((genLaguerre ℝ α (n - 1)).eval x / (genLaguerre ℝ α (n - 1)).eval 0) *
          ((genLaguerre ℝ α (n + 1)).eval x / (genLaguerre ℝ α (n + 1)).eval 0) ↔
      x ≠ 0 := by
  simp_rw [← eval_normGenLaguerre]
  exact normGenLaguerre_turan_pos_iff hα hn x

private lemma genLaguerre_one_weighted_eq_norm {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((genLaguerre ℝ 1 n).eval x) ^ 2 / ((n : ℝ) + 1) ^ 2 -
        (genLaguerre ℝ 1 (n - 1)).eval x * (genLaguerre ℝ 1 (n + 1)).eval x /
          ((n : ℝ) * ((n : ℝ) + 2)) =
      (normGenLaguerre 1 n).eval x ^ 2 -
        (normGenLaguerre 1 (n - 1)).eval x * (normGenLaguerre 1 (n + 1)).eval x := by
  simp only [eval_normGenLaguerre, eval_zero_genLaguerre_one, div_pow, div_mul_div_comm]
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel, Nat.cast_add, Nat.cast_one, add_assoc,
    one_add_one_eq_two]

/-- Weighted Turán inequality for `α = 1` (`1 ≤ n`, `x : ℝ`). -/
theorem genLaguerre_one_weighted_turan_nonneg {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 ≤ ((genLaguerre ℝ 1 n).eval x) ^ 2 / ((n : ℝ) + 1) ^ 2 -
      (genLaguerre ℝ 1 (n - 1)).eval x * (genLaguerre ℝ 1 (n + 1)).eval x /
        ((n : ℝ) * ((n : ℝ) + 2)) := by
  rw [genLaguerre_one_weighted_eq_norm hn x]
  exact normGenLaguerre_turan_nonneg (by norm_num) hn x

/-- Strict weighted Turán positivity for `α = 1` (`1 ≤ n`, `x : ℝ`) holds iff `x ≠ 0`. -/
theorem genLaguerre_one_weighted_turan_pos_iff {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 < ((genLaguerre ℝ 1 n).eval x) ^ 2 / ((n : ℝ) + 1) ^ 2 -
        (genLaguerre ℝ 1 (n - 1)).eval x * (genLaguerre ℝ 1 (n + 1)).eval x /
          ((n : ℝ) * ((n : ℝ) + 2)) ↔
      x ≠ 0 := by
  rw [genLaguerre_one_weighted_eq_norm hn x]
  exact normGenLaguerre_turan_pos_iff (by norm_num) hn x

/-! ### Section 4: Sharpness Witness Below `-1` (`α = -5 / 2, n = 1, x = 1`) -/

/-- At `α = -5 / 2`, `(genLaguerre ℝ (-5 / 2) 0).eval 0 = 1`. -/
theorem eval_zero_genLaguerre_neg_five_halves_zero :
    (genLaguerre ℝ (-5 / 2) 0).eval 0 = 1 := by
  simp

/-- At `α = -5 / 2`, `(genLaguerre ℝ (-5 / 2) 1).eval 0 = -3 / 2`. -/
theorem eval_zero_genLaguerre_neg_five_halves_one :
    (genLaguerre ℝ (-5 / 2) 1).eval 0 = -3 / 2 := by
  rw [eval_zero_genLaguerre, Nat.cast_one, Ring.choose_one_right]
  norm_num

/-- At `α = -5 / 2`, `(genLaguerre ℝ (-5 / 2) 2).eval 0 = 3 / 8`. -/
theorem eval_zero_genLaguerre_neg_five_halves_two :
    (genLaguerre ℝ (-5 / 2) 2).eval 0 = 3 / 8 := by
  have h := mul_eval_zero_genLaguerre_succ (-5 / 2) 1
  rw [eval_zero_genLaguerre_neg_five_halves_one] at h
  rw [eval_zero_genLaguerre] at h ⊢
  norm_num at h ⊢
  linarith

/-- Sharpness of `-1 < α` in Szegő's normalized Turán inequality: at `α = -5 / 2`, `n = 1`, and
`x = 1`, the normalized Turán expression equals `-8 / 9`. -/
theorem normGenLaguerre_turan_neg_five_halves_one :
    (normGenLaguerre (-5 / 2) 1).eval 1 ^ 2 -
      (normGenLaguerre (-5 / 2) 0).eval 1 * (normGenLaguerre (-5 / 2) 2).eval 1 = -8 / 9 := by
  have hL0 : (genLaguerre ℝ (-5 / 2) 0).eval 1 = 1 := by simp
  have hL1 : (genLaguerre ℝ (-5 / 2) 1).eval 1 = -5 / 2 := by
    rw [genLaguerre_one, eval_sub, eval_C, eval_X]; norm_num
  have hL2 : (genLaguerre ℝ (-5 / 2) 2).eval 1 = 11 / 8 := by
    have hrec := congrArg (eval 1) (genLaguerre_mul_add_two ℝ (-5 / 2) 0)
    simp only [eval_sub, eval_mul, eval_C, eval_X, hL0, hL1] at hrec
    norm_num at hrec; linarith
  rw [eval_normGenLaguerre, eval_normGenLaguerre, eval_normGenLaguerre,
    eval_zero_genLaguerre_neg_five_halves_zero, eval_zero_genLaguerre_neg_five_halves_one,
    eval_zero_genLaguerre_neg_five_halves_two, hL0, hL1, hL2]
  norm_num

/-- At `α = -5 / 2, n = 1, x = 1`, Szegő's normalized Turán expression is strictly negative. -/
theorem normGenLaguerre_turan_neg_five_halves_one_neg :
    (normGenLaguerre (-5 / 2) 1).eval 1 ^ 2 -
      (normGenLaguerre (-5 / 2) 0).eval 1 * (normGenLaguerre (-5 / 2) 2).eval 1 < 0 := by
  rw [normGenLaguerre_turan_neg_five_halves_one]
  norm_num

end SzegoTuran

end Polynomial
