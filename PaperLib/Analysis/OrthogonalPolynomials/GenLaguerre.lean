module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Generalized Laguerre Polynomials

This module defines the generalized Laguerre polynomials `Polynomial.genLaguerre K α n` in `K[X]`
over any characteristic-zero field `K` and parameter `α : K`, proves an explicit bridge to the
classical Laguerre polynomials `PaperLib.Polynomial.laguerre` (`α = 0`), establishes their
derivative shift, ladder identity, and second-order differential equation, proves that for real
`α > -1` all `n` roots are real, strictly positive, and simple via Rodrigues--Rolle induction, and
develops the ordered-zero and reciprocal-root polynomial APIs.

## Main declarations

* `Polynomial.genLaguerre`, `Polynomial.genLaguerre_def`, `Polynomial.coeff_genLaguerre`,
  `Polynomial.genLaguerre_zero`, `Polynomial.genLaguerre_one`,
  `Polynomial.eval_zero_genLaguerre`, `Polynomial.degree_genLaguerre`,
  `Polynomial.natDegree_genLaguerre`, `Polynomial.leadingCoeff_genLaguerre`,
  `Polynomial.genLaguerre_ne_zero`, `Polynomial.map_genLaguerre`: definition, coefficients, low
  degrees, exact degree, leading coefficient, and functoriality.
* `Polynomial.genLaguerre_zero_param`: bridge to `PaperLib.Polynomial.laguerre`.
* `Polynomial.derivative_genLaguerre_succ`, `Polynomial.X_mul_derivative_genLaguerre_add_mul`,
  `Polynomial.genLaguerre_ode`: derivative shift, Rodrigues ladder identity, and Laguerre ODE.
* `Polynomial.splits_genLaguerre`, `Polynomial.nodup_roots_genLaguerre`,
  `Polynomial.separable_genLaguerre`, `Polynomial.pos_of_mem_roots_genLaguerre`,
  `Polynomial.card_roots_genLaguerre`, `Polynomial.card_roots_toFinset_genLaguerre`: real splitting,
  simplicity, and strict positivity of all roots for `-1 < α`.
* `Polynomial.genLaguerreZero`, `Polynomial.genLaguerreZero_def`,
  `Polynomial.genLaguerreSmallestZero`, `Polynomial.genLaguerreSmallestZero_def`,
  `Polynomial.strictMono_genLaguerreZero`, `Polynomial.genLaguerreZero_pos`,
  `Polynomial.eval_genLaguerreZero`, `Polynomial.genLaguerreZero_mem_roots`,
  `Polynomial.mem_roots_genLaguerre_iff_exists_genLaguerreZero`,
  `Polynomial.genLaguerreSmallestZero_pos`, `Polynomial.eval_genLaguerreSmallestZero`,
  `Polynomial.genLaguerreSmallestZero_le_genLaguerreZero`,
  `Polynomial.genLaguerreSmallestZero_one`: strictly increasing enumeration of roots and smallest
  root API.
* `Polynomial.genLaguerreReciprocalCoeff`, `Polynomial.genLaguerreReciprocalCoeff_def`,
  `Polynomial.genLaguerreReciprocalPoly`, `Polynomial.genLaguerreReciprocalPoly_def`,
  `Polynomial.genLaguerreReciprocalZero`, `Polynomial.genLaguerreReciprocalZero_def`,
  `Polynomial.genLaguerreReciprocalPoly_monic`, `Polynomial.natDegree_genLaguerreReciprocalPoly`,
  `Polynomial.coeff_genLaguerreReciprocalPoly_sub`, `Polynomial.eval_genLaguerreReciprocalPoly`,
  `Polynomial.splits_genLaguerreReciprocalPoly`,
  `Polynomial.nodup_roots_genLaguerreReciprocalPoly`,
  `Polynomial.pos_of_mem_roots_genLaguerreReciprocalPoly`,
  `Polynomial.mem_roots_genLaguerreReciprocalPoly_iff`: monic reciprocal-root polynomial whose
  roots are the reciprocals of the generalized Laguerre zeros.
-/

public section

open PaperLib.Polynomial

open Finset Filter
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: Definition, Coefficients, Degree, and Bridges -/

section Algebraic

variable (K : Type*) [Field K] [CharZero K]

/-- The `n`-th generalized Laguerre polynomial $L_n^{(\alpha)}(X) \in K[X]$ over a
characteristic-zero field `K` with parameter `α : K`. -/
noncomputable def genLaguerre (α : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1), C ((-1 : K) ^ k * Ring.choose (α + n) (n - k) / (k ! : K)) * X ^ k

/-- Definitional expansion of `Polynomial.genLaguerre`. -/
theorem genLaguerre_def (α : K) (n : ℕ) :
    genLaguerre K α n =
      ∑ k ∈ range (n + 1), C ((-1 : K) ^ k * Ring.choose (α + n) (n - k) / (k ! : K)) * X ^ k :=
  by rfl

/-- Closed-form `k`-th coefficient of `genLaguerre K α n`. -/
@[simp, grind =]
theorem coeff_genLaguerre (α : K) (n k : ℕ) :
    (genLaguerre K α n).coeff k =
      if k ≤ n then (-1 : K) ^ k * Ring.choose (α + n) (n - k) / (k ! : K) else 0 := by
  rw [genLaguerre_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [ite_eq_right hk]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by have := mem_range.mp hj; omega
    simp [hjk]

/-- The degree-`0` generalized Laguerre polynomial is `1`. -/
@[simp, grind =]
theorem genLaguerre_zero (α : K) : genLaguerre K α 0 = 1 := by
  rw [genLaguerre_def, range_one, sum_singleton]
  simp

/-- The degree-`1` generalized Laguerre polynomial is `C (α + 1) - X`. -/
theorem genLaguerre_one (α : K) : genLaguerre K α 1 = C (α + 1) - X := by
  rw [genLaguerre_def, sum_range_succ, sum_range_one]
  simp only [Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
    Nat.factorial_zero, Nat.factorial_one, div_one, Ring.choose_one_right, Ring.choose_zero_right,
    map_neg, map_one]
  ring

/-- Constant-term evaluation `L_n^{(α)}(0) = Ring.choose (α + n) n`. -/
@[simp]
theorem eval_zero_genLaguerre (α : K) (n : ℕ) :
    (genLaguerre K α n).eval 0 = Ring.choose (α + n) n := by
  rw [← coeff_zero_eq_eval_zero, coeff_genLaguerre]
  simp

/-- The degree of `genLaguerre K α n` in `WithBot ℕ` is `n`. -/
@[simp]
theorem degree_genLaguerre (α : K) (n : ℕ) : (genLaguerre K α n).degree = n := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro k hk
    norm_cast at hk
    rw [coeff_genLaguerre, ite_eq_right (not_le.mpr hk)]
  · rw [coeff_genLaguerre, ite_eq_left le_rfl, Nat.sub_self, Ring.choose_zero_right, mul_one]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- The natural degree of `genLaguerre K α n` is `n`. -/
@[simp]
theorem natDegree_genLaguerre (α : K) (n : ℕ) : (genLaguerre K α n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_genLaguerre K α n)

/-- The leading coefficient of `genLaguerre K α n` is `(-1) ^ n / n !`. -/
@[simp]
theorem leadingCoeff_genLaguerre (α : K) (n : ℕ) :
    (genLaguerre K α n).leadingCoeff = (-1 : K) ^ n / (n ! : K) := by
  rw [leadingCoeff, natDegree_genLaguerre, coeff_genLaguerre, ite_eq_left le_rfl, Nat.sub_self,
    Ring.choose_zero_right, mul_one]

/-- Every generalized Laguerre polynomial is nonzero. -/
theorem genLaguerre_ne_zero (α : K) (n : ℕ) : genLaguerre K α n ≠ 0 :=
  (genLaguerre K α n).degree_ne_bot.mp (by simp)

/-- Bridge to classical Laguerre polynomials (`α = 0`):
`genLaguerre K 0 n = (PaperLib.Polynomial.laguerre n).map (algebraMap ℚ K)`. -/
theorem genLaguerre_zero_param (n : ℕ) :
    genLaguerre K 0 n = (PaperLib.Polynomial.laguerre n).map (algebraMap ℚ K) := by
  ext k
  rw [coeff_genLaguerre, coeff_map, coeff_laguerre]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, zero_add, Ring.choose_natCast, Nat.choose_symm hk]
    simp
  · rw [ite_eq_right hk, Nat.choose_eq_zero_of_lt (not_le.mp hk)]
    simp

end Algebraic

/-- Functoriality of `genLaguerre` under ring homomorphisms between characteristic-zero fields. -/
@[simp]
theorem map_genLaguerre {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α : K) (n : ℕ) :
    (genLaguerre K α n).map f = genLaguerre L (f α) n := by
  ext k
  rw [coeff_map, coeff_genLaguerre, coeff_genLaguerre]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk, ite_eq_left hk, map_div₀, map_mul, map_pow, map_neg, map_one,
      Ring.map_choose, map_add, map_natCast, map_natCast]
  · rw [ite_eq_right hk, ite_eq_right hk, map_zero]

/-! ### Section 2: Derivative Shift, Ladder Identity, and Laguerre ODE -/

section Differential

variable (K : Type*) [Field K] [CharZero K]

private lemma ring_choose_succ_mul_eq (r : K) (m : ℕ) :
    ((m : K) + 1) * Ring.choose r (m + 1) = (r - m) * Ring.choose r m := by
  have h := Ring.choose_smul_choose r (show m ≤ m + 1 from Nat.le_succ m)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  linear_combination h

/-- Derivative shift identity: `(L_{n+1}^{(α)})' = -L_n^{(α+1)}`. -/
theorem derivative_genLaguerre_succ (α : K) (n : ℕ) :
    (genLaguerre K α (n + 1)).derivative = -genLaguerre K (α + 1) n := by
  ext k
  rw [coeff_derivative, coeff_neg, coeff_genLaguerre, coeff_genLaguerre]
  by_cases hk : k ≤ n
  · have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_succ hk
    rw [ite_eq_left hk1, ite_eq_left hk, show n + 1 - (k + 1) = n - k by omega,
      show α + ((n + 1 : ℕ) : K) = α + 1 + n by push_cast; ring,
      pow_succ, Nat.factorial_succ]
    have hk_ne : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hfac : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    push_cast
    field_simp
  · have hk1 : ¬ k + 1 ≤ n + 1 := by omega
    rw [ite_eq_right hk1, ite_eq_right hk, zero_mul, neg_zero]

/-- Rodrigues ladder identity:
`X * (L_n^{(α+1)})' + (C (α + 1) - X) * L_n^{(α+1)} = C (n + 1) * L_{n+1}^{(α)}`. -/
theorem X_mul_derivative_genLaguerre_add_mul (α : K) (n : ℕ) :
    X * (genLaguerre K (α + 1) n).derivative + (C (α + 1) - X) * genLaguerre K (α + 1) n =
      C ((n : K) + 1) * genLaguerre K α (n + 1) := by
  ext k
  rw [coeff_add, sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul]
  cases k with
  | zero =>
    simp only [coeff_X_mul_zero, zero_add, sub_zero, coeff_genLaguerre, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    have h := ring_choose_succ_mul_eq K (α + 1 + n) n
    rw [show α + 1 + (n : K) - n = α + 1 by ring] at h
    rw [show α + ((n + 1 : ℕ) : K) = α + 1 + n by push_cast; ring]
    exact h.symm
  | succ m =>
    rw [coeff_X_mul, coeff_X_mul, coeff_derivative, coeff_genLaguerre, coeff_genLaguerre,
      coeff_genLaguerre]
    by_cases hm : m ≤ n
    · have hm1 : m + 1 ≤ n + 1 := Nat.succ_le_succ hm
      rw [ite_eq_left hm, ite_eq_left hm1]
      by_cases hm_lt : m + 1 ≤ n
      · rw [ite_eq_left hm_lt]
        have hsub1 : n + 1 - (m + 1) = n - m := by omega
        have hsub2 : n - m = (n - (m + 1)) + 1 := by omega
        have hm_ne : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have hch := ring_choose_succ_mul_eq K (α + 1 + n) (n - (m + 1))
        have hcast_sub : ((n - (m + 1) : ℕ) : K) = (n : K) - m - 1 := by
          rw [Nat.cast_sub hm_lt]; push_cast; ring
        rw [← hsub2, hcast_sub] at hch
        rw [hsub1, show α + ((n + 1 : ℕ) : K) = α + 1 + n by push_cast; ring,
          pow_succ, Nat.factorial_succ]
        push_cast
        field_simp
        linear_combination hch
      · rw [ite_eq_right hm_lt]
        have hmn : m = n := by omega
        subst hmn
        simp only [Nat.sub_self, Ring.choose_zero_right, mul_one, zero_mul, zero_add]
        rw [pow_succ, Nat.factorial_succ]
        have hm_ne : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hfac : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        push_cast
        field_simp
        ring
    · have hm1 : ¬ m + 1 ≤ n + 1 := by omega
      have hmlt : ¬ m + 1 ≤ n := by omega
      rw [ite_eq_right hm, ite_eq_right hmlt, ite_eq_right hm1]
      simp

/-- **Generalized Laguerre second-order differential equation**:
`X * (L_n^{(α)})'' + (C (α + 1) - X) * (L_n^{(α)})' + C n * L_n^{(α)} = 0`. -/
theorem genLaguerre_ode (α : K) (n : ℕ) :
    X * (genLaguerre K α n).derivative.derivative +
      (C (α + 1) - X) * (genLaguerre K α n).derivative +
      C (n : K) * genLaguerre K α n = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hd := derivative_genLaguerre_succ K α m
    have hlad := X_mul_derivative_genLaguerre_add_mul K α m
    rw [hd, derivative_neg, mul_neg, mul_neg]
    push_cast
    linear_combination -hlad

end Differential

/-! ### Section 3: Real Positive Simple Roots via Rodrigues--Rolle Induction -/

section RealRoots

private lemma hasDerivAt_rodrigues_aux (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ t ^ (α + 1) * Real.exp (-t) * (genLaguerre ℝ (α + 1) n).eval t)
      (((n : ℝ) + 1) * x ^ α * Real.exp (-x) * (genLaguerre ℝ α (n + 1)).eval x) x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (α + 1)) ((α + 1) * x ^ α) x := by
    have h := Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hx.ne')
    simpa [add_sub_cancel_right] using h
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (genLaguerre ℝ (α + 1) n).eval t)
      ((genLaguerre ℝ (α + 1) n).derivative.eval x) x :=
    (genLaguerre ℝ (α + 1) n).hasDerivAt x
  have hprod := (hd_pow.mul hd_exp).mul hd_poly
  refine hprod.congr_deriv ?_
  have hpow : x ^ (α + 1) = x * x ^ α := by
    rw [Real.rpow_add hx, Real.rpow_one, mul_comm]
  have hlad := congrArg (eval x) (X_mul_derivative_genLaguerre_add_mul ℝ α n)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hlad
  dsimp only [Pi.mul_apply]
  rw [hpow]
  linear_combination x ^ α * Real.exp (-x) * hlad

private lemma tendsto_rodrigues_atTop (α : ℝ) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ (α + 1) * Real.exp (-t) * (genLaguerre ℝ (α + 1) n).eval t)
      atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ t ^ (α + 1) * Real.exp (-t) * (genLaguerre ℝ (α + 1) n).eval t) =ᶠ[atTop]
      fun t : ℝ ↦ ∑ k ∈ range (n + 1),
        ((-1 : ℝ) ^ k * Ring.choose (α + 1 + n) (n - k) / (k ! : ℝ)) *
          (t ^ (α + 1 + (k : ℝ)) * Real.exp (-(1 : ℝ) * t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [genLaguerre_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, neg_one_mul]
    rw [Real.rpow_add ht (α + 1) (k : ℝ), Real.rpow_natCast]
    ring
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∑ _k ∈ range (n + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (α + 1 + (k : ℝ)) 1 zero_lt_one).const_mul _

private lemma exists_hasDerivAt_eq_zero_Ioi {f f' : ℝ → ℝ} {a : ℝ}
    (hfa : ContinuousWithinAt f (Set.Ici a) a) (ha0 : f a = 0)
    (htop : Tendsto f atTop (𝓝 0)) (hdiff : ∀ x > a, HasDerivAt f (f' x) x) :
    ∃ c > a, f' c = 0 := by
  by_cases hzero : ∀ x > a, f x = 0
  · refine ⟨a + 1, by linarith, ?_⟩
    have hconst : f =ᶠ[𝓝 (a + 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by linarith : a < a + 1)] with x hx
      exact hzero x hx
    exact (hdiff (a + 1) (by linarith)).unique
      ((hasDerivAt_const (a + 1) (0 : ℝ)).congr_of_eventuallyEq hconst)
  · push Not at hzero
    obtain ⟨x₀, hx₀a, hx₀ne⟩ := hzero
    have hpos : 0 < |f x₀| := abs_pos.mpr hx₀ne
    have hM_ev : ∀ᶠ x in atTop, |f x| < |f x₀| := by
      have hlim : Tendsto (fun x ↦ |f x|) atTop (𝓝 0) := by
        simpa using htop.abs
      exact hlim.eventually (gt_mem_nhds hpos)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hM_ev
    set b := max M (x₀ + 1)
    have hxb : x₀ < b := lt_of_lt_of_le (by linarith) (le_max_right M (x₀ + 1))
    have hab : a < b := hx₀a.trans hxb
    have hcont_Icc : ContinuousOn f (Set.Icc a b) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxa
      · exact hfa.mono Set.Icc_subset_Ici_self
      · exact (hdiff x hxa).continuousAt.continuousWithinAt
    have hM_lt : |f b| < |f x₀| := hM b (le_max_left M (x₀ + 1))
    rcases lt_or_gt_of_ne hx₀ne with hneg | hgt
    · obtain ⟨c, hcIcc, hcmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr hab.le) hcont_Icc
      have hcle : f c ≤ f x₀ := hcmin ⟨hx₀a.le, hxb.le⟩
      have hca : c ≠ a := fun h ↦ by linarith [h ▸ hcle]
      have hcb : c ≠ b := fun h ↦ by
        rw [h] at hcle
        have h1 : -|f x₀| < f b := (abs_lt.mp hM_lt).1
        rw [abs_of_neg hneg] at h1
        linarith
      have hcIoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hcIcc.1 hca.symm, lt_of_le_of_ne hcIcc.2 hcb⟩
      have hloc : IsLocalMin f c := hcmin.isLocalMin (Icc_mem_nhds hcIoo.1 hcIoo.2)
      exact ⟨c, hcIoo.1, hloc.hasDerivAt_eq_zero (hdiff c hcIoo.1)⟩
    · obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr hab.le) hcont_Icc
      have hcge : f x₀ ≤ f c := hcmax ⟨hx₀a.le, hxb.le⟩
      have hca : c ≠ a := fun h ↦ by linarith [h ▸ hcge]
      have hcb : c ≠ b := fun h ↦ by
        rw [h] at hcge
        have h1 : f b < |f x₀| := (abs_lt.mp hM_lt).2
        rw [abs_of_pos hgt] at h1
        linarith
      have hcIoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hcIcc.1 hca.symm, lt_of_le_of_ne hcIcc.2 hcb⟩
      have hloc : IsLocalMax f c := hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)
      exact ⟨c, hcIoo.1, hloc.hasDerivAt_eq_zero (hdiff c hcIoo.1)⟩

private lemma exists_strictMono_pos_roots_genLaguerre (n : ℕ) :
    ∀ α : ℝ, -1 < α →
      ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧
        ∀ i, (genLaguerre ℝ α n).eval (r i) = 0 := by
  induction n with
  | zero =>
    intro α _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro α hα
    obtain ⟨r, hr_mono, hr_pos, hr_root⟩ := ih (α + 1) (by linarith)
    let F : ℝ → ℝ := fun t ↦
      t ^ (α + 1) * Real.exp (-t) * (genLaguerre ℝ (α + 1) n).eval t
    let F' : ℝ → ℝ := fun t ↦
      ((n : ℝ) + 1) * t ^ α * Real.exp (-t) * (genLaguerre ℝ α (n + 1)).eval t
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun t : ℝ ↦ t ^ (α + 1)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
      exact (h1.mul (Real.continuous_exp.comp continuous_neg)).mul
        (genLaguerre ℝ (α + 1) n).continuous
    have hF_deriv : ∀ t > 0, HasDerivAt F (F' t) t := fun t ht ↦
      hasDerivAt_rodrigues_aux α n ht
    have hF_zero : F 0 = 0 := by
      simp [F, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
    have hF_root : ∀ i : Fin n, F (r i) = 0 := fun i ↦ by
      simp [F, hr_root i]
    have hroot_of_F' : ∀ {c : ℝ}, 0 < c → F' c = 0 → (genLaguerre ℝ α (n + 1)).eval c = 0 := by
      intro c hc hFc
      have hfac : ((n : ℝ) + 1) * c ^ α * Real.exp (-c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hc α).ne')
          (Real.exp_pos (-c)).ne'
      exact (mul_eq_zero.mp hFc).resolve_left hfac
    cases n with
    | zero =>
      obtain ⟨c, hc0, hFc⟩ := exists_hasDerivAt_eq_zero_Ioi
        hF_cont.continuousWithinAt hF_zero (tendsto_rodrigues_atTop α 0) hF_deriv
      refine ⟨fun _ ↦ c, fun i j hij ↦ by omega, fun _ ↦ hc0, fun _ ↦ hroot_of_F' hc0 hFc⟩
    | succ m =>
      have hex_first : ∃ c ∈ Set.Ioo (0 : ℝ) (r 0), (genLaguerre ℝ α (m + 2)).eval c = 0 := by
        obtain ⟨c, hcIoo, hFc⟩ := exists_hasDerivAt_eq_zero (hr_pos 0) hF_cont.continuousOn
          (hF_zero.trans (hF_root 0).symm) fun t ht ↦ hF_deriv t ht.1
        exact ⟨c, hcIoo, hroot_of_F' hcIoo.1 hFc⟩
      have hex_mid : ∀ i : Fin m,
          ∃ c ∈ Set.Ioo (r i.castSucc) (r i.succ), (genLaguerre ℝ α (m + 2)).eval c = 0 := by
        intro i
        have hlt : r i.castSucc < r i.succ := hr_mono i.castSucc_lt_succ
        obtain ⟨c, hcIoo, hFc⟩ := exists_hasDerivAt_eq_zero hlt hF_cont.continuousOn
          ((hF_root i.castSucc).trans (hF_root i.succ).symm)
          fun t ht ↦ hF_deriv t ((hr_pos i.castSucc).trans ht.1)
        exact ⟨c, hcIoo, hroot_of_F' ((hr_pos i.castSucc).trans hcIoo.1) hFc⟩
      have hex_last : ∃ c > r (Fin.last m), (genLaguerre ℝ α (m + 2)).eval c = 0 := by
        obtain ⟨c, hclast, hFc⟩ := exists_hasDerivAt_eq_zero_Ioi
          hF_cont.continuousWithinAt (hF_root (Fin.last m))
          (tendsto_rodrigues_atTop α (m + 1))
          fun t ht ↦ hF_deriv t ((hr_pos (Fin.last m)).trans ht)
        exact ⟨c, hclast, hroot_of_F' ((hr_pos (Fin.last m)).trans hclast) hFc⟩
      choose c₀ hc₀_Ioo hc₀_root using hex_first
      choose cm hcm_Ioo hcm_root using hex_mid
      choose cl hcl_gt hcl_root using hex_last
      let s : Fin (m + 2) → ℝ := fun k ↦
        if hk0 : k.val = 0 then c₀
        else if hkl : k.val ≤ m then cm ⟨k.val - 1, by omega⟩
        else cl
      have hs_pos : ∀ k : Fin (m + 2), 0 < s k := by
        intro k
        dsimp only [s]
        split_ifs with hk0 hkl
        · exact hc₀_Ioo.1
        · exact (hr_pos _).trans (hcm_Ioo _).1
        · exact (hr_pos _).trans hcl_gt
      have hs_root : ∀ k : Fin (m + 2), (genLaguerre ℝ α (m + 2)).eval (s k) = 0 := by
        intro k
        dsimp only [s]
        split_ifs with hk0 hkl
        · exact hc₀_root
        · exact hcm_root _
        · exact hcl_root
      have hs_mono : StrictMono s := by
        rw [Fin.strictMono_iff_lt_succ]
        intro k
        dsimp only [s]
        by_cases hk0 : k.val = 0
        · have hk1 : ¬ (k.succ : ℕ) = 0 := by simp
          simp only [Fin.val_castSucc, hk0, ↓reduceDIte, hk1]
          by_cases hm0 : m = 0
          · have hkl : ¬ (k.succ : ℕ) ≤ m := by simp [hk0, hm0]
            rw [dite_eq_right hkl]
            have h0last : (0 : Fin (m + 1)) = Fin.last m := by ext; simp [hm0]
            exact hc₀_Ioo.2.trans (h0last ▸ hcl_gt)
          · have hkl : (k.succ : ℕ) ≤ m := by simp [hk0]; omega
            rw [dite_eq_left hkl]
            have hidx : (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := by
              ext; simp [hk0]
            exact hc₀_Ioo.2.trans (hidx ▸ (hcm_Ioo ⟨(k.succ : ℕ) - 1, by omega⟩).1)
        · have hk1 : ¬ (k.succ : ℕ) = 0 := by simp
          have hkl0 : k.val ≤ m := by omega
          simp only [Fin.val_castSucc, hk0, ↓reduceDIte, hkl0, hk1]
          by_cases hkl1 : (k.succ : ℕ) ≤ m
          · rw [dite_eq_left hkl1]
            have hidx : (⟨k.val - 1, by omega⟩ : Fin m).succ =
                (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin m).castSucc := by
              ext; simp; omega
            exact (hcm_Ioo ⟨k.val - 1, by omega⟩).2.trans
              (hidx ▸ (hcm_Ioo ⟨(k.succ : ℕ) - 1, by omega⟩).1)
          · rw [dite_eq_right hkl1]
            have hidx : (⟨k.val - 1, by omega⟩ : Fin m).succ = Fin.last m := by
              ext; simp at hkl1 ⊢; omega
            exact (hcm_Ioo ⟨k.val - 1, by omega⟩).2.trans (hidx ▸ hcl_gt)
      exact ⟨s, hs_mono, hs_pos, hs_root⟩

private lemma roots_finset_eq_image_of_strictMono {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, 0 < r i) ∧
      (genLaguerre ℝ α n).roots.toFinset = univ.image r ∧
      (genLaguerre ℝ α n).roots.card = n ∧
      (genLaguerre ℝ α n).roots.Nodup := by
  classical
  obtain ⟨r, hr_mono, hr_pos, hr_root⟩ := exists_strictMono_pos_roots_genLaguerre n α hα
  have hne : genLaguerre ℝ α n ≠ 0 := genLaguerre_ne_zero ℝ α n
  have hsub : univ.image r ⊆ (genLaguerre ℝ α n).roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    exact hr_root i
  have hcard_img : (univ.image r).card = n := by
    rw [card_image_of_injective _ hr_mono.injective, card_fin]
  have hle1 : n ≤ (genLaguerre ℝ α n).roots.toFinset.card :=
    hcard_img.symm.trans_le (card_le_card hsub)
  have hle2 : (genLaguerre ℝ α n).roots.toFinset.card ≤ (genLaguerre ℝ α n).roots.card :=
    Multiset.toFinset_card_le _
  have hle3 : (genLaguerre ℝ α n).roots.card ≤ n := by
    simpa [natDegree_genLaguerre] using card_roots' (genLaguerre ℝ α n)
  have hcard_fin : (genLaguerre ℝ α n).roots.toFinset.card = n := le_antisymm (hle2.trans hle3) hle1
  have hcard_roots : (genLaguerre ℝ α n).roots.card = n := le_antisymm hle3 (hle1.trans hle2)
  have heq : (genLaguerre ℝ α n).roots.toFinset = univ.image r :=
    (eq_of_subset_of_card_le hsub (by rw [hcard_fin, hcard_img])).symm
  have hnodup : (genLaguerre ℝ α n).roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard_fin.trans hcard_roots.symm)
  exact ⟨r, hr_mono, hr_pos, heq, hcard_roots, hnodup⟩

/-- For `-1 < α`, the generalized Laguerre polynomial `genLaguerre ℝ α n` splits over `ℝ`. -/
theorem splits_genLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerre ℝ α n).Splits := by
  obtain ⟨_, _, _, _, hcard, _⟩ := roots_finset_eq_image_of_strictMono hα n
  rw [splits_iff_card_roots, hcard, natDegree_genLaguerre]

/-- For `-1 < α`, the roots of `genLaguerre ℝ α n` are all simple (no repeated roots). -/
theorem nodup_roots_genLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerre ℝ α n).roots.Nodup :=
  (roots_finset_eq_image_of_strictMono hα n).choose_spec.2.2.2.2

/-- For `-1 < α`, `genLaguerre ℝ α n` is separable over `ℝ`. -/
theorem separable_genLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerre ℝ α n).Separable :=
  (nodup_roots_iff_of_splits (genLaguerre_ne_zero ℝ α n) (splits_genLaguerre hα n)).mp
    (nodup_roots_genLaguerre hα n)

/-- For `-1 < α`, every root of `genLaguerre ℝ α n` is strictly positive. -/
theorem pos_of_mem_roots_genLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) {x : ℝ}
    (hx : x ∈ (genLaguerre ℝ α n).roots) : 0 < x := by
  classical
  obtain ⟨r, -, hr_pos, heq, -, -⟩ := roots_finset_eq_image_of_strictMono hα n
  have hx' : x ∈ univ.image r := heq ▸ Multiset.mem_toFinset.mpr hx
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx'
  exact hr_pos i

/-- For `-1 < α`, `genLaguerre ℝ α n` has exactly `n` real roots counted with multiplicity. -/
theorem card_roots_genLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerre ℝ α n).roots.card = n :=
  (roots_finset_eq_image_of_strictMono hα n).choose_spec.2.2.2.1

/-- For `-1 < α`, `genLaguerre ℝ α n` has exactly `n` distinct real roots. -/
theorem card_roots_toFinset_genLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerre ℝ α n).roots.toFinset.card = n := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_genLaguerre hα n), card_roots_genLaguerre hα n]

/-! ### Section 4: Ordered Zeros and Smallest Zero API -/

/-- The `k`-th smallest real zero of `genLaguerre ℝ α n` (ordered increasingly as
`x_{0,n}(α) < x_{1,n}(α) < ⋯ < x_{n-1,n}(α)` when `genLaguerre ℝ α n` has `n` distinct real
roots, and `0` otherwise). -/
noncomputable def genLaguerreZero (α : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  if h : (genLaguerre ℝ α n).roots.toFinset.card = n then
    (genLaguerre ℝ α n).roots.toFinset.orderEmbOfFin h k
  else 0

/-- Definitional expansion of `Polynomial.genLaguerreZero`. -/
theorem genLaguerreZero_def (α : ℝ) (n : ℕ) (k : Fin n) :
    genLaguerreZero α n k =
      if h : (genLaguerre ℝ α n).roots.toFinset.card = n then
        (genLaguerre ℝ α n).roots.toFinset.orderEmbOfFin h k
      else 0 :=
  by rfl

/-- The smallest real zero of `genLaguerre ℝ α n` for `0 < n` (and `0` for `n = 0`). -/
noncomputable def genLaguerreSmallestZero (α : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then genLaguerreZero α n ⟨0, h⟩ else 0

/-- Definitional expansion of `Polynomial.genLaguerreSmallestZero`. -/
theorem genLaguerreSmallestZero_def (α : ℝ) (n : ℕ) :
    genLaguerreSmallestZero α n = if h : 0 < n then genLaguerreZero α n ⟨0, h⟩ else 0 :=
  by rfl

/-- For `-1 < α`, `genLaguerreZero α n` is strictly increasing on `Fin n`. -/
theorem strictMono_genLaguerreZero {α : ℝ} (hα : -1 < α) (n : ℕ) :
    StrictMono (genLaguerreZero α n) := by
  intro i j hij
  have hcard := card_roots_toFinset_genLaguerre hα n
  simp only [genLaguerreZero_def, hcard, ↓reduceDIte]
  exact ((genLaguerre ℝ α n).roots.toFinset.orderEmbOfFin hcard).strictMono hij

/-- For `-1 < α`, every ordered zero `genLaguerreZero α n k` lies in `(genLaguerre ℝ α n).roots`. -/
theorem genLaguerreZero_mem_roots {α : ℝ} (hα : -1 < α) (n : ℕ) (k : Fin n) :
    genLaguerreZero α n k ∈ (genLaguerre ℝ α n).roots := by
  have hcard := card_roots_toFinset_genLaguerre hα n
  simp only [genLaguerreZero_def, hcard, ↓reduceDIte]
  exact Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ hcard k)

/-- For `-1 < α`, every ordered zero `genLaguerreZero α n k` is strictly positive. -/
theorem genLaguerreZero_pos {α : ℝ} (hα : -1 < α) (n : ℕ) (k : Fin n) :
    0 < genLaguerreZero α n k :=
  pos_of_mem_roots_genLaguerre hα n (genLaguerreZero_mem_roots hα n k)

/-- For `-1 < α`, `genLaguerre ℝ α n` vanishes at every `genLaguerreZero α n k`. -/
@[simp]
theorem eval_genLaguerreZero {α : ℝ} (hα : -1 < α) (n : ℕ) (k : Fin n) :
    (genLaguerre ℝ α n).eval (genLaguerreZero α n k) = 0 :=
  (mem_roots (genLaguerre_ne_zero ℝ α n)).mp (genLaguerreZero_mem_roots hα n k)

/-- Membership in `(genLaguerre ℝ α n).roots` is equivalent to being `genLaguerreZero α n k` for
some `k : Fin n`. -/
theorem mem_roots_genLaguerre_iff_exists_genLaguerreZero {α : ℝ} (hα : -1 < α) (n : ℕ) {x : ℝ} :
    x ∈ (genLaguerre ℝ α n).roots ↔ ∃ k : Fin n, genLaguerreZero α n k = x := by
  have hcard := card_roots_toFinset_genLaguerre hα n
  constructor
  · intro hx
    have hx' : x ∈ Set.range ((genLaguerre ℝ α n).roots.toFinset.orderEmbOfFin hcard) := by
      rw [range_orderEmbOfFin, mem_coe, Multiset.mem_toFinset]
      exact hx
    obtain ⟨k, hk⟩ := hx'
    exact ⟨k, by simpa [genLaguerreZero_def, hcard] using hk⟩
  · rintro ⟨k, rfl⟩
    exact genLaguerreZero_mem_roots hα n k

/-- For `-1 < α` and `0 < n`, the smallest zero `genLaguerreSmallestZero α n` is positive. -/
theorem genLaguerreSmallestZero_pos {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) :
    0 < genLaguerreSmallestZero α n := by
  simp only [genLaguerreSmallestZero_def, hn, ↓reduceDIte]
  exact genLaguerreZero_pos hα n ⟨0, hn⟩

/-- For `-1 < α` and `0 < n`, `genLaguerre ℝ α n` vanishes at `genLaguerreSmallestZero α n`. -/
@[simp]
theorem eval_genLaguerreSmallestZero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) :
    (genLaguerre ℝ α n).eval (genLaguerreSmallestZero α n) = 0 := by
  simp only [genLaguerreSmallestZero_def, hn, ↓reduceDIte]
  exact eval_genLaguerreZero hα n ⟨0, hn⟩

/-- For `-1 < α`, the smallest zero is at most every ordered zero `genLaguerreZero α n k`. -/
theorem genLaguerreSmallestZero_le_genLaguerreZero {α : ℝ} (hα : -1 < α) (n : ℕ) (k : Fin n) :
    genLaguerreSmallestZero α n ≤ genLaguerreZero α n k := by
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  simp only [genLaguerreSmallestZero_def, hn, ↓reduceDIte]
  exact (strictMono_genLaguerreZero hα n).monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val))

/-- For `-1 < α`, the unique zero of `L_1^{(α)}(X) = α + 1 - X` is `α + 1`. -/
@[simp]
theorem genLaguerreSmallestZero_one {α : ℝ} (hα : -1 < α) :
    genLaguerreSmallestZero α 1 = α + 1 := by
  have hev := eval_genLaguerreSmallestZero hα zero_lt_one
  rw [genLaguerre_one, eval_sub, eval_C, eval_X] at hev
  linarith

/-! ### Section 5: Reciprocal-Root Polynomial -/

/-- The `i`-th coefficient `b_i = n.choose i / (α + 1)_i` of the monic reciprocal-root polynomial
for `genLaguerre ℝ α n`. -/
noncomputable def genLaguerreReciprocalCoeff (α : ℝ) (n i : ℕ) : ℝ :=
  (n.choose i : ℝ) / (ascPochhammer ℝ i).eval (α + 1)

/-- Definitional expansion of `Polynomial.genLaguerreReciprocalCoeff`. -/
theorem genLaguerreReciprocalCoeff_def (α : ℝ) (n i : ℕ) :
    genLaguerreReciprocalCoeff α n i = (n.choose i : ℝ) / (ascPochhammer ℝ i).eval (α + 1) :=
  by rfl

@[simp]
theorem genLaguerreReciprocalCoeff_zero (α : ℝ) (n : ℕ) :
    genLaguerreReciprocalCoeff α n 0 = 1 := by
  simp [genLaguerreReciprocalCoeff_def]

/-- Monic reciprocal-root polynomial
`∑ i ∈ range (n + 1), C ((-1) ^ i * b_i) * X ^ (n - i)` whose roots are the reciprocals
`(genLaguerreZero α n k)⁻¹` of the zeros of `genLaguerre ℝ α n`. -/
noncomputable def genLaguerreReciprocalPoly (α : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n + 1), C ((-1 : ℝ) ^ i * genLaguerreReciprocalCoeff α n i) * X ^ (n - i)

/-- Definitional expansion of `Polynomial.genLaguerreReciprocalPoly`. -/
theorem genLaguerreReciprocalPoly_def (α : ℝ) (n : ℕ) :
    genLaguerreReciprocalPoly α n =
      ∑ i ∈ range (n + 1), C ((-1 : ℝ) ^ i * genLaguerreReciprocalCoeff α n i) * X ^ (n - i) :=
  by rfl

/-- The reciprocal zero `(genLaguerreZero α n k)⁻¹`. -/
noncomputable def genLaguerreReciprocalZero (α : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  (genLaguerreZero α n k)⁻¹

/-- Definitional expansion of `Polynomial.genLaguerreReciprocalZero`. -/
theorem genLaguerreReciprocalZero_def (α : ℝ) (n : ℕ) (k : Fin n) :
    genLaguerreReciprocalZero α n k = (genLaguerreZero α n k)⁻¹ :=
  by rfl

/-- Coefficient of `X ^ (n - i)` in `genLaguerreReciprocalPoly α n` for `i ≤ n`. -/
theorem coeff_genLaguerreReciprocalPoly_sub (α : ℝ) {n i : ℕ} (hi : i ≤ n) :
    (genLaguerreReciprocalPoly α n).coeff (n - i) =
      (-1 : ℝ) ^ i * genLaguerreReciprocalCoeff α n i := by
  rw [genLaguerreReciprocalPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j hj hji
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hne : n - i ≠ n - j := by omega
    simp [hne]
  · intro hnot; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) hnot

private lemma degree_genLaguerreReciprocalPoly_le (α : ℝ) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).degree ≤ (n : WithBot ℕ) := by
  rw [genLaguerreReciprocalPoly_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_X_pow_le (n - i))).trans ?_)
  rw [zero_add]
  exact WithBot.coe_le_coe.mpr (Nat.sub_le n i)

/-- The reciprocal-root polynomial `genLaguerreReciprocalPoly α n` has natural degree `n`. -/
@[simp]
theorem natDegree_genLaguerreReciprocalPoly (α : ℝ) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).natDegree = n := by
  refine le_antisymm (natDegree_le_of_degree_le (degree_genLaguerreReciprocalPoly_le α n))
    (le_natDegree_of_ne_zero ?_)
  have h := coeff_genLaguerreReciprocalPoly_sub α (Nat.zero_le n)
  simp only [Nat.sub_zero, pow_zero, genLaguerreReciprocalCoeff_zero, mul_one] at h
  rw [h]
  exact one_ne_zero

/-- The reciprocal-root polynomial `genLaguerreReciprocalPoly α n` is monic. -/
theorem genLaguerreReciprocalPoly_monic (α : ℝ) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).Monic := by
  rw [Monic, leadingCoeff, natDegree_genLaguerreReciprocalPoly]
  have h := coeff_genLaguerreReciprocalPoly_sub α (Nat.zero_le n)
  simpa using h

private lemma factorial_mul_choose_eq_ascPochhammer (r : ℝ) (m : ℕ) :
    (m ! : ℝ) * Ring.choose (r + m - 1) m = (ascPochhammer ℝ m).eval r := by
  have h1 : (m ! : ℝ) * Ring.multichoose r m = (ascPochhammer ℕ m).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma choose_genLaguerre_reciprocal_ratio {α : ℝ} (hα : -1 < α) {n i : ℕ} (hi : i ≤ n) :
    Ring.choose (α + n) (n - i) / ((i ! : ℝ) * Ring.choose (α + n) n) =
      genLaguerreReciprocalCoeff α n i := by
  have hαpos : 0 < α + 1 := by linarith
  have hpoch_n : 0 < (ascPochhammer ℝ n).eval (α + 1) := ascPochhammer_pos n (α + 1) hαpos
  have hpoch_i : 0 < (ascPochhammer ℝ i).eval (α + 1) := ascPochhammer_pos i (α + 1) hαpos
  have hsplit : (ascPochhammer ℝ i).eval (α + 1) *
      (((n - i)! : ℝ) * Ring.choose (α + n) (n - i)) = (n ! : ℝ) * Ring.choose (α + n) n := by
    rw [show α + (n : ℝ) = (α + 1) + n - 1 by ring,
      factorial_mul_choose_eq_ascPochhammer (α + 1) n,
      show (α + 1) + n - 1 = (α + 1 + i) + ((n - i : ℕ) : ℝ) - 1 by
        rw [Nat.cast_sub hi]; ring,
      factorial_mul_choose_eq_ascPochhammer (α + 1 + i) (n - i)]
    have hmul := congrArg (eval (α + 1)) (ascPochhammer_mul ℝ i (n - i))
    rwa [eval_mul, show (X + (i : ℝ[X])) = (X + (i : ℕ[X])).map (algebraMap ℕ ℝ) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast, Nat.add_sub_of_le hi] at hmul
  have hchoose_pos : Ring.choose (α + n) n ≠ 0 := by
    intro hz
    have := factorial_mul_choose_eq_ascPochhammer (α + 1) n
    rw [show α + 1 + n - 1 = α + n by ring, hz, mul_zero] at this
    exact hpoch_n.ne' this.symm
  have hbin : (n.choose i : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hi_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hni_ne : ((n - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - i).factorial_ne_zero
  rw [genLaguerreReciprocalCoeff_def]
  field_simp [hi_ne, hchoose_pos, hpoch_i.ne']
  refine mul_right_cancel₀ hni_ne ?_
  calc Ring.choose (α + n) (n - i) * (ascPochhammer ℝ i).eval (α + 1) * ((n - i)! : ℝ)
      = (ascPochhammer ℝ i).eval (α + 1) * (((n - i)! : ℝ) * Ring.choose (α + n) (n - i)) := by ring
    _ = (n ! : ℝ) * Ring.choose (α + n) n := hsplit
    _ = ((n.choose i : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ)) * Ring.choose (α + n) n := by rw [← hbin]
    _ = (i ! : ℝ) * Ring.choose (α + n) n * (n.choose i : ℝ) * ((n - i)! : ℝ) := by ring

/-- Pointwise evaluation identity linking `genLaguerreReciprocalPoly α n` to `genLaguerre ℝ α n`:
for `-1 < α` and `z ≠ 0`,
`P(z) = z ^ n * L_n^{(α)}(z⁻¹) / Ring.choose (α + n) n`. -/
theorem eval_genLaguerreReciprocalPoly {α : ℝ} (hα : -1 < α) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (genLaguerreReciprocalPoly α n).eval z =
      z ^ n * (genLaguerre ℝ α n).eval z⁻¹ / Ring.choose (α + n) n := by
  rw [genLaguerreReciprocalPoly_def, genLaguerre_def, eval_finsetSum, eval_finsetSum, mul_sum,
    sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [← choose_genLaguerre_reciprocal_ratio hα hin, inv_pow,
    show z ^ n * ((-1 : ℝ) ^ i * Ring.choose (α + n) (n - i) / (i ! : ℝ) * (z ^ i)⁻¹) /
        Ring.choose (α + n) n =
      (-1 : ℝ) ^ i * (Ring.choose (α + n) (n - i) / ((i ! : ℝ) * Ring.choose (α + n) n)) *
        (z ^ n / z ^ i) by ring,
    pow_sub₀ z hz hin]
  ring

/-- For `-1 < α`, `z` is a root of `genLaguerreReciprocalPoly α n` if and only if
`z ≠ 0` and `z⁻¹` is a root of `genLaguerre ℝ α n`. -/
theorem mem_roots_genLaguerreReciprocalPoly_iff {α : ℝ} (hα : -1 < α) (n : ℕ) {z : ℝ} :
    z ∈ (genLaguerreReciprocalPoly α n).roots ↔
      z ≠ 0 ∧ z⁻¹ ∈ (genLaguerre ℝ α n).roots := by
  have hPne : genLaguerreReciprocalPoly α n ≠ 0 := (genLaguerreReciprocalPoly_monic α n).ne_zero
  have hLne : genLaguerre ℝ α n ≠ 0 := genLaguerre_ne_zero ℝ α n
  have hchoose_ne : Ring.choose (α + n) n ≠ 0 := by
    intro hz
    have hpoch := ascPochhammer_pos n (α + 1) (by linarith)
    have h1 := factorial_mul_choose_eq_ascPochhammer (α + 1) n
    rw [show α + 1 + n - 1 = α + n by ring, hz, mul_zero] at h1
    exact hpoch.ne' h1.symm
  rw [mem_roots hPne, mem_roots hLne, IsRoot.def, IsRoot.def]
  constructor
  · intro hz0
    have hzne : z ≠ 0 := by
      rintro rfl
      have h0 : (genLaguerreReciprocalPoly α n).eval 0 =
          (-1 : ℝ) ^ n * genLaguerreReciprocalCoeff α n n := by
        rw [← coeff_zero_eq_eval_zero, ← Nat.sub_self n,
          coeff_genLaguerreReciprocalPoly_sub α le_rfl]
      rw [h0, genLaguerreReciprocalCoeff_def, Nat.choose_self, Nat.cast_one] at hz0
      have hne0 : (-1 : ℝ) ^ n * (1 / (ascPochhammer ℝ n).eval (α + 1)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num))
          (div_ne_zero one_ne_zero (ascPochhammer_pos n (α + 1) (by linarith)).ne')
      exact hne0 hz0
    refine ⟨hzne, ?_⟩
    rw [eval_genLaguerreReciprocalPoly hα n hzne, div_eq_zero_iff] at hz0
    exact (mul_eq_zero.mp (hz0.resolve_right hchoose_ne)).resolve_left (pow_ne_zero n hzne)
  · rintro ⟨hzne, hinv⟩
    rw [eval_genLaguerreReciprocalPoly hα n hzne, hinv, mul_zero, zero_div]

/-- For `-1 < α`, every root of `genLaguerreReciprocalPoly α n` is strictly positive. -/
theorem pos_of_mem_roots_genLaguerreReciprocalPoly {α : ℝ} (hα : -1 < α) (n : ℕ) {z : ℝ}
    (hz : z ∈ (genLaguerreReciprocalPoly α n).roots) : 0 < z := by
  have ⟨_, hinv⟩ := (mem_roots_genLaguerreReciprocalPoly_iff hα n).mp hz
  exact inv_pos.mp (pos_of_mem_roots_genLaguerre hα n hinv)

private lemma card_roots_toFinset_genLaguerreReciprocalPoly_ge {α : ℝ} (hα : -1 < α) (n : ℕ) :
    n ≤ (genLaguerreReciprocalPoly α n).roots.toFinset.card := by
  classical
  have hsub : univ.image (genLaguerreReciprocalZero α n) ⊆
      (genLaguerreReciprocalPoly α n).roots.toFinset := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots_genLaguerreReciprocalPoly_iff hα n,
      genLaguerreReciprocalZero_def, inv_inv]
    exact ⟨inv_ne_zero (genLaguerreZero_pos hα n k).ne', genLaguerreZero_mem_roots hα n k⟩
  have hinj : Function.Injective (genLaguerreReciprocalZero α n) := fun i j hij ↦
    (strictMono_genLaguerreZero hα n).injective (inv_injective hij)
  have hcard_img : (univ.image (genLaguerreReciprocalZero α n)).card = n := by
    rw [card_image_of_injective _ hinj, card_fin]
  exact hcard_img.symm.trans_le (card_le_card hsub)

/-- For `-1 < α`, `genLaguerreReciprocalPoly α n` splits over `ℝ` and has simple roots. -/
theorem splits_genLaguerreReciprocalPoly {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).Splits := by
  have hle1 := card_roots_toFinset_genLaguerreReciprocalPoly_ge hα n
  have hle2 : (genLaguerreReciprocalPoly α n).roots.toFinset.card ≤
      (genLaguerreReciprocalPoly α n).roots.card := Multiset.toFinset_card_le _
  have hle3 : (genLaguerreReciprocalPoly α n).roots.card ≤ n := by
    simpa [natDegree_genLaguerreReciprocalPoly] using card_roots' (genLaguerreReciprocalPoly α n)
  rw [splits_iff_card_roots, natDegree_genLaguerreReciprocalPoly]
  exact le_antisymm hle3 (hle1.trans hle2)

/-- For `-1 < α`, the roots of `genLaguerreReciprocalPoly α n` are all simple. -/
theorem nodup_roots_genLaguerreReciprocalPoly {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (genLaguerreReciprocalPoly α n).roots.Nodup := by
  have hle1 := card_roots_toFinset_genLaguerreReciprocalPoly_ge hα n
  have hcard : (genLaguerreReciprocalPoly α n).roots.card = n := by
    rw [← (splits_genLaguerreReciprocalPoly hα n).natDegree_eq_card_roots,
      natDegree_genLaguerreReciprocalPoly]
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm (Multiset.toFinset_card_le _) (hcard.symm ▸ hle1))

/-! ### Section 6: Non-Vacuity Witness -/

/-- Non-vacuity witness at `n = 1` and `α = 1`: `L_1^{(1)}(X) = 2 - X`, its unique zero is `2 > 0`,
and its monic reciprocal-root polynomial is `X - 1 / 2` with root `1 / 2`. -/
example :
    genLaguerre ℝ 1 1 = C 2 - X ∧
      genLaguerreSmallestZero 1 1 = 2 ∧
      genLaguerreReciprocalPoly 1 1 = X - C (1 / 2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [genLaguerre_one]; norm_num
  · rw [genLaguerreSmallestZero_one (by norm_num)]; norm_num
  · rw [genLaguerreReciprocalPoly_def, sum_range_succ, sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, one_mul, mul_one,
      genLaguerreReciprocalCoeff_def, Nat.choose_self, Nat.cast_one, ascPochhammer_one, eval_X]
    norm_num
    ring

end RealRoots

end Polynomial
