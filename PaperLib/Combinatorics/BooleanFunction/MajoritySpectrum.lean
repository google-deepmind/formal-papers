module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import PaperLib.Combinatorics.BooleanFunction.ParitySpace

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Fourier Spectrum of Odd Boolean Majority and Odd Central Binomial Bounds

This module develops textbook bounds on the odd-layer binomial coefficient $\binom{2m+1}{m}$ and
computes the exact real Fourier spectrum of the Boolean Majority function on an odd-sized
coordinate domain under standard Lean axioms.

From Wallis's inequality $(2m+1)/(2m+2) \cdot (\pi/2) \le W_m$, we establish the uniform upper
bound
$$\binom{2m+1}{m} \le \sqrt{\frac{2}{\pi}} \cdot \frac{2^{2m+1}}{\sqrt{2m+1}}$$
for all $m \ge 0$, together with the asymptotic limit
$\sqrt{2m+1} \cdot 2^{-2m}\binom{2m}{m} \to \sqrt{2/\pi}$. For the $\pm 1$-valued odd Majority
function on any finite index type $\iota$ of odd cardinality $2m + 1$, we prove that all
even-degree Fourier coefficients vanish, every level-$1$ Fourier coefficient equals
$a_{2m+1} = 2^{-2m}\binom{2m}{m}$, and every odd-degree coefficient at $|T| = 2j + 1$ satisfies
$$\binom{2m}{2j} \widehat{\mathrm{Maj}}(T) = (-1)^j \, a_{2m+1} \, \binom{m}{j},$$
yielding the uniform decay bound $|\widehat{\mathrm{Maj}}(T)| / a_{2m+1} \le 1 / m$ whenever
$1 \le j < m$.

## Main definitions

* `PaperLib.BooleanFunction.oddMajoritySign`: the $\pm 1$-valued strict Majority function on a
  finite Boolean cube $\iota \to \mathrm{Bool}$.
* `PaperLib.BooleanFunction.oddMajorityLevelOne`: the normalized central binomial quantity
  $2^{-2m} \binom{2m}{m}$, equal to each degree-$1$ Fourier coefficient of Majority on $2m + 1$
  coordinates.

## Main results

* `PaperLib.BooleanFunction.odd_central_binom_le`: $\binom{2m+1}{m} \le \sqrt{2/\pi} \cdot
  2^{2m+1} / \sqrt{2m+1}$ for all $m : \mathbb{N}$.
* `PaperLib.BooleanFunction.odd_central_binom_le_two`: $\binom{2m+1}{m} \le 2 \cdot 2^{2m+1} /
  \sqrt{2m+1}$ for all $m : \mathbb{N}$.
* `PaperLib.BooleanFunction.tendsto_sqrt_odd_mul_oddMajorityLevelOne`:
  $\sqrt{2m+1} \cdot 2^{-2m}\binom{2m}{m} \to \sqrt{2/\pi}$ as $m \to \infty$.
* `PaperLib.BooleanFunction.fourierCoeff_oddMajoritySign_of_even`: even-level Fourier coefficients
  of odd Majority vanish.
* `PaperLib.BooleanFunction.fourierCoeff_oddMajoritySign_singleton`: degree-$1$ Fourier
  coefficients of odd Majority equal `oddMajorityLevelOne m`.
* `PaperLib.BooleanFunction.choose_mul_fourierCoeff_oddMajoritySign_odd`: exact odd-level Fourier
  identity $\binom{2m}{2j} \widehat{\mathrm{Maj}}(T) = (-1)^j a_{2m+1} \binom{m}{j}$.
* `PaperLib.BooleanFunction.abs_fourierCoeff_oddMajoritySign_div_le`: higher odd-level decay
  $|\widehat{\mathrm{Maj}}(T)| / a_{2m+1} \le 1 / m$ for $|T| = 2j + 1$ with $1 \le j < m$.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  ISBN `978-1-107-03832-5`, Proposition 2.21 and Theorem 5.19.
* J. Wallis, *Arithmetica Infinitorum*, Oxford, 1656.
-/

public section

namespace PaperLib

namespace BooleanFunction

open Filter Finset Topology
open scoped BigOperators

/-- Strict majority on a finset `S` of coordinates: `true` iff strictly more than half of the
coordinates in `S` are `true`. -/
@[expose]
def strictMajorityOn {ι : Type*} (S : Finset ι) (x : ι → Bool) : Bool :=
  decide (#S < 2 * #{i ∈ S | x i = true})

/-- Majority function on `n` bits (`true` iff at least `n / 2 + 1` bits are `true`, i.e., strictly
more than half for odd `n`). -/
@[expose]
def majority (n : ℕ) (x : BitString n) : Bool :=
  strictMajorityOn univ x

private lemma chi_eq_prod_signVal {ι : Type*} (T : Finset ι) (x : ι → Bool) :
    chi ℝ T x = ∏ i ∈ T, signVal (x i) :=
  Finset.prod_congr rfl fun i _ ↦ by cases x i <;> simp [signVal]

private lemma chi_singleton {ι : Type*} (a : ι) (x : ι → Bool) :
    chi ℝ ({a} : Finset ι) x = signVal (x a) := by
  rw [chi_eq_prod_signVal, prod_singleton]

private lemma chi_union {ι : Type*} [DecidableEq ι] {A B : Finset ι} (hAB : Disjoint A B)
    (x : ι → Bool) :
    chi ℝ (A ∪ B) x = chi ℝ A x * chi ℝ B x := by
  simp only [chi_eq_prod_signVal, prod_union hAB]

private lemma chi_update_of_mem {ι : Type*} [DecidableEq ι] {T : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ T) (y : ι → Bool) (b : Bool) :
    chi ℝ T (Function.update y i₀ b) = (-1 : ℝ) ^ b.toNat * chi ℝ (T.erase i₀) y := by
  simp only [chi]
  rw [← mul_prod_erase T _ hi₀, Function.update_self]
  congr 1
  exact prod_congr rfl fun u hu ↦ by rw [Function.update_of_ne (ne_of_mem_erase hu)]

/-! ### Odd central binomial bounds and Wallis asymptotics -/

private lemma choose_odd_mul_fact_sq (m : ℕ) :
    (2 * m + 1).choose m * (m + 1) * (m.factorial) ^ 2 =
      (2 * m + 1) * (2 * m).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
  have hsub : 2 * m + 1 - m = m + 1 := by omega
  rw [hsub, Nat.factorial_succ (2 * m), Nat.factorial_succ m] at h1
  calc (2 * m + 1).choose m * (m + 1) * (m.factorial) ^ 2
      = (2 * m + 1).choose m * m.factorial * ((m + 1) * m.factorial) := by ring
    _ = (2 * m + 1) * (2 * m).factorial := h1

private lemma choose_two_mul_fact_sq (m : ℕ) :
    (2 * m).choose m * (m.factorial) ^ 2 = (2 * m).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at h1
  calc (2 * m).choose m * (m.factorial) ^ 2
      = (2 * m).choose m * m.factorial * m.factorial := by ring
    _ = (2 * m).factorial := h1

/-- For every $m : \mathbb{N}$, the middle binomial coefficient of odd order $2m + 1$ satisfies
$\binom{2m+1}{m} \le \sqrt{2/\pi} \cdot 2^{2m+1} / \sqrt{2m+1}$. -/
theorem odd_central_binom_le (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) ≤
      Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * (m : ℝ) + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hodd : 0 < 2 * (m : ℝ) + 1 := by positivity
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hmf : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2mf : 0 < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
  have hW := Real.Wallis.le_W m
  rw [Real.Wallis.W_eq_factorial_ratio] at hW
  have hrel_nat := choose_odd_mul_fact_sq m
  have hrel :
      ((2 * m + 1).choose m : ℝ) * ((m : ℝ) + 1) * (m.factorial : ℝ) ^ 2 =
        (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) := by
    exact_mod_cast hrel_nat
  -- Clear denominators in Wallis's lower bound
  have hclear :
      (2 * (m : ℝ) + 1) ^ 2 * Real.pi * ((2 * m).factorial : ℝ) ^ 2 ≤
        4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (4 * m) * (m.factorial : ℝ) ^ 4 := by
    have hd1 : 0 < 2 * (m : ℝ) + 2 := by positivity
    have hd2 : 0 < ((2 * m).factorial : ℝ) ^ 2 * (2 * (m : ℝ) + 1) := by positivity
    have hW' :
        ((2 * (m : ℝ) + 1) * Real.pi) / (2 * (2 * (m : ℝ) + 2)) ≤
          (2 : ℝ) ^ (4 * m) * (m.factorial : ℝ) ^ 4 /
            (((2 * m).factorial : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by
      convert hW using 1
      field_simp
    rw [div_le_div_iff₀ (by positivity) hd2] at hW'
    linarith
  have hsq_sub :
      Real.pi * ((2 * m + 1).choose m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 * (m.factorial : ℝ) ^ 4 ≤
        4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (4 * m) * (m.factorial : ℝ) ^ 4 := by
    calc Real.pi * ((2 * m + 1).choose m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 * (m.factorial : ℝ) ^ 4
        = Real.pi * (((2 * m + 1).choose m : ℝ) * ((m : ℝ) + 1) * (m.factorial : ℝ) ^ 2) ^ 2 := by
            ring
      _ = (2 * (m : ℝ) + 1) ^ 2 * Real.pi * ((2 * m).factorial : ℝ) ^ 2 := by
            rw [hrel]; ring
      _ ≤ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (4 * m) * (m.factorial : ℝ) ^ 4 := hclear
  have hcancel :
      Real.pi * ((m : ℝ) + 1) * ((2 * m + 1).choose m : ℝ) ^ 2 ≤
        ((2 : ℝ) ^ (2 * m + 1)) ^ 2 := by
    have hpos_f : 0 < ((m : ℝ) + 1) * (m.factorial : ℝ) ^ 4 := by positivity
    have hpow : 4 * (2 : ℝ) ^ (4 * m) = ((2 : ℝ) ^ (2 * m + 1)) ^ 2 := by
      rw [pow_add, pow_one, mul_pow]
      ring
    nlinarith
  have hsq_bound :
      ((2 * m + 1).choose m : ℝ) ^ 2 ≤
        (2 / Real.pi) * ((2 : ℝ) ^ (2 * m + 1)) ^ 2 / (2 * (m : ℝ) + 1) := by
    rw [le_div_iff₀ hodd]
    have hle2 : 2 * (m : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by linarith
    have h1 :
        Real.pi * (2 * (m : ℝ) + 1) * ((2 * m + 1).choose m : ℝ) ^ 2 ≤
          2 * ((2 : ℝ) ^ (2 * m + 1)) ^ 2 := by
      calc Real.pi * (2 * (m : ℝ) + 1) * ((2 * m + 1).choose m : ℝ) ^ 2
          ≤ Real.pi * (2 * ((m : ℝ) + 1)) * ((2 * m + 1).choose m : ℝ) ^ 2 := by gcongr
        _ = 2 * (Real.pi * ((m : ℝ) + 1) * ((2 * m + 1).choose m : ℝ) ^ 2) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ (2 * m + 1)) ^ 2 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi]
    linarith
  have hrhs_eq :
      Real.sqrt ((2 / Real.pi) * ((2 : ℝ) ^ (2 * m + 1)) ^ 2 / (2 * (m : ℝ) + 1)) =
        Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * (m : ℝ) + 1) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [← Real.sqrt_sq (Nat.cast_nonneg ((2 * m + 1).choose m)), ← hrhs_eq]
  exact Real.sqrt_le_sqrt hsq_bound

/-- Weakened constant form $\binom{2m+1}{m} \le 2 \cdot 2^{2m+1} / \sqrt{2m+1}$ deduced from
`odd_central_binom_le` via $\pi \ge 2$. -/
theorem odd_central_binom_le_two (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) ≤
      2 * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * (m : ℝ) + 1) := by
  have h1 := odd_central_binom_le m
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsqrt : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
    exact hpi2
  calc ((2 * m + 1).choose m : ℝ)
      ≤ Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * (m : ℝ) + 1) := h1
    _ ≤ 1 * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * (m : ℝ) + 1) := by gcongr
    _ ≤ 2 * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * (m : ℝ) + 1) := by gcongr; norm_num

/-- Normalized central binomial quantity $a_{2m+1} = 2^{-2m} \binom{2m}{m}$, which equals every
level-$1$ Fourier coefficient of odd Majority on $2m + 1$ bits. -/
noncomputable def oddMajorityLevelOne (m : ℕ) : ℝ :=
  ((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)

/-- The level-$1$ Majority Fourier weight `oddMajorityLevelOne m` is strictly positive. -/
theorem oddMajorityLevelOne_pos (m : ℕ) : 0 < oddMajorityLevelOne m := by
  unfold oddMajorityLevelOne
  have hc : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  positivity

private lemma sq_sqrt_odd_mul_oddMajorityLevelOne (m : ℕ) :
    (Real.sqrt (2 * (m : ℝ) + 1) * oddMajorityLevelOne m) ^ 2 = (Real.Wallis.W m)⁻¹ := by
  have hodd : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
  have hrel : ((2 * m).choose m : ℝ) * (m.factorial : ℝ) ^ 2 = ((2 * m).factorial : ℝ) := by
    exact_mod_cast choose_two_mul_fact_sq m
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [mul_pow, Real.sq_sqrt hodd, oddMajorityLevelOne, div_pow, Real.Wallis.W_eq_factorial_ratio,
    inv_div]
  have hpow : ((2 : ℝ) ^ (2 * m)) ^ 2 = (2 : ℝ) ^ (4 * m) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow, ← hrel]
  field_simp [hmf]

/-- By Wallis's product formula, $\sqrt{2m+1} \cdot 2^{-2m}\binom{2m}{m} \to \sqrt{2/\pi}$ as
$m \to \infty$. -/
theorem tendsto_sqrt_odd_mul_oddMajorityLevelOne :
    Tendsto (fun m : ℕ ↦ Real.sqrt (2 * (m : ℝ) + 1) * oddMajorityLevelOne m)
      atTop (𝓝 (Real.sqrt (2 / Real.pi))) := by
  have hinv : Tendsto (fun m : ℕ ↦ (Real.Wallis.W m)⁻¹) atTop (𝓝 ((Real.pi / 2)⁻¹)) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two.inv₀ (by positivity)
  rw [inv_div] at hinv
  have hsqrt :
      Tendsto (fun m : ℕ ↦ Real.sqrt ((Real.Wallis.W m)⁻¹)) atTop (𝓝 (Real.sqrt (2 / Real.pi))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hinv
  refine hsqrt.congr fun m ↦ ?_
  rw [← sq_sqrt_odd_mul_oddMajorityLevelOne m,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (oddMajorityLevelOne_pos m).le)]

/-! ### Exact Fourier spectrum of odd Boolean Majority -/

/-- The $\pm 1$-valued strict Majority function on a finite Boolean cube $\iota \to \mathrm{Bool}$,
sending `x` to `signVal (strictMajorityOn univ x)` (`+1` when fewer than half the bits are `true`,
`-1` when strictly more than half are `true`). -/
def oddMajoritySign {ι : Type*} [Fintype ι] (x : ι → Bool) : ℝ :=
  signVal (strictMajorityOn univ x)

/-- On `BitString (2 * m + 1)`, `oddMajoritySign` agrees pointwise with `signVal (majority _ x)`. -/
theorem oddMajoritySign_eq_signVal_majority (m : ℕ) (x : BitString (2 * m + 1)) :
    oddMajoritySign x = signVal (majority (2 * m + 1) x) := by rfl

private lemma strictMajorityOn_univ_eq_true_iff {ι : Type*} [Fintype ι] {m : ℕ}
    (hcard : Fintype.card ι = 2 * m + 1) (x : ι → Bool) :
    strictMajorityOn univ x = true ↔ m < #{i : ι | x i = true} := by
  unfold strictMajorityOn
  simp only [card_univ, hcard, decide_eq_true_iff]
  omega

private lemma oddMajoritySign_not {ι : Type*} [Fintype ι] {m : ℕ}
    (hcard : Fintype.card ι = 2 * m + 1) (x : ι → Bool) :
    oddMajoritySign (fun i ↦ !x i) = -oddMajoritySign x := by
  classical
  have hpart : #{i : ι | (!x i) = true} + #{i : ι | x i = true} = 2 * m + 1 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ x i = true)
    simpa only [Bool.not_eq_true, ← Bool.not_eq_true', card_univ, hcard, add_comm] using h
  unfold oddMajoritySign
  by_cases hx : strictMajorityOn univ x = true
  · have hlt : m < #{i : ι | x i = true} := (strictMajorityOn_univ_eq_true_iff hcard x).mp hx
    have hnot : ¬ (m < #{i : ι | (!x i) = true}) := by omega
    have hx' : strictMajorityOn univ (fun i ↦ !x i) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hnot ((strictMajorityOn_univ_eq_true_iff hcard _).mp h)
    rw [hx, hx', signVal_false, signVal_true, neg_neg]
  · have hx_f : strictMajorityOn univ x = false := Bool.eq_false_iff.mpr hx
    have hle : #{i : ι | x i = true} ≤ m :=
      not_lt.mp fun h ↦ hx ((strictMajorityOn_univ_eq_true_iff hcard x).mpr h)
    have hgt : m < #{i : ι | (!x i) = true} := by omega
    have hx' : strictMajorityOn univ (fun i ↦ !x i) = true :=
      (strictMajorityOn_univ_eq_true_iff hcard _).mpr hgt
    rw [hx_f, hx', signVal_true, signVal_false]

private lemma chi_comp_not {ι : Type*} (T : Finset ι) (x : ι → Bool) :
    chi ℝ T (fun i ↦ !x i) = (-1 : ℝ) ^ #T * chi ℝ T x := by
  simp only [chi_eq_prod_signVal, signVal_not, prod_neg]

/-- Every even-level Fourier coefficient of odd Boolean Majority vanishes. -/
theorem fourierCoeff_oddMajoritySign_of_even {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hcard : Fintype.card ι = 2 * m + 1) {T : Finset ι} (hT : Even #T) :
    fourierCoeff (oddMajoritySign (ι := ι)) T = 0 := by
  rw [fourierCoeff_eq_sum]
  let negEquiv : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x i ↦ !x i
      invFun := fun x i ↦ !x i
      left_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i)
      right_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i) }
  have hsum :
      ∑ x : ι → Bool, oddMajoritySign x * chi ℝ T x =
        -(∑ x : ι → Bool, oddMajoritySign x * chi ℝ T x) := by
    conv_lhs =>
      rw [← Equiv.sum_comp negEquiv (fun x ↦ oddMajoritySign x * chi ℝ T x)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change oddMajoritySign (fun i ↦ !x i) * chi ℝ T (fun i ↦ !x i) = _
    rw [oddMajoritySign_not hcard x, chi_comp_not T x, hT.neg_one_pow, one_mul, neg_mul]
  have hzero : ∑ x : ι → Bool, oddMajoritySign x * chi ℝ T x = 0 := by linarith
  rw [hzero, zero_div]

/-- Odd Boolean Majority has mean zero ($\widehat{\mathrm{Maj}}(\emptyset) = 0$). -/
theorem fourierCoeff_oddMajoritySign_empty {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hcard : Fintype.card ι = 2 * m + 1) :
    fourierCoeff (oddMajoritySign (ι := ι)) ∅ = 0 :=
  fourierCoeff_oddMajoritySign_of_even hcard (by simp)

/-- Pivot-differentiation reduction for odd Majority: for $i_0 \in T$ on a domain of size $2m + 1$,
$\widehat{\mathrm{Maj}}(T)$ reduces to $2^{-2m}$ times the sum of $\chi_{T \setminus \{i_0\}}$ over
balanced fibers of weight $m$ on $\iota \setminus \{i_0\}$. -/
private lemma fourierCoeff_oddMajoritySign_eq_slice_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hcard : Fintype.card ι = 2 * m + 1) {T : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ T) :
    fourierCoeff (oddMajoritySign (ι := ι)) T =
      (∑ y ∈ univ.filter (fun y : ι → Bool ↦
          y i₀ = false ∧ #{u ∈ univ.erase i₀ | y u = true} = m),
        chi ℝ (T.erase i₀) y) / (2 : ℝ) ^ (2 * m) := by
  let Base : Finset (ι → Bool) := univ.filter fun y : ι → Bool ↦ y i₀ = false
  let Slice : Finset (ι → Bool) :=
    univ.filter fun y : ι → Bool ↦ y i₀ = false ∧ #{u ∈ univ.erase i₀ | y u = true} = m
  -- Partition `univ : Finset (ι → Bool)` into `y` and `update y i₀ true` for `y ∈ Base`
  have hpart :
      ∑ x : ι → Bool, oddMajoritySign x * chi ℝ T x =
        ∑ y ∈ Base,
          (oddMajoritySign y * chi ℝ T y +
            oddMajoritySign (Function.update y i₀ true) *
              chi ℝ T (Function.update y i₀ true)) := by
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (ι → Bool)))
      (p := fun x : ι → Bool ↦ x i₀ = false)
      (f := fun x ↦ oddMajoritySign x * chi ℝ T x)
    rw [← hsplit]
    dsimp only [Base]
    rw [Finset.sum_add_distrib]
    congr 1
    refine (Finset.sum_bij (fun y _ ↦ Function.update y i₀ true) ?_ ?_ ?_ ?_).symm
    · intro y hy
      simp only [mem_filter, mem_univ, true_and, Function.update_self] at hy ⊢
      decide
    · intro y₁ hy₁ y₂ hy₂ h
      simp only [mem_filter, mem_univ, true_and] at hy₁ hy₂
      funext u
      by_cases hu : u = i₀
      · subst hu; rw [hy₁, hy₂]
      · have := congrFun h u
        simpa only [Function.update_of_ne hu] using this
    · intro x hx
      simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false] at hx
      refine ⟨Function.update x i₀ false, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, Function.update_self]
      · funext u
        by_cases hu : u = i₀
        · subst hu; simp only [Function.update_self, hx]
        · simp only [Function.update_of_ne hu]
    · intro y _; rfl
  -- Simplify each paired summand on `Base`
  have hpair :
      ∀ y ∈ Base,
        oddMajoritySign y * chi ℝ T y +
            oddMajoritySign (Function.update y i₀ true) *
              chi ℝ T (Function.update y i₀ true) =
          if #{u ∈ univ.erase i₀ | y u = true} = m then 2 * chi ℝ (T.erase i₀) y else 0 := by
    intro y hy
    simp only [Base, mem_filter, mem_univ, true_and] at hy
    have hchi0 : chi ℝ T y = chi ℝ (T.erase i₀) y := by
      conv_lhs => rw [← Function.update_eq_self i₀ y, hy]
      rw [chi_update_of_mem hi₀]
      simp only [Bool.toNat_false, pow_zero, one_mul]
    have hchi1 : chi ℝ T (Function.update y i₀ true) = -chi ℝ (T.erase i₀) y := by
      rw [chi_update_of_mem hi₀]
      simp only [Bool.toNat_true, pow_one, neg_one_mul]
    have hcnt0 : #{u : ι | y u = true} = #{u ∈ univ.erase i₀ | y u = true} := by
      congr 1
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun h ↦ ⟨fun h' ↦ (by rw [h', hy] at h; cases h), h⟩, And.right⟩
    have hcnt1 :
        #{u : ι | Function.update y i₀ true u = true} =
          #{u ∈ univ.erase i₀ | y u = true} + 1 := by
      rw [filter_congr (s := univ) (q := fun u ↦ u = i₀ ∨ (u ≠ i₀ ∧ y u = true)) fun u _ ↦ by
        by_cases hu : u = i₀ <;> simp [hu]]
      have heq :
          ({u : ι | u = i₀ ∨ u ≠ i₀ ∧ y u = true} : Finset ι) =
            insert i₀ ({u ∈ univ.erase i₀ | y u = true}) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
        tauto
      rw [heq, card_insert_of_notMem (by simp)]
    rw [hchi0, hchi1]
    set w := #{u ∈ univ.erase i₀ | y u = true}
    by_cases hwm : w = m
    · simp only [hwm, ↓reduceIte]
      have hm0 : strictMajorityOn univ y = false := by
        rw [Bool.eq_false_iff, Ne, strictMajorityOn_univ_eq_true_iff hcard, hcnt0]
        omega
      have hm1 : strictMajorityOn univ (Function.update y i₀ true) = true := by
        rw [strictMajorityOn_univ_eq_true_iff hcard, hcnt1]
        omega
      simp only [oddMajoritySign, hm0, hm1, signVal_false, signVal_true]
      ring
    · simp only [hwm, ↓reduceIte]
      rcases lt_or_gt_of_ne hwm with hlt | hgt
      · have hm0 : strictMajorityOn univ y = false := by
          rw [Bool.eq_false_iff, Ne, strictMajorityOn_univ_eq_true_iff hcard, hcnt0]
          omega
        have hm1 : strictMajorityOn univ (Function.update y i₀ true) = false := by
          rw [Bool.eq_false_iff, Ne, strictMajorityOn_univ_eq_true_iff hcard, hcnt1]
          omega
        simp only [oddMajoritySign, hm0, hm1, signVal_false]
        ring
      · have hm0 : strictMajorityOn univ y = true := by
          rw [strictMajorityOn_univ_eq_true_iff hcard, hcnt0]
          omega
        have hm1 : strictMajorityOn univ (Function.update y i₀ true) = true := by
          rw [strictMajorityOn_univ_eq_true_iff hcard, hcnt1]
          omega
        simp only [oddMajoritySign, hm0, hm1, signVal_true]
        ring
  rw [fourierCoeff_eq_sum, hcard, hpart, Finset.sum_congr rfl hpair, ← Finset.sum_filter]
  have hfilter :
      Base.filter (fun y : ι → Bool ↦ #{u ∈ univ.erase i₀ | y u = true} = m) = Slice := by
    ext y
    simp only [Base, Slice, mem_filter, mem_univ, true_and]
  rw [hfilter, ← Finset.mul_sum, pow_succ', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma card_slice_erase {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hcard : Fintype.card ι = 2 * m + 1) (i₀ : ι) :
    #(univ.filter fun y : ι → Bool ↦
        y i₀ = false ∧ #{u ∈ univ.erase i₀ | y u = true} = m) =
      (2 * m).choose m := by
  let S₀ : Finset ι := univ.erase i₀
  have hS₀ : #S₀ = 2 * m := by
    rw [card_erase_of_mem (mem_univ i₀), card_univ, hcard]
    omega
  rw [← hS₀, ← card_powersetCard]
  refine Finset.card_bij (fun y _ ↦ S₀.filter fun u ↦ y u = true) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard] at hy ⊢
    exact ⟨filter_subset _ _, hy.2⟩
  · intro y₁ hy₁ y₂ hy₂ h
    simp only [mem_filter, mem_univ, true_and] at hy₁ hy₂
    funext u
    by_cases hu : u = i₀
    · subst hu; rw [hy₁.1, hy₂.1]
    · have huS : u ∈ S₀ := mem_erase.mpr ⟨hu, mem_univ u⟩
      have hmem := Finset.ext_iff.mp h u
      simp only [mem_filter, huS, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
  · intro A hA
    rw [mem_powersetCard] at hA
    have hsub : S₀.filter (fun u ↦ decide (u ∈ A) = true) = A := by
      ext u
      simp only [mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hu ↦ ⟨hA.1 hu, hu⟩⟩
    refine ⟨fun u ↦ decide (u ∈ A), ?_, hsub⟩
    simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not]
    refine ⟨fun hi ↦ (mem_erase.mp (hA.1 hi)).1 rfl, ?_⟩
    dsimp only [S₀] at hsub
    rw [hsub]
    exact hA.2

/-- Every degree-$1$ Fourier coefficient of odd Majority on $2m + 1$ coordinates equals
`oddMajorityLevelOne m` $= 2^{-2m} \binom{2m}{m}$. -/
theorem fourierCoeff_oddMajoritySign_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hcard : Fintype.card ι = 2 * m + 1) (i₀ : ι) :
    fourierCoeff (oddMajoritySign (ι := ι)) {i₀} = oddMajorityLevelOne m := by
  rw [fourierCoeff_oddMajoritySign_eq_slice_sum hcard (mem_singleton_self i₀)]
  simp only [erase_singleton, chi_empty, sum_const, nsmul_eq_mul, mul_one,
    card_slice_erase hcard i₀, oddMajorityLevelOne]

/-- Generating-polynomial identity on a balanced slice: if $S_0$ is partitioned into $m$ `true`
coordinates and $m$ `false` coordinates of `y`, then the sum of $\chi_U(y)$ over all $2j$-element
subsets $U \subseteq S_0$ equals $(-1)^j \binom{m}{j}$. -/
private lemma sum_powersetCard_chi_eq {ι : Type*} {m j : ℕ}
    (hj : j ≤ m) (S₀ : Finset ι) (hS₀ : #S₀ = 2 * m) (y : ι → Bool)
    (hy : #{u ∈ S₀ | y u = true} = m) :
    ∑ U ∈ S₀.powersetCard (2 * j), chi ℝ U y = (-1 : ℝ) ^ j * (m.choose j : ℝ) := by
  classical
  open Polynomial in
  let P : ℝ[X] := ∏ u ∈ S₀, (1 + C (signVal (y u)) * X)
  -- Step 1: expand `P` over subsets of `S₀`
  have hP_expand :
      ∀ S : Finset ι,
        ∏ u ∈ S, (1 + C (signVal (y u)) * X : ℝ[X]) =
          ∑ U ∈ S.powerset, C (chi ℝ U y) * X ^ #U := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [prod_empty, powerset_empty, sum_singleton, chi_empty, map_one, card_empty,
        pow_zero, mul_one]
    | insert a s ha ih =>
      rw [prod_insert ha, ih, Finset.powerset_insert,
        Finset.sum_union (Finset.disjoint_iff_ne.mpr fun U₁ h₁ U₂ h₂ h ↦ by
          rw [mem_powerset] at h₁
          rw [mem_image] at h₂
          obtain ⟨V, _, rfl⟩ := h₂
          exact ha (h₁ (h ▸ mem_insert_self a V)))]
      rw [add_mul, one_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_image fun V₁ h₁ V₂ h₂ h ↦ by
        rw [mem_coe, mem_powerset] at h₁ h₂
        have ha₁ : a ∉ V₁ := fun hmem ↦ ha (h₁ hmem)
        have ha₂ : a ∉ V₂ := fun hmem ↦ ha (h₂ hmem)
        have := congrArg (fun W ↦ W.erase a) h
        simpa only [erase_insert ha₁, erase_insert ha₂] using this]
      refine Finset.sum_congr rfl fun V hV ↦ ?_
      rw [mem_powerset] at hV
      have haV : a ∉ V := fun hmem ↦ ha (hV hmem)
      have hunion : insert a V = {a} ∪ V := by ext x; simp
      have hdisj : Disjoint ({a} : Finset ι) V := disjoint_singleton_left.mpr haV
      rw [card_insert_of_notMem haV, pow_succ', hunion, chi_union hdisj, chi_singleton, map_mul]
      ring
  have hcoeff_lhs : P.coeff (2 * j) = ∑ U ∈ S₀.powersetCard (2 * j), chi ℝ U y := by
    dsimp only [P]
    rw [hP_expand S₀]
    change (Polynomial.lcoeff ℝ (2 * j)) (∑ U ∈ S₀.powerset, C (chi ℝ U y) * X ^ #U) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hfilt : S₀.powerset.filter (fun U ↦ 2 * j = #U) = S₀.powersetCard (2 * j) := by
      ext U
      simp only [mem_filter, mem_powerset, mem_powersetCard, eq_comm]
    rw [hfilt]
  -- Step 2: factor `P` into `(1 - X) ^ m * (1 + X) ^ m = (1 - X ^ 2) ^ m`
  let A : Finset ι := S₀.filter fun u ↦ y u = true
  let B : Finset ι := S₀.filter fun u ↦ y u = false
  have hAB_disj : Disjoint A B :=
    disjoint_filter.mpr fun u _ h1 h2 ↦ by rw [h1] at h2; cases h2
  have hAB_union : A ∪ B = S₀ := by
    ext u
    simp only [A, B, mem_union, mem_filter]
    cases y u <;> simp
  have hcardB : #B = m := by
    have h := card_union_of_disjoint hAB_disj
    rw [hAB_union, hS₀] at h
    dsimp only [A] at h
    omega
  have hP_factor : P = (1 - X : ℝ[X]) ^ m * (1 + X : ℝ[X]) ^ m := by
    dsimp only [P]
    rw [← hAB_union, prod_union hAB_disj]
    have hA_prod : ∏ u ∈ A, (1 + C (signVal (y u)) * X : ℝ[X]) = (1 - X) ^ m := by
      calc ∏ u ∈ A, (1 + C (signVal (y u)) * X : ℝ[X])
          = ∏ _u ∈ A, (1 - X : ℝ[X]) := by
              refine prod_congr rfl fun u hu ↦ ?_
              have hyu : y u = true := (mem_filter.mp hu).2
              rw [hyu, signVal_true, map_neg, map_one]
              ring
        _ = (1 - X) ^ #A := prod_const _
        _ = (1 - X) ^ m := by dsimp only [A]; rw [hy]
    have hB_prod : ∏ u ∈ B, (1 + C (signVal (y u)) * X : ℝ[X]) = (1 + X) ^ m := by
      calc ∏ u ∈ B, (1 + C (signVal (y u)) * X : ℝ[X])
          = ∏ _u ∈ B, (1 + X : ℝ[X]) := by
              refine prod_congr rfl fun u hu ↦ ?_
              have hyu : y u = false := (mem_filter.mp hu).2
              rw [hyu, signVal_false, map_one, one_mul]
        _ = (1 + X) ^ #B := prod_const _
        _ = (1 + X) ^ m := by rw [hcardB]
    rw [hA_prod, hB_prod]
  have hP_sq : P = ((-X ^ 2 : ℝ[X]) + 1) ^ m := by
    rw [hP_factor, ← mul_pow]
    congr 1
    ring
  have hcoeff_rhs : P.coeff (2 * j) = (-1 : ℝ) ^ j * (m.choose j : ℝ) := by
    rw [hP_sq, add_pow]
    change (Polynomial.lcoeff ℝ (2 * j))
      (∑ r ∈ range (m + 1), (-X ^ 2 : ℝ[X]) ^ r * 1 ^ (m - r) * (m.choose r : ℝ[X])) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm :
        ∀ r ∈ range (m + 1),
          (((-X ^ 2 : ℝ[X]) ^ r * 1 ^ (m - r) * (m.choose r : ℝ[X]))).coeff (2 * j) =
            if r = j then (-1 : ℝ) ^ j * (m.choose j : ℝ) else 0 := by
      intro r _
      have hrw :
          (-X ^ 2 : ℝ[X]) ^ r * 1 ^ (m - r) * (m.choose r : ℝ[X]) =
            C ((-1 : ℝ) ^ r * (m.choose r : ℝ)) * X ^ (2 * r) := by
        rw [one_pow, mul_one, neg_pow, ← pow_mul, ← C_eq_natCast]
        have hneg : (-1 : ℝ[X]) ^ r = C ((-1 : ℝ) ^ r) := by rw [map_pow, map_neg, map_one]
        rw [hneg, mul_comm (C ((-1 : ℝ) ^ r)) (X ^ (2 * r)), mul_assoc, ← map_mul,
          mul_comm (X ^ (2 * r))]
      rw [hrw, coeff_C_mul, coeff_X_pow]
      by_cases hrj : r = j
      · subst hrj; simp only [↓reduceIte, mul_one]
      · have hne2 : 2 * j ≠ 2 * r := by omega
        simp only [hne2, hrj, ↓reduceIte, mul_zero]
    have hj_mem : j ∈ range (m + 1) := mem_range.mpr (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [hj_mem, ↓reduceIte]
  linarith

/-- Permutation invariance of the balanced-slice character sum across equicardinal subsets of
$\iota \setminus \{i_0\}$. -/
private lemma slice_sum_chi_eq_of_card_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (i₀ : ι) {U₁ U₂ : Finset ι} (hU₁ : U₁ ⊆ univ.erase i₀) (hU₂ : U₂ ⊆ univ.erase i₀)
    (hcardU : #U₁ = #U₂) :
    ∑ y ∈ univ.filter (fun y : ι → Bool ↦
        y i₀ = false ∧ #{u ∈ univ.erase i₀ | y u = true} = m), chi ℝ U₁ y =
      ∑ y ∈ univ.filter (fun y : ι → Bool ↦
        y i₀ = false ∧ #{u ∈ univ.erase i₀ | y u = true} = m), chi ℝ U₂ y := by
  let S₀ : Finset ι := univ.erase i₀
  have hcomp_card : #(S₀ \ U₁) = #(S₀ \ U₂) := by
    rw [card_sdiff_of_subset hU₁, card_sdiff_of_subset hU₂, hcardU]
  have e₁ : U₁ ≃ U₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcardU])
  have e₂ : (S₀ \ U₁ : Finset ι) ≃ (S₀ \ U₂ : Finset ι) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcomp_card])
  -- Assemble a permutation `σ : ι ≃ ι` fixing `i₀` and mapping `U₁` onto `U₂`
  let toFun (u : ι) : ι :=
    if hu0 : u = i₀ then i₀
    else if hu1 : u ∈ U₁ then (e₁ ⟨u, hu1⟩).val
    else (e₂ ⟨u, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu0, mem_univ u⟩, hu1⟩⟩).val
  let invFun (v : ι) : ι :=
    if hv0 : v = i₀ then i₀
    else if hv2 : v ∈ U₂ then (e₁.symm ⟨v, hv2⟩).val
    else (e₂.symm ⟨v, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, hv2⟩⟩).val
  have hleft : Function.LeftInverse invFun toFun := by
    intro u
    by_cases hu0 : u = i₀
    · simp only [toFun, invFun, hu0, ↓reduceDIte]
    · by_cases hu1 : u ∈ U₁
      · have hne0 : (e₁ ⟨u, hu1⟩).val ≠ i₀ := (mem_erase.mp (hU₂ (e₁ ⟨u, hu1⟩).property)).1
        have hmem2 : (e₁ ⟨u, hu1⟩).val ∈ U₂ := (e₁ ⟨u, hu1⟩).property
        simp only [toFun, hu0, hu1, ↓reduceDIte, invFun, hne0, hmem2, Subtype.coe_eta,
          Equiv.symm_apply_apply]
      · have h2 := (e₂ ⟨u, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu0, mem_univ u⟩, hu1⟩⟩).property
        have hne0 :
            (e₂ ⟨u, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu0, mem_univ u⟩, hu1⟩⟩).val ≠ i₀ :=
          (mem_erase.mp (mem_sdiff.mp h2).1).1
        have hnot2 :
            (e₂ ⟨u, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hu0, mem_univ u⟩, hu1⟩⟩).val ∉ U₂ :=
          (mem_sdiff.mp h2).2
        simp only [toFun, hu0, hu1, ↓reduceDIte, invFun, hne0, hnot2, Subtype.coe_eta,
          Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro v
    by_cases hv0 : v = i₀
    · simp only [toFun, invFun, hv0, ↓reduceDIte]
    · by_cases hv2 : v ∈ U₂
      · have hne0 : (e₁.symm ⟨v, hv2⟩).val ≠ i₀ :=
          (mem_erase.mp (hU₁ (e₁.symm ⟨v, hv2⟩).property)).1
        have hmem1 : (e₁.symm ⟨v, hv2⟩).val ∈ U₁ := (e₁.symm ⟨v, hv2⟩).property
        simp only [invFun, hv0, hv2, ↓reduceDIte, toFun, hne0, hmem1, Subtype.coe_eta,
          Equiv.apply_symm_apply]
      · have h1 := (e₂.symm ⟨v, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, hv2⟩⟩).property
        have hne0 :
            (e₂.symm ⟨v, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, hv2⟩⟩).val ≠ i₀ :=
          (mem_erase.mp (mem_sdiff.mp h1).1).1
        have hnot1 :
            (e₂.symm ⟨v, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0, mem_univ v⟩, hv2⟩⟩).val ∉ U₁ :=
          (mem_sdiff.mp h1).2
        simp only [invFun, hv0, hv2, ↓reduceDIte, toFun, hne0, hnot1, Subtype.coe_eta,
          Equiv.apply_symm_apply]
  let σ : ι ≃ ι := ⟨toFun, invFun, hleft, hright⟩
  have hσ_i₀ : σ i₀ = i₀ := by simp [σ, toFun]
  have hσ_symm_i₀ : σ.symm i₀ = i₀ := σ.symm_apply_eq.mpr hσ_i₀.symm
  have hσ_U : U₁.map σ.toEmbedding = U₂ := by
    ext v
    rw [Finset.mem_map]
    simp only [Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨u, hu1, rfl⟩
      have hu0 : u ≠ i₀ := (mem_erase.mp (hU₁ hu1)).1
      simpa only [σ, Equiv.coe_fn_mk, toFun, hu0, hu1, ↓reduceDIte] using (e₁ ⟨u, hu1⟩).property
    · intro hv2
      refine ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩
      have hv0 : v ≠ i₀ := (mem_erase.mp (hU₂ hv2)).1
      simpa only [σ, Equiv.coe_fn_symm_mk, invFun, hv0, hv2, ↓reduceDIte] using
        (e₁.symm ⟨v, hv2⟩).property
  refine Finset.sum_bij (fun y _ ↦ y ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hy ⊢
    rw [hσ_symm_i₀]
    refine ⟨hy.1, ?_⟩
    rw [← hy.2]
    refine Finset.card_bij (fun v _ ↦ σ.symm v) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hv ⊢
      exact ⟨fun h ↦ hv.1 (σ.symm.injective (h.trans hσ_symm_i₀.symm)), hv.2⟩
    · intro v₁ _ v₂ _ h; exact σ.symm.injective h
    · intro u hu
      simp only [mem_filter, mem_erase, mem_univ, and_true] at hu
      refine ⟨σ u, ?_, σ.symm_apply_apply u⟩
      simp only [mem_filter, mem_erase, mem_univ, and_true, σ.symm_apply_apply]
      exact ⟨fun h ↦ hu.1 (σ.injective (h.trans hσ_i₀.symm)), hu.2⟩
  · intro y₁ _ y₂ _ h
    funext u
    have := congrFun h (σ u)
    simpa only [Function.comp_apply, σ.symm_apply_apply] using this
  · intro z hz
    refine ⟨z ∘ σ, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Function.comp_apply, hσ_i₀] at hz ⊢
      refine ⟨hz.1, ?_⟩
      rw [← hz.2]
      refine Finset.card_bij (fun u _ ↦ σ u) ?_ ?_ ?_
      · intro u hu
        simp only [mem_filter, mem_erase, mem_univ, and_true] at hu ⊢
        exact ⟨fun h ↦ hu.1 (σ.injective (h.trans hσ_i₀.symm)), hu.2⟩
      · intro u₁ _ u₂ _ h; exact σ.injective h
      · intro v hv
        simp only [mem_filter, mem_erase, mem_univ, and_true] at hv
        refine ⟨σ.symm v, ?_, σ.apply_symm_apply v⟩
        simp only [mem_filter, mem_erase, mem_univ, and_true, σ.apply_symm_apply]
        exact ⟨fun h ↦ hv.1 (σ.symm.injective (h.trans hσ_symm_i₀.symm)), hv.2⟩
    · funext v; simp only [Function.comp_apply, σ.apply_symm_apply]
  · intro y _
    simp only [chi_eq_prod_signVal, ← hσ_U, prod_map, Equiv.coe_toEmbedding, Function.comp_apply,
      σ.symm_apply_apply]

/-- Exact formula for odd-level Fourier coefficients of odd Majority: on any coordinate set $\iota$
of size $2m + 1$, every subset $T \subseteq \iota$ of odd size $|T| = 2j + 1$ satisfies
$$\binom{2m}{2j} \widehat{\mathrm{Maj}}(T) = (-1)^j \, a_{2m+1} \, \binom{m}{j}.$$ -/
theorem choose_mul_fourierCoeff_oddMajoritySign_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m j : ℕ} (hcard : Fintype.card ι = 2 * m + 1) {T : Finset ι} (hT : #T = 2 * j + 1) :
    ((2 * m).choose (2 * j) : ℝ) * fourierCoeff (oddMajoritySign (ι := ι)) T =
      (-1 : ℝ) ^ j * oddMajorityLevelOne m * (m.choose j : ℝ) := by
  have hj : j ≤ m := by
    have hle : #T ≤ Fintype.card ι := card_le_univ T
    omega
  have hne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  let S₀ : Finset ι := univ.erase i₀
  have hS₀ : #S₀ = 2 * m := by
    rw [card_erase_of_mem (mem_univ i₀), card_univ, hcard]
    omega
  have hT'_sub : T.erase i₀ ⊆ S₀ := erase_subset_erase i₀ (subset_univ T)
  have hT'_card : #(T.erase i₀) = 2 * j := by
    rw [card_erase_of_mem hi₀, hT]
    omega
  rw [fourierCoeff_oddMajoritySign_eq_slice_sum hcard hi₀, ← mul_div_assoc]
  let Slice : Finset (ι → Bool) :=
    univ.filter fun y : ι → Bool ↦ y i₀ = false ∧ #{u ∈ S₀ | y u = true} = m
  have hsymm :
      ((2 * m).choose (2 * j) : ℝ) * ∑ y ∈ Slice, chi ℝ (T.erase i₀) y =
        ∑ y ∈ Slice, ∑ U ∈ S₀.powersetCard (2 * j), chi ℝ U y := by
    have hcard_pow : (#(S₀.powersetCard (2 * j)) : ℝ) = ((2 * m).choose (2 * j) : ℝ) := by
      rw [card_powersetCard, hS₀]
    rw [← hcard_pow, ← nsmul_eq_mul, ← sum_const]
    refine (sum_congr rfl fun U hU ↦ ?_).trans sum_comm
    rw [mem_powersetCard] at hU
    exact (slice_sum_chi_eq_of_card_eq i₀ hU.1 hT'_sub (hU.2.trans hT'_card.symm)).symm
  change (((2 * m).choose (2 * j) : ℝ) * ∑ y ∈ Slice, chi ℝ (T.erase i₀) y) /
      (2 : ℝ) ^ (2 * m) = _
  rw [hsymm]
  have hinner :
      ∀ y ∈ Slice,
        ∑ U ∈ S₀.powersetCard (2 * j), chi ℝ U y = (-1 : ℝ) ^ j * (m.choose j : ℝ) := by
    intro y hy
    exact sum_powersetCard_chi_eq hj S₀ hS₀ y (mem_filter.mp hy).2.2
  rw [Finset.sum_congr rfl hinner, sum_const, card_slice_erase hcard i₀, nsmul_eq_mul]
  unfold oddMajorityLevelOne
  ring

private lemma le_choose_of_one_le_of_lt {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    m ≤ m.choose j := by
  induction m generalizing j with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne j 1 with rfl | hj1
    · simp
    · rcases eq_or_ne j n with rfl | hjn
      · rw [Nat.choose_succ_self_right]
      · have hj' : 1 ≤ j := hj
        have hlt : j < n := by omega
        have h1 : n ≤ n.choose j := ih hj' hlt
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have h2 : 1 ≤ n.choose k := Nat.choose_pos (by omega)
        rw [Nat.choose_succ_succ]
        omega

/-- Uniform decay bound for higher odd-degree Fourier coefficients of Majority: for $|T| = 2j + 1$
with $1 \le j < m$,
$$|\widehat{\mathrm{Maj}}(T)| / a_{2m+1} \le \frac{1}{m}.$$ -/
theorem abs_fourierCoeff_oddMajoritySign_div_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m j : ℕ} (hcard : Fintype.card ι = 2 * m + 1) {T : Finset ι} (hT : #T = 2 * j + 1)
    (hj : 1 ≤ j) (hjm : j < m) :
    |fourierCoeff (oddMajoritySign (ι := ι)) T| / oddMajorityLevelOne m ≤ 1 / (m : ℝ) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < oddMajorityLevelOne m := oddMajorityLevelOne_pos m
  have h2m_pos : 0 < ((2 * m).choose (2 * j) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hid := choose_mul_fourierCoeff_oddMajoritySign_odd hcard hT
  have habs :
      ((2 * m).choose (2 * j) : ℝ) * |fourierCoeff (oddMajoritySign (ι := ι)) T| =
        oddMajorityLevelOne m * (m.choose j : ℝ) := by
    have h1 := congrArg abs hid
    simp only [abs_mul, abs_neg_one_pow, one_mul, abs_of_pos h2m_pos, abs_of_pos ha_pos,
      Nat.abs_cast] at h1
    exact h1
  -- Vandermonde: `(m.choose j)^2 ≤ (2 * m).choose (2 * j)`
  have hvand : m.choose j * m.choose j ≤ (2 * m).choose (2 * j) := by
    have h2m_eq : 2 * m = m + m := by omega
    rw [h2m_eq, Nat.add_choose_eq]
    have hmem : (j, j) ∈ Finset.antidiagonal (2 * j) := by
      rw [Finset.mem_antidiagonal]
      omega
    exact Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ m.choose ij.1 * m.choose ij.2)
      (fun _ _ ↦ Nat.zero_le _) hmem
  have hm_le : m ≤ m.choose j := le_choose_of_one_le_of_lt hj hjm
  have hprod_nat : m * m.choose j ≤ (2 * m).choose (2 * j) :=
    (Nat.mul_le_mul_right (m.choose j) hm_le).trans hvand
  have hprod_real : (m : ℝ) * (m.choose j : ℝ) ≤ ((2 * m).choose (2 * j) : ℝ) := by
    exact_mod_cast hprod_nat
  rw [div_le_div_iff₀ ha_pos hm_pos, one_mul]
  calc |fourierCoeff (oddMajoritySign (ι := ι)) T| * (m : ℝ)
      = (((2 * m).choose (2 * j) : ℝ) * |fourierCoeff (oddMajoritySign (ι := ι)) T|) *
          (m : ℝ) / ((2 * m).choose (2 * j) : ℝ) := by field_simp [h2m_pos.ne']
    _ = oddMajorityLevelOne m * ((m : ℝ) * (m.choose j : ℝ)) /
          ((2 * m).choose (2 * j) : ℝ) := by rw [habs]; ring
    _ ≤ oddMajorityLevelOne m * ((2 * m).choose (2 * j) : ℝ) /
          ((2 * m).choose (2 * j) : ℝ) := by gcongr
    _ = oddMajorityLevelOne m := mul_div_cancel_right₀ _ h2m_pos.ne'

private example :
    fourierCoeff (oddMajoritySign (ι := Fin 3)) {0} = oddMajorityLevelOne 1 ∧
      |fourierCoeff (oddMajoritySign (ι := Fin 5)) {0, 1, 2}| / oddMajorityLevelOne 2 ≤ 1 / 2 := by
  refine ⟨fourierCoeff_oddMajoritySign_singleton (Fintype.card_fin 3) 0, ?_⟩
  have h := abs_fourierCoeff_oddMajoritySign_div_le (ι := Fin 5) (m := 2) (j := 1)
    (Fintype.card_fin 5) (T := ({0, 1, 2} : Finset (Fin 5))) (by decide) le_rfl (by omega)
  norm_num at h ⊢
  exact h

end BooleanFunction

end PaperLib
