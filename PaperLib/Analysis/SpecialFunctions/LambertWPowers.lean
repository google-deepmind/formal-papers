module

public import PaperLib.Analysis.SpecialFunctions.LambertWSeries
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Power Series of Powers of the Principal Lambert $W$ Function

This module establishes the Maclaurin power series expansions of powers $(-W_0(-x))^r$ and
$(W_0(x))^r$ for positive integers $r \ge 1$ on the convergence interval $(-e^{-1}, e^{-1})$,
corresponding to the classical Lagrange–Bürmann / Gessel identity:
$$[W_0(x)]^r = (-r) \sum_{s=r}^{\infty} \frac{(-s)^{s - r - 1}}{(s - r)!} x^s, \qquad
  [-W_0(-x)]^r = r \sum_{s=r}^{\infty} \frac{s^{s - r - 1}}{(s - r)!} x^s.$$
It also derives the unrooted labeled-tree generating series
$$\sum_{s=1}^{\infty} \frac{s^{s-2}}{s!} x^s = -W_0(-x) - \frac{1}{2} [W_0(-x)]^2$$
on $(-e^{-1}, e^{-1})$.

## Main declarations

- `Real.cayleyTreePowTerm`, `Real.cayleyTreePowTerm_def`: terms
  $r \cdot s^{s - r - 1} / (s - r)! \cdot x^s$ for $s \ge r$ (with $s = r$ equal to $x^r$).
- `Real.lambertWPowTerm`, `Real.lambertWPowTerm_def`: signed terms
  $(-r) \cdot (-s)^{s - r - 1} / (s - r)! \cdot x^s$ for $s \ge r$ (with $s = r$ equal to $x^r$).
- `Real.cayleyUnrootedTreeTerm`, `Real.cayleyUnrootedTreeTerm_def`: unrooted labeled-tree
  generating terms $s^{s - 2} / s! \cdot x^s$ for $s \ge 1$.
- `Real.summable_norm_cayleyTreePowTerm`, `Real.summable_cayleyTreePowTerm`,
  `Real.summable_lambertWPowTerm`, `Real.summable_cayleyUnrootedTreeTerm`:
  absolute and unconditional summability on $(-e^{-1}, e^{-1})$.
- `Real.hasSum_neg_lambertW_neg_pow`, `Real.tsum_neg_lambertW_neg_pow`,
  `Real.hasSum_lambertW_pow`, `Real.tsum_lambertW_pow`: exact power-series expansions of
  $(-W_0(-x))^r$ and $(W_0(x))^r$ for every $r \ge 1$ and $|x| < e^{-1}$.
- `Real.hasSum_cayleyUnrootedTreeTerm`, `Real.tsum_cayleyUnrootedTreeTerm`: exact closed form
  $\sum_{s=1}^{\infty} \frac{s^{s-2}}{s!} x^s = -W_0(-x) - \frac{1}{2} [W_0(-x)]^2$ for
  $|x| < e^{-1}$.
- `Real.tsum_neg_lambertW_neg_pow_two_witness`, `Real.tsum_cayleyUnrootedTreeTerm_witness`:
  concrete evaluation witnesses at $x = 1/4 < e^{-1}$.

## References

* Barak Budnick, Ofer Biham, Eytan Katzav, *The distribution of shortest path lengths on trees
  of a given size in subcritical Erdos-Renyi networks*, arXiv:2310.01591 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Nat

namespace Real

/-! ### Power series terms for powers of `W_0` and unrooted trees -/

/-- The `s`-th term of the Maclaurin expansion of `(-lambertW (-x)) ^ r` for `r ≥ 1`:
`0` for `s < r`, `x ^ r` for `s = r`, and `r * s ^ (s - r - 1) / (s - r)! * x ^ s` for `s > r`. -/
noncomputable def cayleyTreePowTerm (r s : ℕ) (x : ℝ) : ℝ :=
  if r = 0 then (if s = 0 then 1 else 0)
  else if s < r then 0
  else if s = r then x ^ r
  else ((r : ℝ) * (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ)) * x ^ s

/-- Definitional unfolding of `Real.cayleyTreePowTerm`. -/
theorem cayleyTreePowTerm_def (r s : ℕ) (x : ℝ) :
    cayleyTreePowTerm r s x =
      if r = 0 then (if s = 0 then 1 else 0)
      else if s < r then 0
      else if s = r then x ^ r
      else ((r : ℝ) * (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ)) * x ^ s := by
  rfl

/-- The `s`-th term of the Maclaurin expansion of `(lambertW x) ^ r` for `r ≥ 1`:
`0` for `s < r`, `x ^ r` for `s = r`, and
`(-r) * (-s) ^ (s - r - 1) / (s - r)! * x ^ s` for `s > r`. -/
noncomputable def lambertWPowTerm (r s : ℕ) (x : ℝ) : ℝ :=
  if r = 0 then (if s = 0 then 1 else 0)
  else if s < r then 0
  else if s = r then x ^ r
  else ((-(r : ℝ)) * (-(s : ℝ)) ^ (s - r - 1) / ((s - r).factorial : ℝ)) * x ^ s

/-- Definitional unfolding of `Real.lambertWPowTerm`. -/
theorem lambertWPowTerm_def (r s : ℕ) (x : ℝ) :
    lambertWPowTerm r s x =
      if r = 0 then (if s = 0 then 1 else 0)
      else if s < r then 0
      else if s = r then x ^ r
      else ((-(r : ℝ)) * (-(s : ℝ)) ^ (s - r - 1) / ((s - r).factorial : ℝ)) * x ^ s := by
  rfl

/-- Unrooted labeled-tree generating term `s ^ (s - 2) / s! * x ^ s` (`0` at `s = 0`,
`x` at `s = 1`, and `s ^ (s - 2) / s! * x ^ s` for `s ≥ 2`). -/
noncomputable def cayleyUnrootedTreeTerm (s : ℕ) (x : ℝ) : ℝ :=
  if s = 0 then 0
  else if s = 1 then x
  else ((s : ℝ) ^ (s - 2) / (s.factorial : ℝ)) * x ^ s

/-- Definitional unfolding of `Real.cayleyUnrootedTreeTerm`. -/
theorem cayleyUnrootedTreeTerm_def (s : ℕ) (x : ℝ) :
    cayleyUnrootedTreeTerm s x =
      if s = 0 then 0
      else if s = 1 then x
      else ((s : ℝ) ^ (s - 2) / (s.factorial : ℝ)) * x ^ s := by
  rfl

@[simp]
theorem cayleyTreePowTerm_zero (x : ℝ) : cayleyTreePowTerm 0 0 x = 1 := by
  simp [cayleyTreePowTerm_def]

@[simp]
theorem cayleyTreePowTerm_one (s : ℕ) (x : ℝ) :
    cayleyTreePowTerm 1 s x = treeSeriesTerm s x := by
  rcases s with _ | _ | k
  · simp [cayleyTreePowTerm_def, treeSeriesTerm_def]
  · simp [cayleyTreePowTerm_def, treeSeriesTerm_def]
  · rw [cayleyTreePowTerm_def, treeSeriesTerm_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ (k + 2 < 1) by omega,
      show k + 2 ≠ 1 by omega, Nat.cast_one, one_mul, show k + 2 - 1 = k + 1 by omega]
    have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hpow : ((k + 2 : ℕ) : ℝ) ^ (k + 1) =
        ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ k := pow_succ' _ _
    have hne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, hpow]
    field_simp [hne]
    push_cast
    ring

/-- For `s < r`, `cayleyTreePowTerm r s x = 0`. -/
theorem cayleyTreePowTerm_of_lt {r s : ℕ} (hr : 1 ≤ r) (hs : s < r) (x : ℝ) :
    cayleyTreePowTerm r s x = 0 := by
  simp [cayleyTreePowTerm_def, show r ≠ 0 by omega, hs]

/-- At `s = r ≥ 1`, `cayleyTreePowTerm r r x = x ^ r`. -/
theorem cayleyTreePowTerm_self {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    cayleyTreePowTerm r r x = x ^ r := by
  simp [cayleyTreePowTerm_def, show r ≠ 0 by omega]

/-- For `r < s`, `cayleyTreePowTerm r s x = r * s ^ (s - r - 1) / (s - r)! * x ^ s`. -/
theorem cayleyTreePowTerm_of_gt {r s : ℕ} (hr : 1 ≤ r) (hs : r < s) (x : ℝ) :
    cayleyTreePowTerm r s x =
      ((r : ℝ) * (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ)) * x ^ s := by
  simp [cayleyTreePowTerm_def, show r ≠ 0 by omega, show ¬ (s < r) by omega, show s ≠ r by omega]

/-- Sign duality between `lambertWPowTerm` and `cayleyTreePowTerm`. -/
theorem lambertWPowTerm_eq_neg_pow_cayleyTreePowTerm (r s : ℕ) (x : ℝ) :
    lambertWPowTerm r s x = (-1 : ℝ) ^ r * cayleyTreePowTerm r s (-x) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [lambertWPowTerm_def, cayleyTreePowTerm_def]
    split_ifs <;> simp
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    rcases lt_trichotomy s r with hs | hsr | hs
    · have h1 : lambertWPowTerm r s x = 0 := by
        simp [lambertWPowTerm_def, hr0, hs]
      rw [h1, cayleyTreePowTerm_of_lt hr hs, mul_zero]
    · subst s
      have h1 : lambertWPowTerm r r x = x ^ r := by
        simp [lambertWPowTerm_def, hr0]
      rw [h1, cayleyTreePowTerm_self hr, neg_pow x r]
      have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← pow_add, show r + r = 2 * r by ring, pow_mul]
        norm_num
      calc
        x ^ r = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * x ^ r := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * x ^ r) := by ring
    · have h1 : lambertWPowTerm r s x =
          ((-(r : ℝ)) * (-(s : ℝ)) ^ (s - r - 1) / ((s - r).factorial : ℝ)) * x ^ s := by
        simp [lambertWPowTerm_def, hr0, show ¬ (s < r) by omega, show s ≠ r by omega]
      rw [h1, cayleyTreePowTerm_of_gt hr hs]
      have hs_eq :
          (-(s : ℝ)) ^ (s - r - 1) = (-1 : ℝ) ^ (s - r - 1) * (s : ℝ) ^ (s - r - 1) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hx_eq : (-x) ^ s = (-1 : ℝ) ^ s * x ^ s := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hs_eq, hx_eq]
      have hsign : (-1 : ℝ) * (-1 : ℝ) ^ (s - r - 1) = (-1 : ℝ) ^ r * (-1 : ℝ) ^ s := by
        rw [← pow_succ', show (s - r - 1) + 1 = s - r by omega]
        calc
          (-1 : ℝ) ^ (s - r) = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ (s - r) := by
            rw [← pow_add, show r + r = 2 * r by ring, pow_mul]
            norm_num
          _ = (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ (s - r)) := by ring
          _ = (-1 : ℝ) ^ r * (-1 : ℝ) ^ s := by rw [← pow_add, Nat.add_sub_of_le hs.le]
      calc
        (-(r : ℝ) * ((-1 : ℝ) ^ (s - r - 1) * (s : ℝ) ^ (s - r - 1)) /
            ((s - r).factorial : ℝ)) * x ^ s
            = ((-1 : ℝ) * (-1 : ℝ) ^ (s - r - 1)) *
                ((r : ℝ) * (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ) * x ^ s) := by ring
        _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ s) *
              ((r : ℝ) * (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ) * x ^ s) := by
            rw [hsign]
        _ = (-1 : ℝ) ^ r *
              ((r : ℝ) * (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ) *
                ((-1 : ℝ) ^ s * x ^ s)) := by ring

/-! ### Absolute summability and Cauchy-product power series for `(-W_0(-x))^r` -/

private lemma nat_pow_div_factorial_le_exp_pow (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ exp 1 ^ n := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) (n + 1)
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (n : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [← Real.exp_one_rpow, Real.rpow_natCast] at hsum
  exact hterm.trans hsum

private lemma factorial_le_factorial_mul_pow {k s : ℕ} (hks : k ≤ s) :
    s.factorial ≤ k.factorial * s ^ (s - k) := by
  induction hks with
  | refl => simp
  | @step m hm ih =>
    rw [Nat.factorial_succ, Nat.succ_sub hm, pow_succ']
    have hpow : m ^ (m - k) ≤ (m + 1) ^ (m - k) :=
      Nat.pow_le_pow_left (Nat.le_succ m) (m - k)
    calc
      (m + 1) * m.factorial ≤ (m + 1) * (k.factorial * (m + 1) ^ (m - k)) :=
        Nat.mul_le_mul_left _ (ih.trans (Nat.mul_le_mul_left _ hpow))
      _ = k.factorial * ((m + 1) * (m + 1) ^ (m - k)) := by ring

/-- Absolute summability of `Real.cayleyTreePowTerm r s x` for `|x| < exp (-1)`. -/
theorem summable_norm_cayleyTreePowTerm (r : ℕ) {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun s : ℕ ↦ ‖cayleyTreePowTerm r s x‖ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun s hs ↦ ?_
    have hs0 : s ≠ 0 := by simpa using hs
    simp [cayleyTreePowTerm_def, hs0]
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hxe : |x| * exp 1 < 1 := by
      rw [exp_neg] at hx
      calc
        |x| * exp 1 < (exp 1)⁻¹ * exp 1 :=
          mul_lt_mul_of_pos_right hx (exp_pos 1)
        _ = 1 := inv_mul_cancel₀ (exp_pos 1).ne'
    have hgeom : Summable fun s : ℕ ↦ (r : ℝ) * (|x| * exp 1) ^ s :=
      (summable_geometric_of_lt_one (by positivity) hxe).mul_left (r : ℝ)
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    rcases lt_trichotomy s r with hs | hsr | hs
    · rw [cayleyTreePowTerm_of_lt hr hs, norm_zero]
      positivity
    · subst s
      rw [cayleyTreePowTerm_self hr, Real.norm_eq_abs, abs_pow, mul_pow]
      have h1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      have he1 : 1 ≤ exp 1 ^ r := one_le_pow₀ (Real.one_le_exp zero_le_one)
      calc
        |x| ^ r = 1 * (|x| ^ r * 1) := by ring
        _ ≤ (r : ℝ) * (|x| ^ r * exp 1 ^ r) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left he1 (pow_nonneg (abs_nonneg x) r))
            (by positivity) (by positivity)
    · rw [cayleyTreePowTerm_of_gt hr hs, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_nonneg (by positivity)]
      have hsub_le : s - r ≤ s := Nat.sub_le s r
      have hcoeff :
          (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ) ≤ exp 1 ^ s := by
        have h1 : (s : ℝ) ^ (s - r - 1) ≤ (s : ℝ) ^ (s - r) :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)
        have h2 : (s : ℝ) ^ (s - r) / ((s - r).factorial : ℝ) ≤
            (s : ℝ) ^ s / (s.factorial : ℝ) := by
          have hprod : (s.factorial : ℝ) ≤
              ((s - r).factorial : ℝ) * (s : ℝ) ^ (s - (s - r)) := by
            exact_mod_cast factorial_le_factorial_mul_pow hsub_le
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
            (Nat.cast_pos.mpr (Nat.factorial_pos _))]
          calc
            (s : ℝ) ^ (s - r) * (s.factorial : ℝ) ≤
                (s : ℝ) ^ (s - r) * (((s - r).factorial : ℝ) * (s : ℝ) ^ (s - (s - r))) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = ((s : ℝ) ^ (s - r) * (s : ℝ) ^ (s - (s - r))) * ((s - r).factorial : ℝ) := by
              ring
            _ = (s : ℝ) ^ s * ((s - r).factorial : ℝ) := by
              rw [← pow_add, Nat.add_sub_of_le hsub_le]
        calc
          (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ) ≤
              (s : ℝ) ^ (s - r) / ((s - r).factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ (s : ℝ) ^ s / (s.factorial : ℝ) := h2
          _ ≤ exp 1 ^ s := nat_pow_div_factorial_le_exp_pow s
      calc
        (r : ℝ) * (s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ) * |x| ^ s
            = (r : ℝ) * ((s : ℝ) ^ (s - r - 1) / ((s - r).factorial : ℝ)) * |x| ^ s := by ring
        _ ≤ (r : ℝ) * exp 1 ^ s * |x| ^ s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg r)) (by positivity)
        _ = (r : ℝ) * (|x| * exp 1) ^ s := by rw [mul_pow]; ring

/-- Unconditional summability of `Real.cayleyTreePowTerm r s x` on `(-e⁻¹ , e⁻¹)`. -/
theorem summable_cayleyTreePowTerm (r : ℕ) {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun s : ℕ ↦ cayleyTreePowTerm r s x :=
  (summable_norm_cayleyTreePowTerm r hx).of_norm

/-- Unconditional summability of `Real.lambertWPowTerm r s x` on `(-e⁻¹ , e⁻¹)`. -/
theorem summable_lambertWPowTerm (r : ℕ) {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun s : ℕ ↦ lambertWPowTerm r s x := by
  have h1 := (summable_cayleyTreePowTerm r (x := -x) (by simpa [abs_neg] using hx)).mul_left
    ((-1 : ℝ) ^ r)
  exact h1.congr fun s ↦ (lambertWPowTerm_eq_neg_pow_cayleyTreePowTerm r s x).symm

private lemma cauchy_antidiagonal_cayleyTreePowTerm {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (x : ℝ) :
    ∑ ij ∈ Finset.antidiagonal n,
        cayleyTreePowTerm r ij.1 x * treeSeriesTerm ij.2 x =
      cayleyTreePowTerm (r + 1) n x := by
  rcases lt_trichotomy n (r + 1) with hn | rfl | hn
  · rw [cayleyTreePowTerm_of_lt (by omega) hn]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rcases lt_or_ge ij.1 r with h1 | h1
    · rw [cayleyTreePowTerm_of_lt hr h1, zero_mul]
    · have hij2 : ij.2 = 0 := by omega
      rw [hij2, treeSeriesTerm_zero, mul_zero]
  · rw [cayleyTreePowTerm_self (by omega)]
    rw [Finset.sum_eq_single (r, 1)]
    · rw [cayleyTreePowTerm_self hr, treeSeriesTerm_one, ← pow_succ]
    · intro ij hij hne
      have hsum : ij.1 + ij.2 = r + 1 := Finset.mem_antidiagonal.mp hij
      rcases lt_trichotomy ij.1 r with h1 | h1 | h1
      · rw [cayleyTreePowTerm_of_lt hr h1, zero_mul]
      · exfalso
        exact hne (Prod.ext h1 (by omega))
      · have hij2 : ij.2 = 0 := by omega
        rw [hij2, treeSeriesTerm_zero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  · set m : ℕ := n - (r + 1)
    have hm1 : 1 ≤ m := by omega
    have hn_eq : n = m + (r + 1) := by omega
    rw [cayleyTreePowTerm_of_gt (by omega) hn]
    have hps :
        PowerSeries.coeff (m + (r + 1)) (PowerSeries.rootedTreeSeries ℚ ^ (r + 1)) =
          PowerSeries.coeff (m + (r + 1))
            (PowerSeries.rootedTreeSeries ℚ ^ r * PowerSeries.rootedTreeSeries ℚ) := by
      rw [pow_succ]
    rw [PowerSeries.coeff_add_rootedTreeSeries_pow ℚ (by omega : 1 ≤ r + 1) m,
      PowerSeries.coeff_mul] at hps
    have hps_real :
        (((↑(r + 1) * (↑m + ↑(r + 1)) ^ m / ((↑m + ↑(r + 1)) * ↑m !) : ℚ)) : ℝ) =
          ∑ ij ∈ Finset.antidiagonal n,
            ((PowerSeries.coeff ij.1 (PowerSeries.rootedTreeSeries ℚ ^ r) *
              PowerSeries.coeff ij.2 (PowerSeries.rootedTreeSeries ℚ) : ℚ) : ℝ) := by
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hps
      simp only [eq_ratCast] at hcast
      rw [Rat.cast_sum, ← hn_eq] at hcast
      exact hcast
    have hterm_eq :
        ∀ ij ∈ Finset.antidiagonal n,
          cayleyTreePowTerm r ij.1 x * treeSeriesTerm ij.2 x =
            ((PowerSeries.coeff ij.1 (PowerSeries.rootedTreeSeries ℚ ^ r) *
              PowerSeries.coeff ij.2 (PowerSeries.rootedTreeSeries ℚ) : ℚ) : ℝ) * x ^ n := by
      intro ij hij
      have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      rw [Rat.cast_mul]
      rcases eq_or_ne ij.2 0 with hij2 | hij2
      · rw [hij2, treeSeriesTerm_zero, mul_zero,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_rootedTreeSeries, Rat.cast_zero, mul_zero,
          zero_mul]
      · have hij2_pos : 1 ≤ ij.2 := Nat.pos_of_ne_zero hij2
        have hcoeff2 :
            ((PowerSeries.coeff ij.2 (PowerSeries.rootedTreeSeries ℚ) : ℚ) : ℝ) =
              ((ij.2 : ℝ) ^ (ij.2 - 1) / (ij.2.factorial : ℝ)) := by
          rw [PowerSeries.coeff_rootedTreeSeries_of_pos ℚ hij2_pos]
          simp [Rat.cast_pow, Rat.cast_natCast]
        rw [hcoeff2, treeSeriesTerm_of_ne_zero hij2]
        rcases lt_trichotomy ij.1 r with h1 | h1 | h1
        · rw [cayleyTreePowTerm_of_lt hr h1, zero_mul]
          have hzero_coeff :
              PowerSeries.coeff ij.1 (PowerSeries.rootedTreeSeries ℚ ^ r) = 0 := by
            have hdvd :
                (PowerSeries.X : PowerSeries ℚ) ^ r ∣ PowerSeries.rootedTreeSeries ℚ ^ r := by
              refine pow_dvd_pow_of_dvd ?_ r
              rw [PowerSeries.X_dvd_iff]
              exact PowerSeries.constantCoeff_rootedTreeSeries ℚ
            obtain ⟨Q, hQ⟩ := hdvd
            rw [hQ, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
          rw [hzero_coeff, Rat.cast_zero, zero_mul, zero_mul]
        · subst h1
          rw [cayleyTreePowTerm_self hr]
          have hself_coeff :
              PowerSeries.coeff ij.1 (PowerSeries.rootedTreeSeries ℚ ^ ij.1) = 1 := by
            have hc := PowerSeries.coeff_add_rootedTreeSeries_pow ℚ hr 0
            simp only [zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_zero,
              Nat.cast_one, eq_ratCast] at hc
            have hne0 : (ij.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hc, div_self hne0, Rat.cast_one]
          rw [hself_coeff, Rat.cast_one, one_mul, ← hsum, pow_add]
          ring
        · set j : ℕ := ij.1 - r
          have hij1_eq : ij.1 = j + r := by omega
          rw [cayleyTreePowTerm_of_gt hr h1]
          have hgt_coeff :
              ((PowerSeries.coeff ij.1 (PowerSeries.rootedTreeSeries ℚ ^ r) : ℚ) : ℝ) =
                ((r : ℝ) * (ij.1 : ℝ) ^ (ij.1 - r - 1) / ((ij.1 - r).factorial : ℝ)) := by
            rw [hij1_eq, PowerSeries.coeff_add_rootedTreeSeries_pow ℚ hr j]
            simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
              Rat.cast_add, Rat.cast_pow]
            rw [← Nat.cast_add]
            have hne : ((j + r : ℕ) : ℝ) ≠ 0 := by positivity
            have hpow_split :
                ((j + r : ℕ) : ℝ) ^ j =
                  ((j + r : ℕ) : ℝ) * ((j + r : ℕ) : ℝ) ^ (j - 1) := by
              obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
              rw [hk, Nat.add_sub_cancel, pow_succ']
            rw [hpow_split, show j + r - r = j by omega]
            field_simp [hne, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
          rw [hgt_coeff, ← hsum, pow_add]
          ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, ← hps_real]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_pow]
    push_cast
    have hne : ((m : ℝ) + ((r : ℝ) + 1)) ≠ 0 := by positivity
    have hn_cast : (n : ℝ) = (m : ℝ) + ((r : ℝ) + 1) := by
      have : (n : ℝ) = ((m + (r + 1) : ℕ) : ℝ) := by exact_mod_cast hn_eq
      rw [this]
      push_cast
      ring
    have hpow_split :
        ((m : ℝ) + ((r : ℝ) + 1)) ^ m =
          ((m : ℝ) + ((r : ℝ) + 1)) * ((m : ℝ) + ((r : ℝ) + 1)) ^ (m - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm1
      rw [hk, Nat.add_sub_cancel, pow_succ']
    rw [hpow_split, show n - (r + 1) = m by omega, hn_cast]
    field_simp [hne, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- **Lagrange–Bürmann / Gessel power-series identity for `(-W_0(-x))^r`**:
for every integer `r ≥ 1` and `|x| < exp (-1)`,
`HasSum (fun s ↦ cayleyTreePowTerm r s x) ((-lambertW (-x)) ^ r)`. -/
theorem hasSum_neg_lambertW_neg_pow {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : |x| < exp (-1)) :
    HasSum (fun s : ℕ ↦ cayleyTreePowTerm r s x) ((-lambertW (-x)) ^ r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact (hasSum_treeSeriesTerm hx).congr_fun fun s ↦ cayleyTreePowTerm_one s x
  | succ r hr ih =>
    have hnorm1 := summable_norm_cayleyTreePowTerm r hx
    have hnorm2 : Summable fun s : ℕ ↦ ‖treeSeriesTerm s x‖ :=
      (summable_norm_cayleyTreePowTerm 1 hx).congr fun s ↦ by rw [cayleyTreePowTerm_one]
    have htsum :
        (∑' s : ℕ, cayleyTreePowTerm r s x) * (∑' s : ℕ, treeSeriesTerm s x) =
          ∑' n : ℕ, cayleyTreePowTerm (r + 1) n x := by
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm1 hnorm2]
      exact tsum_congr fun n ↦ cauchy_antidiagonal_cayleyTreePowTerm hr n x
    rw [ih.tsum_eq, tsum_treeSeriesTerm hx, ← pow_succ] at htsum
    rw [htsum]
    exact (summable_cayleyTreePowTerm (r + 1) hx).hasSum

/-- Series evaluation of `(-W_0(-x))^r` for `r ≥ 1` and `|x| < exp (-1)`. -/
theorem tsum_neg_lambertW_neg_pow {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' s : ℕ, cayleyTreePowTerm r s x = (-lambertW (-x)) ^ r :=
  (hasSum_neg_lambertW_neg_pow hr hx).tsum_eq

/-- **Lagrange–Bürmann / Gessel power-series identity for `(W_0(x))^r`**:
for every integer `r ≥ 1` and `|x| < exp (-1)`,
`HasSum (fun s ↦ lambertWPowTerm r s x) ((lambertW x) ^ r)`. -/
theorem hasSum_lambertW_pow {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : |x| < exp (-1)) :
    HasSum (fun s : ℕ ↦ lambertWPowTerm r s x) ((lambertW x) ^ r) := by
  have hneg := (hasSum_neg_lambertW_neg_pow hr (x := -x) (by simpa [abs_neg] using hx)).mul_left
    ((-1 : ℝ) ^ r)
  rw [neg_neg, ← mul_pow, neg_one_mul, neg_neg] at hneg
  exact hneg.congr_fun fun s ↦ lambertWPowTerm_eq_neg_pow_cayleyTreePowTerm r s x

/-- Series evaluation of `(W_0(x))^r` for `r ≥ 1` and `|x| < exp (-1)`. -/
theorem tsum_lambertW_pow {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' s : ℕ, lambertWPowTerm r s x = (lambertW x) ^ r :=
  (hasSum_lambertW_pow hr hx).tsum_eq

/-! ### Unrooted labeled-tree generating series `∑ s^(s-2)/s! x^s = -W(-x) - (1/2) W(-x)^2` -/

/-- Exact termwise identity
`cayleyUnrootedTreeTerm s x = treeSeriesTerm s x - (1/2) * cayleyTreePowTerm 2 s x`. -/
theorem cayleyUnrootedTreeTerm_eq_sub (s : ℕ) (x : ℝ) :
    cayleyUnrootedTreeTerm s x =
      treeSeriesTerm s x - (1 / 2 : ℝ) * cayleyTreePowTerm 2 s x := by
  rcases s with _ | _ | _ | j
  · simp [cayleyUnrootedTreeTerm_def, treeSeriesTerm_def, cayleyTreePowTerm_def]
  · simp [cayleyUnrootedTreeTerm_def, treeSeriesTerm_def, cayleyTreePowTerm_def]
  · norm_num [cayleyUnrootedTreeTerm_def, treeSeriesTerm_def, cayleyTreePowTerm_def, Nat.factorial]
    ring
  · rw [cayleyUnrootedTreeTerm_def, treeSeriesTerm_def,
      cayleyTreePowTerm_of_gt (by decide) (by omega)]
    simp only [show j + 3 ≠ 0 by omega, show j + 3 ≠ 1 by omega, ↓reduceIte,
      show j + 3 - 2 = j + 1 by omega, show j + 3 - 1 = j + 2 by omega]
    have hm_ne : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac1 : ((j + 3).factorial : ℝ) =
        ((j + 3 : ℕ) : ℝ) * ((j + 2).factorial : ℝ) := by
      rw [show j + 3 = (j + 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hfac2 : ((j + 2).factorial : ℝ) =
        ((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ) := by
      rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hpow_k1 : ((j + 3 : ℕ) : ℝ) ^ (j + 2) =
        ((j + 3 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ^ (j + 1) := pow_succ' _ _
    have hpow_k : ((j + 3 : ℕ) : ℝ) ^ (j + 1) =
        ((j + 3 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ^ j := pow_succ' _ _
    have hk1_ne : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkfac_ne : ((j + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac1, hfac2, hpow_k1, hpow_k]
    field_simp [hm_ne, hk1_ne, hkfac_ne]
    push_cast
    ring

/-- Unconditional summability of `Real.cayleyUnrootedTreeTerm s x` on `(-e⁻¹ , e⁻¹)`. -/
theorem summable_cayleyUnrootedTreeTerm {x : ℝ} (hx : |x| < exp (-1)) :
    Summable fun s : ℕ ↦ cayleyUnrootedTreeTerm s x := by
  have h1 := summable_treeSeriesTerm hx
  have h2 := (summable_cayleyTreePowTerm 2 hx).mul_left (1 / 2 : ℝ)
  exact (h1.sub h2).congr fun s ↦ (cayleyUnrootedTreeTerm_eq_sub s x).symm

/-- **Unrooted labeled-tree generating series**: for every `|x| < exp (-1)`,
`HasSum (fun s ↦ cayleyUnrootedTreeTerm s x) (-lambertW (-x) - (1 / 2) * (-lambertW (-x)) ^ 2)`. -/
theorem hasSum_cayleyUnrootedTreeTerm {x : ℝ} (hx : |x| < exp (-1)) :
    HasSum (fun s : ℕ ↦ cayleyUnrootedTreeTerm s x)
      (-lambertW (-x) - (1 / 2 : ℝ) * (-lambertW (-x)) ^ 2) := by
  have h1 := hasSum_treeSeriesTerm hx
  have h2 := (hasSum_neg_lambertW_neg_pow (by decide : 1 ≤ 2) hx).mul_left (1 / 2 : ℝ)
  exact (h1.sub h2).congr_fun fun s ↦ cayleyUnrootedTreeTerm_eq_sub s x

/-- Series evaluation of the unrooted labeled-tree generating function on `(-e⁻¹ , e⁻¹)`. -/
theorem tsum_cayleyUnrootedTreeTerm {x : ℝ} (hx : |x| < exp (-1)) :
    ∑' s : ℕ, cayleyUnrootedTreeTerm s x =
      -lambertW (-x) - (1 / 2 : ℝ) * (-lambertW (-x)) ^ 2 :=
  (hasSum_cayleyUnrootedTreeTerm hx).tsum_eq

/-! ### Concrete witnesses at `x = 1 / 4` -/

/-- Concrete evaluation witness for `r = 2` at `x = 1 / 4 < exp (-1)`. -/
theorem tsum_neg_lambertW_neg_pow_two_witness :
    ∑' s : ℕ, cayleyTreePowTerm 2 s (1 / 4) = (-lambertW (-(1 / 4))) ^ 2 :=
  tsum_neg_lambertW_neg_pow (by decide) abs_one_div_four_lt_exp_neg_one

/-- Concrete evaluation witness for the unrooted labeled-tree series at `x = 1 / 4 < exp (-1)`. -/
theorem tsum_cayleyUnrootedTreeTerm_witness :
    ∑' s : ℕ, cayleyUnrootedTreeTerm s (1 / 4) =
      -lambertW (-(1 / 4)) - (1 / 2 : ℝ) * (-lambertW (-(1 / 4))) ^ 2 :=
  tsum_cayleyUnrootedTreeTerm abs_one_div_four_lt_exp_neg_one

end Real
