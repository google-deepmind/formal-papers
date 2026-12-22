module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterated Forward Differences and Iterated Interval Integrals

This module defines the $r$-th forward difference operator `PaperLib.NumberField.realFwdDiff` and
the $r$-fold iterated interval integral `PaperLib.NumberField.iterIntervalIntegral`, and proves the
core algebraic and integral identities used in Landau's ideal-counting method (Landau 1918, 1949;
Narkiewicz 1974) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberField.realFwdDiff`: the $r$-th forward difference $\Delta_h^r f(x)$.
* `PaperLib.NumberField.iterIntervalIntegral`: the $r$-fold iterated interval integral $I_h^r f(x)$.

## Main results

* `PaperLib.NumberField.realFwdDiff_pow_eq_zero_of_lt`: $\Delta_h^r (t \mapsto t^k)(x) = 0$ for
  $k < r$.
* `PaperLib.NumberField.realFwdDiff_pow_self`: $\Delta_h^r (t \mapsto t^r)(x) = r!\, h^r$.
* `PaperLib.NumberField.realFwdDiff_pow_succ`:
  $\Delta_h^r (t \mapsto t^{r+1})(x) = (r+1)!\, h^r (x + \frac{r}{2} h)$.
* `PaperLib.NumberField.realFwdDiff_max_sub_pow_eq_integral`: forward difference of the truncated
  Riesz kernel $\max(t - a, 0)^r / r!$.
* `PaperLib.NumberField.realFwdDiff_cpow_eq_integral`: forward difference of $t \mapsto t^{s + r}$.

## References

* E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918), 52–154.
* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, Monografie Matematyczne
  57, PWN, Warsaw, 1974.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators

namespace PaperLib.NumberField

/-- The **$r$-th forward difference** of $f : \mathbb{R} \to \mathbb{C}$ with step $h \in
\mathbb{R}$ at $x \in \mathbb{R}$:
$$\Delta_h^r f(x) := \sum_{j = 0}^r (-1)^{r - j} \binom{r}{j} f(x + j h).$$ -/
def realFwdDiff (r : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * f (x + (j : ℝ) * h)

/-- Defining formula for `PaperLib.NumberField.realFwdDiff`. -/
theorem realFwdDiff_def (r : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    realFwdDiff r h f x =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * f (x + (j : ℝ) * h) := by
  rw [realFwdDiff]

/-- The **$r$-fold iterated interval integral** $I_h^r f(x)$ over $[0, h]^r$:
$I_h^0 f(x) = f(x)$ and $I_h^{r+1} f(x) = \int_0^h I_h^r f(x + u)\,\mathrm{d}u$. -/
noncomputable def iterIntervalIntegral : ℕ → ℝ → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, f, x => f x
  | r + 1, h, f, x => ∫ u in (0 : ℝ)..h, iterIntervalIntegral r h f (x + u)

/-- Base case $r = 0$ of `PaperLib.NumberField.iterIntervalIntegral`. -/
@[simp]
theorem iterIntervalIntegral_zero (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    iterIntervalIntegral 0 h f x = f x := by
  rw [iterIntervalIntegral]

/-- Recursive step $r + 1$ of `PaperLib.NumberField.iterIntervalIntegral`. -/
theorem iterIntervalIntegral_succ (r : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    iterIntervalIntegral (r + 1) h f x =
      ∫ u in (0 : ℝ)..h, iterIntervalIntegral r h f (x + u) := by
  rw [iterIntervalIntegral]

private lemma realFwdDiff_step (r : ℕ) (h : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    realFwdDiff (r + 1) h f x = realFwdDiff r h (fun t ↦ f (t + h) - f t) x := by
  simp only [realFwdDiff_def, mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ j ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * f (x + (j : ℝ) * h + h)) =
      ∑ k ∈ Finset.Ico 1 (r + 2),
        (-1 : ℂ) ^ (r + 1 - k) * (r.choose (k - 1) : ℂ) * f (x + (k : ℝ) * h) := by
    rw [Finset.sum_Ico_eq_sum_range, show r + 2 - 1 = r + 1 by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk : 1 + j - 1 = j := by omega
    have hk2 : r + 1 - (1 + j) = r - j := by omega
    rw [hk, hk2, show x + (j : ℝ) * h + h = x + ((1 + j : ℕ) : ℝ) * h by push_cast; ring]
  have h2 : (∑ j ∈ Finset.range (r + 1),
      (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * f (x + (j : ℝ) * h)) =
      (-1 : ℂ) ^ r * f x + ∑ k ∈ Finset.Ico 1 (r + 1),
        (-1 : ℂ) ^ (r - k) * (r.choose k : ℂ) * f (x + (k : ℝ) * h) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos r)]
    simp
  rw [h1, h2]
  have hIco1 : (∑ k ∈ Finset.Ico 1 (r + 2),
      (-1 : ℂ) ^ (r + 1 - k) * (r.choose (k - 1) : ℂ) * f (x + (k : ℝ) * h)) =
      (∑ k ∈ Finset.Ico 1 (r + 1),
        (-1 : ℂ) ^ (r + 1 - k) * (r.choose (k - 1) : ℂ) * f (x + (k : ℝ) * h)) +
      f (x + ((r + 1 : ℕ) : ℝ) * h) := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
    simp
  have htop : (∑ k ∈ Finset.range (r + 2),
      (-1 : ℂ) ^ (r + 1 - k) * ((r + 1).choose k : ℂ) * f (x + (k : ℝ) * h)) =
      (-1 : ℂ) ^ (r + 1) * f x +
      (∑ k ∈ Finset.Ico 1 (r + 1),
        (-1 : ℂ) ^ (r + 1 - k) * ((r + 1).choose k : ℂ) * f (x + (k : ℝ) * h)) +
      f (x + ((r + 1 : ℕ) : ℝ) * h) := by
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos r)]
    simp [Nat.choose_self]
  rw [hIco1, htop]
  have hmid : (∑ k ∈ Finset.Ico 1 (r + 1),
      (-1 : ℂ) ^ (r + 1 - k) * ((r + 1).choose k : ℂ) * f (x + (k : ℝ) * h)) =
      (∑ k ∈ Finset.Ico 1 (r + 1),
        (-1 : ℂ) ^ (r + 1 - k) * (r.choose (k - 1) : ℂ) * f (x + (k : ℝ) * h)) -
      (∑ k ∈ Finset.Ico 1 (r + 1),
        (-1 : ℂ) ^ (r - k) * (r.choose k : ℂ) * f (x + (k : ℝ) * h)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rw [Nat.succ_sub_one, Nat.choose_succ_succ,
      show r + 1 - (m + 1) = r - m by omega,
      show r - (m + 1) = r - m - 1 by omega]
    have hpow : (-1 : ℂ) ^ (r - m) = -((-1 : ℂ) ^ (r - m - 1)) := by
      have hm_le : 1 ≤ r - m := by omega
      nth_rw 1 [show r - m = (r - m - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    push_cast
    ring
  rw [hmid, show (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) by rw [pow_succ]; ring]
  ring

private lemma realFwdDiff_const_mul (r : ℕ) (h : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    realFwdDiff r h (fun t ↦ c * f t) x = c * realFwdDiff r h f x := by
  simp only [realFwdDiff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma realFwdDiff_add (r : ℕ) (h : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    realFwdDiff r h (fun t ↦ f t + g t) x = realFwdDiff r h f x + realFwdDiff r h g x := by
  simp only [realFwdDiff_def, mul_add, Finset.sum_add_distrib]

private lemma realFwdDiff_sum {ι : Type*} (s : Finset ι) (r : ℕ) (h : ℝ) (f : ι → ℝ → ℂ) (x : ℝ) :
    realFwdDiff r h (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, realFwdDiff r h (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realFwdDiff_def]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, realFwdDiff_add, ih]

private lemma intervalIntegrable_sum_fwdDiff (r : ℕ) (h a b x : ℝ) (F : ℝ → ℝ → ℂ)
    (hF : ∀ j ≤ r, IntervalIntegrable (fun u ↦ F (x + (j : ℝ) * h) u) volume a b)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ r) :
    IntervalIntegrable
      (fun u ↦ ∑ j ∈ s, (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * F (x + (j : ℝ) * h) u)
      volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hk' ih' =>
      have hk_le : k ≤ r := hs k (Finset.mem_insert_self k s')
      have hs'_le : ∀ m ∈ s', m ≤ r := fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
      have h1 : IntervalIntegrable
          (fun u ↦ (-1 : ℂ) ^ (r - k) * (r.choose k : ℂ) * F (x + (k : ℝ) * h) u) volume a b :=
        (hF k hk_le).const_mul _
      simpa only [Finset.sum_insert hk'] using h1.add (ih' hs'_le)

private lemma realFwdDiff_intervalIntegral (r : ℕ) (h a b x : ℝ) (F : ℝ → ℝ → ℂ)
    (hF : ∀ j ≤ r, IntervalIntegrable (fun u ↦ F (x + (j : ℝ) * h) u) volume a b) :
    realFwdDiff r h (fun t ↦ ∫ u in a..b, F t u) x =
      ∫ u in a..b, realFwdDiff r h (fun t ↦ F t u) x := by
  simp only [realFwdDiff_def]
  suffices hsum : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ r) →
      (∑ j ∈ s, (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * ∫ u in a..b, F (x + (j : ℝ) * h) u) =
        ∫ u in a..b, ∑ j ∈ s, (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * F (x + (j : ℝ) * h) u by
    exact hsum (Finset.range (r + 1)) fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  intro s hs
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have hj_le : j ≤ r := hs j (Finset.mem_insert_self j s)
      have hs_le : ∀ k ∈ s, k ≤ r := fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
      have hint_j : IntervalIntegrable
          (fun u ↦ (-1 : ℂ) ^ (r - j) * (r.choose j : ℂ) * F (x + (j : ℝ) * h) u) volume a b :=
        (hF j hj_le).const_mul _
      have hint_s := intervalIntegrable_sum_fwdDiff r h a b x F hF s hs_le
      rw [Finset.sum_insert hj, ← intervalIntegral.integral_const_mul, ih hs_le]
      simp_rw [Finset.sum_insert hj]
      exact (intervalIntegral.integral_add hint_j hint_s).symm

/-- Forward difference of order $r$ annihilates every power $t^k$ with $k < r$. -/
theorem realFwdDiff_pow_eq_zero_of_lt {r k : ℕ} (hk : k < r) (h x : ℝ) :
    realFwdDiff r h (fun t : ℝ ↦ (t : ℂ) ^ k) x = 0 := by
  induction r generalizing k x with
  | zero => omega
  | succ r ih =>
      rw [realFwdDiff_step]
      have hexp (t : ℝ) : ((t + h : ℝ) : ℂ) ^ k - (t : ℂ) ^ k =
          ∑ i ∈ Finset.range k, ((k.choose i : ℂ) * (h : ℂ) ^ (k - i)) * (t : ℂ) ^ i := by
        rw [Complex.ofReal_add, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
          pow_zero, Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      simp_rw [hexp]
      rw [realFwdDiff_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [realFwdDiff_const_mul,
        ih (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.lt_succ_iff.mp hk)), mul_zero]

/-- Forward difference of order $r$ of $t^r$ equals $r!\, h^r$. -/
theorem realFwdDiff_pow_self (r : ℕ) (h x : ℝ) :
    realFwdDiff r h (fun t : ℝ ↦ (t : ℂ) ^ r) x = (r.factorial : ℂ) * (h : ℂ) ^ r := by
  induction r generalizing x with
  | zero => simp [realFwdDiff_def]
  | succ r ih =>
      rw [realFwdDiff_step]
      have hch : (r + 1).choose r = r + 1 := by
        rw [← Nat.choose_symm (Nat.le_succ r), show r + 1 - r = 1 by omega, Nat.choose_one_right]
      have hexp (t : ℝ) : ((t + h : ℝ) : ℂ) ^ (r + 1) - (t : ℂ) ^ (r + 1) =
          (∑ i ∈ Finset.range r, (((r + 1).choose i : ℂ) * (h : ℂ) ^ (r + 1 - i)) * (t : ℂ) ^ i) +
            ((r + 1 : ℕ) : ℂ) * (h : ℂ) * (t : ℂ) ^ r := by
        rw [Complex.ofReal_add, add_pow, Finset.sum_range_succ, Finset.sum_range_succ,
          Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one,
          add_sub_cancel_right, hch]
        simp only [Nat.add_sub_cancel_left, pow_one]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
        · push_cast; ring
      simp_rw [hexp]
      rw [realFwdDiff_add, realFwdDiff_sum,
        Finset.sum_eq_zero (fun i hi ↦ by
          rw [realFwdDiff_const_mul, realFwdDiff_pow_eq_zero_of_lt (Finset.mem_range.mp hi),
            mul_zero]),
        zero_add, realFwdDiff_const_mul, ih, Nat.factorial_succ]
      push_cast; ring

/-- Forward difference of order $r$ of $t^{r + 1}$ equals $(r + 1)!\, h^r (x + \frac{r}{2} h)$. -/
theorem realFwdDiff_pow_succ (r : ℕ) (h x : ℝ) :
    realFwdDiff r h (fun t : ℝ ↦ (t : ℂ) ^ (r + 1)) x =
      ((r + 1).factorial : ℂ) * (h : ℂ) ^ r * ((x : ℂ) + (r : ℂ) * (h : ℂ) / 2) := by
  induction r generalizing x with
  | zero => simp [realFwdDiff_def]
  | succ r ih =>
      rw [realFwdDiff_step]
      have hexp (t : ℝ) : ((t + h : ℝ) : ℂ) ^ (r + 2) - (t : ℂ) ^ (r + 2) =
          (∑ i ∈ Finset.range r, (((r + 2).choose i : ℂ) * (h : ℂ) ^ (r + 2 - i)) * (t : ℂ) ^ i) +
            (((r + 2).choose r : ℂ) * (h : ℂ) ^ 2) * (t : ℂ) ^ r +
            ((r + 2 : ℕ) : ℂ) * (h : ℂ) * (t : ℂ) ^ (r + 1) := by
        rw [Complex.ofReal_add, add_pow, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
          mul_one, mul_one, add_sub_cancel_right]
        have hc1 : (r + 2).choose (r + 1) = r + 2 := by
          rw [← Nat.choose_symm (by omega : r + 1 ≤ r + 2), show r + 2 - (r + 1) = 1 by omega,
            Nat.choose_one_right]
        rw [hc1, show r + 2 - r = 2 by omega, show r + 2 - (r + 1) = 1 by omega, pow_one]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          · ring
        · push_cast; ring
      have hc2 : (((r + 2).choose r : ℂ)) * 2 = ((r + 2 : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) := by
        have hnat : (r + 2).choose r * 2 = (r + 2) * (r + 1) := by
          rw [← Nat.choose_symm (by omega : r ≤ r + 2), show r + 2 - r = 2 by omega,
            Nat.choose_two_right]
          have hdvd : 2 ∣ (r + 2) * (r + 1) := by
            rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact dvd_mul_of_dvd_left ⟨k + 1, by ring⟩ _
            · exact dvd_mul_of_dvd_right ⟨k + 1, by ring⟩ _
          exact Nat.div_mul_cancel hdvd
        exact_mod_cast hnat
      simp_rw [hexp]
      rw [realFwdDiff_add, realFwdDiff_add, realFwdDiff_sum,
        Finset.sum_eq_zero (fun i hi ↦ by
          rw [realFwdDiff_const_mul, realFwdDiff_pow_eq_zero_of_lt (Finset.mem_range.mp hi),
            mul_zero]),
        zero_add, realFwdDiff_const_mul, realFwdDiff_const_mul, realFwdDiff_pow_self, ih]
      have hfac2 : ((r + 2).factorial : ℂ) = ((r + 2 : ℕ) : ℂ) * ((r + 1).factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac1 : ((r + 1).factorial : ℂ) = ((r + 1 : ℕ) : ℂ) * (r.factorial : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac2, hfac1]
      push_cast at hc2 hfac2 hfac1 ⊢
      linear_combination (h : ℂ) ^ (r + 2) * (r.factorial : ℂ) / 2 * hc2

private lemma hasDerivAt_max_sub_pow {k : ℕ} (hk : 1 ≤ k) (a t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max (y - a) 0 ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      (max (t - a) 0 ^ k) t := by
  have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rcases lt_trichotomy t a with hlt | rfl | hgt
  · have hev : (fun y : ℝ ↦ max (y - a) 0 ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      rw [max_eq_right (sub_nonpos.mpr hy.le), zero_pow (Nat.succ_ne_zero k), zero_div]
    rw [max_eq_right (sub_nonpos.mpr hlt.le), zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : ∀ δ : ℝ, δ ≠ 0 →
        ‖δ⁻¹ • (max (t + δ - t) 0 ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
          max (t - t) 0 ^ (k + 1) / ((k + 1 : ℕ) : ℝ))‖ ≤ |δ| ^ k := fun δ hδ ↦ by
      simp only [add_sub_cancel_left, sub_self, max_self, zero_pow (Nat.succ_ne_zero k), zero_div,
        sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_div,
        abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k) : (0 : ℝ) < (k + 1 : ℕ))]
      have hmax : |max δ 0| ≤ |δ| := by
        rcases le_total δ 0 with h | h
        · rw [max_eq_right h, abs_zero]; exact abs_nonneg δ
        · rw [max_eq_left h]
      calc |δ|⁻¹ * (|max δ 0 ^ (k + 1)| / ((k + 1 : ℕ) : ℝ))
          = |δ|⁻¹ * (|max δ 0| ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by rw [abs_pow]
        _ ≤ |δ|⁻¹ * (|δ| ^ (k + 1) / 1) := by
            gcongr
            exact_mod_cast (by omega : 1 ≤ k + 1)
        _ = |δ| ^ k := by
            rw [div_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hδ).ne', one_mul]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ ↦ norm_nonneg _) (eventually_nhdsWithin_of_forall fun δ hδ ↦ hnorm δ hδ) ?_)
    have htend : Tendsto (fun δ : ℝ ↦ |δ| ^ k) (𝓝[≠] 0) (𝓝 (|0| ^ k)) :=
      ((continuous_abs.pow k).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [Nat.one_le_iff_ne_zero.mp hk] using htend
  · have hev : (fun y : ℝ ↦ max (y - a) 0 ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =ᶠ[𝓝 t]
        fun y : ℝ ↦ (y - a) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      rw [max_eq_left (sub_nonneg.mpr hy.le)]
    have hd : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        ((t - a) ^ k) t := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - a) 1 t := (hasDerivAt_id t).sub_const a
      have hpow := (hsub.pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)
      refine hpow.congr_deriv ?_
      rw [Nat.add_sub_cancel, mul_one, mul_div_cancel_left₀ _ hk0]
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    exact hd.congr_of_eventuallyEq hev

/-- Forward difference of order $r \ge 1$ of the truncated Riesz kernel $\max(t - a, 0)^r / r!$
equals the $r$-fold iterated integral of $\mathbf{1}_{a \le t}$ over $[0, h]^r$. -/
theorem realFwdDiff_max_sub_pow_eq_integral {r : ℕ} (hr : 1 ≤ r) {h : ℝ} (hh : 0 < h)
    (a x : ℝ) :
    ((r.factorial : ℂ))⁻¹ *
        realFwdDiff r h (fun t : ℝ ↦ ((max (t - a) 0 ^ r : ℝ) : ℂ)) x =
      iterIntervalIntegral r h (fun t : ℝ ↦ if a ≤ t then (1 : ℂ) else 0) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  clear hr
  induction m generalizing x with
  | zero =>
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one,
        iterIntervalIntegral_succ, iterIntervalIntegral_zero, realFwdDiff_def,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero,
        pow_one, Nat.cast_zero, zero_mul, add_zero, one_mul, neg_mul]
      have h_real : (max (x + h - a) 0 - max (x - a) 0 : ℝ) =
          ∫ u in (0 : ℝ)..h, (if a ≤ x + u then (1 : ℝ) else 0) := by
        by_cases hax : a ≤ x
        · have hcongr : ∫ u in (0 : ℝ)..h, (if a ≤ x + u then (1 : ℝ) else 0) =
              ∫ _u in (0 : ℝ)..h, (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            rw [Set.uIcc_of_le hh.le] at hu
            exact ite_eq_left_iff.mpr fun hn ↦ absurd (by linarith [hu.1]) hn
          rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
            max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
        · by_cases haxh : x + h < a
          · have hcongr : ∫ u in (0 : ℝ)..h, (if a ≤ x + u then (1 : ℝ) else 0) =
                ∫ _u in (0 : ℝ)..h, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun u hu ↦ ?_
              rw [Set.uIcc_of_le hh.le] at hu
              exact ite_eq_right_iff.mpr fun hp ↦ absurd hp (by linarith [hu.2])
            rw [hcongr, intervalIntegral.integral_zero, max_eq_right (by linarith),
              max_eq_right (by linarith), sub_self]
          · push Not at hax haxh
            have hc1 : 0 < a - x := by linarith
            have hc2 : a - x ≤ h := by linarith
            have hint1 : IntervalIntegrable (fun u : ℝ ↦ if a ≤ x + u then (1 : ℝ) else 0)
                volume 0 (a - x) := by
              have h_ae : (fun u : ℝ ↦ if a ≤ x + u then (1 : ℝ) else 0) =ᶠ[
                    ae (volume.restrict (Set.uIoc 0 (a - x)))] fun _ ↦ 0 := by
                have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 (a - x))), u ≠ a - x := by
                  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
                  refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton (a - x))
                  simpa using hu.1
                rw [Set.uIoc_of_le hc1.le]
                filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hune
                exact ite_eq_right_iff.mpr fun hp ↦
                  absurd hp (by linarith [lt_of_le_of_ne hu.2 hune])
              exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae h_ae.symm
            have hint2 : IntervalIntegrable (fun u : ℝ ↦ if a ≤ x + u then (1 : ℝ) else 0)
                volume (a - x) h := by
              refine (intervalIntegrable_const (c := (1 : ℝ))).congr ?_
              intro u hu
              rw [Set.uIoc_of_le hc2] at hu
              exact (ite_eq_left_iff.mpr fun hn ↦ absurd (by linarith [hu.1]) hn).symm
            have h1 : ∫ u in (0 : ℝ)..(a - x), (if a ≤ x + u then (1 : ℝ) else 0) = 0 := by
              calc ∫ u in (0 : ℝ)..(a - x), (if a ≤ x + u then (1 : ℝ) else 0)
                  = ∫ _u in (0 : ℝ)..(a - x), (0 : ℝ) := by
                    refine intervalIntegral.integral_congr_ae ?_
                    have hne : ∀ᵐ u ∂volume, u ≠ a - x :=
                      ae_iff.mpr (by simp)
                    rw [Set.uIoc_of_le hc1.le]
                    filter_upwards [hne] with u hune hu
                    exact ite_eq_right_iff.mpr fun hp ↦
                      absurd hp (by linarith [lt_of_le_of_ne hu.2 hune])
                _ = 0 := by simp
            have h2 : ∫ u in (a - x)..h, (if a ≤ x + u then (1 : ℝ) else 0) = h - (a - x) := by
              have hcongr : ∫ u in (a - x)..h, (if a ≤ x + u then (1 : ℝ) else 0) =
                  ∫ _u in (a - x)..h, (1 : ℝ) := by
                refine intervalIntegral.integral_congr fun u hu ↦ ?_
                rw [Set.uIcc_of_le hc2] at hu
                exact ite_eq_left_iff.mpr fun hn ↦ absurd (by linarith [hu.1]) hn
              rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2, zero_add,
              max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
            ring
      have h_complex : ((max (x + h - a) 0 - max (x - a) 0 : ℝ) : ℂ) =
          ∫ u in (0 : ℝ)..h, (if a ≤ x + u then (1 : ℂ) else 0) := by
        rw [h_real, ← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun u _ ↦ by split_ifs <;> simp
      simp only [Nat.cast_one, one_mul]
      calc -((max (x - a) 0 : ℝ) : ℂ) + ((max (x + h - a) 0 : ℝ) : ℂ)
          = ((max (x + h - a) 0 - max (x - a) 0 : ℝ) : ℂ) := by push_cast; ring
        _ = ∫ u in (0 : ℝ)..h, (if a ≤ x + u then (1 : ℂ) else 0) := h_complex
  | succ m ih =>
      simp only [Nat.succ_eq_add_one] at ih ⊢
      have hk : 1 ≤ m + 1 := by omega
      have hstep_ftc (t : ℝ) :
          (((max (t + h - a) 0 ^ (m + 2) - max (t - a) 0 ^ (m + 2) : ℝ) /
              ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) =
            ∫ u in (0 : ℝ)..h, ((max (t + u - a) 0 ^ (m + 1) : ℝ) : ℂ) := by
        have hder : ∀ u ∈ Set.Icc (0 : ℝ) h,
            HasDerivAt (fun v : ℝ ↦ max (t + v - a) 0 ^ (m + 2) / ((m + 2 : ℕ) : ℝ))
              (max (t + u - a) 0 ^ (m + 1)) u := fun u _ ↦ by
          refine ((hasDerivAt_max_sub_pow hk (a - t) u).congr_of_eventuallyEq
            (.of_forall fun v ↦ ?_)).congr_deriv ?_
          · dsimp only; rw [show t + v - a = v - (a - t) by ring]
          · rw [show t + u - a = u - (a - t) by ring]
        have hint : IntervalIntegrable (fun u : ℝ ↦ max (t + u - a) 0 ^ (m + 1)) volume 0 h := by
          refine Continuous.intervalIntegrable ?_ 0 h
          fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le
          (Continuous.continuousOn (by fun_prop))
          (fun u hu ↦ hder u ⟨hu.1.le, hu.2.le⟩) hint
        have h_real : (max (t + h - a) 0 ^ (m + 2) - max (t - a) 0 ^ (m + 2)) / ((m + 2 : ℕ) : ℝ) =
            ∫ u in (0 : ℝ)..h, max (t + u - a) 0 ^ (m + 1) := by
          rw [hftc, add_zero]; ring
        rw [h_real, ← intervalIntegral.integral_ofReal]
      rw [realFwdDiff_step]
      have hdiff_eq (t : ℝ) :
          ((max (t + h - a) 0 ^ (m + 2) : ℝ) : ℂ) - ((max (t - a) 0 ^ (m + 2) : ℝ) : ℂ) =
            ((m + 2 : ℕ) : ℂ) * ∫ u in (0 : ℝ)..h, ((max (t + u - a) 0 ^ (m + 1) : ℝ) : ℂ) := by
        rw [← hstep_ftc t]
        have hne : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        push_cast at hne ⊢
        field_simp [hne]
      rw [show m + 1 + 1 = m + 2 by rfl]
      simp_rw [hdiff_eq]
      rw [realFwdDiff_const_mul, realFwdDiff_intervalIntegral (m + 1) h 0 h x
        (fun t u ↦ ((max (t + u - a) 0 ^ (m + 1) : ℝ) : ℂ)) (fun j _ ↦ by
          refine Continuous.intervalIntegrable ?_ 0 h
          fun_prop)]
      rw [iterIntervalIntegral_succ, Nat.factorial_succ]
      have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      push_cast at hm2 ⊢
      rw [show ((m : ℂ) + 1 + 1) = (m : ℂ) + 2 by ring, mul_inv, mul_assoc,
        mul_left_comm ((m + 1).factorial : ℂ)⁻¹ ((m : ℂ) + 2),
        ← mul_assoc ((m : ℂ) + 2)⁻¹ ((m : ℂ) + 2),
        inv_mul_cancel₀ hm2, one_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [← ih (x + u)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring_nf

private lemma hasDerivAt_ofReal_cpow_add {t x : ℝ} (ht : 0 < t + x) (c : ℂ) :
    HasDerivAt (fun v : ℝ ↦ ((t + v : ℝ) : ℂ) ^ c)
      (c * ((t + x : ℝ) : ℂ) ^ (c - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ c)
      (c * ((t + x : ℝ) : ℂ) ^ (c - 1) * 1) ((t + x : ℝ) : ℂ) :=
    (hasDerivAt_id ((t + x : ℝ) : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)
  have h2 : HasDerivAt (fun v : ℝ ↦ ((t + v : ℝ) : ℂ)) (1 : ℂ) x := by
    simpa using ((hasDerivAt_id x).const_add t).ofReal_comp
  refine (HasDerivAt.scomp x h1 h2).congr_deriv ?_
  simp

/-- Forward difference of order $r \ge 1$ of $t \mapsto t^{s + r}$ on $t > 0$ equals
$\bigl(\prod_{j = 1}^r (s + j)\bigr) I_h^r (t \mapsto t^s)(x)$. -/
theorem realFwdDiff_cpow_eq_integral {r : ℕ} (hr : 1 ≤ r) {h x : ℝ} (hh : 0 < h) (hx : 0 < x)
    (s : ℂ) :
    realFwdDiff r h (fun t : ℝ ↦ (t : ℂ) ^ (s + (r : ℂ))) x =
      (∏ j ∈ Finset.Icc 1 r, (s + (j : ℂ))) *
        iterIntervalIntegral r h (fun t : ℝ ↦ (t : ℂ) ^ s) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr)
  clear hr
  induction m generalizing x with
  | zero =>
      simp only [Nat.cast_one, Finset.Icc_self, Finset.prod_singleton,
        iterIntervalIntegral_succ, iterIntervalIntegral_zero, realFwdDiff_def,
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero,
        pow_one, Nat.cast_zero, zero_mul, add_zero, one_mul, neg_mul]
      have hder : ∀ u ∈ Set.Icc (0 : ℝ) h,
          HasDerivAt (fun v : ℝ ↦ ((x + v : ℝ) : ℂ) ^ (s + 1))
            ((s + 1) * ((x + u : ℝ) : ℂ) ^ s) u := fun u hu ↦ by
        simpa [add_sub_cancel_right] using hasDerivAt_ofReal_cpow_add (by linarith [hu.1]) (s + 1)
      have hcont : ContinuousOn (fun v : ℝ ↦ ((x + v : ℝ) : ℂ) ^ (s + 1)) (Set.Icc 0 h) := by
        intro v hv
        exact (Complex.continuousAt_ofReal_cpow_const (x + v) (s + 1)
          (Or.inr (by linarith [hv.1]))).comp
          (by fun_prop : ContinuousAt (fun u : ℝ ↦ x + u) v) |>.continuousWithinAt
      have hint : IntervalIntegrable (fun u : ℝ ↦ (s + 1) * ((x + u : ℝ) : ℂ) ^ s) volume 0 h := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hh.le]
        intro u hu
        exact (continuousAt_const.mul ((Complex.continuousAt_ofReal_cpow_const (x + u) s
          (Or.inr (by linarith [hu.1]))).comp
          (by fun_prop : ContinuousAt (fun v : ℝ ↦ x + v) u))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hcont
        (fun u hu ↦ hder u ⟨hu.1.le, hu.2.le⟩) hint
      rw [intervalIntegral.integral_const_mul, add_zero] at hftc
      simp only [Nat.cast_one, one_mul]
      calc -((x : ℂ) ^ (s + 1)) + ((x + h : ℝ) : ℂ) ^ (s + 1)
          = ((x + h : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1) := by ring
        _ = (s + 1) * ∫ u in (0 : ℝ)..h, ((x + u : ℝ) : ℂ) ^ s := hftc.symm
  | succ m ih =>
      simp only [Nat.succ_eq_add_one] at ih ⊢
      rw [realFwdDiff_step]
      have hstep_ftc (t : ℝ) (ht : 0 < t) :
          ((t + h : ℝ) : ℂ) ^ (s + ((m + 2 : ℕ) : ℂ)) - (t : ℂ) ^ (s + ((m + 2 : ℕ) : ℂ)) =
            (s + ((m + 2 : ℕ) : ℂ)) *
              ∫ u in (0 : ℝ)..h, ((t + u : ℝ) : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ)) := by
        have hexp : s + ((m + 2 : ℕ) : ℂ) = (s + ((m + 1 : ℕ) : ℂ)) + 1 := by push_cast; ring
        rw [hexp]
        have hder : ∀ u ∈ Set.Icc (0 : ℝ) h,
            HasDerivAt (fun v : ℝ ↦ ((t + v : ℝ) : ℂ) ^ ((s + ((m + 1 : ℕ) : ℂ)) + 1))
              (((s + ((m + 1 : ℕ) : ℂ)) + 1) *
                ((t + u : ℝ) : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))) u := fun u hu ↦ by
          simpa [add_sub_cancel_right] using
            hasDerivAt_ofReal_cpow_add (by linarith [hu.1]) ((s + ((m + 1 : ℕ) : ℂ)) + 1)
        have hcont : ContinuousOn
            (fun v : ℝ ↦ ((t + v : ℝ) : ℂ) ^ ((s + ((m + 1 : ℕ) : ℂ)) + 1)) (Set.Icc 0 h) := by
          intro v hv
          exact (Complex.continuousAt_ofReal_cpow_const (t + v) ((s + ((m + 1 : ℕ) : ℂ)) + 1)
            (Or.inr (by linarith [hv.1]))).comp
            (by fun_prop : ContinuousAt (fun u : ℝ ↦ t + u) v) |>.continuousWithinAt
        have hint : IntervalIntegrable
            (fun u : ℝ ↦ ((s + ((m + 1 : ℕ) : ℂ)) + 1) *
              ((t + u : ℝ) : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))) volume 0 h := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hh.le]
          intro u hu
          exact (continuousAt_const.mul ((Complex.continuousAt_ofReal_cpow_const (t + u)
            (s + ((m + 1 : ℕ) : ℂ)) (Or.inr (by linarith [hu.1]))).comp
            (by fun_prop : ContinuousAt (fun v : ℝ ↦ t + v) u))).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh.le hcont
          (fun u hu ↦ hder u ⟨hu.1.le, hu.2.le⟩) hint
        rw [intervalIntegral.integral_const_mul, add_zero] at hftc
        exact hftc.symm
      rw [show m + 1 + 1 = m + 2 by rfl]
      have hterm_congr :
          realFwdDiff (m + 1) h (fun t : ℝ ↦ ((t + h : ℝ) : ℂ) ^ (s + ((m + 2 : ℕ) : ℂ)) -
              (t : ℂ) ^ (s + ((m + 2 : ℕ) : ℂ))) x =
            realFwdDiff (m + 1) h (fun t : ℝ ↦ (s + ((m + 2 : ℕ) : ℂ)) *
              ∫ u in (0 : ℝ)..h, ((t + u : ℝ) : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))) x := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpos : 0 < x + (j : ℝ) * h := by positivity
        dsimp only
        rw [hstep_ftc (x + (j : ℝ) * h) hpos]
      rw [hterm_congr, realFwdDiff_const_mul]
      rw [realFwdDiff_intervalIntegral (m + 1) h 0 h x
        (fun t u ↦ ((t + u : ℝ) : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))) (fun j _ ↦ by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hh.le]
          intro u hu
          have hpos : 0 < x + (j : ℝ) * h + u := by
            linarith [hu.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hh.le]
          exact ((Complex.continuousAt_ofReal_cpow_const (x + (j : ℝ) * h + u)
            (s + ((m + 1 : ℕ) : ℂ)) (Or.inr hpos.ne')).comp
            (by fun_prop : ContinuousAt (fun v : ℝ ↦ x + (j : ℝ) * h + v) u)).continuousWithinAt)]
      have hprod_split : (∏ j ∈ Finset.Icc 1 (m + 2), (s + (j : ℂ))) =
          (s + ((m + 2 : ℕ) : ℂ)) * (∏ j ∈ Finset.Icc 1 (m + 1), (s + (j : ℂ))) := by
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 2), mul_comm]
      rw [hprod_split, iterIntervalIntegral_succ, mul_assoc]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hh.le] at hu
      have hxu : 0 < x + u := by linarith [hu.1]
      rw [← ih hxu]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : x + (j : ℝ) * h + u = (x + u) + (j : ℝ) * h := by ring
      dsimp only
      rw [heq]

end PaperLib.NumberField
