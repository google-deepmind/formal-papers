module

public import PaperLib.Analysis.WalshFourier.Group
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rademacher and Walsh–Paley Characters, Dirichlet Kernels, and Fejér Means

This module defines the Rademacher functions $r_k : G \to \mathbb{R}$, the Walsh–Paley system
$w_n : G \to \mathbb{R}$, binary representation characteristics (`leadingBit`, `trailingBit`,
`bitSpan`, `binaryVariation`), orthonormality of $\{w_n\}_{n \in \mathbb{N}}$ in $L^2(G, \mu)$,
Walsh–Fourier coefficients $\widehat{f}(n)$, partial sums $S_n f$, Fejér means $\sigma_n f$,
Dirichlet kernels $D_n$, and Fejér kernels $K_n$, together with the closed form of $D_{2^n}$,
shift/translation identities (`D_{j + 2^m}`), and convolution representations.

## Main declarations

* `MeasureTheory.WalshFourier.leadingBit`, `MeasureTheory.WalshFourier.trailingBit`,
  `MeasureTheory.WalshFourier.bitSpan`, `MeasureTheory.WalshFourier.binaryVariation`: dyadic bit
  characteristics $|n|$, $[n]$, $\rho(n)$, and $V(n)$.
* `MeasureTheory.WalshFourier.rademacher`, `MeasureTheory.WalshFourier.walsh`: Rademacher
  functions $r_k$ and Walsh–Paley functions $w_n$ on `DyadicGroup`.
* `MeasureTheory.WalshFourier.integral_walsh_mul_walsh`: $L^2(G, \mu)$ orthonormality of $w_n$.
* `MeasureTheory.WalshFourier.walshCoeff`, `MeasureTheory.WalshFourier.partialSum`,
  `MeasureTheory.WalshFourier.fejerMean`, `MeasureTheory.WalshFourier.dirichletKernel`,
  `MeasureTheory.WalshFourier.fejerKernel`: $\widehat{f}(n)$, $S_n f$, $\sigma_n f$, $D_n$, and
  $K_n$.
* `MeasureTheory.WalshFourier.dirichletKernel_two_pow`:
  closed form $D_{2^n} = 2^n \mathbf{1}_{I_n}$.
* `MeasureTheory.WalshFourier.dirichletKernel_add_two_pow`: identity
  $D_{j + 2^m} = D_{2^m} + w_{2^m} D_j$ for $j \le 2^m$.
* `MeasureTheory.WalshFourier.partialSum_eq_integral_dirichletKernel`,
  `MeasureTheory.WalshFourier.fejerMean_eq_integral_fejerKernel`: convolution representations
  of $S_n f$ and $\sigma_n f$.

## References

* Nika Areshidze, Davit Baramidze, Lars-Erik Persson, George Tephnadze, *Weighted maximal
  operators of Fej\'er means of Walsh-Fourier series in the martingale Hardy space $H_{1/2}$*,
  arXiv:2302.12302 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory.WalshFourier

namespace MeasureTheory.WalshFourier

/-! ### 1. Binary Characteristics: $|n|$, $[n]$, $\rho(n)$, and $V(n)$ -/

/-- The highest set bit position $|n| = \max\{j \in \mathbb{N} : n_j \ne 0\}$ for $n \ge 1$
(and $0$ for $n = 0$). -/
def leadingBit (n : ℕ) : ℕ := Nat.log2 n

theorem leadingBit_def (n : ℕ) : leadingBit n = Nat.log2 n := rfl

@[simp, grind =]
theorem leadingBit_zero : leadingBit 0 = 0 := rfl

@[simp, grind =]
theorem leadingBit_two_pow (k : ℕ) : leadingBit (2 ^ k) = k := by
  rw [leadingBit, Nat.log2_eq_log_two, Nat.log_pow one_lt_two]

theorem two_pow_leadingBit_le {n : ℕ} (hn : 0 < n) : 2 ^ leadingBit n ≤ n := by
  rw [leadingBit, Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 hn.ne'

theorem lt_two_pow_leadingBit_succ (n : ℕ) : n < 2 ^ (leadingBit n + 1) := by
  rw [leadingBit, Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self one_lt_two n

theorem testBit_leadingBit {n : ℕ} (hn : 0 < n) : n.testBit (leadingBit n) = true := by
  rw [leadingBit, Nat.testBit_log2 hn.ne']

theorem testBit_eq_false_of_leadingBit_lt {n k : ℕ} (hk : leadingBit n < k) :
    n.testBit k = false :=
  Nat.testBit_eq_false_of_lt ((lt_two_pow_leadingBit_succ n).trans_le
    (Nat.pow_le_pow_right two_pos hk))

theorem leadingBit_eq_iff {n s : ℕ} (hn : 0 < n) :
    leadingBit n = s ↔ 2 ^ s ≤ n ∧ n < 2 ^ (s + 1) := by
  constructor
  · rintro rfl
    exact ⟨two_pow_leadingBit_le hn, lt_two_pow_leadingBit_succ n⟩
  · rintro ⟨h1, h2⟩
    have hlo : s ≤ leadingBit n := by
      rw [leadingBit, Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le one_lt_two h1
    have hhi : leadingBit n < s + 1 := by
      rw [leadingBit, Nat.log2_eq_log_two]
      exact Nat.log_lt_of_lt_pow hn.ne' h2
    omega

/-- The lowest set bit position $[n] = \min\{j \in \mathbb{N} : n_j \ne 0\}$ for $n \ge 1$
(and $0$ for $n = 0$). -/
def trailingBit (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else Nat.find (Nat.exists_testBit_of_ne_zero h)

theorem trailingBit_zero : trailingBit 0 = 0 := by simp [trailingBit]

theorem testBit_trailingBit {n : ℕ} (hn : n ≠ 0) : n.testBit (trailingBit n) = true := by
  rw [trailingBit, dite_eq_right hn]
  exact Nat.find_spec (Nat.exists_testBit_of_ne_zero hn)

theorem testBit_eq_false_of_lt_trailingBit {n k : ℕ} (hk : k < trailingBit n) :
    n.testBit k = false := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [trailingBit, dite_eq_right hn] at hk
    have hnot := Nat.find_min (Nat.exists_testBit_of_ne_zero hn) hk
    cases h : n.testBit k
    · rfl
    · exact False.elim (hnot h)

theorem trailingBit_le_leadingBit (n : ℕ) : trailingBit n ≤ leadingBit n := by
  by_cases hn : n = 0
  · simp [hn, trailingBit_zero]
  · rw [trailingBit, dite_eq_right hn]
    exact Nat.find_le (testBit_leadingBit (Nat.pos_of_ne_zero hn))

/-- The bit span $\rho(n) = |n| - [n]$. -/
def bitSpan (n : ℕ) : ℕ := leadingBit n - trailingBit n

theorem bitSpan_def (n : ℕ) : bitSpan n = leadingBit n - trailingBit n := rfl

/-- The binary variation $V(n) = n_0 + \sum_{k=1}^{|n|+1} |n_k - n_{k-1}|$ matching
$n_0 + \sum_{k=1}^{\infty} |n_k - n_{k-1}|$ in `main.tex`. -/
def binaryVariation (n : ℕ) : ℕ :=
  (if n.testBit 0 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 (leadingBit n + 1),
      if n.testBit k = n.testBit (k - 1) then 0 else 1

theorem binaryVariation_zero : binaryVariation 0 = 0 := by
  simp [binaryVariation]

theorem binaryVariation_one : binaryVariation 1 = 2 := by
  rw [binaryVariation]
  have hl : leadingBit 1 = 0 := by simpa using leadingBit_two_pow 0
  rw [hl]
  decide

theorem binaryVariation_eq_sum (n K : ℕ) (hK : leadingBit n + 1 ≤ K) :
    binaryVariation n =
      (if n.testBit 0 then 1 else 0) +
        ∑ k ∈ Finset.Icc 1 K, if n.testBit k = n.testBit (k - 1) then 0 else 1 := by
  rw [binaryVariation]
  congr 1
  have hsub : Finset.Icc 1 (leadingBit n + 1) ⊆ Finset.Icc 1 K :=
    Finset.Icc_subset_Icc_right hK
  refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
  rw [Finset.mem_Icc] at hk hnot
  have hlt : leadingBit n + 1 < k := by omega
  have hk1 : n.testBit k = false := testBit_eq_false_of_leadingBit_lt (by omega)
  have hk0 : n.testBit (k - 1) = false := testBit_eq_false_of_leadingBit_lt (by omega)
  simp [hk1, hk0]

theorem binaryVariation_two_pow {k : ℕ} (hk : 1 ≤ k) : binaryVariation (2 ^ k) = 2 := by
  rw [binaryVariation, leadingBit_two_pow]
  have hk0 : k ≠ 0 := by omega
  have h0 : (2 ^ k).testBit 0 = false := by
    simp [hk0]
  rw [h0]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  have hmem_k : k ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.2 ⟨hk, Nat.le_succ k⟩
  have hmem_k1 : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  rw [← Finset.sum_erase_add _ _ hmem_k1]
  have hmem_k' : k ∈ (Finset.Icc 1 (k + 1)).erase (k + 1) :=
    Finset.mem_erase.2 ⟨by omega, hmem_k⟩
  rw [← Finset.sum_erase_add _ _ hmem_k']
  have hzero : ∑ i ∈ ((Finset.Icc 1 (k + 1)).erase (k + 1)).erase k,
      (if (2 ^ k).testBit i = (2 ^ k).testBit (i - 1) then 0 else 1) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_Icc] at hi
    have hik : i ≠ k := hi.1
    have hik1 : i ≠ k + 1 := hi.2.1
    have hi1 : (2 ^ k).testBit i = false := Nat.testBit_two_pow_of_ne hik.symm
    have hi0 : (2 ^ k).testBit (i - 1) = false :=
      Nat.testBit_two_pow_of_ne (show k ≠ i - 1 by omega)
    simp [hi1, hi0]
  have hk_term : (if (2 ^ k).testBit k = (2 ^ k).testBit (k - 1) then 0 else 1) = 1 := by
    have hk_sub : k ≠ k - 1 := by omega
    simp [hk_sub]
  have hk1_term : (if (2 ^ k).testBit (k + 1) = (2 ^ k).testBit (k + 1 - 1) then 0 else 1) = 1 := by
    simp [Nat.testBit_two_pow_of_ne (show k ≠ k + 1 by omega)]
  rw [hzero, zero_add, hk_term, hk1_term]

/-! ### 2. Rademacher and Walsh–Paley Characters -/

/-- The $k$-th Rademacher function $r_k(x) = (-1)^{x_k}$ on `DyadicGroup`. -/
def rademacher (k : ℕ) (x : DyadicGroup) : ℝ :=
  if x k = 0 then 1 else -1

theorem rademacher_def (k : ℕ) (x : DyadicGroup) :
    rademacher k x = if x k = 0 then 1 else -1 := rfl

@[simp, grind =]
theorem rademacher_apply_zero {k : ℕ} {x : DyadicGroup} (hx : x k = 0) :
    rademacher k x = 1 := by simp [rademacher, hx]

@[simp, grind =]
theorem rademacher_apply_one {k : ℕ} {x : DyadicGroup} (hx : x k = 1) :
    rademacher k x = -1 := by simp [rademacher, hx]

theorem rademacher_zero (k : ℕ) : rademacher k 0 = 1 := rademacher_apply_zero rfl

@[simp]
theorem rademacher_sq (k : ℕ) (x : DyadicGroup) : rademacher k x * rademacher k x = 1 := by
  unfold rademacher
  split_ifs <;> norm_num

@[simp]
theorem abs_rademacher (k : ℕ) (x : DyadicGroup) : |rademacher k x| = 1 := by
  unfold rademacher
  split_ifs <;> norm_num

theorem rademacher_add (k : ℕ) (x y : DyadicGroup) :
    rademacher k (x + y) = rademacher k x * rademacher k y := by
  unfold rademacher
  simp only [Pi.add_apply]
  rcases zmod2_eq_zero_or_one (x k) with hx0 | hx1 <;>
    rcases zmod2_eq_zero_or_one (y k) with hy0 | hy1
  · simp [hx0, hy0]
  · simp [hx0, hy1]
  · simp [hx1, hy0]
  · have hsum : (1 : ZMod 2) + 1 = 0 := by decide
    simp [hx1, hy1, hsum]

@[fun_prop]
theorem measurable_rademacher (k : ℕ) : Measurable (rademacher k) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurable_pi_apply k) (DiscreteMeasurableSpace.forall_measurableSet {0})

/-- The $n$-th Walsh–Paley function $w_n(x) = \prod_{k=0}^\infty r_k(x)^{n_k}$ on `DyadicGroup`. -/
def walsh (n : ℕ) (x : DyadicGroup) : ℝ :=
  ∏ k ∈ Finset.range (leadingBit n + 1), if n.testBit k then rademacher k x else 1

theorem walsh_def (n : ℕ) (x : DyadicGroup) :
    walsh n x = ∏ k ∈ Finset.range (leadingBit n + 1), if n.testBit k then rademacher k x else 1 :=
  rfl

theorem walsh_eq_prod_of_le {n K : ℕ} (hK : leadingBit n + 1 ≤ K) (x : DyadicGroup) :
    walsh n x = ∏ k ∈ Finset.range K, if n.testBit k then rademacher k x else 1 := by
  rw [walsh]
  refine Finset.prod_subset (f := fun k ↦ if n.testBit k then rademacher k x else (1 : ℝ))
    (Finset.range_mono hK) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  have hbit : n.testBit k = false := testBit_eq_false_of_leadingBit_lt (by omega)
  simp [hbit]

@[simp]
theorem walsh_zero (x : DyadicGroup) : walsh 0 x = 1 := by
  simp [walsh]

@[simp]
theorem walsh_apply_zero (n : ℕ) : walsh n 0 = 1 := by
  rw [walsh]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs <;> simp

@[simp]
theorem walsh_two_pow (k : ℕ) (x : DyadicGroup) : walsh (2 ^ k) x = rademacher k x := by
  rw [walsh, leadingBit_two_pow]
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
  rw [← Finset.mul_prod_erase _ _ hmem]
  have hrest : ∏ i ∈ (Finset.range (k + 1)).erase k,
      (if (2 ^ k).testBit i then rademacher i x else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : k ≠ i := (Finset.mem_erase.1 hi).1.symm
    simp [hne]
  rw [hrest, mul_one, Nat.testBit_two_pow_self, ite_eq_left rfl]

@[simp]
theorem walsh_mul_self (n : ℕ) (x : DyadicGroup) : walsh n x * walsh n x = 1 := by
  rw [walsh, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  split_ifs <;> simp

@[simp]
theorem abs_walsh (n : ℕ) (x : DyadicGroup) : |walsh n x| = 1 := by
  have h := walsh_mul_self n x
  have hsq : |walsh n x| ^ 2 = 1 := by
    rw [sq_abs, sq, h]
  nlinarith [abs_nonneg (walsh n x)]

theorem walsh_add (n : ℕ) (x y : DyadicGroup) : walsh n (x + y) = walsh n x * walsh n y := by
  simp only [walsh, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs
  · exact rademacher_add k x y
  · ring

theorem walsh_xor (m n : ℕ) (x : DyadicGroup) : walsh (m ^^^ n) x = walsh m x * walsh n x := by
  rw [walsh_eq_prod_of_le (le_max_of_le_right (le_max_right _ _)) x,
    walsh_eq_prod_of_le (le_max_left (leadingBit m + 1)
      (max (leadingBit n + 1) (leadingBit (m ^^^ n) + 1))) x,
    walsh_eq_prod_of_le (le_max_of_le_right (le_max_left (leadingBit n + 1)
      (leadingBit (m ^^^ n) + 1))) x,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Nat.testBit_xor]
  cases hm : m.testBit k <;> cases hn : n.testBit k <;> simp

@[fun_prop]
theorem measurable_walsh (n : ℕ) : Measurable (walsh n) := by
  rw [funext (walsh_def n)]
  refine Finset.measurable_prod _ fun k _ ↦ ?_
  by_cases h : n.testBit k = true
  · simp [h, measurable_rademacher k]
  · simp [h]

theorem stronglyMeasurable_walsh (n : ℕ) : StronglyMeasurable (walsh n) :=
  (measurable_walsh n).stronglyMeasurable

theorem integrable_walsh (n : ℕ) : Integrable (walsh n) haarMeasure := by
  refine Integrable.of_bound (stronglyMeasurable_walsh n).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs]

theorem walsh_eq_one_of_mem_originCylinder {k n : ℕ} (hk : k < 2 ^ n) {x : DyadicGroup}
    (hx : x ∈ originCylinder n) : walsh k x = 1 := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hlog : leadingBit k < n := by
      have h1 : 2 ^ leadingBit k < 2 ^ n :=
        (two_pow_leadingBit_le (Nat.pos_of_ne_zero hk0)).trans_lt hk
      exact Nat.pow_lt_pow_iff_right one_lt_two |>.1 h1
    rw [walsh]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj_lt : j < n := (Finset.mem_range.1 hj).trans_le hlog
    split_ifs
    · exact rademacher_apply_zero (hx j hj_lt)
    · rfl

theorem walsh_eq_of_mem_cylinder {k n : ℕ} (hk : k < 2 ^ n) {x y : DyadicGroup}
    (hxy : y ∈ cylinder n x) : walsh k y = walsh k x := by
  have hdiff : x + y ∈ originCylinder n := by
    rw [← add_mem_cylinder_self_iff (n := n) (x := x) (t := x + y), dyadicGroup_add_cancel_left]
    exact hxy
  have hmul : walsh k (x + y) = 1 := walsh_eq_one_of_mem_originCylinder hk hdiff
  rw [walsh_add] at hmul
  calc
    walsh k y = walsh k x * walsh k x * walsh k y := by rw [walsh_mul_self, one_mul]
    _ = walsh k x * (walsh k x * walsh k y) := by ring
    _ = walsh k x * 1 := by rw [hmul]
    _ = walsh k x := mul_one _

/-! ### 3. Orthonormality of the Walsh–Paley System in $L^2(G, \mu)$ -/

theorem integral_rademacher (k : ℕ) : ∫ x, rademacher k x ∂haarMeasure = 0 := by
  have h1 : ∫ x, rademacher k (x + basisVec k) ∂haarMeasure = ∫ x, rademacher k x ∂haarMeasure := by
    calc
      ∫ x, rademacher k (x + basisVec k) ∂haarMeasure
          = ∫ x, rademacher k (basisVec k + x) ∂haarMeasure := by simp_rw [add_comm]
      _ = ∫ x, rademacher k x ∂haarMeasure := integral_add_left_eq_self (basisVec k) (rademacher k)
  have h2 : ∀ x, rademacher k (x + basisVec k) = -rademacher k x := fun x ↦ by
    rw [rademacher_add, rademacher_apply_one (basisVec_self k)]
    ring
  simp_rw [h2, integral_neg] at h1
  linarith

theorem integral_walsh_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∫ x, walsh n x ∂haarMeasure = 0 := by
  let k := leadingBit n
  have hshift : ∀ x, walsh n (x + basisVec k) = -walsh n x := fun x ↦ by
    rw [walsh_add]
    have hwb : walsh n (basisVec k) = -1 := by
      rw [walsh]
      have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
      rw [← Finset.mul_prod_erase _ _ hk_mem]
      have hrest : ∏ j ∈ (Finset.range (k + 1)).erase k,
          (if n.testBit j then rademacher j (basisVec k) else 1) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hne : j ≠ k := (Finset.mem_erase.1 hj).1
        split_ifs
        · exact rademacher_apply_zero (basisVec_ne hne)
        · rfl
      have hbit : n.testBit k = true := testBit_leadingBit (Nat.pos_of_ne_zero hn)
      simp [k, hbit, hrest]
    rw [hwb]
    ring
  have hinv : ∫ x, walsh n (x + basisVec k) ∂haarMeasure = ∫ x, walsh n x ∂haarMeasure := by
    calc
      ∫ x, walsh n (x + basisVec k) ∂haarMeasure
          = ∫ x, walsh n (basisVec k + x) ∂haarMeasure := by simp_rw [add_comm]
      _ = ∫ x, walsh n x ∂haarMeasure := integral_add_left_eq_self (basisVec k) (walsh n)
  simp_rw [hshift, integral_neg] at hinv
  linarith

theorem integral_walsh (n : ℕ) :
    ∫ x, walsh n x ∂haarMeasure = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, integral_walsh_of_ne_zero hn]

theorem integral_walsh_mul_walsh (m n : ℕ) :
    ∫ x, walsh m x * walsh n x ∂haarMeasure = if m = n then 1 else 0 := by
  have hxor : ∀ x, walsh m x * walsh n x = walsh (m ^^^ n) x := fun x ↦ (walsh_xor m n x).symm
  have hiff : m ^^^ n = 0 ↔ m = n := by
    constructor
    · intro h
      have := congrArg (· ^^^ n) h
      simpa [Nat.xor_assoc, Nat.xor_self] using this
    · rintro rfl
      exact Nat.xor_self m
  simp_rw [hxor, integral_walsh, hiff]

/-! ### 4. Fourier Coefficients, Partial Sums, Fejér Means, and Kernels -/

/-- The $n$-th Walsh–Fourier coefficient $\widehat{f}(n) = \int_G f w_n\, d\mu$. -/
noncomputable def walshCoeff (f : DyadicGroup → ℝ) (n : ℕ) : ℝ :=
  ∫ x, f x * walsh n x ∂haarMeasure

theorem walshCoeff_def (f : DyadicGroup → ℝ) (n : ℕ) :
    walshCoeff f n = ∫ x, f x * walsh n x ∂haarMeasure := rfl

/-- The $n$-th Walsh Dirichlet kernel $D_n(x) = \sum_{k=0}^{n-1} w_k(x)$. -/
def dirichletKernel (n : ℕ) (x : DyadicGroup) : ℝ :=
  ∑ k ∈ Finset.range n, walsh k x

theorem dirichletKernel_def (n : ℕ) (x : DyadicGroup) :
    dirichletKernel n x = ∑ k ∈ Finset.range n, walsh k x := rfl

@[simp]
theorem dirichletKernel_zero (x : DyadicGroup) : dirichletKernel 0 x = 0 := by
  simp [dirichletKernel]

@[simp]
theorem dirichletKernel_one (x : DyadicGroup) : dirichletKernel 1 x = 1 := by
  simp [dirichletKernel]

@[fun_prop]
theorem measurable_dirichletKernel (n : ℕ) : Measurable (dirichletKernel n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_walsh k

theorem abs_dirichletKernel_le (n : ℕ) (x : DyadicGroup) : |dirichletKernel n x| ≤ n := by
  rw [dirichletKernel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp

theorem integrable_dirichletKernel (n : ℕ) : Integrable (dirichletKernel n) haarMeasure := by
  refine Integrable.of_bound (measurable_dirichletKernel n).stronglyMeasurable.aestronglyMeasurable
    n (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_dirichletKernel_le n x)

/-- The $n$-th Walsh Fejér kernel $K_n(x) = \frac{1}{n} \sum_{k=1}^n D_k(x)$ for $n \ge 1$
(and $0$ for $n = 0$). -/
noncomputable def fejerKernel (n : ℕ) (x : DyadicGroup) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, dirichletKernel k x

theorem fejerKernel_def (n : ℕ) (x : DyadicGroup) :
    fejerKernel n x =
      if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, dirichletKernel k x := rfl

@[simp]
theorem fejerKernel_zero (x : DyadicGroup) : fejerKernel 0 x = 0 := by simp [fejerKernel]

@[simp]
theorem fejerKernel_one (x : DyadicGroup) : fejerKernel 1 x = 1 := by
  simp [fejerKernel]

theorem mul_fejerKernel_eq {n : ℕ} (hn : n ≠ 0) (x : DyadicGroup) :
    (n : ℝ) * fejerKernel n x = ∑ k ∈ Finset.Icc 1 n, dirichletKernel k x := by
  rw [fejerKernel, ite_eq_right hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  field_simp [hn0]

@[fun_prop]
theorem measurable_fejerKernel (n : ℕ) : Measurable (fejerKernel n) := by
  rw [funext (fejerKernel_def n)]
  split_ifs
  · exact measurable_const
  · exact (Finset.measurable_sum _ fun k _ ↦ measurable_dirichletKernel k).const_mul _

/-- The $n$-th partial sum $S_n f(x) = \sum_{k=0}^{n-1} \widehat{f}(k) w_k(x)$
(with $S_0 f = 0$). -/
noncomputable def partialSum (n : ℕ) (f : DyadicGroup → ℝ) (x : DyadicGroup) : ℝ :=
  ∑ k ∈ Finset.range n, walshCoeff f k * walsh k x

theorem partialSum_def (n : ℕ) (f : DyadicGroup → ℝ) (x : DyadicGroup) :
    partialSum n f x = ∑ k ∈ Finset.range n, walshCoeff f k * walsh k x := rfl

@[simp]
theorem partialSum_zero (f : DyadicGroup → ℝ) (x : DyadicGroup) : partialSum 0 f x = 0 := by
  simp [partialSum]

/-- The $n$-th Fejér mean $\sigma_n f(x) = \frac{1}{n} \sum_{k=1}^n S_k f(x)$ for $n \ge 1$
(and $0$ for $n = 0$). -/
noncomputable def fejerMean (n : ℕ) (f : DyadicGroup → ℝ) (x : DyadicGroup) : ℝ :=
  if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, partialSum k f x

theorem fejerMean_def (n : ℕ) (f : DyadicGroup → ℝ) (x : DyadicGroup) :
    fejerMean n f x =
      if n = 0 then 0 else (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, partialSum k f x := rfl

@[simp]
theorem fejerMean_zero (f : DyadicGroup → ℝ) (x : DyadicGroup) : fejerMean 0 f x = 0 := by
  simp [fejerMean]

@[fun_prop]
theorem measurable_partialSum (n : ℕ) (f : DyadicGroup → ℝ) : Measurable (partialSum n f) :=
  Finset.measurable_sum _ fun k _ ↦ (measurable_walsh k).const_mul _

@[fun_prop]
theorem measurable_fejerMean (n : ℕ) (f : DyadicGroup → ℝ) : Measurable (fejerMean n f) := by
  rw [funext (fejerMean_def n f)]
  split_ifs
  · exact measurable_const
  · exact (Finset.measurable_sum _ fun k _ ↦ measurable_partialSum k f).const_mul _

/-! ### 5. Exact Formulas for $D_{2^n}$, Shifts $D_{j + 2^m}$, and Convolutions -/

/-- Closed form of $D_{2^n}$ (Equation `\eqref{1dn}`): $D_{2^n}(x) = 2^n$ on $I_n$ and $0$ on
$\overline{I_n}$. -/
theorem dirichletKernel_two_pow (n : ℕ) (x : DyadicGroup) [Decidable (x ∈ originCylinder n)] :
    dirichletKernel (2 ^ n) x = if x ∈ originCylinder n then (2 : ℝ) ^ n else 0 := by
  by_cases hx : x ∈ originCylinder n
  · rw [ite_eq_left hx, dirichletKernel]
    have hterm : ∀ k ∈ Finset.range (2 ^ n), walsh k x = 1 := fun k hk ↦
      walsh_eq_one_of_mem_originCylinder (Finset.mem_range.1 hk) hx
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  · rw [ite_eq_right hx]
    simp only [mem_originCylinder] at hx
    push Not at hx
    obtain ⟨m, hm, hxm⟩ := hx
    have hxm1 : x m = 1 := (zmod2_eq_zero_or_one (x m)).resolve_left hxm
    have hbm : (2 ^ m) < 2 ^ n := Nat.pow_lt_pow_right one_lt_two hm
    have hshift : ∀ k ∈ Finset.range (2 ^ n),
        walsh (k ^^^ 2 ^ m) x = -walsh k x := fun k _ ↦ by
      rw [walsh_xor, walsh_two_pow, rademacher_apply_one hxm1]
      ring
    have hperm : ∑ k ∈ Finset.range (2 ^ n), walsh (k ^^^ 2 ^ m) x =
        ∑ k ∈ Finset.range (2 ^ n), walsh k x := by
      refine Finset.sum_bij (fun k _ ↦ k ^^^ 2 ^ m) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro k hk
        rw [Finset.mem_range] at hk ⊢
        exact Nat.xor_lt_two_pow hk hbm
      · intro a _ b _ hab
        have h := congrArg (· ^^^ 2 ^ m) hab
        simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h
      · intro b hb
        rw [Finset.mem_range] at hb
        exact ⟨b ^^^ 2 ^ m, Finset.mem_range.2 (Nat.xor_lt_two_pow hb hbm),
          by simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
    have hsum_neg : dirichletKernel (2 ^ n) x = -dirichletKernel (2 ^ n) x := by
      calc
        dirichletKernel (2 ^ n) x
            = ∑ k ∈ Finset.range (2 ^ n), walsh (k ^^^ 2 ^ m) x := hperm.symm
        _ = ∑ k ∈ Finset.range (2 ^ n), (-walsh k x) := Finset.sum_congr rfl hshift
        _ = -dirichletKernel (2 ^ n) x := by simp [dirichletKernel, Finset.sum_neg_distrib]
    linarith

@[simp]
theorem dirichletKernel_two_pow_of_mem {n : ℕ} {x : DyadicGroup} (hx : x ∈ originCylinder n) :
    dirichletKernel (2 ^ n) x = (2 : ℝ) ^ n := by
  classical
  rw [dirichletKernel_two_pow, ite_eq_left hx]

theorem dirichletKernel_two_pow_of_notMem {n : ℕ} {x : DyadicGroup} (hx : x ∉ originCylinder n) :
    dirichletKernel (2 ^ n) x = 0 := by
  classical
  rw [dirichletKernel_two_pow, ite_eq_right hx]

theorem dirichletKernel_two_pow_nonneg (n : ℕ) (x : DyadicGroup) :
    0 ≤ dirichletKernel (2 ^ n) x := by
  classical
  rw [dirichletKernel_two_pow]
  split_ifs <;> positivity

/-- Walsh shift identity $w_{k + 2^m}(x) = w_{2^m}(x) w_k(x)$ when $k < 2^m$. -/
theorem walsh_add_two_pow {k m : ℕ} (hk : k < 2 ^ m) (x : DyadicGroup) :
    walsh (k + 2 ^ m) x = walsh (2 ^ m) x * walsh k x := by
  have hxor : k ^^^ 2 ^ m = k + 2 ^ m := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    simp only [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases him : i = m
    · subst him
      have hk0 : k.testBit i = false := Nat.testBit_eq_false_of_lt hk
      have hadd : (k + 2 ^ i).testBit i = true := by
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hk0]
        simp
      simp [hk0, hadd]
    · have hklt : (k + 2 ^ m).testBit i = k.testBit i := by
        rcases lt_or_gt_of_ne him with hlt | hgt
        · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]
        · have hk0 : k.testBit i = false :=
            Nat.testBit_eq_false_of_lt (hk.trans (Nat.pow_lt_pow_right one_lt_two hgt))
          have hadd0 : (k + 2 ^ m).testBit i = false := by
            have hsum_lt : k + 2 ^ m < 2 ^ i := by
              have hle : 2 ^ m + 2 ^ m ≤ 2 ^ i := by
                have h2 : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
                rw [h2]
                exact Nat.pow_le_pow_right two_pos hgt
              omega
            exact Nat.testBit_eq_false_of_lt hsum_lt
          rw [hk0, hadd0]
      simp [hklt, show ¬m = i by exact Ne.symm him]
  rw [← hxor, walsh_xor, mul_comm]

/-- Shift identity $D_{j + 2^m} = D_{2^m} + w_{2^m} D_j$ valid for all $j \le 2^m$. -/
theorem dirichletKernel_add_two_pow {j m : ℕ} (hj : j ≤ 2 ^ m) (x : DyadicGroup) :
    dirichletKernel (j + 2 ^ m) x =
      dirichletKernel (2 ^ m) x + walsh (2 ^ m) x * dirichletKernel j x := by
  rw [dirichletKernel, Nat.add_comm j (2 ^ m), Finset.sum_range_add, dirichletKernel,
    dirichletKernel, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < 2 ^ m := (Finset.mem_range.1 hk).trans_le hj
  rw [Nat.add_comm (2 ^ m) k, walsh_add_two_pow hk_lt x]

/-- Convolution formula for Walsh–Fourier partial sums:
$S_n f(x) = \int_G f(t) D_n(x + t)\, d\mu(t)$. -/
theorem partialSum_eq_integral_dirichletKernel (n : ℕ) {f : DyadicGroup → ℝ}
    (hf : Integrable f haarMeasure) (x : DyadicGroup) :
    partialSum n f x = ∫ t, f t * dirichletKernel n (x + t) ∂haarMeasure := by
  rw [partialSum]
  have hint : ∀ k ∈ Finset.range n,
      Integrable (fun t ↦ (f t * walsh k t) * walsh k x) haarMeasure := fun k _ ↦ by
    refine Integrable.mul_const ?_ _
    simpa only [mul_comm] using hf.bdd_mul (stronglyMeasurable_walsh k).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_walsh])
  have hsum_int :
      ∑ k ∈ Finset.range n, walshCoeff f k * walsh k x =
        ∑ k ∈ Finset.range n, ∫ t, (f t * walsh k t) * walsh k x ∂haarMeasure := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [walshCoeff, ← integral_mul_const]
  rw [hsum_int, ← integral_finsetSum _ hint]
  congr 1
  ext t
  simp only [dirichletKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [walsh_add]
  ring

/-- Translation form of the partial-sum convolution:
$S_n f(x) = \int_G f(x + u) D_n(u)\, d\mu(u)$. -/
theorem partialSum_eq_integral_add_dirichletKernel (n : ℕ) {f : DyadicGroup → ℝ}
    (hf : Integrable f haarMeasure) (x : DyadicGroup) :
    partialSum n f x = ∫ u, f (x + u) * dirichletKernel n u ∂haarMeasure := by
  rw [partialSum_eq_integral_dirichletKernel n hf x]
  have h := integral_add_left_eq_self x (fun u ↦ f u * dirichletKernel n (x + u))
  simpa only [dyadicGroup_add_cancel_left] using h.symm

/-- Convolution formula for Fejér means:
$\sigma_n f(x) = \int_G f(t) K_n(x + t)\, d\mu(t)$. -/
theorem fejerMean_eq_integral_fejerKernel (n : ℕ) {f : DyadicGroup → ℝ}
    (hf : Integrable f haarMeasure) (x : DyadicGroup) :
    fejerMean n f x = ∫ t, f t * fejerKernel n (x + t) ∂haarMeasure := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [fejerMean, ite_eq_right hn]
    have hfk : ∀ t, fejerKernel n (x + t) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, dirichletKernel k (x + t) := fun t ↦ by
      rw [fejerKernel, ite_eq_right hn]
    simp_rw [hfk]
    have hint : ∀ k ∈ Finset.Icc 1 n,
        Integrable (fun t ↦ f t * dirichletKernel k (x + t)) haarMeasure := fun k _ ↦ by
      have hmeas : AEStronglyMeasurable (fun t ↦ dirichletKernel k (x + t)) haarMeasure :=
        ((measurable_dirichletKernel k).comp
          (measurable_add_left_dyadic x)).stronglyMeasurable.aestronglyMeasurable
      simpa only [mul_comm] using hf.bdd_mul hmeas
        (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using abs_dirichletKernel_le k (x + t))
    have hsum : ∑ k ∈ Finset.Icc 1 n, partialSum k f x =
        ∫ t, ∑ k ∈ Finset.Icc 1 n, f t * dirichletKernel k (x + t) ∂haarMeasure := by
      rw [integral_finsetSum _ hint]
      exact Finset.sum_congr rfl fun k _ ↦ partialSum_eq_integral_dirichletKernel k hf x
    rw [hsum, ← integral_const_mul]
    congr 1
    ext t
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Translation form of the Fejér-mean convolution:
$\sigma_n f(x) = \int_G f(x + u) K_n(u)\, d\mu(u)$. -/
theorem fejerMean_eq_integral_add_fejerKernel (n : ℕ) {f : DyadicGroup → ℝ}
    (hf : Integrable f haarMeasure) (x : DyadicGroup) :
    fejerMean n f x = ∫ u, f (x + u) * fejerKernel n u ∂haarMeasure := by
  rw [fejerMean_eq_integral_fejerKernel n hf x]
  have h := integral_add_left_eq_self x (fun u ↦ f u * fejerKernel n (x + u))
  simpa only [dyadicGroup_add_cancel_left] using h.symm

/-- Vanishing of partial sums `S_n a = 0` when `a` has mean zero on `I_M` and `n ≤ 2^M`
(in particular for $n < 2^M$). -/
theorem partialSum_eq_zero_of_support_cylinder {M n : ℕ} (hn : n ≤ 2 ^ M) {a : DyadicGroup → ℝ}
    (hsupp : ∀ x, x ∉ originCylinder M → a x = 0)
    (hmean : ∫ x in originCylinder M, a x ∂haarMeasure = 0) (ha : Integrable a haarMeasure) :
    partialSum n a = 0 := by
  ext x
  rw [Pi.zero_apply, partialSum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_lt : k < 2 ^ M := (Finset.mem_range.1 hk).trans_le hn
  have hcoeff : walshCoeff a k = 0 := by
    have hint_mul : Integrable (fun y ↦ a y * walsh k y) haarMeasure := by
      simpa only [mul_comm] using ha.bdd_mul (stronglyMeasurable_walsh k).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_walsh])
    rw [walshCoeff, ← integral_add_compl (measurableSet_originCylinder M) hint_mul]
    have hc : ∫ y in (originCylinder M)ᶜ, a y * walsh k y ∂haarMeasure = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hsupp y hy]
    have hi : ∫ y in originCylinder M, a y * walsh k y ∂haarMeasure =
        ∫ y in originCylinder M, a y ∂haarMeasure := by
      refine setIntegral_congr_fun (measurableSet_originCylinder M) fun y hy ↦ ?_
      rw [walsh_eq_one_of_mem_originCylinder hk_lt hy, mul_one]
    rw [hi, hmean, hc, add_zero]
  simp [hcoeff]

/-- Vanishing of Fejér means `\sigma_n a = 0` when `a` has mean zero on `I_M` and `n ≤ 2^M`
(in particular for $n < 2^M$). -/
theorem fejerMean_eq_zero_of_support_cylinder {M n : ℕ} (hn : n ≤ 2 ^ M) {a : DyadicGroup → ℝ}
    (hsupp : ∀ x, x ∉ originCylinder M → a x = 0)
    (hmean : ∫ x in originCylinder M, a x ∂haarMeasure = 0) (ha : Integrable a haarMeasure) :
    fejerMean n a = 0 := by
  ext x
  rw [Pi.zero_apply]
  unfold fejerMean
  split_ifs
  · rfl
  · have hsum : ∑ k ∈ Finset.Icc 1 n, partialSum k a x = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ 2 ^ M := (Finset.mem_Icc.1 hk).2.trans hn
      rw [partialSum_eq_zero_of_support_cylinder hk_le hsupp hmean ha]
      rfl
    simp [hsum]

end MeasureTheory.WalshFourier
