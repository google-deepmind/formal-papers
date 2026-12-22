/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DiscreteFractional.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Chu–Vandermonde Convolution, Caputo–Volterra Equivalence, and Non-Periodicity

Establishes the fundamental structural theorems of discrete fractional difference calculus:

1. **Chu–Vandermonde kernel convolution**:
   $$\sum_{k=0}^n \frac{\Gamma(\alpha + k)}{\Gamma(\alpha)\,\Gamma(k + 1)}
     \frac{\Gamma(\beta + n - k)}{\Gamma(\beta)\,\Gamma(n - k + 1)}
     = \frac{\Gamma(\alpha + \beta + n)}{\Gamma(\alpha + \beta)\,\Gamma(n + 1)}$$
   for all $\alpha, \beta > 0$ and $n \in \mathbb{N}$ (and its complementary unit sum at
   $\beta = 1 - \alpha$).
2. **Caputo–Volterra equivalence (`DiscreteFractional.caputoDiff_eq_iff_volterraMapSol`)**:
   for $0 < \alpha \le 1$, the Caputo-like fractional difference equation
   $\Delta^\alpha x(t) = f(x(t + \alpha - 1)) - x(t + \alpha - 1)$ ($t \in \mathbb{N}_{1-\alpha}$)
   is equivalent to the Volterra summation equation
   $x(t) = x(0) + \sum_{j=1}^t \frac{\Gamma(t - j + \alpha)}{\Gamma(\alpha)\,\Gamma(t - j + 1)}
   (f(x(j - 1)) - x(j - 1))$.
3. **Integer-order specialization and non-existence of non-constant exact periodic orbits**:
   at $\alpha = 1$, `DiscreteFractional.volterraMapSol 1 f x` reduces to $x(t + 1) = f(x(t))$,
   whereas for $0 < \alpha < 1$, every exact $T$-periodic solution ($T \ge 1$) of
   `DiscreteFractional.volterraMapSol α f x` is constant.

## Main declarations

* `DiscreteFractional.sum_multichoose_mul_multichoose`,
  `DiscreteFractional.sum_fracKernel_mul_fracKernel`,
  `DiscreteFractional.sum_fracKernel_mul_compl`.
* `DiscreteFractional.caputoDiff_eq_iff_volterra_forcing`,
  `DiscreteFractional.caputoDiff_eq_iff_volterraMapSol`,
  `DiscreteFractional.caputoDiffOn_eq_iff_volterraMapSol`.
* `DiscreteFractional.volterraMapSol_one_iff`,
  `DiscreteFractional.volterraMapOrbit_one_eq_iterate`,
  `DiscreteFractional.eq_const_of_periodic_volterraMapSol`.

## References

* Sachin Bhalekar, Janardhan Chevala, Prashant M. Gade, *Dynamical Analysis Of Fractional Order
  Generalized Logistic Map*, arXiv:2409.07174 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Polynomial
open scoped Topology

namespace DiscreteFractional

/-! ### Chu–Vandermonde Convolution for Discrete Fractional Kernels -/

section Convolution

/-- Chu–Vandermonde convolution for real `Ring.multichoose`:
$\sum_{k=0}^n \mathrm{multichoose}(\alpha, k)\,\mathrm{multichoose}(\beta, n - k) =
\mathrm{multichoose}(\alpha + \beta, n)$. -/
theorem sum_multichoose_mul_multichoose (α β : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Ring.multichoose α k * Ring.multichoose β (n - k) =
      Ring.multichoose (α + β) n := by
  let f : ℝ → ℂ → ℂ := fun r z ↦ 1 / (1 - z) ^ (r : ℂ)
  have hps (r : ℝ) :
      HasFPowerSeriesAt (f r)
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ Ring.choose ((r : ℂ) + k - 1) k) 0 :=
    (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (r : ℂ)).hasFPowerSeriesAt
  have hcast_mc (r : ℝ) (k : ℕ) :
      ((Ring.multichoose r k : ℝ) : ℂ) = Ring.multichoose (r : ℂ) k :=
    Ring.map_multichoose (algebraMap ℝ ℂ) r k
  have hcoeff (r : ℝ) (k : ℕ) :
      PowerSeries.coeff k (TauCeti.taylorSeries (f r) 0) = (Ring.multichoose r k : ℂ) := by
    rw [(hps r).coeff_taylorSeries k]
    have h1 :
        (FormalMultilinearSeries.ofScalars ℂ fun k ↦ Ring.choose ((r : ℂ) + k - 1) k).coeff k =
          Ring.choose ((r : ℂ) + k - 1) k := by
      simp [FormalMultilinearSeries.coeff, FormalMultilinearSeries.ofScalars,
        show (1 : Fin k → ℂ) = fun _ ↦ 1 from rfl]
    rw [h1, ← Ring.multichoose_eq, ← hcast_mc]
  have hmul : f α * f β =ᶠ[𝓝 (0 : ℂ)] f (α + β) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    have h1z : (1 - z) ≠ 0 := by
      intro h
      have : z = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hz
      exact lt_irrefl 1 hz
    simp only [Pi.mul_apply, f, one_div, ← mul_inv, Complex.ofReal_add,
      Complex.cpow_add _ _ h1z]
  have hts :
      PowerSeries.coeff n (TauCeti.taylorSeries (f α * f β) 0) =
        PowerSeries.coeff n (TauCeti.taylorSeries (f (α + β)) 0) :=
    congrArg (PowerSeries.coeff n) (TauCeti.taylorSeries_congr hmul)
  rw [TauCeti.taylorSeries_mul (hps α).analyticAt (hps β).analyticAt, PowerSeries.coeff_mul,
    hcoeff (α + β) n] at hts
  have hsum :
      (∑ x ∈ Finset.antidiagonal n,
        PowerSeries.coeff x.1 (TauCeti.taylorSeries (f α) 0) *
          PowerSeries.coeff x.2 (TauCeti.taylorSeries (f β) 0)) =
        ∑ k ∈ Finset.range (n + 1),
          ((Ring.multichoose α k : ℂ) * (Ring.multichoose β (n - k) : ℂ)) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (TauCeti.taylorSeries (f α) 0) *
        PowerSeries.coeff b (TauCeti.taylorSeries (f β) 0))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff α k, hcoeff β (n - k)]
  rw [hsum] at hts
  refine Complex.ofReal_inj.mp ?_
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, hcast_mc]
  exact hts

/-- Chu–Vandermonde convolution for `DiscreteFractional.fracKernel`:
for $\alpha, \beta > 0$, $\sum_{k=0}^n K_\alpha(k)\,K_\beta(n - k) = K_{\alpha + \beta}(n)$. -/
theorem sum_fracKernel_mul_fracKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), fracKernel α k * fracKernel β (n - k) =
      fracKernel (α + β) n := by
  have hsum :
      ∑ k ∈ Finset.range (n + 1), fracKernel α k * fracKernel β (n - k) =
        ∑ k ∈ Finset.range (n + 1), Ring.multichoose α k * Ring.multichoose β (n - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fracKernel_eq_multichoose hα, fracKernel_eq_multichoose hβ]
  rw [hsum, sum_multichoose_mul_multichoose, fracKernel_eq_multichoose (add_pos hα hβ)]

/-- Complementary kernel identity: for $0 < \alpha < 1$ and every $n \in \mathbb{N}$,
$\sum_{k=0}^n K_\alpha(k)\,K_{1 - \alpha}(n - k) = 1$. -/
theorem sum_fracKernel_mul_compl {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), fracKernel α k * fracKernel (1 - α) (n - k) = 1 := by
  rw [sum_fracKernel_mul_fracKernel h0 (sub_pos.mpr h1), add_sub_cancel, fracKernel_one]

/-- Commuted complementary kernel identity: for $0 < \alpha < 1$ and every $n \in \mathbb{N}$,
$\sum_{s=0}^n K_{1 - \alpha}(n - s)\,K_\alpha(s) = 1$. -/
theorem sum_compl_mul_fracKernel {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), fracKernel (1 - α) (n - s) * fracKernel α s = 1 := by
  calc
    ∑ s ∈ Finset.range (n + 1), fracKernel (1 - α) (n - s) * fracKernel α s =
        ∑ s ∈ Finset.range (n + 1), fracKernel α s * fracKernel (1 - α) (n - s) :=
      Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    _ = 1 := sum_fracKernel_mul_compl h0 h1 n

end Convolution

/-! ### Equivalence of Caputo Difference Equations and Volterra Summations -/

section Equivalence

private lemma sum_Icc_one_eq_sum_range_pred (g : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Icc 1 t, g j = ∑ j ∈ Finset.range t, g (j + 1) := by
  cases t with
  | zero => simp
  | succ t =>
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      congr 1
      omega

private lemma sum_range_triangle_swap (n : ℕ) (h : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (j + 1), h j s =
      ∑ s ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc s n, h j s := by
  have h1 :
      (∑ j ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (j + 1), h j s) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.2 ≤ p.1),
          h p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have h2 :
      (∑ s ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc s n, h j s) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.2 ≤ p.1),
          h p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]
    omega
  exact h1.trans h2.symm

private lemma sum_Icc_shift (s n : ℕ) (h : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc s n, h (j - s) = ∑ k ∈ Finset.range (n + 1 - s), h k := by
  by_cases hsn : s ≤ n
  · refine Finset.sum_bij (fun j _ ↦ j - s) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ e
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨s + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      rfl
  · have h1 : Finset.Icc s n = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : n + 1 - s = 0 := by omega
    simp [h1, h2]

/-- General Caputo-to-Volterra equivalence for $0 < \alpha \le 1$ with arbitrary right-hand side
$g : \mathbb{N} \to \mathbb{R}$:
$(\forall n,\ \Delta^\alpha x(1 - \alpha + n) = g(n))$ if and only if
$(\forall t,\ x(t) = x(0) + \sum_{j=1}^t K_\alpha(t - j)\,g(j - 1))$. -/
theorem caputoDiff_eq_iff_volterra_forcing {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (x g : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = g n) ↔
      (∀ t : ℕ, x t = x 0 + ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * g (j - 1)) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · have hsum_one (k : ℕ) :
        ∑ j ∈ Finset.Icc 1 k, fracKernel 1 (k - j) * g (j - 1) = ∑ j ∈ Finset.range k, g j := by
      rw [sum_Icc_one_eq_sum_range_pred]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fracKernel_one, one_mul, Nat.add_sub_cancel]
    simp_rw [hsum_one]
    constructor
    · intro h t
      induction t with
      | zero => simp
      | succ t ih =>
        have ht := h t
        rw [caputoDiff_one] at ht
        rw [Finset.sum_range_succ, ← add_assoc, ← ih]
        linarith
    · intro h n
      rw [caputoDiff_one, h (n + 1), h n, Finset.sum_range_succ]
      ring
  · constructor
    · intro h t
      cases t with
      | zero => simp
      | succ t =>
        have hconv :
            ∑ j ∈ Finset.Icc 1 (t + 1), fracKernel α (t + 1 - j) * g (j - 1) =
              ∑ j ∈ Finset.range (t + 1),
                ∑ s ∈ Finset.range (j + 1),
                  fracKernel α (t - j) * (fracKernel (1 - α) (j - s) * (x (s + 1) - x s)) := by
          rw [sum_Icc_one_eq_sum_range_pred]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel, ← h j,
            caputoDiff_of_Ioo h0 hlt, discreteFracSum_def, Finset.mul_sum]
          rfl
        rw [hconv, sum_range_triangle_swap]
        have hinner :
            ∑ s ∈ Finset.range (t + 1),
              ∑ j ∈ Finset.Icc s t,
                fracKernel α (t - j) * (fracKernel (1 - α) (j - s) * (x (s + 1) - x s)) =
              ∑ s ∈ Finset.range (t + 1), (x (s + 1) - x s) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hfact :
              ∑ j ∈ Finset.Icc s t,
                fracKernel α (t - j) * (fracKernel (1 - α) (j - s) * (x (s + 1) - x s)) =
                (∑ j ∈ Finset.Icc s t, fracKernel α (t - j) * fracKernel (1 - α) (j - s)) *
                  (x (s + 1) - x s) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hfact]
          have hcon :
              ∑ j ∈ Finset.Icc s t, fracKernel α (t - j) * fracKernel (1 - α) (j - s) =
                ∑ j ∈ Finset.Icc s t,
                  fracKernel α (t - s - (j - s)) * fracKernel (1 - α) (j - s) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjs : s ≤ j := (Finset.mem_Icc.mp hj).1
            have hjt : j ≤ t := (Finset.mem_Icc.mp hj).2
            congr 2
            omega
          have hker :
              ∑ k ∈ Finset.range (t - s + 1), fracKernel α (t - s - k) * fracKernel (1 - α) k =
                1 := by
            rw [← Finset.sum_range_reflect
              (fun k ↦ fracKernel α (t - s - k) * fracKernel (1 - α) k) (t - s + 1)]
            have hcon2 :
                ∑ k ∈ Finset.range (t - s + 1),
                  fracKernel α (t - s - (t - s + 1 - 1 - k)) *
                    fracKernel (1 - α) (t - s + 1 - 1 - k) =
                  ∑ k ∈ Finset.range (t - s + 1),
                    fracKernel α k * fracKernel (1 - α) (t - s - k) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk_le : k ≤ t - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hk1 : t - s - (t - s + 1 - 1 - k) = k := by omega
              have hk2 : t - s + 1 - 1 - k = t - s - k := by omega
              rw [hk1, hk2]
            rw [hcon2, sum_fracKernel_mul_compl h0 hlt]
          rw [hcon, sum_Icc_shift s t (fun k ↦ fracKernel α (t - s - k) * fracKernel (1 - α) k),
            show t + 1 - s = t - s + 1 by omega, hker, one_mul]
        rw [hinner, Finset.sum_range_sub (fun i ↦ x i) (t + 1)]
        ring
    · intro h n
      rw [caputoDiff_of_Ioo h0 hlt, discreteFracSum_def]
      have hdiff (s : ℕ) :
          fwdDiff 1 x s = (x (s + 1) - x 0) - (x s - x 0) := by
        simp [fwdDiff]
      have hsplit :
          ∑ s ∈ Finset.range (n + 1), fracKernel (1 - α) (n - s) * fwdDiff 1 x s =
            (∑ s ∈ Finset.range (n + 1),
                ∑ j ∈ Finset.Icc 1 (s + 1),
                  fracKernel (1 - α) (n - s) * (fracKernel α (s + 1 - j) * g (j - 1))) -
              (∑ s ∈ Finset.range (n + 1),
                ∑ j ∈ Finset.Icc 1 s,
                  fracKernel (1 - α) (n - s) * (fracKernel α (s - j) * g (j - 1))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hdiff, h (s + 1), h s]
        simp only [add_sub_cancel_left, ← Finset.mul_sum]
        ring
      rw [hsplit]
      have hsum1 :
          ∑ s ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.Icc 1 (s + 1),
              fracKernel (1 - α) (n - s) * (fracKernel α (s + 1 - j) * g (j - 1)) =
            ∑ j ∈ Finset.range (n + 1), g j := by
        have hre :
            ∑ s ∈ Finset.range (n + 1),
              ∑ j ∈ Finset.Icc 1 (s + 1),
                fracKernel (1 - α) (n - s) * (fracKernel α (s + 1 - j) * g (j - 1)) =
              ∑ s ∈ Finset.range (n + 1),
                ∑ j ∈ Finset.range (s + 1),
                  fracKernel (1 - α) (n - s) * (fracKernel α (s - j) * g j) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [sum_Icc_one_eq_sum_range_pred]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [hre, sum_range_triangle_swap]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hfact :
            ∑ s ∈ Finset.Icc j n,
              fracKernel (1 - α) (n - s) * (fracKernel α (s - j) * g j) =
              (∑ s ∈ Finset.Icc j n, fracKernel (1 - α) (n - s) * fracKernel α (s - j)) * g j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        have hcon :
            ∑ s ∈ Finset.Icc j n, fracKernel (1 - α) (n - s) * fracKernel α (s - j) =
              ∑ s ∈ Finset.Icc j n,
                fracKernel (1 - α) (n - j - (s - j)) * fracKernel α (s - j) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hjs := (Finset.mem_Icc.mp hs).1
          have hsn := (Finset.mem_Icc.mp hs).2
          congr 2
          omega
        rw [hfact, hcon,
          sum_Icc_shift j n (fun k ↦ fracKernel (1 - α) (n - j - k) * fracKernel α k),
          show n + 1 - j = n - j + 1 by omega, sum_compl_mul_fracKernel h0 hlt, one_mul]
      have hsum2 :
          ∑ s ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.Icc 1 s,
              fracKernel (1 - α) (n - s) * (fracKernel α (s - j) * g (j - 1)) =
            ∑ j ∈ Finset.range n, g j := by
        have hre :
            ∑ s ∈ Finset.range (n + 1),
              ∑ j ∈ Finset.Icc 1 s,
                fracKernel (1 - α) (n - s) * (fracKernel α (s - j) * g (j - 1)) =
              ∑ s ∈ Finset.range (n + 1),
                ∑ j ∈ Finset.range s,
                  fracKernel (1 - α) (n - s) * (fracKernel α (s - 1 - j) * g j) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [sum_Icc_one_eq_sum_range_pred]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show s - (j + 1) = s - 1 - j by omega, Nat.add_sub_cancel]
        rw [hre]
        cases n with
        | zero => simp
        | succ m =>
          have hzero :
              ∑ s ∈ Finset.range (m + 2),
                ∑ j ∈ Finset.range s,
                  fracKernel (1 - α) (m + 1 - s) * (fracKernel α (s - 1 - j) * g j) =
                ∑ s ∈ Finset.range (m + 1),
                  ∑ j ∈ Finset.range (s + 1),
                    fracKernel (1 - α) (m - s) * (fracKernel α (s - j) * g j) := by
            rw [Finset.sum_range_succ']
            simp only [Finset.range_zero, Finset.sum_empty, add_zero]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
          rw [hzero, sum_range_triangle_swap]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hfact :
              ∑ s ∈ Finset.Icc j m,
                fracKernel (1 - α) (m - s) * (fracKernel α (s - j) * g j) =
                (∑ s ∈ Finset.Icc j m, fracKernel (1 - α) (m - s) * fracKernel α (s - j)) *
                  g j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          have hcon :
              ∑ s ∈ Finset.Icc j m, fracKernel (1 - α) (m - s) * fracKernel α (s - j) =
                ∑ s ∈ Finset.Icc j m,
                  fracKernel (1 - α) (m - j - (s - j)) * fracKernel α (s - j) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hjs := (Finset.mem_Icc.mp hs).1
            have hsm := (Finset.mem_Icc.mp hs).2
            congr 2
            omega
          rw [hfact, hcon,
            sum_Icc_shift j m (fun k ↦ fracKernel (1 - α) (m - j - k) * fracKernel α k),
            show m + 1 - j = m - j + 1 by omega, sum_compl_mul_fracKernel h0 hlt, one_mul]
      rw [hsum1, hsum2, Finset.sum_range_succ, add_sub_cancel_left]

/-- **Equivalence Theorem**: for $0 < \alpha \le 1$, a sequence
$x : \mathbb{N} \to \mathbb{R}$ solves the Caputo-like fractional difference equation
$\Delta^\alpha x(1 - \alpha + n) = f(x(n)) - x(n)$ for all $n \in \mathbb{N}$ if and only if
it satisfies the Volterra summation equation `DiscreteFractional.volterraMapSol α f x`. -/
theorem caputoDiff_eq_iff_volterraMapSol {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (f : ℝ → ℝ) (x : ℕ → ℝ) :
    (∀ n : ℕ, caputoDiff α x n = f (x n) - x n) ↔ volterraMapSol α f x :=
  caputoDiff_eq_iff_volterra_forcing h0 h1 x (fun n ↦ f (x n) - x n)

/-- Shifted-lattice formulation of the Caputo–Volterra equivalence on
$t \in \mathbb{N}_{1 - \alpha}$: for $0 < \alpha \le 1$,
$(\forall t \in \mathbb{N}_{1 - \alpha},\ \Delta^\alpha x(t) = f(x(t + \alpha - 1)) -
x(t + \alpha - 1))$ holds if and only if `DiscreteFractional.volterraMapSol α f x`. -/
theorem caputoDiffOn_eq_iff_volterraMapSol {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (f : ℝ → ℝ) (x : ℕ → ℝ) :
    (∀ t ∈ shiftedNat (1 - α),
        caputoDiffOn α x t = f (x (Nat.floor (t + α - 1))) - x (Nat.floor (t + α - 1))) ↔
      volterraMapSol α f x := by
  have hceil : (⌈α⌉₊ : ℝ) = 1 := by
    have hc : ⌈α⌉₊ = 1 :=
      (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using h0, by simpa using h1⟩
    rw [hc, Nat.cast_one]
  rw [← caputoDiff_eq_iff_volterraMapSol h0 h1]
  constructor
  · intro h n
    have hmem : (1 - α) + (n : ℝ) ∈ shiftedNat (1 - α) := ⟨n, rfl⟩
    have hn := h ((1 - α) + (n : ℝ)) hmem
    have hfl : Nat.floor ((1 - α) + (n : ℝ) + α - 1) = n := by
      have heq : (1 - α) + (n : ℝ) + α - 1 = (n : ℝ) := by ring
      rw [heq, Nat.floor_natCast]
    have hcd : caputoDiffOn α x ((1 - α) + (n : ℝ)) = caputoDiff α x n := by
      rw [caputoDiffOn_def, hceil, add_sub_cancel_left, Nat.floor_natCast]
    rwa [hcd, hfl] at hn
  · intro h t ht
    rcases (mem_shiftedNat_iff.mp ht) with ⟨n, rfl⟩
    have hfl : Nat.floor ((1 - α) + (n : ℝ) + α - 1) = n := by
      have heq : (1 - α) + (n : ℝ) + α - 1 = (n : ℝ) := by ring
      rw [heq, Nat.floor_natCast]
    have hcd : caputoDiffOn α x ((1 - α) + (n : ℝ)) = caputoDiff α x n := by
      rw [caputoDiffOn_def, hceil, add_sub_cancel_left, Nat.floor_natCast]
    rw [hcd, hfl]
    exact h n

end Equivalence

/-! ### Integer-Order Reduction and Non-Existence of Exact Periodic Orbits -/

section IntegerAndNonPeriodic

/-- At $\alpha = 1$, `DiscreteFractional.volterraMapSol 1 f x` reduces to the discrete-time
recurrence $x(t + 1) = f(x(t))$ for all $t \in \mathbb{N}$. -/
theorem volterraMapSol_one_iff (f : ℝ → ℝ) (x : ℕ → ℝ) :
    volterraMapSol 1 f x ↔ ∀ t : ℕ, x (t + 1) = f (x t) := by
  rw [← caputoDiff_eq_iff_volterraMapSol zero_lt_one le_rfl]
  refine forall_congr' fun t ↦ ?_
  rw [caputoDiff_one]
  constructor <;> intro h <;> linarith

/-- At $\alpha = 1$, `DiscreteFractional.volterraMapOrbit 1 f x₀ t` equals the $t$-fold iterate
$f^{[t]}(x_0)$. -/
theorem volterraMapOrbit_one_eq_iterate (f : ℝ → ℝ) (x₀ : ℝ) (t : ℕ) :
    volterraMapOrbit 1 f x₀ t = f^[t] x₀ := by
  have hsol : ∀ n : ℕ, volterraMapOrbit 1 f x₀ (n + 1) = f (volterraMapOrbit 1 f x₀ n) :=
    (volterraMapSol_one_iff f _).mp (volterraMapSol_volterraMapOrbit 1 f x₀)
  induction t with
  | zero => simp
  | succ t ih => rw [hsol t, ih, Function.iterate_succ_apply']

private lemma hasSum_periodic_geometric (x : ℕ → ℝ) {T : ℕ} (hT : 0 < T)
    (hper : ∀ t : ℕ, x (t + T) = x t) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun t : ℕ ↦ x t * z ^ t) ((∑ r ∈ Finset.range T, x r * z ^ r) / (1 - z ^ T)) := by
  have hper_mul : ∀ q r : ℕ, x (q * T + r) = x r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, add_assoc, add_comm T r, ← add_assoc, hper, ih]
  let M : ℝ := ∑ r ∈ Finset.range T, |x r|
  have hM : ∀ t : ℕ, |x t| ≤ M := by
    intro t
    have ht : t % T ∈ Finset.range T := Finset.mem_range.mpr (Nat.mod_lt t hT)
    have hmod : x t = x (t % T) := by
      have hdiv := hper_mul (t / T) (t % T)
      rwa [mul_comm, Nat.div_add_mod] at hdiv
    rw [hmod]
    exact Finset.single_le_sum (fun r _ ↦ abs_nonneg (x r)) ht
  have hsumm : Summable (fun t : ℕ ↦ x t * z ^ t) := by
    refine Summable.of_norm_bounded (g := fun t : ℕ ↦ M * z ^ t)
      ((summable_geometric_of_lt_one hz0 hz1).mul_left M) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz0 t)]
    exact mul_le_mul_of_nonneg_right (hM t) (pow_nonneg hz0 t)
  have hshift := hsumm.sum_add_tsum_nat_add T
  have htail : (∑' t : ℕ, x (t + T) * z ^ (t + T)) = z ^ T * ∑' t : ℕ, x t * z ^ t := by
    rw [← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    rw [hper t, pow_add]
    ring
  rw [htail] at hshift
  have h1zT : 1 - z ^ T ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hz0 hz1 hT.ne').ne'
  have hsum_eq :
      (∑' t : ℕ, x t * z ^ t) = (∑ r ∈ Finset.range T, x r * z ^ r) / (1 - z ^ T) := by
    rw [eq_div_iff h1zT]
    linarith
  rw [← hsum_eq]
  exact hsumm.hasSum

private lemma pow_one_sub_mul_eq_zero_of_eq_on_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {R Q : ℝ[X]} (hRQ : ∀ z ∈ Set.Ioo (0 : ℝ) 1, (1 - z) ^ α * R.eval z = Q.eval z) :
    R = 0 := by
  by_contra hR
  have hQ : Q ≠ 0 := by
    intro hQz
    have hroots : ∀ z ∈ Set.Ioo (0 : ℝ) 1, R.eval z = 0 := by
      intro z hz
      have hpos : 0 < (1 - z) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hz.2) α
      have hmul := hRQ z hz
      rw [hQz, Polynomial.eval_zero, mul_eq_zero] at hmul
      exact hmul.resolve_left hpos.ne'
    have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    exact hR (Polynomial.eq_zero_of_infinite_isRoot R (hinf.mono hroots))
  let k : ℕ := R.rootMultiplicity 1
  let m : ℕ := Q.rootMultiplicity 1
  obtain ⟨R₁, hR₁_eq, hR₁_ndvd⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR 1
  obtain ⟨Q₁, hQ₁_eq, hQ₁_ndvd⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ 1
  have hR₁_ne : R₁.eval 1 ≠ 0 := fun hev ↦ hR₁_ndvd (Polynomial.dvd_iff_isRoot.mpr hev)
  have hQ₁_ne : Q₁.eval 1 ≠ 0 := fun hev ↦ hQ₁_ndvd (Polynomial.dvd_iff_isRoot.mpr hev)
  have heval_eq : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      (1 - z) ^ (α + (k : ℝ)) * ((-1 : ℝ) ^ k * R₁.eval z) =
        (1 - z) ^ (m : ℝ) * ((-1 : ℝ) ^ m * Q₁.eval z) := by
    intro z hz
    have hRe : R.eval z = (-(1 - z)) ^ k * R₁.eval z := by
      rw [hR₁_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      congr 2
      ring
    have hQe : Q.eval z = (-(1 - z)) ^ m * Q₁.eval z := by
      rw [hQ₁_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      congr 2
      ring
    have hpowk : (-(1 - z)) ^ k = (-1 : ℝ) ^ k * (1 - z) ^ k := by
      rw [show -(1 - z) = (-1 : ℝ) * (1 - z) by ring, mul_pow]
    have hpowm : (-(1 - z)) ^ m = (-1 : ℝ) ^ m * (1 - z) ^ m := by
      rw [show -(1 - z) = (-1 : ℝ) * (1 - z) by ring, mul_pow]
    have hmk := hRQ z hz
    rw [hRe, hQe, hpowk, hpowm] at hmk
    rw [Real.rpow_add (sub_pos.mpr hz.2), Real.rpow_natCast]
    calc
      (1 - z) ^ α * (1 - z) ^ k * ((-1) ^ k * R₁.eval z) =
          (1 - z) ^ α * ((-1) ^ k * (1 - z) ^ k * R₁.eval z) := by ring
      _ = (-1) ^ m * (1 - z) ^ m * Q₁.eval z := hmk
      _ = (1 - z) ^ (m : ℝ) * ((-1) ^ m * Q₁.eval z) := by
          rw [Real.rpow_natCast]; ring
  have hne_exp : α + (k : ℝ) ≠ (m : ℝ) := by
    intro h
    rcases le_or_gt m k with hle | hgt
    · have : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle
      linarith
    · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
      linarith
  have htend_base : Tendsto (fun z : ℝ ↦ 1 - z) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ 1 - z) 1 :=
      (continuous_const.sub continuous_id).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hne_exp with hlt | hgt
  · have hpos_exp : 0 < (m : ℝ) - (α + (k : ℝ)) := sub_pos.mpr hlt
    have heq_left : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        (-1 : ℝ) ^ k * R₁.eval z =
          (1 - z) ^ ((m : ℝ) - (α + (k : ℝ))) * ((-1 : ℝ) ^ m * Q₁.eval z) := by
      intro z hz
      have hpos : 0 < 1 - z := sub_pos.mpr hz.2
      have hdiv := heval_eq z hz
      have hpow_ne : (1 - z) ^ (α + (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      have hsub := Real.rpow_sub hpos (m : ℝ) (α + (k : ℝ))
      calc
        (-1 : ℝ) ^ k * R₁.eval z =
            ((1 - z) ^ (α + (k : ℝ)))⁻¹ * ((1 - z) ^ (α + (k : ℝ)) * ((-1) ^ k * R₁.eval z)) := by
              field_simp [hpow_ne]
        _ = ((1 - z) ^ (α + (k : ℝ)))⁻¹ * ((1 - z) ^ (m : ℝ) * ((-1) ^ m * Q₁.eval z)) := by
              rw [hdiv]
        _ = (1 - z) ^ ((m : ℝ) - (α + (k : ℝ))) * ((-1) ^ m * Q₁.eval z) := by
              rw [hsub]; ring
    have hIoo_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    have hlimL : Tendsto (fun z : ℝ ↦ (-1 : ℝ) ^ k * R₁.eval z) (𝓝[<] 1)
        (𝓝 ((-1 : ℝ) ^ k * R₁.eval 1)) :=
      (continuous_const.mul R₁.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun z : ℝ ↦ (1 - z) ^ ((m : ℝ) - (α + (k : ℝ))) *
        ((-1 : ℝ) ^ m * Q₁.eval z)) (𝓝[<] 1) (𝓝 (0 * ((-1 : ℝ) ^ m * Q₁.eval 1))) := by
      refine Tendsto.mul ?_ ?_
      · have hrpow : Tendsto (fun z : ℝ ↦ (1 - z) ^ ((m : ℝ) - (α + (k : ℝ)))) (𝓝[<] 1)
            (𝓝 ((0 : ℝ) ^ ((m : ℝ) - (α + (k : ℝ))))) :=
          (Real.continuousAt_rpow_const 0 _ (Or.inr hpos_exp.le)).tendsto.comp htend_base
        simpa [Real.zero_rpow hpos_exp.ne'] using hrpow
      · exact (continuous_const.mul Q₁.continuous).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    have hzero : (-1 : ℝ) ^ k * R₁.eval 1 = 0 := by
      have hlimL' := hlimL.congr' (Filter.eventuallyEq_of_mem hIoo_nhds fun z hz ↦ heq_left z hz)
      have := tendsto_nhds_unique hlimL' hlimR
      simpa using this
    rw [mul_eq_zero] at hzero
    exact hR₁_ne (hzero.resolve_left (pow_ne_zero k (by norm_num)))
  · have hpos_exp : 0 < α + (k : ℝ) - (m : ℝ) := sub_pos.mpr hgt
    have heq_right : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        (1 - z) ^ (α + (k : ℝ) - (m : ℝ)) * ((-1 : ℝ) ^ k * R₁.eval z) =
          (-1 : ℝ) ^ m * Q₁.eval z := by
      intro z hz
      have hpos : 0 < 1 - z := sub_pos.mpr hz.2
      have hdiv := heval_eq z hz
      have hpow_ne : (1 - z) ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      have hsub := Real.rpow_sub hpos (α + (k : ℝ)) (m : ℝ)
      calc
        (1 - z) ^ (α + (k : ℝ) - (m : ℝ)) * ((-1) ^ k * R₁.eval z) =
            ((1 - z) ^ (m : ℝ))⁻¹ * ((1 - z) ^ (α + (k : ℝ)) * ((-1) ^ k * R₁.eval z)) := by
              rw [hsub]; ring
        _ = ((1 - z) ^ (m : ℝ))⁻¹ * ((1 - z) ^ (m : ℝ) * ((-1) ^ m * Q₁.eval z)) := by
              rw [hdiv]
        _ = (-1 : ℝ) ^ m * Q₁.eval z := by
              field_simp [hpow_ne]
    have hIoo_nhds : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    have hlimL : Tendsto (fun z : ℝ ↦ (1 - z) ^ (α + (k : ℝ) - (m : ℝ)) *
        ((-1 : ℝ) ^ k * R₁.eval z)) (𝓝[<] 1) (𝓝 (0 * ((-1 : ℝ) ^ k * R₁.eval 1))) := by
      refine Tendsto.mul ?_ ?_
      · have hrpow : Tendsto (fun z : ℝ ↦ (1 - z) ^ (α + (k : ℝ) - (m : ℝ))) (𝓝[<] 1)
            (𝓝 ((0 : ℝ) ^ (α + (k : ℝ) - (m : ℝ)))) :=
          (Real.continuousAt_rpow_const 0 _ (Or.inr hpos_exp.le)).tendsto.comp htend_base
        simpa [Real.zero_rpow hpos_exp.ne'] using hrpow
      · exact (continuous_const.mul R₁.continuous).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    have hlimR : Tendsto (fun z : ℝ ↦ (-1 : ℝ) ^ m * Q₁.eval z) (𝓝[<] 1)
        (𝓝 ((-1 : ℝ) ^ m * Q₁.eval 1)) :=
      (continuous_const.mul Q₁.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : (-1 : ℝ) ^ m * Q₁.eval 1 = 0 := by
      have hlimL' := hlimL.congr' (Filter.eventuallyEq_of_mem hIoo_nhds fun z hz ↦ heq_right z hz)
      have := tendsto_nhds_unique hlimL' hlimR
      simpa using this
    rw [mul_eq_zero] at hzero
    exact hQ₁_ne (hzero.resolve_left (pow_ne_zero m (by norm_num)))

/-- **Non-existence of non-constant exact periodic orbits** for fractional order $0 < \alpha < 1$:
any exact $T$-periodic solution ($T \ge 1$) of the fractional Volterra equation is constant and
hence an equilibrium of $f$. -/
theorem eq_const_of_periodic_volterraMapSol {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {f : ℝ → ℝ} {x : ℕ → ℝ} {T : ℕ} (hT : 0 < T) (hsol : volterraMapSol α f x)
    (hper : ∀ t : ℕ, x (t + T) = x t) :
    (∀ t : ℕ, x t = x 0) ∧ IsEquilibrium f (x 0) := by
  let g : ℕ → ℝ := fun n ↦ f (x n) - x n
  have hgper : ∀ n : ℕ, g (n + T) = g n := fun n ↦ by simp [g, hper n]
  let P : ℝ[X] := ∑ r ∈ Finset.range T, Polynomial.C (x r) * Polynomial.X ^ r
  let Q : ℝ[X] := ∑ r ∈ Finset.range T, Polynomial.C (g r) * Polynomial.X ^ r
  let R : ℝ[X] := P - ∑ r ∈ Finset.range T, Polynomial.C (x 0) * Polynomial.X ^ r
  have hRQ : ∀ z ∈ Set.Ioo (0 : ℝ) 1, (1 - z) ^ α * R.eval z = (Polynomial.X * Q).eval z := by
    intro z hz
    have hzx := hasSum_periodic_geometric x hT hper hz.1.le hz.2
    have hzg := hasSum_periodic_geometric g hT hgper hz.1.le hz.2
    have hzc : HasSum (fun n : ℕ ↦ fracKernel α n * z ^ n) (1 / (1 - z) ^ α) := by
      have hbin := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := α)
        (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩)
      refine hbin.congr_fun fun n ↦ ?_
      rw [fracKernel_eq_multichoose h0]
    have hconst := (hasSum_geometric_of_lt_one hz.1.le hz.2).mul_left (x 0)
    have hx_sub :
        HasSum (fun t : ℕ ↦ (x t - x 0) * z ^ t)
          ((∑ r ∈ Finset.range T, x r * z ^ r) / (1 - z ^ T) - x 0 * (1 - z)⁻¹) :=
      (hzx.sub hconst).congr_fun fun t ↦ by ring
    have hsumm_c_norm : Summable (fun n : ℕ ↦ ‖fracKernel α n * z ^ n‖) := by
      refine hzc.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (fracKernel_nonneg h0 n) (pow_nonneg hz.1.le n))]
    have hsumm_g_norm : Summable (fun n : ℕ ↦ ‖g n * z ^ n‖) := by
      have hg_per_mul : ∀ q r : ℕ, g (q * T + r) = g r := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, add_assoc, add_comm T r, ← add_assoc, hgper, ih]
      let Mg : ℝ := ∑ r ∈ Finset.range T, |g r|
      have hMg : ∀ t : ℕ, |g t| ≤ Mg := fun t ↦ by
        have ht : t % T ∈ Finset.range T := Finset.mem_range.mpr (Nat.mod_lt t hT)
        have hmod : g t = g (t % T) := by
          have hdiv := hg_per_mul (t / T) (t % T)
          rwa [mul_comm, Nat.div_add_mod] at hdiv
        rw [hmod]
        exact Finset.single_le_sum (fun r _ ↦ abs_nonneg (g r)) ht
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        ((summable_geometric_of_lt_one hz.1.le hz.2).mul_left Mg)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1.le t)]
      exact mul_le_mul_of_nonneg_right (hMg t) (pow_nonneg hz.1.le t)
    have hmul_sum :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumm_c_norm hsumm_g_norm
    have hshift_x :
        (∑' t : ℕ, (x t - x 0) * z ^ t) =
          ∑' t : ℕ, (x (t + 1) - x 0) * z ^ (t + 1) := by
      rw [hx_sub.summable.tsum_eq_zero_add]
      simp
    have hconv_eq :
        (fun t : ℕ ↦ (x (t + 1) - x 0) * z ^ (t + 1)) =
          fun t : ℕ ↦ z * ∑ ab ∈ Finset.antidiagonal t,
            (fracKernel α ab.1 * z ^ ab.1) * (g ab.2 * z ^ ab.2) := by
      ext t
      rw [hsol (t + 1), add_sub_cancel_left, sum_Icc_one_eq_sum_range_pred,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsum_eq :
          (∑ j ∈ Finset.range (t + 1), fracKernel α (t + 1 - (j + 1)) * g (j + 1 - 1)) =
            ∑ k ∈ Finset.range (t + 1), fracKernel α k * g (t - k) := by
        rw [← Finset.sum_range_reflect (fun k ↦ fracKernel α k * g (t - k)) (t + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj1 : t + 1 - (j + 1) = t - j := by omega
        have hj2 : j + 1 - 1 = j := by omega
        have hj3 : t + 1 - 1 - j = t - j := by omega
        have hj4 : t - (t - j) = j := by omega
        rw [hj1, hj2, hj3, hj4]
      rw [hsum_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : z ^ (t + 1) = z ^ k * z ^ (t - k) * z := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      rw [hpow]
      ring
    have htsum_eq :
        (∑' t : ℕ, (x t - x 0) * z ^ t) =
          z * ((∑' n : ℕ, fracKernel α n * z ^ n) * ∑' n : ℕ, g n * z ^ n) := by
      rw [hshift_x, hconv_eq, tsum_mul_left, hmul_sum]
    rw [hx_sub.tsum_eq, hzc.tsum_eq, hzg.tsum_eq] at htsum_eq
    have heval_sum (u : ℕ → ℝ) :
        (∑ r ∈ Finset.range T, Polynomial.C (u r) * Polynomial.X ^ r).eval z =
          ∑ r ∈ Finset.range T, u r * z ^ r := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp
    have hQ_eval : Q.eval z = ∑ r ∈ Finset.range T, g r * z ^ r := heval_sum g
    have hsum_geom : (∑ r ∈ Finset.range T, z ^ r) * (1 - z) = 1 - z ^ T :=
      geom_sum_mul_neg z T
    have hR_eval : R.eval z =
        (∑ r ∈ Finset.range T, x r * z ^ r) - x 0 * ∑ r ∈ Finset.range T, z ^ r := by
      rw [show R = P - ∑ r ∈ Finset.range T, Polynomial.C (x 0) * Polynomial.X ^ r from rfl,
        Polynomial.eval_sub, heval_sum x, heval_sum (fun _ ↦ x 0), ← Finset.mul_sum]
    have h1zT : 1 - z ^ T ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hz.1.le hz.2 hT.ne').ne'
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
    have hR_div : R.eval z =
        (∑ r ∈ Finset.range T, x r * z ^ r) - x 0 * ((1 - z ^ T) / (1 - z)) := by
      rw [hR_eval, ← hsum_geom]
      field_simp [h1z]
    have hrhs_geom :
        (∑ r ∈ Finset.range T, x r * z ^ r) / (1 - z ^ T) - x 0 * (1 - z)⁻¹ =
          R.eval z / (1 - z ^ T) := by
      rw [hR_div]
      field_simp [h1zT, h1z]
    rw [hrhs_geom] at htsum_eq
    have hpow_ne : (1 - z) ^ α ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hz.2) α).ne'
    have hX_Q : (Polynomial.X * Q).eval z = z * ∑ r ∈ Finset.range T, g r * z ^ r := by
      rw [Polynomial.eval_mul, Polynomial.eval_X, hQ_eval]
    rw [hX_Q]
    calc
      (1 - z) ^ α * R.eval z = (1 - z ^ T) * ((1 - z) ^ α * (R.eval z / (1 - z ^ T))) := by
        field_simp [h1zT]
      _ = (1 - z ^ T) * ((1 - z) ^ α * (z * (1 / (1 - z) ^ α *
          ((∑ r ∈ Finset.range T, g r * z ^ r) / (1 - z ^ T))))) := by
        rw [htsum_eq]
      _ = z * ∑ r ∈ Finset.range T, g r * z ^ r := by
        field_simp [h1zT, hpow_ne]
  have hR_zero : R = 0 := pow_one_sub_mul_eq_zero_of_eq_on_Ioo h0 h1 hRQ
  have hsmall : ∀ r < T, x r = x 0 := by
    intro r hr
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff r) hR_zero
    simp only [R, P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero, Finset.sum_ite_eq,
      Finset.mem_range.mpr hr, ↓reduceIte, sub_eq_zero] at hcoeff
    exact hcoeff
  have hconst : ∀ t : ℕ, x t = x 0 := by
    intro t
    have hper_mul : ∀ q r : ℕ, x (q * T + r) = x r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, add_assoc, add_comm T r, ← add_assoc, hper, ih]
    have hmod : x t = x (t % T) := by
      have hdiv := hper_mul (t / T) (t % T)
      rwa [mul_comm, Nat.div_add_mod] at hdiv
    rw [hmod]
    exact hsmall (t % T) (Nat.mod_lt t hT)
  refine ⟨hconst, (isEquilibrium_iff_volterraMapSol_const h0 f (x 0)).mpr ?_⟩
  refine fun t ↦ ?_
  have ht := hsol t
  simp_rw [hconst] at ht
  exact ht

end IntegerAndNonPeriodic

end DiscreteFractional
