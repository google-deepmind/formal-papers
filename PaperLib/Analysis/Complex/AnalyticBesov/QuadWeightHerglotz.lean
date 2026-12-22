/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.BlochCarleson.DyadicHerglotz
public import PaperLib.Analysis.Complex.BlochCarleson.KahaneMartingale
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Four-Adic Kahane Weights and Herglotz–Riesz Functions

Constructs the 4-adic multiplicative Kahane weights $w_n(\theta)$ (`Complex.quadWeightNode`) and
their limiting analytic Herglotz–Riesz function $H_\delta(z)$ (`Complex.weightHerglotz`) on the
open unit disc $B(0, 1)$, together with:

1. Dyadic martingale conservation (`Complex.isDyadicMartingale_quadWeightNode`), mass conservation
   (`Complex.sum_quadWeightNode`), logarithmic formula (`Complex.log_quadWeightNode`), and
   square-root exponential decay (`Complex.sum_sqrt_quadWeightNode`,
   `Complex.sqrt_sum_ratio_lt_one`).
2. Holomorphy (`Complex.differentiableOn_weightHerglotz`), normalization
   (`Complex.weightHerglotz_zero`), strict positivity of the real part
   (`Complex.weightHerglotz_re_pos`), and radial blowup along $r_n = 1 - 4^{-n}$
   (`Complex.weightHerglotz_one_sub_four_inv_re_ge`).

## Main declarations

* `Complex.quadWeightNode`: 4-adic multiplicative weight node on the dyadic tree.
* `Complex.weightHerglotz`: limiting Herglotz–Riesz integral of the 4-adic Kahane weights.
* `Complex.weightHerglotz_re_pos`: strict positivity of $\mathrm{Re}\, H_\delta$ on $B(0, 1)$.
* `Complex.weightHerglotz_one_sub_four_inv_re_ge`: $(1+\delta)^n / 64 \le \mathrm{Re}\,
  H_\delta(1 - 4^{-n})$.

## References

* Anton Baranov, Michael Hartz, Ilgiz Kayumov, Rachid Zarouf, *Analytic capacities in Besov
  spaces*, arXiv:2401.00235 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Finset MeasureTheory Metric Set Topology
open scoped Real

section QuadWeights

/-- Four-adic multiplicative Kahane weight at dyadic generation $n$ and node index $k$. -/
def quadWeightNode (δ : ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (n / 2),
    (1 + δ * kahaneSign ((if n % 2 = 0 then k else k / 2) / 4 ^ j))

/-- Value of `quadWeightNode` at generation $0$. -/
lemma quadWeightNode_zero (δ : ℝ) (k : ℕ) : quadWeightNode δ 0 k = 1 := by
  simp [quadWeightNode]

/-- Value of `quadWeightNode` at an odd dyadic generation $2m + 1$. -/
lemma quadWeightNode_odd (δ : ℝ) (m k : ℕ) :
    quadWeightNode δ (2 * m + 1) k = quadWeightNode δ (2 * m) (k / 2) := by
  simp [quadWeightNode, show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega,
    show (2 * m + 1) % 2 = 1 by omega, show (2 * m) % 2 = 0 by omega]

/-- Recurrence for `quadWeightNode` from even generation $2m$ to $2m + 2$. -/
lemma quadWeightNode_even_succ (δ : ℝ) (m k : ℕ) :
    quadWeightNode δ (2 * m + 2) k =
      quadWeightNode δ (2 * m) (k / 4) * (1 + δ * kahaneSign k) := by
  simp only [quadWeightNode, show (2 * m + 2) / 2 = m + 1 by omega, show (2 * m) / 2 = m by omega,
    show (2 * m + 2) % 2 = 0 by omega, show (2 * m) % 2 = 0 by omega, ↓reduceIte,
    Finset.prod_range_succ', pow_zero, Nat.div_one]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.div_div_eq_div_mul, ← pow_succ']

/-- Product representation of `quadWeightNode` at even generation $2n$. -/
lemma quadWeightNode_two_mul (δ : ℝ) (n k : ℕ) :
    quadWeightNode δ (2 * n) k = ∏ j ∈ Finset.range n, (1 + δ * kahaneSign (k / 4 ^ j)) := by
  simp [quadWeightNode, show (2 * n) / 2 = n by omega, show (2 * n) % 2 = 0 by omega]

/-- Value of `quadWeightNode` at node $0$ at even generation $2n$. -/
lemma quadWeightNode_two_mul_zero (δ : ℝ) (n : ℕ) :
    quadWeightNode δ (2 * n) 0 = (1 + δ) ^ n := by
  rw [quadWeightNode_two_mul]
  have h1 : ∀ j ∈ Finset.range n, 1 + δ * kahaneSign (0 / 4 ^ j) = 1 + δ := fun j _ ↦ by
    simp [kahaneSign_def]
  rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range]

/-- Pointwise upper bound `quadWeightNode δ (2 * n) k ≤ (1 + δ) ^ n` for $0 \le \delta < 1$. -/
lemma quadWeightNode_two_mul_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n k : ℕ) :
    quadWeightNode δ (2 * n) k ≤ (1 + δ) ^ n := by
  rw [quadWeightNode_two_mul]
  have hterm : ∀ j ∈ Finset.range n, 1 + δ * kahaneSign (k / 4 ^ j) ≤ 1 + δ := fun j _ ↦ by
    rw [kahaneSign_def]; split_ifs <;> linarith
  have hnn : ∀ j ∈ Finset.range n, 0 ≤ 1 + δ * kahaneSign (k / 4 ^ j) := fun j _ ↦ by
    rw [kahaneSign_def]; split_ifs <;> linarith
  exact (Finset.prod_le_prod₀ hnn hterm).trans_eq (by rw [Finset.prod_const, Finset.card_range])

/-- Strict positivity of `quadWeightNode δ n k` for $0 \le \delta < 1$. -/
lemma quadWeightNode_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n k : ℕ) :
    0 < quadWeightNode δ n k := by
  refine Finset.prod_pos fun j _ ↦ ?_
  rw [kahaneSign_def]
  split_ifs <;> linarith

/-- The 4-adic weight sequence `quadWeightNode δ` is a dyadic martingale. -/
theorem isDyadicMartingale_quadWeightNode (δ : ℝ) :
    IsDyadicMartingale (quadWeightNode δ) := by
  intro n k _
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [smul_eq_mul, quadWeightNode_odd, show (2 * k) / 2 = k by omega,
      show (2 * k + 1) / 2 = k by omega]
    ring
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    simp only [smul_eq_mul, quadWeightNode_odd, quadWeightNode_even_succ,
      show (2 * k) / 4 = k / 2 by omega, show (2 * k + 1) / 4 = k / 2 by omega]
    have hsign : kahaneSign (2 * k) + kahaneSign (2 * k + 1) = 0 := by
      rw [kahaneSign_def, kahaneSign_def]
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
      · simp [show (2 * k) % 4 = 0 by omega, show (2 * k + 1) % 4 = 1 by omega]
      · simp [show (2 * k) % 4 = 2 by omega, show (2 * k + 1) % 4 = 3 by omega]
    calc quadWeightNode δ (2 * m) (k / 2)
        = (1 / 2 : ℝ) * (quadWeightNode δ (2 * m) (k / 2) *
            (2 + δ * (kahaneSign (2 * k) + kahaneSign (2 * k + 1)))) := by
          rw [hsign, mul_zero, add_zero]; ring
      _ = (1 / 2 : ℝ) * (quadWeightNode δ (2 * m) (k / 2) * (1 + δ * kahaneSign (2 * k)) +
            quadWeightNode δ (2 * m) (k / 2) * (1 + δ * kahaneSign (2 * k + 1))) := by ring

/-- Total mass conservation $\sum_{k < 4^n} w_n(k) = 4^n$. -/
theorem sum_quadWeightNode (δ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (4 ^ n), quadWeightNode δ (2 * n) k = (4 : ℝ) ^ n := by
  have havg := (isDyadicMartingale_quadWeightNode δ).eq_average_descendants 0 (2 * n) (k := 0)
    (by simp)
  simp only [zero_add, mul_zero, quadWeightNode_zero, smul_eq_mul] at havg
  have h2pow : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
  have hpow : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [hpow] at havg
  have heq := congrArg ((2 : ℝ) ^ (2 * n) * ·) havg
  have hinv : (2 : ℝ) ^ (2 * n) * (2 : ℝ)⁻¹ ^ (2 * n) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  rw [← mul_assoc, hinv, one_mul, mul_one, h2pow] at heq
  exact heq.symm

/-- Descendant sum identity for `quadWeightNode` across $m$ 4-adic generations. -/
lemma sum_descendants_quadWeightNode (δ : ℝ) (n m k : ℕ) (hk : k < 4 ^ n) :
    ∑ q ∈ Finset.range (4 ^ m), quadWeightNode δ (2 * (n + m)) (4 ^ m * k + q) =
      (4 : ℝ) ^ m * quadWeightNode δ (2 * n) k := by
  have havg := (isDyadicMartingale_quadWeightNode δ).eq_average_descendants (2 * n) (2 * m)
    (k := k) (by rw [pow_mul]; norm_num; exact hk)
  simp only [smul_eq_mul, show 2 * n + 2 * m = 2 * (n + m) by omega,
    show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num] at havg
  have heq := congrArg ((4 : ℝ) ^ m * ·) havg
  have h2m : (4 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ (2 * m) = 1 := by
    rw [pow_mul (2 : ℝ)⁻¹ 2 m, show ((2 : ℝ)⁻¹ ^ 2) = 4⁻¹ by norm_num, ← mul_pow,
      mul_inv_cancel₀ (by norm_num), one_pow]
  rw [← mul_assoc, h2m, one_mul] at heq
  exact heq.symm

/-- Exact logarithmic identity expressing $\log w_n(k)$ in terms of `Complex.kahaneNode`. -/
lemma log_quadWeightNode {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n k : ℕ) :
    Real.log (quadWeightNode δ (2 * n) k) =
      (n : ℝ) * ((Real.log (1 + δ) + Real.log (1 - δ)) / 2) +
        ((Real.log (1 + δ) - Real.log (1 - δ)) / 2) * kahaneNode (2 * n) k := by
  rw [quadWeightNode_two_mul, kahaneNode_two_mul]
  rw [Real.log_prod fun j _ ↦ ne_of_gt (by rw [kahaneSign_def]; split_ifs <;> linarith)]
  have hterm : ∀ j ∈ Finset.range n,
      Real.log (1 + δ * kahaneSign (k / 4 ^ j)) =
        (Real.log (1 + δ) + Real.log (1 - δ)) / 2 +
          ((Real.log (1 + δ) - Real.log (1 - δ)) / 2) * kahaneSign (k / 4 ^ j) := fun j _ ↦ by
    rw [kahaneSign_def]; split_ifs <;> ring_nf
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]

private lemma sum_range_four_pow_succ (d : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ Finset.range (4 ^ (d + 1)), f u =
      ∑ v ∈ Finset.range (4 ^ d), ∑ q ∈ Finset.range 4, f (4 * v + q) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun u _ ↦ (u / 4, u % 4)) (fun p _ ↦ 4 * p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro u hu; rw [Finset.mem_range, pow_succ] at hu
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · rintro ⟨v, q⟩ hp; rcases Finset.mem_product.mp hp with ⟨hv, hq⟩
    rw [Finset.mem_range] at hv hq ⊢; rw [pow_succ]; omega
  · intro _ _; dsimp; omega
  · rintro ⟨v, q⟩ hp; rcases Finset.mem_product.mp hp with ⟨_, hq⟩
    rw [Finset.mem_range] at hq; ext <;> dsimp <;> omega
  · intro _ _; dsimp; congr 1; omega

/-- Closed-form sum of $\sqrt{w_n(k)}$ over all $4^n$ intervals. -/
theorem sum_sqrt_quadWeightNode {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range (4 ^ n), Real.sqrt (quadWeightNode δ (2 * n) k) =
      (2 : ℝ) ^ n * (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) ^ n := by
  induction n with
  | zero => simp [quadWeightNode_zero]
  | succ n ih =>
    rw [sum_range_four_pow_succ]
    have hinner : ∀ v ∈ Finset.range (4 ^ n),
        ∑ q ∈ Finset.range 4, Real.sqrt (quadWeightNode δ (2 * (n + 1)) (4 * v + q)) =
          (2 * (Real.sqrt (1 + δ) + Real.sqrt (1 - δ))) *
            Real.sqrt (quadWeightNode δ (2 * n) v) := fun v _ ↦ by
      have hterm : ∀ q ∈ Finset.range 4,
          Real.sqrt (quadWeightNode δ (2 * (n + 1)) (4 * v + q)) =
            Real.sqrt (quadWeightNode δ (2 * n) v) * Real.sqrt (1 + δ * kahaneSign q) :=
        fun q hq ↦ by
          have hq4 : q < 4 := Finset.mem_range.mp hq
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, quadWeightNode_even_succ,
            show (4 * v + q) / 4 = v by omega,
            show kahaneSign (4 * v + q) = kahaneSign q by
              rw [← kahaneSign_mod_four, Nat.mul_add_mod, kahaneSign_mod_four],
            Real.sqrt_mul (quadWeightNode_pos hδ0 hδ1 (2 * n) v).le]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hqsum : ∑ q ∈ Finset.range 4, Real.sqrt (1 + δ * kahaneSign q) =
          2 * (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [kahaneSign_def]
        norm_num
        simp only [← sub_eq_add_neg]
        ring
      rw [hqsum, mul_comm]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih]
    rw [pow_succ (2 : ℝ) n, pow_succ (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) n]
    ring

/-- Strict contraction ratio $(\sqrt{1+\delta} + \sqrt{1-\delta})/2 < 1$ for $0 < \delta < 1$. -/
lemma sqrt_sum_ratio_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) / 2 < 1 := by
  have hsq : (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) ^ 2 < 4 := by
    have hmul : Real.sqrt (1 + δ) * Real.sqrt (1 - δ) = Real.sqrt (1 - δ ^ 2) := by
      rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
    have hlt1 : Real.sqrt (1 - δ ^ 2) < 1 := by
      conv_rhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    calc (Real.sqrt (1 + δ) + Real.sqrt (1 - δ)) ^ 2
        = Real.sqrt (1 + δ) ^ 2 + Real.sqrt (1 - δ) ^ 2 +
            2 * (Real.sqrt (1 + δ) * Real.sqrt (1 - δ)) := by ring
      _ = (1 + δ) + (1 - δ) + 2 * Real.sqrt (1 - δ ^ 2) := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hmul]
      _ < 4 := by linarith
  nlinarith [Real.sqrt_nonneg (1 + δ), Real.sqrt_nonneg (1 - δ)]

end QuadWeights

section WeightHerglotz

/-- Limiting analytic Herglotz–Riesz function on $B(0, 1)$ associated to the 4-adic Kahane
weights `Complex.quadWeightNode δ`. -/
noncomputable def weightHerglotz (δ : ℝ) (z : ℂ) : ℂ :=
  dyadicHerglotzStage (quadWeightNode δ) 0 z +
    ∑' n : ℕ, dyadicHerglotzDiff (quadWeightNode δ) n z

/-- Even-stage dyadic Herglotz differences vanish identically for `quadWeightNode`. -/
lemma dyadicHerglotzDiff_quadWeight_even (δ : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    dyadicHerglotzDiff (quadWeightNode δ) (2 * n) z = 0 := by
  rw [dyadicHerglotzDiff_eq_paired (isDyadicMartingale_quadWeightNode δ) (2 * n) hz]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [quadWeightNode_odd, show (2 * k) / 2 = k by omega, sub_self, Complex.ofReal_zero, zero_mul]

/-- Derivatives of even-stage dyadic Herglotz differences vanish identically for
`quadWeightNode`. -/
lemma deriv_dyadicHerglotzDiff_quadWeight_even (δ : ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (dyadicHerglotzDiff (quadWeightNode δ) (2 * n)) z = 0 := by
  rw [deriv_dyadicHerglotzDiff_eq_paired (isDyadicMartingale_quadWeightNode δ) (2 * n) hz]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [quadWeightNode_odd, show (2 * k) / 2 = k by omega, sub_self, Complex.ofReal_zero, zero_mul]

private lemma dyadicHerglotzDiff_quadWeight_zero (δ : ℝ) (n : ℕ) :
    dyadicHerglotzDiff (quadWeightNode δ) n 0 = 0 := by
  rw [dyadicHerglotzDiff_eq_paired (isDyadicMartingale_quadWeightNode δ) n (mem_ball_self one_pos)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [herglotzTurn_zero]

/-- Normalization at the origin: `weightHerglotz δ 0 = 1`. -/
@[simp] theorem weightHerglotz_zero (δ : ℝ) : weightHerglotz δ 0 = 1 := by
  have h0 : dyadicHerglotzStage (quadWeightNode δ) 0 0 = 1 := by
    simp [dyadicHerglotzStage_def, quadWeightNode_zero, herglotzTurn_zero]
  simp_rw [weightHerglotz, dyadicHerglotzDiff_quadWeight_zero, tsum_zero, add_zero, h0]

private lemma sum_range_two_mul' {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Geometric norm bound on `dyadicHerglotzDiff (quadWeightNode δ) n` on `ball 0 R` ($R < 1$). -/
lemma norm_dyadicHerglotzDiff_quadWeight_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {R : ℝ} (hR : R < 1) (n : ℕ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    ‖dyadicHerglotzDiff (quadWeightNode δ) n w‖ ≤
      (4 * Real.pi * δ / (1 - R) ^ 2) * (2 : ℝ)⁻¹ ^ n := by
  have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hR.le hw
  have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [dyadicHerglotzDiff_quadWeight_even δ m hw1, norm_zero]
    positivity
  · rw [dyadicHerglotzDiff_eq_paired (isDyadicMartingale_quadWeightNode δ) (2 * m + 1) hw1]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (2 ^ (2 * m + 1)),
        ‖((quadWeightNode δ (2 * m + 2) (2 * k) - quadWeightNode δ (2 * m + 1) k : ℝ) : ℂ) *
            ∫ θ in (((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m + 2))..
              (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m + 2)),
              (herglotzTurn w θ - herglotzTurn w (θ + (2 : ℝ)⁻¹ ^ (2 * m + 2)))‖ ≤
          δ * quadWeightNode δ (2 * m) (k / 2) *
            ((2 : ℝ)⁻¹ ^ (2 * m + 2) *
              (4 * Real.pi * (2 : ℝ)⁻¹ ^ (2 * m + 2) / (1 - R) ^ 2)) := by
      intro k _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, quadWeightNode_odd,
        quadWeightNode_even_succ, show (2 * k) / 4 = k / 2 by omega]
      have hcoef : |quadWeightNode δ (2 * m) (k / 2) * (1 + δ * kahaneSign (2 * k)) -
          quadWeightNode δ (2 * m) (k / 2)| = δ * quadWeightNode δ (2 * m) (k / 2) := by
        rw [show quadWeightNode δ (2 * m) (k / 2) * (1 + δ * kahaneSign (2 * k)) -
            quadWeightNode δ (2 * m) (k / 2) =
            δ * quadWeightNode δ (2 * m) (k / 2) * kahaneSign (2 * k) by ring,
          abs_mul, abs_kahaneSign, mul_one,
          abs_of_nonneg (mul_nonneg hδ0 (quadWeightNode_pos hδ0 hδ1 (2 * m) (k / 2)).le)]
      rw [hcoef]
      set a0 : ℝ := ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m + 2)
      set a1 : ℝ := ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m + 2)
      have ha01 : a0 ≤ a1 := by dsimp [a0, a1]; gcongr; omega
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a0) (b := a1)
        (C := 4 * Real.pi * (2 : ℝ)⁻¹ ^ (2 * m + 2) / (1 - R) ^ 2) fun θ _ ↦ by
          have h1 := norm_herglotzTurn_sub_le hw1 θ (θ + (2 : ℝ)⁻¹ ^ (2 * m + 2))
          rw [show θ - (θ + (2 : ℝ)⁻¹ ^ (2 * m + 2)) = -((2 : ℝ)⁻¹ ^ (2 * m + 2)) by ring,
            abs_neg, abs_of_nonneg (by positivity)] at h1
          exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by linarith [norm_nonneg w]) (by linarith) 2))
      have hlen : |a1 - a0| = (2 : ℝ)⁻¹ ^ (2 * m + 2) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ha01)]; dsimp [a0, a1]; push_cast; rw [inv_pow]; ring
      rw [hlen] at hbd
      exact mul_le_mul_of_nonneg_left (hbd.trans_eq (mul_comm _ _)) (mul_nonneg hδ0
        (quadWeightNode_pos hδ0 hδ1 (2 * m) (k / 2)).le)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsum_w : ∑ k ∈ Finset.range (2 ^ (2 * m + 1)), quadWeightNode δ (2 * m) (k / 2) =
        (2 : ℝ) ^ (2 * m + 1) := by
      have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ', pow_mul]; norm_num
      rw [hpow, sum_range_two_mul']
      simp_rw [show ∀ j, (2 * j) / 2 = j by omega, show ∀ j, (2 * j + 1) / 2 = j by omega,
        ← two_mul, ← Finset.mul_sum, sum_quadWeightNode]
      rw [pow_succ', pow_mul]; norm_num
    rw [hsum_w]
    have hpow_inv : (2 : ℝ) ^ (2 * m + 1) * (2 : ℝ)⁻¹ ^ (2 * m + 2) = 1 / 2 := by
      rw [pow_succ ((2 : ℝ)⁻¹) (2 * m + 1), ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ two_ne_zero, one_pow, one_mul, one_div]
    calc δ * (2 : ℝ) ^ (2 * m + 1) * ((2 : ℝ)⁻¹ ^ (2 * m + 2) *
            (4 * Real.pi * (2 : ℝ)⁻¹ ^ (2 * m + 2) / (1 - R) ^ 2))
        = (δ * ((2 : ℝ) ^ (2 * m + 1) * (2 : ℝ)⁻¹ ^ (2 * m + 2))) *
            (4 * Real.pi * (2 : ℝ)⁻¹ ^ (2 * m + 2) / (1 - R) ^ 2) := by ring
      _ = (4 * Real.pi * δ / (1 - R) ^ 2) * (1 / 2 * (2 : ℝ)⁻¹ ^ (2 * m + 2)) := by
          rw [hpow_inv]; ring
      _ ≤ (4 * Real.pi * δ / (1 - R) ^ 2) * (2 : ℝ)⁻¹ ^ (2 * m + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [pow_succ ((2 : ℝ)⁻¹) (2 * m + 1)]
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * m + 1) by positivity]

private lemma summable_norm_dyadicHerglotzDiff_quadWeight (δ R : ℝ) :
    Summable (fun n : ℕ ↦ (4 * Real.pi * δ / (1 - R) ^ 2) * (2 : ℝ)⁻¹ ^ n) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- Holomorphy of `weightHerglotz δ` on the open unit disc for $0 \le \delta < 1$. -/
theorem differentiableOn_weightHerglotz {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    DifferentiableOn ℂ (weightHerglotz δ) (ball (0 : ℂ) 1) := by
  have hdiff_d : ∀ n : ℕ, DifferentiableOn ℂ (dyadicHerglotzDiff (quadWeightNode δ) n)
      (ball (0 : ℂ) 1) := fun n ↦
    (differentiableOn_dyadicHerglotzStage (quadWeightNode δ) (n + 1)).sub
      (differentiableOn_dyadicHerglotzStage (quadWeightNode δ) n)
  refine (differentiableOn_dyadicHerglotzStage (quadWeightNode δ) 0).add fun z hz ↦ ?_
  set R : ℝ := (1 + ‖z‖) / 2
  have hR : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hts := Complex.differentiableOn_tsum_of_summable_norm
    (summable_norm_dyadicHerglotzDiff_quadWeight δ R)
    (fun n ↦ (hdiff_d n).mono (ball_subset_ball hR.le)) isOpen_ball
    fun n w hw ↦ norm_dyadicHerglotzDiff_quadWeight_le hδ0 hδ1 hR n hw
  exact (hts.differentiableAt (isOpen_ball.mem_nhds hzR)).differentiableWithinAt

/-- Telescoping representation of `dyadicHerglotzStage` in terms of `dyadicHerglotzDiff`. -/
lemma stage_eq_add_sum_diff (δ : ℝ) (N : ℕ) (z : ℂ) :
    dyadicHerglotzStage (quadWeightNode δ) N z =
      dyadicHerglotzStage (quadWeightNode δ) 0 z +
        ∑ n ∈ Finset.range N, dyadicHerglotzDiff (quadWeightNode δ) n z := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, dyadicHerglotzDiff_apply]
    ring

/-- Pointwise convergence of the dyadic Herglotz stages to `weightHerglotz δ`. -/
theorem tendsto_stage_weightHerglotz {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun N : ℕ ↦ dyadicHerglotzStage (quadWeightNode δ) N z) atTop
      (𝓝 (weightHerglotz δ z)) := by
  set R : ℝ := (1 + ‖z‖) / 2
  have hR : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hsum : Summable (fun n : ℕ ↦ dyadicHerglotzDiff (quadWeightNode δ) n z) :=
    (summable_norm_dyadicHerglotzDiff_quadWeight δ R).of_norm_bounded fun n ↦
      norm_dyadicHerglotzDiff_quadWeight_le hδ0 hδ1 hR n hzR
  rw [show (fun N : ℕ ↦ dyadicHerglotzStage (quadWeightNode δ) N z) = fun N : ℕ ↦
      dyadicHerglotzStage (quadWeightNode δ) 0 z +
        ∑ n ∈ Finset.range N, dyadicHerglotzDiff (quadWeightNode δ) n z from
    funext fun N ↦ stage_eq_add_sum_diff δ N z]
  exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat

/-- Series expansion of the derivative tail `deriv (weightHerglotz δ) z - deriv (stage n) z`. -/
theorem hasSum_deriv_tail_weightHerglotz {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun j : ℕ ↦ deriv (dyadicHerglotzDiff (quadWeightNode δ) (n + j)) z)
      (deriv (weightHerglotz δ) z - deriv (dyadicHerglotzStage (quadWeightNode δ) n) z) := by
  set R : ℝ := (1 + ‖z‖) / 2
  have hR : R < 1 := by dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hzR : z ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith [mem_ball_zero_iff.mp hz]
  have hdiff_d : ∀ m : ℕ, DifferentiableOn ℂ (dyadicHerglotzDiff (quadWeightNode δ) m)
      (ball (0 : ℂ) 1) := fun m ↦
    (differentiableOn_dyadicHerglotzStage (quadWeightNode δ) (m + 1)).sub
      (differentiableOn_dyadicHerglotzStage (quadWeightNode δ) m)
  have hhs : HasSum (fun m : ℕ ↦ deriv (dyadicHerglotzDiff (quadWeightNode δ) m) z)
      (deriv (fun w ↦ ∑' m : ℕ, dyadicHerglotzDiff (quadWeightNode δ) m w) z) :=
    Complex.hasSum_deriv_of_summable_norm
      (summable_norm_dyadicHerglotzDiff_quadWeight δ R)
      (fun m ↦ (hdiff_d m).mono (ball_subset_ball hR.le)) isOpen_ball
      (fun m w hw ↦ norm_dyadicHerglotzDiff_quadWeight_le hδ0 hδ1 hR m hw) hzR
  have hsum_all : Summable (fun m : ℕ ↦ deriv (dyadicHerglotzDiff (quadWeightNode δ) m) z) :=
    hhs.summable
  have hts_d : deriv (weightHerglotz δ) z =
      deriv (dyadicHerglotzStage (quadWeightNode δ) 0) z +
        ∑' m : ℕ, deriv (dyadicHerglotzDiff (quadWeightNode δ) m) z := by
    have hd0 := (hasDerivAt_dyadicHerglotzStage (quadWeightNode δ) 0 hz).differentiableAt
    have hts : DifferentiableAt ℂ
        (fun w ↦ ∑' m : ℕ, dyadicHerglotzDiff (quadWeightNode δ) m w) z := by
      have hsub := ((differentiableOn_weightHerglotz hδ0 hδ1).differentiableAt
        (isOpen_ball.mem_nhds hz)).sub hd0
      refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
      dsimp [weightHerglotz]; ring
    rw [show weightHerglotz δ = fun w ↦ dyadicHerglotzStage (quadWeightNode δ) 0 w +
        ∑' m : ℕ, dyadicHerglotzDiff (quadWeightNode δ) m w from rfl,
      deriv_fun_add hd0 hts, hhs.tsum_eq]
  have hpart : deriv (dyadicHerglotzStage (quadWeightNode δ) n) z =
      deriv (dyadicHerglotzStage (quadWeightNode δ) 0) z +
        ∑ m ∈ Finset.range n, deriv (dyadicHerglotzDiff (quadWeightNode δ) m) z := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hdn := (hasDerivAt_dyadicHerglotzStage (quadWeightNode δ) n hz).differentiableAt
      have hdn1 := (hasDerivAt_dyadicHerglotzStage (quadWeightNode δ) (n + 1) hz).differentiableAt
      have hsub : dyadicHerglotzDiff (quadWeightNode δ) n =
          fun y ↦ dyadicHerglotzStage (quadWeightNode δ) (n + 1) y -
            dyadicHerglotzStage (quadWeightNode δ) n y := rfl
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, hsub, deriv_fun_sub hdn1 hdn]
      ring
  have htail := (hasSum_nat_add_iff' n).mpr hsum_all.hasSum
  have heq : deriv (weightHerglotz δ) z - deriv (dyadicHerglotzStage (quadWeightNode δ) n) z =
      (∑' m : ℕ, deriv (dyadicHerglotzDiff (quadWeightNode δ) m) z) -
        ∑ m ∈ Finset.range n, deriv (dyadicHerglotzDiff (quadWeightNode δ) m) z := by
    rw [hts_d, hpart]; ring
  rw [heq]
  simpa [add_comm, hhs.tsum_eq] using htail

/-- Lower bound for $\mathrm{Re}\, H_\delta(z)$ by any blockwise lower bound on the Poisson
kernel at 4-adic generation $2n$. -/
theorem sum_mul_quadWeightNode_le_re_weightHerglotz {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {n : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {φ₀ : ℝ}
    (hz_eq : z = (‖z‖ : ℂ) * unitCircleTurn φ₀) {L : ℕ → ℝ}
    (hL : ∀ k : ℕ, k < 4 ^ n →
      ∀ θ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        L k ≤ poissonTurn ‖z‖ (θ - φ₀)) :
    ∑ k ∈ Finset.range (4 ^ n), L k * quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n ≤
      (weightHerglotz δ z).re := by
  have h2n_atTop : Tendsto (fun m : ℕ ↦ 2 * (n + m)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  have htend : Tendsto (fun m : ℕ ↦
      (dyadicHerglotzStage (quadWeightNode δ) (2 * (n + m)) z).re) atTop
      (𝓝 (weightHerglotz δ z).re) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_stage_weightHerglotz hδ0 hδ1 hz)).comp h2n_atTop
  refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  have hre_stage : (dyadicHerglotzStage (quadWeightNode δ) (2 * (n + m)) z).re =
      ∑ p ∈ Finset.range (4 ^ (n + m)), quadWeightNode δ (2 * (n + m)) p *
        ∫ θ in ((p : ℝ) / (4 : ℝ) ^ (n + m))..(((p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + m)),
          poissonTurn ‖z‖ (θ - φ₀) := by
    rw [dyadicHerglotzStage_def, Complex.re_sum, show 2 ^ (2 * (n + m)) = 4 ^ (n + m) by
      rw [pow_mul]; norm_num]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Complex.re_ofReal_mul]
    congr 1
    have hpow2 : (2 : ℝ) ^ (2 * (n + m)) = (4 : ℝ) ^ (n + m) := by rw [pow_mul]; norm_num
    rw [hpow2]
    have hcont := continuous_herglotzTurn hz
    have hre := (Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume)
        ((p : ℝ) / (4 : ℝ) ^ (n + m)) (((p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + m)))).symm
    simp only [Complex.reCLM_apply] at hre
    rw [hre]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    nth_rw 1 [hz_eq]
    exact re_herglotzTurn_eq_poissonTurn ‖z‖ φ₀ θ
  rw [hre_stage, show 4 ^ (n + m) = 4 ^ n * 4 ^ m by rw [pow_add]]
  have hbij : ∑ p ∈ Finset.range (4 ^ n * 4 ^ m), quadWeightNode δ (2 * (n + m)) p *
      ∫ θ in ((p : ℝ) / (4 : ℝ) ^ (n + m))..(((p + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + m)),
        poissonTurn ‖z‖ (θ - φ₀) =
      ∑ k ∈ Finset.range (4 ^ n), ∑ q ∈ Finset.range (4 ^ m),
        quadWeightNode δ (2 * (n + m)) (4 ^ m * k + q) *
          ∫ θ in (((4 ^ m * k + q : ℕ) : ℝ) / (4 : ℝ) ^ (n + m))..
            (((4 ^ m * k + q + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + m)),
            poissonTurn ‖z‖ (θ - φ₀) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij' (fun p _ ↦ (p / 4 ^ m, p % 4 ^ m))
      (fun x _ ↦ 4 ^ m * x.1 + x.2) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_range] at hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.div_lt_of_lt_mul (by linarith)),
        Finset.mem_range.mpr (Nat.mod_lt p (pow_pos (by omega) m))⟩
    · rintro ⟨k, q⟩ hx
      rcases Finset.mem_product.mp hx with ⟨hk, hq⟩
      rw [Finset.mem_range] at hk hq ⊢
      nlinarith
    · intro p _; dsimp; exact Nat.div_add_mod p (4 ^ m)
    · rintro ⟨k, q⟩ hx
      rcases Finset.mem_product.mp hx with ⟨_, hq⟩
      rw [Finset.mem_range] at hq
      have h4p : 0 < 4 ^ m := pow_pos (by omega) m
      ext <;> dsimp
      · rw [Nat.mul_add_div h4p, Nat.div_eq_of_lt hq, add_zero]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
    · intro p _; dsimp; rw [Nat.div_add_mod]
  rw [hbij]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hinner : ∀ q ∈ Finset.range (4 ^ m),
      L k * (4 : ℝ)⁻¹ ^ (n + m) * quadWeightNode δ (2 * (n + m)) (4 ^ m * k + q) ≤
        quadWeightNode δ (2 * (n + m)) (4 ^ m * k + q) *
          ∫ θ in (((4 ^ m * k + q : ℕ) : ℝ) / (4 : ℝ) ^ (n + m))..
            (((4 ^ m * k + q + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + m)),
            poissonTurn ‖z‖ (θ - φ₀) := fun q hq ↦ by
    rw [Finset.mem_range] at hq
    set a0 : ℝ := ((4 ^ m * k + q : ℕ) : ℝ) / (4 : ℝ) ^ (n + m)
    set a1 : ℝ := ((4 ^ m * k + q + 1 : ℕ) : ℝ) / (4 : ℝ) ^ (n + m)
    have ha01 : a0 ≤ a1 :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (by positivity)
    have hsub : Icc a0 a1 ⊆ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n) := by
      intro θ hθ
      have h4p : (0 : ℝ) < (4 : ℝ) ^ (n + m) := by positivity
      have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      refine ⟨le_trans ?_ hθ.1, hθ.2.trans ?_⟩
      · rw [div_le_div_iff₀ h4n h4p, pow_add]
        have : (k : ℝ) * (4 : ℝ) ^ m ≤ ((4 ^ m * k + q : ℕ) : ℝ) := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]
        nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ n by positivity]
      · rw [div_le_div_iff₀ h4p h4n, pow_add]
        have : ((4 ^ m * k + q + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m := by
          exact_mod_cast show 4 ^ m * k + q + 1 ≤ (k + 1) * 4 ^ m by nlinarith
        nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ n by positivity]
    have hmono := intervalIntegral.integral_mono_on ha01 intervalIntegrable_const
      (((continuous_poissonTurn (norm_nonneg z) (mem_ball_zero_iff.mp hz)).comp
        (continuous_id.sub continuous_const)).intervalIntegrable (μ := volume) a0 a1)
      fun θ hθ ↦ hL k hk θ (hsub hθ)
    have hlen : a1 - a0 = (4 : ℝ)⁻¹ ^ (n + m) := by
      dsimp [a0, a1]; push_cast; rw [inv_pow]; ring
    rw [intervalIntegral.integral_const, hlen, smul_eq_mul, mul_comm ((4 : ℝ)⁻¹ ^ (n + m))] at hmono
    rw [mul_comm (L k * (4 : ℝ)⁻¹ ^ (n + m))]
    exact mul_le_mul_of_nonneg_left hmono (quadWeightNode_pos hδ0 hδ1 (2 * (n + m)) _).le
  refine le_trans ?_ (Finset.sum_le_sum hinner)
  rw [← Finset.mul_sum, sum_descendants_quadWeightNode δ n m k hk, pow_add ((4 : ℝ)⁻¹)]
  have h4m : (4 : ℝ)⁻¹ ^ m * (4 : ℝ) ^ m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  refine le_of_eq ?_
  calc L k * quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n
      = L k * ((4 : ℝ)⁻¹ ^ n * ((4 : ℝ)⁻¹ ^ m * (4 : ℝ) ^ m)) *
          quadWeightNode δ (2 * n) k := by rw [h4m, mul_one]; ring
    _ = L k * ((4 : ℝ)⁻¹ ^ n * (4 : ℝ)⁻¹ ^ m) * ((4 : ℝ) ^ m * quadWeightNode δ (2 * n) k) := by
          ring

/-- Nonnegativity of $\mathrm{Re}\, H_\delta(z)$ on $B(0, 1)$. -/
theorem weightHerglotz_re_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 0 ≤ (weightHerglotz δ z).re := by
  obtain ⟨φ₀, -, hz_eq⟩ := exists_norm_mul_unitCircleTurn z
  have h := sum_mul_quadWeightNode_le_re_weightHerglotz hδ0 hδ1 hz hz_eq (n := 0) (L := fun _ ↦ 0)
    fun _ _ θ _ ↦ poissonTurn_nonneg (norm_nonneg z) (mem_ball_zero_iff.mp hz) _
  simpa using h

/-- Strict positivity of $\mathrm{Re}\, H_\delta(z)$ on $B(0, 1)$. -/
theorem weightHerglotz_re_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < (weightHerglotz δ z).re := by
  have hnn := weightHerglotz_re_nonneg hδ0 hδ1 hz
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  let G : ℂ → ℂ := fun w ↦ Complex.exp (-weightHerglotz δ w)
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    fun w hw ↦ ((differentiableOn_weightHerglotz hδ0 hδ1 w hw).neg.cexp)
  have hG_le : ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ ≤ ‖G z‖ := fun w hw ↦ by
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.neg_re, ← h0, neg_zero,
      Real.exp_zero, Real.exp_le_one_iff]
    linarith [weightHerglotz_re_nonneg hδ0 hδ1 hw]
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hG_diff hz
    (isMaxOn_iff.mpr hG_le)
  have h0_eq := congrArg (‖·‖) (hconst (mem_ball_self one_pos))
  simp only [G, weightHerglotz_zero, Function.const_apply, Complex.norm_exp, Complex.neg_re,
    Complex.one_re, ← h0] at h0_eq
  rw [neg_zero, Real.exp_zero] at h0_eq
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Radial blowup along the positive real axis at $r_n = 1 - 4^{-n}$. -/
theorem weightHerglotz_one_sub_four_inv_re_ge {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 + δ) ^ n / 64 ≤ (weightHerglotz δ (((1 - (4 : ℝ)⁻¹ ^ n : ℝ) : ℂ))).re := by
  set r : ℝ := 1 - (4 : ℝ)⁻¹ ^ n
  have hr4 : (4 : ℝ)⁻¹ ^ n ≤ 1 / 4 := by
    have : (4 : ℝ)⁻¹ ^ n ≤ (4 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    simpa using this
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ n by positivity]
  have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1
  have hz_eq : (r : ℂ) = (‖(r : ℂ)‖ : ℂ) * unitCircleTurn 0 := by
    rw [Complex.norm_of_nonneg hr0.le, unitCircleTurn_zero, mul_one]
  let L : ℕ → ℝ := fun k ↦ if k = 0 then (4 : ℝ) ^ n / 64 else 0
  have hL : ∀ k : ℕ, k < 4 ^ n →
      ∀ θ ∈ Icc ((k : ℝ) / (4 : ℝ) ^ n) (((k + 1 : ℕ) : ℝ) / (4 : ℝ) ^ n),
        L k ≤ poissonTurn ‖(r : ℂ)‖ (θ - 0) := by
    intro k _ θ hθ
    by_cases hk0 : k = 0
    · subst hk0
      simp only [L, ↓reduceIte, sub_zero, Complex.norm_of_nonneg hr0.le, poissonTurn_def]
      have hθ_bd : 0 ≤ θ ∧ θ ≤ (4 : ℝ)⁻¹ ^ n := by
        simpa [Nat.cast_zero, zero_div, Nat.cast_one, one_div, inv_pow] using hθ
      have hnorm_le : ‖unitCircleTurn θ - (r : ℂ)‖ ≤ 8 * (4 : ℝ)⁻¹ ^ n := by
        have h1 : ‖unitCircleTurn θ - unitCircleTurn 0‖ ≤ 2 * Real.pi * (4 : ℝ)⁻¹ ^ n := by
          refine (norm_unitCircleTurn_sub_le θ 0).trans ?_
          rw [sub_zero, abs_of_nonneg hθ_bd.1]
          exact mul_le_mul_of_nonneg_left hθ_bd.2 (by positivity)
        have h2 : ‖unitCircleTurn 0 - (r : ℂ)‖ = (4 : ℝ)⁻¹ ^ n := by
          rw [unitCircleTurn_zero, show (1 : ℂ) - (r : ℂ) = (((4 : ℝ)⁻¹ ^ n : ℝ) : ℂ) by
            dsimp [r]; push_cast; ring, Complex.norm_of_nonneg (by positivity)]
        have htri := norm_add_le (unitCircleTurn θ - unitCircleTurn 0) (unitCircleTurn 0 - (r : ℂ))
        rw [sub_add_sub_cancel] at htri
        nlinarith [Real.pi_lt_d2, show (0 : ℝ) < (4 : ℝ)⁻¹ ^ n by positivity]
      have hsq_le : ‖unitCircleTurn θ - (r : ℂ)‖ ^ 2 ≤ 64 * ((4 : ℝ)⁻¹ ^ n) ^ 2 := by
        calc ‖unitCircleTurn θ - (r : ℂ)‖ ^ 2
            ≤ (8 * (4 : ℝ)⁻¹ ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          _ = 64 * ((4 : ℝ)⁻¹ ^ n) ^ 2 := by ring
      have h1r_ge : (4 : ℝ)⁻¹ ^ n ≤ 1 - r ^ 2 := by
        have : 1 - r = (4 : ℝ)⁻¹ ^ n := by dsimp [r]; ring
        nlinarith [hr0, hr1]
      have hdiv : (4 : ℝ)⁻¹ ^ n / (64 * ((4 : ℝ)⁻¹ ^ n) ^ 2) ≤
          (1 - r ^ 2) / ‖unitCircleTurn θ - (r : ℂ)‖ ^ 2 := by
        refine div_le_div₀ (by nlinarith [hr0, hr1]) h1r_ge ?_ hsq_le
        have : 0 < ‖unitCircleTurn θ - (r : ℂ)‖ :=
          norm_pos_iff.mpr (unitCircleTurn_sub_ne_zero hz θ)
        positivity
      refine le_trans ?_ hdiv
      have h4_inv : (4 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ n = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
      have h4_pos : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n := by positivity
      field_simp [h4_pos.ne']
      nlinarith [h4_inv]
    · simp only [L, hk0, ↓reduceIte]
      exact poissonTurn_nonneg (norm_nonneg _) (mem_ball_zero_iff.mp hz) _
  have hsum := sum_mul_quadWeightNode_le_re_weightHerglotz hδ0 hδ1 hz hz_eq hL
  have h4n_pos : 0 < 4 ^ n := by positivity
  have h0_mem : 0 ∈ Finset.range (4 ^ n) := Finset.mem_range.mpr h4n_pos
  have hL0 : ∑ k ∈ Finset.range (4 ^ n), L k * quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n =
      (1 + δ) ^ n / 64 := by
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have hrest : ∑ k ∈ (Finset.range (4 ^ n)).erase 0,
        L k * quadWeightNode δ (2 * n) k * (4 : ℝ)⁻¹ ^ n = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [L, (Finset.mem_erase.mp hk).1]
    rw [hrest, add_zero]
    simp only [L, ↓reduceIte, quadWeightNode_two_mul_zero]
    have h4_inv : (4 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    calc (4 : ℝ) ^ n / 64 * (1 + δ) ^ n * (4 : ℝ)⁻¹ ^ n
        = ((4 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ n) * (1 + δ) ^ n / 64 := by ring
      _ = (1 + δ) ^ n / 64 := by rw [h4_inv, one_mul]
  rwa [hL0] at hsum

end WeightHerglotz

end Complex
