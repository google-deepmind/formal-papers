/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.LuxemburgKorevaar.SincMultiplier

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries

/-!
# Zero-Exponential-Type Products for Separated Reciprocal-Summable Exponents

This module develops the Korevaar--Luxemburg infinite Weierstrass zero products
$$G_{\Lambda, n}(w) := \prod_{\substack{k=0 \\ k \ne n}}^{\infty}
  \left(1 - \frac{w^2}{\Lambda_k^2}\right)$$
for positive sequences $\Lambda : \mathbb{N} \to \mathbb{R}_{> 0}$ satisfying reciprocal summability
$\sum_{k=0}^\infty \Lambda_k^{-1} < \infty$ and (for the lower bound) uniform separation
$\Lambda_{k+1} - \Lambda_k \ge c > 0$:
1. **Convergence, entireness, and zeros** (`Complex.muntzZeroFactor`,
   `Complex.muntzZeroProduct`): compact uniform convergence, locally uniform convergence,
   entireness on $\mathbb{C}$, evenness, $G_{\Lambda, n}(0) = 1$, and vanishing at
   $\Lambda_k$ for all $k \ne n$.
2. **Uniform envelope upper bound** (`Complex.norm_muntzZeroProduct_le`):
   for every $\alpha > 0$ there exists $C > 0$, independent of $n$ and $w$, such that
   $\|G_{\Lambda, n}(w)\| \le C \exp(\alpha |\mathrm{Re}\,w| + \psi_t(|\mathrm{Im}\,w|))$
   where $t_k = \Lambda_k^{-1}$.
3. **Exponential lower bound at the excluded mode** (`Complex.norm_muntzZeroProduct_self_ge`):
   when $\Lambda$ is uniformly separated, for every $\eta > 0$ there exists $c_\eta > 0$
   independent of $n$ such that $\|G_{\Lambda, n}(\Lambda_n)\| \ge c_\eta e^{-\eta \Lambda_n}$.
4. **Positive and sharpness witnesses**: concrete witness for $\Lambda_k = (k + 1)^2$ and
   sharpness counterexample showing that repeating $\Lambda_0 = \Lambda_1$ destroys the
   positivity of $G_{\Lambda, 0}(\Lambda_0)$.

## Main declarations

* `Complex.muntzZeroFactor`, `Complex.muntzZeroProduct`, `Complex.muntzZeroProduct_def`,
  `Complex.muntzZeroProduct_zero`, `Complex.muntzZeroProduct_neg`
* `Complex.hasProdUniformlyOn_muntzZeroProduct_compact`,
  `Complex.hasProdLocallyUniformlyOn_muntzZeroProduct`,
  `Complex.multipliable_muntzZeroProduct`, `Complex.hasProd_muntzZeroProduct`,
  `Complex.differentiable_muntzZeroProduct`, `Complex.muntzZeroProduct_apply_of_ne`
* `Complex.norm_muntzZeroProduct_le`, `Complex.norm_muntzZeroProduct_self_pos`,
  `Complex.norm_muntzZeroProduct_self_ge`

## References

* Elias Zikkos, Gajath Gunatillake, *Hereditary completeness of Exponential systems
  $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their closed span in $L^2 (a, b)$ and Spectral
  Synthesis*, arXiv:2401.01132 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology

namespace Complex

section ZeroProductDefs

/-- Factor `if k = n then 1 else 1 - (w * (Λ k)⁻¹)^2` of the excluded-mode Weierstrass
product `Complex.muntzZeroProduct`. -/
def muntzZeroFactor (Λ : ℕ → ℝ) (n k : ℕ) (w : ℂ) : ℂ :=
  if k = n then 1 else 1 - (w * (((Λ k)⁻¹ : ℝ) : ℂ)) ^ 2

/-- Excluded-mode Weierstrass product `∏' k, muntzZeroFactor Λ n k w`. -/
def muntzZeroProduct (Λ : ℕ → ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ∏' k : ℕ, muntzZeroFactor Λ n k w

/-- Definitional unfolding of `Complex.muntzZeroProduct`. -/
theorem muntzZeroProduct_def (Λ : ℕ → ℝ) (n : ℕ) (w : ℂ) :
    muntzZeroProduct Λ n w = ∏' k : ℕ, muntzZeroFactor Λ n k w := rfl

/-- At `w = 0`, `muntzZeroProduct Λ n 0 = 1`. -/
@[simp, grind =]
theorem muntzZeroProduct_zero (Λ : ℕ → ℝ) (n : ℕ) : muntzZeroProduct Λ n 0 = 1 := by
  have heq : (fun k : ℕ ↦ muntzZeroFactor Λ n k 0) = fun _ ↦ 1 := by
    ext k
    dsimp only [muntzZeroFactor]
    split_ifs <;> simp
  simp [muntzZeroProduct_def, heq]

/-- Evenness of `muntzZeroProduct`: `muntzZeroProduct Λ n (-w) = muntzZeroProduct Λ n w`. -/
@[simp]
theorem muntzZeroProduct_neg (Λ : ℕ → ℝ) (n : ℕ) (w : ℂ) :
    muntzZeroProduct Λ n (-w) = muntzZeroProduct Λ n w := by
  simp only [muntzZeroProduct_def, muntzZeroFactor, neg_mul, neg_sq]

end ZeroProductDefs

section ConvergenceAndUpperBound

/-- Compact uniform convergence of `Complex.muntzZeroProduct Λ n` whenever `Λ k > 0` and
`∑ (Λ k)⁻¹ < ∞`. -/
theorem hasProdUniformlyOn_muntzZeroProduct_compact {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) (n : ℕ) {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun k w ↦ muntzZeroFactor Λ n k w) (muntzZeroProduct Λ n) K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hKR : ∀ w ∈ K, ‖w‖ ≤ R := fun w hw ↦ by
    have hw0 : dist w 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hw)
    rw [dist_zero_right] at hw0
    exact hw0.trans (le_max_left R₀ 0)
  have hsq : Summable (fun k : ℕ ↦ (Λ k)⁻¹ ^ 2) :=
    Real.summable_sq_of_nonneg_of_summable (fun k ↦ inv_nonneg.mpr (hpos k).le) hsum
  let u : ℕ → ℝ := fun k ↦ R ^ 2 * (Λ k)⁻¹ ^ 2
  have hu : Summable u := hsq.mul_left (R ^ 2)
  let f : ℕ → ℂ → ℂ := fun k w ↦ muntzZeroFactor Λ n k w - 1
  have hbound : ∀ᶠ k in atTop, ∀ w ∈ K, ‖f k w‖ ≤ u k := by
    refine Eventually.of_forall fun k w hw ↦ ?_
    dsimp only [f, muntzZeroFactor]
    split_ifs with hk
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (sq_nonneg R) (sq_nonneg _)
    · have hsub : 1 - (w * (((Λ k)⁻¹ : ℝ) : ℂ)) ^ 2 - 1 =
          -((w * (((Λ k)⁻¹ : ℝ) : ℂ)) ^ 2) := by ring
      rw [hsub, norm_neg, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (hpos k).le)]
      have hw_le := hKR w hw
      have hmul_le : ‖w‖ * (Λ k)⁻¹ ≤ R * (Λ k)⁻¹ :=
        mul_le_mul_of_nonneg_right hw_le (inv_nonneg.mpr (hpos k).le)
      calc (‖w‖ * (Λ k)⁻¹) ^ 2 ≤ (R * (Λ k)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg w) (inv_nonneg.mpr (hpos k).le)) hmul_le 2
        _ = u k := by dsimp only [u]; ring
  have hcts : ∀ k : ℕ, ContinuousOn (f k) K := fun k ↦ by
    dsimp only [f, muntzZeroFactor]
    split_ifs
    · exact continuousOn_const
    · have hcont : Continuous (fun w : ℂ ↦ 1 - (w * (((Λ k)⁻¹ : ℝ) : ℂ)) ^ 2 - 1) := by fun_prop
      exact hcont.continuousOn
  have hprod := Summable.hasProdUniformlyOn_nat_one_add hK hu hbound hcts
  have h1 : (fun k w ↦ 1 + f k w) = fun k w ↦ muntzZeroFactor Λ n k w := by
    ext k w; simp [f]
  have h2 : (fun w ↦ ∏' k : ℕ, (1 + f k w)) = muntzZeroProduct Λ n := by
    ext w; simp [f, muntzZeroProduct_def]
  rwa [h1, h2] at hprod

/-- Locally uniform convergence of `Complex.muntzZeroProduct Λ n` on `ℂ`. -/
theorem hasProdLocallyUniformlyOn_muntzZeroProduct {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) (n : ℕ) :
    HasProdLocallyUniformlyOn (fun k w ↦ muntzZeroFactor Λ n k w)
      (muntzZeroProduct Λ n) Set.univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK ↦
    hasProdUniformlyOn_muntzZeroProduct_compact hpos hsum n hK

/-- Pointwise multipliability of `Complex.muntzZeroProduct Λ n` at every `w : ℂ`. -/
theorem multipliable_muntzZeroProduct {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) (n : ℕ) (w : ℂ) :
    Multipliable (fun k : ℕ ↦ muntzZeroFactor Λ n k w) :=
  ⟨muntzZeroProduct Λ n w,
    (hasProdUniformlyOn_muntzZeroProduct_compact hpos hsum n isCompact_singleton).hasProd
      (Set.mem_singleton w)⟩

/-- Pointwise `HasProd` witness for `Complex.muntzZeroProduct Λ n w`. -/
theorem hasProd_muntzZeroProduct {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) (n : ℕ) (w : ℂ) :
    HasProd (fun k : ℕ ↦ muntzZeroFactor Λ n k w) (muntzZeroProduct Λ n w) :=
  (multipliable_muntzZeroProduct hpos hsum n w).hasProd

/-- Entireness of `Complex.muntzZeroProduct Λ n` on `ℂ`. -/
theorem differentiable_muntzZeroProduct {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) (n : ℕ) :
    Differentiable ℂ (muntzZeroProduct Λ n) := by
  rw [← differentiableOn_univ]
  have hloc :=
    (hasProdLocallyUniformlyOn_muntzZeroProduct hpos hsum n).tendstoLocallyUniformlyOn_finsetRange
  refine hloc.differentiableOn (Eventually.of_forall fun N ↦ ?_) isOpen_univ
  refine (Differentiable.fun_finsetProd fun k _ ↦ ?_).differentiableOn
  by_cases hk : k = n
  · have heq : muntzZeroFactor Λ n k = fun _ ↦ (1 : ℂ) := by
      ext w; simp [muntzZeroFactor, hk]
    rw [heq]; exact differentiable_const 1
  · have heq : muntzZeroFactor Λ n k = fun w : ℂ ↦ 1 - (w * (((Λ k)⁻¹ : ℝ) : ℂ)) ^ 2 := by
      ext w; simp [muntzZeroFactor, hk]
    rw [heq]; fun_prop

/-- Zeros of `Complex.muntzZeroProduct Λ n`: at every mode `Λ k` with `k ≠ n`,
`muntzZeroProduct Λ n (Λ k : ℂ) = 0`. -/
@[simp]
theorem muntzZeroProduct_apply_of_ne {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) {n k : ℕ} (hkn : k ≠ n) :
    muntzZeroProduct Λ n (Λ k : ℂ) = 0 := by
  have hprod := hasProd_muntzZeroProduct hpos hsum n (Λ k : ℂ)
  have hzero : ∀ᶠ M in atTop,
      ∏ j ∈ Finset.range M, muntzZeroFactor Λ n j (Λ k : ℂ) = 0 := by
    refine eventually_atTop.mpr ⟨k + 1, fun M hM ↦ ?_⟩
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hM) ?_
    dsimp only [muntzZeroFactor]
    split_ifs with hk
    · exact absurd hk hkn
    · rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hpos k).ne', Complex.ofReal_one,
        one_pow, sub_self]
  exact tendsto_nhds_unique hprod.tendsto_prod_nat
    (tendsto_const_nhds.congr' (hzero.mono fun M hM ↦ hM.symm))

private lemma one_add_sq_le_exp_abs (x : ℝ) : 1 + x ^ 2 ≤ Real.exp |x| := by
  let u : ℝ := |x|
  have hu : 0 ≤ u := abs_nonneg x
  have hexp := Real.sum_le_exp_of_nonneg hu 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hexp
  norm_num [Nat.factorial] at hexp
  have hsq : x ^ 2 = u ^ 2 := (sq_abs x).symm
  have hquad : 0 ≤ u * ((u - 3 / 2) ^ 2 + 15 / 4) := by positivity
  linarith

private lemma norm_muntzZeroFactor_le {Λ : ℕ → ℝ} (n k : ℕ) (w : ℂ) :
    ‖muntzZeroFactor Λ n k w‖ ≤
      (1 + (Λ k)⁻¹ ^ 2 * w.re ^ 2) * (1 + (Λ k)⁻¹ ^ 2 * w.im ^ 2) := by
  dsimp only [muntzZeroFactor]
  split_ifs
  · rw [norm_one]
    nlinarith [sq_nonneg ((Λ k)⁻¹ * w.re), sq_nonneg ((Λ k)⁻¹ * w.im)]
  · have htri : ‖1 - (w * (((Λ k)⁻¹ : ℝ) : ℂ)) ^ 2‖ ≤ 1 + ‖w * (((Λ k)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
      calc ‖1 - (w * (((Λ k)⁻¹ : ℝ) : ℂ)) ^ 2‖
          ≤ ‖(1 : ℂ)‖ + ‖(w * (((Λ k)⁻¹ : ℝ) : ℂ)) ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖w * (((Λ k)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by rw [norm_one, norm_pow]
    have hnorm_sq : ‖w * (((Λ k)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (Λ k)⁻¹ ^ 2 * (w.re ^ 2 + w.im ^ 2) := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
      ring
    rw [hnorm_sq] at htri
    nlinarith [sq_nonneg ((Λ k)⁻¹ ^ 2 * w.re * w.im)]

/-- Uniform horizontal exponential-type and vertical logarithmic-envelope upper bound on
`Complex.muntzZeroProduct Λ n`: for any `α > 0`, there exists `C > 0` independent of `n` and `w`
such that `‖muntzZeroProduct Λ n w‖ ≤ C * Real.exp (α * |w.re| +
Real.logSqEnvelope (fun k ↦ (Λ k)⁻¹) |w.im|)`. -/
theorem norm_muntzZeroProduct_le {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (n : ℕ) (w : ℂ),
      ‖muntzZeroProduct Λ n w‖ ≤
        C * Real.exp (α * |w.re| + Real.logSqEnvelope (fun k : ℕ ↦ (Λ k)⁻¹) |w.im|) := by
  let t : ℕ → ℝ := fun k ↦ (Λ k)⁻¹
  have ht0 : ∀ k : ℕ, 0 ≤ t k := fun k ↦ inv_nonneg.mpr (hpos k).le
  have hsq : Summable (fun k : ℕ ↦ t k ^ 2) := Real.summable_sq_of_nonneg_of_summable ht0 hsum
  have htend : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, t (m + K)) atTop (𝓝 0) :=
    tendsto_sum_nat_add t
  obtain ⟨K, hK⟩ := (htend.eventually_le_const (half_pos hα)).exists
  let δ : ℝ := (α / 2) / ((K : ℝ) + 1)
  have hδ : 0 < δ := div_pos (half_pos hα) (by positivity)
  let C : ℝ := ∏ k ∈ Finset.range K, (1 + (t k / δ) ^ 2)
  have hC : 0 < C := Finset.prod_pos fun k _ ↦ by positivity
  refine ⟨C, hC, fun n w ↦ ?_⟩
  have hprod := hasProd_muntzZeroProduct hpos hsum n w
  have htend_norm : Tendsto (fun M : ℕ ↦ ‖∏ k ∈ Finset.range M, muntzZeroFactor Λ n k w‖)
      atTop (𝓝 ‖muntzZeroProduct Λ n w‖) :=
    (continuous_norm.tendsto _).comp hprod.tendsto_prod_nat
  refine le_of_tendsto htend_norm (Eventually.of_forall fun M ↦ ?_)
  rw [norm_prod]
  have hsplit_im_re :
      (∏ k ∈ Finset.range M, ‖muntzZeroFactor Λ n k w‖) ≤
        (∏ k ∈ Finset.range M, (1 + t k ^ 2 * w.re ^ 2)) *
          (∏ k ∈ Finset.range M, (1 + t k ^ 2 * w.im ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ norm_muntzZeroFactor_le n k w
  have him_le : ∏ k ∈ Finset.range M, (1 + t k ^ 2 * w.im ^ 2) ≤
      Real.exp (Real.logSqEnvelope t |w.im|) := by
    have hlog_eq : ∀ k : ℕ,
        1 + t k ^ 2 * w.im ^ 2 = Real.exp (Real.log (1 + t k ^ 2 * |w.im| ^ 2)) :=
      fun k ↦ by rw [sq_abs, Real.exp_log (by positivity)]
    simp_rw [hlog_eq, ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.logSqEnvelope_def]
    exact (Real.summable_log_one_add_mul_sq hsq |w.im|).sum_le_tsum (Finset.range M)
      fun k _ ↦ Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  let N₀ : ℕ := min M K
  have hre_split : (∏ k ∈ Finset.range M, (1 + t k ^ 2 * w.re ^ 2)) =
      (∏ k ∈ Finset.range N₀, (1 + t k ^ 2 * w.re ^ 2)) *
        (∏ k ∈ Finset.Ico N₀ M, (1 + t k ^ 2 * w.re ^ 2)) :=
    (Finset.prod_range_mul_prod_Ico _ (min_le_left M K)).symm
  have hre_head : ∏ k ∈ Finset.range N₀, (1 + t k ^ 2 * w.re ^ 2) ≤
      C * Real.exp ((α / 2) * |w.re|) := by
    have hfac : ∀ k : ℕ, 1 + t k ^ 2 * w.re ^ 2 ≤ (1 + (t k / δ) ^ 2) * Real.exp (δ * |w.re|) := by
      intro k
      have h1 : 1 ≤ Real.exp (δ * |w.re|) := Real.one_le_exp (mul_nonneg hδ.le (abs_nonneg _))
      have h2 : (δ * w.re) ^ 2 ≤ Real.exp (δ * |w.re|) := by
        have hx := one_add_sq_le_exp_abs (δ * w.re)
        rw [abs_mul, abs_of_pos hδ] at hx
        linarith [sq_nonneg (δ * w.re)]
      have hterm : t k ^ 2 * w.re ^ 2 = (t k / δ) ^ 2 * (δ * w.re) ^ 2 := by
        field_simp [hδ.ne']
      calc 1 + t k ^ 2 * w.re ^ 2 = 1 + (t k / δ) ^ 2 * (δ * w.re) ^ 2 := by rw [hterm]
        _ ≤ Real.exp (δ * |w.re|) + (t k / δ) ^ 2 * Real.exp (δ * |w.re|) := by gcongr
        _ = (1 + (t k / δ) ^ 2) * Real.exp (δ * |w.re|) := by ring
    have hN₀_le_K : N₀ ≤ K := min_le_right M K
    have hsub : ∏ k ∈ Finset.range N₀, (1 + t k ^ 2 * w.re ^ 2) ≤
        (∏ k ∈ Finset.range N₀, (1 + (t k / δ) ^ 2)) * (Real.exp (δ * |w.re|)) ^ N₀ := by
      calc ∏ k ∈ Finset.range N₀, (1 + t k ^ 2 * w.re ^ 2)
          ≤ ∏ k ∈ Finset.range N₀, ((1 + (t k / δ) ^ 2) * Real.exp (δ * |w.re|)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ hfac k
        _ = (∏ k ∈ Finset.range N₀, (1 + (t k / δ) ^ 2)) * (Real.exp (δ * |w.re|)) ^ N₀ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hC_sub : ∏ k ∈ Finset.range N₀, (1 + (t k / δ) ^ 2) ≤ C := by
      dsimp only [C]
      rw [← Finset.prod_range_mul_prod_Ico _ hN₀_le_K]
      refine le_mul_of_one_le_right
        (Finset.prod_nonneg fun _ _ ↦ add_nonneg zero_le_one (sq_nonneg _)) ?_
      simpa using Finset.prod_le_prod₀ (s := Finset.Ico N₀ K)
        (g := fun k : ℕ ↦ 1 + (t k / δ) ^ 2)
        (fun _ _ ↦ zero_le_one) fun k _ ↦ le_add_of_nonneg_right (sq_nonneg (t k / δ))
    have hexp_N₀ : (Real.exp (δ * |w.re|)) ^ N₀ ≤ Real.exp ((α / 2) * |w.re|) := by
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hN₀K : (N₀ : ℝ) * δ ≤ α / 2 := by
        dsimp only [δ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have hle1 : (N₀ : ℝ) ≤ (K : ℝ) + 1 := by
          exact_mod_cast hN₀_le_K.trans (Nat.le_succ K)
        calc (N₀ : ℝ) * (α / 2) ≤ ((K : ℝ) + 1) * (α / 2) :=
              mul_le_mul_of_nonneg_right hle1 (half_pos hα).le
          _ = (α / 2) * ((K : ℝ) + 1) := mul_comm _ _
      nlinarith [abs_nonneg w.re]
    exact hsub.trans (mul_le_mul hC_sub hexp_N₀ (by positivity) hC.le)
  have hre_tail : ∏ k ∈ Finset.Ico N₀ M, (1 + t k ^ 2 * w.re ^ 2) ≤
      Real.exp ((α / 2) * |w.re|) := by
    by_cases hMK : M ≤ K
    · have hN0 : N₀ = M := min_eq_left hMK
      rw [hN0, Finset.Ico_self, Finset.prod_empty]
      exact Real.one_le_exp (mul_nonneg (half_pos hα).le (abs_nonneg _))
    · have hKM : K < M := lt_of_not_ge hMK
      have hN0 : N₀ = K := min_eq_right hKM.le
      rw [hN0]
      have hfac : ∀ k : ℕ, 1 + t k ^ 2 * w.re ^ 2 ≤ Real.exp (t k * |w.re|) := fun k ↦ by
        have hx := one_add_sq_le_exp_abs (t k * w.re)
        rw [mul_pow, abs_mul, abs_of_nonneg (ht0 k)] at hx
        exact hx
      have hsum_tail : ∑ k ∈ Finset.Ico K M, t k ≤ α / 2 := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hsum_shift : Summable (fun m : ℕ ↦ t (m + K)) :=
          (summable_nat_add_iff K).mpr hsum
        have hle := hsum_shift.sum_le_tsum (Finset.range (M - K)) fun m _ ↦ ht0 (m + K)
        have heq : (∑ m ∈ Finset.range (M - K), t (K + m)) =
            ∑ m ∈ Finset.range (M - K), t (m + K) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
        rw [heq]
        exact hle.trans hK
      calc ∏ k ∈ Finset.Ico K M, (1 + t k ^ 2 * w.re ^ 2)
          ≤ ∏ k ∈ Finset.Ico K M, Real.exp (t k * |w.re|) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ hfac k
        _ = Real.exp ((∑ k ∈ Finset.Ico K M, t k) * |w.re|) := by
            rw [← Real.exp_sum, Finset.sum_mul]
        _ ≤ Real.exp ((α / 2) * |w.re|) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_tail (abs_nonneg _))
  calc ∏ k ∈ Finset.range M, ‖muntzZeroFactor Λ n k w‖
      ≤ (∏ k ∈ Finset.range M, (1 + t k ^ 2 * w.re ^ 2)) *
          (∏ k ∈ Finset.range M, (1 + t k ^ 2 * w.im ^ 2)) := hsplit_im_re
    _ ≤ (C * Real.exp ((α / 2) * |w.re|) * Real.exp ((α / 2) * |w.re|)) *
          Real.exp (Real.logSqEnvelope t |w.im|) := by
        rw [hre_split]
        exact mul_le_mul (mul_le_mul hre_head hre_tail (by positivity) (by positivity))
          him_le (by positivity) (by positivity)
    _ = C * (Real.exp ((α / 2) * |w.re|) * Real.exp ((α / 2) * |w.re|) *
          Real.exp (Real.logSqEnvelope t |w.im|)) := by ring
    _ = C * Real.exp (α * |w.re| + Real.logSqEnvelope t |w.im|) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2; ring

end ConvergenceAndUpperBound

section LowerBoundAtSelf

private lemma strictMono_of_step_pos {Λ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k) :
    StrictMono Λ := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  linarith [hsep k]

private lemma sep_add_mul_le {Λ : ℕ → ℝ} {c : ℝ} (hsep : ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k)
    (a d : ℕ) : Λ a + (d : ℝ) * c ≤ Λ (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← Nat.add_assoc]
      linarith [hsep (a + d)]

private lemma one_sub_ge_exp_neg_two {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 0 < 1 - u := by linarith
  rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1]
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by positivity) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  norm_num [Nat.factorial] at hsum
  refine le_trans ((inv_le_iff_one_le_mul₀ h1).mpr ?_) hsum
  have hpoly : (1 + 2 * u + (2 * u) ^ 2 / 2) * (1 - u) = 1 + u * (1 - 2 * u ^ 2) := by ring
  rw [hpoly]
  have hu2_le : 0 ≤ 1 - 2 * u ^ 2 := by nlinarith
  linarith [mul_nonneg hu0 hu2_le]

private lemma nat_pow_le_exp_mul_factorial (a : ℕ) :
    (a : ℝ) ^ a ≤ Real.exp (a : ℝ) * (Nat.factorial a : ℝ) := by
  have hexp := Real.pow_div_factorial_le_exp (a : ℝ) (Nat.cast_nonneg a) a
  have hfac : (0 : ℝ) < (Nat.factorial a : ℝ) := by exact_mod_cast Nat.factorial_pos a
  exact (div_le_iff₀ hfac).mp hexp

private lemma prod_div_factorial_ge_exp {c L δ : ℝ} (hc : 0 < c) (hL : 0 < L) (hδ : 0 ≤ δ)
    (a : ℕ) (ha : (a : ℝ) ≤ 2 * δ * L) :
    Real.exp (-2 * Real.sqrt (8 * Real.exp 1 * δ / c) * L) ≤
      (c / (4 * L)) ^ a * (Nat.factorial a : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, Real.exp_le_one_iff]
    nlinarith [Real.sqrt_nonneg (8 * Real.exp 1 * δ / c)]
  · have ha_real : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    let r : ℝ := c * (a : ℝ) / (4 * Real.exp 1 * L)
    have hr : 0 < r := by positivity
    have hfac := nat_pow_le_exp_mul_factorial a
    have hpow_ge : r ^ a ≤ (c / (4 * L)) ^ a * (Nat.factorial a : ℝ) := by
      have hfac' : (a : ℝ) ^ a * Real.exp (-(a : ℝ)) ≤ (Nat.factorial a : ℝ) := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos (a : ℝ))]
        linarith
      have hpow_exp : (Real.exp (-1)) ^ a = Real.exp (-(a : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      calc r ^ a = (c / (4 * L)) ^ a * ((a : ℝ) ^ a * (Real.exp (-1)) ^ a) := by
              rw [← mul_pow, ← mul_pow]
              congr 1
              dsimp only [r]
              rw [Real.exp_neg]
              field_simp [(Real.exp_pos 1).ne', hL.ne']
        _ = (c / (4 * L)) ^ a * ((a : ℝ) ^ a * Real.exp (-(a : ℝ))) := by rw [hpow_exp]
        _ ≤ (c / (4 * L)) ^ a * (Nat.factorial a : ℝ) :=
            mul_le_mul_of_nonneg_left hfac' (by positivity)
    refine le_trans ?_ hpow_ge
    by_cases hr1 : 1 ≤ r
    · refine le_trans ?_ (one_le_pow₀ hr1)
      rw [Real.exp_le_one_iff]
      nlinarith [Real.sqrt_nonneg (8 * Real.exp 1 * δ / c)]
    · have hr_lt : r < 1 := lt_of_not_ge hr1
      have hlog_inv : Real.log r⁻¹ ≤ 2 * (Real.sqrt r)⁻¹ := by
        have hsr : 0 < (Real.sqrt r)⁻¹ := by positivity
        have hlin := Real.log_le_sub_one_of_pos hsr
        have hsq : r⁻¹ = (Real.sqrt r)⁻¹ ^ 2 := by
          rw [inv_pow, Real.sq_sqrt hr.le]
        rw [hsq, Real.log_pow]
        push_cast
        linarith
      have hmul_log : -(a : ℝ) * Real.log r ≤ 2 * Real.sqrt (8 * Real.exp 1 * δ / c) * L := by
        have h1 : -(a : ℝ) * Real.log r = (a : ℝ) * Real.log r⁻¹ := by
          rw [Real.log_inv]; ring
        have h2 : (a : ℝ) * (Real.sqrt r)⁻¹ ≤ Real.sqrt (8 * Real.exp 1 * δ / c) * L := by
          rw [← Real.sqrt_sq ha_real.le, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
          have harg : (a : ℝ) ^ 2 * r⁻¹ ≤ (8 * Real.exp 1 * δ / c) * L ^ 2 := by
            have heq : (a : ℝ) ^ 2 * r⁻¹ = (4 * Real.exp 1 / c) * (a : ℝ) * L := by
              dsimp only [r]
              field_simp [hc.ne', hL.ne', (Real.exp_pos 1).ne']
            rw [heq]
            have hle : (4 * Real.exp 1 / c) * (a : ℝ) * L ≤
                (4 * Real.exp 1 / c) * (2 * δ * L) * L := by
              have hc4 : 0 ≤ 4 * Real.exp 1 / c := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hc4) hL.le
            exact hle.trans_eq (by ring)
          calc Real.sqrt ((a : ℝ) ^ 2 * r⁻¹)
              ≤ Real.sqrt ((8 * Real.exp 1 * δ / c) * L ^ 2) := Real.sqrt_le_sqrt harg
            _ = Real.sqrt (8 * Real.exp 1 * δ / c) * L := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
        rw [h1]
        calc (a : ℝ) * Real.log r⁻¹ ≤ (a : ℝ) * (2 * (Real.sqrt r)⁻¹) :=
              mul_le_mul_of_nonneg_left hlog_inv ha_real.le
          _ = 2 * ((a : ℝ) * (Real.sqrt r)⁻¹) := by ring
          _ ≤ 2 * (Real.sqrt (8 * Real.exp 1 * δ / c) * L) :=
              mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 2 * Real.sqrt (8 * Real.exp 1 * δ / c) * L := by ring
      rw [← Real.rpow_natCast r a, Real.rpow_def_of_pos hr]
      exact Real.exp_le_exp.mpr (by linarith)

/-- For every fixed `n : ℕ`, `Complex.muntzZeroProduct Λ n (Λ n : ℂ)` has strictly positive norm
when `Λ` is positive, uniformly separated, and reciprocal-summable. -/
theorem norm_muntzZeroProduct_self_pos {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) (n : ℕ) :
    0 < ‖muntzZeroProduct Λ n (Λ n : ℂ)‖ := by
  have hmono : StrictMono Λ := strictMono_of_step_pos hc hsep
  have hsq : Summable (fun k : ℕ ↦ (Λ k)⁻¹ ^ 2) :=
    Real.summable_sq_of_nonneg_of_summable (fun k ↦ inv_nonneg.mpr (hpos k).le) hsum
  have htend_lam : Tendsto Λ atTop atTop := by
    have hlow : ∀ k : ℕ, Λ 0 + (k : ℝ) * c ≤ Λ k := fun k ↦ by
      simpa using sep_add_mul_le hsep 0 k
    exact tendsto_atTop_mono hlow
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hc))
  obtain ⟨K₀, hK₀⟩ := (htend_lam.eventually_gt_atTop (2 * Λ n)).exists
  let K : ℕ := max (n + 1) K₀
  have hKn : n < K := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  have hK_ge : ∀ k : ℕ, K ≤ k → 2 * Λ n ≤ Λ k := fun k hk ↦ by
    have hk0 : K₀ ≤ k := (le_max_right _ _).trans hk
    exact (hK₀.trans_le (hmono.monotone hk0)).le
  let P : ℝ := ∏ k ∈ Finset.range K, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖
  have hP : 0 < P := by
    refine Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr ?_
    dsimp only [muntzZeroFactor]
    split_ifs with hkn
    · exact one_ne_zero
    · intro h0
      have hsq_eq : (((Λ n : ℝ) * (Λ k)⁻¹ : ℝ) : ℂ) ^ 2 = 1 := by
        have hsub := sub_eq_zero.mp h0
        simpa [Complex.ofReal_mul] using hsub.symm
      have hsq_r : (Λ n * (Λ k)⁻¹) ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsq_eq)
      have hpos_prod : 0 < Λ n * (Λ k)⁻¹ := mul_pos (hpos n) (inv_pos.mpr (hpos k))
      have heq1 : Λ n * (Λ k)⁻¹ = 1 := (sq_eq_one_iff.mp hsq_r).resolve_right (by linarith)
      have heqΛ : Λ n = Λ k := by
        calc Λ n = (Λ n * (Λ k)⁻¹) * Λ k := by rw [mul_assoc, inv_mul_cancel₀ (hpos k).ne', mul_one]
          _ = 1 * Λ k := by rw [heq1]
          _ = Λ k := one_mul _
      exact hkn (hmono.injective heqΛ.symm)
  let tailExp : ℝ := Real.exp (-2 * Λ n ^ 2 * ∑' k : ℕ, (Λ k)⁻¹ ^ 2)
  have hlow : P * tailExp ≤ ‖muntzZeroProduct Λ n (Λ n : ℂ)‖ := by
    have hprod := hasProd_muntzZeroProduct hpos hsum n (Λ n : ℂ)
    have htend : Tendsto (fun M : ℕ ↦ ‖∏ k ∈ Finset.range M, muntzZeroFactor Λ n k (Λ n : ℂ)‖)
        atTop (𝓝 ‖muntzZeroProduct Λ n (Λ n : ℂ)‖) :=
      (continuous_norm.tendsto _).comp hprod.tendsto_prod_nat
    refine ge_of_tendsto htend (eventually_atTop.mpr ⟨K, fun M hM ↦ ?_⟩)
    rw [norm_prod, ← Finset.prod_range_mul_prod_Ico _ hM]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    have hfac : ∀ k ∈ Finset.Ico K M,
        Real.exp (-2 * Λ n ^ 2 * (Λ k)⁻¹ ^ 2) ≤ ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
      intro k hk
      have hk_ge : K ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k ≠ n := (lt_of_lt_of_le hKn hk_ge).ne'
      have hu0 : 0 ≤ (Λ n * (Λ k)⁻¹) ^ 2 := sq_nonneg _
      have hu2 : (Λ n * (Λ k)⁻¹) ^ 2 ≤ 1 / 2 := by
        have h0 : 0 ≤ Λ n * (Λ k)⁻¹ := mul_nonneg (hpos n).le (inv_nonneg.mpr (hpos k).le)
        have hle12 : Λ n * (Λ k)⁻¹ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (hpos k)]
          linarith [hK_ge k hk_ge]
        nlinarith
      have h1sub : Real.exp (-2 * (Λ n * (Λ k)⁻¹) ^ 2) ≤ 1 - (Λ n * (Λ k)⁻¹) ^ 2 :=
        one_sub_ge_exp_neg_two hu0 hu2
      have hnorm_eq : ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ = 1 - (Λ n * (Λ k)⁻¹) ^ 2 := by
        have hnonneg : 0 ≤ 1 - (Λ n * (Λ k)⁻¹) ^ 2 := by linarith
        have hcast : muntzZeroFactor Λ n k (Λ n : ℂ) = ((1 - (Λ n * (Λ k)⁻¹) ^ 2 : ℝ) : ℂ) := by
          simp [muntzZeroFactor, hkn]
        rw [hcast, Complex.norm_of_nonneg hnonneg]
      rw [hnorm_eq]
      calc Real.exp (-2 * Λ n ^ 2 * (Λ k)⁻¹ ^ 2)
          = Real.exp (-2 * (Λ n * (Λ k)⁻¹) ^ 2) := by congr 1; ring
        _ ≤ 1 - (Λ n * (Λ k)⁻¹) ^ 2 := h1sub
    have hsum_le : ∑ k ∈ Finset.Ico K M, (Λ k)⁻¹ ^ 2 ≤ ∑' k : ℕ, (Λ k)⁻¹ ^ 2 :=
      hsq.sum_le_tsum (Finset.Ico K M) fun k _ ↦ sq_nonneg _
    calc tailExp = Real.exp (-2 * Λ n ^ 2 * ∑' k : ℕ, (Λ k)⁻¹ ^ 2) := rfl
      _ ≤ Real.exp (-2 * Λ n ^ 2 * ∑ k ∈ Finset.Ico K M, (Λ k)⁻¹ ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [sq_nonneg (Λ n)]
      _ = ∏ k ∈ Finset.Ico K M, Real.exp (-2 * Λ n ^ 2 * (Λ k)⁻¹ ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ ∏ k ∈ Finset.Ico K M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac
  exact lt_of_lt_of_le (mul_pos hP (Real.exp_pos _)) hlow

/-- **Luxemburg--Korevaar exponential lower bound at the excluded mode**: if `Λ` is positive,
uniformly separated (`c ≤ Λ (k + 1) - Λ k`), and reciprocal-summable, then for every `η > 0`
there exists `c_η > 0` independent of `n` such that
`c_η * Real.exp (-η * Λ n) ≤ ‖Complex.muntzZeroProduct Λ n (Λ n : ℂ)‖` for all `n : ℕ`. -/
theorem norm_muntzZeroProduct_self_ge {Λ : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < Λ k)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ k : ℕ, c ≤ Λ (k + 1) - Λ k)
    (hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹)) {η : ℝ} (hη : 0 < η) :
    ∃ c₀ > 0, ∀ n : ℕ, c₀ * Real.exp (-η * Λ n) ≤ ‖muntzZeroProduct Λ n (Λ n : ℂ)‖ := by
  have hmono : StrictMono Λ := strictMono_of_step_pos hc hsep
  let δ : ℝ := min (η / 2) ((η / 8) ^ 2 * c / (8 * Real.exp 1))
  have hδ : 0 < δ := lt_min (half_pos hη) (by positivity)
  have hδ_eta : δ + 4 * Real.sqrt (8 * Real.exp 1 * δ / c) ≤ η := by
    have h1 : δ ≤ η / 2 := min_le_left _ _
    have h2 : 8 * Real.exp 1 * δ / c ≤ (η / 8) ^ 2 := by
      have hle := min_le_right (η / 2) ((η / 8) ^ 2 * c / (8 * Real.exp 1))
      rw [div_le_iff₀ hc]
      have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8 * Real.exp 1)
      have heq : 8 * Real.exp 1 * ((η / 8) ^ 2 * c / (8 * Real.exp 1)) = (η / 8) ^ 2 * c := by
        field_simp [(Real.exp_pos 1).ne']
      linarith
    have h3 : Real.sqrt (8 * Real.exp 1 * δ / c) ≤ η / 8 := by
      calc Real.sqrt (8 * Real.exp 1 * δ / c)
          ≤ Real.sqrt ((η / 8) ^ 2) := Real.sqrt_le_sqrt h2
        _ = η / 8 := Real.sqrt_sq (by linarith)
    linarith
  have htend_tail : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, (Λ (m + K))⁻¹) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun k ↦ (Λ k)⁻¹)
  obtain ⟨K, hK⟩ := (htend_tail.eventually_le_const hδ).exists
  have hsum_shift : Summable (fun m : ℕ ↦ (Λ (m + K))⁻¹) :=
    (summable_nat_add_iff K).mpr hsum
  have h_asymp : ∀ n : ℕ, 2 * Λ K < Λ n →
      Real.exp (-η * Λ n) ≤ ‖muntzZeroProduct Λ n (Λ n : ℂ)‖ := by
    intro n hn_gt
    have hKn : K < n := hmono.lt_iff_lt.mp (lt_of_le_of_lt (by linarith [hpos K]) hn_gt)
    have htend_lam : Tendsto Λ atTop atTop := by
      have hlow : ∀ k : ℕ, Λ 0 + (k : ℝ) * c ≤ Λ k := fun k ↦ by
        simpa using sep_add_mul_le hsep 0 k
      exact tendsto_atTop_mono hlow
        (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hc))
    have hex_top : ∃ m : ℕ, 2 * Λ n < Λ m := (htend_lam.eventually_gt_atTop (2 * Λ n)).exists
    classical
    let m_top : ℕ := Nat.find hex_top
    have hm_top_gt : 2 * Λ n < Λ m_top := Nat.find_spec hex_top
    have hm_top_lt : n < m_top := hmono.lt_iff_lt.mp (by linarith [hpos n])
    have hm_top_le : ∀ k : ℕ, k < m_top → Λ k ≤ 2 * Λ n := fun k hk ↦
      le_of_not_gt (Nat.find_min hex_top hk)
    have hprod := hasProd_muntzZeroProduct hpos hsum n (Λ n : ℂ)
    have htend_norm : Tendsto
        (fun M : ℕ ↦ ‖∏ k ∈ Finset.range M, muntzZeroFactor Λ n k (Λ n : ℂ)‖)
        atTop (𝓝 ‖muntzZeroProduct Λ n (Λ n : ℂ)‖) :=
      (continuous_norm.tendsto _).comp hprod.tendsto_prod_nat
    refine ge_of_tendsto htend_norm (eventually_atTop.mpr ⟨m_top, fun M hM ↦ ?_⟩)
    rw [norm_prod]
    have hsplit : ∏ k ∈ Finset.range M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ =
        (∏ k ∈ Finset.range K, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
        (∏ k ∈ Finset.Ico K n, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
        ‖muntzZeroFactor Λ n n (Λ n : ℂ)‖ *
        (∏ k ∈ Finset.Ico (n + 1) m_top, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
        (∏ k ∈ Finset.Ico m_top M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) := by
      have h1 : ∏ k ∈ Finset.range M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ =
          (∏ k ∈ Finset.range m_top, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
            (∏ k ∈ Finset.Ico m_top M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) :=
        (Finset.prod_range_mul_prod_Ico _ hM).symm
      have h2 : ∏ k ∈ Finset.range m_top, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ =
          (∏ k ∈ Finset.range (n + 1), ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
            (∏ k ∈ Finset.Ico (n + 1) m_top, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) :=
        (Finset.prod_range_mul_prod_Ico _ hm_top_lt).symm
      have h3 : ∏ k ∈ Finset.range (n + 1), ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ =
          (∏ k ∈ Finset.range n, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
            ‖muntzZeroFactor Λ n n (Λ n : ℂ)‖ :=
        Finset.prod_range_succ _ n
      have h4 : ∏ k ∈ Finset.range n, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ =
          (∏ k ∈ Finset.range K, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
            (∏ k ∈ Finset.Ico K n, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) :=
        (Finset.prod_range_mul_prod_Ico _ hKn.le).symm
      rw [h1, h2, h3, h4]
    have hp_head : 1 ≤ ∏ k ∈ Finset.range K, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
      calc (1 : ℝ) = ∏ _k ∈ Finset.range K, (1 : ℝ) := by simp
        _ ≤ ∏ k ∈ Finset.range K, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun k hk ↦ ?_
            have hk_lt : k < K := Finset.mem_range.mp hk
            have hkn : k ≠ n := (hk_lt.trans hKn).ne
            have hLk : Λ k ≤ Λ K := hmono.monotone hk_lt.le
            have hratio : 2 < Λ n * (Λ k)⁻¹ := by
              rw [← div_eq_mul_inv, lt_div_iff₀ (hpos k)]
              linarith
            have hneg_val : 1 ≤ (Λ n * (Λ k)⁻¹) ^ 2 - 1 := by nlinarith
            have hcast : muntzZeroFactor Λ n k (Λ n : ℂ) =
                ((-((Λ n * (Λ k)⁻¹) ^ 2 - 1) : ℝ) : ℂ) := by
              simp only [muntzZeroFactor, hkn, ↓reduceIte, Complex.ofReal_neg,
                Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_one]
              ring
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
            exact hneg_val
    have hp_self : ‖muntzZeroFactor Λ n n (Λ n : ℂ)‖ = 1 := by
      simp [muntzZeroFactor]
    let d₁ : ℕ := n - K
    have hd₁_card : (d₁ : ℝ) ≤ 2 * δ * Λ n := by
      have hsum_ico : ∑ k ∈ Finset.Ico K n, (Λ k)⁻¹ ≤ δ := by
        rw [Finset.sum_Ico_eq_sum_range]
        have heq : (∑ m ∈ Finset.range d₁, (Λ (K + m))⁻¹) =
            ∑ m ∈ Finset.range d₁, (Λ (m + K))⁻¹ :=
          Finset.sum_congr rfl fun m _ ↦ by rw [add_comm]
        rw [heq]
        exact (hsum_shift.sum_le_tsum (Finset.range d₁)
          fun m _ ↦ inv_nonneg.mpr (hpos _).le).trans hK
      have hinv_low : ∀ k ∈ Finset.Ico K n, (2 * Λ n)⁻¹ ≤ (Λ k)⁻¹ := fun k hk ↦ by
        have hk_n : k < n := (Finset.mem_Ico.mp hk).2
        rw [inv_le_inv₀ (by linarith [hpos n]) (hpos k)]
        linarith [(hmono hk_n).le, hpos n]
      have hle_sum : (d₁ : ℝ) * (2 * Λ n)⁻¹ ≤ ∑ k ∈ Finset.Ico K n, (Λ k)⁻¹ := by
        calc (d₁ : ℝ) * (2 * Λ n)⁻¹ = ∑ _k ∈ Finset.Ico K n, (2 * Λ n)⁻¹ := by
              simp [d₁]
          _ ≤ ∑ k ∈ Finset.Ico K n, (Λ k)⁻¹ := Finset.sum_le_sum hinv_low
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [hpos n])] at hle_sum
      nlinarith [hpos n]
    have hp_left : Real.exp (-2 * Real.sqrt (8 * Real.exp 1 * δ / c) * Λ n) ≤
        ∏ k ∈ Finset.Ico K n, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
      have hfac_low : ∀ k ∈ Finset.Ico K n,
          c * ((n - k : ℕ) : ℝ) / (4 * Λ n) ≤ ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
        intro k hk
        have hkn : k < n := (Finset.mem_Ico.mp hk).2
        have hcast : muntzZeroFactor Λ n k (Λ n : ℂ) = ((1 - (Λ n * (Λ k)⁻¹) ^ 2 : ℝ) : ℂ) := by
          simp [muntzZeroFactor, hkn.ne]
        have hLk_lt : Λ k < Λ n := hmono hkn
        have hpos_val : ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ = (Λ n * (Λ k)⁻¹) ^ 2 - 1 := by
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, ← abs_neg]
          have hnonneg : 0 ≤ (Λ n * (Λ k)⁻¹) ^ 2 - 1 := by
            have h1 : 1 < Λ n * (Λ k)⁻¹ := by
              rw [← div_eq_mul_inv, one_lt_div (hpos k)]; exact hLk_lt
            nlinarith
          rw [show -(1 - (Λ n * (Λ k)⁻¹) ^ 2) = (Λ n * (Λ k)⁻¹) ^ 2 - 1 by ring,
            abs_of_nonneg hnonneg]
        rw [hpos_val]
        have hdiff_sep : c * ((n - k : ℕ) : ℝ) ≤ Λ n - Λ k := by
          have hadd := sep_add_mul_le hsep k (n - k)
          rw [Nat.add_sub_cancel' hkn.le] at hadd
          linarith
        have hid : (Λ n * (Λ k)⁻¹) ^ 2 - 1 = (Λ n - Λ k) * (Λ n + Λ k) / (Λ k) ^ 2 := by
          field_simp [(hpos k).ne']; ring
        rw [hid]
        have hden : (Λ k) ^ 2 ≤ (2 * Λ n) ^ 2 :=
          pow_le_pow_left₀ (hpos k).le (by linarith [hLk_lt, hpos n]) 2
        have hsum_ge : Λ n ≤ Λ n + Λ k := by linarith [hpos k]
        calc c * ((n - k : ℕ) : ℝ) / (4 * Λ n)
            = c * ((n - k : ℕ) : ℝ) * Λ n / (2 * Λ n) ^ 2 := by
              field_simp [(hpos n).ne']; ring
          _ ≤ (Λ n - Λ k) * (Λ n + Λ k) / (2 * Λ n) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hdiff_sep hsum_ge (hpos n).le (by linarith)) (by positivity)
          _ ≤ (Λ n - Λ k) * (Λ n + Λ k) / (Λ k) ^ 2 :=
              div_le_div_of_nonneg_left
                (mul_nonneg (by linarith) (by linarith [hpos n, hpos k]))
                (sq_pos_of_pos (hpos k)) hden
      have hprod_ge : ∏ k ∈ Finset.Ico K n, (c * ((n - k : ℕ) : ℝ) / (4 * Λ n)) ≤
          ∏ k ∈ Finset.Ico K n, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ div_nonneg (mul_nonneg hc.le (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (hpos n).le))
          hfac_low
      have hreindex : (∏ k ∈ Finset.Ico K n, (c * ((n - k : ℕ) : ℝ) / (4 * Λ n))) =
          (c / (4 * Λ n)) ^ d₁ * (Nat.factorial d₁ : ℝ) := by
        have hbij : ∏ k ∈ Finset.Ico K n, ((n - k : ℕ) : ℝ) =
            ∏ j ∈ Finset.Ico 1 (d₁ + 1), (j : ℝ) := by
          refine Finset.prod_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
            (fun j hj ↦ ?_) fun _ _ ↦ rfl
          · have hk' := Finset.mem_Ico.mp hk
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · have hk₁' := Finset.mem_Ico.mp hk₁
            have hk₂' := Finset.mem_Ico.mp hk₂
            omega
          · have hj' := Finset.mem_Ico.mp hj
            exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        have hfac : (∏ j ∈ Finset.Ico 1 (d₁ + 1), (j : ℝ)) = (Nat.factorial d₁ : ℝ) := by
          have h := congrArg (Nat.cast (R := ℝ)) (Finset.prod_Ico_id_eq_factorial d₁)
          simpa only [Nat.cast_prod] using h
        have hsep_fac : (∏ k ∈ Finset.Ico K n, (c * ((n - k : ℕ) : ℝ) / (4 * Λ n))) =
            (c / (4 * Λ n)) ^ d₁ * ∏ k ∈ Finset.Ico K n, ((n - k : ℕ) : ℝ) := by
          have heq : ∀ k : ℕ, c * ((n - k : ℕ) : ℝ) / (4 * Λ n) =
              (c / (4 * Λ n)) * ((n - k : ℕ) : ℝ) := fun k ↦ by ring
          simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
          rfl
        rw [hsep_fac, hbij, hfac]
      exact (prod_div_factorial_ge_exp hc (hpos n) hδ.le d₁ hd₁_card).trans
        (hreindex ▸ hprod_ge)
    let d₂ : ℕ := m_top - (n + 1)
    have hd₂_card : (d₂ : ℝ) ≤ 2 * δ * Λ n := by
      have hsum_ico : ∑ k ∈ Finset.Ico (n + 1) m_top, (Λ k)⁻¹ ≤ δ := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hle := hsum_shift.sum_le_tsum (Finset.Ico (n + 1 - K) (m_top - K))
          fun m _ ↦ inv_nonneg.mpr (hpos _).le
        have heq : (∑ m ∈ Finset.range d₂, (Λ (n + 1 + m))⁻¹) =
            ∑ m ∈ Finset.Ico (n + 1 - K) (m_top - K), (Λ (m + K))⁻¹ := by
          refine Finset.sum_bij (fun m _ ↦ n + 1 + m - K) (fun m hm ↦ ?_)
            (fun m₁ _ m₂ _ heq ↦ by omega) (fun k hk ↦ ?_) fun m _ ↦ ?_
          · have hm' := Finset.mem_range.mp hm
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · have hk' := Finset.mem_Ico.mp hk
            exact ⟨k + K - (n + 1), Finset.mem_range.mpr (by omega), by omega⟩
          · congr 2; omega
        rw [heq]
        exact hle.trans hK
      have hinv_low : ∀ k ∈ Finset.Ico (n + 1) m_top, (2 * Λ n)⁻¹ ≤ (Λ k)⁻¹ := fun k hk ↦ by
        have hk_top : k < m_top := (Finset.mem_Ico.mp hk).2
        rw [inv_le_inv₀ (by linarith [hpos n]) (hpos k)]
        exact hm_top_le k hk_top
      have hle_sum : (d₂ : ℝ) * (2 * Λ n)⁻¹ ≤ ∑ k ∈ Finset.Ico (n + 1) m_top, (Λ k)⁻¹ := by
        calc (d₂ : ℝ) * (2 * Λ n)⁻¹ = ∑ _k ∈ Finset.Ico (n + 1) m_top, (2 * Λ n)⁻¹ := by
              simp [d₂]
          _ ≤ ∑ k ∈ Finset.Ico (n + 1) m_top, (Λ k)⁻¹ := Finset.sum_le_sum hinv_low
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith [hpos n])] at hle_sum
      nlinarith [hpos n]
    have hp_right : Real.exp (-2 * Real.sqrt (8 * Real.exp 1 * δ / c) * Λ n) ≤
        ∏ k ∈ Finset.Ico (n + 1) m_top, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
      have hfac_low : ∀ k ∈ Finset.Ico (n + 1) m_top,
          c * ((k - n : ℕ) : ℝ) / (4 * Λ n) ≤ ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
        intro k hk
        have hnk : n < k := (Finset.mem_Ico.mp hk).1
        have hkt : k < m_top := (Finset.mem_Ico.mp hk).2
        have hcast : muntzZeroFactor Λ n k (Λ n : ℂ) = ((1 - (Λ n * (Λ k)⁻¹) ^ 2 : ℝ) : ℂ) := by
          simp [muntzZeroFactor, hnk.ne']
        have hLk_gt : Λ n < Λ k := hmono hnk
        have hLk_le : Λ k ≤ 2 * Λ n := hm_top_le k hkt
        have hpos_val : ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ = 1 - (Λ n * (Λ k)⁻¹) ^ 2 := by
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          have hlt1 : Λ n * (Λ k)⁻¹ < 1 := by
            rw [← div_eq_mul_inv, div_lt_one (hpos k)]; exact hLk_gt
          nlinarith [mul_nonneg (hpos n).le (inv_nonneg.mpr (hpos k).le)]
        rw [hpos_val]
        have hdiff_sep : c * ((k - n : ℕ) : ℝ) ≤ Λ k - Λ n := by
          have hadd := sep_add_mul_le hsep n (k - n)
          rw [Nat.add_sub_cancel' hnk.le] at hadd
          linarith
        have hid : 1 - (Λ n * (Λ k)⁻¹) ^ 2 = (Λ k - Λ n) * (Λ k + Λ n) / (Λ k) ^ 2 := by
          field_simp [(hpos k).ne']; ring
        rw [hid]
        have hden : (Λ k) ^ 2 ≤ (2 * Λ n) ^ 2 := pow_le_pow_left₀ (hpos k).le hLk_le 2
        have hsum_ge : Λ n ≤ Λ k + Λ n := by linarith [hpos k]
        calc c * ((k - n : ℕ) : ℝ) / (4 * Λ n)
            = c * ((k - n : ℕ) : ℝ) * Λ n / (2 * Λ n) ^ 2 := by
              field_simp [(hpos n).ne']; ring
          _ ≤ (Λ k - Λ n) * (Λ k + Λ n) / (2 * Λ n) ^ 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hdiff_sep hsum_ge (hpos n).le (by linarith)) (by positivity)
          _ ≤ (Λ k - Λ n) * (Λ k + Λ n) / (Λ k) ^ 2 :=
              div_le_div_of_nonneg_left
                (mul_nonneg (by linarith) (by linarith [hpos n, hpos k]))
                (sq_pos_of_pos (hpos k)) hden
      have hprod_ge : ∏ k ∈ Finset.Ico (n + 1) m_top, (c * ((k - n : ℕ) : ℝ) / (4 * Λ n)) ≤
          ∏ k ∈ Finset.Ico (n + 1) m_top, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ div_nonneg (mul_nonneg hc.le (Nat.cast_nonneg _))
            (mul_nonneg (by norm_num) (hpos n).le))
          hfac_low
      have hreindex : (∏ k ∈ Finset.Ico (n + 1) m_top, (c * ((k - n : ℕ) : ℝ) / (4 * Λ n))) =
          (c / (4 * Λ n)) ^ d₂ * (Nat.factorial d₂ : ℝ) := by
        have hbij : ∏ k ∈ Finset.Ico (n + 1) m_top, ((k - n : ℕ) : ℝ) =
            ∏ j ∈ Finset.Ico 1 (d₂ + 1), (j : ℝ) := by
          refine Finset.prod_bij (fun k _ ↦ k - n) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
            (fun j hj ↦ ?_) fun _ _ ↦ rfl
          · have hk' := Finset.mem_Ico.mp hk
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · have hk₁' := Finset.mem_Ico.mp hk₁
            have hk₂' := Finset.mem_Ico.mp hk₂
            omega
          · have hj' := Finset.mem_Ico.mp hj
            exact ⟨n + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        have hfac : (∏ j ∈ Finset.Ico 1 (d₂ + 1), (j : ℝ)) = (Nat.factorial d₂ : ℝ) := by
          have h := congrArg (Nat.cast (R := ℝ)) (Finset.prod_Ico_id_eq_factorial d₂)
          simpa only [Nat.cast_prod] using h
        have hsep_fac : (∏ k ∈ Finset.Ico (n + 1) m_top, (c * ((k - n : ℕ) : ℝ) / (4 * Λ n))) =
            (c / (4 * Λ n)) ^ d₂ * ∏ k ∈ Finset.Ico (n + 1) m_top, ((k - n : ℕ) : ℝ) := by
          have heq : ∀ k : ℕ, c * ((k - n : ℕ) : ℝ) / (4 * Λ n) =
              (c / (4 * Λ n)) * ((k - n : ℕ) : ℝ) := fun k ↦ by ring
          simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
          rfl
        rw [hsep_fac, hbij, hfac]
      exact (prod_div_factorial_ge_exp hc (hpos n) hδ.le d₂ hd₂_card).trans
        (hreindex ▸ hprod_ge)
    have hp_tail : Real.exp (-δ * Λ n) ≤
        ∏ k ∈ Finset.Ico m_top M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
      have hfac_low : ∀ k ∈ Finset.Ico m_top M,
          Real.exp (-Λ n * (Λ k)⁻¹) ≤ ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := by
        intro k hk
        have hmk : m_top ≤ k := (Finset.mem_Ico.mp hk).1
        have hnk : n < k := hm_top_lt.trans_le hmk
        have hLk_gt : 2 * Λ n < Λ k := hm_top_gt.trans_le (hmono.monotone hmk)
        have hu0 : 0 ≤ (Λ n * (Λ k)⁻¹) ^ 2 := sq_nonneg _
        have hu2 : (Λ n * (Λ k)⁻¹) ^ 2 ≤ 1 / 2 := by
          have h0 : 0 ≤ Λ n * (Λ k)⁻¹ := mul_nonneg (hpos n).le (inv_nonneg.mpr (hpos k).le)
          have h1 : Λ n * (Λ k)⁻¹ ≤ 1 / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (hpos k)]; linarith
          nlinarith
        have h1sub : Real.exp (-2 * (Λ n * (Λ k)⁻¹) ^ 2) ≤ 1 - (Λ n * (Λ k)⁻¹) ^ 2 :=
          one_sub_ge_exp_neg_two hu0 hu2
        have hnorm_eq : ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ = 1 - (Λ n * (Λ k)⁻¹) ^ 2 := by
          have hcast : muntzZeroFactor Λ n k (Λ n : ℂ) = ((1 - (Λ n * (Λ k)⁻¹) ^ 2 : ℝ) : ℂ) := by
            simp [muntzZeroFactor, hnk.ne']
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
        rw [hnorm_eq]
        have hexp_le : -Λ n * (Λ k)⁻¹ ≤ -2 * (Λ n * (Λ k)⁻¹) ^ 2 := by
          have hhalf : Λ n * (Λ k)⁻¹ ≤ 1 / 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (hpos k)]; linarith
          nlinarith [mul_nonneg (hpos n).le (inv_nonneg.mpr (hpos k).le)]
        exact (Real.exp_le_exp.mpr hexp_le).trans h1sub
      have hsum_ico : ∑ k ∈ Finset.Ico m_top M, (Λ k)⁻¹ ≤ δ := by
        have hmK : K < m_top := hKn.trans hm_top_lt
        rw [Finset.sum_Ico_eq_sum_range]
        have hle := hsum_shift.sum_le_tsum (Finset.Ico (m_top - K) (M - K))
          fun m _ ↦ inv_nonneg.mpr (hpos _).le
        have heq : (∑ m ∈ Finset.range (M - m_top), (Λ (m_top + m))⁻¹) =
            ∑ m ∈ Finset.Ico (m_top - K) (M - K), (Λ (m + K))⁻¹ := by
          refine Finset.sum_bij (fun m _ ↦ m_top + m - K) (fun m hm ↦ ?_)
            (fun m₁ _ m₂ _ heq ↦ by omega) (fun k hk ↦ ?_) fun m _ ↦ ?_
          · have hm' := Finset.mem_range.mp hm
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · have hk' := Finset.mem_Ico.mp hk
            exact ⟨k + K - m_top, Finset.mem_range.mpr (by omega), by omega⟩
          · congr 2; omega
        rw [heq]
        exact hle.trans hK
      calc Real.exp (-δ * Λ n)
          ≤ Real.exp (-(∑ k ∈ Finset.Ico m_top M, (Λ k)⁻¹) * Λ n) :=
            Real.exp_le_exp.mpr (by nlinarith [hpos n])
        _ = Real.exp ((-Λ n) * ∑ k ∈ Finset.Ico m_top M, (Λ k)⁻¹) := by congr 1; ring
        _ = ∏ k ∈ Finset.Ico m_top M, Real.exp (-Λ n * (Λ k)⁻¹) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ ≤ ∏ k ∈ Finset.Ico m_top M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac_low
    calc Real.exp (-η * Λ n)
        ≤ Real.exp (-(δ + 4 * Real.sqrt (8 * Real.exp 1 * δ / c)) * Λ n) :=
          Real.exp_le_exp.mpr (by nlinarith [hpos n])
      _ = 1 * Real.exp (-2 * Real.sqrt (8 * Real.exp 1 * δ / c) * Λ n) * 1 *
            Real.exp (-2 * Real.sqrt (8 * Real.exp 1 * δ / c) * Λ n) *
            Real.exp (-δ * Λ n) := by
          rw [mul_one, one_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ ≤ (∏ k ∈ Finset.range K, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
          (∏ k ∈ Finset.Ico K n, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
          ‖muntzZeroFactor Λ n n (Λ n : ℂ)‖ *
          (∏ k ∈ Finset.Ico (n + 1) m_top, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) *
          (∏ k ∈ Finset.Ico m_top M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖) := by
          gcongr
          rw [hp_self]
      _ = ∏ k ∈ Finset.range M, ‖muntzZeroFactor Λ n k (Λ n : ℂ)‖ := hsplit.symm
  have htend_lam : Tendsto Λ atTop atTop := by
    have hlow : ∀ k : ℕ, Λ 0 + (k : ℝ) * c ≤ Λ k := fun k ↦ by
      simpa using sep_add_mul_le hsep 0 k
    exact tendsto_atTop_mono hlow
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hc))
  obtain ⟨N₀, hN₀⟩ := (htend_lam.eventually_gt_atTop (2 * Λ K)).exists
  let S₀ : Finset ℝ := (Finset.range (N₀ + 1)).image
    fun n : ℕ ↦ ‖muntzZeroProduct Λ n (Λ n : ℂ)‖ * Real.exp (η * Λ n)
  have hS₀_ne : S₀.Nonempty := ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _),
    rfl⟩⟩
  let c₀ : ℝ := min 1 (S₀.min' hS₀_ne)
  have hc₀ : 0 < c₀ := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy
    exact mul_pos (norm_muntzZeroProduct_self_pos hpos hc hsep hsum n) (Real.exp_pos _)
  refine ⟨c₀, hc₀, fun n ↦ ?_⟩
  by_cases hn : n ≤ N₀
  · have hmem : ‖muntzZeroProduct Λ n (Λ n : ℂ)‖ * Real.exp (η * Λ n) ∈ S₀ :=
      Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
    have hc₀_le : c₀ ≤ ‖muntzZeroProduct Λ n (Λ n : ℂ)‖ * Real.exp (η * Λ n) :=
      (min_le_right 1 _).trans (Finset.min'_le S₀ _ hmem)
    have hmul := mul_le_mul_of_nonneg_right hc₀_le (Real.exp_pos (-η * Λ n)).le
    rwa [mul_assoc, ← Real.exp_add, show η * Λ n + -η * Λ n = 0 by ring, Real.exp_zero,
      mul_one] at hmul
  · have hn_ge : N₀ ≤ n := (Nat.lt_of_not_ge hn).le
    have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_right hc₀_le1 (Real.exp_pos (-η * Λ n)).le
    rw [one_mul] at h1
    exact h1.trans (h_asymp n (hN₀.trans_le (hmono.monotone hn_ge)))

end LowerBoundAtSelf

section Witnesses

/-- Positive witness: for `Λ k = (k + 1) ^ 2`, `muntzZeroProduct Λ 0 (Λ 0 : ℂ)` has strictly
positive norm and vanishes at every `Λ k` (`k ≥ 1`). -/
theorem norm_muntzZeroProduct_sq_self_pos :
    0 < ‖muntzZeroProduct (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) 0 ((1 : ℝ) : ℂ)‖ ∧
      ∀ k : ℕ, 1 ≤ k →
        muntzZeroProduct (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) 0 ((((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) = 0 := by
  let Λ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
  have hpos : ∀ k : ℕ, 0 < Λ k := fun k ↦ by positivity
  have hsep : ∀ k : ℕ, (1 : ℝ) ≤ Λ (k + 1) - Λ k := fun k ↦ by
    dsimp only [Λ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp' := (summable_nat_add_iff 1).mpr hp
    refine hp'.hasSum.congr_fun (fun k ↦ ?_) |>.summable
    have hpos_k : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    dsimp only [Λ]
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos_k, show (2 : ℝ) = ((2 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  refine ⟨by simpa [Λ] using norm_muntzZeroProduct_self_pos hpos zero_lt_one hsep hsum 0, ?_⟩
  intro k hk
  exact muntzZeroProduct_apply_of_ne hpos hsum (by omega : k ≠ 0)

/-- Sharpness witness: if a positive reciprocal-summable sequence omits separation by repeating
`Λ 0 = Λ 1`, then `muntzZeroProduct Λ 0 (Λ 0 : ℂ) = 0`. -/
theorem muntzZeroProduct_repeated_mode_eq_zero :
    let Λ : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else ((k : ℝ) + 1) ^ 2
    (∀ k : ℕ, 0 < Λ k) ∧ Summable (fun k : ℕ ↦ (Λ k)⁻¹) ∧
      muntzZeroProduct Λ 0 (Λ 0 : ℂ) = 0 := by
  let Λ : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else ((k : ℝ) + 1) ^ 2
  have hpos : ∀ k : ℕ, 0 < Λ k := fun k ↦ by
    dsimp only [Λ]; split_ifs <;> positivity
  have hsum_tail : Summable (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp' := (summable_nat_add_iff 1).mpr hp
    refine hp'.hasSum.congr_fun (fun k ↦ ?_) |>.summable
    have hpos_k : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos_k, show (2 : ℝ) = ((2 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  have hsum : Summable (fun k : ℕ ↦ (Λ k)⁻¹) := by
    refine (hsum_tail.mul_left 4).of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (hpos k).le) fun k ↦ ?_
    dsimp only [Λ]
    split_ifs with hk
    · have hbound : ((k : ℝ) + 1) ^ 2 ≤ 4 := by
        have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast hk
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      rw [inv_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact hbound
    · have hnn : 0 ≤ (((k : ℝ) + 1) ^ 2)⁻¹ := by positivity
      linarith
  refine ⟨hpos, hsum, ?_⟩
  change muntzZeroProduct Λ 0 (Λ 0 : ℂ) = 0
  have h01 : Λ 0 = Λ 1 := by simp [Λ]
  rw [h01]
  exact muntzZeroProduct_apply_of_ne hpos hsum (by decide : (1 : ℕ) ≠ 0)

end Witnesses

end Complex
