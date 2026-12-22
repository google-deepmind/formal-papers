/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExponentialSum.KusminLandau

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import PaperLib.Analysis.Approximation.Jackson.Bernstein

/-!
# Reciprocal-Phase Van der Corput Bounds and Bernstein--Dirichlet Discretization

This module establishes two classical exponential-sum and discretization estimates in
`CircleMethod`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Reciprocal-phase van der Corput bound**: for $1 \le M \le M' \le 2M$ and nonzero
  $\theta \in \mathbb{R}$, the reciprocal-phase exponential sum satisfies
  $$\left|\sum_{M' \le n \le 2M} e\!\left(\frac{\theta}{n + 1}\right)\right| \le
  605\left(\frac{|\theta|^{1/2}}{M^{1/2}} + \frac{M^{3/2}}{|\theta|^{1/2}}\right),$$
  deduced from van der Corput's $(1/2, 1/2)$ theorem
  (`CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale`) applied to
  $g(x) = \theta / (x + 1)$ via `CircleMethod.HasSmoothDerivScale`.
- **Bernstein discretization for $1$-periodic trigonometric polynomials**: lifting a finite
  trigonometric polynomial $\sum_{n=1}^N a_n e(n\theta)$ to `AddCircle.trigPolySubspace 1 N` and
  applying Bernstein's derivative inequality (`AddCircle.norm_trigPolyDeriv_le`) yields the
  derivative bound $2\pi N M$ and the factor-$2$ discretization estimate on any
  $(4\pi N)^{-1}$-dense net modulo $1$.
- **Dirichlet discretization grid**: the explicit finite set of shifted reduced fractions
  $a/q + j/(4\pi N)$ with $1 \le q \le \lfloor 4\pi \sqrt{N}\rfloor$, $(a, q) = 1$, and
  $|j| \le \lfloor \sqrt{N}/q \rfloor$, which has cardinality at most $300 N$ and forms a
  $(4\pi N)^{-1}$-net modulo $1$ by Dirichlet's approximation theorem.

## Main definitions

* `CircleMethod.dirichletGrid`: explicit finite rational-shift discretization net $\mathcal{D}(N)$
  at scale $Q = 4\pi \sqrt{N}$.

## Main results

* `CircleMethod.hasSmoothDerivScale_div_add_one`: smooth derivative-scale verification for
  $x \mapsto \theta / (x + 1)$ on $[B, B + h]$.
* `CircleMethod.norm_sum_Icc_stdExp_div_add_one_le`: uniform van der Corput bound for
  $\sum_{n=M'}^{2M} e(\theta / (n + 1))$.
* `CircleMethod.norm_deriv_trigPoly_Icc_le`,
  `CircleMethod.norm_trigPoly_Icc_le_two_mul_sup'_of_net`: Bernstein derivative estimate and
  factor-$2$ net discretization for $1$-periodic trigonometric polynomials.
* `CircleMethod.dirichletGrid_def`, `CircleMethod.mem_dirichletGrid_iff`,
  `CircleMethod.dirichletGrid_nonempty`, `CircleMethod.exists_mem_dirichletGrid_distInt_le`,
  `CircleMethod.card_dirichletGrid_le`,
  `CircleMethod.norm_trigPoly_Icc_le_two_mul_sup'_dirichletGrid`: unfolding, membership,
  nonemptiness, covering property, linear cardinality bound, and combined discretization inequality
  for `CircleMethod.dirichletGrid`.
* `CircleMethod.norm_sum_Icc_stdExp_div_add_one_le_witness`,
  `CircleMethod.norm_trigPoly_Icc_le_two_mul_sup'_dirichletGrid_witness`: concrete non-vacuity
  witnesses for the main theorems.

## References

* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, London
  Mathematical Society Lecture Note Series **126**, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511661976`.
* M. N. Huxley, *Area, Lattice Points, and Exponential Sums*, Oxford University Press, 1996,
  `doi:10.1093/oso/9780198534662.001.0001`.
* M. N. Huxley, *Exponential Sums and Lattice Points III*, Proc. London Math. Soc. **87** (2003),
  591–609, `doi:10.1112/s0024611503014485`.
* J. Bourgain, *Decoupling, exponential sums and the Riemann zeta function*, J. Amer. Math. Soc.
  **30** (2017), 205–224, `doi:10.1090/jams/860`.
* Seth Hardy, *Bounds for Exponential Sums With Random Multiplicative Coefficients*,
  arXiv:2401.16256 (2024) (source licensed under CC BY 4.0).

## Tags

exponential sums, van der Corput, reciprocal phase, Bernstein inequality, Dirichlet grid
-/

public section

namespace CircleMethod

/-! ### Reciprocal-phase smooth derivative scale and van der Corput bound -/

section ReciprocalPhase

private lemma iteratedDeriv_div_add_one (θ : ℝ) :
    ∀ (j : ℕ) {x : ℝ}, -1 < x →
      iteratedDeriv j (fun t : ℝ ↦ θ / (t + 1)) x =
        (-1 : ℝ) ^ j * (j.factorial : ℝ) * θ * (x + 1) ^ (-((j + 1 : ℕ) : ℤ))
  | 0, x, _ => by
      simp [iteratedDeriv_zero, div_eq_mul_inv]
  | j + 1, x, hx => by
      rw [iteratedDeriv_succ]
      have hx1 : x + 1 ≠ 0 := by linarith
      have hev : iteratedDeriv j (fun t : ℝ ↦ θ / (t + 1)) =ᶠ[nhds x]
          fun t : ℝ ↦ (-1 : ℝ) ^ j * (j.factorial : ℝ) * θ * (t + 1) ^ (-((j + 1 : ℕ) : ℤ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
        exact iteratedDeriv_div_add_one θ j ht
      have hpow : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (-((j + 1 : ℕ) : ℤ)))
          (((-((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (x + 1) ^ (-((j + 1 : ℕ) : ℤ) - 1)) x := by
        have hcomp := (hasDerivAt_zpow (-((j + 1 : ℕ) : ℤ)) (x + 1) (Or.inl hx1)).comp x
          ((hasDerivAt_id x).add_const (1 : ℝ))
        simpa only [Function.comp_def, id_eq, mul_one] using hcomp
      rw [hev.deriv_eq, (hpow.const_mul _).deriv, Nat.factorial_succ,
        show (-((j + 1 : ℕ) : ℤ) - 1 : ℤ) = -((j + 2 : ℕ) : ℤ) by omega, ← mul_assoc]
      congr 1; push_cast; ring

/-- The reciprocal phase $x \mapsto \theta / (x + 1)$ ($\theta \ne 0$) satisfies
`CircleMethod.HasSmoothDerivScale` on $[B, B + h]$ whenever $1 \le B$ and $h \le B$, with
scale $A = |\theta| / B^2$, $c_1(j) = j! / 3^{j + 1}$, and $c_2(j) = j!$. -/
theorem hasSmoothDerivScale_div_add_one {B h θ : ℝ} (hB : 1 ≤ B) (hhB : h ≤ B) (hθ : θ ≠ 0) :
    HasSmoothDerivScale (fun x : ℝ ↦ θ / (x + 1)) B h (|θ| / B ^ 2)
      (fun j ↦ (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1)) (fun j ↦ (j.factorial : ℝ)) := by
  rw [hasSmoothDerivScale_iff]
  have hB_pos : 0 < B := by linarith
  refine ⟨?_, fun j _ ↦ ?_⟩
  · refine contDiffOn_const.div (contDiffOn_id.add contDiffOn_const) fun x hx ↦ ?_
    rw [Set.mem_Icc] at hx; linarith
  · have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    refine ⟨div_pos hfac_pos (by positivity),
      div_le_self hfac_pos.le (one_le_pow₀ (by norm_num)), fun x hx ↦ ?_⟩
    rw [Set.mem_Icc] at hx
    have hx_gt : -1 < x := by linarith
    have hx1_pos : 0 < x + 1 := by linarith
    have hBx1 : B ≤ x + 1 := by linarith
    have hx1_le : x + 1 ≤ 3 * B := by linarith
    have hA_eq : (|θ| / B ^ 2) * B ^ (1 - (j : ℤ)) = |θ| / B ^ (j + 1) := by
      rw [div_eq_mul_inv, mul_assoc, ← zpow_natCast B 2, ← zpow_neg, ← zpow_add₀ hB_pos.ne',
        show (-((2 : ℕ) : ℤ) + (1 - (j : ℤ))) = -((j + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, div_eq_mul_inv]
    have habs : |iteratedDeriv j (fun t : ℝ ↦ θ / (t + 1)) x| =
        (j.factorial : ℝ) * |θ| / (x + 1) ^ (j + 1) := by
      rw [iteratedDeriv_div_add_one θ j hx_gt, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_of_pos hfac_pos, zpow_neg, abs_inv, zpow_natCast,
        abs_of_pos (pow_pos hx1_pos _), div_eq_mul_inv]
    rw [hA_eq, habs]
    have hlo : (x + 1) ^ (j + 1) ≤ (3 * B) ^ (j + 1) :=
      pow_le_pow_left₀ hx1_pos.le hx1_le (j + 1)
    have hhi : B ^ (j + 1) ≤ (x + 1) ^ (j + 1) :=
      pow_le_pow_left₀ hB_pos.le hBx1 (j + 1)
    constructor
    · calc (j.factorial : ℝ) / (3 : ℝ) ^ (j + 1) * (|θ| / B ^ (j + 1))
          = (j.factorial : ℝ) * |θ| / (3 * B) ^ (j + 1) := by rw [mul_pow]; ring
        _ ≤ (j.factorial : ℝ) * |θ| / (x + 1) ^ (j + 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hx1_pos _) hlo
    · calc (j.factorial : ℝ) * |θ| / (x + 1) ^ (j + 1)
          ≤ (j.factorial : ℝ) * |θ| / B ^ (j + 1) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hB_pos _) hhi
        _ = (j.factorial : ℝ) * (|θ| / B ^ (j + 1)) := by ring

/-- **Van der Corput reciprocal-phase exponential sum bound**: for all natural numbers
$1 \le M \le M' \le 2M$ and every nonzero $\theta \in \mathbb{R}$,
$$\left|\sum_{n = M'}^{2M} e\!\left(\frac{\theta}{n + 1}\right)\right| \le
605 \left(\frac{|\theta|^{1/2}}{M^{1/2}} + \frac{M^{3/2}}{|\theta|^{1/2}}\right).$$ -/
theorem norm_sum_Icc_stdExp_div_add_one_le {M M' : ℕ} (hM : 1 ≤ M) (hM1 : M ≤ M')
    (hM2 : M' ≤ 2 * M) {θ : ℝ} (hθ : θ ≠ 0) :
    ‖∑ n ∈ Finset.Icc M' (2 * M), stdExp (θ / ((n : ℝ) + 1))‖ ≤
      605 * (|θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) +
        (M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  have hterm1_nn : 0 ≤ |θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hterm2_nn : 0 ≤ (M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ) := by positivity
  have h16_half : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- Step 1: For `|θ| < 16 * M`, bound trivially by `2 * M ≤ 8 * M^(3/2) / |θ|^(1/2)`.
  by_cases hsmall : |θ| < 16 * (M : ℝ)
  · have hθ_half : |θ| ^ (1 / 2 : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 2 : ℝ) := by
      calc |θ| ^ (1 / 2 : ℝ)
          ≤ (16 * (M : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hθ_pos.le hsmall.le (by norm_num)
        _ = 4 * (M : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hM_pos.le, h16_half]
    have hcard : ((Finset.Icc M' (2 * M)).card : ℝ) ≤ 2 * (M : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show 2 * M + 1 - M' ≤ 2 * M by omega)
    have htriv : ‖∑ n ∈ Finset.Icc M' (2 * M), stdExp (θ / ((n : ℝ) + 1))‖ ≤ 2 * (M : ℝ) :=
      ((norm_sum_le _ _).trans_eq (by simp)).trans hcard
    have hM_eq : 2 * (M : ℝ) = 8 * ((M : ℝ) ^ (3 / 2 : ℝ) / (4 * (M : ℝ) ^ (1 / 2 : ℝ))) := by
      have hdiv : (M : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) := by
        rw [← Real.rpow_sub hM_pos, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_one]
      rw [div_mul_eq_div_div, div_right_comm, hdiv]; ring
    have hbound : 2 * (M : ℝ) ≤ 8 * ((M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ)) := by
      rw [hM_eq]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hθ_half) (by norm_num)
    linarith
  -- Step 2: Handle `M' = 2 * M`, then apply van der Corput's `(1/2, 1/2)` theorem on `[M', 2M]`.
  push Not at hsmall
  have hθ_ge4 : 4 * (M : ℝ) ^ (1 / 2 : ℝ) ≤ |θ| ^ (1 / 2 : ℝ) := by
    calc 4 * (M : ℝ) ^ (1 / 2 : ℝ)
        = (16 * (M : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hM_pos.le, h16_half]
      _ ≤ |θ| ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsmall (by norm_num)
  have hone_le_term1 : 1 ≤ |θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) := by
    rw [one_le_div (by positivity)]; linarith [show (0 : ℝ) < (M : ℝ) ^ (1 / 2 : ℝ) by positivity]
  rcases eq_or_lt_of_le hM2 with rfl | hM_lt
  · rw [Finset.Icc_self, Finset.sum_singleton, norm_stdExp]
    linarith
  set B : ℝ := (M' : ℝ)
  set h : ℝ := ((2 * M - M' : ℕ) : ℝ)
  set A : ℝ := |θ| / B ^ 2
  have hB1 : 1 ≤ B := by dsimp [B]; exact_mod_cast (show 1 ≤ M' by omega)
  have hB_pos : 0 < B := by linarith
  have hh1 : 1 ≤ h := by dsimp [h]; exact_mod_cast (show 1 ≤ 2 * M - M' by omega)
  have hhB : h ≤ B := by dsimp [h, B]; exact_mod_cast (show 2 * M - M' ≤ M' by omega)
  have hA_pos : 0 < A := by positivity
  have hscale := hasSmoothDerivScale_div_add_one hB1 hhB hθ
  have hvdc := norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale hB1 hh1 hhB hA_pos hscale
  have hflB : ⌊B⌋₊ = M' := Nat.floor_natCast M'
  have hflBh : ⌊B + h⌋₊ = 2 * M := by
    rw [show B + h = ((2 * M : ℕ) : ℝ) by
      dsimp [B, h]; exact_mod_cast (show M' + (2 * M - M') = 2 * M by omega)]
    exact Nat.floor_natCast (2 * M)
  rw [hflB, hflBh] at hvdc
  -- Step 3: Bound the van der Corput constant by `604` and add the `n = M'` term.
  have hC_le : ((18 * ((2 : ℕ).factorial : ℝ) + 112 * ((1 : ℕ).factorial : ℝ)) /
      Real.sqrt (((2 : ℕ).factorial : ℝ) / (3 : ℝ) ^ (2 + 1)) +
      1 / (((1 : ℕ).factorial : ℝ) / (3 : ℝ) ^ (1 + 1)) + 3) ≤ 604 := by
    have hsq : (1 / 4 : ℝ) ≤ Real.sqrt (((2 : ℕ).factorial : ℝ) / (3 : ℝ) ^ (2 + 1)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num [Nat.factorial])
    have hinv : 1 / Real.sqrt (((2 : ℕ).factorial : ℝ) / (3 : ℝ) ^ (2 + 1)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hnum : (18 * ((2 : ℕ).factorial : ℝ) + 112 * ((1 : ℕ).factorial : ℝ)) = 148 := by
      norm_num [Nat.factorial]
    have hdiv9 : 1 / (((1 : ℕ).factorial : ℝ) / (3 : ℝ) ^ (1 + 1)) = 9 := by
      norm_num [Nat.factorial]
    rw [hnum, hdiv9, div_eq_mul_inv, ← one_div]
    linarith
  have hAB_le : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤ |θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hB_sq : (B ^ 2) ^ (1 / 2 : ℝ) = B := by
      rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le]
      norm_num
    have hB_half : B ^ (1 / 2 : ℝ) / B = 1 / B ^ (1 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one B]
      rw [← Real.rpow_sub hB_pos, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hB_pos.le, ← one_div]
    have hMB : (M : ℝ) ^ (1 / 2 : ℝ) ≤ B ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hM_pos.le (by dsimp [B]; exact_mod_cast hM1) (by norm_num)
    calc A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)
        = (|θ| ^ (1 / 2 : ℝ) / (B ^ 2) ^ (1 / 2 : ℝ)) * B ^ (1 / 2 : ℝ) := by
          dsimp [A]; rw [Real.div_rpow hθ_pos.le (by positivity)]
      _ = |θ| ^ (1 / 2 : ℝ) / B ^ (1 / 2 : ℝ) := by
          rw [hB_sq, div_mul_eq_mul_div, mul_div_assoc, hB_half, mul_one_div]
      _ ≤ |θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hMB
  have hAinv_le : A⁻¹ ≤ (M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ) := by
    have hB_le : B ≤ 2 * (M : ℝ) := by dsimp [B]; exact_mod_cast hM2
    have hB2_le : B ^ 2 ≤ 4 * (M : ℝ) ^ 2 := by nlinarith
    have hθ_eq : |θ| = |θ| ^ (1 / 2 : ℝ) * |θ| ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hθ_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hM2_eq : (M : ℝ) ^ 2 = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hM_pos, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
    calc A⁻¹ = B ^ 2 / |θ| := by dsimp [A]; rw [inv_div]
      _ ≤ (4 * (M : ℝ) ^ 2) / |θ| := div_le_div_of_nonneg_right hB2_le hθ_pos.le
      _ = ((4 * (M : ℝ) ^ (1 / 2 : ℝ)) / |θ| ^ (1 / 2 : ℝ)) *
            ((M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ)) := by
          conv_lhs => rw [hθ_eq, hM2_eq]
          ring
      _ ≤ 1 * ((M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hθ_ge4) hterm2_nn
      _ = (M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ) := one_mul _
  have hsplit : Finset.Icc M' (2 * M) = insert M' (Finset.Ioc M' (2 * M)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have htri : ‖stdExp (θ / ((M' : ℝ) + 1)) +
      ∑ n ∈ Finset.Ioc M' (2 * M), stdExp (θ / ((n : ℝ) + 1))‖ ≤
      1 + ‖∑ n ∈ Finset.Ioc M' (2 * M), stdExp (θ / ((n : ℝ) + 1))‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
  have hvdc_bound : ‖∑ n ∈ Finset.Ioc M' (2 * M), stdExp (θ / ((n : ℝ) + 1))‖ ≤
      604 * (|θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) +
        (M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ)) :=
    hvdc.trans (mul_le_mul hC_le (add_le_add hAB_le hAinv_le) (by positivity) (by norm_num))
  linarith

end ReciprocalPhase

/-! ### Bernstein discretization for $1$-periodic trigonometric polynomials -/

section BernsteinDiscretization

private lemma stdExp_nat_mul_eq_fourier (n : ℕ) (t : ℝ) :
    stdExp ((n : ℝ) * t) = AddCircle.fourier (T := (1 : ℝ)) (n : ℤ) (t : AddCircle (1 : ℝ)) := by
  rw [AddCircle.fourier_coe_apply, stdExp_def]
  congr 1; push_cast; ring

private lemma trigPoly_Icc_periodic (N : ℕ) (a : ℕ → ℂ) (t : ℝ) (m : ℤ) :
    (∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * (t + (m : ℝ)))) =
      ∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * t) := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_add, show (n : ℝ) * (m : ℝ) = (((n : ℤ) * m : ℤ) : ℝ) by push_cast; rfl,
    stdExp_add_intCast]

private lemma norm_trigPoly_Icc_le_of_Icc {N : ℕ} {a : ℕ → ℂ} {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * t)‖ ≤ M)
    (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * t)‖ ≤ M := by
  have hfr_eq : t = Int.fract t + (⌊t⌋ : ℝ) := (Int.fract_add_floor t).symm
  rw [hfr_eq, trigPoly_Icc_periodic N a (Int.fract t) ⌊t⌋]
  exact hM (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- **Bernstein derivative inequality for $1$-periodic trigonometric polynomials**: if
$\bigl|\sum_{n=1}^N a_n e(n\theta)\bigr| \le M$ for all $\theta \in [0, 1]$, then the real
derivative satisfies $\bigl|\frac{d}{d\theta}\sum_{n=1}^N a_n e(n\theta)\bigr| \le 2\pi N M$ for
every $\theta \in \mathbb{R}$. -/
theorem norm_deriv_trigPoly_Icc_le (N : ℕ) (a : ℕ → ℂ) {M : ℝ}
    (hM : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * θ)‖ ≤ M)
    (θ : ℝ) :
    ‖deriv (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * t)) θ‖ ≤
      2 * Real.pi * (N : ℝ) * M := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set P : C(AddCircle (1 : ℝ), ℂ) :=
    ∑ n ∈ Finset.Icc 1 N, a n • AddCircle.fourier (T := (1 : ℝ)) (n : ℤ)
  have hP_mem : P ∈ AddCircle.trigPolySubspace (1 : ℝ) N :=
    Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ <|
      AddCircle.fourier_mem_trigPolySubspace <| by
        rw [Finset.mem_Icc] at hn
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast hn.2
  have hP_coe : ∀ t : ℝ, P (t : AddCircle (1 : ℝ)) =
      ∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * t) := fun t ↦ by
    simp only [P, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, stdExp_nat_mul_eq_fourier]
  have hP_norm : ‖P‖ ≤ M := by
    rw [ContinuousMap.norm_le _ hM_nn]
    intro x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change ‖P (t : AddCircle (1 : ℝ))‖ ≤ M
    rw [hP_coe t]
    exact norm_trigPoly_Icc_le_of_Icc hM t
  have hderiv : deriv (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * t)) θ =
      (AddCircle.trigPolyDeriv (T := (1 : ℝ)) N ⟨P, hP_mem⟩ : C(AddCircle (1 : ℝ), ℂ))
        (θ : AddCircle (1 : ℝ)) := by
    rw [show (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * t)) =
      fun t : ℝ ↦ (⟨P, hP_mem⟩ : AddCircle.trigPolySubspace (1 : ℝ) N).val (t : AddCircle (1 : ℝ))
      from funext fun t ↦ (hP_coe t).symm]
    exact AddCircle.deriv_coe_trigPoly (T := (1 : ℝ)) ⟨P, hP_mem⟩ θ
  rw [hderiv]
  calc ‖(AddCircle.trigPolyDeriv (T := (1 : ℝ)) N ⟨P, hP_mem⟩ : C(AddCircle (1 : ℝ), ℂ))
          (θ : AddCircle (1 : ℝ))‖
      ≤ ‖(AddCircle.trigPolyDeriv (T := (1 : ℝ)) N ⟨P, hP_mem⟩ : C(AddCircle (1 : ℝ), ℂ))‖ :=
        ContinuousMap.norm_coe_le_norm _ _
    _ ≤ (2 * Real.pi * (N : ℝ) / 1) * ‖P‖ :=
        AddCircle.norm_trigPolyDeriv_le (T := (1 : ℝ)) N ⟨P, hP_mem⟩
    _ = 2 * Real.pi * (N : ℝ) * ‖P‖ := by rw [div_one]
    _ ≤ 2 * Real.pi * (N : ℝ) * M :=
        mul_le_mul_of_nonneg_left hP_norm (by positivity)

/-- **Bernstein net discretization**: if $1 \le N$ and $D \subset \mathbb{R}$ is a nonempty finite
set such that every $\theta \in [0, 1]$ satisfies $\|\theta - \theta'\| \le (4\pi N)^{-1}$ for
some $\theta' \in D$, then for every $a : \mathbb{N} \to \mathbb{C}$ and every
$\theta \in \mathbb{R}$,
$$\left|\sum_{n=1}^N a_n e(n\theta)\right| \le
2 \max_{\theta' \in D} \left|\sum_{n=1}^N a_n e(n\theta')\right|.$$ -/
theorem norm_trigPoly_Icc_le_two_mul_sup'_of_net {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℂ)
    {D : Finset ℝ} (hD : D.Nonempty)
    (hnet : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∃ θ' ∈ D, Real.distInt (θ - θ') ≤ 1 / (4 * Real.pi * N))
    (θ : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * θ)‖ ≤
      2 * D.sup' hD (fun θ' ↦ ‖∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * θ')‖) := by
  set p : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * t)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp_diff : Differentiable ℝ p := fun t ↦
    DifferentiableAt.fun_sum fun n _ ↦
      ((hasDerivAt_stdExp ((n : ℝ) * t)).differentiableAt.comp t
        (differentiableAt_id.const_mul (n : ℝ))).const_mul (a n)
  have hcont_norm : Continuous (fun t : ℝ ↦ ‖p t‖) := hp_diff.continuous.norm
  obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hcont_norm.continuousOn
  set M : ℝ := ‖p θ₀‖
  have hM_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p t‖ ≤ M := fun t ht ↦ hθ₀_max ht
  have hp_le_M : ‖p θ‖ ≤ M := norm_trigPoly_Icc_le_of_Icc hM_Icc θ
  obtain ⟨θ', hθ'D, hdist⟩ := hnet θ₀ hθ₀_mem
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (θ₀ - θ')
  set θ₁ : ℝ := θ' + (m : ℝ)
  have hdiff_le : |θ₀ - θ₁| ≤ 1 / (4 * Real.pi * (N : ℝ)) := by
    rw [show θ₀ - θ₁ = θ₀ - θ' - (m : ℝ) by dsimp [θ₁]; ring, ← hm]; exact hdist
  have hderiv_le : ∀ t ∈ Set.univ, ‖deriv p t‖ ≤ 2 * Real.pi * (N : ℝ) * M := fun t _ ↦
    norm_deriv_trigPoly_Icc_le N a hM_Icc t
  have hmvt : ‖p θ₀ - p θ₁‖ ≤ (2 * Real.pi * (N : ℝ) * M) * ‖θ₀ - θ₁‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hp_diff t) hderiv_le
      (Set.mem_univ θ₁) (Set.mem_univ θ₀)
  have hsub_le : ‖p θ₀ - p θ₁‖ ≤ M / 2 := by
    calc ‖p θ₀ - p θ₁‖
        ≤ (2 * Real.pi * (N : ℝ) * M) * |θ₀ - θ₁| := by simpa only [Real.norm_eq_abs] using hmvt
      _ ≤ (2 * Real.pi * (N : ℝ) * M) * (1 / (4 * Real.pi * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      _ = M / 2 := by field_simp [Real.pi_ne_zero, hN_pos.ne']; ring
  have hp_θ₁ : p θ₁ = p θ' := trigPoly_Icc_periodic N a θ' m
  have hM_le : M ≤ 2 * ‖p θ'‖ := by
    have htri : M ≤ ‖p θ₁‖ + ‖p θ₀ - p θ₁‖ := by
      dsimp [M]; simpa only [add_sub_cancel] using norm_add_le (p θ₁) (p θ₀ - p θ₁)
    have hnorm1 : ‖p θ₁‖ = ‖p θ'‖ := congrArg norm hp_θ₁
    linarith
  have hsup : ‖p θ'‖ ≤ D.sup' hD (fun x ↦ ‖p x‖) := Finset.le_sup' (fun x ↦ ‖p x‖) hθ'D
  linarith

end BernsteinDiscretization

/-! ### Dirichlet discretization grid -/

section DirichletGrid

/-- The **Dirichlet discretization grid** $\mathcal{D}(N)$ at scale $Q = 4\pi \sqrt{N}$:
all shifted reduced fractions $a/q + j/(4\pi N)$ with $1 \le q \le \lfloor 4\pi \sqrt{N}\rfloor$,
$1 \le a \le q$ coprime to $q$, and $|j| \le \lfloor \sqrt{N} / q \rfloor$. -/
@[expose] noncomputable def dirichletGrid (N : ℕ) : Finset ℝ :=
  (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt N⌋₊).biUnion fun q ↦
    ((Finset.Icc 1 q).filter (Nat.Coprime · q)).biUnion fun a ↦
      (Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋).image fun j : ℤ ↦
        (a : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * (N : ℝ))

/-- Definitional equality for `CircleMethod.dirichletGrid`. -/
theorem dirichletGrid_def (N : ℕ) :
    dirichletGrid N =
      (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt N⌋₊).biUnion fun q ↦
        ((Finset.Icc 1 q).filter (Nat.Coprime · q)).biUnion fun a ↦
          (Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋).image fun j : ℤ ↦
            (a : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * (N : ℝ)) := by rfl

/-- Membership characterization for `CircleMethod.dirichletGrid`. -/
@[simp, grind =]
theorem mem_dirichletGrid_iff {N : ℕ} {θ : ℝ} :
    θ ∈ dirichletGrid N ↔
      ∃ q ∈ Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt N⌋₊,
        ∃ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∃ j ∈ Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋,
            (a : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * (N : ℝ)) = θ := by
  simp [dirichletGrid]

/-- For every $N \ge 1$, the Dirichlet discretization grid `CircleMethod.dirichletGrid N` is
nonempty (it contains $1 = 1/1 + 0/(4\pi N)$). -/
theorem dirichletGrid_nonempty {N : ℕ} (hN : 1 ≤ N) : (dirichletGrid N).Nonempty := by
  refine ⟨1, mem_dirichletGrid_iff.mpr ⟨1, ?_, 1, ?_, 0, ?_, by norm_num⟩⟩
  · rw [Finset.mem_Icc]
    refine ⟨le_rfl, Nat.le_floor ?_⟩
    have hsq : (1 : ℝ) ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
    push_cast; nlinarith [Real.pi_gt_three]
  · simp
  · rw [Finset.mem_Icc]
    have hfl_nn : (0 : ℤ) ≤ ⌊Real.sqrt N / ((1 : ℕ) : ℝ)⌋ :=
      Int.floor_nonneg.mpr (by positivity)
    exact ⟨by omega, hfl_nn⟩

/-- **Covering property of the Dirichlet grid**: for every $N \ge 1$ and every
$\theta \in \mathbb{R}$, there exists $\theta' \in \mathcal{D}(N)$ such that
$\|\theta - \theta'\| \le (4\pi N)^{-1}$. -/
theorem exists_mem_dirichletGrid_distInt_le {N : ℕ} (hN : 1 ≤ N) (θ : ℝ) :
    ∃ θ' ∈ dirichletGrid N, Real.distInt (θ - θ') ≤ 1 / (4 * Real.pi * N) := by
  -- Step 1: Approximate `θ` by a reduced rational `r = p / q` with `1 ≤ q ≤ Q = ⌊4π √N⌋₊`.
  set Q : ℕ := ⌊4 * Real.pi * Real.sqrt N⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hQ_pos : 0 < Q := Nat.floor_pos.mpr (by nlinarith [Real.pi_gt_three])
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hQ_pos
  set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hQ_lt : 4 * Real.pi * Real.sqrt N < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
  have happrox : |θ - (r : ℝ)| < 1 / (4 * Real.pi * Real.sqrt N * (q : ℝ)) := by
    refine lt_of_le_of_lt hr_approx ?_
    exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_right hQ_lt hq_real)
  -- Step 2: Reduce `r = p / q` modulo `1` as `k + a / q` with `1 ≤ a ≤ q` and `Nat.Coprime a q`.
  set p : ℤ := r.num
  have hcop : Nat.Coprime p.natAbs q := r.reduced
  set m : ℕ := (p % (q : ℤ)).toNat
  have hmod_nn : 0 ≤ p % (q : ℤ) := Int.emod_nonneg p (Int.natCast_ne_zero.mpr hq_pos.ne')
  have hmod_lt : p % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos p (Int.natCast_pos.mpr hq_pos)
  have hm_cast : (m : ℤ) = p % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hm_lt : m < q := by omega
  have hcop_m : Nat.Coprime m q := by
    have hgcd : Nat.gcd m q = Int.gcd (p % (q : ℤ)) (q : ℤ) := by
      rw [← hm_cast, Int.gcd_natCast_natCast]
    rw [Nat.Coprime, hgcd, Int.gcd_emod]
    exact hcop
  obtain ⟨a, ha_mem, k, hk_eq⟩ :
      ∃ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∃ k : ℤ, (r : ℝ) = (k : ℝ) + (a : ℝ) / (q : ℝ) := by
    by_cases hm0 : m = 0
    · have hq1 : q = 1 := by simpa [hm0] using hcop_m
      refine ⟨1, by simp [hq1], p - 1, ?_⟩
      rw [Rat.cast_def]
      dsimp [p, q] at hq1 ⊢
      rw [hq1]; push_cast; ring
    · refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm_lt.le⟩, hcop_m⟩,
        p / (q : ℤ), ?_⟩
      rw [Rat.cast_def]
      change (p : ℝ) / (q : ℝ) = ((p / (q : ℤ) : ℤ) : ℝ) + (m : ℝ) / (q : ℝ)
      have hdiv_mod : (p : ℝ) = (q : ℝ) * ((p / (q : ℤ) : ℤ) : ℝ) + (m : ℝ) := by
        exact_mod_cast (by
          rw [hm_cast, Int.mul_ediv_add_emod] : (p : ℤ) = (q : ℤ) * (p / (q : ℤ)) + (m : ℤ))
      rw [hdiv_mod, add_div, mul_div_cancel_left₀ _ hq_real.ne']
  -- Step 3: Choose an integer shift `j` with `|j| ≤ ⌊√N / q⌋` near `y = 4π N (θ - k - a/q)`.
  set δ : ℝ := (θ - (k : ℝ)) - (a : ℝ) / (q : ℝ)
  have hδ_eq : δ = θ - (r : ℝ) := by dsimp [δ]; rw [hk_eq]; ring
  set y : ℝ := 4 * Real.pi * (N : ℝ) * δ
  have hy_lt : |y| < Real.sqrt N / (q : ℝ) := by
    have h4piN_pos : 0 < 4 * Real.pi * (N : ℝ) := by positivity
    rw [show |y| = 4 * Real.pi * (N : ℝ) * |θ - (r : ℝ)| by
      dsimp [y]; rw [abs_mul, abs_of_pos h4piN_pos, hδ_eq]]
    calc 4 * Real.pi * (N : ℝ) * |θ - (r : ℝ)|
        < 4 * Real.pi * (N : ℝ) * (1 / (4 * Real.pi * Real.sqrt N * (q : ℝ))) :=
          mul_lt_mul_of_pos_left happrox h4piN_pos
      _ = Real.sqrt N / (q : ℝ) := by
          have hsq_pos : 0 < Real.sqrt N := by positivity
          have hsq_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
          field_simp [Real.pi_ne_zero, hsq_pos.ne', hq_real.ne']
          linarith
  obtain ⟨j, hj_mem, hj_close⟩ :
      ∃ j ∈ Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋,
        |y - (j : ℝ)| ≤ 1 := by
    by_cases hy0 : 0 ≤ y
    · refine ⟨⌊y⌋, Finset.mem_Icc.mpr ⟨?_, Int.floor_mono ?_⟩, ?_⟩
      · have hfl_nn : (0 : ℤ) ≤ ⌊Real.sqrt N / (q : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
        have hy_nn : (0 : ℤ) ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
        omega
      · exact (abs_of_nonneg hy0 ▸ hy_lt).le
      · rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
        linarith [Int.lt_floor_add_one y]
    · push Not at hy0
      refine ⟨-⌊-y⌋, Finset.mem_Icc.mpr ⟨neg_le_neg (Int.floor_mono ?_), ?_⟩, ?_⟩
      · exact (abs_of_neg hy0 ▸ hy_lt).le
      · have hfl_nn : (0 : ℤ) ≤ ⌊Real.sqrt N / (q : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
        have hny_nn : (0 : ℤ) ≤ ⌊-y⌋ := Int.floor_nonneg.mpr (by linarith)
        omega
      · rw [Int.cast_neg, sub_neg_eq_add,
          show y + (⌊-y⌋ : ℝ) = -((-y) - (⌊-y⌋ : ℝ)) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (-y)))]
        linarith [Int.lt_floor_add_one (-y)]
  refine ⟨(a : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * (N : ℝ)),
    mem_dirichletGrid_iff.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq_pos, hr_den⟩, a, ha_mem, j, hj_mem, rfl⟩,
    ?_⟩
  have hsub_eq : θ - ((a : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * (N : ℝ))) - (k : ℝ) =
      (y - (j : ℝ)) / (4 * Real.pi * (N : ℝ)) := by
    dsimp [y, δ]; field_simp [Real.pi_ne_zero, hN_pos.ne']; ring
  calc Real.distInt (θ - ((a : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * (N : ℝ))))
      ≤ |θ - ((a : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * (N : ℝ))) - (k : ℝ)| :=
        Real.distInt_le_abs_sub_int _ k
    _ = |y - (j : ℝ)| / (4 * Real.pi * (N : ℝ)) := by
        rw [hsub_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * (N : ℝ))]
    _ ≤ 1 / (4 * Real.pi * (N : ℝ)) :=
        div_le_div_of_nonneg_right hj_close (by positivity)

/-- **Linear cardinality bound for the Dirichlet grid**: for every $N \ge 1$,
$|\mathcal{D}(N)| \le 300 N$. -/
theorem card_dirichletGrid_le {N : ℕ} (hN : 1 ≤ N) :
    ((dirichletGrid N).card : ℝ) ≤ 300 * (N : ℝ) := by
  set Q : ℕ := ⌊4 * Real.pi * Real.sqrt N⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hQ_le : (Q : ℝ) ≤ 16 * Real.sqrt N := by
    calc (Q : ℝ) ≤ 4 * Real.pi * Real.sqrt N := Nat.floor_le (by positivity)
      _ ≤ 4 * 4 * Real.sqrt N := by gcongr; exact Real.pi_lt_four.le
      _ = 16 * Real.sqrt N := by ring
  have hcard_nat : (dirichletGrid N).card ≤
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ _a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          (Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋).card := by
    rw [dirichletGrid_def]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ ↦ ?_)
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦ Finset.card_image_le)
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      ((∑ _a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        (Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋).card : ℕ) : ℝ) ≤
        18 * Real.sqrt N := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.1
    have hq_le : (q : ℝ) ≤ 16 * Real.sqrt N := (by exact_mod_cast hq.2 : (q : ℝ) ≤ Q).trans hQ_le
    have hfl_nn : (0 : ℤ) ≤ ⌊Real.sqrt N / (q : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    have hcard_j :
        ((Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋).card : ℝ) ≤
          2 * (Real.sqrt N / (q : ℝ)) + 1 := by
      rw [Int.card_Icc]
      have hcast : (((⌊Real.sqrt N / (q : ℝ)⌋ + 1 - -⌊Real.sqrt N / (q : ℝ)⌋).toNat : ℕ) : ℝ) =
          2 * (⌊Real.sqrt N / (q : ℝ)⌋ : ℝ) + 1 := by
        exact_mod_cast (by omega :
          ((⌊Real.sqrt N / (q : ℝ)⌋ + 1 - -⌊Real.sqrt N / (q : ℝ)⌋).toNat : ℤ) =
            2 * ⌊Real.sqrt N / (q : ℝ)⌋ + 1)
      rw [hcast]
      linarith [Int.floor_le (Real.sqrt N / (q : ℝ))]
    have hcard_a : (((Finset.Icc 1 q).filter (Nat.Coprime · q)).card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    rw [Finset.sum_const, smul_eq_mul, Nat.cast_mul]
    calc (((Finset.Icc 1 q).filter (Nat.Coprime · q)).card : ℝ) *
          ((Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋).card : ℝ)
        ≤ (q : ℝ) * (2 * (Real.sqrt N / (q : ℝ)) + 1) :=
          mul_le_mul hcard_a hcard_j (Nat.cast_nonneg _) hq_pos.le
      _ = 2 * Real.sqrt N + (q : ℝ) := by field_simp [hq_pos.ne']
      _ ≤ 18 * Real.sqrt N := by linarith
  calc ((dirichletGrid N).card : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          ((∑ _a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
            (Finset.Icc (-⌊Real.sqrt N / (q : ℝ)⌋) ⌊Real.sqrt N / (q : ℝ)⌋).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (18 * Real.sqrt N) := Finset.sum_le_sum hterm
    _ = (Q : ℝ) * (18 * Real.sqrt N) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (16 * Real.sqrt N) * (18 * Real.sqrt N) :=
        mul_le_mul_of_nonneg_right hQ_le (by positivity)
    _ = 288 * (N : ℝ) := by
        rw [show (16 * Real.sqrt N) * (18 * Real.sqrt N) =
          288 * (Real.sqrt N * Real.sqrt N) by ring, Real.mul_self_sqrt hN_pos.le]
    _ ≤ 300 * (N : ℝ) := by linarith

/-- **Bernstein--Dirichlet discretization**: for every $N \ge 1$, every $a : \mathbb{N} \to
\mathbb{C}$, and every $\theta \in \mathbb{R}$,
$$\left|\sum_{n=1}^N a_n e(n\theta)\right| \le
2 \max_{\theta' \in \mathcal{D}(N)} \left|\sum_{n=1}^N a_n e(n\theta')\right|.$$ -/
theorem norm_trigPoly_Icc_le_two_mul_sup'_dirichletGrid {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℂ)
    (θ : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * θ)‖ ≤
      2 * (dirichletGrid N).sup' (dirichletGrid_nonempty hN)
        (fun θ' ↦ ‖∑ n ∈ Finset.Icc 1 N, a n * stdExp ((n : ℝ) * θ')‖) :=
  norm_trigPoly_Icc_le_two_mul_sup'_of_net hN a (dirichletGrid_nonempty hN)
    (fun t _ ↦ exists_mem_dirichletGrid_distInt_le hN t) θ

end DirichletGrid

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `CircleMethod.norm_sum_Icc_stdExp_div_add_one_le` at
$M = M' = 1$ and $\theta = 1$. -/
theorem norm_sum_Icc_stdExp_div_add_one_le_witness :
    ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, stdExp (1 / ((n : ℝ) + 1))‖ ≤ 1210 := by
  have h := norm_sum_Icc_stdExp_div_add_one_le (M := 1) (M' := 1) le_rfl le_rfl (by decide)
    (θ := 1) one_ne_zero
  calc ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, stdExp (1 / ((n : ℝ) + 1))‖
      ≤ 605 * (|(1 : ℝ)| ^ (1 / 2 : ℝ) / ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) +
          ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) / |(1 : ℝ)| ^ (1 / 2 : ℝ)) := h
    _ = 1210 := by norm_num

/-- Concrete non-vacuity witness for
`CircleMethod.norm_trigPoly_Icc_le_two_mul_sup'_dirichletGrid` and
`CircleMethod.card_dirichletGrid_le` at $N = 1$, $a \equiv 1$, and $\theta = 0$. -/
theorem norm_trigPoly_Icc_le_two_mul_sup'_dirichletGrid_witness :
    (1 : ℝ) ≤ 2 * (dirichletGrid 1).sup' (dirichletGrid_nonempty le_rfl)
        (fun θ' ↦ ‖∑ n ∈ Finset.Icc (1 : ℕ) 1, (1 : ℂ) * stdExp ((n : ℝ) * θ')‖) ∧
      ((dirichletGrid 1).card : ℝ) ≤ 300 := by
  refine ⟨?_, ?_⟩
  · have h := norm_trigPoly_Icc_le_two_mul_sup'_dirichletGrid (N := 1) le_rfl (fun _ ↦ 1) 0
    have hlhs : ‖∑ n ∈ Finset.Icc (1 : ℕ) 1, (1 : ℂ) * stdExp ((n : ℝ) * (0 : ℝ))‖ = 1 := by
      simp
    rwa [hlhs] at h
  · simpa only [Nat.cast_one, mul_one] using card_dirichletGrid_le (N := 1) le_rfl

end Witnesses

end CircleMethod
