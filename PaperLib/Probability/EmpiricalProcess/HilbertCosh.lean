module

public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Hilbert-Space Hyperbolic Cosine Moment Bounds and Sub-Gaussian Calculus

This module develops deterministic and stochastic hyperbolic cosine inequalities in real inner
product and Hilbert spaces, the sub-Gaussian hyperbolic cosine norm condition
`ProbabilityTheory.HasSubgaussianCosh`, finite maximum expectation bounds, the Pinelis–Milz
independent sum and sample-average moment inequalities, and Yurinsky's $L^2$ sample-average norm
bound:

1. **Scalar and inner-product hyperbolic cosine bounds**: the Gaussian norm upper bound
   `ProbabilityTheory.cosh_mul_norm_le_exp_half_sq`, Milz's inequality
   `ProbabilityTheory.exp_sub_le_cosh_sqrt_three_div_two` (`e ^ b - b ≤ cosh (√(3 / 2) * b)` for
   `0 ≤ b` and `e ^ u - u ≤ cosh (√(3 / 2) * |u|)` for all `u : ℝ`), the continuous linear
   functional `ProbabilityTheory.pinelisLinearTerm`, and Pinelis's one-step Hilbert-space
   hyperbolic cosine bounds `ProbabilityTheory.cosh_mul_norm_add_le_pinelis` and
   `ProbabilityTheory.cosh_mul_norm_add_le_pinelis_cosh`.
2. **Sub-Gaussian hyperbolic cosine random vectors (`ProbabilityTheory.HasSubgaussianCosh`)**:
   extension to all real parameters $\lambda \in \mathbb{R}$, monotonicity, scalar multiplication,
   distribution invariance under `ProbabilityTheory.IdentDistrib`, $L^1$/$L^2$ moment bounds,
   bounded-norm and Lipschitz-increment criteria, and equivalence with
   `ProbabilityTheory.HasSubgaussianMGF` for centered real random variables.
3. **Expected finite maxima**: `ProbabilityTheory.integrable_sup'_norm_of_hasSubgaussianCosh`,
   `ProbabilityTheory.integral_sup'_norm_le_of_hasSubgaussianCosh`,
   `ProbabilityTheory.integrable_sup'_abs_of_hasSubgaussianCosh`, and
   `ProbabilityTheory.integral_sup'_abs_le_of_hasSubgaussianCosh`.
4. **Pinelis–Milz Hilbert sum bounds & Yurinsky $L^2$ sample-average bounds**: recursive Fubini /
   bilinear factorization without separability hypotheses on `H`, yielding
   `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_comp_le`,
   `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_le`,
   `ProbabilityTheory.integral_cosh_norm_sum_fin_le`, sample-mean `HasSubgaussianCosh` corollaries,
   and `ProbabilityTheory.integral_norm_inv_smul_sum_fin_le_sqrt`.
5. **Separation witnesses**: `[Nontrivial]` positive Rademacher and negative geometric heavy-tailed
   witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Hyperbolic cosine & Pinelis inequalities:
  `ProbabilityTheory.cosh_mul_norm_le_exp_half_sq`,
  `ProbabilityTheory.exp_sub_le_cosh_sqrt_three_div_two`,
  `ProbabilityTheory.exp_sub_le_cosh_sqrt_three_div_two_abs`,
  `ProbabilityTheory.pinelisLinearTerm`,
  `ProbabilityTheory.cosh_mul_norm_add_le_pinelis`,
  `ProbabilityTheory.cosh_mul_norm_add_le_pinelis_cosh`.
- `ProbabilityTheory.HasSubgaussianCosh` API & scalar MGF equivalence:
  `ProbabilityTheory.HasSubgaussianCosh`,
  `ProbabilityTheory.hasSubgaussianCosh_iff`,
  `ProbabilityTheory.HasSubgaussianCosh.forall_real_iff`,
  `ProbabilityTheory.hasSubgaussianCosh_of_ae_norm_le`,
  `ProbabilityTheory.hasSubgaussianCosh_sub_of_lipschitzOnWith`,
  `ProbabilityTheory.HasSubgaussianMGF.hasSubgaussianCosh`,
  `ProbabilityTheory.HasSubgaussianCosh.hasSubgaussianMGF`,
  `ProbabilityTheory.exists_hasSubgaussianCosh_iff_hasSubgaussianMGF`.
- Finite maximum bounds:
  `ProbabilityTheory.integrable_sup'_norm_of_hasSubgaussianCosh`,
  `ProbabilityTheory.integral_sup'_norm_le_of_hasSubgaussianCosh`,
  `ProbabilityTheory.integrable_sup'_abs_of_hasSubgaussianCosh`,
  `ProbabilityTheory.integral_sup'_abs_le_of_hasSubgaussianCosh`.
- Pinelis–Milz Hilbert sum & Yurinsky bounds:
  `ProbabilityTheory.iIndepFun.integrable_cosh_norm_sum_comp`,
  `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_comp_le`,
  `ProbabilityTheory.iIndepFun.hasSubgaussianCosh_inv_smul_sum_comp`,
  `ProbabilityTheory.iIndepFun.integrable_cosh_norm_sum`,
  `ProbabilityTheory.iIndepFun.integral_cosh_norm_sum_le`,
  `ProbabilityTheory.integrable_cosh_norm_sum_fin`,
  `ProbabilityTheory.integral_cosh_norm_sum_fin_le`,
  `ProbabilityTheory.hasSubgaussianCosh_inv_smul_sum_fin`,
  `ProbabilityTheory.iIndepFun.integral_norm_inv_smul_sum_comp_le_sqrt`,
  `ProbabilityTheory.integral_norm_inv_smul_sum_fin_le_sqrt`.
- Separation witnesses:
  `ProbabilityTheory.exists_nontrivial_hasSubgaussianCosh_witness`,
  `ProbabilityTheory.exists_nontrivial_not_hasSubgaussianCosh_witness`.

## References

* Olena Melnikov, Johannes Milz, *Convergence Rates for Ensemble-Based Solutions to Optimal
  Control of Uncertain Dynamical Systems*, arXiv:2407.18182 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory Finset Filter
open scoped RealInnerProductSpace ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Scalar and Inner-Product Hyperbolic Cosine Inequalities -/

section ElementaryCosh

/-- Gaussian upper bound $\cosh(\lambda \|x\|) \le \exp(\lambda^2 \|x\|^2 / 2)$ for any element $x$
of a seminormed additive commutative group and real parameter $\lambda \in \mathbb{R}$. -/
theorem cosh_mul_norm_le_exp_half_sq {E : Type*} [SeminormedAddCommGroup E] (lam : ℝ) (x : E) :
    Real.cosh (lam * ‖x‖) ≤ Real.exp (lam ^ 2 * ‖x‖ ^ 2 / 2) := by
  simpa [mul_pow] using Real.cosh_le_exp_half_sq (lam * ‖x‖)

private lemma one_add_half_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hsum := Real.hasSum_cosh x
  have hle := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) fun n _ ↦ by
    rw [pow_mul]; positivity
  rw [← Real.cosh_eq_tsum x] at hle
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), mul_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one, Nat.factorial_two, Nat.cast_ofNat] at hle
  linarith

private lemma self_le_sinh_of_nonneg {b : ℝ} (hb : 0 ≤ b) : b ≤ Real.sinh b := by
  have hsum := Real.hasSum_sinh b
  have hle := hsum.summable.sum_le_tsum ({0} : Finset ℕ) fun n _ ↦ by positivity
  rw [← Real.sinh_eq_tsum b] at hle
  simpa using hle

private lemma abs_le_cosh (x : ℝ) : |x| ≤ Real.cosh x := by
  have h1 := one_add_half_sq_le_cosh x
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

private lemma exp_le_two_mul_cosh (x : ℝ) : Real.exp x ≤ 2 * Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

private lemma exp_sub_le_cosh_large {b : ℝ} (hb : 4 ≤ b) :
    Real.exp b - b ≤ Real.cosh (Real.sqrt (3 / 2) * b) := by
  have hsqrt : (11 / 9 : ℝ) ≤ Real.sqrt (3 / 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hdiff : (8 / 9 : ℝ) ≤ (Real.sqrt (3 / 2) - 1) * b := by nlinarith
  have hexp89 : (2 : ℝ) ≤ Real.exp (8 / 9) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9)
    linarith
  have hexp_diff : (2 : ℝ) ≤ Real.exp ((Real.sqrt (3 / 2) - 1) * b) :=
    hexp89.trans (Real.exp_le_exp.mpr hdiff)
  have hexp_mul : Real.exp b * 2 ≤ Real.exp (Real.sqrt (3 / 2) * b) := by
    calc Real.exp b * 2
      _ ≤ Real.exp b * Real.exp ((Real.sqrt (3 / 2) - 1) * b) :=
        mul_le_mul_of_nonneg_left hexp_diff (Real.exp_pos b).le
      _ = Real.exp (Real.sqrt (3 / 2) * b) := by rw [← Real.exp_add]; ring_nf
  have hcosh : Real.exp (Real.sqrt (3 / 2) * b) / 2 ≤ Real.cosh (Real.sqrt (3 / 2) * b) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.sqrt (3 / 2) * b))]
  linarith

private lemma exp_sub_le_cosh_small {b : ℝ} (hb0 : 0 ≤ b) (hb4 : b ≤ 4) :
    Real.exp b - b ≤ Real.cosh (Real.sqrt (3 / 2) * b) := by
  let f : ℕ → ℝ := fun m ↦ b ^ (2 * m) / (2 * m)! + b ^ (2 * m + 1) / (2 * m + 1)!
  let g : ℕ → ℝ := fun m ↦ (3 / 2 : ℝ) ^ m * b ^ (2 * m) / (2 * m)!
  have hf_sum : HasSum f (Real.exp b) := by
    simpa [f, Real.cosh_add_sinh] using (Real.hasSum_cosh b).add (Real.hasSum_sinh b)
  have hg_sum : HasSum g (Real.cosh (Real.sqrt (3 / 2) * b)) := by
    convert Real.hasSum_cosh (Real.sqrt (3 / 2) * b) using 2 with m
    rw [mul_pow, pow_mul (Real.sqrt (3 / 2)), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hf_tail : HasSum (fun k ↦ f (k + 4)) (Real.exp b - ∑ m ∈ Finset.range 4, f m) :=
    (hasSum_nat_add_iff' 4).mpr hf_sum
  have hg_tail :
      HasSum (fun k ↦ g (k + 4)) (Real.cosh (Real.sqrt (3 / 2) * b) - ∑ m ∈ Finset.range 4, g m) :=
    (hasSum_nat_add_iff' 4).mpr hg_sum
  have htail_le : ∀ k : ℕ, f (k + 4) ≤ g (k + 4) := fun k ↦ by
    dsimp only [f, g]
    have hfac : (2 * (k + 4) + 1)! = (2 * (k + 4) + 1) * (2 * (k + 4))! := Nat.factorial_succ _
    have hden_pos : (0 : ℝ) < (2 * (k + 4) + 1 : ℕ) := by positivity
    have hratio : b / (2 * (k + 4) + 1 : ℕ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden_pos]
      have hk9 : (9 : ℝ) ≤ (2 * (k + 4) + 1 : ℕ) := by
        exact_mod_cast (by omega : 9 ≤ 2 * (k + 4) + 1)
      linarith
    have hpow : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (k + 4) := by
      calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (3 / 2 : ℝ) ^ (k + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hrew : b ^ (2 * (k + 4)) / (2 * (k + 4))! + b ^ (2 * (k + 4) + 1) / (2 * (k + 4) + 1)! =
        (1 + b / (2 * (k + 4) + 1 : ℕ)) * (b ^ (2 * (k + 4)) / (2 * (k + 4))!) := by
      rw [hfac, Nat.cast_mul, pow_succ]
      field_simp
    rw [hrew, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have htsum := hasSum_le htail_le hf_tail hg_tail
  have hpoly_nonneg : 0 ≤ 1 / 4 - b / 6 + (5 / 96) * b ^ 2 - (1 / 120) * b ^ 3 +
      (19 / 5760) * b ^ 4 - (1 / 5040) * b ^ 5 := by
    have h4b : 0 ≤ 4 - b := by linarith
    have hid : 1 / 4 - b / 6 + (5 / 96) * b ^ 2 - (1 / 120) * b ^ 3 +
        (19 / 5760) * b ^ 4 - (1 / 5040) * b ^ 5 =
        (1 / 4096) * (4 - b) ^ 5 + (7 / 12288) * b * (4 - b) ^ 4 +
        (1 / 1536) * b ^ 2 * (4 - b) ^ 3 + (7 / 15360) * b ^ 3 * (4 - b) ^ 2 +
        (31 / 36864) * b ^ 4 * (4 - b) + (661 / 1290240) * b ^ 5 := by ring
    rw [hid]
    positivity
  have hhead : (∑ m ∈ Finset.range 4, f m) - b ≤ ∑ m ∈ Finset.range 4, g m := by
    have hdiff : (∑ m ∈ Finset.range 4, g m) - ((∑ m ∈ Finset.range 4, f m) - b) =
        b ^ 2 * (1 / 4 - b / 6 + (5 / 96) * b ^ 2 - (1 / 120) * b ^ 3 +
          (19 / 5760) * b ^ 4 - (1 / 5040) * b ^ 5) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, f, g]
      norm_num [Nat.factorial]
      ring
    linarith [mul_nonneg (sq_nonneg b) hpoly_nonneg]
  linarith

/-- For every $b \ge 0$, $\mathrm{e}^b - b \le \cosh(\sqrt{3 / 2}\,b)$. -/
theorem exp_sub_le_cosh_sqrt_three_div_two {b : ℝ} (hb : 0 ≤ b) :
    Real.exp b - b ≤ Real.cosh (Real.sqrt (3 / 2) * b) := by
  rcases le_total b 4 with hb4 | hb4
  · exact exp_sub_le_cosh_small hb hb4
  · exact exp_sub_le_cosh_large hb4

/-- Two-sided extension of `exp_sub_le_cosh_sqrt_three_div_two`: for every $u \in \mathbb{R}$,
$\mathrm{e}^u - u \le \cosh(\sqrt{3 / 2}\,|u|)$. -/
theorem exp_sub_le_cosh_sqrt_three_div_two_abs (u : ℝ) :
    Real.exp u - u ≤ Real.cosh (Real.sqrt (3 / 2) * |u|) := by
  rcases le_total 0 u with hu | hu
  · simpa [abs_of_nonneg hu] using exp_sub_le_cosh_sqrt_three_div_two hu
  · have hquad := Real.exp_le_one_add_add_sq_div_two_of_nonpos hu
    have hcosh1 : 1 + u ^ 2 / 2 ≤ Real.cosh u := one_add_half_sq_le_cosh u
    have h1le : (1 : ℝ) ≤ Real.sqrt (3 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
    have hmono : Real.cosh u ≤ Real.cosh (Real.sqrt (3 / 2) * |u|) := by
      rw [← Real.cosh_abs u, Real.cosh_le_cosh, abs_abs,
        abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg u))]
      exact le_mul_of_one_le_left (abs_nonneg u) h1le
    linarith

private lemma cosh_le_affine_of_sq_eq {s s₁ s₂ p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (hsq : s ^ 2 = p * s₁ ^ 2 + q * s₂ ^ 2) :
    Real.cosh s ≤ p * Real.cosh s₁ + q * Real.cosh s₂ := by
  have hterm : ∀ n : ℕ, s ^ (2 * n) / (2 * n)! ≤
      p * (s₁ ^ (2 * n) / (2 * n)!) + q * (s₂ ^ (2 * n) / (2 * n)!) := fun n ↦ by
    have hconv : (p * s₁ ^ 2 + q * s₂ ^ 2) ^ n ≤ p * (s₁ ^ 2) ^ n + q * (s₂ ^ 2) ^ n := by
      simpa only [smul_eq_mul] using (convexOn_pow n).2 (sq_nonneg s₁) (sq_nonneg s₂) hp hq hpq
    rw [pow_mul, hsq, pow_mul s₁, pow_mul s₂, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hconv (Nat.cast_nonneg _)
  exact hasSum_le hterm (Real.hasSum_cosh s)
    (((Real.hasSum_cosh s₁).mul_left p).add ((Real.hasSum_cosh s₂).mul_left q))

end ElementaryCosh

section PinelisOneStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous linear functional $\ell_{\lambda, x} \in H^*$ appearing in the first-order term of
Pinelis's hyperbolic cosine expansion:
$\ell_{\lambda, x}(z) = 0$ when $\|x\| = 0$, and
$\ell_{\lambda, x}(z) = \frac{\sinh(\lambda \|x\|)}{\lambda \|x\|} \lambda^2 \langle x, z \rangle$
otherwise. -/
noncomputable def pinelisLinearTerm (lam : ℝ) (x : H) : H →L[ℝ] ℝ :=
  (if ‖x‖ = 0 then 0 else Real.sinh (lam * ‖x‖) / (lam * ‖x‖)) • (lam ^ 2 • innerSL ℝ x)

lemma pinelisLinearTerm_def (lam : ℝ) (x : H) :
    pinelisLinearTerm lam x =
      (if ‖x‖ = 0 then 0 else Real.sinh (lam * ‖x‖) / (lam * ‖x‖)) • (lam ^ 2 • innerSL ℝ x) := rfl

@[simp, grind =]
theorem pinelisLinearTerm_apply (lam : ℝ) (x z : H) :
    pinelisLinearTerm lam x z =
      (if ‖x‖ = 0 then 0 else Real.sinh (lam * ‖x‖) / (lam * ‖x‖)) * (lam ^ 2 * ⟪x, z⟫) := by
  by_cases hx : ‖x‖ = 0 <;> simp [pinelisLinearTerm_def, hx]

@[simp]
theorem pinelisLinearTerm_zero_left (x : H) : pinelisLinearTerm 0 x = 0 := by
  ext z; simp

@[simp]
theorem pinelisLinearTerm_zero_right (lam : ℝ) : pinelisLinearTerm lam (0 : H) = 0 := by
  ext z; simp

/-- Operator-norm bound $\|\ell_{\lambda, x}\| \le |\lambda|\,\sinh(|\lambda|\,\|x\|)$. -/
theorem norm_pinelisLinearTerm_le (lam : ℝ) (x : H) :
    ‖pinelisLinearTerm lam x‖ ≤ |lam| * Real.sinh (|lam| * ‖x‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [pinelisLinearTerm_apply, Real.norm_eq_abs]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · by_cases hlam : lam = 0
    · simp [hlam]
    · simp only [hx, ↓reduceIte]
      have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have habs_sinh : |Real.sinh (lam * ‖x‖)| = Real.sinh (|lam| * ‖x‖) := by
        rcases lt_or_gt_of_ne hlam with hlt | hgt
        · have hneg_nn : 0 ≤ (-lam) * ‖x‖ := mul_nonneg (neg_nonneg.mpr hlt.le) hx_pos.le
          rw [show lam * ‖x‖ = -((-lam) * ‖x‖) by ring, Real.sinh_neg, abs_neg,
            abs_of_neg hlt, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hneg_nn)]
        · rw [abs_of_pos hgt, abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
      calc |(Real.sinh (lam * ‖x‖) / (lam * ‖x‖)) * (lam ^ 2 * ⟪x, z⟫)|
        _ = (Real.sinh (|lam| * ‖x‖) / (|lam| * ‖x‖)) * (|lam| ^ 2 * |⟪x, z⟫|) := by
          rw [abs_mul, abs_div, habs_sinh, abs_mul, abs_of_pos hx_pos, abs_mul, abs_pow]
        _ = |lam| * Real.sinh (|lam| * ‖x‖) * (|⟪x, z⟫| / ‖x‖) := by
          have hlam_abs : |lam| ≠ 0 := abs_ne_zero.mpr hlam
          field_simp [hx, hlam_abs]
        _ ≤ |lam| * Real.sinh (|lam| * ‖x‖) * ‖z‖ := by
          gcongr
          rw [div_le_iff₀ hx_pos, mul_comm]
          exact abs_real_inner_le_norm x z

/-- The map $x \mapsto \ell_{\lambda, x}$ is continuous from $H$ into
$H \toL[\mathbb{R}] \mathbb{R}$. -/
theorem continuous_pinelisLinearTerm (lam : ℝ) :
    Continuous (pinelisLinearTerm lam : H → H →L[ℝ] ℝ) := by
  by_cases hlam : lam = 0
  · subst hlam
    exact continuous_const.congr fun x ↦ (pinelisLinearTerm_zero_left x).symm
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, pinelisLinearTerm_zero_right, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun y ↦ norm_nonneg _) (norm_pinelisLinearTerm_le lam) ?_
      have hcont : Continuous (fun y : H ↦ |lam| * Real.sinh (|lam| * ‖y‖)) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : H))).tendsto
    · have h_ev : (fun y : H ↦ (Real.sinh (lam * ‖y‖) / (lam * ‖y‖)) • (lam ^ 2 • innerSL ℝ y))
          =ᶠ[𝓝 x] pinelisLinearTerm lam := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
        simp [pinelisLinearTerm_def, norm_eq_zero.not.mpr hy]
      refine ContinuousAt.congr ?_ h_ev
      have hc1 : Continuous (fun y : H ↦ Real.sinh (lam * ‖y‖)) :=
        Real.continuous_sinh.comp (continuous_const.mul continuous_norm)
      have hc2 : Continuous (fun y : H ↦ lam * ‖y‖) := continuous_const.mul continuous_norm
      have hc3 : Continuous (fun y : H ↦ lam ^ 2 • innerSL ℝ y) :=
        Continuous.const_smul (innerSL ℝ).continuous (lam ^ 2)
      exact (hc1.continuousAt.div hc2.continuousAt
        (mul_ne_zero hlam (norm_ne_zero_iff.mpr hx))).smul hc3.continuousAt

/-- **Pinelis's one-step hyperbolic cosine inequality in real inner product spaces.**
For every $x, z \in H$ and $\lambda \ge 0$,
$\cosh(\lambda \|x + z\|) \le \cosh(\lambda \|x\|) + \ell_{\lambda, x}(z) +
  \cosh(\lambda \|x\|)\,(\mathrm{e}^{\lambda \|z\|} - 1 - \lambda \|z\|)$. -/
theorem cosh_mul_norm_add_le_pinelis {lam : ℝ} (hlam : 0 ≤ lam) (x z : H) :
    Real.cosh (lam * ‖x + z‖) ≤
      Real.cosh (lam * ‖x‖) + pinelisLinearTerm lam x z +
        Real.cosh (lam * ‖x‖) * (Real.exp (lam * ‖z‖) - 1 - lam * ‖z‖) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  by_cases hx : ‖x‖ = 0
  · rw [norm_eq_zero.mp hx, zero_add, norm_zero, mul_zero, Real.cosh_zero,
      pinelisLinearTerm_zero_right, zero_apply, one_mul]
    have hb : 0 ≤ lam * ‖z‖ := by positivity
    have hsinh := self_le_sinh_of_nonneg hb
    linarith [Real.cosh_add_sinh (lam * ‖z‖)]
  by_cases hz : ‖z‖ = 0
  · simp [norm_eq_zero.mp hz]
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
  set a : ℝ := lam * ‖x‖
  set b : ℝ := lam * ‖z‖
  have ha_pos : 0 < a := mul_pos hlam_pos hx_pos
  have hb_pos : 0 < b := mul_pos hlam_pos hz_pos
  set c : ℝ := ⟪x, z⟫ / (‖x‖ * ‖z‖)
  have hc_abs : |c| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos hx_pos hz_pos), div_le_one (mul_pos hx_pos hz_pos)]
    exact abs_real_inner_le_norm x z
  obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp hc_abs
  set p : ℝ := (1 - c) / 2
  set q : ℝ := (1 + c) / 2
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  have hinner_eq : lam ^ 2 * ⟪x, z⟫ = a * b * c := by
    dsimp [a, b, c]
    field_simp [hx, hz]
  have hsq : (lam * ‖x + z‖) ^ 2 = p * (a - b) ^ 2 + q * (a + b) ^ 2 := by
    calc (lam * ‖x + z‖) ^ 2
      _ = lam ^ 2 * ‖x‖ ^ 2 + 2 * (lam ^ 2 * ⟪x, z⟫) + lam ^ 2 * ‖z‖ ^ 2 := by
        rw [mul_pow, norm_add_sq_real]; ring
      _ = a ^ 2 + 2 * (a * b * c) + b ^ 2 := by rw [hinner_eq]; dsimp [a, b]; ring
      _ = p * (a - b) ^ 2 + q * (a + b) ^ 2 := by dsimp [p, q]; ring
  have hconv := cosh_le_affine_of_sq_eq hp hq hpq hsq
  have haff_eq : p * Real.cosh (a - b) + q * Real.cosh (a + b) =
      Real.cosh a * Real.cosh b + c * Real.sinh a * Real.sinh b := by
    rw [Real.cosh_sub, Real.cosh_add]
    dsimp [p, q]
    ring
  have hlin_eq : pinelisLinearTerm lam x z = c * Real.sinh a * b := by
    simp only [pinelisLinearTerm_apply, hx, ↓reduceIte, hinner_eq]
    change (Real.sinh a / a) * (a * b * c) = c * Real.sinh a * b
    field_simp [ha_pos.ne']
  have hsinh_a : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha_pos.le
  have hfactor1 : 0 ≤ Real.cosh a - c * Real.sinh a := by
    have h1 : c * Real.sinh a ≤ Real.sinh a := mul_le_of_le_one_left hsinh_a hc_hi
    have h2 : 0 < Real.cosh a - Real.sinh a := by
      have := Real.cosh_sub_sinh a; linarith [Real.exp_pos (-a)]
    linarith
  have hfactor2 : 0 ≤ Real.sinh b - b := sub_nonneg.mpr (self_le_sinh_of_nonneg hb_pos.le)
  have hprod : 0 ≤ (Real.cosh a - c * Real.sinh a) * (Real.sinh b - b) :=
    mul_nonneg hfactor1 hfactor2
  have hexp_b : Real.exp b = Real.cosh b + Real.sinh b := (Real.cosh_add_sinh b).symm
  have hid : (Real.cosh a + c * Real.sinh a * b + Real.cosh a * (Real.exp b - 1 - b)) -
      (Real.cosh a * Real.cosh b + c * Real.sinh a * Real.sinh b) =
      (Real.cosh a - c * Real.sinh a) * (Real.sinh b - b) := by
    rw [hexp_b]; ring
  rw [hlin_eq]
  change Real.cosh (lam * ‖x + z‖) ≤
    Real.cosh a + c * Real.sinh a * b + Real.cosh a * (Real.exp b - 1 - b)
  linarith [hconv, haff_eq, hid, hprod]

/-- Multiplicative hyperbolic-cosine form of Pinelis's one-step inequality combining
`cosh_mul_norm_add_le_pinelis` with `exp_sub_le_cosh_sqrt_three_div_two`: for all $x, z \in H$
and $\lambda \ge 0$,
$\cosh(\lambda \|x + z\|) \le \ell_{\lambda, x}(z) +
  \cosh(\lambda \|x\|)\,\cosh(\sqrt{3 / 2}\,\lambda\,\|z\|)$. -/
theorem cosh_mul_norm_add_le_pinelis_cosh {lam : ℝ} (hlam : 0 ≤ lam) (x z : H) :
    Real.cosh (lam * ‖x + z‖) ≤
      pinelisLinearTerm lam x z +
        Real.cosh (lam * ‖x‖) * Real.cosh ((Real.sqrt (3 / 2) * lam) * ‖z‖) := by
  have h1 := cosh_mul_norm_add_le_pinelis hlam x z
  have h2 := exp_sub_le_cosh_sqrt_three_div_two (mul_nonneg hlam (norm_nonneg z))
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.cosh_pos (lam * ‖x‖)).le
  rw [mul_assoc (Real.sqrt (3 / 2)) lam ‖z‖]
  linarith

end PinelisOneStep

/-! ### 2. `HasSubgaussianCosh` Predicate and Scalar Sub-Gaussian Equivalence -/

section SubgaussianCosh

/-- A random vector $X : \Omega \to E$ satisfies the $\sigma$-sub-Gaussian hyperbolic cosine norm
condition with respect to a measure $P$ if for every $\lambda \ge 0$, $\omega \mapsto
\cosh(\lambda \|X(\omega)\|)$ is $P$-integrable and
$\int_\Omega \cosh(\lambda \|X(\omega)\|)\,\mathrm{d}P(\omega) \le \exp(\lambda^2 \sigma^2 / 2)$. -/
def HasSubgaussianCosh {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (X : Ω → E) (σ : ℝ≥0) (P : Measure Ω) : Prop :=
  ∀ lam : ℝ, 0 ≤ lam →
    Integrable (fun ω ↦ Real.cosh (lam * ‖X ω‖)) P ∧
      ∫ ω, Real.cosh (lam * ‖X ω‖) ∂P ≤ Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / 2)

lemma hasSubgaussianCosh_def {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (X : Ω → E) (σ : ℝ≥0) (P : Measure Ω) :
    HasSubgaussianCosh X σ P =
      (∀ lam : ℝ, 0 ≤ lam →
        Integrable (fun ω ↦ Real.cosh (lam * ‖X ω‖)) P ∧
          ∫ ω, Real.cosh (lam * ‖X ω‖) ∂P ≤ Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / 2)) := rfl

@[simp, grind =]
theorem hasSubgaussianCosh_iff {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {X : Ω → E} {σ : ℝ≥0} {P : Measure Ω} :
    HasSubgaussianCosh X σ P ↔
      ∀ lam : ℝ, 0 ≤ lam →
        Integrable (fun ω ↦ Real.cosh (lam * ‖X ω‖)) P ∧
          ∫ ω, Real.cosh (lam * ‖X ω‖) ∂P ≤ Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / 2) := Iff.rfl

namespace HasSubgaussianCosh

section Seminormed

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [SeminormedAddCommGroup E]
  {P : Measure Ω} {P' : Measure Ω'} {X Y : Ω → E} {σ σ' : ℝ≥0}

/-- Because $\cosh$ is even, `HasSubgaussianCosh X σ P` is equivalent to the corresponding bound
holding for all $\lambda \in \mathbb{R}$. -/
theorem forall_real_iff :
    HasSubgaussianCosh X σ P ↔
      ∀ lam : ℝ,
        Integrable (fun ω ↦ Real.cosh (lam * ‖X ω‖)) P ∧
          ∫ ω, Real.cosh (lam * ‖X ω‖) ∂P ≤ Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / 2) := by
  refine ⟨fun h lam ↦ ?_, fun h lam _ ↦ h lam⟩
  have habs := h |lam| (abs_nonneg lam)
  have heq : (fun ω ↦ Real.cosh (lam * ‖X ω‖)) = fun ω ↦ Real.cosh (|lam| * ‖X ω‖) := by
    ext ω
    rw [← Real.cosh_abs (lam * ‖X ω‖), abs_mul, abs_of_nonneg (norm_nonneg _)]
  rw [heq]
  simpa [sq_abs] using habs

/-- Integrability of $\omega \mapsto \cosh(\lambda \|X(\omega)\|)$ for all
$\lambda \in \mathbb{R}$. -/
theorem integrable_cosh (h : HasSubgaussianCosh X σ P) (lam : ℝ) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖X ω‖)) P :=
  (forall_real_iff.mp h lam).1

/-- Hyperbolic cosine moment bound for every $\lambda \in \mathbb{R}$. -/
theorem integral_cosh_le (h : HasSubgaussianCosh X σ P) (lam : ℝ) :
    ∫ ω, Real.cosh (lam * ‖X ω‖) ∂P ≤ Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / 2) :=
  (forall_real_iff.mp h lam).2

/-- Any measure supporting a `HasSubgaussianCosh` function is finite. -/
theorem isFiniteMeasure (h : HasSubgaussianCosh X σ P) : IsFiniteMeasure P :=
  (integrable_const_iff_isFiniteMeasure (c := (1 : ℝ)) one_ne_zero).mp
    (by simpa using h.integrable_cosh 0)

/-- Monotonicity of `HasSubgaussianCosh` in the scale parameter $\sigma$. -/
theorem mono (h : HasSubgaussianCosh X σ P) (hle : σ ≤ σ') : HasSubgaussianCosh X σ' P := by
  intro lam _
  refine ⟨h.integrable_cosh lam, (h.integral_cosh_le lam).trans ?_⟩
  rw [Real.exp_le_exp]
  have hsq : (σ : ℝ) ^ 2 ≤ (σ' : ℝ) ^ 2 := pow_le_pow_left₀ σ.coe_nonneg (mod_cast hle) 2
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)) zero_le_two

/-- Congruence of `HasSubgaussianCosh` under almost-everywhere norm equality. -/
theorem congr_norm (h : HasSubgaussianCosh X σ P) (heq : (fun ω ↦ ‖X ω‖) =ᵐ[P] fun ω ↦ ‖Y ω‖) :
    HasSubgaussianCosh Y σ P := by
  intro lam _
  have hcosh_eq : (fun ω ↦ Real.cosh (lam * ‖X ω‖)) =ᵐ[P] fun ω ↦ Real.cosh (lam * ‖Y ω‖) := by
    filter_upwards [heq] with ω hω using by rw [hω]
  exact ⟨(h.integrable_cosh lam).congr hcosh_eq,
    (integral_congr_ae hcosh_eq).symm.trans_le (h.integral_cosh_le lam)⟩

/-- Congruence of `HasSubgaussianCosh` under almost-everywhere equality. -/
theorem congr (h : HasSubgaussianCosh X σ P) (heq : X =ᵐ[P] Y) : HasSubgaussianCosh Y σ P :=
  h.congr_norm (heq.mono fun _ hω ↦ congrArg norm hω)

/-- Negation invariance of `HasSubgaussianCosh`. -/
theorem neg (h : HasSubgaussianCosh X σ P) : HasSubgaussianCosh (-X) σ P :=
  h.congr_norm (Eventually.of_forall fun ω ↦ (norm_neg (X ω)).symm)

/-- Scalar multiplication rule for `HasSubgaussianCosh`. -/
theorem const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : Ω → F}
    (h : HasSubgaussianCosh Z σ P) (c : ℝ) :
    HasSubgaussianCosh (fun ω ↦ c • Z ω) (‖c‖₊ * σ) P := by
  intro lam _
  simp_rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
  refine ⟨h.integrable_cosh (lam * |c|), (h.integral_cosh_le (lam * |c|)).trans_eq ?_⟩
  congr 1
  push_cast
  rw [Real.norm_eq_abs]
  ring

/-- Transfer of `HasSubgaussianCosh` along identically distributed random elements $\xi_1, \xi_2$
composed with a strongly measurable mapping $\Phi : \Xi \to E$. -/
theorem congr_identDistrib_comp {Ξ : Type*} [MeasurableSpace Ξ] {ξ₁ : Ω → Ξ} {ξ₂ : Ω' → Ξ}
    {Φ : Ξ → E} (h : HasSubgaussianCosh (fun ω ↦ Φ (ξ₂ ω)) σ P')
    (hΦ : StronglyMeasurable Φ) (hid : IdentDistrib ξ₁ ξ₂ P P') :
    HasSubgaussianCosh (fun ω ↦ Φ (ξ₁ ω)) σ P := by
  intro lam _
  let ψ : Ξ → ℝ := fun z ↦ Real.cosh (lam * ‖Φ z‖)
  have hψ : Measurable ψ :=
    Real.continuous_cosh.measurable.comp (measurable_const.mul hΦ.norm.measurable)
  have hid_ψ : IdentDistrib (ψ ∘ ξ₁) (ψ ∘ ξ₂) P P' := hid.comp hψ
  refine ⟨hid_ψ.symm.integrable_iff.mp (h.integrable_cosh lam), ?_⟩
  exact hid_ψ.integral_eq.trans_le (h.integral_cosh_le lam)

/-- Every `HasSubgaussianCosh` random vector has an almost-everywhere strongly measurable norm. -/
theorem aestronglyMeasurable_norm (h : HasSubgaussianCosh X σ P) :
    AEStronglyMeasurable (fun ω ↦ ‖X ω‖) P := by
  have hc : AEStronglyMeasurable (fun ω ↦ Real.cosh ‖X ω‖) P :=
    by simpa using (h.integrable_cosh 1).aestronglyMeasurable
  have harc : Measurable Real.arcosh := by
    unfold Real.arcosh; fun_prop
  have heq : (fun ω ↦ ‖X ω‖) = fun ω ↦ Real.arcosh (Real.cosh ‖X ω‖) := by
    ext ω; exact (Real.arcosh_cosh (norm_nonneg (X ω))).symm
  rw [heq]
  exact harc.aestronglyMeasurable.comp_aemeasurable hc.aemeasurable

/-- Every `HasSubgaussianCosh` random vector has $P$-integrable norm. -/
theorem integrable_norm (h : HasSubgaussianCosh X σ P) :
    Integrable (fun ω ↦ ‖X ω‖) P := by
  refine Integrable.mono' (by simpa using h.integrable_cosh 1) h.aestronglyMeasurable_norm ?_
  exact Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (le_abs_self _).trans (abs_le_cosh ‖X ω‖)

end Seminormed

section Normed

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] {P : Measure Ω}
  {X : Ω → F} {σ : ℝ≥0}

/-- Every almost-everywhere strongly measurable `HasSubgaussianCosh` random vector in a normed
additive commutative group is $P$-integrable. -/
theorem integrable (h : HasSubgaussianCosh X σ P) (hX : AEStronglyMeasurable X P) :
    Integrable X P :=
  (integrable_norm_iff hX).mp h.integrable_norm

/-- Every almost-everywhere strongly measurable `HasSubgaussianCosh` random vector in a normed
additive commutative group belongs to $L^2(P)$. -/
theorem memLp_two (h : HasSubgaussianCosh X σ P) (hX : AEStronglyMeasurable X P) :
    MemLp X 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hX]
  have hcosh1 : Integrable (fun ω ↦ Real.cosh ‖X ω‖) P := by simpa using h.integrable_cosh 1
  refine Integrable.mono' (hcosh1.const_mul 2) (hX.norm.pow 2) ?_
  exact Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := one_add_half_sq_le_cosh ‖X ω‖
    linarith

end Normed

end HasSubgaussianCosh

/-- Every random vector satisfies `HasSubgaussianCosh` under the zero measure. -/
theorem hasSubgaussianCosh_zero_measure {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (X : Ω → E) (σ : ℝ≥0) :
    HasSubgaussianCosh X σ (0 : Measure Ω) := by
  intro lam _; simp [Real.exp_nonneg]

/-- The zero random vector satisfies `HasSubgaussianCosh` with parameter $0$ whenever $P$ is the
zero measure or a probability measure. -/
theorem hasSubgaussianCosh_fun_zero {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {P : Measure Ω} [IsZeroOrProbabilityMeasure P] :
    HasSubgaussianCosh (fun _ : Ω ↦ (0 : E)) 0 P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | hprob
  · exact hasSubgaussianCosh_zero_measure _ 0
  · intro lam _; simp

/-- Any random vector on a probability space whose norm is almost everywhere bounded by $M$
satisfies `HasSubgaussianCosh X (Real.toNNReal M) P`. -/
theorem hasSubgaussianCosh_of_ae_norm_le {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E}
    (hX : AEStronglyMeasurable (fun ω ↦ ‖X ω‖) P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) :
    HasSubgaussianCosh X (Real.toNNReal M) P := by
  obtain ⟨ω₀, hω₀⟩ := hM.exists
  have hM0 : 0 ≤ M := (norm_nonneg (X ω₀)).trans hω₀
  intro lam hlam
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.cosh (lam * ‖X ω‖)) P :=
    Real.continuous_cosh.comp_aestronglyMeasurable (hX.const_mul lam)
  have hbd : ∀ᵐ ω ∂P, Real.cosh (lam * ‖X ω‖) ≤ Real.cosh (lam * M) := by
    filter_upwards [hM] with ω hω
    exact Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (mul_nonneg hlam (norm_nonneg _)), abs_of_nonneg (mul_nonneg hlam hM0)]
      exact mul_le_mul_of_nonneg_left hω hlam)
  have hint : Integrable (fun ω ↦ Real.cosh (lam * ‖X ω‖)) P :=
    Integrable.mono' (integrable_const (Real.cosh (lam * M))) hmeas
      (hbd.mono fun _ h ↦ (Real.norm_of_nonneg (Real.cosh_pos _).le).trans_le h)
  refine ⟨hint, (integral_mono_ae hint (integrable_const _) hbd).trans ?_⟩
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.coe_toNNReal M hM0]
  simpa [mul_pow] using Real.cosh_le_exp_half_sq (lam * M)

/-- Lipschitz increment criterion: if $G(\cdot, \omega)$ is $M$-Lipschitz on $C$ for $P$-almost
every $\omega$ and each increment norm $\|G(x, \cdot) - G(y, \cdot)\|$ is $P$-almost everywhere
measurable, then $G(x, \cdot) - G(y, \cdot)$ satisfies `HasSubgaussianCosh` with parameter
$M\,\mathrm{nndist}(x, y)$. -/
theorem hasSubgaussianCosh_sub_of_lipschitzOnWith {Ω Y₁ E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Y₁] [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Set Y₁} {G : Y₁ → Ω → E} {M : ℝ≥0}
    (hmeas : ∀ x ∈ C, ∀ y ∈ C, AEStronglyMeasurable (fun ω ↦ ‖G x ω - G y ω‖) P)
    (hlip : ∀ᵐ ω ∂P, LipschitzOnWith M (fun x ↦ G x ω) C)
    {x y : Y₁} (hx : x ∈ C) (hy : y ∈ C) :
    HasSubgaussianCosh (fun ω ↦ G x ω - G y ω) (M * nnDist x y) P := by
  have hbd : ∀ᵐ ω ∂P, ‖G x ω - G y ω‖ ≤ ((M * nnDist x y : ℝ≥0) : ℝ) := by
    filter_upwards [hlip] with ω hω
    simpa [dist_eq_norm, NNReal.coe_mul, coe_nnDist] using hω.dist_le_mul x hx y hy
  have h1 := hasSubgaussianCosh_of_ae_norm_le (hmeas x hx y hy) hbd
  rwa [Real.toNNReal_coe] at h1

/-- Every real random variable with a $c$-sub-Gaussian moment-generating function satisfies
`HasSubgaussianCosh Z c.sqrt P`. -/
theorem HasSubgaussianMGF.hasSubgaussianCosh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF Z c P) :
    HasSubgaussianCosh Z c.sqrt P := by
  intro lam _
  have heq : (fun ω ↦ Real.cosh (lam * ‖Z ω‖)) =
      fun ω ↦ (Real.exp (lam * Z ω) + Real.exp ((-lam) * Z ω)) / 2 := by
    ext ω
    rw [Real.norm_eq_abs, ← Real.cosh_abs (lam * |Z ω|), abs_mul, abs_abs, ← abs_mul,
      Real.cosh_abs, Real.cosh_eq, neg_mul]
  have hint_pos := h.integrable_exp_mul lam
  have hint_neg := h.integrable_exp_mul (-lam)
  rw [heq]
  refine ⟨(hint_pos.add hint_neg).div_const 2, ?_⟩
  rw [integral_div, integral_add hint_pos hint_neg]
  have h1 : ∫ ω, Real.exp (lam * Z ω) ∂P ≤ Real.exp ((c : ℝ) * lam ^ 2 / 2) := h.mgf_le lam
  have h2 : ∫ ω, Real.exp ((-lam) * Z ω) ∂P ≤ Real.exp ((c : ℝ) * lam ^ 2 / 2) := by
    have h2' := h.mgf_le (-lam)
    rwa [neg_sq] at h2'
  have hsq : (c.sqrt : ℝ) ^ 2 = (c : ℝ) := by exact_mod_cast NNReal.sq_sqrt c
  rw [hsq, mul_comm (lam ^ 2) (c : ℝ)]
  linarith

/-- Every centered, almost-everywhere measurable real random variable satisfying
`HasSubgaussianCosh Z τ P` with respect to a measure $P$ has a $((3 / 2)\,\tau^2)$-sub-Gaussian
moment-generating function. -/
theorem HasSubgaussianCosh.hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {τ : ℝ≥0}
    (h : HasSubgaussianCosh Z τ P) (hZ : AEStronglyMeasurable Z P) (hmean : ∫ ω, Z ω ∂P = 0) :
    HasSubgaussianMGF Z ((3 / 2 : ℝ≥0) * τ ^ 2) P where
  integrable_exp_mul t := by
    refine Integrable.mono' ((h.integrable_cosh |t|).const_mul 2)
      (Real.continuous_exp.comp_aestronglyMeasurable (hZ.const_mul t)) ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (t * Z ω)
        _ ≤ Real.exp (|t * Z ω|) := Real.exp_le_exp.mpr (le_abs_self _)
        _ = Real.exp (|t| * ‖Z ω‖) := by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ 2 * Real.cosh (|t| * ‖Z ω‖) := exp_le_two_mul_cosh _
  mgf_le t := by
    have hZ_int : Integrable Z P := h.integrable hZ
    have hexp_int : Integrable (fun ω ↦ Real.exp (t * Z ω)) P := by
      refine Integrable.mono' ((h.integrable_cosh |t|).const_mul 2)
        (Real.continuous_exp.comp_aestronglyMeasurable (hZ.const_mul t))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact (Real.exp_le_exp.mpr (le_abs_self _)).trans
            (by rw [abs_mul, Real.norm_eq_abs]; exact exp_le_two_mul_cosh _))
    have hpt : ∀ ω, Real.exp (t * Z ω) - t * Z ω ≤
        Real.cosh ((Real.sqrt (3 / 2) * |t|) * ‖Z ω‖) := fun ω ↦ by
      simpa [abs_mul, Real.norm_eq_abs, mul_assoc] using
        exp_sub_le_cosh_sqrt_three_div_two_abs (t * Z ω)
    have hint_le : ∫ ω, (Real.exp (t * Z ω) - t * Z ω) ∂P ≤
        ∫ ω, Real.cosh ((Real.sqrt (3 / 2) * |t|) * ‖Z ω‖) ∂P :=
      integral_mono (f := fun ω ↦ Real.exp (t * Z ω) - t * Z ω)
        (hexp_int.sub (hZ_int.const_mul t)) (h.integrable_cosh (Real.sqrt (3 / 2) * |t|)) hpt
    rw [integral_sub hexp_int (hZ_int.const_mul t), integral_const_mul, hmean, mul_zero,
      sub_zero] at hint_le
    refine hint_le.trans ((h.integral_cosh_le (Real.sqrt (3 / 2) * |t|)).trans_eq ?_)
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), sq_abs]
    push_cast
    ring

/-- Equivalence between `HasSubgaussianCosh` (with some $\tau > 0$) and `HasSubgaussianMGF` for
centered real random variables with respect to a measure $P$. -/
theorem exists_hasSubgaussianCosh_iff_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z P) (hmean : ∫ ω, Z ω ∂P = 0) :
    (∃ τ : ℝ≥0, 0 < τ ∧ HasSubgaussianCosh Z τ P) ↔ ∃ c : ℝ≥0, HasSubgaussianMGF Z c P := by
  refine ⟨fun ⟨τ, _, hτ⟩ ↦ ⟨(3 / 2 : ℝ≥0) * τ ^ 2, hτ.hasSubgaussianMGF hZ hmean⟩,
    fun ⟨c, hc⟩ ↦ ?_⟩
  let c' : ℝ≥0 := max c 1
  have hc' : HasSubgaussianMGF Z c' P :=
    ⟨hc.integrable_exp_mul, fun t ↦ (hc.mgf_le t).trans <| Real.exp_le_exp.mpr <|
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mod_cast le_max_left c 1) (sq_nonneg t)) zero_le_two⟩
  exact ⟨c'.sqrt, NNReal.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right c 1)),
    hc'.hasSubgaussianCosh⟩

end SubgaussianCosh

/-! ### 3. Expected Finite Maximum under `HasSubgaussianCosh` -/

section FiniteMaximum

variable {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] {P : Measure Ω}

/-- Integrability of $\max_{k \in s} \|W_k(\omega)\|$ for a nonempty finite family of
`HasSubgaussianCosh` random vectors. -/
theorem integrable_sup'_norm_of_hasSubgaussianCosh {s : Finset ι} (hs : s.Nonempty)
    {W : ι → Ω → E} {σ : ℝ≥0} (hW : ∀ k ∈ s, HasSubgaussianCosh (W k) σ P) :
    Integrable (fun ω ↦ s.sup' hs (fun k ↦ ‖W k ω‖)) P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun k ↦ ‖W k ω‖)) P := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using (hW a (Finset.mem_singleton_self a)).aestronglyMeasurable_norm
    | cons a t hat hne ih =>
      have heq :
          (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun k ↦ ‖W k ω‖)) =
            fun ω ↦ ‖W a ω‖ ⊔ t.sup' hne (fun k ↦ ‖W k ω‖) :=
        funext fun _ ↦ Finset.sup'_cons hne _
      rw [heq]
      exact (hW a (Finset.mem_cons_self a t)).aestronglyMeasurable_norm.sup
        (ih fun k hk ↦ hW k (Finset.mem_cons_of_mem hk))
  refine Integrable.mono' (integrable_finsetSum s fun k hk ↦ (hW k hk).integrable_norm) haesm ?_
  exact Eventually.of_forall fun ω ↦ by
    have hnn : 0 ≤ s.sup' hs (fun k ↦ ‖W k ω‖) := by
      obtain ⟨k₀, hk₀⟩ := hs
      exact (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖W k ω‖) hk₀)
    rw [Real.norm_of_nonneg hnn]
    exact Finset.sup'_le hs _ fun k hk ↦
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (W j ω)) hk

/-- **Expected finite maximum inequality under `HasSubgaussianCosh` (Finset norm form).**
For any nonempty finite set $s$ and random vectors $(W_k)_{k \in s}$ satisfying
`HasSubgaussianCosh (W k) σ P` on a probability space,
$\mathbb{E}[\max_{k \in s} \|W_k\|] \le \sigma \sqrt{2 \ln(2 |s|)}$. -/
theorem integral_sup'_norm_le_of_hasSubgaussianCosh [IsProbabilityMeasure P] {s : Finset ι}
    (hs : s.Nonempty) {W : ι → Ω → E} {σ : ℝ≥0} (hW : ∀ k ∈ s, HasSubgaussianCosh (W k) σ P) :
    ∫ ω, s.sup' hs (fun k ↦ ‖W k ω‖) ∂P ≤ (σ : ℝ) * Real.sqrt (2 * Real.log (2 * s.card)) := by
  let M : Ω → ℝ := fun ω ↦ s.sup' hs (fun k ↦ ‖W k ω‖)
  have hM_int : Integrable M P := integrable_sup'_norm_of_hasSubgaussianCosh hs hW
  set m : ℝ := ∫ ω, M ω ∂P
  have hcard1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have h2card_pos : 0 < (2 : ℝ) * s.card := by linarith
  have hlog_pos : 0 < Real.log (2 * s.card) := Real.log_pos (by linarith)
  have h_for_lam : ∀ lam : ℝ, 0 < lam →
      m ≤ Real.log (2 * s.card) / lam + lam * (σ : ℝ) ^ 2 / 2 := by
    intro lam hlam
    have hbound_exp : ∀ ω, Real.exp (lam * M ω) ≤ ∑ k ∈ s, 2 * Real.cosh (lam * ‖W k ω‖) := by
      intro ω
      obtain ⟨k₀, hk₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun k ↦ ‖W k ω‖)
      change Real.exp (lam * s.sup' hs (fun k ↦ ‖W k ω‖)) ≤ _
      rw [heq]
      exact (exp_le_two_mul_cosh _).trans
        (Finset.single_le_sum (f := fun k ↦ 2 * Real.cosh (lam * ‖W k ω‖))
          (fun _ _ ↦ by positivity) hk₀)
    have hexp_int : Integrable (fun ω ↦ Real.exp (lam * M ω)) P :=
      Integrable.mono'
        (integrable_finsetSum s fun k hk ↦ ((hW k hk).integrable_cosh lam).const_mul 2)
        (Real.continuous_exp.comp_aestronglyMeasurable (hM_int.aestronglyMeasurable.const_mul lam))
        (Eventually.of_forall fun ω ↦
          (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hbound_exp ω))
    have hjensen : Real.exp (lam * m) ≤ ∫ ω, Real.exp (lam * M ω) ∂P := by
      have h1 : ∀ ω, 1 + lam * (M ω - m) ≤ Real.exp (-lam * m) * Real.exp (lam * M ω) := fun ω ↦ by
        calc 1 + lam * (M ω - m)
          _ ≤ Real.exp (lam * (M ω - m)) := by linarith [Real.add_one_le_exp (lam * (M ω - m))]
          _ = Real.exp (-lam * m) * Real.exp (lam * M ω) := by rw [← Real.exp_add]; ring_nf
      have hsub_int : Integrable (fun ω ↦ M ω - m) P := hM_int.sub (integrable_const m)
      have hint1 : ∫ ω, (1 + lam * (M ω - m)) ∂P ≤
          ∫ ω, Real.exp (-lam * m) * Real.exp (lam * M ω) ∂P :=
        integral_mono (f := fun ω ↦ 1 + lam * (M ω - m))
          ((integrable_const 1).add (hsub_int.const_mul lam))
          (hexp_int.const_mul (Real.exp (-lam * m))) h1
      rw [integral_add (integrable_const 1) (hsub_int.const_mul lam),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_sub hM_int (integrable_const m), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self, mul_zero, add_zero, integral_const_mul] at hint1
      have hmul := mul_le_mul_of_nonneg_left hint1 (Real.exp_pos (lam * m)).le
      have hzero : lam * m + -lam * m = 0 := by ring
      rwa [mul_one, ← mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, one_mul] at hmul
    have hsum_le : ∫ ω, Real.exp (lam * M ω) ∂P ≤
        (2 * s.card) * Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / 2) := by
      calc ∫ ω, Real.exp (lam * M ω) ∂P
        _ ≤ ∫ ω, (∑ k ∈ s, 2 * Real.cosh (lam * ‖W k ω‖)) ∂P :=
          integral_mono hexp_int
            (integrable_finsetSum s fun k hk ↦ ((hW k hk).integrable_cosh lam).const_mul 2)
            hbound_exp
        _ = ∑ k ∈ s, 2 * ∫ ω, Real.cosh (lam * ‖W k ω‖) ∂P := by
          rw [integral_finsetSum s fun k hk ↦ ((hW k hk).integrable_cosh lam).const_mul 2]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul 2 _
        _ ≤ ∑ _k ∈ s, 2 * Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / 2) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left ((hW k hk).integral_cosh_le lam) zero_le_two
        _ = (2 * s.card) * Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hlog := Real.log_le_log (Real.exp_pos _) (hjensen.trans hsum_le)
    rw [Real.log_exp, Real.log_mul h2card_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [← le_div_iff₀' hlam] at hlog
    refine hlog.trans_eq ?_
    field_simp [hlam.ne']
  rcases eq_zero_or_pos σ with rfl | hσ
  · simp only [NNReal.coe_zero, zero_mul]
    by_contra! hm_pos
    have hlam_pos : 0 < (Real.log (2 * s.card) + 1) / m := by positivity
    have hbad := h_for_lam ((Real.log (2 * s.card) + 1) / m) hlam_pos
    simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, add_zero] at hbad
    have hcalc : Real.log (2 * s.card) / ((Real.log (2 * s.card) + 1) / m) < m := by
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  · have hσ' : (0 : ℝ) < σ := mod_cast hσ
    set R : ℝ := Real.sqrt (2 * Real.log (2 * s.card))
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR_sq : R ^ 2 = 2 * Real.log (2 * s.card) := Real.sq_sqrt (by positivity)
    let lam₀ : ℝ := R / (σ : ℝ)
    refine (h_for_lam lam₀ (div_pos hR_pos hσ')).trans_eq ?_
    dsimp [lam₀]
    have hlog_eq : Real.log (2 * s.card) = R ^ 2 / 2 := by linarith
    rw [hlog_eq]
    field_simp [hσ'.ne', hR_pos.ne']
    ring

/-- Integrability of $\max_{k \in \iota} |Z_k(\omega)|$ for a nonempty finite family of real
`HasSubgaussianCosh` random variables. -/
theorem integrable_sup'_abs_of_hasSubgaussianCosh [Fintype ι] [Nonempty ι]
    {Z : ι → Ω → ℝ} {σ : ℝ≥0} (hZ : ∀ k, HasSubgaussianCosh (Z k) σ P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |Z k ω|)) P := by
  simpa only [Real.norm_eq_abs] using
    integrable_sup'_norm_of_hasSubgaussianCosh Finset.univ_nonempty fun k _ ↦ hZ k

/-- **Expected finite maximum inequality for real `HasSubgaussianCosh` random variables.**
For any nonempty finite index type $\iota$ and real random variables $(Z_k)_{k \in \iota}$
satisfying `HasSubgaussianCosh (Z k) σ P` on a probability space,
$\mathbb{E}[\max_{k \in \iota} |Z_k|] \le \sigma \sqrt{2 \ln(2 |\iota|)}$. -/
theorem integral_sup'_abs_le_of_hasSubgaussianCosh [IsProbabilityMeasure P] [Fintype ι]
    [Nonempty ι] {Z : ι → Ω → ℝ} {σ : ℝ≥0} (hZ : ∀ k, HasSubgaussianCosh (Z k) σ P) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |Z k ω|) ∂P ≤
      (σ : ℝ) * Real.sqrt (2 * Real.log (2 * Fintype.card ι)) := by
  simpa only [Real.norm_eq_abs, Finset.card_univ] using
    integral_sup'_norm_le_of_hasSubgaussianCosh Finset.univ_nonempty fun k _ ↦ hZ k

end FiniteMaximum

/-! ### 4. Pinelis–Milz Hilbert Sum Bound and Yurinsky $L^2$ Sample-Mean Bound -/

private lemma memLp_finset_sum_two {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {Z : ι → Ω → E} (s : Finset ι)
    (hZ : ∀ i ∈ s, MemLp (Z i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hstep := (hZ a (mem_insert_self a t)).add
      (ih fun i hi ↦ hZ i (mem_insert_of_mem hi))
    have heq : (Z a + fun ω ↦ ∑ i ∈ t, Z i ω) =ᵐ[P] fun ω ↦ ∑ i ∈ insert a t, Z i ω :=
      Eventually.of_forall fun ω ↦ by
        change Z a ω + ∑ i ∈ t, Z i ω = ∑ i ∈ insert a t, Z i ω
        exact (Finset.sum_insert (f := fun i ↦ Z i ω) ha).symm
    exact hstep.ae_eq heq

section PinelisMilzSum

variable {Ω ι Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integrable_and_integral_cosh_norm_sum_comp_aux {ξ : ι → Ω → Ξ}
    (h_indep : iIndepFun ξ P) {s : Finset ι} (hξ : ∀ i ∈ s, AEMeasurable (ξ i) P)
    {Φ : ι → Ξ → H} (hΦ_meas : ∀ i ∈ s, AEStronglyMeasurable (Φ i) (P.map (ξ i)))
    (hΦ_mean : ∀ i ∈ s, ∫ ω, Φ i (ξ i ω) ∂P = 0)
    {τ : ℝ≥0} (hΦ_cosh : ∀ i ∈ s, HasSubgaussianCosh (fun ω ↦ Φ i (ξ i ω)) τ P)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Φ i (ξ i ω)‖)) P ∧
      ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Φ i (ξ i ω)‖) ∂P ≤
        Real.exp (3 * lam ^ 2 * (τ : ℝ) ^ 2 * s.card / 4) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hξ_t : ∀ i ∈ t, AEMeasurable (ξ i) P := fun i hi ↦ hξ i (mem_insert_of_mem hi)
    have hΦ_meas_t : ∀ i ∈ t, AEStronglyMeasurable (Φ i) (P.map (ξ i)) :=
      fun i hi ↦ hΦ_meas i (mem_insert_of_mem hi)
    have hΦ_mean_t : ∀ i ∈ t, ∫ ω, Φ i (ξ i ω) ∂P = 0 :=
      fun i hi ↦ hΦ_mean i (mem_insert_of_mem hi)
    have hΦ_cosh_t : ∀ i ∈ t, HasSubgaussianCosh (fun ω ↦ Φ i (ξ i ω)) τ P :=
      fun i hi ↦ hΦ_cosh i (mem_insert_of_mem hi)
    obtain ⟨hint_t, hbound_t⟩ := ih hξ_t hΦ_meas_t hΦ_mean_t hΦ_cosh_t
    have hξ_a : AEMeasurable (ξ a) P := hξ a (mem_insert_self a t)
    have hΦ_meas_a : AEStronglyMeasurable (Φ a) (P.map (ξ a)) := hΦ_meas a (mem_insert_self a t)
    have hΦ_mean_a : ∫ ω, Φ a (ξ a ω) ∂P = 0 := hΦ_mean a (mem_insert_self a t)
    have hΦ_cosh_a : HasSubgaussianCosh (fun ω ↦ Φ a (ξ a ω)) τ P :=
      hΦ_cosh a (mem_insert_self a t)
    let Xt : Ω → (t → Ξ) := fun ω (j : t) ↦ ξ j.val ω
    have hXt_meas : AEMeasurable Xt P := AEMeasurable.of_eval fun j ↦ hξ_t j.val j.property
    have hind_sub : iIndepFun (fun i : ({a} ∪ t : Finset ι) ↦ ξ i.val) P :=
      h_indep.precomp Subtype.val_injective
    have hind_Xt_a : Xt ⟂ᵢ[P] ξ a := by
      let embS : t ↪ ({a} ∪ t : Finset ι) :=
        ⟨fun j ↦ ⟨j.val, mem_union_right _ j.property⟩, fun j₁ j₂ h ↦ by
          have hv : j₁.val = j₂.val := congrArg (Subtype.val : ({a} ∪ t : Finset ι) → ι) h
          exact Subtype.ext hv⟩
      let S' : Finset ({a} ∪ t : Finset ι) := t.attach.map embS
      let T' : Finset ({a} ∪ t : Finset ι) := {⟨a, mem_union_left _ (mem_singleton_self a)⟩}
      have hdisj : Disjoint S' T' := by
        rw [Finset.disjoint_singleton_right]
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨⟨j, hj⟩, _, heq⟩
        have hja : j = a := congrArg (Subtype.val : ({a} ∪ t : Finset ι) → ι) heq
        exact ha (hja ▸ hj)
      have h1 := hind_sub.indepFun_finset₀ S' T' hdisj fun i ↦ by
        rcases mem_union.mp i.property with hi | hi
        · rw [mem_singleton.mp hi]; exact hξ_a
        · exact hξ_t i.val hi
      let φL : (S' → Ξ) → (t → Ξ) := fun u j ↦
        u ⟨embS j, Finset.mem_map.mpr ⟨j, mem_attach _ _, rfl⟩⟩
      let φR : (T' → Ξ) → Ξ := fun v ↦
        v ⟨⟨a, mem_union_left _ (mem_singleton_self a)⟩, mem_singleton_self _⟩
      have hφL : Measurable φL := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hφR : Measurable φR := measurable_pi_apply _
      exact h1.comp hφL hφR
    have hmap_Xt : P.map Xt = Measure.pi (fun j : t ↦ P.map (ξ j.val)) := by
      have hind_t : iIndepFun (fun j : t ↦ ξ j.val) P := h_indep.precomp Subtype.val_injective
      exact hind_t.map_fun_eq_pi_map fun j ↦ hξ_t j.val j.property
    let St : (t → Ξ) → H := fun u ↦ ∑ j : t, Φ j.val (u j)
    have hSt_meas : AEStronglyMeasurable St (P.map Xt) := by
      rw [hmap_Xt]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hΦ_meas_t j.val j.property).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_eval (fun i : t ↦ P.map (ξ i.val)) j)
    have hSt_comp_eq : ∀ ω, St (Xt ω) = ∑ i ∈ t, Φ i (ξ i ω) := fun ω ↦
      Finset.sum_coe_sort t (fun i ↦ Φ i (ξ i ω))
    let f_cosh : (t → Ξ) → ℝ := fun u ↦ Real.cosh (lam * ‖St u‖)
    let g_cosh : Ξ → ℝ := fun v ↦ Real.cosh ((Real.sqrt (3 / 2) * lam) * ‖Φ a v‖)
    have hf_cosh_meas : AEStronglyMeasurable f_cosh (P.map Xt) :=
      Real.continuous_cosh.comp_aestronglyMeasurable (hSt_meas.norm.const_mul lam)
    have hg_cosh_meas : AEStronglyMeasurable g_cosh (P.map (ξ a)) :=
      Real.continuous_cosh.comp_aestronglyMeasurable (hΦ_meas_a.norm.const_mul _)
    have hf_cosh_int : Integrable (fun ω ↦ f_cosh (Xt ω)) P := by
      simpa only [f_cosh, hSt_comp_eq] using hint_t
    have hg_cosh_int : Integrable (fun ω ↦ g_cosh (ξ a ω)) P :=
      hΦ_cosh_a.integrable_cosh (Real.sqrt (3 / 2) * lam)
    have hind_fg : (f_cosh ∘ Xt) ⟂ᵢ[P] (g_cosh ∘ ξ a) :=
      hind_Xt_a.comp₀ hXt_meas hξ_a hf_cosh_meas.aemeasurable hg_cosh_meas.aemeasurable
    have hprod_int : Integrable (fun ω ↦ f_cosh (Xt ω) * g_cosh (ξ a ω)) P :=
      hind_fg.integrable_mul hf_cosh_int hg_cosh_int
    have hprod_eq : ∫ ω, f_cosh (Xt ω) * g_cosh (ξ a ω) ∂P =
        (∫ ω, f_cosh (Xt ω) ∂P) * ∫ ω, g_cosh (ξ a ω) ∂P :=
      hind_Xt_a.integral_fun_comp_mul_comp hXt_meas hξ_a hf_cosh_meas hg_cosh_meas
    let f_lin : (t → Ξ) → (H →L[ℝ] ℝ) := fun u ↦ pinelisLinearTerm lam (St u)
    have hf_lin_meas : AEStronglyMeasurable f_lin (P.map Xt) :=
      (continuous_pinelisLinearTerm lam).comp_aestronglyMeasurable hSt_meas
    have hf_lin_map_int : Integrable f_lin (P.map Xt) := by
      have hcomp_int : Integrable (fun ω ↦ f_lin (Xt ω)) P := by
        refine Integrable.mono' (hf_cosh_int.const_mul |lam|)
          (hf_lin_meas.comp_aemeasurable hXt_meas) (Eventually.of_forall fun ω ↦ ?_)
        refine (norm_pinelisLinearTerm_le lam (St (Xt ω))).trans ?_
        have h1 : Real.sinh (|lam| * ‖St (Xt ω)‖) ≤ Real.cosh (lam * ‖St (Xt ω)‖) := by
          have hsc : Real.sinh (|lam| * ‖St (Xt ω)‖) ≤ Real.cosh (|lam| * ‖St (Xt ω)‖) := by
            rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(|lam| * ‖St (Xt ω)‖))]
          simpa [abs_of_nonneg hlam, f_cosh] using hsc
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)
      exact (integrable_map_measure hf_lin_meas hXt_meas).mpr hcomp_int
    have hg_a_int : Integrable (fun ω ↦ Φ a (ξ a ω)) P :=
      hΦ_cosh_a.integrable (hΦ_meas_a.comp_aemeasurable hξ_a)
    have hg_a_map_int : Integrable (Φ a) (P.map (ξ a)) :=
      (integrable_map_measure hΦ_meas_a hξ_a).mpr hg_a_int
    let B : (H →L[ℝ] ℝ) →L[ℝ] H →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (H →L[ℝ] ℝ)
    have hlin_int : Integrable (fun ω ↦ pinelisLinearTerm lam (St (Xt ω)) (Φ a (ξ a ω))) P := by
      let mH : MeasurableSpace H := borel H
      have : BorelSpace H := ⟨rfl⟩
      let mDual : MeasurableSpace (H →L[ℝ] ℝ) := borel (H →L[ℝ] ℝ)
      have : BorelSpace (H →L[ℝ] ℝ) := ⟨rfl⟩
      have hind_lin : (f_lin ∘ Xt) ⟂ᵢ[P] (Φ a ∘ ξ a) :=
        hind_Xt_a.comp₀ hXt_meas hξ_a hf_lin_meas.aemeasurable hΦ_meas_a.aemeasurable
      exact hind_lin.integrable_bilin
        ((integrable_map_measure hf_lin_meas hXt_meas).mp hf_lin_map_int) hg_a_int B
    have hlin_zero : ∫ ω, pinelisLinearTerm lam (St (Xt ω)) (Φ a (ξ a ω)) ∂P = 0 := by
      have hbil := hind_Xt_a.integral_bilin_comp_comp hXt_meas hξ_a hf_lin_map_int hg_a_map_int B
      change ∫ ω, pinelisLinearTerm lam (St (Xt ω)) (Φ a (ξ a ω)) ∂P =
        (∫ ω, f_lin (Xt ω) ∂P) (∫ ω, Φ a (ξ a ω) ∂P) at hbil
      rw [hbil, hΦ_mean_a, map_zero]
    have hsum_eq : ∀ ω, ∑ i ∈ insert a t, Φ i (ξ i ω) = St (Xt ω) + Φ a (ξ a ω) := fun ω ↦ by
      rw [Finset.sum_insert ha, hSt_comp_eq, add_comm]
    have hsum_meas :
        AEStronglyMeasurable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ insert a t, Φ i (ξ i ω)‖)) P := by
      simp_rw [hsum_eq]
      exact Real.continuous_cosh.comp_aestronglyMeasurable
        (((hSt_meas.comp_aemeasurable hXt_meas).add
          (hΦ_meas_a.comp_aemeasurable hξ_a)).norm.const_mul lam)
    have hpt_le : ∀ ω, Real.cosh (lam * ‖∑ i ∈ insert a t, Φ i (ξ i ω)‖) ≤
        pinelisLinearTerm lam (St (Xt ω)) (Φ a (ξ a ω)) + f_cosh (Xt ω) * g_cosh (ξ a ω) :=
      fun ω ↦ by
        rw [hsum_eq]
        exact cosh_mul_norm_add_le_pinelis_cosh hlam (St (Xt ω)) (Φ a (ξ a ω))
    have hsum_int : Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ insert a t, Φ i (ξ i ω)‖)) P :=
      Integrable.mono' (hlin_int.norm.add hprod_int) hsum_meas (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
        exact (hpt_le ω).trans (add_le_add_left (le_abs_self _) _))
    refine ⟨hsum_int, ?_⟩
    calc ∫ ω, Real.cosh (lam * ‖∑ i ∈ insert a t, Φ i (ξ i ω)‖) ∂P
      _ ≤ ∫ ω, (pinelisLinearTerm lam (St (Xt ω)) (Φ a (ξ a ω)) +
            f_cosh (Xt ω) * g_cosh (ξ a ω)) ∂P :=
        integral_mono hsum_int (hlin_int.add hprod_int) hpt_le
      _ = (∫ ω, f_cosh (Xt ω) ∂P) * ∫ ω, g_cosh (ξ a ω) ∂P := by
        rw [integral_add hlin_int hprod_int, hlin_zero, zero_add, hprod_eq]
      _ ≤ Real.exp (3 * lam ^ 2 * (τ : ℝ) ^ 2 * t.card / 4) *
            Real.exp ((Real.sqrt (3 / 2) * lam) ^ 2 * (τ : ℝ) ^ 2 / 2) := by
        have ht' : ∫ ω, f_cosh (Xt ω) ∂P ≤ Real.exp (3 * lam ^ 2 * (τ : ℝ) ^ 2 * t.card / 4) := by
          simpa only [f_cosh, hSt_comp_eq] using hbound_t
        exact mul_le_mul ht' (hΦ_cosh_a.integral_cosh_le (Real.sqrt (3 / 2) * lam))
          (integral_nonneg fun _ ↦ (Real.cosh_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (3 * lam ^ 2 * (τ : ℝ) ^ 2 * (insert a t).card / 4) := by
        rw [← Real.exp_add, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
          mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        congr 1; ring

/-- Integrability of $\cosh(\lambda \|\sum_{i \in s} \Phi_i(\xi_i(\omega))\|_H)$ for mutually
independent random elements $\xi_i$ and centered `HasSubgaussianCosh` Hilbert-space mappings
$\Phi_i$ (requiring no measurable structure or separability on $H$). -/
theorem iIndepFun.integrable_cosh_norm_sum_comp {ξ : ι → Ω → Ξ}
    (h_indep : iIndepFun ξ P) {s : Finset ι} (hξ : ∀ i ∈ s, AEMeasurable (ξ i) P)
    {Φ : ι → Ξ → H} (hΦ_meas : ∀ i ∈ s, AEStronglyMeasurable (Φ i) (P.map (ξ i)))
    (hΦ_mean : ∀ i ∈ s, ∫ ω, Φ i (ξ i ω) ∂P = 0)
    {τ : ℝ≥0} (hΦ_cosh : ∀ i ∈ s, HasSubgaussianCosh (fun ω ↦ Φ i (ξ i ω)) τ P)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Φ i (ξ i ω)‖)) P :=
  (integrable_and_integral_cosh_norm_sum_comp_aux h_indep hξ hΦ_meas hΦ_mean hΦ_cosh hlam).1

/-- **Pinelis–Milz Hilbert-space hyperbolic cosine sum bound (random-element form).**
For mutually independent $\xi_i : \Omega \to \Xi$ and centered mappings $\Phi_i : \Xi \to H$
into a real Hilbert space $H$ satisfying `HasSubgaussianCosh (fun ω ↦ Φ i (ξ i ω)) τ P`,
for every $\lambda \ge 0$,
$\mathbb{E}[\cosh(\lambda \|\sum_{i \in s} \Phi_i(\xi_i)\|_H)] \le
  \exp(3 \lambda^2 \tau^2 |s| / 4)$. -/
theorem iIndepFun.integral_cosh_norm_sum_comp_le {ξ : ι → Ω → Ξ}
    (h_indep : iIndepFun ξ P) {s : Finset ι} (hξ : ∀ i ∈ s, AEMeasurable (ξ i) P)
    {Φ : ι → Ξ → H} (hΦ_meas : ∀ i ∈ s, AEStronglyMeasurable (Φ i) (P.map (ξ i)))
    (hΦ_mean : ∀ i ∈ s, ∫ ω, Φ i (ξ i ω) ∂P = 0)
    {τ : ℝ≥0} (hΦ_cosh : ∀ i ∈ s, HasSubgaussianCosh (fun ω ↦ Φ i (ξ i ω)) τ P)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Φ i (ξ i ω)‖) ∂P ≤
      Real.exp (3 * lam ^ 2 * (τ : ℝ) ^ 2 * s.card / 4) :=
  (integrable_and_integral_cosh_norm_sum_comp_aux h_indep hξ hΦ_meas hΦ_mean hΦ_cosh hlam).2

/-- Sample-average corollary (random-element form): for $N > 0$ mutually independent random
elements $\xi : \mathrm{Fin}\,N \to \Omega \to \Xi$ and centered `HasSubgaussianCosh` mappings
$\Phi_i : \Xi \to H$, the empirical average $N^{-1} \sum_{i=1}^N \Phi_i(\xi_i)$ satisfies
`HasSubgaussianCosh` with parameter $\sqrt{3 / 2}\,\tau / \sqrt{N}$. -/
theorem iIndepFun.hasSubgaussianCosh_inv_smul_sum_comp {N : ℕ} (hN : 0 < N) {ξ : Fin N → Ω → Ξ}
    (h_indep : iIndepFun ξ P) (hξ : ∀ i, AEMeasurable (ξ i) P)
    {Φ : Fin N → Ξ → H} (hΦ_meas : ∀ i, AEStronglyMeasurable (Φ i) (P.map (ξ i)))
    (hΦ_mean : ∀ i, ∫ ω, Φ i (ξ i ω) ∂P = 0)
    {τ : ℝ≥0} (hΦ_cosh : ∀ i, HasSubgaussianCosh (fun ω ↦ Φ i (ξ i ω)) τ P) :
    HasSubgaussianCosh (fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, Φ i (ξ i ω))
      (Real.toNNReal (Real.sqrt (3 / 2) * (τ : ℝ) / Real.sqrt N)) P := by
  intro lam hlam
  have hNr_pos : (0 : ℝ) < N := mod_cast hN
  have hlam' : 0 ≤ lam * (N : ℝ)⁻¹ := mul_nonneg hlam (inv_nonneg.mpr hNr_pos.le)
  have hnorm_eq : ∀ ω, lam * ‖(N : ℝ)⁻¹ • ∑ i : Fin N, Φ i (ξ i ω)‖ =
      (lam * (N : ℝ)⁻¹) * ‖∑ i : Fin N, Φ i (ξ i ω)‖ := fun ω ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNr_pos.le), mul_assoc]
  simp_rw [hnorm_eq]
  refine ⟨h_indep.integrable_cosh_norm_sum_comp (fun i _ ↦ hξ i) (fun i _ ↦ hΦ_meas i)
      (fun i _ ↦ hΦ_mean i) (fun i _ ↦ hΦ_cosh i) hlam', ?_⟩
  refine (h_indep.integral_cosh_norm_sum_comp_le (fun i _ ↦ hξ i) (fun i _ ↦ hΦ_meas i)
    (fun i _ ↦ hΦ_mean i) (fun i _ ↦ hΦ_cosh i) hlam').trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, Real.coe_toNNReal _ (by positivity)]
  congr 1
  have hs3 : Real.sqrt (3 / 2) ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr_pos.le
  rw [div_pow, mul_pow (Real.sqrt (3 / 2)), hs3, hsN]
  field_simp [hNr_pos.ne']
  ring

/-- **Yurinsky $L^2$ sample-mean norm bound (random-element form).**
For $N > 0$ mutually independent random elements $\xi : \mathrm{Fin}\,N \to \Omega \to \Xi$ and
centered square-integrable Hilbert-space mappings $\Phi_i : \Xi \to H$ satisfying
$\mathbb{E}[\|\Phi_i(\xi_i)\|_H^2] \le v$, one has
$\mathbb{E}[\|N^{-1} \sum_{i=1}^N \Phi_i(\xi_i)\|_H] \le \sqrt{v / N}$. -/
theorem iIndepFun.integral_norm_inv_smul_sum_comp_le_sqrt {N : ℕ} (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} (h_indep : iIndepFun ξ P)
    {Φ : Fin N → Ξ → H} (hΦ_meas : ∀ i, StronglyMeasurable (Φ i))
    (hΦ_lp : ∀ i, MemLp (fun ω ↦ Φ i (ξ i ω)) 2 P)
    (hΦ_mean : ∀ i, ∫ ω, Φ i (ξ i ω) ∂P = 0)
    {v : ℝ} (hΦ_sq : ∀ i, ∫ ω, ‖Φ i (ξ i ω)‖ ^ 2 ∂P ≤ v) :
    ∫ ω, ‖(N : ℝ)⁻¹ • ∑ i : Fin N, Φ i (ξ i ω)‖ ∂P ≤ Real.sqrt (v / N) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let Z : Fin N → Ω → H := fun i ω ↦ Φ i (ξ i ω)
  have hZ_indep : iIndepFun Z P := h_indep.comp Φ (fun i ↦ (hΦ_meas i).measurable)
  have hNr_pos : (0 : ℝ) < N := mod_cast hN
  have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin N, Z i ω) 2 P :=
    memLp_finset_sum_two Finset.univ fun i _ ↦ hΦ_lp i
  have hsum_sq_int : Integrable (fun ω ↦ ‖∑ i : Fin N, Z i ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hsum_lp.aestronglyMeasurable).mp hsum_lp
  have hsum_norm_int : Integrable (fun ω ↦ ‖∑ i : Fin N, Z i ω‖) P :=
    (hsum_lp.integrable one_le_two).norm
  have horth : ∫ ω, ‖∑ i : Fin N, Z i ω‖ ^ 2 ∂P = ∑ i : Fin N, ∫ ω, ‖Z i ω‖ ^ 2 ∂P :=
    TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (fun i _ ↦ hΦ_lp i) (fun i _ ↦ hΦ_mean i)
      (fun i _ j _ hij ↦ hZ_indep.indepFun hij)
  have hsq_le : ∫ ω, ‖∑ i : Fin N, Z i ω‖ ^ 2 ∂P ≤ (N : ℝ) * v := by
    rw [horth]
    exact (Finset.sum_le_sum fun i _ ↦ hΦ_sq i).trans_eq (by simp)
  have hjensen : (∫ ω, ‖∑ i : Fin N, Z i ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖∑ i : Fin N, Z i ω‖ ^ 2 ∂P := by
    set m : ℝ := ∫ ω, ‖∑ i : Fin N, Z i ω‖ ∂P
    have h0 : 0 ≤ ∫ ω, (‖∑ i : Fin N, Z i ω‖ - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (‖∑ i : Fin N, Z i ω‖ - m) ^ 2 =
        ‖∑ i : Fin N, Z i ω‖ ^ 2 - (2 * m * ‖∑ i : Fin N, Z i ω‖ - m ^ 2) := fun _ ↦ by ring
    simp_rw [hexp] at h0
    have hlin : Integrable (fun ω ↦ 2 * m * ‖∑ i : Fin N, Z i ω‖ - m ^ 2) P :=
      (hsum_norm_int.const_mul (2 * m)).sub (integrable_const (m ^ 2))
    rw [integral_sub hsum_sq_int hlin,
      integral_sub (hsum_norm_int.const_mul (2 * m)) (integrable_const (m ^ 2)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
    dsimp [m] at h0 ⊢
    linarith
  simp_rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNr_pos.le), integral_const_mul]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow]
  have hbound := mul_le_mul_of_nonneg_left (hjensen.trans hsq_le)
    (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹)
  refine hbound.trans_eq ?_
  field_simp [hNr_pos.ne']

end PinelisMilzSum

section PinelisMilzDirect

variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- Integrability of $\cosh(\lambda \|\sum_{i \in s} Z_i(\omega)\|_H)$ for mutually independent,
centered, almost-everywhere strongly measurable Hilbert-space random vectors satisfying
`HasSubgaussianCosh` (with no separability assumption on $H$). -/
theorem iIndepFun.integrable_cosh_norm_sum {Z : ι → Ω → H}
    (h_indep : iIndepFun Z P) {s : Finset ι} (hZ_meas : ∀ i ∈ s, AEStronglyMeasurable (Z i) P)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0)
    {τ : ℝ≥0} (hZ_cosh : ∀ i ∈ s, HasSubgaussianCosh (Z i) τ P) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i ∈ s, Z i ω‖)) P :=
  h_indep.integrable_cosh_norm_sum_comp (Φ := fun _ x ↦ x)
    (fun i hi ↦ (hZ_meas i hi).aemeasurable)
    (fun i hi ↦ (hZ_meas i hi).aestronglyMeasurable_id_map) hZ_mean hZ_cosh hlam

/-- **Pinelis–Milz Hilbert-space hyperbolic cosine sum bound (Finset form).**
For mutually independent, centered, almost-everywhere strongly measurable random vectors
$Z_i : \Omega \to H$ into a real Borel Hilbert space $H$ satisfying `HasSubgaussianCosh (Z i) τ P`,
for every $\lambda \ge 0$,
$\mathbb{E}[\cosh(\lambda \|\sum_{i \in s} Z_i\|_H)] \le \exp(3 \lambda^2 \tau^2 |s| / 4)$. -/
theorem iIndepFun.integral_cosh_norm_sum_le {Z : ι → Ω → H}
    (h_indep : iIndepFun Z P) {s : Finset ι} (hZ_meas : ∀ i ∈ s, AEStronglyMeasurable (Z i) P)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0)
    {τ : ℝ≥0} (hZ_cosh : ∀ i ∈ s, HasSubgaussianCosh (Z i) τ P) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.cosh (lam * ‖∑ i ∈ s, Z i ω‖) ∂P ≤
      Real.exp (3 * lam ^ 2 * (τ : ℝ) ^ 2 * s.card / 4) :=
  h_indep.integral_cosh_norm_sum_comp_le (Φ := fun _ x ↦ x)
    (fun i hi ↦ (hZ_meas i hi).aemeasurable)
    (fun i hi ↦ (hZ_meas i hi).aestronglyMeasurable_id_map) hZ_mean hZ_cosh hlam

/-- Integrability of $\cosh(\lambda \|\sum_{i=1}^N Z_i(\omega)\|_H)$ on `Fin N`. -/
theorem integrable_cosh_norm_sum_fin {N : ℕ} {Z : Fin N → Ω → H}
    (h_indep : iIndepFun Z P) (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) P)
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {τ : ℝ≥0} (hZ_cosh : ∀ i, HasSubgaussianCosh (Z i) τ P) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.cosh (lam * ‖∑ i : Fin N, Z i ω‖)) P :=
  h_indep.integrable_cosh_norm_sum (s := Finset.univ) (fun i _ ↦ hZ_meas i)
    (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_cosh i) hlam

/-- **Pinelis–Milz Hilbert-space hyperbolic cosine sum bound on `Fin N`.**
For mutually independent, centered, almost-everywhere strongly measurable random vectors
$Z : \mathrm{Fin}\,N \to \Omega \to H$ satisfying `HasSubgaussianCosh (Z i) τ P`, for every
$\lambda \ge 0$,
$\mathbb{E}[\cosh(\lambda \|\sum_{i=1}^N Z_i\|_H)] \le \exp(3 \lambda^2 \tau^2 N / 4)$. -/
theorem integral_cosh_norm_sum_fin_le {N : ℕ} {Z : Fin N → Ω → H}
    (h_indep : iIndepFun Z P) (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) P)
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {τ : ℝ≥0} (hZ_cosh : ∀ i, HasSubgaussianCosh (Z i) τ P) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.cosh (lam * ‖∑ i : Fin N, Z i ω‖) ∂P ≤
      Real.exp (3 * lam ^ 2 * (τ : ℝ) ^ 2 * N / 4) := by
  simpa using h_indep.integral_cosh_norm_sum_le (s := Finset.univ) (fun i _ ↦ hZ_meas i)
    (fun i _ ↦ hZ_mean i) (fun i _ ↦ hZ_cosh i) hlam

/-- Sample-average corollary on `Fin N`: for $N > 0$ mutually independent, centered,
`HasSubgaussianCosh (Z i) τ P` Hilbert-space random vectors, $N^{-1} \sum_{i=1}^N Z_i$ satisfies
`HasSubgaussianCosh` with parameter $\sqrt{3 / 2}\,\tau / \sqrt{N}$. -/
theorem hasSubgaussianCosh_inv_smul_sum_fin {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω → H}
    (h_indep : iIndepFun Z P) (hZ_meas : ∀ i, AEStronglyMeasurable (Z i) P)
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {τ : ℝ≥0} (hZ_cosh : ∀ i, HasSubgaussianCosh (Z i) τ P) :
    HasSubgaussianCosh (fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, Z i ω)
      (Real.toNNReal (Real.sqrt (3 / 2) * (τ : ℝ) / Real.sqrt N)) P :=
  h_indep.hasSubgaussianCosh_inv_smul_sum_comp hN (Φ := fun _ x ↦ x)
    (fun i ↦ (hZ_meas i).aemeasurable)
    (fun i ↦ (hZ_meas i).aestronglyMeasurable_id_map) hZ_mean hZ_cosh

/-- **Yurinsky $L^2$ sample-mean norm bound on `Fin N`.**
If $N > 0$ and $Z : \mathrm{Fin}\,N \to \Omega \to H$ are mutually independent, centered,
square-integrable Hilbert-space random vectors with $\mathbb{E}[\|Z_i\|_H^2] \le v$, then
$\mathbb{E}[\|N^{-1} \sum_{i=1}^N Z_i\|_H] \le \sqrt{v / N}$. -/
theorem integral_norm_inv_smul_sum_fin_le_sqrt {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω → H}
    (h_indep : iIndepFun Z P) (hZ_lp : ∀ i, MemLp (Z i) 2 P)
    (hZ_mean : ∀ i, ∫ ω, Z i ω ∂P = 0) {v : ℝ} (hZ_sq : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P ≤ v) :
    ∫ ω, ‖(N : ℝ)⁻¹ • ∑ i : Fin N, Z i ω‖ ∂P ≤ Real.sqrt (v / N) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hNr_pos : (0 : ℝ) < N := mod_cast hN
  have hsum_lp : MemLp (fun ω ↦ ∑ i : Fin N, Z i ω) 2 P :=
    memLp_finset_sum_two Finset.univ fun i _ ↦ hZ_lp i
  have hsum_sq_int : Integrable (fun ω ↦ ‖∑ i : Fin N, Z i ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hsum_lp.aestronglyMeasurable).mp hsum_lp
  have hsum_norm_int : Integrable (fun ω ↦ ‖∑ i : Fin N, Z i ω‖) P :=
    (hsum_lp.integrable one_le_two).norm
  have horth : ∫ ω, ‖∑ i : Fin N, Z i ω‖ ^ 2 ∂P = ∑ i : Fin N, ∫ ω, ‖Z i ω‖ ^ 2 ∂P :=
    TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (fun i _ ↦ hZ_lp i) (fun i _ ↦ hZ_mean i)
      (fun i _ j _ hij ↦ h_indep.indepFun hij)
  have hsq_le : ∫ ω, ‖∑ i : Fin N, Z i ω‖ ^ 2 ∂P ≤ (N : ℝ) * v :=
    horth.trans_le ((Finset.sum_le_sum fun i _ ↦ hZ_sq i).trans_eq (by simp))
  have hjensen : (∫ ω, ‖∑ i : Fin N, Z i ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖∑ i : Fin N, Z i ω‖ ^ 2 ∂P := by
    set m : ℝ := ∫ ω, ‖∑ i : Fin N, Z i ω‖ ∂P
    have h0 : 0 ≤ ∫ ω, (‖∑ i : Fin N, Z i ω‖ - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    simp_rw [show ∀ ω, (‖∑ i : Fin N, Z i ω‖ - m) ^ 2 =
        ‖∑ i : Fin N, Z i ω‖ ^ 2 - (2 * m * ‖∑ i : Fin N, Z i ω‖ - m ^ 2) from
      fun _ ↦ by ring] at h0
    have hlin : Integrable (fun ω ↦ 2 * m * ‖∑ i : Fin N, Z i ω‖ - m ^ 2) P :=
      (hsum_norm_int.const_mul (2 * m)).sub (integrable_const (m ^ 2))
    rw [integral_sub hsum_sq_int hlin,
      integral_sub (hsum_norm_int.const_mul (2 * m)) (integrable_const (m ^ 2)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
    dsimp [m] at h0 ⊢
    linarith
  simp_rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNr_pos.le), integral_const_mul]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow]
  refine (mul_le_mul_of_nonneg_left (hjensen.trans hsq_le) (by positivity)).trans_eq ?_
  field_simp [hNr_pos.ne']

end PinelisMilzDirect

/-! ### 5. Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)` over the Rademacher law: a centered,
almost-surely unit-norm random vector satisfying `HasSubgaussianCosh X 1 P` and not vanishing
almost everywhere. -/
theorem exists_nontrivial_hasSubgaussianCosh_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Ω → EuclideanSpace ℝ (Fin 2)),
      AEStronglyMeasurable X P ∧ ∫ ω, X ω ∂P = 0 ∧ ¬ (X =ᵐ[P] 0) ∧
        HasSubgaussianCosh X 1 P := by
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ r • e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hX_meas : AEStronglyMeasurable X P :=
    (continuous_id.smul continuous_const).aestronglyMeasurable
  have hX_mean : ∫ r, X r ∂P = 0 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp [X]
  have hX_ne : ¬ (X =ᵐ[P] 0) := by
    intro hae
    rw [Filter.EventuallyEq, ae_iff] at hae
    have hsub : ({(1 : ℝ)} : Set ℝ) ⊆ {r : ℝ | ¬ X r = 0} := by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      simp [X, e₀]
    have hmass : P {(1 : ℝ)} = 1 / 2 := by
      simp [P, TauCeti.Probability.rademacherMeasure_singleton]
    have hle : P {(1 : ℝ)} ≤ P {r : ℝ | ¬ X r = 0} := measure_mono hsub
    simp only [Pi.zero_apply] at hae
    rw [hmass, hae] at hle
    norm_num at hle
  have hnorm_le : ∀ᵐ r ∂P, ‖X r‖ ≤ 1 := by
    rw [eventually_iff, mem_ae_iff]
    dsimp only [P]
    rw [TauCeti.Probability.rademacherMeasure_eq]
    simp [X, he₀]
  refine ⟨ℝ, inferInstance, inferInstance, P, inferInstance, X, hX_meas, hX_mean, hX_ne, ?_⟩
  simpa using hasSubgaussianCosh_of_ae_norm_le hX_meas.norm hnorm_le

private lemma half_pow_succ_mul_two_pow_div_two (n : ℕ) :
    (1 / 2 : ℝ≥0∞) ^ (n + 1) * ENNReal.ofReal ((2 : ℝ) ^ n / 2) = 1 / 4 := by
  rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_div]
    rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  | succ k ih =>
    have hhalf2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
      rw [one_div]; exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
    rw [pow_succ (1 / 2 : ℝ≥0∞) (k + 1), pow_succ (2 : ℝ≥0∞) k]
    calc (1 / 2 : ℝ≥0∞) ^ (k + 1) * (1 / 2) * (2 ^ k * 2 / 2)
      _ = (1 / 2 : ℝ≥0∞) ^ (k + 1) * (2 ^ k / 2) * ((1 / 2) * 2) := by
        simp only [div_eq_mul_inv]; ring
      _ = (1 / 4 : ℝ≥0∞) * 1 := by rw [ih, hhalf2]
      _ = 1 / 4 := mul_one _

/-- Nontrivial negative witness on `EuclideanSpace ℝ (Fin 2)`: a dyadic geometric probability
measure on $\mathbb{N}$ and a strongly measurable Hilbert-space random vector $X(n) = n e_0$ that
fails `HasSubgaussianCosh X σ P` for every $\sigma \ge 0$. -/
theorem exists_nontrivial_not_hasSubgaussianCosh_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Ω → EuclideanSpace ℝ (Fin 2)),
      AEStronglyMeasurable X P ∧ ∀ σ : ℝ≥0, ¬ HasSubgaussianCosh X σ P := by
  let w : ℕ → ℝ≥0∞ := fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)
  let P : Measure ℕ := Measure.sum (fun n ↦ w n • Measure.dirac n)
  have hP_univ : P Set.univ = 1 := by
    simp only [P, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, w, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let X : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (n : ℝ) • e₀
  have hX_meas : AEStronglyMeasurable X P := (measurable_of_countable X).aestronglyMeasurable
  refine ⟨ℕ, inferInstance, inferInstance, P, hP_prob, X, hX_meas, fun σ hcosh ↦ ?_⟩
  have hint := (hcosh 1 zero_le_one).1
  have hfin : (∫⁻ n, ENNReal.ofReal (Real.cosh (n : ℝ)) ∂P) < ⊤ := by
    have hlt := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_def] at hlt
    convert hlt using 3 with n
    rw [one_mul, Real.eNorm_eq_ofReal (Real.cosh_pos _).le]
    congr 2
    rw [norm_smul, he₀, mul_one, Real.norm_natCast]
  have hdiv : (∫⁻ n, ENNReal.ofReal (Real.cosh (n : ℝ)) ∂P) = ⊤ := by
    rw [lintegral_sum_measure]
    refine top_unique <| calc
      (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 / 4 : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
      _ ≤ ∑' n : ℕ, ∫⁻ m, ENNReal.ofReal (Real.cosh (m : ℝ)) ∂(w n • Measure.dirac n) := by
        refine CompleteLattice.summable.tsum_le_tsum (fun n ↦ ?_) CompleteLattice.summable
        rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _)]
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hcosh_ge : (2 : ℝ) ^ n / 2 ≤ Real.cosh (n : ℝ) := by
          have hpow : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
            calc (2 : ℝ) ^ n
              _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ zero_le_two hexp1 n
              _ = Real.exp ((n : ℝ) * 1) := (Real.exp_natCast_mul n 1).symm
              _ = Real.exp (n : ℝ) := by rw [mul_one]
          rw [Real.cosh_eq]
          linarith [Real.exp_pos (-(n : ℝ))]
        calc (1 / 4 : ℝ≥0∞)
          _ = w n * ENNReal.ofReal ((2 : ℝ) ^ n / 2) :=
            (half_pow_succ_mul_two_pow_div_two n).symm
          _ ≤ w n * ENNReal.ofReal (Real.cosh (n : ℝ)) := by
            gcongr
  exact hfin.ne hdiv

end Witnesses

end ProbabilityTheory
