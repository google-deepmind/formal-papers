module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Real Two-Variable Jacobi Theta Series in Nome Parameterization

This module defines the real two-variable Jacobi theta series
$\vartheta(r, \alpha) = 1 + 2 \sum_{n = 0}^{\infty} r^{(n + 1)^2} \cos(2(n + 1)\alpha)$ on
$(-1, 1) \times \mathbb{R}$, bridges it for $0 < r < 1$ to Mathlib's complex two-variable Jacobi
theta function $\theta(z, \tau)$, deduces the real trigonometric Jacobi triple product identity
\[
  \vartheta(r, \alpha)
  = \prod_{m = 0}^{\infty} (1 - r^{2(m + 1)})
    \bigl(1 + 2 \cos(2\alpha)\, r^{2m + 1} + r^{4m + 2}\bigr)
\]
for all $|r| < 1$, and establishes strict positivity $\vartheta(r, \alpha) > 0$ as well as strict
monotonicity of $\alpha \mapsto \vartheta(r, \alpha)$ with respect to $\cos(2\alpha)$ for
$0 < r < 1$.

## Main declarations

- `Real.jacobiThetaSeries`, `Real.jacobiThetaSeries_def`, `Real.jacobiThetaSeries_zero_left`:
  the real Jacobi theta series $\vartheta(r, \alpha)$, its definitional unfolding, and
  $\vartheta(0, \alpha) = 1$.
- `Real.jacobiTheta₂_eq_ofReal_jacobiThetaSeries`, `Real.jacobiThetaSeries_eq_re_jacobiTheta₂`:
  $\theta(\alpha / \pi,\, i (-\log r / \pi)) = \vartheta(r, \alpha)$ in $\mathbb{C}$ (and its real
  part projection) for $0 < r < 1$.
- `Real.jacobiThetaSeries_eq_tprod`: the real Jacobi triple product for $|r| < 1$ and
  $\alpha \in \mathbb{R}$.
- `Real.jacobiThetaSeries_pos`: strict positivity $\vartheta(r, \alpha) > 0$ for $|r| < 1$.
- `Real.jacobiThetaSeries_lt_of_cos_two_mul_lt`: strict monotonicity
  $\vartheta(r, \alpha) < \vartheta(r, \beta)$ whenever $0 < r < 1$ and
  $\cos(2\alpha) < \cos(2\beta)$.
- `Real.jacobiThetaSeries_half_sub_div_cos_sub_pos`: strict positivity of
  $(\vartheta(r, u / 2) - \vartheta(r, v / 2)) / (\cos u - \cos v)$ for $0 < r < 1$ and
  $\cos v < \cos u$.

## References

* Paweł J. Szabłowski, *Stationary, Markov, stochastic processes with polynomial conditional
  moments and continuous paths*, arXiv:2206.11798 (2022) (source licensed under CC BY 4.0).
-/

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace Real

/-- The real two-variable Jacobi theta series in nome parameterization:
$\vartheta(r, \alpha) = 1 + 2 \sum_{n = 0}^{\infty} r^{(n + 1)^2} \cos(2 (n + 1) \alpha)$. -/
@[expose] public def jacobiThetaSeries (r α : ℝ) : ℝ :=
  1 + 2 * ∑' n : ℕ, r ^ ((n + 1) ^ 2) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * α)

/-- Definitional unfolding of `Real.jacobiThetaSeries`. -/
public lemma jacobiThetaSeries_def (r α : ℝ) :
    jacobiThetaSeries r α =
      1 + 2 * ∑' n : ℕ, r ^ ((n + 1) ^ 2) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * α) := rfl

/-- At $r = 0$, the real Jacobi theta series identically equals $1$. -/
@[simp]
public theorem jacobiThetaSeries_zero_left (α : ℝ) : jacobiThetaSeries 0 α = 1 := by
  rw [jacobiThetaSeries_def]
  have h0 : ∀ n : ℕ, (0 : ℝ) ^ ((n + 1) ^ 2) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * α) = 0 :=
    fun n ↦ by rw [zero_pow (pow_ne_zero 2 (Nat.succ_ne_zero n)), zero_mul]
  simp_rw [h0]; simp

private lemma complex_natAbs_sq (n : ℤ) : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
    simp only [Int.cast_natCast, Nat.cast_pow]
  · conv_rhs => rw [h]
    simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_pow, neg_sq]

private lemma exp_mul_I_add_exp_neg_mul_I (x : ℝ) :
    cexp ((x : ℂ) * I) + cexp (-((x : ℂ) * I)) = ((2 * Real.cos x : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, show -((x : ℂ) * I) = (-(x : ℂ)) * I by ring,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  push_cast; ring

private lemma im_I_mul_neg_log_div_pi {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))).im := by
  rw [show (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))).im = -Real.log r / Real.pi by simp]
  exact div_pos (neg_pos.mpr (Real.log_neg hr₀ hr₁)) Real.pi_pos

private lemma jacobiTheta₂_term_bridge {r : ℝ} (hr₀ : 0 < r) (n : ℤ) (α : ℝ) :
    jacobiTheta₂_term n ((α : ℂ) / (Real.pi : ℂ))
        (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) =
      ((r ^ (n.natAbs ^ 2) : ℝ) : ℂ) * cexp (2 * ((n : ℂ) * (α : ℂ)) * Complex.I) := by
  simp only [jacobiTheta₂_term]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((α : ℂ) / (Real.pi : ℂ)) =
      2 * ((n : ℂ) * (α : ℂ)) * Complex.I := by field_simp [hpi]
  have h2 : (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 *
      (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) =
      (((n.natAbs ^ 2 : ℕ) * Real.log r : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, complex_natAbs_sq,
      show (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 *
          (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) =
        ((Real.pi : ℂ) / (Real.pi : ℂ)) * (Complex.I * Complex.I) *
          (-(n : ℂ) ^ 2 * (Real.log r : ℂ)) by ring, div_self hpi, Complex.I_mul_I]
    ring
  rw [h1, h2, add_comm, Complex.exp_add, ← Complex.ofReal_exp, exp_natCast_mul, Real.exp_log hr₀]

private lemma jacobiTheta₂_term_pair_bridge {r : ℝ} (hr₀ : 0 < r) (n : ℕ) (α : ℝ) :
    jacobiTheta₂_term ((n : ℤ) + 1) ((α : ℂ) / (Real.pi : ℂ))
        (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) +
      jacobiTheta₂_term (-((n : ℤ) + 1)) ((α : ℂ) / (Real.pi : ℂ))
        (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) =
      ((2 * (r ^ ((n + 1) ^ 2) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ) := by
  rw [jacobiTheta₂_term_bridge hr₀ ((n : ℤ) + 1) α,
    jacobiTheta₂_term_bridge hr₀ (-((n : ℤ) + 1)) α,
    show (((n : ℤ) + 1).natAbs ^ 2) = (n + 1) ^ 2 by rw [← Int.natCast_add_one, Int.natAbs_natCast],
    show ((-((n : ℤ) + 1)).natAbs ^ 2) = (n + 1) ^ 2 by
      rw [Int.natAbs_neg, ← Int.natCast_add_one, Int.natAbs_natCast], ← mul_add,
    show 2 * ((((n : ℤ) + 1 : ℤ) : ℂ) * (α : ℂ)) * Complex.I =
      ((2 * ((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show 2 * (((-((n : ℤ) + 1) : ℤ) : ℂ) * (α : ℂ)) * Complex.I =
      -(((2 * ((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    exp_mul_I_add_exp_neg_mul_I]
  push_cast; ring

/-- For $0 < r < 1$ and $\alpha \in \mathbb{R}$, Mathlib's complex two-variable Jacobi theta
function at $z = \alpha / \pi$ and $\tau = i (-\log r / \pi)$ equals the real Jacobi theta
series coerced to $\mathbb{C}$. -/
public theorem jacobiTheta₂_eq_ofReal_jacobiThetaSeries {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (α : ℝ) :
    jacobiTheta₂ ((α : ℂ) / (Real.pi : ℂ))
        (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) =
      ((jacobiThetaSeries r α : ℝ) : ℂ) := by
  have hsum := (summable_jacobiTheta₂_term_iff
    ((α : ℂ) / (Real.pi : ℂ)) (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ)))).mpr
    (im_I_mul_neg_log_div_pi hr₀ hr₁)
  have hpos : Summable fun n : ℕ ↦
      jacobiTheta₂_term ((n : ℤ) + 1) ((α : ℂ) / (Real.pi : ℂ))
        (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) :=
    hsum.comp_injective fun a b h ↦ by omega
  have hneg : Summable fun n : ℕ ↦
      jacobiTheta₂_term (-((n : ℤ) + 1)) ((α : ℂ) / (Real.pi : ℂ))
        (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) :=
    hsum.comp_injective fun a b h ↦ by omega
  have h0 : jacobiTheta₂_term 0 ((α : ℂ) / (Real.pi : ℂ))
      (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) = 1 := by simp [jacobiTheta₂_term]
  calc jacobiTheta₂ ((α : ℂ) / (Real.pi : ℂ))
          (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ)))
      = (∑' n : ℕ, jacobiTheta₂_term ((n : ℤ) + 1) ((α : ℂ) / (Real.pi : ℂ))
            (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ)))) +
          jacobiTheta₂_term 0 ((α : ℂ) / (Real.pi : ℂ))
            (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) +
          ∑' n : ℕ, jacobiTheta₂_term (-((n : ℤ) + 1)) ((α : ℂ) / (Real.pi : ℂ))
            (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) :=
        tsum_of_add_one_of_neg_add_one hpos hneg
    _ = 1 + ∑' n : ℕ,
          (jacobiTheta₂_term ((n : ℤ) + 1) ((α : ℂ) / (Real.pi : ℂ))
              (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ))) +
            jacobiTheta₂_term (-((n : ℤ) + 1)) ((α : ℂ) / (Real.pi : ℂ))
              (Complex.I * (-(Real.log r : ℂ) / (Real.pi : ℂ)))) := by
        rw [h0, add_comm _ 1, add_assoc, ← hpos.tsum_add hneg]
    _ = 1 + ∑' n : ℕ,
          ((2 * (r ^ ((n + 1) ^ 2) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ) := by
        simp_rw [jacobiTheta₂_term_pair_bridge hr₀]
    _ = ((jacobiThetaSeries r α : ℝ) : ℂ) := by
        rw [jacobiThetaSeries_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.ofReal_tsum]
        simp_rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; rw [tsum_mul_left]

/-- For $0 < r < 1$ and $\alpha \in \mathbb{R}$, the real Jacobi theta series coincides with the
real part of Mathlib's two-variable Jacobi theta function at $z = \alpha / \pi$ and
$\tau = i (-\log r / \pi)$. -/
public theorem jacobiThetaSeries_eq_re_jacobiTheta₂ {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (α : ℝ) :
    jacobiThetaSeries r α =
      (jacobiTheta₂ (α / Real.pi) (Complex.I * (-Real.log r / Real.pi))).re := by
  rw [jacobiTheta₂_eq_ofReal_jacobiThetaSeries hr₀ hr₁ α, Complex.ofReal_re]

private def tripleFactor (r α : ℝ) (m : ℕ) : ℝ :=
  (1 - r ^ (2 * (m + 1))) * (1 + 2 * Real.cos (2 * α) * r ^ (2 * m + 1) + r ^ (4 * m + 2))

private lemma summable_norm_tripleFactor_sub_one {r : ℝ} (hr : |r| < 1) (α : ℝ) :
    Summable fun m : ℕ ↦ ‖tripleFactor r α m - 1‖ := by
  refine ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left 7).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [Real.norm_eq_abs]; set x := r ^ (2 * m + 1)
  have hx : |x| ≤ |r| ^ m := by
    rw [abs_pow]; exact pow_le_pow_of_le_one (abs_nonneg r) hr.le (by omega)
  have hx1 : |x| ≤ 1 := hx.trans (pow_le_one₀ (abs_nonneg r) hr.le)
  have h1 : r ^ (2 * (m + 1)) = r * x := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
  have h2 : r ^ (4 * m + 2) = x ^ 2 := by simp only [x, ← pow_mul]; congr 1; ring
  have hrewrite : tripleFactor r α m - 1 =
      x * (2 * Real.cos (2 * α) - r - 2 * Real.cos (2 * α) * r * x + x - r * x ^ 2) := by
    simp only [tripleFactor, h1, h2]; ring
  have hcr : |Real.cos (2 * α)| * |r| ≤ 1 :=
    (mul_le_mul (Real.abs_cos_le_one _) hr.le (abs_nonneg r) zero_le_one).trans_eq (one_mul 1)
  have hcrx : |Real.cos (2 * α)| * |r| * |x| ≤ 1 :=
    (mul_le_mul hcr hx1 (abs_nonneg x) zero_le_one).trans_eq (one_mul 1)
  have hrx2 : |r| * |x| ^ 2 ≤ 1 :=
    (mul_le_mul hr.le (pow_le_one₀ (abs_nonneg x) hx1) (sq_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hinner :
      |2 * Real.cos (2 * α) - r - 2 * Real.cos (2 * α) * r * x + x - r * x ^ 2| ≤ 7 := by
    have htri :
        |2 * Real.cos (2 * α) - r - 2 * Real.cos (2 * α) * r * x + x - r * x ^ 2| ≤
          |2 * Real.cos (2 * α)| + |r| + |2 * Real.cos (2 * α) * r * x| + |x| + |r * x ^ 2| := by
      linarith [abs_sub (2 * Real.cos (2 * α) - r - 2 * Real.cos (2 * α) * r * x + x) (r * x ^ 2),
        abs_add_le (2 * Real.cos (2 * α) - r - 2 * Real.cos (2 * α) * r * x) x,
        abs_sub (2 * Real.cos (2 * α) - r) (2 * Real.cos (2 * α) * r * x),
        abs_sub (2 * Real.cos (2 * α)) r]
    simp only [abs_mul, abs_pow, Nat.abs_ofNat] at htri
    have := Real.abs_cos_le_one (2 * α); linarith
  rw [hrewrite, abs_mul]
  exact (mul_le_mul hx hinner (abs_nonneg _) (pow_nonneg (abs_nonneg r) _)).trans_eq (mul_comm _ _)

private lemma multipliable_tripleFactor {r : ℝ} (hr : |r| < 1) (α : ℝ) :
    Multipliable (tripleFactor r α) :=
  (multipliable_one_add_of_summable (summable_norm_tripleFactor_sub_one hr α)).congr
    fun m ↦ add_sub_cancel 1 (tripleFactor r α m)

private lemma complex_tripleFactor_eq (r α : ℝ) (m : ℕ) :
    (1 - (r : ℂ) ^ (2 * (m + 1))) *
        (1 + (r : ℂ) ^ (2 * m + 1) * cexp ((α : ℂ) * I) ^ 2) *
        (1 + (r : ℂ) ^ (2 * m + 1) / cexp ((α : ℂ) * I) ^ 2) =
      ((tripleFactor r α m : ℝ) : ℂ) := by
  have hy2 : cexp ((α : ℂ) * I) ^ 2 = cexp (((2 * α : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have hy2_div : (r : ℂ) ^ (2 * m + 1) / cexp ((α : ℂ) * I) ^ 2 =
      (r : ℂ) ^ (2 * m + 1) * cexp (-(((2 * α : ℝ) : ℂ) * I)) := by
    rw [hy2, div_eq_mul_inv, Complex.exp_neg]
  have hpow : ((r : ℂ) ^ (2 * m + 1)) ^ 2 = ((r ^ (4 * m + 2) : ℝ) : ℂ) := by
    push_cast; rw [← pow_mul]; congr 1; ring
  have hexp1 : cexp (((2 * α : ℝ) : ℂ) * I) * cexp (-(((2 * α : ℝ) : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [hy2_div, hy2]
  have halg : (1 - (r : ℂ) ^ (2 * (m + 1))) *
        (1 + (r : ℂ) ^ (2 * m + 1) * cexp (((2 * α : ℝ) : ℂ) * I)) *
        (1 + (r : ℂ) ^ (2 * m + 1) * cexp (-(((2 * α : ℝ) : ℂ) * I))) =
      (1 - (r : ℂ) ^ (2 * (m + 1))) *
        (1 + (r : ℂ) ^ (2 * m + 1) *
          (cexp (((2 * α : ℝ) : ℂ) * I) + cexp (-(((2 * α : ℝ) : ℂ) * I))) +
          ((r : ℂ) ^ (2 * m + 1)) ^ 2 *
            (cexp (((2 * α : ℝ) : ℂ) * I) * cexp (-(((2 * α : ℝ) : ℂ) * I)))) := by ring
  rw [halg, exp_mul_I_add_exp_neg_mul_I, hexp1, hpow]
  simp only [tripleFactor]; push_cast; ring

private lemma complex_tripleSum_pair_eq (r α : ℝ) (n : ℕ) :
    (r : ℂ) ^ (((n : ℤ) + 1).natAbs ^ 2) * cexp ((α : ℂ) * I) ^ (2 * ((n : ℤ) + 1)) +
      (r : ℂ) ^ ((-((n : ℤ) + 1)).natAbs ^ 2) * cexp ((α : ℂ) * I) ^ (2 * (-((n : ℤ) + 1))) =
      ((2 * (r ^ ((n + 1) ^ 2) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ) := by
  have hp1 : (((n : ℤ) + 1).natAbs ^ 2) = (n + 1) ^ 2 := by
    rw [← Int.natCast_add_one, Int.natAbs_natCast]
  have hp2 : ((-((n : ℤ) + 1)).natAbs ^ 2) = (n + 1) ^ 2 := by
    rw [Int.natAbs_neg, ← Int.natCast_add_one, Int.natAbs_natCast]
  have he1 : cexp ((α : ℂ) * I) ^ (2 * ((n : ℤ) + 1)) =
      cexp (((2 * ((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
  have he2 : cexp ((α : ℂ) * I) ^ (2 * (-((n : ℤ) + 1))) =
      cexp (-(((2 * ((n + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
  rw [hp1, hp2, he1, he2, ← mul_add, exp_mul_I_add_exp_neg_mul_I]
  push_cast; ring

/-- **Jacobi triple product** in real trigonometric form: for every $r \in (-1, 1)$ and
$\alpha \in \mathbb{R}$,
\[
  1 + 2 \sum_{n = 0}^{\infty} r^{(n + 1)^2} \cos(2(n + 1)\alpha)
  = \prod_{m = 0}^{\infty} (1 - r^{2(m + 1)})
    \bigl(1 + 2 \cos(2\alpha)\, r^{2m + 1} + r^{4m + 2}\bigr).
\] -/
public theorem jacobiThetaSeries_eq_tprod {r : ℝ} (hr : |r| < 1) (α : ℝ) :
    jacobiThetaSeries r α =
      ∏' m : ℕ, (1 - r ^ (2 * (m + 1))) *
        (1 + 2 * Real.cos (2 * α) * r ^ (2 * m + 1) + r ^ (4 * m + 2)) := by
  change jacobiThetaSeries r α = ∏' m : ℕ, tripleFactor r α m
  have hx : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hy : cexp ((α : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hid := Complex.jacobi_triple_product hx hy
  have hprod_eq :
      (∏' m : ℕ, (1 - (r : ℂ) ^ (2 * (m + 1))) *
        (1 + (r : ℂ) ^ (2 * m + 1) * cexp ((α : ℂ) * I) ^ 2) *
        (1 + (r : ℂ) ^ (2 * m + 1) / cexp ((α : ℂ) * I) ^ 2)) =
      ((∏' m : ℕ, tripleFactor r α m : ℝ) : ℂ) := by
    have hreal := ((multipliable_tripleFactor hr α).hasProd.map
      Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
    rw [show (((∏' m : ℕ, tripleFactor r α m) : ℝ) : ℂ) =
      Complex.ofRealHom (∏' m : ℕ, tripleFactor r α m) from rfl, ← hreal]
    exact tprod_congr fun m ↦ complex_tripleFactor_eq r α m
  have hsum := Complex.summable_jacobi_triple_product hx hy
  have hpos : Summable fun n : ℕ ↦
      (r : ℂ) ^ (((n : ℤ) + 1).natAbs ^ 2) * cexp ((α : ℂ) * I) ^ (2 * ((n : ℤ) + 1)) :=
    hsum.comp_injective fun a b h ↦ by omega
  have hneg : Summable fun n : ℕ ↦
      (r : ℂ) ^ ((-((n : ℤ) + 1)).natAbs ^ 2) * cexp ((α : ℂ) * I) ^ (2 * (-((n : ℤ) + 1))) :=
    hsum.comp_injective fun a b h ↦ by omega
  have hsum_eq :
      (∑' n : ℤ, (r : ℂ) ^ (n.natAbs ^ 2) * cexp ((α : ℂ) * I) ^ (2 * n)) =
      ((jacobiThetaSeries r α : ℝ) : ℂ) := by
    calc (∑' n : ℤ, (r : ℂ) ^ (n.natAbs ^ 2) * cexp ((α : ℂ) * I) ^ (2 * n))
        = (∑' n : ℕ, (r : ℂ) ^ (((n : ℤ) + 1).natAbs ^ 2) *
              cexp ((α : ℂ) * I) ^ (2 * ((n : ℤ) + 1))) +
            (r : ℂ) ^ ((0 : ℤ).natAbs ^ 2) * cexp ((α : ℂ) * I) ^ (2 * (0 : ℤ)) +
            ∑' n : ℕ, (r : ℂ) ^ ((-((n : ℤ) + 1)).natAbs ^ 2) *
              cexp ((α : ℂ) * I) ^ (2 * (-((n : ℤ) + 1))) :=
          tsum_of_add_one_of_neg_add_one hpos hneg
      _ = 1 + ∑' n : ℕ,
            ((r : ℂ) ^ (((n : ℤ) + 1).natAbs ^ 2) * cexp ((α : ℂ) * I) ^ (2 * ((n : ℤ) + 1)) +
              (r : ℂ) ^ ((-((n : ℤ) + 1)).natAbs ^ 2) *
                cexp ((α : ℂ) * I) ^ (2 * (-((n : ℤ) + 1)))) := by
          simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            pow_zero, mul_zero, zpow_zero, mul_one]
          rw [add_comm _ 1, add_assoc, ← hpos.tsum_add hneg]
      _ = 1 + ∑' n : ℕ,
            ((2 * (r ^ ((n + 1) ^ 2) * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ) := by
          simp_rw [complex_tripleSum_pair_eq]
      _ = ((jacobiThetaSeries r α : ℝ) : ℂ) := by
          rw [jacobiThetaSeries_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_tsum]
          simp_rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; rw [tsum_mul_left]
  rw [hprod_eq, hsum_eq] at hid
  exact Complex.ofReal_injective hid.symm

private lemma tripleFactor_pos {r : ℝ} (hr : |r| < 1) (α : ℝ) (m : ℕ) :
    0 < tripleFactor r α m := by
  simp only [tripleFactor]
  have hf1 : 0 < 1 - r ^ (2 * (m + 1)) := by
    have hpow : r ^ (2 * (m + 1)) ≤ |r| ^ (2 * (m + 1)) := by rw [← abs_pow]; exact le_abs_self _
    have hlt : |r| ^ (2 * (m + 1)) < 1 := pow_lt_one₀ (abs_nonneg r) hr (by omega)
    linarith
  have hf2 : 0 < 1 + 2 * Real.cos (2 * α) * r ^ (2 * m + 1) + r ^ (4 * m + 2) := by
    have h1 : -|r ^ (2 * m + 1)| ≤ Real.cos (2 * α) * r ^ (2 * m + 1) := by
      rcases le_or_gt 0 (r ^ (2 * m + 1)) with hx | hx
      · rw [abs_of_nonneg hx]; have := Real.neg_one_le_cos (2 * α); nlinarith
      · rw [abs_of_neg hx]; have := Real.cos_le_one (2 * α); nlinarith
    have hsq : r ^ (4 * m + 2) = |r ^ (2 * m + 1)| ^ 2 := by rw [sq_abs, ← pow_mul]; congr 1; ring
    have hlt : |r ^ (2 * m + 1)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr (by omega)
    have hpos_sq : 0 < (1 - |r ^ (2 * m + 1)|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
    nlinarith
  exact mul_pos hf1 hf2

/-- Strict positivity of the real Jacobi theta series: $\vartheta(r, \alpha) > 0$ for every
$r \in (-1, 1)$ and every $\alpha \in \mathbb{R}$. -/
public theorem jacobiThetaSeries_pos {r : ℝ} (hr : |r| < 1) (α : ℝ) :
    0 < jacobiThetaSeries r α := by
  rw [show jacobiThetaSeries r α = ∏' m : ℕ, tripleFactor r α m from
    jacobiThetaSeries_eq_tprod hr α]
  have hf_pos := tripleFactor_pos hr α
  have hnonneg : 0 ≤ ∏' m : ℕ, tripleFactor r α m := tprod_nonneg fun m ↦ (hf_pos m).le
  have hne : ∏' m : ℕ, tripleFactor r α m ≠ 0 := by
    simpa [sub_add_cancel] using
      tprod_one_add_ne_zero_of_summable (fun m ↦ by rw [add_sub_cancel]; exact (hf_pos m).ne')
        (summable_norm_tripleFactor_sub_one hr α)
  exact lt_of_le_of_ne hnonneg hne.symm

private lemma tripleFactor_lt_of_cos_two_mul_lt {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {α β : ℝ} (hαβ : Real.cos (2 * α) < Real.cos (2 * β)) (m : ℕ) :
    tripleFactor r α m < tripleFactor r β m := by
  have hf1 : 0 < 1 - r ^ (2 * (m + 1)) := by
    have : r ^ (2 * (m + 1)) < 1 := pow_lt_one₀ hr₀.le hr₁ (by omega)
    linarith
  simp only [tripleFactor]
  refine mul_lt_mul_of_pos_left ?_ hf1
  have hcos_mul :
      2 * Real.cos (2 * α) * r ^ (2 * m + 1) < 2 * Real.cos (2 * β) * r ^ (2 * m + 1) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hαβ zero_lt_two) (pow_pos hr₀ _)
  linarith

private lemma tendsto_finset_range_atTop : Tendsto Finset.range atTop atTop :=
  tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun _ hN _ hi ↦
    Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hi) hN)⟩

private lemma multipliable_tripleFactor_succ {r : ℝ} (hr : |r| < 1) (α : ℝ) :
    Multipliable fun m : ℕ ↦ tripleFactor r α (m + 1) := by
  have hs : Summable fun m : ℕ ↦ ‖tripleFactor r α (m + 1) - 1‖ :=
    (summable_nat_add_iff 1).mpr (summable_norm_tripleFactor_sub_one hr α)
  exact (multipliable_one_add_of_summable hs).congr
    fun m ↦ add_sub_cancel 1 (tripleFactor r α (m + 1))

private lemma tprod_real_eq_zero_mul {f : ℕ → ℝ} (hf : Multipliable f)
    (hf1 : Multipliable fun n : ℕ ↦ f (n + 1)) :
    (∏' n : ℕ, f n) = f 0 * ∏' n : ℕ, f (n + 1) :=
  tendsto_nhds_unique
    (((hf.hasProd.comp tendsto_finset_range_atTop).comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
      dsimp only [Function.comp_apply]; rw [Finset.prod_range_succ', mul_comm])
    ((hf1.hasProd.comp tendsto_finset_range_atTop).const_mul (f 0))

private lemma tprod_le_of_nonneg_of_le {f g : ℕ → ℝ} (hf : Multipliable f) (hg : Multipliable g)
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (hfg : ∀ n : ℕ, f n ≤ g n) :
    (∏' n : ℕ, f n) ≤ ∏' n : ℕ, g n := by
  refine le_of_tendsto_of_tendsto' (hf.hasProd.comp tendsto_finset_range_atTop)
    (hg.hasProd.comp tendsto_finset_range_atTop) fun N ↦ ?_
  dsimp only [Function.comp_apply]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hfg N) (hf0 N) (le_trans (Finset.prod_nonneg fun n _ ↦ hf0 n) ih)

/-- For $0 < r < 1$, the real Jacobi theta series $\vartheta(r, \alpha)$ is strictly increasing
in $\cos(2\alpha)$: whenever $\cos(2\alpha) < \cos(2\beta)$, we have
$\vartheta(r, \alpha) < \vartheta(r, \beta)$. -/
public theorem jacobiThetaSeries_lt_of_cos_two_mul_lt {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {α β : ℝ} (hαβ : Real.cos (2 * α) < Real.cos (2 * β)) :
    jacobiThetaSeries r α < jacobiThetaSeries r β := by
  have hr : |r| < 1 := by rwa [abs_of_pos hr₀]
  have hα_eq : jacobiThetaSeries r α = ∏' m : ℕ, tripleFactor r α m :=
    jacobiThetaSeries_eq_tprod hr α
  have hβ_eq : jacobiThetaSeries r β = ∏' m : ℕ, tripleFactor r β m :=
    jacobiThetaSeries_eq_tprod hr β
  have hsplit_α := tprod_real_eq_zero_mul (multipliable_tripleFactor hr α)
    (multipliable_tripleFactor_succ hr α)
  have hsplit_β := tprod_real_eq_zero_mul (multipliable_tripleFactor hr β)
    (multipliable_tripleFactor_succ hr β)
  have htail_le :
      ∏' m : ℕ, tripleFactor r α (m + 1) ≤ ∏' m : ℕ, tripleFactor r β (m + 1) :=
    tprod_le_of_nonneg_of_le (multipliable_tripleFactor_succ hr α)
      (multipliable_tripleFactor_succ hr β)
      (fun m ↦ (tripleFactor_pos hr α (m + 1)).le)
      (fun m ↦ (tripleFactor_lt_of_cos_two_mul_lt hr₀ hr₁ hαβ (m + 1)).le)
  have htail_pos : 0 < ∏' m : ℕ, tripleFactor r α (m + 1) := by
    have hp := jacobiThetaSeries_pos hr α
    rw [hα_eq, hsplit_α] at hp
    exact pos_of_mul_pos_right hp (tripleFactor_pos hr α 0).le
  rw [hα_eq, hβ_eq, hsplit_α, hsplit_β]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left htail_le (tripleFactor_pos hr α 0).le)
    (mul_lt_mul_of_pos_right (tripleFactor_lt_of_cos_two_mul_lt hr₀ hr₁ hαβ 0)
      (lt_of_lt_of_le htail_pos htail_le))

/-- For $0 < r < 1$, the map $\alpha \mapsto \vartheta(r, \alpha / 2)$ is strictly increasing with
respect to $\cos \alpha$: whenever $\cos v < \cos u$,
\[
  \frac{\vartheta(r, u / 2) - \vartheta(r, v / 2)}{\cos u - \cos v} > 0.
\] -/
public theorem jacobiThetaSeries_half_sub_div_cos_sub_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {u v : ℝ} (huv : Real.cos v < Real.cos u) :
    0 < (jacobiThetaSeries r (u / 2) - jacobiThetaSeries r (v / 2)) /
      (Real.cos u - Real.cos v) := by
  refine div_pos (sub_pos.mpr ?_) (sub_pos.mpr huv)
  refine jacobiThetaSeries_lt_of_cos_two_mul_lt hr₀ hr₁ ?_
  rw [mul_div_cancel₀ v two_ne_zero, mul_div_cancel₀ u two_ne_zero]
  exact huv

end Real
end
