/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroLebesgue

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sharpness of Chebyshev-Zero Lipschitz Interpolation Bounds

This module constructs a smooth family showing that a Lipschitz Chebyshev-zero interpolation
estimate of the form `‖f - L_{q-1}^{\mathrm{Cheb}} f‖_{C([-1, 1])} ≤ ((1 + μ_q) / q) ‖f'‖_∞`
cannot hold uniformly over `q ≥ 2` without an additional multiplicative Jackson constant factor.

## Main results

* `Polynomial.Chebyshev.eval_basis_chebyshevZero_zero`: explicit tangent formula for the
  Lagrange cardinal basis polynomials of the `2m` Chebyshev-zero nodes evaluated at `0`.
* `Polynomial.Chebyshev.chebyshevZeroNode_symm`: symmetry of the `2m` Chebyshev-zero nodes about
  the origin.
* `Polynomial.Chebyshev.exists_smooth_chebyshevZeroProjector_gap`: existence of `q ≥ 2` and
  `f ∈ C^∞(ℝ, ℝ)` with `|deriv f x| ≤ 1` everywhere such that
  `(1 + chebyshevZeroEndpoint q) / q < ‖f|_{[-1, 1]} - chebyshevZeroProjector (q - 1) f‖`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer, Berlin, 1993, `doi:10.1007/978-3-662-02888-9`.
* M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, Cambridge,
  1981, `doi:10.1017/cbo9781139171502`.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, 2013.
* J.D. Mireles James, Francis Motta, Vincent Naudot, *State dependent delay maps: numerical
  algorithms and dynamics of projections*, arXiv:2211.09914 (2022) (source licensed under CC0
  1.0).

## Tags

Chebyshev interpolation, Lebesgue constant, Lipschitz functions, Jackson constant, sharpness
-/

public section

open Filter Set Topology
open scoped Polynomial Real

namespace Polynomial.Chebyshev

private noncomputable def zeroAngle (q j : ℕ) : ℝ :=
  ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (q : ℝ))

private lemma zeroAngle_mem_Ioo_half (m j : ℕ) (hj : j < m) :
    zeroAngle (2 * m) j ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by dsimp [zeroAngle]; push_cast; positivity, ?_⟩
  dsimp [zeroAngle]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
  nlinarith [Real.pi_pos]

private lemma tan_zeroAngle_mono (m j : ℕ) (hj : j + 1 < m) :
    Real.tan (zeroAngle (2 * m) j) ≤ Real.tan (zeroAngle (2 * m) (j + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := zeroAngle_mem_Ioo_half m j (by omega)
  have h2 := zeroAngle_mem_Ioo_half m (j + 1) hj
  refine (Real.strictMonoOn_tan ?_ ?_ ?_).le
  · exact ⟨by linarith [Real.pi_pos, h1.1], h1.2⟩
  · exact ⟨by linarith [Real.pi_pos, h2.1], h2.2⟩
  · dsimp [zeroAngle]; push_cast
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)

private lemma tan_zeroAngle_convex (m j : ℕ) (hj : j + 2 < m) :
    Real.tan (zeroAngle (2 * m) (j + 1)) - Real.tan (zeroAngle (2 * m) j) ≤
      Real.tan (zeroAngle (2 * m) (j + 2)) - Real.tan (zeroAngle (2 * m) (j + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 := zeroAngle_mem_Ioo_half m j (by omega)
  have h1 := zeroAngle_mem_Ioo_half m (j + 1) (by omega)
  have h2 := zeroAngle_mem_Ioo_half m (j + 2) hj
  have hc0 : 0 < Real.cos (zeroAngle (2 * m) j) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h0.1], h0.2⟩
  have hc1 : 0 < Real.cos (zeroAngle (2 * m) (j + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h1.1], h1.2⟩
  have hc2 : 0 < Real.cos (zeroAngle (2 * m) (j + 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h2.1], h2.2⟩
  set δ : ℝ := Real.pi / (2 * (m : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < Real.pi / 2 := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  have hd1 : zeroAngle (2 * m) (j + 1) - zeroAngle (2 * m) j = δ := by
    dsimp [zeroAngle, δ]; push_cast; field_simp [hm_pos.ne']; ring
  have hd2 : zeroAngle (2 * m) (j + 2) - zeroAngle (2 * m) (j + 1) = δ := by
    dsimp [zeroAngle, δ]; push_cast; field_simp [hm_pos.ne']; ring
  have htan_sub : ∀ x y : ℝ, Real.cos x ≠ 0 → Real.cos y ≠ 0 →
      Real.tan y - Real.tan x = Real.sin (y - x) / (Real.cos x * Real.cos y) := fun x y hx hy ↦ by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp [hx, hy]
  rw [htan_sub _ _ hc0.ne' hc1.ne', htan_sub _ _ hc1.ne' hc2.ne', hd1, hd2]
  have hc2_le_c0 : Real.cos (zeroAngle (2 * m) (j + 2)) ≤ Real.cos (zeroAngle (2 * m) j) := by
    refine (Real.strictAntiOn_cos ?_ ?_ ?_).le
    · exact ⟨h0.1.le, by linarith [Real.pi_pos, h0.2]⟩
    · exact ⟨h2.1.le, by linarith [Real.pi_pos, h2.2]⟩
    · dsimp [zeroAngle]; push_cast
      exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)
  have hden : Real.cos (zeroAngle (2 * m) (j + 1)) * Real.cos (zeroAngle (2 * m) (j + 2)) ≤
      Real.cos (zeroAngle (2 * m) j) * Real.cos (zeroAngle (2 * m) (j + 1)) := by
    nlinarith [hc2_le_c0, hc1]
  exact div_le_div_of_nonneg_left hsin_pos.le (mul_pos hc1 hc2) hden

private lemma two_mul_tan_zeroAngle_zero_le_one (m : ℕ) (hm : 2 ≤ m) :
    2 * Real.tan (zeroAngle (2 * m) 0) ≤ Real.tan (zeroAngle (2 * m) 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set x : ℝ := zeroAngle (2 * m) 0
  have hx_eq : x = Real.pi / (4 * (m : ℝ)) := by dsimp [x, zeroAngle]; push_cast; ring
  have h2x_pos : 0 < 2 * x := by rw [hx_eq]; positivity
  have h2x_lt : 2 * x < Real.pi / 2 := by
    rw [hx_eq, mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hx_pos : 0 < x := by linarith
  have hx_lt : x < Real.pi / 2 := by linarith
  have h3x_eq : zeroAngle (2 * m) 1 = 3 * x := by
    dsimp [x, zeroAngle]; push_cast; field_simp [hm_pos.ne']; ring
  have h3x_lt : 3 * x < Real.pi / 2 := by
    rw [← h3x_eq]; exact (zeroAngle_mem_Ioo_half m 1 (by omega)).2
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt⟩
  have hc2x : 0 < Real.cos (2 * x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2x_lt⟩
  have hc2x_le : Real.cos (2 * x) ≤ 1 := Real.cos_le_one _
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_pos])
  have hsub : Real.tan (2 * x) - Real.tan x = Real.sin x / (Real.cos x * Real.cos (2 * x)) := by
    have hnum : Real.sin (2 * x) * Real.cos x - Real.cos (2 * x) * Real.sin x = Real.sin x := by
      rw [← Real.sin_sub, two_mul, add_sub_cancel_right]
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_sub_div _ _ hc2x.ne' hcx.ne',
      hnum, mul_comm (Real.cos (2 * x)) (Real.cos x)]
  have htan2 : 2 * Real.tan x ≤ Real.tan (2 * x) := by
    have hdiv : Real.tan x ≤ Real.tan (2 * x) - Real.tan x := by
      rw [hsub, Real.tan_eq_sin_div_cos]
      exact div_le_div_of_nonneg_left hsx.le (mul_pos hcx hc2x)
        (mul_le_of_le_one_right hcx.le hc2x_le)
    linarith
  have htan23 : Real.tan (2 * x) ≤ Real.tan (3 * x) := by
    refine (Real.strictMonoOn_tan ?_ ?_ (by linarith)).le
    · exact ⟨by linarith [Real.pi_pos], h2x_lt⟩
    · exact ⟨by linarith [Real.pi_pos], h3x_lt⟩
  rw [h3x_eq]
  exact htan2.trans htan23

private lemma alternating_convex_sum_ge_half {m : ℕ} {a : ℕ → ℝ}
    (h0 : 0 ≤ a 0) (h01 : 1 ≤ m → 2 * a 0 ≤ a 1)
    (hmono : ∀ j, j + 1 ≤ m → a j ≤ a (j + 1))
    (hconv : ∀ j, j + 2 ≤ m → a (j + 1) - a j ≤ a (j + 2) - a (j + 1)) :
    ∀ k ≤ m, a k / 2 ≤ ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * a j := by
  intro k hk
  have hrec : ∀ n ≤ m, (0 ≤ ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * a j) ∧
      a n ≤ 2 * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * a j := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n'
      · exact ⟨by simp [h0], by
          simp only [zero_add, Finset.range_one, zero_tsub, pow_zero, one_mul,
            Finset.sum_singleton]
          linarith⟩
      · have h1 : 0 ≤ a 1 - a 0 := sub_nonneg.mpr (hmono 0 hn)
        have hsum : ∑ j ∈ Finset.range 2, (-1 : ℝ) ^ (1 - j) * a j = a 1 - a 0 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.sub_zero, pow_one, Nat.sub_self, pow_zero]
          ring
        have h2 := h01 hn
        rw [hsum]
        exact ⟨h1, by linarith⟩
      · obtain ⟨ih_nn, ih_ge⟩ := ih n' (by omega) (by omega)
        have hsplit : ∑ j ∈ Finset.range (n' + 2 + 1), (-1 : ℝ) ^ (n' + 2 - j) * a j =
            a (n' + 2) - a (n' + 1) +
              ∑ j ∈ Finset.range (n' + 1), (-1 : ℝ) ^ (n' - j) * a j := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hcongr : ∑ j ∈ Finset.range (n' + 1), (-1 : ℝ) ^ (n' + 2 - j) * a j =
              ∑ j ∈ Finset.range (n' + 1), (-1 : ℝ) ^ (n' - j) * a j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ n' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [show n' + 2 - j = (n' - j) + 2 by omega, pow_add,
              show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
          rw [hcongr, show n' + 2 - (n' + 1) = 1 by omega, show n' + 2 - (n' + 2) = 0 by omega]
          ring
        have hstep : 0 ≤ a (n' + 2) - a (n' + 1) := sub_nonneg.mpr (hmono (n' + 1) hn)
        have hc := hconv n' hn
        rw [hsplit]
        exact ⟨by linarith, by linarith⟩
  linarith [(hrec k hk).2]

private noncomputable def basisZeroAtZero (m j : ℕ) : ℝ :=
  if hj : j < 2 * m - 1 + 1 then
    (Lagrange.basis Finset.univ (chebyshevZeroNode (2 * m - 1)) ⟨j, hj⟩).eval 0
  else 0

private lemma basisZeroAtZero_eq {m j : ℕ} (hm : 1 ≤ m) (hj : j < 2 * m) :
    basisZeroAtZero m j =
      (-1 : ℝ) ^ (j + m + 1) * (2 * (m : ℝ))⁻¹ * Real.tan (zeroAngle (2 * m) j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hj_lt : j < 2 * m - 1 + 1 := by omega
  simp only [basisZeroAtZero, hj_lt, ↓reduceDIte]
  set idx : Fin (2 * m - 1 + 1) := ⟨j, hj_lt⟩
  have hpi2 := mul_eval_basis_chebyshevZero_cos (2 * m - 1) idx (Real.pi / 2)
  rw [Real.cos_pi_div_two, zero_sub] at hpi2
  have h2m_r : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast; ring
  have hnode_eq : chebyshevZeroNode (2 * m - 1) idx = Real.cos (zeroAngle (2 * m) j) := by
    rw [chebyshevZeroNode_def, zeroAngle, h2m_r]
    simp [idx]
  have hcos_eq : Real.cos (((2 * m - 1 + 1 : ℕ) : ℝ) * (Real.pi / 2)) = (-1 : ℝ) ^ m := by
    have hnat : ((2 * m - 1 + 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by
      exact_mod_cast (by omega : 2 * m - 1 + 1 = 2 * m)
    rw [hnat, show 2 * (m : ℝ) * (Real.pi / 2) = ((m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_int_mul_pi, zpow_natCast]
  have hsin_eq : Real.sin (((2 * (idx : ℕ) + 1 : ℝ) * Real.pi) /
      (2 * (((2 * m - 1 : ℕ) : ℝ) + 1))) = Real.sin (zeroAngle (2 * m) j) := by
    rw [zeroAngle, h2m_r]
    have hidx : (idx : ℕ) = j := rfl
    rw [hidx]
    push_cast
    rfl
  have hcos_ne : Real.cos (zeroAngle (2 * m) j) ≠ 0 := by
    rw [← hnode_eq]
    intro h0
    have hev := eval_T_chebyshevZeroNode (2 * m - 1) idx
    rw [h0] at hev
    have hT0 : (T ℝ (2 * (m : ℤ))).eval 0 = (-1 : ℝ) ^ m := by
      rw [show (0 : ℝ) = Real.cos (Real.pi / 2) from Real.cos_pi_div_two.symm, T_real_cos]
      push_cast
      rw [show 2 * (m : ℝ) * (Real.pi / 2) = ((m : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_int_mul_pi, zpow_natCast]
    rw [show (((2 * m - 1 : ℕ) : ℤ) + 1) = 2 * (m : ℤ) by omega, hT0] at hev
    exact pow_ne_zero m (by norm_num) hev
  rw [hnode_eq, hcos_eq] at hpi2
  have hsin_eq' : Real.sin (((2 * (idx : ℕ) + 1 : ℝ) * Real.pi) /
      (2 * ((2 * m - 1 : ℕ) + 1 : ℝ))) = Real.sin (zeroAngle (2 * m) j) := by
    simpa [Nat.cast_sub (by omega : 1 ≤ 2 * m)] using hsin_eq
  rw [hsin_eq', h2m_r] at hpi2
  apply mul_left_cancel₀ (neg_ne_zero.mpr hcos_ne)
  rw [hpi2, Real.tan_eq_sin_div_cos]
  have hidx : idx.val = j := rfl
  have hneg1 : (-1 : ℝ) ^ (j + m + 1) = -((-1 : ℝ) ^ j * (-1 : ℝ) ^ m) := by
    rw [pow_add, pow_add, pow_one]; ring
  rw [hidx, hneg1]
  field_simp [hm_pos.ne', hcos_ne]

private lemma basisZeroAtZero_symm (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    basisZeroAtZero m (2 * m - 1 - k) = basisZeroAtZero m k := by
  rw [basisZeroAtZero_eq hm (by omega), basisZeroAtZero_eq hm (by omega)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hang : zeroAngle (2 * m) (2 * m - 1 - k) = Real.pi - zeroAngle (2 * m) k := by
    dsimp only [zeroAngle]
    rw [Nat.cast_sub (by omega : k ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast; field_simp [hm_pos.ne']; ring
  have hpow : (-1 : ℝ) ^ (2 * m - 1 - k + m + 1) = -(-1 : ℝ) ^ (k + m + 1) := by
    have hs : (2 * m - 1 - k + m + 1) + 1 = 2 * (m - k) + (k + m + 1) := by omega
    have hmul : (-1 : ℝ) ^ ((2 * m - 1 - k + m + 1) + 1) = (-1 : ℝ) ^ (k + m + 1) := by
      rw [hs, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    rw [pow_succ] at hmul
    linarith
  rw [hang, Real.tan_pi_sub, hpow]
  ring

private lemma chebyshevZeroNode_symm (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    chebyshevZeroNode (2 * m - 1) ⟨2 * m - 1 - k, by omega⟩ =
      -chebyshevZeroNode (2 * m - 1) ⟨k, by omega⟩ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m_r : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
  rw [chebyshevZeroNode_def, chebyshevZeroNode_def, h2m_r]
  have hang : ((2 * ((2 * m - 1 - k : ℕ) : ℝ) + 1) * Real.pi) / (2 * (2 * (m : ℝ))) =
      Real.pi - ((2 * (k : ℝ) + 1) * Real.pi) / (2 * (2 * (m : ℝ))) := by
    rw [Nat.cast_sub (by omega : k ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast; field_simp [hm_pos.ne']; ring
  rw [hang, Real.cos_pi_sub]

private lemma polynomial_contDiff (p : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ p.eval t) := by
  have heq : (fun t : ℝ ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i := by
    ext t; exact Polynomial.eval_eq_sum_range t
  rw [heq]
  exact ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_id.pow _)

private noncomputable def smoothSignIntegrand (q : ℕ) (δ t : ℝ) : ℝ :=
  (t * (T ℝ (q : ℤ)).eval t) / Real.sqrt ((t * (T ℝ (q : ℤ)).eval t) ^ 2 + δ ^ 2)

private lemma smoothSignIntegrand_contDiff {q : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothSignIntegrand q δ) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t * (T ℝ (q : ℤ)).eval t) :=
    contDiff_id.mul (polynomial_contDiff (T ℝ (q : ℤ)))
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦
      Real.sqrt ((t * (T ℝ (q : ℤ)).eval t) ^ 2 + δ ^ 2)) :=
    ContDiff.sqrt ((hp.pow 2).add contDiff_const) fun t ↦ ne_of_gt (by positivity)
  exact hp.div hden fun t ↦ Real.sqrt_ne_zero'.mpr (by positivity)

private lemma abs_smoothSignIntegrand_le_one (q : ℕ) (δ t : ℝ) :
    |smoothSignIntegrand q δ t| ≤ 1 := by
  dsimp [smoothSignIntegrand]
  set u := t * (T ℝ (q : ℤ)).eval t
  by_cases h : Real.sqrt (u ^ 2 + δ ^ 2) = 0
  · simp [h]
  · have hpos : 0 < Real.sqrt (u ^ 2 + δ ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs u]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])

private lemma smoothSignIntegrand_neg {m : ℕ} (δ t : ℝ) :
    smoothSignIntegrand (2 * m) δ (-t) = -smoothSignIntegrand (2 * m) δ t := by
  dsimp [smoothSignIntegrand]
  have hT : (T ℝ (2 * (m : ℤ))).eval (-t) = (T ℝ (2 * (m : ℤ))).eval t := by
    rw [T_eval_neg, Int.negOnePow_two_mul]
    simp only [Units.val_one, Int.cast_one, one_mul]
  have h1 : -t * (T ℝ (2 * (m : ℤ))).eval (-t) =
      -(t * (T ℝ (2 * (m : ℤ))).eval t) := by rw [hT, neg_mul]
  rw [h1, neg_sq, neg_div]

private noncomputable def smoothSignAnti (q : ℕ) (δ x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, smoothSignIntegrand q δ t

private lemma smoothSignAnti_zero (q : ℕ) (δ : ℝ) : smoothSignAnti q δ 0 = 0 :=
  intervalIntegral.integral_same

private lemma hasDerivAt_smoothSignAnti {q : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (x : ℝ) :
    HasDerivAt (smoothSignAnti q δ) (smoothSignIntegrand q δ x) x :=
  have hcont : Continuous (smoothSignIntegrand q δ) := (smoothSignIntegrand_contDiff hδ).continuous
  intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma smoothSignAnti_contDiff {q : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothSignAnti q δ) := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_smoothSignAnti hδ x).differentiableAt, ?_⟩
  have hderiv : deriv (smoothSignAnti q δ) = smoothSignIntegrand q δ := by
    ext x
    exact (hasDerivAt_smoothSignAnti hδ x).deriv
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (smoothSignIntegrand q δ) :=
    smoothSignIntegrand_contDiff hδ
  rw [hderiv]
  exact hcd

private lemma smoothSignAnti_neg {m : ℕ} (δ x : ℝ) :
    smoothSignAnti (2 * m) δ (-x) = smoothSignAnti (2 * m) δ x := by
  dsimp [smoothSignAnti]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun t ↦ smoothSignIntegrand (2 * m) δ t)
  simp_rw [smoothSignIntegrand_neg] at hcomp
  rw [intervalIntegral.integral_neg, neg_zero, intervalIntegral.integral_symm 0 (-x)] at hcomp
  linarith

private lemma abs_deriv_smoothSignAnti_le_one {q : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (x : ℝ) :
    |deriv (smoothSignAnti q δ) x| ≤ 1 := by
  rw [(hasDerivAt_smoothSignAnti hδ x).deriv]
  exact abs_smoothSignIntegrand_le_one q δ x

private noncomputable def halfGrid (m r : ℕ) : ℝ :=
  if r < m then Real.cos (zeroAngle (2 * m) r) else 0

private lemma halfGrid_mem_Icc (m r : ℕ) : halfGrid m r ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp [halfGrid]
  split_ifs
  · exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · norm_num

private lemma halfGrid_antitone {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    halfGrid m (r + 1) ≤ halfGrid m r := by
  have h0 := zeroAngle_mem_Ioo_half m r hr
  by_cases hr1 : r + 1 < m
  · have h1 := zeroAngle_mem_Ioo_half m (r + 1) hr1
    simp only [halfGrid, hr1, hr, ↓reduceIte]
    refine (Real.strictAntiOn_cos ⟨h0.1.le, by linarith [Real.pi_pos, h0.2]⟩
      ⟨h1.1.le, by linarith [Real.pi_pos, h1.2]⟩ ?_).le
    dsimp [zeroAngle]; push_cast
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)
  · simp only [halfGrid, hr1, hr, ↓reduceIte]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, h0.1], h0.2.le⟩

private lemma sum_Ico_sub_eq (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (u r - u (r + 1)) = u a - u b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
      ring

private lemma sum_range_Ico_swap (m : ℕ) (a b : ℕ → ℝ) :
    ∑ j ∈ Finset.range m, ∑ r ∈ Finset.Ico j m, a j * b r =
      ∑ r ∈ Finset.range m, (∑ j ∈ Finset.range (r + 1), a j) * b r := by
  let S : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter fun p ↦ p.1 ≤ p.2
  have hl : (∑ j ∈ Finset.range m, ∑ r ∈ Finset.Ico j m, a j * b r) =
      ∑ p ∈ S, a p.1 * b p.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ (p.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hj, hr⟩
      rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hr.2⟩, hr.1⟩
    · intro x _ y _ h; ext <;> simp_all [Prod.ext_iff]
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr hp.1.1, Finset.mem_Ico.mpr ⟨hp.2, hp.1.2⟩⟩), rfl⟩
  have hr : (∑ r ∈ Finset.range m, (∑ j ∈ Finset.range (r + 1), a j) * b r) =
      ∑ p ∈ S, a p.1 * b p.2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hr, hj⟩
      rw [Finset.mem_range] at hr hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hr⟩, by omega⟩
    · intro x _ y _ h; ext <;> simp_all [Prod.ext_iff]
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hp
      refine ⟨⟨p.2, p.1⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr hp.1.2, Finset.mem_range.mpr ?_⟩), rfl⟩
      have h12 : p.1 ≤ p.2 := hp.2
      exact Nat.lt_succ_of_le h12
  exact hl.trans hr.symm

private lemma chebyshevZeroProjector_at_zero_even {m : ℕ} (hm : 1 ≤ m)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (heven : ∀ x : Set.Icc (-1 : ℝ) 1,
      f ⟨-x.val, by linarith [x.property.2], by linarith [x.property.1]⟩ = f x)
    (hf0 : f ⟨0, by norm_num⟩ = 0) :
    chebyshevZeroProjector (2 * m - 1) f ⟨0, by norm_num⟩ =
      2 * ∑ r ∈ Finset.range m, (∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j) *
        (f ⟨halfGrid m r, halfGrid_mem_Icc m r⟩ -
          f ⟨halfGrid m (r + 1), halfGrid_mem_Icc m (r + 1)⟩) := by
  have h2m : 2 * m - 1 + 1 = 2 * m := by omega
  rw [chebyshevZeroProjector_def, Lagrange.nodalProjector_apply]
  let g : ℕ → ℝ := fun k ↦ if hk : k < 2 * m - 1 + 1 then
    f ⟨chebyshevZeroNode (2 * m - 1) ⟨k, hk⟩, chebyshevZeroNode_mem_Icc (2 * m - 1) ⟨k, hk⟩⟩ *
      basisZeroAtZero m k else 0
  have hfin : ∑ j : Fin (2 * m - 1 + 1),
      f ⟨chebyshevZeroNode (2 * m - 1) j, chebyshevZeroNode_mem_Icc (2 * m - 1) j⟩ *
        (Lagrange.basis Finset.univ (chebyshevZeroNode (2 * m - 1)) j).eval 0 =
      ∑ k ∈ Finset.range (2 * m), g k := by
    conv_rhs => rw [← h2m, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g, basisZeroAtZero]
    rw [dite_eq_left_of_eq_true (eq_true j.isLt), dite_eq_left_of_eq_true (eq_true j.isLt)]
  have hsplit : ∑ k ∈ Finset.range (2 * m), g k =
      ∑ k ∈ Finset.range m, g k + ∑ k ∈ Finset.Ico m (2 * m), g k := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) (by omega : m ≤ 2 * m),
      ← Finset.range_eq_Ico]
  have hsym : ∑ k ∈ Finset.Ico m (2 * m), g k = ∑ k ∈ Finset.range m, g k := by
    refine Finset.sum_nbij (fun k ↦ 2 * m - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at hab; omega
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_range] at hr
      refine ⟨2 * m - 1 - r, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      set r := 2 * m - 1 - k
      have hr : r < m := by dsimp [r]; omega
      have hkr : 2 * m - 1 - r = k := by dsimp [r]; omega
      have hk_lt : k < 2 * m - 1 + 1 := by omega
      have hr_lt : r < 2 * m - 1 + 1 := by omega
      simp only [g, hk_lt, hr_lt, ↓reduceDIte]
      have hnode := chebyshevZeroNode_symm m hm hr
      have heq_f : f ⟨chebyshevZeroNode (2 * m - 1) ⟨k, hk_lt⟩,
          chebyshevZeroNode_mem_Icc (2 * m - 1) ⟨k, hk_lt⟩⟩ =
          f ⟨chebyshevZeroNode (2 * m - 1) ⟨2 * m - 1 - r, by omega⟩,
            chebyshevZeroNode_mem_Icc (2 * m - 1) ⟨2 * m - 1 - r, by omega⟩⟩ :=
        congrArg (fun idx ↦ f ⟨chebyshevZeroNode (2 * m - 1) idx,
          chebyshevZeroNode_mem_Icc (2 * m - 1) idx⟩) (Fin.ext hkr.symm)
      rw [heq_f, show basisZeroAtZero m k = basisZeroAtZero m r by
        rw [← hkr, basisZeroAtZero_symm m hm hr]]
      congr 1
      have hnode_mem := chebyshevZeroNode_mem_Icc (2 * m - 1) ⟨r, hr_lt⟩
      have hleft : f ⟨chebyshevZeroNode (2 * m - 1) ⟨2 * m - 1 - r, by omega⟩,
            chebyshevZeroNode_mem_Icc (2 * m - 1) ⟨2 * m - 1 - r, by omega⟩⟩ =
          f ⟨-chebyshevZeroNode (2 * m - 1) ⟨r, hr_lt⟩,
            ⟨by linarith [hnode_mem.2], by linarith [hnode_mem.1]⟩⟩ := by
        congr 1; exact Subtype.ext hnode
      exact hleft.trans (heven ⟨chebyshevZeroNode (2 * m - 1) ⟨r, hr_lt⟩, hnode_mem⟩)
  have hdouble : ∑ k ∈ Finset.range (2 * m), g k = 2 * ∑ k ∈ Finset.range m, g k := by
    rw [hsplit, hsym]; ring
  rw [hfin, hdouble]
  congr 1
  have htele : ∀ j ∈ Finset.range m, f ⟨halfGrid m j, halfGrid_mem_Icc m j⟩ =
      ∑ r ∈ Finset.Ico j m, (f ⟨halfGrid m r, halfGrid_mem_Icc m r⟩ -
        f ⟨halfGrid m (r + 1), halfGrid_mem_Icc m (r + 1)⟩) := fun j hj ↦ by
    rw [sum_Ico_sub_eq (fun r ↦ f ⟨halfGrid m r, halfGrid_mem_Icc m r⟩)
      (Finset.mem_range.mp hj).le]
    have hmm : f ⟨halfGrid m m, halfGrid_mem_Icc m m⟩ = 0 := by
      have : halfGrid m m = 0 := by simp [halfGrid]
      convert hf0 using 2; exact Subtype.ext this
    linarith
  calc ∑ k ∈ Finset.range m, g k
      = ∑ j ∈ Finset.range m, f ⟨halfGrid m j, halfGrid_mem_Icc m j⟩ * basisZeroAtZero m j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [g, show j < 2 * m - 1 + 1 by omega, ↓reduceDIte]
        have hgh : halfGrid m j = chebyshevZeroNode (2 * m - 1) ⟨j, by omega⟩ := by
          simp only [halfGrid, hj, ↓reduceIte, chebyshevZeroNode_def, zeroAngle]
          have h2m_r : ((2 * m - 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
          rw [h2m_r]; push_cast; rfl
        congr 2; exact Subtype.ext hgh.symm
    _ = ∑ j ∈ Finset.range m, ∑ r ∈ Finset.Ico j m,
          basisZeroAtZero m j * (f ⟨halfGrid m r, halfGrid_mem_Icc m r⟩ -
            f ⟨halfGrid m (r + 1), halfGrid_mem_Icc m (r + 1)⟩) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [htele j hj, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    _ = _ := sum_range_Ico_swap m (basisZeroAtZero m)
        (fun r ↦ f ⟨halfGrid m r, halfGrid_mem_Icc m r⟩ -
          f ⟨halfGrid m (r + 1), halfGrid_mem_Icc m (r + 1)⟩)

private lemma signed_basis_sum_ge (m : ℕ) (hm : 1 ≤ m) {r : ℕ} (hr : r < m) :
    Real.tan (zeroAngle (2 * m) r) / (4 * (m : ℝ)) ≤
      (-1 : ℝ) ^ (r + m + 1) * ∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j := by
  have hsum : (-1 : ℝ) ^ (r + m + 1) * ∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j =
      (2 * (m : ℝ))⁻¹ *
        ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - j) * Real.tan (zeroAngle (2 * m) j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [basisZeroAtZero_eq hm (by omega)]
    have hpow : (-1 : ℝ) ^ (r + m + 1) * (-1 : ℝ) ^ (j + m + 1) = (-1 : ℝ) ^ (r - j) := by
      rw [← pow_add, show (r + m + 1) + (j + m + 1) = 2 * (j + m + 1) + (r - j) by omega,
        pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    calc (-1 : ℝ) ^ (r + m + 1) *
          ((-1 : ℝ) ^ (j + m + 1) * (2 * (m : ℝ))⁻¹ * Real.tan (zeroAngle (2 * m) j))
        = ((-1 : ℝ) ^ (r + m + 1) * (-1 : ℝ) ^ (j + m + 1)) *
            ((2 * (m : ℝ))⁻¹ * Real.tan (zeroAngle (2 * m) j)) := by ring
      _ = (2 * (m : ℝ))⁻¹ * ((-1 : ℝ) ^ (r - j) * Real.tan (zeroAngle (2 * m) j)) := by
          rw [hpow]; ring
  rw [hsum]
  have h0 : 0 ≤ Real.tan (zeroAngle (2 * m) 0) := by
    have hz := zeroAngle_mem_Ioo_half m 0 hm
    exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two hz.1.le hz.2.le
  have halt := alternating_convex_sum_ge_half (m := m - 1)
    (a := fun j ↦ Real.tan (zeroAngle (2 * m) j)) h0
    (fun hm1 ↦ two_mul_tan_zeroAngle_zero_le_one m (by omega))
    (fun j hj ↦ tan_zeroAngle_mono m j (by omega))
    (fun j hj ↦ tan_zeroAngle_convex m j (by omega)) r (by omega)
  have hmul := mul_le_mul_of_nonneg_left halt (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * m))
  refine hmul.trans_eq' ?_
  ring

private lemma eval_T_two_mul_sign_on_halfGrid {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) {t : ℝ}
    (ht : t ∈ Set.Icc (halfGrid m (r + 1)) (halfGrid m r)) :
    0 ≤ (-1 : ℝ) ^ (r + 1) * (T ℝ ((2 * m : ℕ) : ℤ)).eval t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(halfGrid_mem_Icc m (r + 1)).1.trans ht.1, ht.2.trans (halfGrid_mem_Icc m r).2⟩
  set θ : ℝ := Real.arccos t
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosθ : Real.cos θ = t := Real.cos_arccos ht_mem.1 ht_mem.2
  have hT : (T ℝ ((2 * m : ℕ) : ℤ)).eval t = Real.cos (2 * (m : ℝ) * θ) := by
    rw [← hcosθ, T_real_cos]; push_cast; rfl
  have hz0 := zeroAngle_mem_Ioo_half m r hr
  have hθ_lo : zeroAngle (2 * m) r ≤ θ := by
    have hcos_le : Real.cos θ ≤ Real.cos (zeroAngle (2 * m) r) := by
      rw [hcosθ]; simpa [halfGrid, hr] using ht.2
    exact (Real.strictAntiOn_cos.le_iff_ge hθ_mem
      ⟨hz0.1.le, by linarith [Real.pi_pos, hz0.2]⟩).mp hcos_le
  have hθ_hi : θ ≤ Real.pi / 2 ∧ (r + 1 < m → θ ≤ zeroAngle (2 * m) (r + 1)) := by
    refine ⟨?_, fun hr1 ↦ ?_⟩
    · have h0 : (0 : ℝ) ≤ halfGrid m (r + 1) := by
        dsimp [halfGrid]; split_ifs with h
        · have hz1 := zeroAngle_mem_Ioo_half m (r + 1) h
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hz1.1], hz1.2.le⟩
        · exact le_rfl
      have hcos_le : Real.cos (Real.pi / 2) ≤ Real.cos θ := by
        rw [Real.cos_pi_div_two, hcosθ]; exact h0.trans ht.1
      exact (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, by linarith [Real.pi_pos]⟩
        hθ_mem).mp hcos_le
    · have hz1 := zeroAngle_mem_Ioo_half m (r + 1) hr1
      have hcos_le : Real.cos (zeroAngle (2 * m) (r + 1)) ≤ Real.cos θ := by
        rw [hcosθ]; simpa [halfGrid, hr1] using ht.1
      exact (Real.strictAntiOn_cos.le_iff_ge
        ⟨hz1.1.le, by linarith [Real.pi_pos, hz1.2]⟩ hθ_mem).mp hcos_le
  have hang_lo : (r : ℝ) * Real.pi + Real.pi / 2 ≤ 2 * (m : ℝ) * θ := by
    have h := mul_le_mul_of_nonneg_left hθ_lo (by positivity : (0 : ℝ) ≤ 2 * m)
    refine h.trans_eq' ?_
    dsimp [zeroAngle]; push_cast; field_simp [hm_pos.ne']
  have hang_hi : 2 * (m : ℝ) * θ ≤ ((r : ℝ) + 1) * Real.pi + Real.pi / 2 := by
    by_cases hr1 : r + 1 < m
    · have h := mul_le_mul_of_nonneg_left (hθ_hi.2 hr1) (by positivity : (0 : ℝ) ≤ 2 * m)
      refine h.trans_eq ?_
      dsimp [zeroAngle]; push_cast; field_simp [hm_pos.ne']
    · have hrm : r + 1 = m := by omega
      have h := mul_le_mul_of_nonneg_left hθ_hi.1 (by positivity : (0 : ℝ) ≤ 2 * m)
      have hm_r : (m : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hrm.symm
      rw [hm_r] at h ⊢; linarith [Real.pi_pos]
  set ψ : ℝ := 2 * (m : ℝ) * θ - ((r : ℝ) + 1) * Real.pi
  have hcos_ψ : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by dsimp [ψ]; linarith, by dsimp [ψ]; linarith⟩
  have hcos_eq : Real.cos (2 * (m : ℝ) * θ) = (-1 : ℝ) ^ (r + 1) * Real.cos ψ := by
    rw [show 2 * (m : ℝ) * θ = ψ + ((r + 1 : ℕ) : ℤ) * Real.pi by
      dsimp [ψ]; push_cast; ring, Real.cos_add_int_mul_pi, zpow_natCast]
  rw [hT, hcos_eq, ← mul_assoc, ← pow_add, show r + 1 + (r + 1) = 2 * (r + 1) by omega,
    pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  exact hcos_ψ

private lemma halfGrid_integrand_nonneg {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) {δ : ℝ} :
    0 ≤ (-1 : ℝ) ^ m * (∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j) *
      (∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t) := by
  have htan_nn : 0 ≤ Real.tan (zeroAngle (2 * m) r) := by
    have hz := zeroAngle_mem_Ioo_half m r hr
    exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two hz.1.le hz.2.le
  have hsum_nn : 0 ≤ (-1 : ℝ) ^ (r + m + 1) *
      ∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j :=
    (div_nonneg htan_nn (by positivity)).trans (signed_basis_sum_ge m hm hr)
  have hint_nn : 0 ≤ (-1 : ℝ) ^ (r + 1) *
      ∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_nonneg (halfGrid_antitone hm hr) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := by
      have h0 : (0 : ℝ) ≤ halfGrid m (r + 1) := by
        dsimp [halfGrid]; split_ifs with h
        · have hz1 := zeroAngle_mem_Ioo_half m (r + 1) h
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hz1.1], hz1.2.le⟩
        · exact le_rfl
      exact h0.trans ht.1
    dsimp [smoothSignIntegrand]
    rw [mul_div_assoc']
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    calc 0 ≤ t * ((-1 : ℝ) ^ (r + 1) * (T ℝ ((2 * m : ℕ) : ℤ)).eval t) :=
          mul_nonneg ht0 (eval_T_two_mul_sign_on_halfGrid hm hr ht)
      _ = (-1 : ℝ) ^ (r + 1) * (t * (T ℝ ((2 * m : ℕ) : ℤ)).eval t) := by ring
  have hpow : (-1 : ℝ) ^ m * (∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j) *
      (∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t) =
      ((-1 : ℝ) ^ (r + m + 1) * ∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j) *
      ((-1 : ℝ) ^ (r + 1) *
        ∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t) := by
    have hp : (-1 : ℝ) ^ (r + m + 1) * (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ m := by
      rw [← pow_add, show r + m + 1 + (r + 1) = 2 * (r + 1) + m by omega, pow_add, pow_mul,
        show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    rw [← hp]; ring
  rw [hpow]
  exact mul_nonneg hsum_nn hint_nn

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  let φ : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t, HasDerivAt φ (t - Real.sin t) t := fun t ↦
    ((Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by norm_num; ring)
  have hmono : MonotoneOn φ (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hderiv t).deriv]
      exact sub_nonneg.mpr (Real.sin_le (interior_subset ht : 0 ≤ t))
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [φ] at h0
  rw [Real.cos_zero] at h0
  linarith

private lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let φ : ℝ → ℝ := fun t ↦ t ^ 3 / 6 - (t - Real.sin t)
  have hderiv : ∀ t, HasDerivAt φ (t ^ 2 / 2 - (1 - Real.cos t)) t := fun t ↦
    (((hasDerivAt_pow 3 t).div_const 6).sub
      ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn φ (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hderiv t).deriv]
      linarith [one_sub_sq_div_two_le_cos (interior_subset ht : 0 ≤ t)]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [φ] at h0
  rw [Real.sin_zero] at h0
  linarith

private lemma smoothSign_tan_lower {m s : ℕ} (hm : 100 ≤ m) (hs1 : 1 ≤ s) (hs2 : s ≤ m / 20) :
    (99 / 100 : ℝ) * (4 * (m : ℝ)) / ((2 * (s : ℝ) + 1) * Real.pi) ≤
      Real.tan (zeroAngle (2 * m) (m - 1 - s)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := (2 * (s : ℝ) + 1) * Real.pi / (4 * (m : ℝ))
  have hu_pos : 0 < u := by positivity
  have hs_r : (s : ℝ) ≤ (m : ℝ) / 20 := by
    have : (s : ℝ) * 20 ≤ (m : ℝ) := by exact_mod_cast Nat.mul_le_of_le_div 20 s m hs2
    linarith
  have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu_le : u ≤ 11 / 100 := by
    dsimp [u]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, Real.pi_lt_four])
  have hu_lt_pi2 : u < Real.pi / 2 := lt_of_le_of_lt hu_le (by linarith [Real.pi_gt_three])
  have hang_eq : zeroAngle (2 * m) (m - 1 - s) = Real.pi / 2 - u := by
    dsimp [zeroAngle, u]
    rw [Nat.cast_sub (by omega : s ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast; field_simp [hm_pos.ne']; ring
  have htan_cot : Real.tan (zeroAngle (2 * m) (m - 1 - s)) = Real.cos u / Real.sin u := by
    rw [hang_eq, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos u := by
    have h1 := one_sub_sq_div_two_le_cos hu_pos.le
    nlinarith
  have hsin_le : Real.sin u ≤ u := Real.sin_le hu_pos.le
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith)
  rw [htan_cot]
  calc (99 / 100 : ℝ) * (4 * (m : ℝ)) / ((2 * (s : ℝ) + 1) * Real.pi)
      = (99 / 100 : ℝ) / u := by dsimp [u]; field_simp [hm_pos.ne', Real.pi_ne_zero]
    _ ≤ Real.cos u / u := div_le_div_of_nonneg_right hcos_ge hu_pos.le
    _ ≤ Real.cos u / Real.sin u := div_le_div_of_nonneg_left (by positivity) hsin_pos hsin_le

private lemma smoothSign_cos_diff_lower {m s : ℕ} (hm : 100 ≤ m) (hs2 : s ≤ m / 20) :
    let r := m - 1 - s
    let α := Real.pi / (80 * (m : ℝ))
    let θa := zeroAngle (2 * m) r + α
    let θb := zeroAngle (2 * m) (r + 1) - α
    2 * (99 / 100 : ℝ) * (99 / 100 : ℝ) * (19 * Real.pi / (80 * (m : ℝ))) ≤
      Real.cos θa - Real.cos θb := by
  intro r α θa θb
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcos_sub : Real.cos θa - Real.cos θb =
      2 * Real.sin ((θb + θa) / 2) * Real.sin ((θb - θa) / 2) := by
    rw [Real.cos_sub_cos, show -2 * Real.sin ((θa + θb) / 2) * Real.sin ((θa - θb) / 2) =
      2 * Real.sin ((θb + θa) / 2) * Real.sin ((θb - θa) / 2) by
        rw [show (θa + θb) / 2 = (θb + θa) / 2 by ring,
          show (θa - θb) / 2 = -((θb - θa) / 2) by ring, Real.sin_neg]; ring]
  have hr_r : (r : ℝ) = (m : ℝ) - 1 - (s : ℝ) := by
    dsimp [r]; rw [Nat.cast_sub (by omega : s ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast; ring
  have hmid_eq : (θb + θa) / 2 = Real.pi / 2 - (s : ℝ) * Real.pi / (2 * (m : ℝ)) := by
    dsimp [θb, θa, zeroAngle]
    push_cast
    rw [hr_r]
    field_simp [hm_pos.ne']; ring
  have hdif_eq : (θb - θa) / 2 = 19 * Real.pi / (80 * (m : ℝ)) := by
    dsimp [θb, θa, zeroAngle, α]
    push_cast; field_simp [hm_pos.ne']; ring
  set v1 : ℝ := (s : ℝ) * Real.pi / (2 * (m : ℝ))
  have hv1_nn : 0 ≤ v1 := by positivity
  have hs_r : (s : ℝ) ≤ (m : ℝ) / 20 := by
    have : (s : ℝ) * 20 ≤ (m : ℝ) := by exact_mod_cast Nat.mul_le_of_le_div 20 s m hs2
    linarith
  have hv1_le : v1 ≤ 1 / 10 := by
    dsimp [v1]; rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hsin1_ge : (99 / 100 : ℝ) ≤ Real.sin ((θb + θa) / 2) := by
    rw [hmid_eq, Real.sin_pi_div_two_sub]
    have h1 := one_sub_sq_div_two_le_cos hv1_nn
    nlinarith
  set v2 : ℝ := 19 * Real.pi / (80 * (m : ℝ))
  have hv2_nn : 0 ≤ v2 := by positivity
  have hv2_le : v2 ≤ 1 / 100 := by
    dsimp [v2]; rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hsin2_ge : (99 / 100 : ℝ) * v2 ≤ Real.sin ((θb - θa) / 2) := by
    rw [hdif_eq]
    have hsub := sin_ge_sub_cube_div_six hv2_nn
    have : v2 ^ 3 / 6 ≤ (1 / 100 : ℝ) * v2 := by nlinarith [sq_nonneg v2]
    linarith
  rw [hcos_sub]
  have hmul := mul_le_mul hsin1_ge hsin2_ge (by positivity) (by positivity)
  nlinarith

private lemma smoothSign_integral_lower {m s : ℕ} (hm : 100 ≤ m) (hs1 : 1 ≤ s) (hs2 : s ≤ m / 20) :
    let r := m - 1 - s
    let α := Real.pi / (80 * (m : ℝ))
    let M := Real.cos (zeroAngle (2 * m) (m - 1)) * Real.sin (Real.pi / 40)
    let δ := M / 10
    let a := Real.cos (zeroAngle (2 * m) (r + 1) - α)
    let b := Real.cos (zeroAngle (2 * m) r + α)
    (99 / 100 : ℝ) * (b - a) ≤
      (-1 : ℝ) ^ (r + 1) *
        ∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t := by
  intro r α M δ a b
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_lt : r < m := by omega
  have hr1_lt : r + 1 < m := by omega
  have hz_m1 := zeroAngle_mem_Ioo_half m (m - 1) (by omega)
  have hM_pos : 0 < M := mul_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hz_m1.1], hz_m1.2⟩)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  set θa : ℝ := zeroAngle (2 * m) r + α
  set θb : ℝ := zeroAngle (2 * m) (r + 1) - α
  have hθ_step : zeroAngle (2 * m) (r + 1) - zeroAngle (2 * m) r = Real.pi / (2 * (m : ℝ)) := by
    dsimp [zeroAngle]; push_cast; field_simp [hm_pos.ne']; ring
  have hθ_ord : zeroAngle (2 * m) r < θa ∧ θa < θb ∧ θb < zeroAngle (2 * m) (r + 1) := by
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have h2α : 2 * α < Real.pi / (2 * (m : ℝ)) := by
      dsimp [α]
      rw [show 2 * (Real.pi / (80 * (m : ℝ))) = (2 * Real.pi) / (80 * (m : ℝ)) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    exact ⟨by dsimp [θa]; linarith [hα_pos],
      by dsimp [θa, θb]; linarith [hθ_step, h2α],
      by dsimp [θb]; linarith [hα_pos]⟩
  -- Step 1: Locate `[a, b]` inside `[halfGrid m (r + 1), halfGrid m r]`.
  have hz0 := zeroAngle_mem_Ioo_half m r hr_lt
  have hz1 := zeroAngle_mem_Ioo_half m (r + 1) hr1_lt
  have hsub_lo : halfGrid m (r + 1) ≤ a := by
    simp only [halfGrid, hr1_lt, ↓reduceIte]
    exact (Real.strictAntiOn_cos
      ⟨hz0.1.le.trans (by linarith [hθ_ord]), by linarith [Real.pi_pos, hz1.2]⟩
      ⟨hz1.1.le, by linarith [Real.pi_pos, hz1.2]⟩ hθ_ord.2.2).le
  have hsub_hi : b ≤ halfGrid m r := by
    simp only [halfGrid, hr_lt, ↓reduceIte]
    exact (Real.strictAntiOn_cos ⟨hz0.1.le, by linarith [Real.pi_pos, hz0.2]⟩
      ⟨hz0.1.le.trans hθ_ord.1.le, by linarith [Real.pi_pos, hθ_ord.2.1, hθ_ord.2.2, hz1.2]⟩
      hθ_ord.1).le
  have hab_le : a ≤ b := (Real.strictAntiOn_cos
    ⟨hz0.1.le.trans hθ_ord.1.le, by linarith [Real.pi_pos, hθ_ord.2.2, hz1.2]⟩
    ⟨hz0.1.le.trans hθ_ord.1.le |>.trans hθ_ord.2.1.le,
      by linarith [Real.pi_pos, hθ_ord.2.2, hz1.2]⟩
    hθ_ord.2.1).le
  -- Step 2: Restrict the non-negative integral from `[x_{r+1}, x_r]` to `[a, b]`.
  rw [← intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun t ↦ (-1 : ℝ) ^ (r + 1) * smoothSignIntegrand (2 * m) δ t) :=
    continuous_const.mul (smoothSignIntegrand_contDiff hδ_pos.ne').continuous
  have hnonneg : ∀ t ∈ Set.Icc (halfGrid m (r + 1)) (halfGrid m r),
      0 ≤ (-1 : ℝ) ^ (r + 1) * smoothSignIntegrand (2 * m) δ t := fun t ht ↦ by
    have ht0 : 0 ≤ t := by
      have h0 : 0 ≤ halfGrid m (r + 1) := by
        simp only [halfGrid, hr1_lt, ↓reduceIte]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hz1.1], hz1.2.le⟩
      exact h0.trans ht.1
    dsimp [smoothSignIntegrand]
    rw [mul_div_assoc']
    refine div_nonneg ?_ (Real.sqrt_nonneg _)
    calc 0 ≤ t * ((-1 : ℝ) ^ (r + 1) * (T ℝ ((2 * m : ℕ) : ℤ)).eval t) :=
          mul_nonneg ht0 (eval_T_two_mul_sign_on_halfGrid (by omega) hr_lt ht)
      _ = (-1 : ℝ) ^ (r + 1) * (t * (T ℝ ((2 * m : ℕ) : ℤ)).eval t) := by ring
  have h1 := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
    hsub_lo hab_le hsub_hi
    ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hnonneg t ⟨ht.1.le, ht.2⟩)
    (hcont.intervalIntegrable _ _)
  -- Step 3: Bound the integrand below by `99 / 100` throughout `[a, b]`.
  have h2 : ∫ t in a..b, (99 / 100 : ℝ) ≤
      ∫ t in a..b, (-1 : ℝ) ^ (r + 1) * smoothSignIntegrand (2 * m) δ t := by
    refine intervalIntegral.integral_mono_on hab_le intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun t ht ↦ ?_
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(Real.neg_one_le_cos θb).trans ht.1, ht.2.trans (Real.cos_le_one θa)⟩
    set θ : ℝ := Real.arccos t
    have hcosθ : Real.cos θ = t := Real.cos_arccos ht_mem.1 ht_mem.2
    have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hθ_lo : θa ≤ θ := (Real.strictAntiOn_cos.le_iff_ge hθ_mem
      ⟨hz0.1.le.trans hθ_ord.1.le, by linarith [Real.pi_pos, hθ_ord.2.2, hz1.2]⟩).mp
        (by rw [hcosθ]; exact ht.2)
    have hθ_hi : θ ≤ θb := (Real.strictAntiOn_cos.le_iff_ge
      ⟨hz0.1.le.trans hθ_ord.1.le |>.trans hθ_ord.2.1.le,
        by linarith [Real.pi_pos, hθ_ord.2.2, hz1.2]⟩
      hθ_mem).mp (by rw [hcosθ]; exact ht.1)
    have hθ_le_m1 : θ ≤ zeroAngle (2 * m) (m - 1) := by
      refine hθ_hi.trans (hθ_ord.2.2.le.trans ?_)
      dsimp [zeroAngle]; push_cast
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (r + 1 : ℝ) ≤ (m - 1 : ℕ) := by exact_mod_cast (by omega : r + 1 ≤ m - 1)
      nlinarith [Real.pi_pos]
    have ht_ge : Real.cos (zeroAngle (2 * m) (m - 1)) ≤ t := by
      rw [← hcosθ]
      exact (Real.strictAntiOn_cos.le_iff_ge ⟨hz_m1.1.le, by linarith [Real.pi_pos, hz_m1.2]⟩
        hθ_mem).mpr hθ_le_m1
    have hT_ge : Real.sin (Real.pi / 40) ≤
        (-1 : ℝ) ^ (r + 1) * (T ℝ ((2 * m : ℕ) : ℤ)).eval t := by
      rw [← hcosθ, T_real_cos]; push_cast
      set ψ : ℝ := 2 * (m : ℝ) * θ - ((r : ℝ) + 1) * Real.pi
      have hψ_lo : -(Real.pi / 2 - Real.pi / 40) ≤ ψ := by
        have := mul_le_mul_of_nonneg_left hθ_lo (by positivity : (0 : ℝ) ≤ 2 * m)
        have heq : 2 * (m : ℝ) * θa = (r : ℝ) * Real.pi + Real.pi / 2 + Real.pi / 40 := by
          dsimp [θa, zeroAngle, α]; push_cast; field_simp [hm_pos.ne']; ring
        dsimp [ψ]; linarith
      have hψ_hi : ψ ≤ Real.pi / 2 - Real.pi / 40 := by
        have := mul_le_mul_of_nonneg_left hθ_hi (by positivity : (0 : ℝ) ≤ 2 * m)
        have heq : 2 * (m : ℝ) * θb = ((r : ℝ) + 1) * Real.pi + Real.pi / 2 - Real.pi / 40 := by
          dsimp [θb, zeroAngle, α]; push_cast; field_simp [hm_pos.ne']; ring
        dsimp [ψ]; linarith
      have hcos_eq : Real.cos (2 * (m : ℝ) * θ) = (-1 : ℝ) ^ (r + 1) * Real.cos ψ := by
        rw [show 2 * (m : ℝ) * θ = ψ + ((r + 1 : ℕ) : ℤ) * Real.pi by
          dsimp [ψ]; push_cast; ring, Real.cos_add_int_mul_pi, zpow_natCast]
      rw [hcos_eq, ← mul_assoc, ← pow_add, show r + 1 + (r + 1) = 2 * (r + 1) by omega,
        pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
      have hcos_sym : Real.cos (Real.pi / 2 - Real.pi / 40) ≤ Real.cos ψ := by
        rw [← Real.cos_abs ψ]
        refine (Real.strictAntiOn_cos.le_iff_ge
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨abs_nonneg _, by linarith [abs_le.mpr ⟨hψ_lo, hψ_hi⟩, Real.pi_pos]⟩).mpr ?_
        exact abs_le.mpr ⟨hψ_lo, hψ_hi⟩
      rwa [Real.cos_pi_div_two_sub] at hcos_sym
    set y : ℝ := (-1 : ℝ) ^ (r + 1) * (t * (T ℝ ((2 * m : ℕ) : ℤ)).eval t)
    have hy_ge : M ≤ y := by
      have hc_nn : 0 ≤ Real.cos (zeroAngle (2 * m) (m - 1)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hz_m1.1], hz_m1.2.le⟩
      have hs_nn : 0 ≤ Real.sin (Real.pi / 40) :=
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).le
      calc M = Real.cos (zeroAngle (2 * m) (m - 1)) * Real.sin (Real.pi / 40) := rfl
        _ ≤ t * ((-1 : ℝ) ^ (r + 1) * (T ℝ ((2 * m : ℕ) : ℤ)).eval t) :=
            mul_le_mul ht_ge hT_ge hs_nn (hc_nn.trans ht_ge)
        _ = y := by dsimp [y]; ring
    have hy_pos : 0 < y := lt_of_lt_of_le hM_pos hy_ge
    set u : ℝ := t * (T ℝ ((2 * m : ℕ) : ℤ)).eval t
    have hval_eq : (-1 : ℝ) ^ (r + 1) * smoothSignIntegrand (2 * m) δ t =
        y / Real.sqrt (y ^ 2 + δ ^ 2) := by
      have hy_def : y = (-1 : ℝ) ^ (r + 1) * u := rfl
      have hy2 : u ^ 2 = y ^ 2 := by
        have hp : ((-1 : ℝ) ^ (r + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm (r + 1) 2, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
        calc u ^ 2 = 1 * u ^ 2 := (one_mul _).symm
          _ = ((-1 : ℝ) ^ (r + 1)) ^ 2 * u ^ 2 := by rw [hp]
          _ = ((-1 : ℝ) ^ (r + 1) * u) ^ 2 := by ring
          _ = y ^ 2 := rfl
      have harg : u ^ 2 + δ ^ 2 = y ^ 2 + δ ^ 2 := congrArg (· + δ ^ 2) hy2
      change (-1 : ℝ) ^ (r + 1) * (u / Real.sqrt (u ^ 2 + δ ^ 2)) = y / Real.sqrt (y ^ 2 + δ ^ 2)
      rw [mul_div_assoc', ← hy_def, harg]
    rw [hval_eq]
    have hsqM : Real.sqrt (M ^ 2 + δ ^ 2) ^ 2 = M ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hsqy : Real.sqrt (y ^ 2 + δ ^ 2) ^ 2 = y ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hrat_mono : M / Real.sqrt (M ^ 2 + δ ^ 2) ≤ y / Real.sqrt (y ^ 2 + δ ^ 2) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))]
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (M * Real.sqrt (y ^ 2 + δ ^ 2)) ^ 2
          = M ^ 2 * Real.sqrt (y ^ 2 + δ ^ 2) ^ 2 := by ring
        _ = M ^ 2 * (y ^ 2 + δ ^ 2) := by rw [hsqy]
        _ ≤ y ^ 2 * (M ^ 2 + δ ^ 2) := by
            have hmy : M ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hy_ge
            nlinarith [sq_nonneg δ]
        _ = y ^ 2 * Real.sqrt (M ^ 2 + δ ^ 2) ^ 2 := by rw [hsqM]
        _ = (y * Real.sqrt (M ^ 2 + δ ^ 2)) ^ 2 := by ring
    have h99 : (99 / 100 : ℝ) ≤ M / Real.sqrt (M ^ 2 + δ ^ 2) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      refine le_of_sq_le_sq ?_ hM_pos.le
      calc ((99 / 100 : ℝ) * Real.sqrt (M ^ 2 + δ ^ 2)) ^ 2
          = (99 / 100 : ℝ) ^ 2 * Real.sqrt (M ^ 2 + δ ^ 2) ^ 2 := by ring
        _ = (99 / 100 : ℝ) ^ 2 * (M ^ 2 + δ ^ 2) := by rw [hsqM]
        _ ≤ M ^ 2 := by dsimp [δ]; nlinarith [sq_nonneg M]
    exact h99.trans hrat_mono
  rw [intervalIntegral.integral_const] at h2
  simp only [smul_eq_mul] at h2
  rw [mul_comm] at h2
  exact h2.trans h1

private lemma smoothSign_subinterval_ge {m : ℕ} (hm : 100 ≤ m) {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ m / 20) :
    let r := m - 1 - s
    let M := Real.cos (zeroAngle (2 * m) (m - 1)) * Real.sin (Real.pi / 40)
    let δ := M / 10
    (0.91 : ℝ) / ((s : ℝ) + 1) ≤
      2 * (2 * (m : ℝ)) * ((-1 : ℝ) ^ (r + m + 1) * ∑ j ∈ Finset.range (r + 1),
          basisZeroAtZero m j) *
        ((-1 : ℝ) ^ (r + 1) *
          ∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t) := by
  intro r M δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_lt : r < m := by omega
  have htan_ge := smoothSign_tan_lower hm hs1 hs2
  have hba_ge := smoothSign_cos_diff_lower hm hs2
  have hint_sub := smoothSign_integral_lower hm hs1 hs2
  have hS_ge := signed_basis_sum_ge m (by omega) hr_lt
  have hA_ge : (99 / 100 : ℝ) * 4 * (m : ℝ) / ((2 * (s : ℝ) + 1) * Real.pi) ≤
      2 * (2 * (m : ℝ)) *
        ((-1 : ℝ) ^ (r + m + 1) * ∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j) := by
    calc (99 / 100 : ℝ) * 4 * (m : ℝ) / ((2 * (s : ℝ) + 1) * Real.pi)
        = 2 * (2 * (m : ℝ)) * (((99 / 100 : ℝ) * (4 * (m : ℝ)) /
            ((2 * (s : ℝ) + 1) * Real.pi)) / (4 * (m : ℝ))) := by
            field_simp [hm_pos.ne', Real.pi_ne_zero]; ring
      _ ≤ 2 * (2 * (m : ℝ)) * (Real.tan (zeroAngle (2 * m) r) / (4 * (m : ℝ))) := by
            gcongr
      _ ≤ 2 * (2 * (m : ℝ)) *
          ((-1 : ℝ) ^ (r + m + 1) * ∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j) := by
            gcongr
  have hB_ge : (99 / 100 : ℝ) * (2 * (99 / 100 : ℝ) * (99 / 100 : ℝ) *
        (19 * Real.pi / (80 * (m : ℝ)))) ≤
      (-1 : ℝ) ^ (r + 1) *
        ∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t :=
    (mul_le_mul_of_nonneg_left hba_ge (by positivity)).trans hint_sub
  have hprod_ge :
      (19 / 10 : ℝ) * (99 / 100 : ℝ) ^ 4 / (2 * (s : ℝ) + 1) ≤
        2 * (2 * (m : ℝ)) *
          ((-1 : ℝ) ^ (r + m + 1) * ∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j) *
          ((-1 : ℝ) ^ (r + 1) *
            ∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t) := by
    have hmul := mul_le_mul hA_ge hB_ge (by positivity) (le_trans (by positivity) hA_ge)
    refine hmul.trans_eq' ?_
    field_simp [hm_pos.ne', Real.pi_ne_zero]; ring
  have hs_le : (0.91 : ℝ) / ((s : ℝ) + 1) ≤
      (19 / 10 : ℝ) * (99 / 100 : ℝ) ^ 4 / (2 * (s : ℝ) + 1) := by
    have h1 : (2 * (s : ℝ) + 1) ≤ 2 * ((s : ℝ) + 1) := by linarith
    calc (0.91 : ℝ) / ((s : ℝ) + 1)
        = (1.82 : ℝ) / (2 * ((s : ℝ) + 1)) := by field_simp; ring
      _ ≤ (1.82 : ℝ) / (2 * (s : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      _ ≤ (19 / 10 : ℝ) * (99 / 100 : ℝ) ^ 4 / (2 * (s : ℝ) + 1) := by gcongr; norm_num
  exact hs_le.trans hprod_ge

private lemma harmonic_tail_ge {m : ℕ} (hm : 100 ≤ m) :
    (0.91 : ℝ) * (Real.log (m : ℝ) - Real.log 20 - 1) ≤
      ∑ s ∈ Finset.Icc 1 (m / 20), (0.91 : ℝ) / ((s : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbij : ∑ s ∈ Finset.Icc 1 (m / 20), ((s : ℝ) + 1)⁻¹ =
      ∑ k ∈ Finset.Icc 2 (m / 20 + 1), (k : ℝ)⁻¹ :=
    Finset.sum_nbij (fun s ↦ s + 1)
      (fun s hs ↦ by rw [Finset.mem_Icc] at hs ⊢; omega)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun k hk ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp; omega)
      (fun s _ ↦ by push_cast; rfl)
  have hsplit1 : ∑ k ∈ Finset.Icc 1 (m / 20 + 1), (k : ℝ)⁻¹ =
      1 + ∑ k ∈ Finset.Icc 2 (m / 20 + 1), (k : ℝ)⁻¹ := by
    rw [show Finset.Icc 1 (m / 20 + 1) = insert 1 (Finset.Icc 2 (m / 20 + 1)) by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    norm_num
  have hlog := log_add_one_le_harmonic (m / 20 + 1)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hlog
  simp only [Rat.cast_inv, Rat.cast_natCast] at hlog
  have hlog_m20 : Real.log (m : ℝ) - Real.log 20 ≤
      Real.log ((m / 20 + 1 + 1 : ℕ) : ℝ) := by
    rw [← Real.log_div hm_pos.ne' (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    have hlt : m < 20 * (m / 20 + 1) := by omega
    have : (m : ℝ) ≤ 20 * ((m / 20 + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hlt.le.trans (by omega)
    linarith
  calc (0.91 : ℝ) * (Real.log (m : ℝ) - Real.log 20 - 1)
      ≤ (0.91 : ℝ) * (Real.log ((m / 20 + 1 + 1 : ℕ) : ℝ) - 1) := by gcongr
    _ ≤ (0.91 : ℝ) * ∑ k ∈ Finset.Icc 2 (m / 20 + 1), (k : ℝ)⁻¹ := by gcongr; linarith
    _ = (0.91 : ℝ) * ∑ s ∈ Finset.Icc 1 (m / 20), ((s : ℝ) + 1)⁻¹ := by rw [hbij]
    _ = ∑ s ∈ Finset.Icc 1 (m / 20), (0.91 : ℝ) / ((s : ℝ) + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Smooth sharpness gap for Jackson-constant-free Lipschitz bounds**:
there exist an integer $q \ge 2$ and a smooth function $f \colon \mathbb{R} \to \mathbb{R}$ with
$|f'(x)| \le 1$ everywhere on $\mathbb{R}$ whose Chebyshev-zero interpolation error on $[-1, 1]$
strictly exceeds $\frac{1 + \mu_q}{q}$. -/
theorem exists_smooth_chebyshevZeroProjector_gap :
    ∃ (q : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f),
      2 ≤ q ∧ (∀ x : ℝ, |deriv f x| ≤ 1) ∧
        (1 + chebyshevZeroEndpoint q) / (q : ℝ) <
          ‖(⟨fun x ↦ f x.val, hf.continuous.comp continuous_subtypeVal⟩ :
              C(Set.Icc (-1 : ℝ) 1, ℝ)) -
            chebyshevZeroProjector (q - 1)
              ⟨fun x ↦ f x.val, hf.continuous.comp continuous_subtypeVal⟩‖ := by
  -- Step 1: Choose `m ≥ 100` where the harmonic lower bound beats the endpoint upper bound.
  have hRHS_lim : Tendsto (fun m : ℕ ↦ (0.91 : ℝ) * (Real.log (m : ℝ) - Real.log 20 - 1) -
      ((2 / 3 : ℝ) * Real.log (m : ℝ) + (2 / 3 : ℝ) * Real.log 2 + 4)) atTop atTop := by
    have hrewrite : (fun m : ℕ ↦ (0.91 : ℝ) * (Real.log (m : ℝ) - Real.log 20 - 1) -
        ((2 / 3 : ℝ) * Real.log (m : ℝ) + (2 / 3 : ℝ) * Real.log 2 + 4)) =
        fun m : ℕ ↦ (0.91 - 2 / 3 : ℝ) * Real.log (m : ℝ) +
          (-0.91 * Real.log 20 - 0.91 - (2 / 3) * Real.log 2 - 4) := by ext m; ring
    rw [hrewrite]
    exact ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)).atTop_add tendsto_const_nhds
  obtain ⟨m, hm100, hm_gt⟩ := ((eventually_ge_atTop 100).and
    (hRHS_lim.eventually (eventually_gt_atTop (0 : ℝ)))).exists
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℝ := Real.cos (zeroAngle (2 * m) (m - 1)) * Real.sin (Real.pi / 40)
  have hM_pos : 0 < M := by
    have hz := zeroAngle_mem_Ioo_half m (m - 1) (by omega)
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hz.1], hz.2⟩)
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  let δ : ℝ := M / 10
  have hδ_ne : δ ≠ 0 := (by dsimp [δ]; positivity : 0 < δ).ne'
  -- Step 2: Instantiate the smooth witness `f = smoothSignAnti (2 * m) δ` and expand at `0`.
  let f : ℝ → ℝ := smoothSignAnti (2 * m) δ
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := smoothSignAnti_contDiff hδ_ne
  refine ⟨2 * m, f, hf_cd, by omega, fun x ↦ abs_deriv_smoothSignAnti_le_one hδ_ne x, ?_⟩
  let fc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ f x.val, hf_cd.continuous.comp continuous_subtypeVal⟩
  have hfc0 : fc ⟨0, by norm_num⟩ = 0 := smoothSignAnti_zero (2 * m) δ
  have heven : ∀ x : Set.Icc (-1 : ℝ) 1,
      fc ⟨-x.val, by linarith [x.property.2], by linarith [x.property.1]⟩ = fc x :=
          fun x ↦ smoothSignAnti_neg δ x.val
  have hproj := chebyshevZeroProjector_at_zero_even (by omega : 1 ≤ m) fc heven hfc0
  have hnorm_ge : |chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩| ≤
      ‖fc - chebyshevZeroProjector (2 * m - 1) fc‖ := by
    have h0 := ContinuousMap.norm_coe_le_norm (fc - chebyshevZeroProjector (2 * m - 1) fc)
      ⟨0, by norm_num⟩
    simpa [hfc0, Real.norm_eq_abs] using h0
  let term : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ m * (∑ j ∈ Finset.range (r + 1), basisZeroAtZero m j) *
    (fc ⟨halfGrid m r, halfGrid_mem_Icc m r⟩ -
      fc ⟨halfGrid m (r + 1), halfGrid_mem_Icc m (r + 1)⟩)
  have hfc_diff : ∀ r : ℕ, fc ⟨halfGrid m r, halfGrid_mem_Icc m r⟩ -
      fc ⟨halfGrid m (r + 1), halfGrid_mem_Icc m (r + 1)⟩ =
      ∫ t in halfGrid m (r + 1)..halfGrid m r, smoothSignIntegrand (2 * m) δ t := fun r ↦ by
    dsimp [fc, f, smoothSignAnti]
    exact intervalIntegral.integral_interval_sub_left
      ((smoothSignIntegrand_contDiff hδ_ne).continuous.intervalIntegrable 0 _)
      ((smoothSignIntegrand_contDiff hδ_ne).continuous.intervalIntegrable 0 _)
  have hterm_nn : ∀ r ∈ Finset.range m, 0 ≤ term r := fun r hr ↦ by
    dsimp [term]
    rw [hfc_diff r]
    exact halfGrid_integrand_nonneg (by omega) (Finset.mem_range.mp hr)
  let Sidx : Finset ℕ := (Finset.Icc 1 (m / 20)).image fun s ↦ m - 1 - s
  have hSidx_sub : Sidx ⊆ Finset.range m := fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
    rw [Finset.mem_Icc] at hs; exact Finset.mem_range.mpr (by omega)
  have hSidx_inj : Set.InjOn (fun s ↦ m - 1 - s) (Finset.Icc 1 (m / 20)) := by
    intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have : m / 20 < m := Nat.div_lt_self (by omega) (by norm_num)
    dsimp only at hab; omega
  -- Step 3: Compare the lower bound on `(2 * m) * |L_{2m-1} f (0)|` with `1 + μ_{2m}`.
  have hmul_abs : (2 * (m : ℝ)) * |chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩| =
      (2 * (m : ℝ)) * (2 * ∑ r ∈ Finset.range m, term r) := by
    have hval : (-1 : ℝ) ^ m * chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩ =
        2 * ∑ r ∈ Finset.range m, term r := by
      rw [hproj, mul_left_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by dsimp [term]; ring
    have hnn : 0 ≤ (-1 : ℝ) ^ m * chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩ := by
      rw [hval]; exact mul_nonneg two_pos.le (Finset.sum_nonneg hterm_nn)
    calc (2 * (m : ℝ)) * |chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩|
        = (2 * (m : ℝ)) * (|(-1 : ℝ) ^ m| *
            |chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩|) := by simp
      _ = (2 * (m : ℝ)) * |(-1 : ℝ) ^ m *
            chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩| := by
            rw [abs_mul]
      _ = (2 * (m : ℝ)) * (2 * ∑ r ∈ Finset.range m, term r) := by rw [abs_of_nonneg hnn, hval]
  have hdrop : ∑ s ∈ Finset.Icc 1 (m / 20), (2 * (m : ℝ)) * (2 * term (m - 1 - s)) ≤
      (2 * (m : ℝ)) * |chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩| := by
    rw [← Finset.sum_image (f := fun r ↦ (2 * (m : ℝ)) * (2 * term r)) hSidx_inj,
      hmul_abs, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSidx_sub fun r hr _ ↦
      mul_nonneg (by positivity) (mul_nonneg two_pos.le (hterm_nn r hr))
  have hterm_ge : ∑ s ∈ Finset.Icc 1 (m / 20), (0.91 : ℝ) / ((s : ℝ) + 1) ≤
      ∑ s ∈ Finset.Icc 1 (m / 20), (2 * (m : ℝ)) * (2 * term (m - 1 - s)) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    have hg := smoothSign_subinterval_ge hm100 hs.1 hs.2
    refine hg.trans_eq ?_
    dsimp [term]
    rw [hfc_diff (m - 1 - s)]
    have hp : (-1 : ℝ) ^ (m - 1 - s + m + 1) * (-1 : ℝ) ^ (m - 1 - s + 1) = (-1 : ℝ) ^ m := by
      rw [← pow_add, show m - 1 - s + m + 1 + (m - 1 - s + 1) =
        2 * (m - 1 - s + 1) + m by omega, pow_add, pow_mul,
        show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    rw [← hp]; ring
  have hsum_ge := (harmonic_tail_ge hm100).trans (hterm_ge.trans hdrop)
  have hLHS_le : 1 + chebyshevZeroEndpoint (2 * m) ≤
      (2 / 3 : ℝ) * Real.log (m : ℝ) + (2 / 3 : ℝ) * Real.log 2 + 4 := by
    have hmu := chebyshevZeroEndpoint_le_two_div_pi_log_add (by omega : 1 ≤ 2 * m)
    have h2pi : 2 / Real.pi ≤ 2 / 3 := by gcongr; exact Real.pi_gt_three.le
    have h6pi : 6 / Real.pi ≤ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hlog_mul : Real.log ((2 * m : ℕ) : ℝ) = Real.log 2 + Real.log (m : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hm_pos.ne']
    have hlog_nn : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
    nlinarith [hmu, h2pi, h6pi, hlog_mul, hlog_nn]
  have hstrict : 1 + chebyshevZeroEndpoint (2 * m) <
      (2 * (m : ℝ)) * |chebyshevZeroProjector (2 * m - 1) fc ⟨0, by norm_num⟩| := by linarith
  have hdiv := (div_lt_iff₀' (by positivity : (0 : ℝ) < ((2 * m : ℕ) : ℝ))).mpr
    (by push_cast at hstrict ⊢; exact hstrict)
  exact hdiv.trans_le hnorm_ge

end Polynomial.Chebyshev

end
