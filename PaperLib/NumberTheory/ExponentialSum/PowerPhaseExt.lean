/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPairOrder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shifted Reciprocal and Inverse-Linear Power-Phase Witnesses

This module proves finite-order Graham--Kolesnik $s$-monomial smooth-scale approximation
theorems (`CircleMethod.HasMonomialSmoothScaleOrder`) for asymptotic power phases arising in
rational-approximation and $B$-process dual exponential sums:

- `CircleMethod.hasMonomialSmoothScaleOrder_div_rpow_add_const`: for $P \in \mathbb{N}$, $r > 0$,
  $x_0 > 0$, $\delta \ge 0$, and $\varepsilon > 0$, the shifted reciprocal power phase
  $x \mapsto x_0 / (x^r + \delta)$ satisfies `HasMonomialSmoothScaleOrder` of order $P$ on
  $[B, B + h]$ for all sufficiently large $B \ge B_0$ ($0 \le h \le B$) with $s = r + 1$ and
  $A = r x_0 B^{-(r + 1)}$.
- `CircleMethod.hasMonomialSmoothScaleOrder_rpow_inv_sub_const`: for $P \in \mathbb{N}$, $r > 0$,
  and $\varepsilon > 0$, there exists $K_0 \ge 2$ depending only on $P, r, \varepsilon$ such that
  whenever $B > 0$, $0 \le h \le B$, $0 \le \delta \le 1$, and $x_0 \ge K_0 (B + h)$, the phase
  $x \mapsto (x_0 / x - \delta)^r$ satisfies `HasMonomialSmoothScaleOrder` of order $P$ on
  $[B, B + h]$ with $s = r + 1$ and $A = r x_0^r B^{-(r + 1)}$.

## Main results

- `CircleMethod.hasMonomialSmoothScaleOrder_div_rpow_add_const`
- `CircleMethod.hasMonomialSmoothScaleOrder_rpow_inv_sub_const`

## References

* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums* (1991), London
  Mathematical Society Lecture Note Series **126**, Cambridge University Press, Chapter 3.
* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).

## Tags

exponential sum, Graham--Kolesnik, monomial smooth scale, power phase
-/

public section

namespace CircleMethod

section AsymptoticPowerWitnesses

private lemma iteratedDeriv_const_mul_rpow_of_pos (c θ : ℝ) :
    ∀ (j : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv j (fun t : ℝ ↦ c * t ^ θ) x =
        c * (∏ i ∈ Finset.range j, (θ - (i : ℝ))) * x ^ (θ - (j : ℝ))
  | 0, x, _ => by simp
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun t : ℝ ↦ c * t ^ θ) =ᶠ[nhds x]
        fun t : ℝ ↦ c * (∏ i ∈ Finset.range j, (θ - (i : ℝ))) * t ^ (θ - (j : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_const_mul_rpow_of_pos c θ j ht
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (p := θ - (j : ℝ)) (Or.inl hx.ne')).const_mul _)).deriv,
      Finset.prod_range_succ, Nat.cast_succ]
    ring_nf

private lemma prod_range_succ_sub_eq_neg_pow {θ : ℝ} :
    ∀ p : ℕ, ∏ i ∈ Finset.range (p + 1), (θ - (i : ℝ)) =
      θ * (-1 : ℝ) ^ p * ∏ i ∈ Finset.range p, (1 - θ + (i : ℝ))
  | 0 => by simp
  | p + 1 => by
    rw [Finset.prod_range_succ (fun i ↦ θ - (i : ℝ)) (p + 1), prod_range_succ_sub_eq_neg_pow p,
      Finset.prod_range_succ (fun i ↦ 1 - θ + (i : ℝ)) p, pow_succ, Nat.cast_succ]
    ring

private lemma iteratedDeriv_div_rpow_add_const_rem_bound {r δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ K : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ K, ∀ x : ℝ, 0 < x →
      |iteratedDeriv k (fun t : ℝ ↦ (t ^ r + δ)⁻¹ - t ^ (-r)) x| ≤
        M * δ * x ^ (-2 * r - (k : ℝ)) := by
  set a : ℝ → ℝ := fun t ↦ t ^ r + δ
  set u : ℝ → ℝ := fun t ↦ (t ^ r + δ)⁻¹ - t ^ (-r)
  have ha_pos : ∀ t : ℝ, 0 < t → 0 < a t := fun t ht ↦ by
    dsimp [a]; linarith [Real.rpow_pos_of_pos ht r]
  have ha_cd : ∀ t : ℝ, 0 < t → ContDiffAt ℝ ⊤ a t := fun t ht ↦
    (Real.contDiffAt_rpow_const_of_ne ht.ne').add contDiffAt_const
  have hu_cd : ∀ t : ℝ, 0 < t → ContDiffAt ℝ ⊤ u t := fun t ht ↦
    ((ha_cd t ht).inv (ha_pos t ht).ne').sub (Real.contDiffAt_rpow_const_of_ne ht.ne')
  have hau_eq : ∀ t : ℝ, 0 < t → a t * u t = -δ * t ^ (-r) := fun t ht ↦ by
    have htr : t ^ r ≠ 0 := (Real.rpow_pos_of_pos ht r).ne'
    have hat : t ^ r + δ ≠ 0 := (ha_pos t ht).ne'
    dsimp [a, u]
    rw [mul_sub, mul_inv_cancel₀ hat, Real.rpow_neg ht.le]
    field_simp [htr]
    ring
  have ha_deriv_succ : ∀ (j : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv (j + 1) a x =
        (∏ m ∈ Finset.range (j + 1), (r - (m : ℝ))) * x ^ (r - ((j + 1 : ℕ) : ℝ)) := by
    intro j x hx
    have hadd : iteratedDeriv (j + 1) a x =
        iteratedDeriv (j + 1) (fun t : ℝ ↦ 1 * t ^ r) x +
          iteratedDeriv (j + 1) (fun _ : ℝ ↦ δ) x := by
      have heq : a = fun t ↦ (1 * t ^ r) + δ := by ext t; simp [a]
      rw [heq]
      exact iteratedDeriv_fun_add
        ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).of_le le_top)
        (contDiffAt_const.of_le le_top)
    rw [hadd, iteratedDeriv_const_mul_rpow_of_pos 1 r (j + 1) hx, one_mul,
      show iteratedDeriv (j + 1) (fun _ : ℝ ↦ δ) x = 0 by simp [iteratedDeriv_const], add_zero]
  intro K
  induction K with
  | zero =>
    -- Base case (`k = 0`): use `a x * u x = -δ * x ^ (-r)` and `x ^ r ≤ a x`.
    refine ⟨1, zero_le_one, fun k hk x hx ↦ ?_⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, one_mul]
    have h1 : u x = (-δ * x ^ (-r)) / a x :=
      (eq_div_iff (ha_pos x hx).ne').mpr (by rw [mul_comm, hau_eq x hx])
    have ha_ge : x ^ r ≤ a x := by dsimp [a]; linarith
    have hxr_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx r
    rw [h1, abs_div, abs_mul, abs_neg, abs_of_nonneg hδ,
      abs_of_pos (Real.rpow_pos_of_pos hx (-r)), abs_of_pos (ha_pos x hx)]
    calc δ * x ^ (-r) / a x
        ≤ δ * x ^ (-r) / x ^ r :=
          div_le_div_of_nonneg_left (by positivity) hxr_pos ha_ge
      _ = δ * (x ^ (-r) * x ^ (-r)) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hx.le]
      _ = δ * x ^ (-2 * r) := by
          rw [← Real.rpow_add hx, show -r + -r = -2 * r by ring]
  | succ K ih =>
    -- Inductive step (`k = K + 1`): apply the Leibniz rule to `a * u = -δ * t ^ (-r)`.
    obtain ⟨M, hM, hM_bd⟩ := ih
    set D : ℝ := |∏ m ∈ Finset.range (K + 1), (-r - (m : ℝ))| +
      ∑ j ∈ Finset.range (K + 1), ((K + 1).choose (j + 1) : ℝ) *
        |∏ m ∈ Finset.range (j + 1), (r - (m : ℝ))| * M
    refine ⟨max M D, le_max_of_le_left hM, fun k hk x hx ↦ ?_⟩
    rcases Nat.of_le_succ hk with hkK | rfl
    · exact (hM_bd k hkK x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left M D) hδ) (by positivity))
    have hev : (fun t ↦ a t * u t) =ᶠ[nhds x] fun t ↦ -δ * t ^ (-r) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using hau_eq t ht
    have hleib : iteratedDeriv (K + 1) (fun t ↦ a t * u t) x =
        ∑ i ∈ Finset.range (K + 2),
          ((K + 1).choose i : ℝ) * iteratedDeriv i a x * iteratedDeriv (K + 1 - i) u x :=
      iteratedDeriv_fun_mul ((ha_cd x hx).of_le le_top) ((hu_cd x hx).of_le le_top)
    rw [hev.iteratedDeriv_eq (K + 1), Finset.sum_range_succ'] at hleib
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
      Nat.sub_zero] at hleib
    have hux_eq : a x * iteratedDeriv (K + 1) u x =
        iteratedDeriv (K + 1) (fun t ↦ -δ * t ^ (-r)) x -
          ∑ j ∈ Finset.range (K + 1), ((K + 1).choose (j + 1) : ℝ) *
            iteratedDeriv (j + 1) a x * iteratedDeriv (K - j) u x := by
      have hsub : ∀ j, K + 1 - (j + 1) = K - j := fun _ ↦ Nat.succ_sub_succ_eq_sub K _
      simp_rw [hsub] at hleib; linarith
    have hrhs1 : |iteratedDeriv (K + 1) (fun t ↦ -δ * t ^ (-r)) x| =
        |∏ m ∈ Finset.range (K + 1), (-r - (m : ℝ))| * δ *
          x ^ (-r - ((K + 1 : ℕ) : ℝ)) := by
      rw [iteratedDeriv_const_mul_rpow_of_pos (-δ) (-r) (K + 1) hx, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg hδ, abs_of_pos (Real.rpow_pos_of_pos hx _)]
      ring
    have hsum_bd : |∑ j ∈ Finset.range (K + 1), ((K + 1).choose (j + 1) : ℝ) *
          iteratedDeriv (j + 1) a x * iteratedDeriv (K - j) u x| ≤
        (∑ j ∈ Finset.range (K + 1), ((K + 1).choose (j + 1) : ℝ) *
          |∏ m ∈ Finset.range (j + 1), (r - (m : ℝ))| * M) * δ *
          x ^ (-r - ((K + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_lt : j < K + 1 := Finset.mem_range.mp hj
      rw [ha_deriv_succ j x hx, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hx _)]
      have hu_j := hM_bd (K - j) (Nat.sub_le K j) x hx
      calc ((K + 1).choose (j + 1) : ℝ) *
              (|∏ m ∈ Finset.range (j + 1), (r - (m : ℝ))| * x ^ (r - ((j + 1 : ℕ) : ℝ))) *
              |iteratedDeriv (K - j) u x|
          ≤ ((K + 1).choose (j + 1) : ℝ) *
              (|∏ m ∈ Finset.range (j + 1), (r - (m : ℝ))| * x ^ (r - ((j + 1 : ℕ) : ℝ))) *
              (M * δ * x ^ (-2 * r - ((K - j : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hu_j (by positivity)
        _ = ((K + 1).choose (j + 1) : ℝ) *
              |∏ m ∈ Finset.range (j + 1), (r - (m : ℝ))| * M * δ *
              (x ^ (r - ((j + 1 : ℕ) : ℝ)) * x ^ (-2 * r - ((K - j : ℕ) : ℝ))) := by ring
        _ = ((K + 1).choose (j + 1) : ℝ) *
              |∏ m ∈ Finset.range (j + 1), (r - (m : ℝ))| * M * δ *
              x ^ (-r - ((K + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hx]
            congr 2
            have hcast : ((K - j : ℕ) : ℝ) = (K : ℝ) - (j : ℝ) :=
              Nat.cast_sub (Nat.le_of_lt_succ hj_lt)
            rw [hcast]; push_cast; ring
    have hprod_abs : a x * |iteratedDeriv (K + 1) u x| ≤
        D * δ * x ^ (-r - ((K + 1 : ℕ) : ℝ)) := by
      have htri := abs_sub (iteratedDeriv (K + 1) (fun t ↦ -δ * t ^ (-r)) x)
        (∑ j ∈ Finset.range (K + 1), ((K + 1).choose (j + 1) : ℝ) *
          iteratedDeriv (j + 1) a x * iteratedDeriv (K - j) u x)
      rw [← hux_eq, abs_mul, abs_of_pos (ha_pos x hx)] at htri
      have hsumD : |∏ m ∈ Finset.range (K + 1), (-r - (m : ℝ))| * δ *
            x ^ (-r - ((K + 1 : ℕ) : ℝ)) +
          (∑ j ∈ Finset.range (K + 1), ((K + 1).choose (j + 1) : ℝ) *
            |∏ m ∈ Finset.range (j + 1), (r - (m : ℝ))| * M) * δ *
            x ^ (-r - ((K + 1 : ℕ) : ℝ)) =
          D * δ * x ^ (-r - ((K + 1 : ℕ) : ℝ)) := by dsimp [D]; ring
      linarith [htri, hrhs1, hsum_bd, hsumD]
    have hxr_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx r
    have ha_ge : x ^ r ≤ a x := by dsimp [a]; linarith
    have hdiv : |iteratedDeriv (K + 1) u x| ≤ D * δ * x ^ (-2 * r - ((K + 1 : ℕ) : ℝ)) := by
      have hle1 : x ^ r * |iteratedDeriv (K + 1) u x| ≤ D * δ * x ^ (-r - ((K + 1 : ℕ) : ℝ)) :=
        (mul_le_mul_of_nonneg_right ha_ge (abs_nonneg _)).trans hprod_abs
      rw [← le_div_iff₀' hxr_pos, div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_assoc (D * δ),
        ← Real.rpow_add hx, show -r - ((K + 1 : ℕ) : ℝ) + -r = -2 * r - ((K + 1 : ℕ) : ℝ) by ring]
        at hle1
      exact hle1
    exact hdiv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right M D) hδ) (by positivity))

private lemma hasMonomialSmoothScaleOrder_neg_rpow_add_rem {P : ℕ} {r c B h ε : ℝ}
    {g : ℝ → ℝ} (rem : ℝ → ℝ) (hr : 0 < r) (hc : 0 < c) (hB : 0 < B) (hε : 0 < ε)
    (hg_cd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)))
    (hderiv : ∀ p < P, ∀ x ∈ Set.Icc B (B + h),
      iteratedDeriv (p + 1) g x =
        iteratedDeriv (p + 1) (fun t : ℝ ↦ c * t ^ (-r)) x +
          c * iteratedDeriv (p + 1) rem x)
    (hrem : ∀ p < P, ∀ x ∈ Set.Icc B (B + h),
      |iteratedDeriv (p + 1) rem x| ≤ ε * r * x ^ (-(r + 1 + (p : ℝ)))) :
    HasMonomialSmoothScaleOrder P g B h (r + 1) (r * c * B ^ (-(r + 1))) ε := by
  rw [hasMonomialSmoothScaleOrder_iff]
  refine ⟨by linarith, hg_cd, -1, Or.inr rfl, fun p hp x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hAB : r * c * B ^ (-(r + 1)) * B ^ (r + 1) = r * c := by
    rw [mul_assoc (r * c), ← Real.rpow_add hB, show -(r + 1) + (r + 1) = 0 by ring,
      Real.rpow_zero, mul_one]
  have hmain_eq : iteratedDeriv (p + 1) (fun t : ℝ ↦ c * t ^ (-r)) x =
      (-1 : ℝ) * (-1 : ℝ) ^ p * (∏ i ∈ Finset.range p, (r + 1 + (i : ℝ))) *
        (r * c * B ^ (-(r + 1)) * B ^ (r + 1)) * x ^ (-(r + 1 + (p : ℝ))) := by
    rw [iteratedDeriv_const_mul_rpow_of_pos c (-r) (p + 1) hx_pos,
      prod_range_succ_sub_eq_neg_pow p, hAB, Nat.cast_succ,
      show 1 - (-r) = r + 1 by ring,
      show -r - ((p : ℝ) + 1) = -(r + 1 + (p : ℝ)) by ring]
    ring
  rw [hderiv p hp x hx, hmain_eq, add_sub_cancel_left, abs_mul, abs_of_pos hc, hAB]
  have hprod_ge_one : 1 ≤ ∏ i ∈ Finset.range p, (r + 1 + (i : ℝ)) :=
    Finset.one_le_prod₀ fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]
  calc c * |iteratedDeriv (p + 1) rem x|
      ≤ c * (ε * r * x ^ (-(r + 1 + (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hrem p hp x hx) hc.le
    _ = ε * 1 * (r * c) * x ^ (-(r + 1 + (p : ℝ))) := by ring
    _ ≤ ε * (∏ i ∈ Finset.range p, (r + 1 + (i : ℝ))) * (r * c) *
          x ^ (-(r + 1 + (p : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_ge_one hε.le)
            (by positivity))
          (by positivity)

/-- Shifted reciprocal power-phase witness for `CircleMethod.HasMonomialSmoothScaleOrder`: for
$P \in \mathbb{N}$, $r > 0$, $x_0 > 0$, $\delta \ge 0$, and $\varepsilon > 0$, there exists a
threshold $B_0 \ge 1$ such that for all $B \ge B_0$ and $0 \le h \le B$, the phase
$x \mapsto x_0 / (x^r + \delta)$ satisfies `HasMonomialSmoothScaleOrder` of order $P$ on
$[B, B + h]$ with monomial exponent $s = r + 1$ and derivative scale
$A = r x_0 B^{-(r + 1)}$. -/
theorem hasMonomialSmoothScaleOrder_div_rpow_add_const (P : ℕ) {r x₀ δ ε : ℝ}
    (hr : 0 < r) (hx₀ : 0 < x₀) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ B h : ℝ, B₀ ≤ B → 0 ≤ h → h ≤ B →
      HasMonomialSmoothScaleOrder P (fun x ↦ x₀ / (x ^ r + δ)) B h
        (r + 1) (r * x₀ * B ^ (-(r + 1))) ε := by
  -- Step 1: Choose `B₀` large enough that `M * δ * B ^ (-r) ≤ ε * r`.
  obtain ⟨M, hM, hu_bd⟩ := iteratedDeriv_div_rpow_add_const_rem_bound hδ P
  set Q : ℝ := M * δ / (ε * r)
  have hQ_nn : 0 ≤ Q := by positivity
  set B₀ : ℝ := (Q + 1) ^ (1 / r)
  have hB₀_ge : 1 ≤ B₀ := Real.one_le_rpow (by linarith) (by positivity)
  refine ⟨B₀, hB₀_ge, fun B h hB _ _ ↦ ?_⟩
  have hB_pos : 0 < B := by linarith
  set g : ℝ → ℝ := fun x ↦ x₀ / (x ^ r + δ)
  set u : ℝ → ℝ := fun x ↦ (x ^ r + δ)⁻¹ - x ^ (-r)
  have hden_pos : ∀ x : ℝ, 0 < x → 0 < x ^ r + δ := fun x hx ↦ by
    linarith [Real.rpow_pos_of_pos hx r]
  have hg_cd_at : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ⊤ g x := fun x hx ↦
    contDiffAt_const.div ((Real.contDiffAt_rpow_const_of_ne hx.ne').add contDiffAt_const)
      (hden_pos x hx).ne'
  have hu_cd_at : ∀ x : ℝ, 0 < x → ContDiffAt ℝ ⊤ u x := fun x hx ↦
    (((Real.contDiffAt_rpow_const_of_ne hx.ne').add contDiffAt_const).inv
      (hden_pos x hx).ne').sub (Real.contDiffAt_rpow_const_of_ne hx.ne')
  -- Step 2: Decompose `g = x₀ * t ^ (-r) + x₀ * u` and apply the shared monomial-remainder bound.
  have hg_decomp : g = fun t ↦ x₀ * t ^ (-r) + x₀ * u t := by
    ext t; dsimp [g, u]; ring
  have hBr_ge : Q ≤ B ^ r := by
    have h1 : B₀ ^ r ≤ B ^ r := Real.rpow_le_rpow (by positivity) hB hr.le
    have h2 : B₀ ^ r = Q + 1 := by
      dsimp [B₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
    linarith
  have hMδ_le : M * δ * B ^ (-r) ≤ ε * r := by
    have h1 : M * δ ≤ B ^ r * (ε * r) := (div_le_iff₀ (by positivity)).mp hBr_ge
    calc M * δ * B ^ (-r)
        ≤ B ^ r * (ε * r) * B ^ (-r) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hB_pos.le _)
      _ = (ε * r) * (B ^ r * B ^ (-r)) := by ring
      _ = ε * r := by
          rw [← Real.rpow_add hB_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  refine hasMonomialSmoothScaleOrder_neg_rpow_add_rem u hr hx₀ hB_pos hε
    (fun x hx ↦ (hg_cd_at x (lt_of_lt_of_le hB_pos hx.1)).contDiffWithinAt) ?_ ?_
  · intro p _ x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
    rw [hg_decomp, iteratedDeriv_fun_add
      ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx_pos.ne')).of_le le_top)
      ((contDiffAt_const.mul (hu_cd_at x hx_pos)).of_le le_top)]
    nth_rw 2 [iteratedDeriv_const_mul_field]
  · intro p hp x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hB_pos hx.1
    have hu_p := hu_bd (p + 1) (by omega) x hx_pos
    have hx_exp : x ^ (-2 * r - ((p + 1 : ℕ) : ℝ)) =
        x ^ (-r) * x ^ (-(r + 1 + (p : ℝ))) := by
      rw [← Real.rpow_add hx_pos]; congr 1; push_cast; ring
    have hxB_rpow : x ^ (-r) ≤ B ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos hB_pos hx.1 (by linarith)
    calc |iteratedDeriv (p + 1) u x|
        ≤ M * δ * x ^ (-2 * r - ((p + 1 : ℕ) : ℝ)) := hu_p
      _ = M * δ * x ^ (-r) * x ^ (-(r + 1 + (p : ℝ))) := by rw [hx_exp]; ring
      _ ≤ M * δ * B ^ (-r) * x ^ (-(r + 1 + (p : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxB_rpow (by positivity)) (by positivity)
      _ ≤ ε * r * x ^ (-(r + 1 + (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hMδ_le (by positivity)

private lemma rpow_le_one_add_two_neg_of_mem_Icc {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 1)
    (a : ℝ) : y ^ a ≤ 1 + (2 : ℝ) ^ (-a) := by
  have hy_pos : 0 < y := by linarith
  rcases le_or_gt 0 a with ha | ha
  · exact (Real.rpow_le_one hy_pos.le hy2 ha).trans (le_add_of_nonneg_right (by positivity))
  · have h1 : y ^ a ≤ (1 / 2 : ℝ) ^ a := Real.rpow_le_rpow_of_nonpos (by norm_num) hy1 ha.le
    have h2 : (1 / 2 : ℝ) ^ a = (2 : ℝ) ^ (-a) := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    linarith

private lemma abs_one_sub_rpow_sub_one_le {r u : ℝ} (hr : 0 < r) (hu0 : 0 ≤ u)
    (hu_half : u ≤ 1 / 2) :
    |(1 - u) ^ r - 1| ≤ r * (1 + (2 : ℝ) ^ (1 - r)) * u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  have hlt : 1 - u < 1 := by linarith
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ r) (Set.Icc (1 - u) 1) := fun y hy ↦
    (Real.continuousAt_rpow_const y r (Or.inl (by linarith [hy.1]))).continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo (1 - u) 1,
      HasDerivAt (fun z : ℝ ↦ z ^ r) (r * y ^ (r - 1)) y := fun y hy ↦
    Real.hasDerivAt_rpow_const (Or.inl (by linarith [hy.1]))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ r)
    (fun y : ℝ ↦ r * y ^ (r - 1)) hlt hcont hderiv
  rw [Real.one_rpow, show 1 - (1 - u) = u by ring, eq_div_iff hu_pos.ne'] at hslope
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hξ_bd : ξ ^ (r - 1) ≤ 1 + (2 : ℝ) ^ (1 - r) := by
    simpa [show -(r - 1) = 1 - r by ring] using
      rpow_le_one_add_two_neg_of_mem_Icc (by linarith [hξ.1]) hξ.2.le (r - 1)
  have heq : (1 - u) ^ r - 1 = -(r * ξ ^ (r - 1) * u) := by linarith
  rw [heq, abs_neg, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_bd hr.le) hu_pos.le

private lemma iteratedDeriv_one_sub_mul_rpow (α r : ℝ) :
    ∀ (j : ℕ) {x : ℝ}, 0 < 1 - α * x →
      iteratedDeriv j (fun t : ℝ ↦ (1 - α * t) ^ r) x =
        (-α) ^ j * (∏ m ∈ Finset.range j, (r - (m : ℝ))) * (1 - α * x) ^ (r - (j : ℝ))
  | 0, x, _ => by simp
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hop : IsOpen {t : ℝ | 0 < 1 - α * t} :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
    have hev : iteratedDeriv j (fun t : ℝ ↦ (1 - α * t) ^ r) =ᶠ[nhds x]
        fun t : ℝ ↦ (-α) ^ j * (∏ m ∈ Finset.range j, (r - (m : ℝ))) *
          (1 - α * t) ^ (r - (j : ℝ)) := by
      filter_upwards [hop.mem_nhds hx] with t ht
      exact iteratedDeriv_one_sub_mul_rpow α r j ht
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 - α * t) (-α) x :=
      (((hasDerivAt_id' x).const_mul α).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 - α * t) ^ (r - (j : ℝ)))
        ((r - (j : ℝ)) * (1 - α * x) ^ (r - (j : ℝ) - 1) * (-α)) x :=
      (hinner.rpow_const (p := r - (j : ℝ)) (Or.inl hx.ne')).congr_deriv (by ring)
    rw [hev.deriv_eq, (hpow.const_mul _).deriv, Finset.prod_range_succ, pow_succ, Nat.cast_succ]
    ring_nf

private noncomputable def rpowInvSubCoeff (r : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then r * (1 + (2 : ℝ) ^ (1 - r))
  else |∏ m ∈ Finset.range j, (r - (m : ℝ))| * (1 + (2 : ℝ) ^ ((j : ℝ) - r))

private lemma rpowInvSubCoeff_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    0 ≤ rpowInvSubCoeff r j := by
  dsimp [rpowInvSubCoeff]; split_ifs
  · exact mul_nonneg hr (by positivity)
  · exact mul_nonneg (abs_nonneg _) (by positivity)

private noncomputable def rpowInvSubTerm (r : ℝ) (p : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (p + 2),
    ((p + 1).choose j : ℝ) * rpowInvSubCoeff r j *
      |∏ m ∈ Finset.range (p + 1 - j), (-r - (m : ℝ))|

private lemma rpowInvSubTerm_nonneg {r : ℝ} (hr : 0 ≤ r) (p : ℕ) :
    0 ≤ rpowInvSubTerm r p :=
  Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rpowInvSubCoeff_nonneg hr j)) (abs_nonneg _)

private noncomputable def rpowInvSubSum (r : ℝ) (P : ℕ) : ℝ :=
  ∑ p ∈ Finset.range P, rpowInvSubTerm r p

private lemma rpowInvSubTerm_le_rpowInvSubSum {r : ℝ} (hr : 0 ≤ r) {p P : ℕ} (hp : p < P) :
    rpowInvSubTerm r p ≤ rpowInvSubSum r P :=
  Finset.single_le_sum (fun q _ ↦ rpowInvSubTerm_nonneg hr q) (Finset.mem_range.mpr hp)

private lemma rpow_inv_sub_const_rem_deriv_bound {r x₀ δ B h K₀ : ℝ}
    (hr : 0 < r) (hB : 0 < B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hK₀_ge4 : 4 ≤ K₀) (hx₀_ge : K₀ * (B + h) ≤ x₀) (hBh_pos : 0 < B + h)
    (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc B (B + h)) :
    |iteratedDeriv j (fun t : ℝ ↦ (1 - (δ / x₀) * t) ^ r - 1) x| ≤
      rpowInvSubCoeff r j / K₀ * x ^ (-(j : ℝ)) := by
  have hK₀_pos : 0 < K₀ := by linarith
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (mul_pos hK₀_pos hBh_pos) hx₀_ge
  set α : ℝ := δ / x₀
  have hα_nn : 0 ≤ α := div_nonneg hδ0 hx₀_pos.le
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hαx_K₀ : α * x ≤ 1 / K₀ := by
    dsimp [α]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hx₀_pos hK₀_pos]
    have h1 : δ * x ≤ B + h := (mul_le_of_le_one_left hx_pos.le hδ1).trans hx.2
    calc δ * x * K₀ ≤ (B + h) * K₀ := mul_le_mul_of_nonneg_right h1 hK₀_pos.le
      _ = 1 * (K₀ * (B + h)) := by ring
      _ ≤ 1 * x₀ := mul_le_mul_of_nonneg_left hx₀_ge zero_le_one
  have hαx_half : α * x ≤ 1 / 2 := hαx_K₀.trans (by
    rw [one_div, one_div]; exact inv_anti₀ two_pos (by linarith))
  have hone_sub_pos : 0 < 1 - α * x := by linarith
  rcases eq_or_ne j 0 with rfl | hj0
  · -- Case `j = 0`: apply the mean-value estimate to `(1 - α * x) ^ r - 1`.
    simp only [rpowInvSubCoeff, ↓reduceIte, iteratedDeriv_zero, Nat.cast_zero, neg_zero,
      Real.rpow_zero, mul_one]
    have h1 := abs_one_sub_rpow_sub_one_le hr (mul_nonneg hα_nn hx_pos.le) hαx_half
    exact h1.trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by rwa [one_div] at hαx_K₀) (by positivity))
  · -- Case `j = m + 1`: differentiate `(1 - α * t) ^ r` directly and absorb `(α * x) ^ m ≤ 1`.
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hf : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (1 - α * t) ^ r) x :=
      (Real.contDiffAt_rpow_const_of_ne hone_sub_pos.ne').comp x
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
    have hsub_const : iteratedDeriv (m + 1) (fun t : ℝ ↦ (1 - α * t) ^ r - 1) x =
        iteratedDeriv (m + 1) (fun t : ℝ ↦ (1 - α * t) ^ r) x := by
      rw [iteratedDeriv_fun_sub (hf.of_le le_top) (contDiffAt_const.of_le le_top),
        show iteratedDeriv (m + 1) (fun _ : ℝ ↦ (1 : ℝ)) x = 0 by simp [iteratedDeriv_const],
        sub_zero]
    rw [hsub_const, iteratedDeriv_one_sub_mul_rpow α r (m + 1) hone_sub_pos]
    simp only [rpowInvSubCoeff, Nat.succ_ne_zero, ↓reduceIte]
    have h1sub : (1 - α * x) ^ (r - ((m + 1 : ℕ) : ℝ)) ≤
        1 + (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - r) := by
      simpa [show -(r - ((m + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) - r by ring] using
        rpow_le_one_add_two_neg_of_mem_Icc (by linarith)
          (by linarith [mul_nonneg hα_nn hx_pos.le]) (r - ((m + 1 : ℕ) : ℝ))
    have hpow_α : α ^ (m + 1) ≤ (1 / K₀) * x ^ (-((m + 1 : ℕ) : ℝ)) := by
      have hαx_le1 : α * x ≤ 1 := hαx_K₀.trans (div_le_one_of_le₀ (by linarith) hK₀_pos.le)
      have hpow_le : (α * x) ^ (m + 1) ≤ 1 / K₀ := by
        rw [pow_succ']
        exact (mul_le_of_le_one_right (mul_nonneg hα_nn hx_pos.le)
          (pow_le_one₀ (mul_nonneg hα_nn hx_pos.le) hαx_le1)).trans hαx_K₀
      rw [mul_pow] at hpow_le
      have hxpow_pos : 0 < x ^ (m + 1) := pow_pos hx_pos (m + 1)
      rw [← le_div_iff₀ hxpow_pos, div_eq_mul_inv, ← Real.rpow_natCast x (m + 1),
        ← Real.rpow_neg hx_pos.le] at hpow_le
      exact hpow_le
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg hα_nn,
      abs_of_pos (Real.rpow_pos_of_pos hone_sub_pos _)]
    calc α ^ (m + 1) * |∏ k ∈ Finset.range (m + 1), (r - (k : ℝ))| *
            (1 - α * x) ^ (r - ((m + 1 : ℕ) : ℝ))
        ≤ ((1 / K₀) * x ^ (-((m + 1 : ℕ) : ℝ))) *
            |∏ k ∈ Finset.range (m + 1), (r - (k : ℝ))| *
            (1 + (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - r)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hpow_α (abs_nonneg _))
            h1sub (Real.rpow_nonneg hone_sub_pos.le _) (by positivity)
      _ = |∏ k ∈ Finset.range (m + 1), (r - (k : ℝ))| *
            (1 + (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - r)) / K₀ *
            x ^ (-((m + 1 : ℕ) : ℝ)) := by ring

private lemma rpow_inv_sub_const_mul_rem_deriv_bound {r x₀ δ B h K₀ : ℝ}
    (hr : 0 < r) (hB : 0 < B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hK₀_ge4 : 4 ≤ K₀) (hx₀_ge : K₀ * (B + h) ≤ x₀) (hBh_pos : 0 < B + h)
    (p : ℕ) {x : ℝ} (hx : x ∈ Set.Icc B (B + h)) :
    |iteratedDeriv (p + 1) (fun t : ℝ ↦ t ^ (-r) * ((1 - (δ / x₀) * t) ^ r - 1)) x| ≤
      rpowInvSubTerm r p / K₀ * x ^ (-(r + 1 + (p : ℝ))) := by
  have hK₀_pos : 0 < K₀ := by linarith
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (mul_pos hK₀_pos hBh_pos) hx₀_ge
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have hαx_half : (δ / x₀) * x ≤ 1 / 2 := by
    have h1 : δ * x ≤ B + h := (mul_le_of_le_one_left hx_pos.le hδ1).trans hx.2
    have h2 : 4 * (B + h) ≤ x₀ := (mul_le_mul_of_nonneg_right hK₀_ge4 hBh_pos.le).trans hx₀_ge
    rw [div_mul_eq_mul_div, div_le_iff₀ hx₀_pos]
    linarith
  have hone_sub_pos : 0 < 1 - (δ / x₀) * x := by linarith
  set w : ℝ → ℝ := fun t ↦ (1 - (δ / x₀) * t) ^ r - 1
  have hw_cd : ContDiffAt ℝ ⊤ w x :=
    ((Real.contDiffAt_rpow_const_of_ne hone_sub_pos.ne').comp x
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).sub contDiffAt_const
  have hmul_eq : iteratedDeriv (p + 1) (fun t ↦ t ^ (-r) * w t) x =
      ∑ j ∈ Finset.range (p + 2),
        ((p + 1).choose j : ℝ) * iteratedDeriv j w x *
          iteratedDeriv (p + 1 - j) (fun t : ℝ ↦ 1 * t ^ (-r)) x := by
    have hcomm : (fun t : ℝ ↦ t ^ (-r) * w t) = fun t ↦ w t * (1 * t ^ (-r)) := by ext t; ring
    rw [hcomm]
    exact iteratedDeriv_fun_mul (hw_cd.of_le le_top)
      ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx_pos.ne')).of_le le_top)
  dsimp [rpowInvSubTerm]
  rw [hmul_eq, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_le : j ≤ p + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hw_j := rpow_inv_sub_const_rem_deriv_bound hr hB hδ0 hδ1 hK₀_ge4 hx₀_ge hBh_pos j hx
  rw [iteratedDeriv_const_mul_rpow_of_pos 1 (-r) (p + 1 - j) hx_pos, one_mul,
    abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
  calc ((p + 1).choose j : ℝ) * |iteratedDeriv j w x| *
          (|∏ m ∈ Finset.range (p + 1 - j), (-r - (m : ℝ))| *
            x ^ (-r - ((p + 1 - j : ℕ) : ℝ)))
      ≤ ((p + 1).choose j : ℝ) * (rpowInvSubCoeff r j / K₀ * x ^ (-(j : ℝ))) *
          (|∏ m ∈ Finset.range (p + 1 - j), (-r - (m : ℝ))| *
            x ^ (-r - ((p + 1 - j : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw_j (Nat.cast_nonneg _)) (by positivity)
    _ = ((p + 1).choose j : ℝ) * rpowInvSubCoeff r j *
          |∏ m ∈ Finset.range (p + 1 - j), (-r - (m : ℝ))| * K₀⁻¹ *
          (x ^ (-(j : ℝ)) * x ^ (-r - ((p + 1 - j : ℕ) : ℝ))) := by
        rw [div_eq_mul_inv]; ring
    _ = ((p + 1).choose j : ℝ) * rpowInvSubCoeff r j *
          |∏ m ∈ Finset.range (p + 1 - j), (-r - (m : ℝ))| * K₀⁻¹ *
          x ^ (-(r + 1 + (p : ℝ))) := by
        rw [← Real.rpow_add hx_pos]; congr 2
        have hcast : ((p + 1 - j : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) - (j : ℝ) :=
          Nat.cast_sub hj_le
        rw [hcast]; push_cast; ring

/-- Shifted inverse-linear power-phase witness for `CircleMethod.HasMonomialSmoothScaleOrder`: for
$P \in \mathbb{N}$, $r > 0$, and $\varepsilon > 0$, there exists $K_0 \ge 2$ depending only on
$P, r, \varepsilon$ such that whenever $B > 0$, $0 \le h \le B$, $0 \le \delta \le 1$, and
$x_0 \ge K_0 (B + h)$, the phase $x \mapsto (x_0 / x - \delta)^r$ satisfies
`HasMonomialSmoothScaleOrder` of order $P$ on $[B, B + h]$ with monomial exponent $s = r + 1$ and
derivative scale $A = r x_0^r B^{-(r + 1)}$. -/
theorem hasMonomialSmoothScaleOrder_rpow_inv_sub_const (P : ℕ) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 2 ≤ K₀ ∧ ∀ x₀ δ B h : ℝ, 0 < B → 0 ≤ h → h ≤ B → 0 ≤ δ → δ ≤ 1 →
      K₀ * (B + h) ≤ x₀ →
      HasMonomialSmoothScaleOrder P (fun x ↦ (x₀ / x - δ) ^ r) B h
        (r + 1) (r * x₀ ^ r * B ^ (-(r + 1))) ε := by
  -- Step 1: Set `K₀` from the cumulative Leibniz remainder sum and establish positivity on `U`.
  let K₀ : ℝ := max 4 (rpowInvSubSum r P / (ε * r))
  have hK₀_ge4 : 4 ≤ K₀ := le_max_left _ _
  have hK₀_pos : 0 < K₀ := by linarith
  refine ⟨K₀, by linarith, fun x₀ δ B h hB _ _ hδ0 hδ1 hx₀_ge ↦ ?_⟩
  have hBh_pos : 0 < B + h := by linarith
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (mul_pos hK₀_pos hBh_pos) hx₀_ge
  let U : Set ℝ := Set.Ioo 0 (2 * (B + h))
  have hU_open : IsOpen U := isOpen_Ioo
  have hsub_U : Set.Icc B (B + h) ⊆ U := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hαt_half : ∀ t ∈ U, (δ / x₀) * t ≤ 1 / 2 := fun t ht ↦ by
    rw [div_mul_eq_mul_div, div_le_iff₀ hx₀_pos]
    have h1 : δ * t ≤ 1 * (2 * (B + h)) := mul_le_mul hδ1 ht.2.le ht.1.le zero_le_one
    have h2 : 4 * (B + h) ≤ x₀ :=
      (mul_le_mul_of_nonneg_right hK₀_ge4 hBh_pos.le).trans hx₀_ge
    linarith
  have hone_sub_pos : ∀ t ∈ U, 0 < 1 - (δ / x₀) * t := fun t ht ↦ by linarith [hαt_half t ht]
  let g : ℝ → ℝ := fun t ↦ (x₀ / t - δ) ^ r
  let w : ℝ → ℝ := fun t ↦ (1 - (δ / x₀) * t) ^ r - 1
  have hg_cd_U : ∀ t ∈ U, ContDiffAt ℝ ⊤ g t := fun t ht ↦ by
    have hval : x₀ / t - δ = x₀ * t⁻¹ * (1 - (δ / x₀) * t) := by
      field_simp [ht.1.ne', hx₀_pos.ne']
    have hne : x₀ / t - δ ≠ 0 := by
      rw [hval]; exact mul_ne_zero (mul_ne_zero hx₀_pos.ne' (inv_ne_zero ht.1.ne'))
        (hone_sub_pos t ht).ne'
    exact (Real.contDiffAt_rpow_const_of_ne hne).comp t
      (((contDiffAt_const.div contDiffAt_id ht.1.ne')).sub contDiffAt_const)
  have hw_cd_U : ∀ t ∈ U, ContDiffAt ℝ ⊤ w t := fun t ht ↦
    ((Real.contDiffAt_rpow_const_of_ne (hone_sub_pos t ht).ne').comp t
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))).sub contDiffAt_const
  -- Step 2: Factor `g = x₀^r * t^(-r) + x₀^r * (t^(-r) * w t)` on `U` and finish via the
  -- shared monomial-remainder estimate.
  have hg_eq_U : ∀ t ∈ U, g t = x₀ ^ r * t ^ (-r) + x₀ ^ r * (t ^ (-r) * w t) := fun t ht ↦ by
    have hval : x₀ / t - δ = (x₀ * t⁻¹) * (1 - (δ / x₀) * t) := by
      field_simp [ht.1.ne', hx₀_pos.ne']
    dsimp [g, w]
    rw [hval,
      Real.mul_rpow (mul_nonneg hx₀_pos.le (inv_nonneg.mpr ht.1.le)) (hone_sub_pos t ht).le,
      Real.mul_rpow hx₀_pos.le (inv_nonneg.mpr ht.1.le), Real.inv_rpow ht.1.le,
      ← Real.rpow_neg ht.1.le]
    ring
  refine hasMonomialSmoothScaleOrder_neg_rpow_add_rem (fun t ↦ t ^ (-r) * w t) hr
    (Real.rpow_pos_of_pos hx₀_pos r) hB hε
    (fun x hx ↦ (hg_cd_U x (hsub_U hx)).contDiffWithinAt) ?_ ?_
  · intro p _ x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
    have hxU : x ∈ U := hsub_U hx
    have hev : g =ᶠ[nhds x] fun t ↦ x₀ ^ r * t ^ (-r) + x₀ ^ r * (t ^ (-r) * w t) := by
      filter_upwards [hU_open.mem_nhds hxU] with t ht using hg_eq_U t ht
    rw [hev.iteratedDeriv_eq (p + 1), iteratedDeriv_fun_add
      ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx_pos.ne')).of_le le_top)
      ((contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hx_pos.ne').mul
        (hw_cd_U x hxU))).of_le le_top)]
    nth_rw 2 [iteratedDeriv_const_mul_field]
  · intro p hp x hx
    have hrem_bd : |iteratedDeriv (p + 1) (fun t ↦ t ^ (-r) * w t) x| ≤
        rpowInvSubTerm r p / K₀ * x ^ (-(r + 1 + (p : ℝ))) :=
      rpow_inv_sub_const_mul_rem_deriv_bound hr hB hδ0 hδ1 hK₀_ge4 hx₀_ge hBh_pos p hx
    have hMp_le_MP : rpowInvSubTerm r p ≤ rpowInvSubSum r P :=
      rpowInvSubTerm_le_rpowInvSubSum hr.le hp
    have hMp_div : rpowInvSubTerm r p / K₀ ≤ ε * r := by
      rw [div_le_iff₀ hK₀_pos]
      have h1 : rpowInvSubSum r P / (ε * r) ≤ K₀ := le_max_right _ _
      have h2 : rpowInvSubSum r P ≤ K₀ * (ε * r) :=
        (div_le_iff₀ (by positivity : 0 < ε * r)).mp h1
      linarith
    exact hrem_bd.trans
      (mul_le_mul_of_nonneg_right hMp_div (Real.rpow_nonneg (lt_of_lt_of_le hB hx.1).le _))

end AsymptoticPowerWitnesses

end CircleMethod
