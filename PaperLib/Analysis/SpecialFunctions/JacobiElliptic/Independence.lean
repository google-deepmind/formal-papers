module

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytic Linear Independence Toolkit for Extended Jacobi Elliptic Functions

This module establishes global real-analytic linear independence theorems on nontrivial compact
intervals `[a, b]` (`a < b`) for products of the extended Jacobi elliptic functions (`k ^ 2 ≠ 1`),
for the hyperbolic separatrix basis (`k ^ 2 = 1`), and for the trigonometric basis, together with a
sharpness witness at `k = 1`.

The unified proof strategy is:
1. Lift any vanishing linear combination on `[a, b]` under an invertible affine change of variables
   `t ↦ α * t + u₀` (`α ≠ 0`) to a whole-line identity on `ℝ` via analytic continuation
   (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`).
2. Extract algebraic constraints either by computing four explicit derivatives along the universal
   Jacobi ODE system and evaluating at `u = 0` (yielding a `5 × 5` linear system whose nonzero
   determinants are proportional to `(k ^ 2 - 1) ^ 3`), or by evaluating directly at canonical
   nodes (`{0, 1, -1}` for the hyperbolic separatrix and `{0, π, π / 2, -π / 2, π / 4}` for the
   trigonometric basis).

## Main declarations

* `TauCeti.Real.linearIndependent_jacobiProducts_of_sq_ne_one`: linear independence on `[a, b]`
  (`a < b`) of `cn * sn`, `sn * dn`, `dn * cn`, `sn²`, and `1` for every modulus `k` with
  `k ^ 2 ≠ 1` and every nondegenerate affine argument `α * t + u₀` (`α ≠ 0`).
* `TauCeti.Real.linearIndependent_hyperbolicSeparatrix`: linear independence on `[a, b]` (`a < b`)
  of `tanh / cosh`, `tanh²`, and `1` under nondegenerate affine substitution `α * t + u₀`.
* `TauCeti.Real.linearIndependent_trigBasis`: linear independence on `[a, b]` (`a < b`) of
  `cos`, `sin`, `cos * sin`, `sin² - cos²`, and `1` under nondegenerate affine substitution
  `k * t + θ₀`.
* `TauCeti.Real.exists_linearDependent_jacobiProducts_at_one`: sharpness witness at `k = 1`
  (`cnExt 1 * snExt 1 - snExt 1 * dnExt 1 = 0`), showing that the hypothesis `k ^ 2 ≠ 1` in
  `linearIndependent_jacobiProducts_of_sq_ne_one` cannot be dropped.

## References

* Toshiaki Fujiwara, Ernesto Pérez-Chavela, Shuqiang Zhu, *Equivalence of Rigid Motions and
  Relative Equilibria in the N-Body Problem on the Two-Sphere*, arXiv:2409.16545 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti.Real

open _root_.Real Filter Set
open scoped Topology

/-! ### Affine analytic continuation from a compact interval to `ℝ` -/

private lemma eq_zero_of_eq_zero_on_Icc {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ)
    {α u₀ a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    (h : ∀ t ∈ Set.Icc a b, g (α * t + u₀) = 0) :
    ∀ u : ℝ, g u = 0 := by
  let t_mid : ℝ := (a + b) / 2
  let u_mid : ℝ := α * t_mid + u₀
  have ht_mid : t_mid ∈ Set.Ioo a b := by dsimp [t_mid]; exact ⟨by linarith, by linarith⟩
  have hcont : Continuous fun u : ℝ ↦ (u - u₀) / α :=
    (continuous_id.sub continuous_const).div_const α
  have hpre : (fun u : ℝ ↦ (u - u₀) / α) ⁻¹' Set.Ioo a b ∈ 𝓝 u_mid := by
    refine (isOpen_Ioo.preimage hcont).mem_nhds ?_
    change (u_mid - u₀) / α ∈ Set.Ioo a b
    rwa [show (u_mid - u₀) / α = t_mid by dsimp [u_mid]; field_simp [hα]; ring]
  have hev : g =ᶠ[𝓝 u_mid] 0 := by
    refine Filter.mem_of_superset hpre fun u hu ↦ ?_
    have hmem : (u - u₀) / α ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hu
    have hu_eq : α * ((u - u₀) / α) + u₀ = u := by field_simp [hα]; ring
    simpa [hu_eq] using h ((u - u₀) / α) hmem
  intro u
  exact hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (Set.mem_univ u_mid) hev (Set.mem_univ u)

private lemma eq_zero_of_hasDerivAt_zero {f f' : ℝ → ℝ} (hf : ∀ u : ℝ, f u = 0)
    (hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u) :
    ∀ u : ℝ, f' u = 0 := by
  intro u
  have h0 : HasDerivAt f 0 u := (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall hf)
  exact (hderiv u).unique h0

/-! ### Linear independence of Jacobi products for `k ^ 2 ≠ 1` -/

/-- For every modulus `k` with `k ^ 2 ≠ 1`, every nondegenerate affine substitution `α * t + u₀`
(`α ≠ 0`), and every nontrivial compact interval `[a, b]` (`a < b`), the five functions
`cn * sn`, `sn * dn`, `dn * cn`, `sn²`, and `1` are linearly independent over `ℝ` on `[a, b]`. -/
theorem linearIndependent_jacobiProducts_of_sq_ne_one {k α u₀ a b : ℝ} (hk : k ^ 2 ≠ 1)
    (hα : α ≠ 0) (hab : a < b) {c₁ c₂ c₃ c₄ c₅ : ℝ}
    (h : ∀ t ∈ Set.Icc a b,
      c₁ * (jacobiCnExt k (α * t + u₀) * jacobiSnExt k (α * t + u₀)) +
        c₂ * (jacobiSnExt k (α * t + u₀) * jacobiDnExt k (α * t + u₀)) +
        c₃ * (jacobiDnExt k (α * t + u₀) * jacobiCnExt k (α * t + u₀)) +
        c₄ * jacobiSnExt k (α * t + u₀) ^ 2 + c₅ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 := by
  let s : ℝ → ℝ := jacobiSnExt k
  let c : ℝ → ℝ := jacobiCnExt k
  let d : ℝ → ℝ := jacobiDnExt k
  let g₀ : ℝ → ℝ := fun u ↦
    c₁ * (c u * s u) + c₂ * (s u * d u) + c₃ * (d u * c u) + c₄ * s u ^ 2 + c₅
  let g₁ : ℝ → ℝ := fun u ↦
    c₁ * ((1 - 2 * s u ^ 2) * d u) + c₂ * ((1 - 2 * k ^ 2 * s u ^ 2) * c u) +
      c₃ * (-s u * (1 + k ^ 2 - 2 * k ^ 2 * s u ^ 2)) + c₄ * (2 * s u * c u * d u)
  let g₂ : ℝ → ℝ := fun u ↦
    c₁ * (-s u * c u * (4 + k ^ 2 - 6 * k ^ 2 * s u ^ 2)) +
      c₂ * (-s u * d u * (1 + 4 * k ^ 2 - 6 * k ^ 2 * s u ^ 2)) +
      c₃ * ((-(1 + k ^ 2) + 6 * k ^ 2 * s u ^ 2) * c u * d u) +
      c₄ * (2 - 4 * (1 + k ^ 2) * s u ^ 2 + 6 * k ^ 2 * s u ^ 4)
  let g₃ : ℝ → ℝ := fun u ↦
    c₁ * ((-(4 + k ^ 2) + (8 + 20 * k ^ 2) * s u ^ 2 - 24 * k ^ 2 * s u ^ 4) * d u) +
      c₂ * ((-(1 + 4 * k ^ 2) + (20 * k ^ 2 + 8 * k ^ 4) * s u ^ 2 - 24 * k ^ 4 * s u ^ 4) *
        c u) +
      c₃ * (s u * ((1 + 14 * k ^ 2 + k ^ 4) - 20 * k ^ 2 * (1 + k ^ 2) * s u ^ 2 +
        24 * k ^ 4 * s u ^ 4)) +
      c₄ * ((-8 * (1 + k ^ 2) * s u + 24 * k ^ 2 * s u ^ 3) * c u * d u)
  have hs_an : AnalyticOnNhd ℝ s Set.univ := analyticOnNhd_jacobiSnExt k
  have hc_an : AnalyticOnNhd ℝ c Set.univ := analyticOnNhd_jacobiCnExt k
  have hd_an : AnalyticOnNhd ℝ d Set.univ := analyticOnNhd_jacobiDnExt k
  have hg₀_an : AnalyticOnNhd ℝ g₀ Set.univ := by
    refine (((((analyticOnNhd_const.mul (hc_an.mul hs_an)).add
      (analyticOnNhd_const.mul (hs_an.mul hd_an))).add
      (analyticOnNhd_const.mul (hd_an.mul hc_an))).add
      (analyticOnNhd_const.mul (hs_an.pow 2))).add analyticOnNhd_const)
  have hg₀_zero : ∀ u : ℝ, g₀ u = 0 := eq_zero_of_eq_zero_on_Icc hg₀_an hα hab h
  have hs' : ∀ u, HasDerivAt s (c u * d u) u := hasDerivAt_jacobiSnExt k
  have hc' : ∀ u, HasDerivAt c (-s u * d u) u := hasDerivAt_jacobiCnExt k
  have hd' : ∀ u, HasDerivAt d (-k ^ 2 * s u * c u) u := hasDerivAt_jacobiDnExt k
  have hsc : ∀ u, s u ^ 2 + c u ^ 2 = 1 := jacobiSnExt_sq_add_jacobiCnExt_sq k
  have hds : ∀ u, d u ^ 2 + k ^ 2 * s u ^ 2 = 1 := jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq k
  have hg₀_deriv : ∀ u : ℝ, HasDerivAt g₀ (g₁ u) u := fun u ↦ by
    have hraw := ((((((hc' u).fun_mul (hs' u)).const_mul c₁).fun_add
      (((hs' u).fun_mul (hd' u)).const_mul c₂)).fun_add
      (((hd' u).fun_mul (hc' u)).const_mul c₃)).fun_add
      (((hs' u).fun_pow 2).const_mul c₄)).add_const c₅
    refine hraw.congr_deriv ?_
    have h1 := hsc u
    have h2 := hds u
    simp only [Nat.cast_ofNat]
    linear_combination c₁ * d u * h1 + c₂ * c u * h2 - c₃ * s u * (k ^ 2 * h1 + h2)
  have hg₁_zero : ∀ u : ℝ, g₁ u = 0 := eq_zero_of_hasDerivAt_zero hg₀_zero hg₀_deriv
  have hg₁_deriv : ∀ u : ℝ, HasDerivAt g₁ (g₂ u) u := fun u ↦ by
    have ht1 := ((((hs' u).fun_pow 2).const_mul 2).const_sub 1).fun_mul (hd' u)
    have ht2 := ((((hs' u).fun_pow 2).const_mul (2 * k ^ 2)).const_sub 1).fun_mul (hc' u)
    have ht3 := (hs' u).fun_neg.fun_mul
      ((((hs' u).fun_pow 2).const_mul (2 * k ^ 2)).const_sub (1 + k ^ 2))
    have ht4 := (((hs' u).const_mul 2).fun_mul (hc' u)).fun_mul (hd' u)
    have hraw := (((ht1.const_mul c₁).fun_add (ht2.const_mul c₂)).fun_add
      (ht3.const_mul c₃)).fun_add (ht4.const_mul c₄)
    refine hraw.congr_deriv ?_
    have h1 := hsc u
    have h2 := hds u
    simp only [Nat.cast_ofNat]
    linear_combination -4 * c₁ * s u * c u * h2 - 4 * k ^ 2 * c₂ * s u * d u * h1 +
      2 * c₄ * (c u ^ 2 - s u ^ 2) * h2 + 2 * c₄ * (1 - 2 * k ^ 2 * s u ^ 2) * h1
  have hg₂_zero : ∀ u : ℝ, g₂ u = 0 := eq_zero_of_hasDerivAt_zero hg₁_zero hg₁_deriv
  have hg₂_deriv : ∀ u : ℝ, HasDerivAt g₂ (g₃ u) u := fun u ↦ by
    have ht1 := ((hs' u).fun_neg.fun_mul (hc' u)).fun_mul
      ((((hs' u).fun_pow 2).const_mul (6 * k ^ 2)).const_sub (4 + k ^ 2))
    have ht2 := ((hs' u).fun_neg.fun_mul (hd' u)).fun_mul
      ((((hs' u).fun_pow 2).const_mul (6 * k ^ 2)).const_sub (1 + 4 * k ^ 2))
    have ht3 := (((((hs' u).fun_pow 2).const_mul (6 * k ^ 2)).const_add
      (-(1 + k ^ 2))).fun_mul (hc' u)).fun_mul (hd' u)
    have ht4 := ((((hs' u).fun_pow 2).const_mul (4 * (1 + k ^ 2))).const_sub 2).fun_add
      (((hs' u).fun_pow 4).const_mul (6 * k ^ 2))
    have hraw := (((ht1.const_mul c₁).fun_add (ht2.const_mul c₂)).fun_add
      (ht3.const_mul c₃)).fun_add (ht4.const_mul c₄)
    refine hraw.congr_deriv ?_
    have h1 := hsc u
    have h2 := hds u
    simp only [Nat.cast_ofNat]
    linear_combination
      c₁ * (-(4 + k ^ 2) + 18 * k ^ 2 * s u ^ 2) * d u * h1 +
      c₂ * (-(1 + 4 * k ^ 2) + 18 * k ^ 2 * s u ^ 2) * c u * h2 +
      12 * k ^ 2 * c₃ * s u * (d u ^ 2 * h1 + (1 - s u ^ 2) * h2) -
      c₃ * s u * (-(1 + k ^ 2) + 6 * k ^ 2 * s u ^ 2) * (k ^ 2 * h1 + h2)
  have hg₃_zero : ∀ u : ℝ, g₃ u = 0 := eq_zero_of_hasDerivAt_zero hg₂_zero hg₂_deriv
  have hs0 : HasDerivAt s 1 0 := by simpa [s, c, d] using hs' 0
  have hc0 : HasDerivAt c 0 0 := by simpa [s, c, d] using hc' 0
  have hd0 : HasDerivAt d 0 0 := by simpa [s, c, d] using hd' 0
  have hg₃_deriv0 :
      HasDerivAt g₃ ((1 + 14 * k ^ 2 + k ^ 4) * c₃ - 8 * (1 + k ^ 2) * c₄) 0 := by
    have ht1 := (((((hs0.fun_pow 2).const_mul (8 + 20 * k ^ 2)).const_add
      (-(4 + k ^ 2))).fun_sub ((hs0.fun_pow 4).const_mul (24 * k ^ 2))).fun_mul hd0)
    have ht2 := (((((hs0.fun_pow 2).const_mul (20 * k ^ 2 + 8 * k ^ 4)).const_add
      (-(1 + 4 * k ^ 2))).fun_sub ((hs0.fun_pow 4).const_mul (24 * k ^ 4))).fun_mul hc0)
    have ht3 := hs0.fun_mul ((((hs0.fun_pow 2).const_mul (20 * k ^ 2 * (1 + k ^ 2))).const_sub
      (1 + 14 * k ^ 2 + k ^ 4)).fun_add ((hs0.fun_pow 4).const_mul (24 * k ^ 4)))
    have ht4 := ((((hs0.const_mul (-8 * (1 + k ^ 2))).fun_add
      ((hs0.fun_pow 3).const_mul (24 * k ^ 2))).fun_mul hc0).fun_mul hd0)
    have hraw := (((ht1.const_mul c₁).fun_add (ht2.const_mul c₂)).fun_add
      (ht3.const_mul c₃)).fun_add (ht4.const_mul c₄)
    refine hraw.congr_deriv ?_
    simp only [Nat.cast_ofNat, s, c, d, jacobiSnExt_zero, jacobiCnExt_zero, jacobiDnExt_zero]
    ring
  have hg₀_at0 : c₃ + c₅ = 0 := by simpa [g₀, s, c, d] using hg₀_zero 0
  have hg₁_at0 : c₁ + c₂ = 0 := by simpa [g₁, s, c, d] using hg₁_zero 0
  have hg₂_at0 : -(1 + k ^ 2) * c₃ + 2 * c₄ = 0 := by
    have h0 := hg₂_zero 0
    simp only [g₂, s, c, d, jacobiSnExt_zero, jacobiCnExt_zero, jacobiDnExt_zero] at h0
    linear_combination h0
  have hg₃_at0 : -(4 + k ^ 2) * c₁ - (1 + 4 * k ^ 2) * c₂ = 0 := by
    have h0 := hg₃_zero 0
    simp only [g₃, s, c, d, jacobiSnExt_zero, jacobiCnExt_zero, jacobiDnExt_zero] at h0
    linear_combination h0
  have hg₄_at0 : (1 + 14 * k ^ 2 + k ^ 4) * c₃ - 8 * (1 + k ^ 2) * c₄ = 0 := by
    have h0 : HasDerivAt g₃ 0 0 := (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hg₃_zero)
    exact hg₃_deriv0.unique h0
  have hk1 : k ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hc₁_mul : 3 * (k ^ 2 - 1) * c₁ = 0 := by
    linear_combination hg₃_at0 + (1 + 4 * k ^ 2) * hg₁_at0
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp hc₁_mul).resolve_left (mul_ne_zero (by norm_num) hk1)
  have hc₂ : c₂ = 0 := by linarith
  have hc₃_mul : -3 * (k ^ 2 - 1) ^ 2 * c₃ = 0 := by
    linear_combination hg₄_at0 + 4 * (1 + k ^ 2) * hg₂_at0
  have hc₃ : c₃ = 0 :=
    (mul_eq_zero.mp hc₃_mul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk1))
  have hc₄ : c₄ = 0 := by
    rw [hc₃, mul_zero, zero_add] at hg₂_at0
    linarith
  have hc₅ : c₅ = 0 := by linarith
  exact ⟨hc₁, hc₂, hc₃, hc₄, hc₅⟩

/-! ### Hyperbolic separatrix and trigonometric independence -/

/-- For every nondegenerate affine substitution `α * t + u₀` (`α ≠ 0`) and nontrivial compact
interval `[a, b]` (`a < b`), the three hyperbolic separatrix modes `tanh / cosh`, `tanh²`, and `1`
are linearly independent over `ℝ` on `[a, b]`. -/
theorem linearIndependent_hyperbolicSeparatrix {α u₀ a b : ℝ} (hα : α ≠ 0) (hab : a < b)
    {c₁ c₂ c₃ : ℝ}
    (h : ∀ t ∈ Set.Icc a b,
      c₁ * (_root_.Real.tanh (α * t + u₀) / _root_.Real.cosh (α * t + u₀)) +
        c₂ * _root_.Real.tanh (α * t + u₀) ^ 2 + c₃ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  let g : ℝ → ℝ := fun u ↦ c₁ * (_root_.Real.tanh u / _root_.Real.cosh u) +
    c₂ * _root_.Real.tanh u ^ 2 + c₃
  have htanh_an : AnalyticOnNhd ℝ _root_.Real.tanh Set.univ := by
    simpa only [jacobiSnExt_one_modulus] using analyticOnNhd_jacobiSnExt 1
  have hinv_cosh_an : AnalyticOnNhd ℝ (fun u ↦ (_root_.Real.cosh u)⁻¹) Set.univ := by
    simpa only [jacobiCnExt_one_modulus] using analyticOnNhd_jacobiCnExt 1
  have hg_an : AnalyticOnNhd ℝ g Set.univ := by
    have hmul := htanh_an.mul hinv_cosh_an
    have hdiv : AnalyticOnNhd ℝ (fun u ↦ _root_.Real.tanh u / _root_.Real.cosh u) Set.univ := by
      simpa only [div_eq_mul_inv] using hmul
    exact (((analyticOnNhd_const.mul hdiv).add
      (analyticOnNhd_const.mul (htanh_an.pow 2))).add analyticOnNhd_const)
  have hg_zero : ∀ u : ℝ, g u = 0 := eq_zero_of_eq_zero_on_Icc hg_an hα hab h
  have hg0 : c₃ = 0 := by simpa [g] using hg_zero 0
  have hg1 :
      c₁ * (_root_.Real.tanh 1 / _root_.Real.cosh 1) + c₂ * _root_.Real.tanh 1 ^ 2 = 0 := by
    simpa [g, hg0] using hg_zero 1
  have hgm1 :
      -c₁ * (_root_.Real.tanh 1 / _root_.Real.cosh 1) + c₂ * _root_.Real.tanh 1 ^ 2 = 0 := by
    simpa [g, hg0, _root_.Real.tanh_neg, _root_.Real.cosh_neg, neg_div] using hg_zero (-1)
  have htanh1_pos : 0 < _root_.Real.tanh 1 := by
    have hw := jacobiExt_one_modulus_witness
    rw [hw.1] at hw
    exact hw.2.1
  have hcosh1_pos : 0 < _root_.Real.cosh 1 := _root_.Real.cosh_pos 1
  have hsum : 2 * _root_.Real.tanh 1 ^ 2 * c₂ = 0 := by linear_combination hg1 + hgm1
  have hdiff : 2 * (_root_.Real.tanh 1 / _root_.Real.cosh 1) * c₁ = 0 := by
    linear_combination hg1 - hgm1
  have hc₁ : c₁ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left
      (mul_ne_zero two_ne_zero (div_pos htanh1_pos hcosh1_pos).ne')
  have hc₂ : c₂ = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero two_ne_zero (pow_pos htanh1_pos 2).ne')
  exact ⟨hc₁, hc₂, hg0⟩

/-- For every nonzero frequency `k ≠ 0`, phase offset `θ₀ : ℝ`, and nontrivial compact interval
`[a, b]` (`a < b`), the five trigonometric modes `cos`, `sin`, `cos * sin`, `sin² - cos²`, and `1`
are linearly independent over `ℝ` on `[a, b]`. -/
theorem linearIndependent_trigBasis {k θ₀ a b : ℝ} (hk : k ≠ 0) (hab : a < b)
    {c₁ c₂ c₃ c₄ c₅ : ℝ}
    (h : ∀ t ∈ Set.Icc a b,
      c₁ * _root_.Real.cos (k * t + θ₀) +
        c₂ * _root_.Real.sin (k * t + θ₀) +
        c₃ * (_root_.Real.cos (k * t + θ₀) * _root_.Real.sin (k * t + θ₀)) +
        c₄ * (_root_.Real.sin (k * t + θ₀) ^ 2 - _root_.Real.cos (k * t + θ₀) ^ 2) +
        c₅ = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 := by
  let g : ℝ → ℝ := fun θ ↦
    c₁ * _root_.Real.cos θ + c₂ * _root_.Real.sin θ +
      c₃ * (_root_.Real.cos θ * _root_.Real.sin θ) +
      c₄ * (_root_.Real.sin θ ^ 2 - _root_.Real.cos θ ^ 2) + c₅
  have hcos_an : AnalyticOnNhd ℝ _root_.Real.cos Set.univ := analyticOnNhd_cos
  have hsin_an : AnalyticOnNhd ℝ _root_.Real.sin Set.univ := analyticOnNhd_sin
  have hg_an : AnalyticOnNhd ℝ g Set.univ := by
    refine ((((((analyticOnNhd_const.mul hcos_an).add
      (analyticOnNhd_const.mul hsin_an)).add
      (analyticOnNhd_const.mul (hcos_an.mul hsin_an))).add
      (analyticOnNhd_const.mul ((hsin_an.pow 2).sub (hcos_an.pow 2)))).add
      analyticOnNhd_const))
  have hg_zero : ∀ θ : ℝ, g θ = 0 := eq_zero_of_eq_zero_on_Icc hg_an hk hab h
  have hg0 : c₁ - c₄ + c₅ = 0 := by
    have h0 := hg_zero 0
    simp only [g, _root_.Real.cos_zero, _root_.Real.sin_zero] at h0
    linarith
  have hgpi : -c₁ - c₄ + c₅ = 0 := by
    have hpi := hg_zero π
    simp only [g, _root_.Real.cos_pi, _root_.Real.sin_pi] at hpi
    linarith
  have hg_half : c₂ + c₄ + c₅ = 0 := by
    have hh := hg_zero (π / 2)
    simp only [g, _root_.Real.cos_pi_div_two, _root_.Real.sin_pi_div_two] at hh
    linarith
  have hg_nhalf : -c₂ + c₄ + c₅ = 0 := by
    have hnh := hg_zero (-(π / 2))
    simp only [g, _root_.Real.cos_neg, _root_.Real.sin_neg, _root_.Real.cos_pi_div_two,
      _root_.Real.sin_pi_div_two] at hnh
    linarith
  have hc₁ : c₁ = 0 := by linarith
  have hc₂ : c₂ = 0 := by linarith
  have hc₄ : c₄ = 0 := by linarith
  have hc₅ : c₅ = 0 := by linarith
  have hg_quarter := hg_zero (π / 4)
  simp only [g, hc₁, hc₂, hc₄, hc₅, zero_mul, zero_add, add_zero, _root_.Real.cos_pi_div_four,
    _root_.Real.sin_pi_div_four] at hg_quarter
  have hquarter_val : (√2 / 2) * (√2 / 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, _root_.Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hquarter_val] at hg_quarter
  have hc₃ : c₃ = 0 := by linarith
  exact ⟨hc₁, hc₂, hc₃, hc₄, hc₅⟩

/-! ### Sharpness witness at `k = 1` -/

/-- Sharpness witness at `k = 1`: along the hyperbolic separatrix, `cnExt 1 = dnExt 1` so
`cnExt 1 * snExt 1 - snExt 1 * dnExt 1 = 0` identically on `ℝ`, demonstrating that `k ^ 2 ≠ 1` in
`linearIndependent_jacobiProducts_of_sq_ne_one` cannot be dropped. -/
theorem exists_linearDependent_jacobiProducts_at_one :
    ∃ c₁ c₂ c₃ c₄ c₅ : ℝ,
      (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 ∨ c₄ ≠ 0 ∨ c₅ ≠ 0) ∧
      ∀ u : ℝ,
        c₁ * (jacobiCnExt 1 u * jacobiSnExt 1 u) +
          c₂ * (jacobiSnExt 1 u * jacobiDnExt 1 u) +
          c₃ * (jacobiDnExt 1 u * jacobiCnExt 1 u) +
          c₄ * jacobiSnExt 1 u ^ 2 + c₅ = 0 := by
  refine ⟨1, -1, 0, 0, 0, Or.inl one_ne_zero, fun u ↦ ?_⟩
  simp only [jacobiSnExt_one_modulus, jacobiCnExt_one_modulus, jacobiDnExt_one_modulus]
  ring

end TauCeti.Real
