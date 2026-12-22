/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Topology.Algebra.Order.Field

/-!
# First-Order and Jensen Inequalities for Uniformly Convex Functions

This module develops first-order supporting hyperplane bounds and discrete Jensen-type
modulus inequalities for uniformly convex functions (`UniformConvexOn`) on normed spaces and
ordered real intervals:

1. **Zero-displacement modulus bound**: `Convex.UniformConvexOn.nonpos_zero` and
   `Convex.UniformConvexOn.eq_zero_of_nonneg`.
2. **First-order derivative and Fréchet derivative lower bounds**:
   `Convex.UniformConvexOn.add_fderiv_add_le` and `Convex.UniformConvexOn.add_deriv_mul_add_le`,
   showing that for a uniformly convex function `f` on a convex set `s`, any derivative at `x ∈ s`
   satisfies `f x + f' (y - x) + φ ‖y - x‖ ≤ f y` for all `y ∈ s`.
3. **Discrete Jensen inequality with modulus remainder**:
   `Convex.UniformConvexOn.sum_mul_modulus_le` and
   `Convex.UniformConvexOn.sum_mul_modulus_real_le`, bounding
   `∑ i ∈ t, w i * φ ‖x i - ∑ j ∈ t, w j • x j‖` from above by the Jensen functional
   `∑ i ∈ t, w i * f (x i) - f (∑ i ∈ t, w i • x i)`.
4. **Sayyari's adjacent-difference Jensen bound**:
   `Convex.UniformConvexOn.adjacent_modulus_sum_le` and
   `Convex.UniformConvexOn.adjacent_modulus_sum_le_of_perm` for monotone moduli on real intervals.

## Main declarations

* `Convex.UniformConvexOn.nonpos_zero`, `Convex.UniformConvexOn.eq_zero_of_nonneg`
* `Convex.UniformConvexOn.add_fderiv_add_le`, `Convex.UniformConvexOn.add_deriv_mul_add_le`
* `Convex.UniformConvexOn.sum_mul_modulus_le`, `Convex.UniformConvexOn.sum_mul_modulus_real_le`
* `Convex.UniformConvexOn.adjacent_modulus_sum_le`,
  `Convex.UniformConvexOn.adjacent_modulus_sum_le_of_perm`

## References

* Shoshana Abramovich, *On Jensen Functional, Convexity and Uniform Convexity*, arXiv:2405.15681
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace Convex

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {φ : ℝ → ℝ}
  {f : E → ℝ}

/-- If `f` is uniformly convex on a nonempty set `s` with modulus `φ`, then `φ 0 ≤ 0`. -/
theorem UniformConvexOn.nonpos_zero (hf : UniformConvexOn s φ f) (hs : s.Nonempty) :
    φ 0 ≤ 0 := by
  obtain ⟨x, hx⟩ := hs
  have h := hf.2 hx hx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
    rw [← add_smul]
    norm_num
  rw [hmid, sub_self, norm_zero, smul_eq_mul] at h
  linarith

/-- If `f` is uniformly convex on a nonempty set `s` with modulus `φ` and `0 ≤ φ 0`, then
`φ 0 = 0`. -/
theorem UniformConvexOn.eq_zero_of_nonneg (hf : UniformConvexOn s φ f) (hs : s.Nonempty)
    (hφ0 : 0 ≤ φ 0) : φ 0 = 0 :=
  le_antisymm (UniformConvexOn.nonpos_zero hf hs) hφ0

/-- First-order supporting lower bound for a uniformly convex function on a normed space:
if `f` is `φ`-uniformly convex on a convex set `s` with `φ 0 ≤ 0` and has Fréchet derivative `f'`
within `s` at `x ∈ s`, then `f x + f' (y - x) + φ ‖y - x‖ ≤ f y` for all `y ∈ s`. -/
theorem UniformConvexOn.add_fderiv_add_le (hf : UniformConvexOn s φ f) (hφ0 : φ 0 ≤ 0)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {f' : E →L[ℝ] ℝ} (hf' : HasFDerivWithinAt f f' s x) :
    f x + f' (y - x) + φ ‖y - x‖ ≤ f y := by
  by_cases hyx : y = x
  · subst hyx
    simp only [sub_self, map_zero, add_zero, norm_zero]
    linarith
  · have hmem : MapsTo (fun t : ℝ ↦ x + t • (y - x)) (Ioo 0 1) s := by
      intro t ht
      dsimp only
      have hcomb : x + t • (y - x) = t • y + (1 - t) • x := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hcomb]
      exact hf.1 hy hx ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
    have hcurve : HasDerivWithinAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) (Ioo 0 1) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ioo 0 1)).smul_const (y - x)).const_add x
    have hcomp : HasDerivWithinAt (fun t : ℝ ↦ f (x + t • (y - x))) (f' (y - x)) (Ioo 0 1) 0 := by
      have h0 : x + (0 : ℝ) • (y - x) = x := by simp
      have hf'0 : HasFDerivWithinAt f f' s (x + (0 : ℝ) • (y - x)) := by rwa [h0]
      simpa [Function.comp_def] using hf'0.comp_hasDerivWithinAt (0 : ℝ) hcurve hmem
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
        (𝓝[>] (0 : ℝ)) (𝓝 (f' (y - x))) := by
      have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ioo (0 : ℝ) 1 \ {0}] 0 := by
        have hnh : 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ) = 𝓝[>] (0 : ℝ) :=
          nhdsWithin_Ioo_eq_nhdsGT zero_lt_one
        rw [← hnh]
        exact nhdsWithin_mono 0 fun t ht ↦ ⟨ht, ht.1.ne'⟩
      have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hcomp).mono_left hnhds
      unfold slope at h1
      simp only [sub_zero, zero_smul, add_zero, smul_eq_mul] at h1
      exact h1
    have hrhs : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x) + (1 - t) * φ ‖y - x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (f' (y - x) + φ ‖y - x‖)) := by
      have hcont : Tendsto (fun t : ℝ ↦ (1 - t) * φ ‖y - x‖) (𝓝[>] (0 : ℝ))
          (𝓝 ((1 - 0) * φ ‖y - x‖)) :=
        ((continuous_const.sub continuous_id').mul continuous_const).continuousWithinAt
      simpa using hslope.add hcont
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        t⁻¹ * (f (x + t • (y - x)) - f x) + (1 - t) * φ ‖y - x‖ ≤ f y - f x := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have hcomb : t • y + (1 - t) • x = x + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      have huc := hf.2 hy hx ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at huc
      have hmul : f (x + t • (y - x)) - f x ≤ t * (f y - f x - (1 - t) * φ ‖y - x‖) := by
        linarith
      have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.1.le)
      rw [inv_mul_cancel_left₀ ht.1.ne'] at hinv
      linarith
    have hlim : f' (y - x) + φ ‖y - x‖ ≤ f y - f x :=
      le_of_tendsto_of_tendsto hrhs tendsto_const_nhds hbound
    linarith

/-- Discrete Jensen inequality with modulus remainder for a uniformly convex function on a real
normed space. -/
theorem UniformConvexOn.sum_mul_modulus_le {ι : Type*} (hf : UniformConvexOn s φ f)
    (hφ0 : φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f s) {t : Finset ι} {w : ι → ℝ} {x : ι → E}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hx : ∀ i ∈ t, x i ∈ s) :
    ∑ i ∈ t, w i * φ ‖x i - ∑ j ∈ t, w j • x j‖ ≤
      ∑ i ∈ t, w i * f (x i) - f (∑ i ∈ t, w i • x i) := by
  set xbar : E := ∑ j ∈ t, w j • x j
  have hxbar : xbar ∈ s := hf.1.sum_mem hw₀ hw₁ hx
  have hf' : HasFDerivWithinAt f (fderivWithin ℝ f s xbar) s xbar :=
    (hf_diff xbar hxbar).hasFDerivWithinAt
  have hterm : ∀ i ∈ t, w i * (f xbar + fderivWithin ℝ f s xbar (x i - xbar) + φ ‖x i - xbar‖) ≤
      w i * f (x i) := fun i hi ↦
    mul_le_mul_of_nonneg_left (UniformConvexOn.add_fderiv_add_le hf hφ0 hxbar (hx i hi) hf')
      (hw₀ i hi)
  have hsum := Finset.sum_le_sum hterm
  have hlin : ∑ i ∈ t, w i * fderivWithin ℝ f s xbar (x i - xbar) = 0 := by
    have h1 : ∑ i ∈ t, w i * fderivWithin ℝ f s xbar (x i - xbar) =
        fderivWithin ℝ f s xbar (∑ i ∈ t, w i • (x i - xbar)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [h1]
    have hzero : ∑ i ∈ t, w i • (x i - xbar) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₁, one_smul]
      exact sub_self xbar
    rw [hzero, map_zero]
  have hconst : ∑ i ∈ t, w i * f xbar = f xbar := by
    rw [← Finset.sum_mul, hw₁, one_mul]
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  linarith

end NormedSpace

section Real

variable {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}

/-- One-dimensional first-order derivative lower bound for a uniformly convex function on
`s ⊆ ℝ`. -/
theorem UniformConvexOn.add_deriv_mul_add_le (hf : UniformConvexOn s φ f) (hφ0 : φ 0 ≤ 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) {f' : ℝ} (hf' : HasDerivWithinAt f f' s x) :
    f x + f' * (y - x) + φ |y - x| ≤ f y := by
  have h := UniformConvexOn.add_fderiv_add_le hf hφ0 hx hy hf'.hasFDerivWithinAt
  simpa [Real.norm_eq_abs, mul_comm] using h

/-- One-dimensional discrete Jensen inequality with modulus remainder for a differentiable
uniformly convex function on `s ⊆ ℝ`. -/
theorem UniformConvexOn.sum_mul_modulus_real_le {ι : Type*} (hf : UniformConvexOn s φ f)
    (hφ0 : φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f s) {t : Finset ι} {w : ι → ℝ} {x : ι → ℝ}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1) (hx : ∀ i ∈ t, x i ∈ s) :
    ∑ i ∈ t, w i * φ |x i - ∑ j ∈ t, w j * x j| ≤
      ∑ i ∈ t, w i * f (x i) - f (∑ i ∈ t, w i * x i) := by
  simpa [Real.norm_eq_abs, smul_eq_mul] using
    UniformConvexOn.sum_mul_modulus_le hf hφ0 hf_diff hw₀ hw₁ hx

private lemma adjacent_modulus_sum_le_aux {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hφ_mono : MonotoneOn φ (Ici 0)) :
    ∀ (n : ℕ) (x p : Fin n → ℝ), (∀ i, x i ∈ s) → Monotone x → (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 →
      ∑ i : Fin (n - 1),
          p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * p ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ *
            φ (x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - x ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ≤
        ∑ i, p i * f (x i) - f (∑ i, p i * x i)
  | 0, _, _, _, _, _, hp₁ => by simp at hp₁
  | 1, x, p, _, _, _, hp₁ => by
      simp only [Fin.sum_univ_one] at hp₁ ⊢
      rw [hp₁]
      simp
  | m + 2, x, p, hx_mem, hx_mono, hp₀, hp₁ => by
      set i0 : Fin (m + 2) := ⟨0, by omega⟩
      set i1 : Fin (m + 2) := ⟨1, by omega⟩
      have hx01 : x i0 ≤ x i1 := hx_mono (Fin.zero_le i1)
      have hsplit_p : ∑ i : Fin (m + 2), p i =
          p i0 + p i1 + ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
        rfl
      have hsplit_px : ∑ i : Fin (m + 2), p i * x i =
          p i0 * x i0 + p i1 * x i1 +
            ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ * x ⟨j.val + 2, by omega⟩ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
        rfl
      have hsplit_pf : ∑ i : Fin (m + 2), p i * f (x i) =
          p i0 * f (x i0) + p i1 * f (x i1) +
            ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ * f (x ⟨j.val + 2, by omega⟩) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
        rfl
      have hsplit_adj :
          ∑ i : Fin (m + 1),
              p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * p ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ *
                φ (x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                    x ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) =
            p i0 * p i1 * φ (x i1 - x i0) +
              ∑ j : Fin m,
                p ⟨j.val + 1, by omega⟩ * p ⟨j.val + 2, by omega⟩ *
                  φ (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) := by
        rw [Fin.sum_univ_succ]
        congr 1
      by_cases hs : p i0 + p i1 = 0
      · have hp0_eq : p i0 = 0 := le_antisymm (by linarith [hp₀ i1]) (hp₀ i0)
        have hp1_eq : p i1 = 0 := le_antisymm (by linarith [hp₀ i0]) (hp₀ i1)
        let x' : Fin (m + 1) → ℝ := fun k ↦ x ⟨k.val + 1, by omega⟩
        let p' : Fin (m + 1) → ℝ := fun k ↦ p ⟨k.val + 1, by omega⟩
        have hp'₁ : ∑ k, p' k = 1 := by
          rw [hsplit_p, hp0_eq, hp1_eq, zero_add, zero_add] at hp₁
          rw [Fin.sum_univ_succ]
          have hp'0 : p' 0 = 0 := hp1_eq
          rw [hp'0, zero_add]
          simpa [p'] using hp₁
        have ih := adjacent_modulus_sum_le_aux hf hφ_nonneg hφ_mono (m + 1) x' p'
          (fun k ↦ hx_mem ⟨k.val + 1, by omega⟩)
          (fun a b hab ↦ hx_mono (Fin.mk_le_mk.mpr (by omega)))
          (fun k ↦ hp₀ ⟨k.val + 1, by omega⟩) hp'₁
        have hih_pf : ∑ k : Fin (m + 1), p' k * f (x' k) =
            ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ * f (x ⟨j.val + 2, by omega⟩) := by
          rw [Fin.sum_univ_succ]
          have hp'0 : p' 0 = 0 := hp1_eq
          rw [hp'0, zero_mul, zero_add]
          rfl
        have hih_px : ∑ k : Fin (m + 1), p' k * x' k =
            ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ * x ⟨j.val + 2, by omega⟩ := by
          rw [Fin.sum_univ_succ]
          have hp'0 : p' 0 = 0 := hp1_eq
          rw [hp'0, zero_mul, zero_add]
          rfl
        rw [hih_pf, hih_px] at ih
        calc ∑ i : Fin (m + 1),
              p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * p ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ *
                φ (x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - x ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
            = p i0 * p i1 * φ (x i1 - x i0) +
                ∑ j : Fin m,
                  p ⟨j.val + 1, by omega⟩ * p ⟨j.val + 2, by omega⟩ *
                    φ (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) := hsplit_adj
          _ ≤ ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ * f (x ⟨j.val + 2, by omega⟩) -
                f (∑ j : Fin m, p ⟨j.val + 2, by omega⟩ * x ⟨j.val + 2, by omega⟩) := by
              rw [hp0_eq, zero_mul, zero_mul, zero_add]
              exact ih
          _ = ∑ i, p i * f (x i) - f (∑ i, p i * x i) := by
              rw [hsplit_pf, hsplit_px, hp0_eq, hp1_eq]
              simp
      · have hs_pos : 0 < p i0 + p i1 := lt_of_le_of_ne (add_nonneg (hp₀ i0) (hp₀ i1)) (Ne.symm hs)
        have hs_le : p i0 + p i1 ≤ 1 := by
          have hrem : 0 ≤ ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ :=
            Finset.sum_nonneg fun j _ ↦ hp₀ _
          linarith
        let a : ℝ := p i0 / (p i0 + p i1)
        let b : ℝ := p i1 / (p i0 + p i1)
        have ha : 0 ≤ a := div_nonneg (hp₀ i0) hs_pos.le
        have hb : 0 ≤ b := div_nonneg (hp₀ i1) hs_pos.le
        have hab : a + b = 1 := by
          dsimp [a, b]
          rw [← add_div, div_self hs_pos.ne']
        let xmid : ℝ := a * x i0 + b * x i1
        have hxmid_mem : xmid ∈ s := by
          simpa [xmid, smul_eq_mul] using hf.1 (hx_mem i0) (hx_mem i1) ha hb hab
        have hxmid_le_x1 : xmid ≤ x i1 := by
          calc xmid = a * x i0 + b * x i1 := rfl
            _ ≤ a * x i1 + b * x i1 := by gcongr
            _ = (a + b) * x i1 := by ring
            _ = x i1 := by rw [hab, one_mul]
        have huc := hf.2 (hx_mem i0) (hx_mem i1) ha hb hab
        have habs : ‖x i0 - x i1‖ = x i1 - x i0 := by
          rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx01)]
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, habs] at huc
        have htwo : p i0 * p i1 * φ (x i1 - x i0) ≤
            p i0 * f (x i0) + p i1 * f (x i1) - (p i0 + p i1) * f xmid := by
          have hmul := mul_le_mul_of_nonneg_left huc hs_pos.le
          have h1 : (p i0 + p i1) * (a * f (x i0) + b * f (x i1) - a * b * φ (x i1 - x i0)) =
              p i0 * f (x i0) + p i1 * f (x i1) -
                (p i0 * p i1 / (p i0 + p i1)) * φ (x i1 - x i0) := by
            dsimp [a, b]
            field_simp [hs_pos.ne']
          have hφ_ge : 0 ≤ φ (x i1 - x i0) := hφ_nonneg _ (sub_nonneg.mpr hx01)
          have hdiv : p i0 * p i1 ≤ p i0 * p i1 / (p i0 + p i1) := by
            rw [le_div_iff₀ hs_pos]
            nlinarith [mul_nonneg (hp₀ i0) (hp₀ i1), hs_le]
          have hmod_le : p i0 * p i1 * φ (x i1 - x i0) ≤
              (p i0 * p i1 / (p i0 + p i1)) * φ (x i1 - x i0) :=
            mul_le_mul_of_nonneg_right hdiv hφ_ge
          linarith
        let x' : Fin (m + 1) → ℝ := Fin.cases xmid (fun j : Fin m ↦ x ⟨j.val + 2, by omega⟩)
        let p' : Fin (m + 1) → ℝ :=
            Fin.cases (p i0 + p i1) (fun j : Fin m ↦ p ⟨j.val + 2, by omega⟩)
        have hx'_mem : ∀ k, x' k ∈ s := Fin.cases hxmid_mem (fun j ↦ hx_mem ⟨j.val + 2, by omega⟩)
        have hx'_mono : Monotone x' := by
          intro u v
          refine Fin.cases ?_ (fun u' ↦ ?_) u
          · refine Fin.cases (fun _ ↦ le_rfl) (fun v' _ ↦ ?_) v
            exact hxmid_le_x1.trans (hx_mono (Fin.mk_le_mk.mpr (by omega)))
          · refine Fin.cases (fun h ↦ False.elim (Nat.not_succ_le_zero _ h)) (fun v' h ↦ ?_) v
            have huv' : u'.val ≤ v'.val := Nat.le_of_succ_le_succ h
            exact hx_mono (Fin.mk_le_mk.mpr (show u'.val + 2 ≤ v'.val + 2 by omega))
        have hp'₀ : ∀ k, 0 ≤ p' k := Fin.cases hs_pos.le (fun j ↦ hp₀ ⟨j.val + 2, by omega⟩)
        have hp'₁ : ∑ k, p' k = 1 := by
          rw [Fin.sum_univ_succ]
          simpa [p', hsplit_p] using hp₁
        have ih := adjacent_modulus_sum_le_aux hf hφ_nonneg hφ_mono (m + 1) x' p'
          hx'_mem hx'_mono hp'₀ hp'₁
        have hpx'_eq : ∑ k, p' k * x' k = ∑ i, p i * x i := by
          rw [Fin.sum_univ_succ, hsplit_px]
          simp only [p', x', Fin.cases_zero, Fin.cases_succ]
          have hlinx : (p i0 + p i1) * xmid = p i0 * x i0 + p i1 * x i1 := by
            dsimp [xmid, a, b]
            field_simp [hs_pos.ne']
          linarith
        have hpf'_eq : ∑ k, p' k * f (x' k) =
            (p i0 + p i1) * f xmid +
              ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ * f (x ⟨j.val + 2, by omega⟩) := by
          rw [Fin.sum_univ_succ]
          simp [p', x']
        have hadj'_ge : ∑ j : Fin m,
            p ⟨j.val + 1, by omega⟩ * p ⟨j.val + 2, by omega⟩ *
              φ (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) ≤
            ∑ k : Fin m,
              p' ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ * p' ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ *
                φ (x' ⟨k.val +
                    1, Nat.add_lt_of_lt_sub k.isLt⟩ - x' ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) := by
          cases m with
          | zero => simp
          | succ m' =>
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              refine add_le_add ?_ (Finset.sum_le_sum fun r _ ↦ ?_)
              · have hp'0 : p' ⟨0, by omega⟩ = p i0 + p i1 := rfl
                have hp'1 : p' ⟨1, by omega⟩ = p ⟨2, by omega⟩ := rfl
                have hx'0 : x' ⟨0, by omega⟩ = xmid := rfl
                have hx'1 : x' ⟨1, by omega⟩ = x ⟨2, by omega⟩ := rfl
                simp only [Fin.val_zero, zero_add]
                rw [hp'0, hp'1, hx'0, hx'1]
                have hx12 : x i1 ≤ x ⟨2, by omega⟩ := hx_mono (Fin.mk_le_mk.mpr (by omega))
                have hdiff : x ⟨2, by omega⟩ - x i1 ≤ x ⟨2, by omega⟩ - xmid := by linarith
                have hmono_phi : φ (x ⟨2, by omega⟩ - x i1) ≤ φ (x ⟨2, by omega⟩ - xmid) :=
                  hφ_mono (sub_nonneg.mpr hx12) (sub_nonneg.mpr (hxmid_le_x1.trans hx12)) hdiff
                have hwt_le : p i1 ≤ p i0 + p i1 := by linarith [hp₀ i0]
                have hprod_le : p i1 * p ⟨2, by omega⟩ ≤ (p i0 + p i1) * p ⟨2, by omega⟩ :=
                  mul_le_mul_of_nonneg_right hwt_le (hp₀ _)
                have hφ_ge0 : 0 ≤ φ (x ⟨2, by omega⟩ - x i1) :=
                  hφ_nonneg _ (sub_nonneg.mpr hx12)
                exact (mul_le_mul_of_nonneg_right hprod_le hφ_ge0).trans
                  (mul_le_mul_of_nonneg_left hmono_phi (mul_nonneg hs_pos.le (hp₀ _)))
              · have hp_l : p' ⟨r.succ.val, Nat.lt_of_lt_pred r.succ.isLt⟩ =
                  p ⟨r.val + 2, by omega⟩ := rfl
                have hp_r : p' ⟨r.succ.val + 1, Nat.add_lt_of_lt_sub r.succ.isLt⟩ =
                    p ⟨r.val + 3, by omega⟩ := rfl
                have hx_l : x' ⟨r.succ.val, Nat.lt_of_lt_pred r.succ.isLt⟩ =
                    x ⟨r.val + 2, by omega⟩ := rfl
                have hx_r : x' ⟨r.succ.val + 1, Nat.add_lt_of_lt_sub r.succ.isLt⟩ =
                    x ⟨r.val + 3, by omega⟩ := rfl
                rw [hp_l, hp_r, hx_l, hx_r]
                rfl
        have ih' : ∑ k : Fin m,
              p' ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ * p' ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ *
                φ (x' ⟨k.val +
                    1, Nat.add_lt_of_lt_sub k.isLt⟩ - x' ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩) ≤
            (p i0 + p i1) * f xmid +
              ∑ j : Fin m, p ⟨j.val + 2, by omega⟩ * f (x ⟨j.val + 2, by omega⟩) -
                f (∑ i, p i * x i) := by
          rw [hpf'_eq, hpx'_eq] at ih
          exact ih
        calc ∑ i : Fin (m + 1),
              p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * p ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ *
                φ (x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - x ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
            = p i0 * p i1 * φ (x i1 - x i0) +
                ∑ j : Fin m,
                  p ⟨j.val + 1, by omega⟩ * p ⟨j.val + 2, by omega⟩ *
                    φ (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) := hsplit_adj
          _ ≤ ∑ i, p i * f (x i) - f (∑ i, p i * x i) := by
              rw [hsplit_pf]
              linarith

/-- Sayyari's adjacent-difference Jensen inequality for a uniformly convex function `f` with
nonnegative monotone modulus `φ` on an ordered tuple `x : Fin n → ℝ`. -/
theorem UniformConvexOn.adjacent_modulus_sum_le {n : ℕ} (hf : UniformConvexOn s φ f)
    (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r) (hφ_mono : MonotoneOn φ (Ici 0))
    {x p : Fin n → ℝ} (hx_mem : ∀ i, x i ∈ s) (hx_mono : Monotone x)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    ∑ i : Fin (n - 1),
        p ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * p ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ *
          φ (x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ - x ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ≤
      ∑ i, p i * f (x i) - f (∑ i, p i * x i) :=
  adjacent_modulus_sum_le_aux hf hφ_nonneg hφ_mono n x p hx_mem hx_mono hp₀ hp₁

/-- Sayyari's adjacent-difference Jensen inequality for an arbitrary tuple `x : Fin n → ℝ`
sorted by a permutation `π : Equiv.Perm (Fin n)`. -/
theorem UniformConvexOn.adjacent_modulus_sum_le_of_perm {n : ℕ} (hf : UniformConvexOn s φ f)
    (hφ_nonneg : ∀ r, 0 ≤ r → 0 ≤ φ r) (hφ_mono : MonotoneOn φ (Ici 0))
    {x p : Fin n → ℝ} (π : Equiv.Perm (Fin n))
    (hx_mem : ∀ i, x i ∈ s) (hx_mono : Monotone (x ∘ π))
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    ∑ i : Fin (n - 1),
        p (π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) * p (π ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) *
          φ (x (π ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
            x (π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)) ≤
      ∑ i, p i * f (x i) - f (∑ i, p i * x i) := by
  have h := UniformConvexOn.adjacent_modulus_sum_le hf hφ_nonneg hφ_mono
    (fun i ↦ hx_mem (π i)) hx_mono (fun i ↦ hp₀ (π i)) ((Equiv.sum_comp π p).trans hp₁)
  have hpf : ∑ i, p (π i) * f (x (π i)) = ∑ i, p i * f (x i) :=
    Equiv.sum_comp π (fun i ↦ p i * f (x i))
  have hpx : ∑ i, p (π i) * x (π i) = ∑ i, p i * x i :=
    Equiv.sum_comp π (fun i ↦ p i * x i)
  rwa [hpf, hpx] at h

end Real

end Convex
