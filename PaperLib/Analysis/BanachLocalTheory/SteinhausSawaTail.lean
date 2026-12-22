/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.BanachLocalTheory.SteinhausMoment
import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Alternating Taylor Bounds, Sonine Monotonicity, and Kluyver's $n = 2$ Bessel Integral

This module establishes canonical textbook estimates for $e^{-t}$ and Bessel functions of the first
kind $J_0, J_1$:
- Partial-sum bounds for alternating series (`alternating_tendsto_partial_bounds`,
  `alternating_hasSum_partial_bounds`).
- Alternating Taylor bounds for $e^{-t}$ on $[0, \infty)$ (`taylorExpNeg`, `taylorExpNeg_bounds`).
- Arbitrary-order alternating polynomial Taylor bounds for $J_0(u)$ on $[0, 2(m + 1)]$
  (`besselJ_zero_partial_bounds`, `besselJ_zero_poly_bounds`).
- Sonine monotonicity of $J_0^2 + J_1^2$ on $[0, \infty)$
  (`besselJ_zero_sq_add_one_sq_antitone`).
- Kluyver's exact $n = 2$ integral $\int_0^\infty (1 - J_0(t)^2) t^{-2}\,dt = 4 / \pi$
  (`kluyver_equal_two_eq`) and tail integrability of $J_0(u)^2 u^{-2}$, $|J_0(u)|^p u^{-2}$, and
  $e^{-p u^2 / 4} u^{-2}$ on $(R, \infty)$ for $R > 0$
  (`integrableOn_besselJ_zero_sq_div_sq`, `integrableOn_abs_besselJ_zero_rpow_div_sq`,
  `integrableOn_exp_neg_div_sq`).

## References

- J. Sawa, *The best constant in the Khintchine inequality for complex Steinhaus variables, the case
  $p = 1$*, Studia Mathematica 81 (1985), 107–126.
- H. König, *On the best constants in the Khintchine inequality for Steinhaus variables*, Israel J.
  Math. 203 (2014), 23–57.
- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I, Springer
  (2016).
* Nicolás Caro-Montoya, Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, *The sharp constants in
  the real anisotropic Littlewood's $\boldsymbol{4 / 3}$ inequality and applications*,
  arXiv:2407.06804 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.Analysis.BanachLocalTheory

/-! ### 1. Alternating Series and Exponential Taylor Bounds -/

/-- Partial sum of order `m` for `exp (-t)`. -/
@[expose] def taylorExpNeg (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ)

/-- Base case `taylorExpNeg 0 t = 1`. -/
@[simp]
theorem taylorExpNeg_zero (t : ℝ) : taylorExpNeg 0 t = 1 := by
  simp [taylorExpNeg]

/-- Step recurrence `taylorExpNeg (m + 1) t = taylorExpNeg m t + (-t)^(m+1) / (m+1)!`. -/
theorem taylorExpNeg_succ (m : ℕ) (t : ℝ) :
    taylorExpNeg (m + 1) t = taylorExpNeg m t + (-t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  simp [taylorExpNeg, Finset.sum_range_succ]

private lemma hasDerivAt_taylorExpNeg (m : ℕ) (t : ℝ) :
    HasDerivAt (taylorExpNeg (m + 1)) (-taylorExpNeg m t) t := by
  have hsum : HasDerivAt (fun x : ℝ ↦
      ∑ k ∈ Finset.range (m + 1), (-x) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (-taylorExpNeg m t) t := by
    rw [taylorExpNeg, ← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-t) ^ k * (-1 : ℝ)) t :=
      (hasDerivAt_id t).neg.pow (k + 1)
    refine (hd.div_const (((k + 1).factorial : ℕ) : ℝ)).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)]
  have hconst := hsum.add (hasDerivAt_const t (1 : ℝ))
  have heq : taylorExpNeg (m + 1) = (fun x : ℝ ↦
      ∑ k ∈ Finset.range (m + 1), (-x) ^ (k + 1) / ((k + 1).factorial : ℝ)) + fun _ ↦ 1 :=
    funext fun x ↦ by simp [taylorExpNeg, Finset.sum_range_succ']
  rw [heq]
  simpa using hconst

/-- Alternating Taylor bounds for `Real.exp (-t)` on `[0, ∞)`. -/
theorem taylorExpNeg_bounds :
    ∀ (m : ℕ) {t : ℝ}, 0 ≤ t →
      taylorExpNeg (2 * m + 1) t ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ taylorExpNeg (2 * m) t
  | 0, t, ht => by
    have h0 : Real.exp (-t) ≤ taylorExpNeg 0 t := by
      simpa [taylorExpNeg] using Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
    have h1 : taylorExpNeg 1 t ≤ Real.exp (-t) := by
      have hlin : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      simpa [taylorExpNeg, Finset.sum_range_succ, sub_eq_add_neg] using hlin
    exact ⟨h1, h0⟩
  | m + 1, t, ht => by
    have ih := fun {x : ℝ} (hx : 0 ≤ x) ↦ taylorExpNeg_bounds m hx
    have h_even_nonneg : ∀ {x : ℝ}, 0 ≤ x →
        Real.exp (-x) ≤ taylorExpNeg (2 * (m + 1)) x := fun {x} hx ↦ by
      let f : ℝ → ℝ := fun y ↦ taylorExpNeg (2 * m + 2) y - Real.exp (-y)
      have hf_deriv : ∀ y ∈ interior (Ici (0 : ℝ)),
          HasDerivWithinAt f (Real.exp (-y) - taylorExpNeg (2 * m + 1) y)
            (interior (Ici (0 : ℝ))) y := fun y _ ↦
        (((hasDerivAt_taylorExpNeg (2 * m + 1) y).sub ((hasDerivAt_neg y).exp)).congr_deriv
          (by ring)).hasDerivWithinAt
      have hf_mono : MonotoneOn f (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun y _ ↦ (hasDerivAt_taylorExpNeg (2 * m + 1) y).continuousAt.continuousWithinAt.sub
            ((hasDerivAt_neg y).exp.continuousAt.continuousWithinAt))
          hf_deriv fun y hy ↦ sub_nonneg.2 (ih (interior_subset hy)).1
      have hf0 : f 0 = 0 := by simp [f, taylorExpNeg, Finset.sum_range_succ']
      have hle : f 0 ≤ f x := hf_mono (by simp) hx hx
      simpa [f, hf0, sub_nonneg, show 2 * (m + 1) = 2 * m + 2 by ring] using hle
    have h_odd_le : taylorExpNeg (2 * (m + 1) + 1) t ≤ Real.exp (-t) := by
      let g : ℝ → ℝ := fun y ↦ Real.exp (-y) - taylorExpNeg (2 * m + 3) y
      have hg_deriv : ∀ y ∈ interior (Ici (0 : ℝ)),
          HasDerivWithinAt g (taylorExpNeg (2 * m + 2) y - Real.exp (-y))
            (interior (Ici (0 : ℝ))) y := fun y _ ↦
        ((((hasDerivAt_neg y).exp).sub (hasDerivAt_taylorExpNeg (2 * m + 2) y)).congr_deriv
          (by ring)).hasDerivWithinAt
      have hg_mono : MonotoneOn g (Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun y _ ↦ ((hasDerivAt_neg y).exp.continuousAt.continuousWithinAt).sub
            (hasDerivAt_taylorExpNeg (2 * m + 2) y).continuousAt.continuousWithinAt)
          hg_deriv fun y hy ↦ sub_nonneg.2 (by
            simpa [show 2 * (m + 1) = 2 * m + 2 by ring] using h_even_nonneg (interior_subset hy))
      have hg0 : g 0 = 0 := by simp [g, taylorExpNeg, Finset.sum_range_succ']
      have hle : g 0 ≤ g t := hg_mono (by simp) ht ht
      simpa [g, hg0, sub_nonneg, show 2 * (m + 1) + 1 = 2 * m + 3 by ring] using hle
    exact ⟨h_odd_le, h_even_nonneg ht⟩

/-- Partial-sum bounds for a convergent alternating series
`Tendsto (fun n ↦ ∑ r ∈ Finset.range n, (-1)^r * c r) atTop (𝓝 S)` with
`c (r + 1) ≤ c r`: even partial sums lie below `S` and odd partial sums lie above `S`. -/
theorem alternating_tendsto_partial_bounds {c : ℕ → ℝ} {S : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * c r) atTop (𝓝 S))
    (hc_anti : ∀ r, c (r + 1) ≤ c r) (k : ℕ) :
    (∑ r ∈ Finset.range (2 * k), (-1 : ℝ) ^ r * c r ≤ S) ∧
    (S ≤ ∑ r ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ r * c r) := by
  have heven_mono : Monotone fun n : ℕ ↦ ∑ r ∈ Finset.range (2 * n), (-1 : ℝ) ^ r * c r :=
    monotone_nat_of_le_succ fun n ↦ by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, mul_neg, mul_one]
      linarith [hc_anti (2 * n)]
  have hodd_anti : Antitone fun n : ℕ ↦ ∑ r ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ r * c r :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, mul_neg, mul_one]
      linarith [hc_anti (2 * n + 1)]
  have heven_tend : Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (2 * n), (-1 : ℝ) ^ r * c r)
      atTop (𝓝 S) :=
    hlim.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)
  have hodd_tend : Tendsto (fun n : ℕ ↦ ∑ r ∈ Finset.range (2 * n + 1), (-1 : ℝ) ^ r * c r)
      atTop (𝓝 S) :=
    hlim.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)
  exact ⟨heven_mono.ge_of_tendsto heven_tend k, hodd_anti.le_of_tendsto hodd_tend k⟩

/-- Partial-sum bounds for an unconditionally convergent alternating series
`HasSum (fun r ↦ (-1)^r * c r) S` with `c (r + 1) ≤ c r`: even partial sums lie below `S`
and odd partial sums lie above `S`. -/
theorem alternating_hasSum_partial_bounds {c : ℕ → ℝ} {S : ℝ}
    (hs : HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r * c r) S)
    (hc_anti : ∀ r, c (r + 1) ≤ c r) (k : ℕ) :
    (∑ r ∈ Finset.range (2 * k), (-1 : ℝ) ^ r * c r ≤ S) ∧
    (S ≤ ∑ r ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ r * c r) :=
  alternating_tendsto_partial_bounds hs.tendsto_sum_nat hc_anti k

/-! ### 2. Alternating Bessel Taylor Bounds and Sonine Monotonicity -/

/-- General alternating Taylor partial-sum bounds for `Real.besselJ 0 u` on `[0, 2 * (m + 1)]`
for any truncation index `k` with `m ≤ 2 * k`. -/
theorem besselJ_zero_partial_bounds {m k : ℕ} (hmk : m ≤ 2 * k) {u : ℝ}
    (hu0 : 0 ≤ u) (hum : u ≤ 2 * (m + 1)) :
    (∑ r ∈ Finset.range (2 * k),
      (-1 : ℝ) ^ r * ((u ^ 2 / 4) ^ r / (r.factorial : ℝ) ^ 2)) ≤ Real.besselJ 0 u ∧
    Real.besselJ 0 u ≤
      ∑ r ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ r * ((u ^ 2 / 4) ^ r / (r.factorial : ℝ) ^ 2) := by
  let a : ℕ → ℝ := fun r ↦ (u ^ 2 / 4) ^ r / (r.factorial : ℝ) ^ 2
  have ha_sum : HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r * a r) (Real.besselJ 0 u) := by
    have h := Real.hasSum_besselJ_natCast 0 u
    rw [Nat.cast_zero] at h
    refine h.congr_fun fun r ↦ ?_
    simp only [a, add_zero]
    have hu_sq : (u / 2) ^ (2 * r) = (u ^ 2 / 4) ^ r := by rw [pow_mul]; congr 1; ring
    rw [hu_sq, ← sq, mul_div_assoc']
  have htail : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a (j + 2 * k))
      (Real.besselJ 0 u - ∑ r ∈ Finset.range (2 * k), (-1 : ℝ) ^ r * a r) := by
    have hs := (hasSum_nat_add_iff' (2 * k)).2 ha_sum
    refine hs.congr_fun fun j ↦ ?_
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have ha_anti_ge : ∀ r : ℕ, m ≤ r → a (r + 1) ≤ a r := fun r hr ↦ by
    dsimp [a]
    rw [pow_succ, Nat.factorial_succ r, Nat.cast_mul, mul_pow]
    have hratio : u ^ 2 / 4 ≤ ((r + 1 : ℕ) : ℝ) ^ 2 := by
      have hm1 : ((m : ℝ) + 1) ≤ ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ r + 1)
      nlinarith
    have hden : 0 < ((r + 1 : ℕ) : ℝ) ^ 2 * (r.factorial : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    have hprod : 0 ≤ (u ^ 2 / 4) ^ r * (r.factorial : ℝ) ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hratio hprod]
  have ha_anti : ∀ j : ℕ, a (j + 1 + 2 * k) ≤ a (j + 2 * k) := fun j ↦ by
    rw [show j + 1 + 2 * k = (j + 2 * k) + 1 by omega]
    exact ha_anti_ge (j + 2 * k) (by omega)
  have hb := alternating_hasSum_partial_bounds htail ha_anti 0
  have hlo : ∑ r ∈ Finset.range (2 * k), (-1 : ℝ) ^ r * a r ≤ Real.besselJ 0 u := by
    have h0 := hb.1
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty] at h0
    linarith
  have hhi : Real.besselJ 0 u ≤ ∑ r ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ r * a r := by
    have h1 := hb.2
    simp only [mul_zero, zero_add, Finset.sum_range_one, pow_zero, one_mul] at h1
    rw [Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [heven, one_mul]
    linarith
  exact ⟨hlo, hhi⟩

/-- Alternating Taylor polynomial bounds of order `m` for `Real.besselJ 0 u` on `[0, 2 * (m + 1)]`.
-/
theorem besselJ_zero_poly_bounds (m : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hum : u ≤ 2 * (m + 1)) :
    (∑ r ∈ Finset.range (2 * m + 2),
      (-1 : ℝ) ^ r * ((u ^ 2 / 4) ^ r / (r.factorial : ℝ) ^ 2)) ≤ Real.besselJ 0 u ∧
    Real.besselJ 0 u ≤
      ∑ r ∈ Finset.range (2 * m + 3),
        (-1 : ℝ) ^ r * ((u ^ 2 / 4) ^ r / (r.factorial : ℝ) ^ 2) :=
  besselJ_zero_partial_bounds (k := m + 1) (by omega) hu0 hum

/-- **Sonine monotonicity**: `u ↦ Real.besselJ 0 u ^ 2 + Real.besselJ 1 u ^ 2` is antitone
on `[0, ∞)`. -/
theorem besselJ_zero_sq_add_one_sq_antitone :
    AntitoneOn (fun u : ℝ ↦ Real.besselJ 0 u ^ 2 + Real.besselJ 1 u ^ 2) (Set.Ici (0 : ℝ)) := by
  let E : ℝ → ℝ := fun u ↦ Real.besselJ 0 u ^ 2 + Real.besselJ 1 u ^ 2
  have hdJ1 : ∀ {x : ℝ}, 0 < x →
      HasDerivAt (Real.besselJ 1) (Real.besselJ 0 x - Real.besselJ 1 x / x) x := fun {x} hx ↦ by
    have hprod := Real.hasDerivAt_mul_besselJ_one x
    have hdiv := hprod.mul ((hasDerivAt_id x).inv hx.ne')
    have hcongr : Real.besselJ 1 =ᶠ[𝓝 x] fun y ↦ (y * Real.besselJ 1 y) * y⁻¹ := by
      filter_upwards [eventually_ne_nhds hx.ne'] with y hy
      rw [mul_comm y, mul_assoc, mul_inv_cancel₀ hy, mul_one]
    refine (hdiv.congr_of_eventuallyEq hcongr).congr_deriv ?_
    simp only [Pi.inv_apply, id_eq]
    field_simp [hx.ne']; ring
  have hdE : ∀ {x : ℝ}, 0 < x →
      HasDerivAt E (-2 * Real.besselJ 1 x ^ 2 / x) x := fun {x} hx ↦ by
    have h0 := (Real.hasDerivAt_besselJ_zero x).pow 2
    have h1 := (hdJ1 hx).pow 2
    refine (h0.add h1).congr_deriv ?_
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) ?_
    (fun x hx ↦ (hdE (by rwa [interior_Ici] at hx)).hasDerivWithinAt)
    (fun x hx ↦ ?_)
  · have hc1 : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_natCast 1
    exact ((Real.continuous_besselJ_zero.pow 2).add (hc1.pow 2)).continuousOn
  · rw [interior_Ici] at hx
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.besselJ 1 x)]) hx.le

/-! ### 3. Kluyver's Exact `n = 2` Integral and Bessel Tail Integrability -/

/-- **Kluyver's exact `n = 2` Bessel integral**:
`∫ t in Ioi 0, (1 - Real.besselJ 0 t ^ 2) / t ^ 2 = 4 / Real.pi`. -/
theorem kluyver_equal_two_eq :
    ∫ t in Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ 2) / t ^ 2 = 4 / Real.pi := by
  have hkluy := BanachLocalTheory.kluyver_steinhausMoment_one (fun _ : Fin 2 ↦ (1 : ℂ))
  have hprod : (fun t : ℝ ↦ (1 - ∏ _ : Fin 2, Real.besselJ 0 (‖(1 : ℂ)‖ * t)) / t ^ 2) =
      fun t : ℝ ↦ (1 - Real.besselJ 0 t ^ 2) / t ^ 2 := by
    ext t; simp [sq]
  rw [hprod] at hkluy
  rw [← hkluy, BanachLocalTheory.steinhausMoment_one_eq_integral]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ Circle) 0
  have hmp_e := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin 2 ↦ TauCeti.haarProb Circle) 0
  have hcongr1 : ∫ z : Fin 2 → Circle, ‖∑ i : Fin 2, (z i : ℂ) • (1 : ℂ)‖
      ∂Measure.pi (fun _ : Fin 2 ↦ TauCeti.haarProb Circle) =
      ∫ q : Circle × (Fin 1 → Circle), ‖(q.1 : ℂ) + (q.2 0 : ℂ)‖
        ∂((TauCeti.haarProb Circle).prod (Measure.pi fun _ : Fin 1 ↦ TauCeti.haarProb Circle)) := by
    have hsum (z : Fin 2 → Circle) :
        ‖∑ i : Fin 2, (z i : ℂ) • (1 : ℂ)‖ = ‖(e z).1 + ((e z).2 0 : ℂ)‖ := by
      simp [e, Fin.sum_univ_two, Fin.tail]
    rw [integral_congr_ae (Eventually.of_forall fun z ↦ hsum z),
      hmp_e.integral_comp' (g := fun q : Circle × (Fin 1 → Circle) ↦ ‖(q.1 : ℂ) + (q.2 0 : ℂ)‖)]
  rw [hcongr1]
  have hint_prod : Integrable (fun q : Circle × (Fin 1 → Circle) ↦ ‖(q.1 : ℂ) + (q.2 0 : ℂ)‖)
      ((TauCeti.haarProb Circle).prod (Measure.pi fun _ : Fin 1 ↦ TauCeti.haarProb Circle)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm _ hint_prod]
  have hinner (z' : Fin 1 → Circle) :
      ∫ ζ : Circle, ‖(ζ : ℂ) + (z' 0 : ℂ)‖ ∂TauCeti.haarProb Circle = 4 / Real.pi := by
    have hmp := MeasureTheory.measurePreserving_mul_left (TauCeti.haarProb Circle) (z' 0)
    have hrot : ∫ ζ : Circle, ‖(ζ : ℂ) + (z' 0 : ℂ)‖ ∂TauCeti.haarProb Circle =
        ∫ ζ : Circle, ‖(ζ : ℂ) + 1‖ ∂TauCeti.haarProb Circle := by
      rw [← hmp.integral_comp (Homeomorph.mulLeft (z' 0)).measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
      dsimp only [Homeomorph.coe_mulLeft]
      rw [Circle.coe_mul, show (z' 0 : ℂ) * (ζ : ℂ) + (z' 0 : ℂ) =
        (z' 0 : ℂ) * ((ζ : ℂ) + 1) by ring, norm_mul, Circle.norm_coe, one_mul]
    rw [hrot, Circle.integral_haarProb_eq_neg_pi_pi]
    have hnorm_cos (θ : ℝ) (hθ : θ ∈ Set.uIcc (-Real.pi) Real.pi) :
        ‖(Circle.exp θ : ℂ) + 1‖ = 2 * Real.cos (θ / 2) := by
      have hθ' : -Real.pi ≤ θ ∧ θ ≤ Real.pi := by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact hθ
      have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hsq : ‖(Circle.exp θ : ℂ) + 1‖ ^ 2 = (2 * Real.cos (θ / 2)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Circle.coe_exp, Complex.add_re,
          Complex.add_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        simp only [Complex.one_re, Complex.one_im, add_zero]
        have hhalf : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
          have := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        nlinarith [Real.sin_sq_add_cos_sq θ, hhalf]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    rw [intervalIntegral.integral_congr hnorm_cos, intervalIntegral.integral_const_mul,
      show (∫ θ in -Real.pi..Real.pi, Real.cos (θ / 2)) = 4 from by
        have hcomp := intervalIntegral.integral_comp_div (fun x ↦ Real.cos x)
          (a := -Real.pi) (b := Real.pi) two_ne_zero
        rw [integral_cos] at hcomp
        simp only [neg_div, Real.sin_neg, Real.sin_pi_div_two] at hcomp
        rw [smul_eq_mul] at hcomp
        linarith]
    rw [smul_eq_mul]
    field_simp [Real.pi_pos.ne']
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

private lemma integrableOn_one_div_sq_Ioi {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / u ^ 2) (Ioi R) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR).congr_fun
    (fun u hu ↦ by
      dsimp only
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hR.trans hu).le,
        Real.rpow_natCast, one_div]) measurableSet_Ioi

/-- Integrability of `J_0(u)^2 / u^2` on `(R, ∞)` for `0 < R`. -/
theorem integrableOn_besselJ_zero_sq_div_sq {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun u : ℝ ↦ Real.besselJ 0 u ^ 2 / u ^ 2) (Ioi R) := by
  refine (integrableOn_one_div_sq_Ioi hR).mono'
    ((Real.continuous_besselJ_zero.pow 2).measurable.div
      (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (Real.besselJ 0 u)),
    abs_of_nonneg (sq_nonneg u)]
  have hJ1 : Real.besselJ 0 u ^ 2 ≤ 1 := by
    have hb := Real.abs_besselJ_zero_le_one u
    nlinarith [abs_nonneg (Real.besselJ 0 u), sq_abs (Real.besselJ 0 u)]
  exact div_le_div_of_nonneg_right hJ1 (sq_nonneg u)

/-- Integrability of `|J_0(u)|^p / u^2` on `(R, ∞)` for `0 < R` and `0 ≤ p`. -/
theorem integrableOn_abs_besselJ_zero_rpow_div_sq {R : ℝ} (p : ℝ) (hR : 0 < R) (hp : 0 ≤ p) :
    IntegrableOn (fun u : ℝ ↦ |Real.besselJ 0 u| ^ p / u ^ 2) (Ioi R) := by
  refine (integrableOn_one_div_sq_Ioi hR).mono'
    ((((Real.continuous_besselJ_zero.abs).measurable.pow_const p).div
      (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_of_nonneg (sq_nonneg u)]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_one (abs_nonneg _) (Real.abs_besselJ_zero_le_one u) hp) (sq_nonneg u)

/-- Integrability of `exp (-p u^2 / 4) / u^2` on `(R, ∞)` for `0 < R` and `0 ≤ p`. -/
theorem integrableOn_exp_neg_div_sq {R : ℝ} (p : ℝ) (hR : 0 < R) (hp : 0 ≤ p) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-p * u ^ 2 / 4) / u ^ 2) (Ioi R) := by
  refine (integrableOn_one_div_sq_Ioi hR).mono'
    (((Real.continuous_exp.comp (by fun_prop)).measurable.div
      (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg u)]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) zero_le_four)) (sq_nonneg u)

end PaperLib.Analysis.BanachLocalTheory

end
