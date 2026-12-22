/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic and Rational-Bernstein Calculus for Binary-Product and Binary-OR Entropy Bounds

This module establishes, under standard Lean axioms, the one-dimensional real-analytic estimates,
rational-Bernstein polynomial certificates, and log-exponential concavity inequalities underlying
Sawin's monotonicity theorem and Boppana's sharp golden-ratio product inequality for the binary
Shannon entropy function $\mathrm{binEntropy}(p) = -p \log p - (1 - p) \log(1 - p)$.

Specifically, for $\varphi = \frac{1 + \sqrt{5}}{2}$ and $\varphi^{-1} = \frac{\sqrt{5} - 1}{2}$,
we prove rational and Pad\'e bounds on $\log$ enclosing
$\log \varphi \in [\frac{12}{25}, \frac{49}{100}]$,
sign certificates for the derivative numerator on $(0, \varphi^{-1}]$ and $[\varphi^{-1}, 1)$,
piecewise monotonicity and the global minimum $\varphi$ of
$u \mapsto \frac{\mathrm{binEntropy}(u^2)}{u\,\mathrm{binEntropy}(u)}$ on $(0, 1)$, and Boppana's
two-variable inequalities on $[0, 1]^2$.

## Main declarations

- `InformationTheory.log_ge_two_mul_sub_div_add`, `InformationTheory.log_le_sq_sub_div_two`,
  `InformationTheory.log_one_add_ge_pade`, `InformationTheory.log_one_add_le_pade`,
  `InformationTheory.neg_log_one_sub_ge_pade`, `InformationTheory.log_goldenRatio_bounds`:
  rational and Pad\'e bounds for $\log$ and numerical enclosure of $\log \frac{1 + \sqrt{5}}{2}$.
- `InformationTheory.sawin_deriv_num_nonneg`, `InformationTheory.sawin_deriv_num_nonpos`:
  nonnegativity on $[\frac{\sqrt{5} - 1}{2}, 1)$ and nonpositivity on $(0, \frac{\sqrt{5} - 1}{2}]$
  of $2 u X (Z - (1 - u) Y) + (1 - u)^2 Y (Z - Y)$.
- `InformationTheory.binEntropy_sq_div_mul_binEntropy_monoOn`,
  `InformationTheory.binEntropy_sq_div_mul_binEntropy_antiOn`,
  `InformationTheory.binEntropy_sq_ge_goldenRatio_mul_binEntropy`: piecewise monotonicity of
  $u \mapsto \frac{\mathrm{binEntropy}(u^2)}{u\,\mathrm{binEntropy}(u)}$ and global bound
  $\frac{1 + \sqrt{5}}{2} u\,\mathrm{binEntropy}(u) \le \mathrm{binEntropy}(u^2)$ on $[0, 1]$.
- `InformationTheory.mul_binEntropy_add_mul_binEntropy_le`,
  `InformationTheory.boppana_binEntropy_mul_ge`: Boppana's geometric-mean concavity bound and sharp
  golden-ratio product inequality on $[0, 1]^2$.

## References

* Joshua Brakensiek, Venkatesan Guruswami, *Redundancy Is All You Need (for CSP
  Sparsification)*, arXiv:2411.03451 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Set

namespace InformationTheory

/-! ### Elementary logarithmic bounds -/

private lemma nonneg_of_ici_hasDerivAt {a : ℝ} {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x ∈ Ioi a, 0 ≤ f' x)
    (ha : f a = 0) {x : ℝ} (hx : a ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a) hcont ?_ ?_
    · intro y hy
      rw [interior_Ici] at hy
      exact (hderiv y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hderiv y hy).deriv]
      exact hnonneg y hy
  simpa [ha] using hmono (le_rfl : a ∈ Ici a) hx hx

/-- For $w \ge 1$, $\frac{2(w - 1)}{w + 1} \le \log w$. -/
theorem log_ge_two_mul_sub_div_add {w : ℝ} (hw : 1 ≤ w) :
    2 * (w - 1) / (w + 1) ≤ Real.log w := by
  rw [← sub_nonneg]
  refine nonneg_of_ici_hasDerivAt
    (f := fun x : ℝ ↦ Real.log x - 2 * (x - 1) / (x + 1))
    (f' := fun x : ℝ ↦ (x - 1) ^ 2 / (x * (x + 1) ^ 2)) ?_ ?_ ?_ (by norm_num) hw
  · refine ContinuousOn.sub (Real.continuousOn_log.mono fun x hx ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one hx)) ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      ne_of_gt (by linarith [mem_Ici.mp hx])
  · intro x hx
    rw [mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x + 1 ≠ 0 := by linarith
    have h1 := Real.hasDerivAt_log hx0
    have h2 := (((hasDerivAt_id' x).sub_const 1).const_mul 2).div
      ((hasDerivAt_id' x).add_const 1) hx1
    exact (h1.sub h2).congr_deriv (by field_simp; ring)
  · intro x hx
    rw [mem_Ioi] at hx
    positivity

/-- For $w \ge 1$, $\log w \le \frac{w^2 - 1}{2w}$. -/
theorem log_le_sq_sub_div_two {w : ℝ} (hw : 1 ≤ w) :
    Real.log w ≤ (w ^ 2 - 1) / (2 * w) := by
  rw [← sub_nonneg]
  refine nonneg_of_ici_hasDerivAt
    (f := fun x : ℝ ↦ (x ^ 2 - 1) / (2 * x) - Real.log x)
    (f' := fun x : ℝ ↦ (x - 1) ^ 2 / (2 * x ^ 2)) ?_ ?_ ?_ (by norm_num) hw
  · refine ContinuousOn.sub ?_ (Real.continuousOn_log.mono fun x hx ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
      ne_of_gt (by linarith [mem_Ici.mp hx])
  · intro x hx
    rw [mem_Ioi] at hx
    have hx0 : x ≠ 0 := by linarith
    have h1 := ((hasDerivAt_pow 2 x).sub_const 1).div
      ((hasDerivAt_id' x).const_mul 2) (by linarith)
    exact (h1.sub (Real.hasDerivAt_log hx0)).congr_deriv (by field_simp; ring)
  · intro x hx
    rw [mem_Ioi] at hx
    positivity

private lemma log_le_two_mul_sub_div_add_of_le_one {w : ℝ} (hw₀ : 0 < w) (hw₁ : w ≤ 1) :
    Real.log w ≤ 2 * (w - 1) / (w + 1) := by
  have h := log_ge_two_mul_sub_div_add ((one_le_inv₀ hw₀).mpr hw₁)
  rw [Real.log_inv] at h
  have hrat : 2 * (w⁻¹ - 1) / (w⁻¹ + 1) = -(2 * (w - 1) / (w + 1)) := by
    have hw_ne : w ≠ 0 := hw₀.ne'
    have hw1_ne : w + 1 ≠ 0 := by linarith
    field_simp
    ring
  linarith

private lemma sq_sub_div_two_le_log_of_le_one {w : ℝ} (hw₀ : 0 < w) (hw₁ : w ≤ 1) :
    (w ^ 2 - 1) / (2 * w) ≤ Real.log w := by
  have h := log_le_sq_sub_div_two ((one_le_inv₀ hw₀).mpr hw₁)
  rw [Real.log_inv] at h
  have hrat : ((w⁻¹) ^ 2 - 1) / (2 * w⁻¹) = -((w ^ 2 - 1) / (2 * w)) := by
    have hw_ne : w ≠ 0 := hw₀.ne'
    field_simp
    ring
  linarith

/-- Pad\'e lower bound for $\log(1 + s)$: for $s \ge 0$,
$\frac{3s(2 + s)}{6 + 6s + s^2} \le \log(1 + s)$. -/
theorem log_one_add_ge_pade {s : ℝ} (hs : 0 ≤ s) :
    3 * s * (2 + s) / (6 + 6 * s + s ^ 2) ≤ Real.log (1 + s) := by
  rw [← sub_nonneg]
  refine nonneg_of_ici_hasDerivAt
    (f := fun x : ℝ ↦ Real.log (1 + x) - 3 * x * (2 + x) / (6 + 6 * x + x ^ 2))
    (f' := fun x : ℝ ↦ x ^ 4 / ((1 + x) * (6 + 6 * x + x ^ 2) ^ 2)) ?_ ?_ ?_ (by norm_num) hs
  · refine ContinuousOn.sub
      (Real.continuousOn_log.comp (by fun_prop) fun x hx ↦ ne_of_gt (by linarith [mem_Ici.mp hx]))
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
        ne_of_gt (by nlinarith [mem_Ici.mp hx]))
  · intro x hx
    rw [mem_Ioi] at hx
    have hx1 : 1 + x ≠ 0 := by linarith
    have hden : 6 + 6 * x + x ^ 2 ≠ 0 := by positivity
    have h1 := ((hasDerivAt_id' x).const_add 1).log hx1
    have hnum : HasDerivAt (fun y : ℝ ↦ 3 * y * (2 + y)) (6 + 6 * x) x :=
      (((hasDerivAt_id' x).const_mul 3).fun_mul
        ((hasDerivAt_id' x).const_add 2)).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun y : ℝ ↦ 6 + 6 * y + y ^ 2) (6 + 2 * x) x :=
      ((((hasDerivAt_id' x).const_mul 6).const_add 6).fun_add
        (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    exact (h1.sub (hnum.div hden_d hden)).congr_deriv (by field_simp; ring)
  · intro x hx
    rw [mem_Ioi] at hx
    positivity

/-- Pad\'e upper bound for $\log(1 + s)$: for $s \ge 0$,
$\log(1 + s) \le \frac{s(6 + s)}{6 + 4s}$. -/
theorem log_one_add_le_pade {s : ℝ} (hs : 0 ≤ s) :
    Real.log (1 + s) ≤ s * (6 + s) / (6 + 4 * s) := by
  rw [← sub_nonneg]
  refine nonneg_of_ici_hasDerivAt
    (f := fun x : ℝ ↦ x * (6 + x) / (6 + 4 * x) - Real.log (1 + x))
    (f' := fun x : ℝ ↦ 4 * x ^ 3 / ((1 + x) * (6 + 4 * x) ^ 2)) ?_ ?_ ?_ (by norm_num) hs
  · refine ContinuousOn.sub
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
        ne_of_gt (by linarith [mem_Ici.mp hx]))
      (Real.continuousOn_log.comp (by fun_prop) fun x hx ↦ ne_of_gt (by linarith [mem_Ici.mp hx]))
  · intro x hx
    rw [mem_Ioi] at hx
    have hx1 : 1 + x ≠ 0 := by linarith
    have hden : 6 + 4 * x ≠ 0 := by positivity
    have hnum : HasDerivAt (fun y : ℝ ↦ y * (6 + y)) (6 + 2 * x) x :=
      ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_add 6)).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun y : ℝ ↦ 6 + 4 * y) 4 x :=
      (((hasDerivAt_id' x).const_mul 4).const_add 6).congr_deriv (by ring)
    have h2 := ((hasDerivAt_id' x).const_add 1).log hx1
    exact ((hnum.div hden_d hden).sub h2).congr_deriv (by field_simp; ring)
  · intro x hx
    rw [mem_Ioi] at hx
    positivity

/-- Rational lower bound for $-\log(1 - t)$: for $0 \le t < 1$,
$\frac{t(6 - t)}{6 - 4t} \le -\log(1 - t)$. -/
theorem neg_log_one_sub_ge_pade {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    t * (6 - t) / (6 - 4 * t) ≤ -Real.log (1 - t) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  have hpade := log_one_add_ge_pade (div_nonneg ht₀ h1t.le)
  have hlog : Real.log (1 + t / (1 - t)) = -Real.log (1 - t) := by
    rw [show 1 + t / (1 - t) = (1 - t)⁻¹ by field_simp; ring, Real.log_inv]
  have hrat : 3 * (t / (1 - t)) * (2 + t / (1 - t)) /
      (6 + 6 * (t / (1 - t)) + (t / (1 - t)) ^ 2) =
      3 * t * (2 - t) / (6 - 6 * t + t ^ 2) := by
    have hden : 6 - 6 * t + t ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [hlog, hrat] at hpade
  have hcmp : t * (6 - t) / (6 - 4 * t) ≤ 3 * t * (2 - t) / (6 - 6 * t + t ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
    have hid : 3 * t * (2 - t) * (6 - 4 * t) - t * (6 - t) * (6 - 6 * t + t ^ 2) = t ^ 4 := by ring
    have hpos : 0 ≤ t ^ 4 := by positivity
    linarith
  exact hcmp.trans hpade

/-- Numerical bounds on the logarithm of the golden ratio $\varphi = \frac{1 + \sqrt{5}}{2}$:
$\frac{12}{25} \le \log \varphi \le \frac{49}{100}$. -/
theorem log_goldenRatio_bounds :
    12 / 25 ≤ Real.log ((1 + Real.sqrt 5) / 2) ∧
      Real.log ((1 + Real.sqrt 5) / 2) ≤ 49 / 100 := by
  set r := Real.sqrt 5
  have hr0 : 0 ≤ r := Real.sqrt_nonneg 5
  have hr2 : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrl : (223606 : ℝ) / 100000 < r :=
    lt_of_pow_lt_pow_left₀ 2 hr0 (by rw [hr2]; norm_num)
  have hru : r < (223607 : ℝ) / 100000 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hr2]; norm_num)
  set s := (r - 1) / 2
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have h1s : 1 + s = (1 + r) / 2 := by ring
  have hlb_pade := log_one_add_ge_pade hs0
  have hub_pade := log_one_add_le_pade hs0
  rw [h1s] at hlb_pade hub_pade
  have hlb_eq : 3 * s * (2 + s) / (6 + 6 * s + s ^ 2) = 3 * (1 + r) / (9 + 5 * r) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    dsimp only [s]
    calc
      3 * ((r - 1) / 2) * (2 + (r - 1) / 2) * (9 + 5 * r)
        = 3 * (1 + r) * (6 + 6 * ((r - 1) / 2) + ((r - 1) / 2) ^ 2) +
            (3 * r + 6) * (r ^ 2 - 5) := by ring
      _ = 3 * (1 + r) * (6 + 6 * ((r - 1) / 2) + ((r - 1) / 2) ^ 2) := by rw [hr2]; ring
  have hub_eq : s * (6 + s) / (6 + 4 * s) = (5 * r - 3) / (8 + 4 * r) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    dsimp only [s]
    calc
      ((r - 1) / 2) * (6 + (r - 1) / 2) * (8 + 4 * r)
        = (5 * r - 3) * (6 + 4 * ((r - 1) / 2)) + (r + 2) * (r ^ 2 - 5) := by ring
      _ = (5 * r - 3) * (6 + 4 * ((r - 1) / 2)) := by rw [hr2]; ring
  refine ⟨?_, ?_⟩
  · rw [hlb_eq] at hlb_pade
    have h12 : (12 : ℝ) / 25 ≤ 3 * (1 + r) / (9 + 5 * r) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    exact h12.trans hlb_pade
  · rw [hub_eq] at hub_pade
    have h49 : (5 * r - 3) / (8 + 4 * r) ≤ 49 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hub_pade.trans h49

/-! ### Bernstein and Horner polynomial helpers -/

private def bernsteinSum : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | b :: bs, u, v => b * v ^ bs.length + u * bernsteinSum bs u v

private lemma bernsteinSum_nonneg :
    ∀ (bs : List ℝ) {u v : ℝ}, (∀ b ∈ bs, 0 ≤ b) → 0 ≤ u → 0 ≤ v →
      0 ≤ bernsteinSum bs u v
  | [], _, _, _, _, _ => le_rfl
  | b :: bs, u, v, hb, hu, hv => by
    have hb0 : 0 ≤ b := hb b List.mem_cons_self
    have ih := bernsteinSum_nonneg bs (fun x hx ↦ hb x (List.mem_cons_of_mem b hx)) hu hv
    rw [bernsteinSum]
    positivity

private def evalPoly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-! ### Endpoint-regime certificates near $u = 1$ and $u = 0$ -/

private def r1Coeffs : List ℝ :=
  [108, 0, -312, -204, 354, 204, 88, 340, -578, -340, 248, -168, 238, 168, -136, 36, -26, -36,
    16, -4, 0, 4]

private def bs0Half : List ℝ :=
  [226492416, 4756340736, 47399829504, 298073456640, 1326669103104, 4443007352832,
    11619246276608, 24304018849792, 41310846828544, 57651009060864, 66460309078016,
    63458674581504, 50164686527488, 32713950397440, 17476233161728, 7562696391936,
    2606957520576, 698238181504, 139883278080, 19698103920, 1736637984, 72016884]

private def bsHalf34 : List ℝ :=
  [151030352314368, 2936459187191808, 27059413655224320, 157124918551511040,
    644731510519758848, 1987058543456157696, 4772448152086118400, 9146387200680132608,
    14205595087592030208, 18056783040953286656, 18888405153239040000, 16291481277435068416,
    11569560657342615552, 6731992155296258048, 3181318586520965120, 1204269966237939712,
    357731705787477120, 80860302218260416, 13259234840990400, 1456409509235616,
    92019478728744, 2277890221068]

private lemma r1Poly_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz34 : z ≤ 3 / 4) :
    0 ≤ evalPoly r1Coeffs z := by
  by_cases hz12 : z ≤ 1 / 2
  · have heq : evalPoly r1Coeffs z = bernsteinSum bs0Half z (1 / 2 - z) := by
      simp only [evalPoly, bernsteinSum, r1Coeffs, bs0Half, List.length_cons, List.length_nil]; ring
    rw [heq]
    refine bernsteinSum_nonneg bs0Half ?_ hz0 (by linarith)
    intro b hb
    simp only [bs0Half, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · have heq : evalPoly r1Coeffs z = bernsteinSum bsHalf34 (z - 1 / 2) (3 / 4 - z) := by
      simp only [evalPoly, bernsteinSum, r1Coeffs, bsHalf34, List.length_cons, List.length_nil]
      ring
    rw [heq]
    refine bernsteinSum_nonneg bsHalf34 ?_ (by linarith) (by linarith)
    intro b hb
    simp only [bsHalf34, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma sawin_deriv_num_nonneg_small {u : ℝ} (hu₁ : u < 1) (ht_le : 1 - u ≤ 1 / 4) :
    let X := -Real.log u
    let Y := -Real.log (1 - u)
    let Z := Real.log (1 + u)
    0 ≤ 2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) := by
  intro X Y Z
  set t := 1 - u
  have ht0 : 0 < t := sub_pos.mpr hu₁
  have hu_eq : u = 1 - t := by ring
  set z := Real.sqrt (Real.sqrt t)
  have hz0 : 0 < z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht0)
  have hz2 : z ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have hz4 : z ^ 4 = t := by
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = t := by rw [hz2, Real.sq_sqrt ht0.le]
  have hz34 : z ≤ 3 / 4 :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) (by rw [hz4]; linarith)
  have hzinv : 1 ≤ z⁻¹ := (one_le_inv₀ hz0).mpr (by linarith)
  set X_lb := t * (6 - t) / (6 - 4 * t)
  set Z_lb := 3 * (1 - t) * (2 + (1 - t)) / (6 + 6 * (1 - t) + (1 - t) ^ 2)
  set Y_ub := 2 * (1 - z ^ 2) / z
  have hX_lb : X_lb ≤ X := by
    simpa [X, X_lb, hu_eq] using neg_log_one_sub_ge_pade ht0.le (by linarith)
  have hZ_lb : Z_lb ≤ Z := by
    simpa [Z, Z_lb, show 1 + (1 - t) = 1 + u by ring] using
      log_one_add_ge_pade (by linarith : 0 ≤ 1 - t)
  have hY_eq : Y = 4 * Real.log z⁻¹ := by
    rw [show Y = -Real.log (z ^ 4) by simp [Y, t, hz4], Real.log_pow, Real.log_inv]; ring
  have hY_ub : Y ≤ Y_ub := by
    have h := log_le_sq_sub_div_two hzinv
    have hrat : 4 * (((z⁻¹) ^ 2 - 1) / (2 * z⁻¹)) = Y_ub := by
      have hz_ne : z ≠ 0 := hz0.ne'; dsimp only [Y_ub]; field_simp; ring
    linarith
  have hY_lb : 1 ≤ Y := by
    have h := log_ge_two_mul_sub_div_add hzinv
    have hrat : 4 * (2 * (z⁻¹ - 1) / (z⁻¹ + 1)) = 8 * (1 - z) / (1 + z) := by
      have hz_ne : z ≠ 0 := hz0.ne'; field_simp; ring
    have h1 : (1 : ℝ) ≤ 8 * (1 - z) / (1 + z) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have h1t_nn : 0 ≤ 1 - t := by linarith
  have h2t_nn : 0 ≤ 2 - t := by linarith
  have h6t_nn : 0 ≤ 6 - t := by linarith
  have hdZ_pos : 0 < 6 + 6 * (1 - t) + (1 - t) ^ 2 := by positivity
  have hZ_le_one : Z_lb ≤ 1 := by
    rw [div_le_one hdZ_pos]
    have hpos : 0 ≤ 4 + 2 * t * (2 - t) := by positivity
    linarith
  have hZ_ge_two_fifths : (2 : ℝ) / 5 ≤ Z_lb := by
    rw [le_div_iff₀ hdZ_pos]
    have h1 : (99 : ℝ) / 16 ≤ 3 * (1 - t) * (2 + (1 - t)) := by nlinarith
    have h2 : 6 + 6 * (1 - t) + (1 - t) ^ 2 ≤ 13 := by nlinarith
    linarith
  have htY_ub : t * Y_ub ≤ 2 / 5 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) ?_
    have h1z2 : 0 ≤ 1 - z ^ 2 := by nlinarith
    have h140 : 0 ≤ 140 - 125 * z ^ 2 := by nlinarith
    have hid : (2 / 5 : ℝ) ^ 2 - (t * Y_ub) ^ 2 =
        (4 / 3125 : ℝ) * (17 + (5 * z ^ 2 - 3) ^ 2 *
          (12 + 40 * z ^ 2 * (1 - z ^ 2) + z ^ 4 * (140 - 125 * z ^ 2))) := by
      have hz_ne : z ≠ 0 := hz0.ne'; dsimp only [Y_ub]; rw [← hz4]; field_simp; ring
    have hpos : 0 ≤ (2 / 5 : ℝ) ^ 2 - (t * Y_ub) ^ 2 := by rw [hid]; positivity
    linarith
  have hX_nn : 0 ≤ X := (div_nonneg (by positivity) (by linarith : 0 ≤ 6 - 4 * t)).trans hX_lb
  have hZ_lb_nn : 0 ≤ Z_lb := by linarith
  have hY_nn : 0 ≤ Y := by linarith
  have hstep1 : 2 * (1 - t) * X * (Z_lb - t * Y) + t ^ 2 * Y * (Z_lb - Y) ≤
      2 * (1 - t) * X * (Z - t * Y) + t ^ 2 * Y * (Z - Y) := by
    have hdiff : (2 * (1 - t) * X * (Z - t * Y) + t ^ 2 * Y * (Z - Y)) -
        (2 * (1 - t) * X * (Z_lb - t * Y) + t ^ 2 * Y * (Z_lb - Y)) =
        (2 * (1 - t) * X + t ^ 2 * Y) * (Z - Z_lb) := by ring
    have hpos : 0 ≤ (2 * (1 - t) * X + t ^ 2 * Y) * (Z - Z_lb) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hZ_lb)
    linarith
  have hstep2 : 2 * (1 - t) * X * (Z_lb - t * Y_ub) + t ^ 2 * Y_ub * (Z_lb - Y_ub) ≤
      2 * (1 - t) * X * (Z_lb - t * Y) + t ^ 2 * Y * (Z_lb - Y) := by
    have hdiff : (2 * (1 - t) * X * (Z_lb - t * Y) + t ^ 2 * Y * (Z_lb - Y)) -
        (2 * (1 - t) * X * (Z_lb - t * Y_ub) + t ^ 2 * Y_ub * (Z_lb - Y_ub)) =
        t * (Y_ub - Y) * (2 * (1 - t) * X + t * ((Y_ub - Y) + (Y - Z_lb) + Y)) := by ring
    have h2 : 0 ≤ Y_ub - Y := sub_nonneg.mpr hY_ub
    have h3 : 0 ≤ Y - Z_lb := by linarith
    have hpos : 0 ≤ t * (Y_ub - Y) * (2 * (1 - t) * X + t * ((Y_ub - Y) + (Y - Z_lb) + Y)) := by
      positivity
    linarith
  have hstep3 : 2 * (1 - t) * X_lb * (Z_lb - t * Y_ub) + t ^ 2 * Y_ub * (Z_lb - Y_ub) ≤
      2 * (1 - t) * X * (Z_lb - t * Y_ub) + t ^ 2 * Y_ub * (Z_lb - Y_ub) := by
    have hdiff : (2 * (1 - t) * X * (Z_lb - t * Y_ub) + t ^ 2 * Y_ub * (Z_lb - Y_ub)) -
        (2 * (1 - t) * X_lb * (Z_lb - t * Y_ub) + t ^ 2 * Y_ub * (Z_lb - Y_ub)) =
        2 * (1 - t) * (X - X_lb) * (Z_lb - t * Y_ub) := by ring
    have h2 : 0 ≤ X - X_lb := sub_nonneg.mpr hX_lb
    have h3 : 0 ≤ Z_lb - t * Y_ub := by linarith
    have hpos : 0 ≤ 2 * (1 - t) * (X - X_lb) * (Z_lb - t * Y_ub) := by positivity
    linarith
  have hrat_pos : 0 ≤ 2 * (1 - t) * X_lb * (Z_lb - t * Y_ub) + t ^ 2 * Y_ub * (Z_lb - Y_ub) := by
    have hdX : 0 < 6 - 4 * t := by linarith
    have hdAll : 0 < (6 - 4 * t) * (6 + 6 * (1 - t) + (1 - t) ^ 2) * z ^ 2 := by positivity
    have hprod : (2 * (1 - t) * X_lb * (Z_lb - t * Y_ub) + t ^ 2 * Y_ub * (Z_lb - Y_ub)) *
        ((6 - 4 * t) * (6 + 6 * (1 - t) + (1 - t) ^ 2) * z ^ 2) =
        z ^ 6 * evalPoly r1Coeffs z := by
      set dX := 6 - 4 * t
      set dZ := 6 + 6 * (1 - t) + (1 - t) ^ 2
      have hclear : (2 * (1 - t) * (t * (6 - t) / dX) *
            (3 * (1 - t) * (2 + (1 - t)) / dZ - t * (2 * (1 - z ^ 2) / z)) +
          t ^ 2 * (2 * (1 - z ^ 2) / z) *
            (3 * (1 - t) * (2 + (1 - t)) / dZ - 2 * (1 - z ^ 2) / z)) *
          (dX * dZ * z ^ 2) =
          2 * (1 - t) * (t * (6 - t)) *
              (3 * (1 - t) * (2 + (1 - t)) * z - t * 2 * (1 - z ^ 2) * dZ) * z +
            t ^ 2 * 2 * (1 - z ^ 2) * dX *
              (3 * (1 - t) * (2 + (1 - t)) * z - 2 * (1 - z ^ 2) * dZ) := by
        have hz_ne : z ≠ 0 := hz0.ne'
        have hdX_ne : dX ≠ 0 := hdX.ne'
        have hdZ_ne : dZ ≠ 0 := hdZ_pos.ne'
        field_simp
      dsimp only [X_lb, Z_lb, Y_ub]
      rw [hclear]
      dsimp only [dX, dZ]
      rw [← hz4]
      simp only [evalPoly, r1Coeffs]
      ring
    have hrhs_nn : 0 ≤ z ^ 6 * evalPoly r1Coeffs z :=
      mul_nonneg (by positivity) (r1Poly_nonneg hz0.le hz34)
    exact nonneg_of_mul_nonneg_left (hprod ▸ hrhs_nn) hdAll
  simpa [t] using hrat_pos.trans (hstep3.trans (hstep2.trans hstep1))

private def r0Coeffs : List ℝ :=
  [54, -54, -117, 102, 72, -56, -9, 8]

private def bs0FiveSevenths : List ℝ :=
  [44471322 / 78125, 279534024 / 78125, 694145907 / 78125, 172965639 / 15625,
    113494584 / 15625, 187221062 / 78125, 25527124 / 78125, 658992 / 78125]

private lemma r0Poly_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv57 : v ≤ 5 / 7) :
    0 ≤ evalPoly r0Coeffs v := by
  have heq : evalPoly r0Coeffs v = bernsteinSum bs0FiveSevenths v (5 / 7 - v) := by
    simp only [evalPoly, bernsteinSum, r0Coeffs, bs0FiveSevenths, List.length_cons, List.length_nil]
    ring
  rw [heq]
  refine bernsteinSum_nonneg bs0FiveSevenths ?_ hv0 (by linarith)
  intro b hb
  simp only [bs0FiveSevenths, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma sawin_deriv_num_nonpos_small {u : ℝ} (hu₀ : 0 < u) (hu_le : u ≤ 1 / 2) :
    let X := -Real.log u
    let Y := -Real.log (1 - u)
    let Z := Real.log (1 + u)
    2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) ≤ 0 := by
  intro X Y Z
  set v := Real.sqrt u
  have hv0 : 0 < v := Real.sqrt_pos.mpr hu₀
  have hv2 : v ^ 2 = u := Real.sq_sqrt hu₀.le
  have hv57 : v ≤ 5 / 7 :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) (by rw [hv2]; linarith)
  have hvinv : 1 ≤ v⁻¹ := (one_le_inv₀ hv0).mpr (by linarith)
  set X_ub := (1 - v ^ 2) / v
  set Z_ub := u * (6 + u) / (6 + 4 * u)
  set Y_lb := u * (6 - u) / (6 - 4 * u)
  have hX_eq : X = 2 * Real.log v⁻¹ := by
    rw [show X = -Real.log (v ^ 2) by simp [X, hv2], Real.log_pow, Real.log_inv]; ring
  have hX_ub : X ≤ X_ub := by
    have h := log_le_sq_sub_div_two hvinv
    have hrat : 2 * (((v⁻¹) ^ 2 - 1) / (2 * v⁻¹)) = X_ub := by
      have hv_ne : v ≠ 0 := hv0.ne'; dsimp only [X_ub]; field_simp
    linarith
  have hZ_ub : Z ≤ Z_ub := log_one_add_le_pade hu₀.le
  have hY_lb : Y_lb ≤ Y := neg_log_one_sub_ge_pade hu₀.le (by linarith)
  have hdZ_pos : 0 < 6 + 4 * u := by linarith
  have hdY_pos : 0 < 6 - 4 * u := by linarith
  have hX_nn : 0 ≤ X := by
    have hlog := Real.log_nonpos hu₀.le (by linarith : u ≤ 1)
    dsimp only [X]; linarith
  have hY_nn : 0 ≤ Y := (div_nonneg (by nlinarith) hdY_pos.le).trans hY_lb
  have hZ_le_Y_lb : Z_ub ≤ Y_lb := by
    dsimp only [Z_ub, Y_lb]; rw [div_le_div_iff₀ hdZ_pos hdY_pos]; nlinarith
  have hZY_diff_nn : 0 ≤ Z_ub - (1 - u) * Y_lb := by
    set dZ := 6 + 4 * u
    set dY := 6 - 4 * u
    have hprod : (Z_ub - (1 - u) * Y_lb) * (dZ * dY) = 2 * u ^ 3 * (9 - 2 * u) := by
      have hclear : (u * (6 + u) / dZ - (1 - u) * (u * (6 - u) / dY)) * (dZ * dY) =
          u * (6 + u) * dY - (1 - u) * u * (6 - u) * dZ := by
        have hdZ_ne : dZ ≠ 0 := hdZ_pos.ne'
        have hdY_ne : dY ≠ 0 := hdY_pos.ne'
        field_simp
      dsimp only [Z_ub, Y_lb]
      rw [hclear]
      dsimp only [dZ, dY]
      ring
    have hrhs : 0 ≤ 2 * u ^ 3 * (9 - 2 * u) :=
      mul_nonneg (by positivity) (by linarith : 0 ≤ 9 - 2 * u)
    exact nonneg_of_mul_nonneg_left (hprod ▸ hrhs) (by positivity)
  have hstep1 : 2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) ≤
      2 * u * X * (Z_ub - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z_ub - Y) := by
    have hdiff : (2 * u * X * (Z_ub - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z_ub - Y)) -
        (2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y)) =
        (2 * u * X + (1 - u) ^ 2 * Y) * (Z_ub - Z) := by ring
    have hpos : 0 ≤ (2 * u * X + (1 - u) ^ 2 * Y) * (Z_ub - Z) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hZ_ub)
    linarith
  have hstep2 : 2 * u * X * (Z_ub - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z_ub - Y) ≤
      2 * u * X * (Z_ub - (1 - u) * Y_lb) + (1 - u) ^ 2 * Y_lb * (Z_ub - Y_lb) := by
    have hdiff : (2 * u * X * (Z_ub - (1 - u) * Y_lb) + (1 - u) ^ 2 * Y_lb * (Z_ub - Y_lb)) -
        (2 * u * X * (Z_ub - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z_ub - Y)) =
        (Y - Y_lb) * (2 * u * (1 - u) * X + (1 - u) ^ 2 * (Y + (Y_lb - Z_ub))) := by ring
    have h1 : 0 ≤ Y - Y_lb := sub_nonneg.mpr hY_lb
    have h2 : 0 ≤ 1 - u := by linarith
    have h3 : 0 ≤ Y_lb - Z_ub := sub_nonneg.mpr hZ_le_Y_lb
    have hpos : 0 ≤ (Y - Y_lb) * (2 * u * (1 - u) * X + (1 - u) ^ 2 * (Y + (Y_lb - Z_ub))) := by
      positivity
    linarith
  have hstep3 : 2 * u * X * (Z_ub - (1 - u) * Y_lb) + (1 - u) ^ 2 * Y_lb * (Z_ub - Y_lb) ≤
      2 * u * X_ub * (Z_ub - (1 - u) * Y_lb) + (1 - u) ^ 2 * Y_lb * (Z_ub - Y_lb) := by
    have hdiff : (2 * u * X_ub * (Z_ub - (1 - u) * Y_lb) + (1 - u) ^ 2 * Y_lb * (Z_ub - Y_lb)) -
        (2 * u * X * (Z_ub - (1 - u) * Y_lb) + (1 - u) ^ 2 * Y_lb * (Z_ub - Y_lb)) =
        2 * u * (X_ub - X) * (Z_ub - (1 - u) * Y_lb) := by ring
    have h1 : 0 ≤ X_ub - X := sub_nonneg.mpr hX_ub
    have hpos : 0 ≤ 2 * u * (X_ub - X) * (Z_ub - (1 - u) * Y_lb) := by positivity
    linarith
  have hrat_nonpos :
      2 * u * X_ub * (Z_ub - (1 - u) * Y_lb) + (1 - u) ^ 2 * Y_lb * (Z_ub - Y_lb) ≤ 0 := by
    have hdAll : 0 < (6 + 4 * u) * (6 - 4 * u) ^ 2 * v := by positivity
    have hprod : -(2 * u * X_ub * (Z_ub - (1 - u) * Y_lb) +
          (1 - u) ^ 2 * Y_lb * (Z_ub - Y_lb)) * ((6 + 4 * u) * (6 - 4 * u) ^ 2 * v) =
        4 * v ^ 7 * evalPoly r0Coeffs v := by
      set dZ := 6 + 4 * u
      set dY := 6 - 4 * u
      have hclear : -(2 * u * ((1 - v ^ 2) / v) *
            (u * (6 + u) / dZ - (1 - u) * (u * (6 - u) / dY)) +
          (1 - u) ^ 2 * (u * (6 - u) / dY) *
            (u * (6 + u) / dZ - u * (6 - u) / dY)) * (dZ * dY ^ 2 * v) =
          -(2 * u * (1 - v ^ 2) * (u * (6 + u) * dY - (1 - u) * u * (6 - u) * dZ) * dY +
            (1 - u) ^ 2 * u * (6 - u) * (u * (6 + u) * dY - u * (6 - u) * dZ) * v) := by
        have hv_ne : v ≠ 0 := hv0.ne'
        have hdZ_ne : dZ ≠ 0 := hdZ_pos.ne'
        have hdY_ne : dY ≠ 0 := hdY_pos.ne'
        field_simp
      dsimp only [X_ub, Z_ub, Y_lb]
      rw [hclear]
      dsimp only [dZ, dY]
      rw [← hv2]
      simp only [evalPoly, r0Coeffs]
      ring
    have hrhs_nn : 0 ≤ 4 * v ^ 7 * evalPoly r0Coeffs v :=
      mul_nonneg (by positivity) (r0Poly_nonneg hv0.le hv57)
    have hneg_nn := nonneg_of_mul_nonneg_left (hprod ▸ hrhs_nn) hdAll
    linarith
  exact hstep1.trans (hstep2.trans (hstep3.trans hrat_nonpos))

/-! ### Golden-ratio regime certificates on $t \in [1/4, 1/2]$ -/

private def pC1Coeffs (s5 : ℝ) : List ℝ :=
  [0, 202 + 90 * s5, -30 - 10 * s5, -1032 - 468 * s5, 2276 + 1020 * s5, -2016 - 900 * s5,
    694 + 310 * s5, -94 - 42 * s5]

private def kC1Coeffs (s5 : ℝ) : List ℝ :=
  [0,
    249 / 4 + 15 / 2 * s5 + 5 / 4 * s5 ^ 2,
    -405 / 8 - 141 / 8 * s5 - 3 / 8 * s5 ^ 2 + 5 / 8 * s5 ^ 3,
    -2407 / 8 - 283 / 8 * s5 - 149 / 8 * s5 ^ 2 - 25 / 8 * s5 ^ 3,
    14167 / 16 + 161 * s5 + 373 / 8 * s5 ^ 2 + 5 * s5 ^ 3 - 1 / 16 * s5 ^ 4,
    -16763 / 16 - 907 / 4 * s5 - 411 / 8 * s5 ^ 2 - 17 / 4 * s5 ^ 3 + 1 / 16 * s5 ^ 4,
    9489 / 16 + 605 / 4 * s5 + 247 / 8 * s5 ^ 2 + 11 / 4 * s5 ^ 3 + 1 / 16 * s5 ^ 4,
    -2555 / 16 - 371 / 8 * s5 - 39 / 4 * s5 ^ 2 - 9 / 8 * s5 ^ 3 - 1 / 16 * s5 ^ 4,
    145 / 8 + 51 / 8 * s5 + 11 / 8 * s5 ^ 2 + 1 / 8 * s5 ^ 3]

private def bsC1 (s5 : ℝ) : List ℝ :=
  [648570 + 290670 * s5, 4950740 + 2219692 * s5, 15852264 + 7109816 * s5,
    27748304 + 12447792 * s5, 28808160 + 12923808 * s5, 17798592 + 7983680 * s5,
    6071168 + 2722432 * s5, 882432 + 395520 * s5]

private def pValCoeffs (s5 : ℝ) : List ℝ :=
  [0, -2064 / 25 - 24104 / 625 * s5, 432413 / 625 + 194259 / 625 * s5,
    220306 / 625 + 99424 / 625 * s5, -4807967 / 625 - 430103 / 125 * s5,
    8942454 / 625 + 3998594 / 625 * s5, -6401281 / 625 - 2862533 / 625 * s5,
    74677 / 25 + 6679 / 5 * s5, -322 - 144 * s5]

private def kValCoeffs (s5 : ℝ) : List ℝ :=
  [0, 0,
    -184539 / 10000 + 42557 / 10000 * s5 + 1431 / 2000 * s5 ^ 2 + 27 / 10000 * s5 ^ 3,
    3668059 / 20000 + 5833 / 1000 * s5 + 47561 / 10000 * s5 ^ 2 + 3629 / 5000 * s5 ^ 3 +
      27 / 20000 * s5 ^ 4,
    -761047 / 20000 - 437757 / 5000 * s5 - 315457 / 10000 * s5 ^ 2 - 17087 / 5000 * s5 ^ 3 -
      27 / 4000 * s5 ^ 4,
    -89815233 / 40000 - 3619407 / 40000 * s5 - 152019 / 20000 * s5 ^ 2 -
      84753 / 20000 * s5 ^ 3 - 48393 / 40000 * s5 ^ 4 - 151 / 1600 * s5 ^ 5,
    56699497 / 10000 + 17208363 / 20000 * s5 + 1133097 / 5000 * s5 ^ 2 +
      430479 / 10000 * s5 ^ 3 + 10749 / 2000 * s5 ^ 4 + 263 / 800 * s5 ^ 5,
    -466727001 / 80000 - 54260703 / 40000 * s5 - 31581447 / 80000 * s5 ^ 2 -
      1549723 / 20000 * s5 ^ 3 - 741167 / 80000 * s5 ^ 4 - 899 / 1600 * s5 ^ 5 - 1 / 128 * s5 ^ 6,
    23228203 / 8000 + 8841123 / 10000 * s5 + 10874687 / 40000 * s5 ^ 2 +
      569723 / 10000 * s5 ^ 3 + 11729 / 1600 * s5 ^ 4 + 103 / 200 * s5 ^ 5 + 1 / 64 * s5 ^ 6,
    -2190541 / 3200 - 393729 / 1600 * s5 - 251639 / 3200 * s5 ^ 2 - 14061 / 800 * s5 ^ 3 -
      7971 / 3200 * s5 ^ 4 - 13 / 64 * s5 ^ 5 - 1 / 128 * s5 ^ 6,
    4073 / 64 + 1665 / 64 * s5 + 275 / 32 * s5 ^ 2 + 63 / 32 * s5 ^ 3 + 17 / 64 * s5 ^ 4 +
      1 / 64 * s5 ^ 5]

private def bsVal (s5 : ℝ) : List ℝ :=
  [15906642 / 25 + 165402252 / 625 * s5, 3929389324 / 625 + 1650374388 / 625 * s5,
    15772032056 / 625 + 6658983752 / 625 * s5, 33611410608 / 625 + 14213181392 / 625 * s5,
    41510295328 / 625 + 3503737888 / 125 * s5, 30211734592 / 625 + 2533647552 / 125 * s5,
    12433801856 / 625 + 5141289344 / 625 * s5, 2530181376 / 625 + 202767104 / 125 * s5,
    33743872 / 125 + 61174272 / 625 * s5]

private lemma pC1Poly_nonneg {t : ℝ} (ht14 : 1 / 4 ≤ t) (ht12 : t ≤ 1 / 2) :
    0 ≤ evalPoly (pC1Coeffs (Real.sqrt 5)) t := by
  have heq : evalPoly (pC1Coeffs (Real.sqrt 5)) t =
      bernsteinSum (bsC1 (Real.sqrt 5)) (t - 1 / 4) (1 / 2 - t) := by
    simp only [evalPoly, bernsteinSum, pC1Coeffs, bsC1, List.length_cons, List.length_nil]; ring
  rw [heq]
  have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine bernsteinSum_nonneg (bsC1 (Real.sqrt 5)) ?_ (by linarith) (by linarith)
  intro b hb
  simp only [bsC1, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity

private lemma pValPoly_nonneg {t : ℝ} (ht14 : 1 / 4 ≤ t) (ht12 : t ≤ 1 / 2) :
    0 ≤ evalPoly (pValCoeffs (Real.sqrt 5)) t := by
  have heq : evalPoly (pValCoeffs (Real.sqrt 5)) t =
      bernsteinSum (bsVal (Real.sqrt 5)) (t - 1 / 4) (1 / 2 - t) := by
    simp only [evalPoly, bernsteinSum, pValCoeffs, bsVal, List.length_cons, List.length_nil]; ring
  rw [heq]
  have hs5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  refine bernsteinSum_nonneg (bsVal (Real.sqrt 5)) ?_ (by linarith) (by linarith)
  intro b hb
  simp only [bsVal, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity

private def c1ClearedExpr (t D1 D2 D3 N4 D5 aNum cNum bNum eNum dNum : ℝ) : ℝ :=
  -(2 * (1 - t) * (aNum * D3 + bNum * D2) * (D1 * N4 * D5) -
      2 * t * (1 - t) * (2 * cNum * D5 + dNum * D1) * (D2 * D3 * N4) -
      4 * t ^ 2 * dNum * (D1 * D2 * D3 * N4) +
      t ^ 2 * (2 * bNum * N4 + eNum * D3) * (D1 * D2 * D5))

private def valClearedExpr (t D1 D2 D3 N4 D5 aNum cNum bNum eNum dNum : ℝ) : ℝ :=
  2 * (1 - 3 * t + t ^ 2) * (12 / 25) ^ 2 * (D1 * D2 * D3 * N4 * D5 ^ 2) +
    (2 * (1 - t) * (aNum * D3 + bNum * D2) * (D1 * N4 * D5 ^ 2) -
      2 * t * (1 - t) * (2 * cNum * D5 + dNum * D1) * (D2 * D3 * N4 * D5) -
      4 * t ^ 2 * dNum * (D1 * D2 * D3 * N4 * D5) +
      t ^ 2 * (2 * bNum * N4 + eNum * D3) * (D1 * D2 * D5 ^ 2)) * (49 / 100) +
    (2 * (1 - t) * aNum * bNum * (D1 * N4 * D5 ^ 2) -
      2 * t * (1 - t) * cNum * dNum * (D2 * D3 * N4 * D5) -
      t ^ 2 * dNum ^ 2 * (D1 * D2 * D3 * N4) +
      t ^ 2 * eNum * bNum * (D1 * D2 * D5 ^ 2))

private lemma c1_poly_identity (s5 t : ℝ) (hs5 : s5 ^ 2 = 5) :
    (let φ := (1 + s5) / 2;
      c1ClearedExpr t ((φ + 1) - φ * t) (2 * φ * (1 - t)) ((2 + φ) - t)
        (1 + (φ + 1) * t) (2 * (φ + 1) * t)
        (-((1 - t) ^ 2 * (φ + 1) - 1)) (-(2 * ((1 - t) * φ - 1)))
        (2 * (2 - φ - t)) (2 * (1 - (φ + 1) * t)) (1 - (φ + 1) ^ 2 * t ^ 2)) =
      ((3 - s5) / 2 - t) * evalPoly (pC1Coeffs s5) t := by
  dsimp only
  refine Eq.trans (b := ((3 - s5) / 2 - t) * evalPoly (pC1Coeffs s5) t +
    (s5 ^ 2 - 5) * evalPoly (kC1Coeffs s5) t) ?_ (by rw [hs5]; ring)
  simp only [c1ClearedExpr, evalPoly, pC1Coeffs, kC1Coeffs]; ring

private lemma val_poly_identity (s5 t : ℝ) (hs5 : s5 ^ 2 = 5) :
    (let φ := (1 + s5) / 2;
      valClearedExpr t ((φ + 1) - φ * t) (2 * φ * (1 - t)) ((2 + φ) - t)
        (1 + (φ + 1) * t) (2 * (φ + 1) * t)
        (-((1 - t) ^ 2 * (φ + 1) - 1)) (-(2 * ((1 - t) * φ - 1)))
        (2 * (2 - φ - t)) (2 * (1 - (φ + 1) * t)) (1 - (φ + 1) ^ 2 * t ^ 2)) =
      ((3 - s5) / 2 - t) * t * evalPoly (pValCoeffs s5) t := by
  dsimp only
  refine Eq.trans (b := ((3 - s5) / 2 - t) * t * evalPoly (pValCoeffs s5) t +
    (s5 ^ 2 - 5) * evalPoly (kValCoeffs s5) t) ?_ (by rw [hs5]; ring)
  simp only [valClearedExpr, evalPoly, pValCoeffs, kValCoeffs]; ring

private lemma goldenRatio_pos_and_sq :
    0 < (1 + Real.sqrt 5) / 2 ∧ ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  have hs5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨by positivity, ?_⟩
  calc ((1 + Real.sqrt 5) / 2) ^ 2
      = (1 + Real.sqrt 5) / 2 + 1 + 1 / 4 * ((Real.sqrt 5) ^ 2 - 5) := by ring
    _ = (1 + Real.sqrt 5) / 2 + 1 := by rw [hs5_sq]; ring

private def goldenQuad (t L0 : ℝ) : ℝ :=
  let φ := (1 + Real.sqrt 5) / 2; let w1 := (1 - t) * φ; let w2 := (2 - t) / φ
  let u2inv := 1 / (φ ^ 2 * t); let a := -((w1 ^ 2 - 1) / (2 * w1))
  let c := -(2 * (w1 - 1) / (w1 + 1)); let b := 2 * (w2 - 1) / (w2 + 1)
  let e := 2 * (u2inv - 1) / (u2inv + 1); let d := (u2inv ^ 2 - 1) / (2 * u2inv)
  2 * (1 - t) * ((L0 + a) * (L0 + b)) - 2 * t * (1 - t) * ((L0 + c) * (2 * L0 + d)) -
    t ^ 2 * (2 * L0 + d) ^ 2 + t ^ 2 * ((2 * L0 + e) * (L0 + b))

private lemma goldenQuad_sign {t L0 : ℝ} (ht14 : 1 / 4 ≤ t) (ht12 : t ≤ 1 / 2)
    (hL0_lb : 12 / 25 ≤ L0) (hL0_ub : L0 ≤ 49 / 100) :
    (t ≤ (3 - Real.sqrt 5) / 2 → 0 ≤ goldenQuad t L0) ∧
      ((3 - Real.sqrt 5) / 2 ≤ t → goldenQuad t L0 ≤ 0) := by
  set s5 := Real.sqrt 5
  have hs5_nn : 0 ≤ s5 := Real.sqrt_nonneg 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set φ := (1 + s5) / 2
  obtain ⟨hφ_pos, hφ_sq⟩ : 0 < φ ∧ φ ^ 2 = φ + 1 := goldenRatio_pos_and_sq
  have ht_pos : 0 < t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  set D1 := (φ + 1) - φ * t; set D2 := 2 * φ * (1 - t); set D3 := (2 + φ) - t
  set N4 := 1 + (φ + 1) * t; set D5 := 2 * (φ + 1) * t
  have hD1_pos : 0 < D1 := by rw [show D1 = 1 + φ * (1 - t) by ring]; positivity
  have hD2_pos : 0 < D2 := by positivity
  have hD3_pos : 0 < D3 := by
    have h2t : 0 < 2 - t := by linarith
    rw [show D3 = (2 - t) + φ by ring]; positivity
  have hN4_pos : 0 < N4 := by positivity
  have hD5_pos : 0 < D5 := by positivity
  set aNum := -((1 - t) ^ 2 * (φ + 1) - 1); set cNum := -(2 * ((1 - t) * φ - 1))
  set bNum := 2 * (2 - φ - t); set eNum := 2 * (1 - (φ + 1) * t)
  set dNum := 1 - (φ + 1) ^ 2 * t ^ 2
  set a := aNum / D2; set c := cNum / D1; set b := bNum / D3; set e := eNum / N4; set d := dNum / D5
  have hq_eq : goldenQuad t L0 =
      2 * (1 - 3 * t + t ^ 2) * L0 ^ 2 +
        (2 * (1 - t) * (a + b) - 2 * t * (1 - t) * (2 * c + d) - 4 * t ^ 2 * d +
          t ^ 2 * (2 * b + e)) * L0 +
        (2 * (1 - t) * a * b - 2 * t * (1 - t) * c * d - t ^ 2 * d ^ 2 + t ^ 2 * e * b) := by
    have ha : -((((1 - t) * φ) ^ 2 - 1) / (2 * ((1 - t) * φ))) = a := by
      dsimp only [a, aNum, D2]; rw [mul_pow, hφ_sq]; ring
    have hc : -(2 * ((1 - t) * φ - 1) / ((1 - t) * φ + 1)) = c := by dsimp only [c, cNum, D1]; ring
    have hb : 2 * ((2 - t) / φ - 1) / ((2 - t) / φ + 1) = b := by
      dsimp only [b, bNum, D3]; field_simp; ring
    have he : 2 * (1 / (φ ^ 2 * t) - 1) / (1 / (φ ^ 2 * t) + 1) = e := by
      dsimp only [e, eNum, N4]; rw [hφ_sq]; have : (φ + 1) * t ≠ 0 := by positivity
      field_simp
    have hd : ((1 / (φ ^ 2 * t)) ^ 2 - 1) / (2 * (1 / (φ ^ 2 * t))) = d := by
      dsimp only [d, dNum, D5]; rw [hφ_sq]; have : (φ + 1) * t ≠ 0 := by positivity
      field_simp
    dsimp only [goldenQuad]
    simp only [show (1 + Real.sqrt 5) / 2 = φ from rfl, ha, hc, hb, he, hd]; ring
  set c2 := 2 * (1 - 3 * t + t ^ 2)
  set c1 := 2 * (1 - t) * (a + b) - 2 * t * (1 - t) * (2 * c + d) - 4 * t ^ 2 * d +
    t ^ 2 * (2 * b + e)
  set c0 := 2 * (1 - t) * a * b - 2 * t * (1 - t) * c * d - t ^ 2 * d ^ 2 + t ^ 2 * e * b
  have hc2_fact : c2 = 2 * ((3 - s5) / 2 - t) * ((3 + s5) / 2 - t) := by
    dsimp only [c2]
    calc 2 * (1 - 3 * t + t ^ 2)
        = 2 * ((3 - s5) / 2 - t) * ((3 + s5) / 2 - t) + 1 / 2 * (s5 ^ 2 - 5) := by ring
      _ = 2 * ((3 - s5) / 2 - t) * ((3 + s5) / 2 - t) := by rw [hs5_sq]; ring
  have hc1_clear : -c1 * (D1 * D2 * D3 * N4 * D5) =
      ((3 - s5) / 2 - t) * evalPoly (pC1Coeffs s5) t := by
    have h1 : -c1 * (D1 * D2 * D3 * N4 * D5) =
        c1ClearedExpr t D1 D2 D3 N4 D5 aNum cNum bNum eNum dNum := by
      dsimp only [c1, a, c, b, e, d, c1ClearedExpr]; field_simp
    rw [h1]; exact c1_poly_identity s5 t hs5_sq
  have hval_clear : (c2 * (12 / 25) ^ 2 + c1 * (49 / 100) + c0) * (D1 * D2 * D3 * N4 * D5 ^ 2) =
      ((3 - s5) / 2 - t) * t * evalPoly (pValCoeffs s5) t := by
    have h1 : (c2 * (12 / 25) ^ 2 + c1 * (49 / 100) + c0) * (D1 * D2 * D3 * N4 * D5 ^ 2) =
        valClearedExpr t D1 D2 D3 N4 D5 aNum cNum bNum eNum dNum := by
      dsimp only [c2, c1, c0, a, c, b, e, d, valClearedExpr]; field_simp
    rw [h1]; exact val_poly_identity s5 t hs5_sq
  have hpC1_nn : 0 ≤ evalPoly (pC1Coeffs s5) t := pC1Poly_nonneg ht14 ht12
  have hpVal_nn : 0 ≤ evalPoly (pValCoeffs s5) t := pValPoly_nonneg ht14 ht12
  have hden1_pos : 0 < D1 * D2 * D3 * N4 * D5 := by positivity
  have hden2_pos : 0 < D1 * D2 * D3 * N4 * D5 ^ 2 := by positivity
  have hL0_sq_ge : (12 / 25 : ℝ) ^ 2 ≤ L0 ^ 2 := pow_le_pow_left₀ (by norm_num) hL0_lb 2
  have h3p_pos : 0 ≤ (3 + s5) / 2 - t := by linarith
  refine ⟨fun ht_le ↦ ?_, fun ht_ge ↦ ?_⟩
  · have hsub_nn : 0 ≤ (3 - s5) / 2 - t := sub_nonneg.mpr ht_le
    have hc2_nn : 0 ≤ c2 := by rw [hc2_fact]; positivity
    have hc1_np : c1 ≤ 0 := by
      have hneg := nonneg_of_mul_nonneg_left (hc1_clear ▸ mul_nonneg hsub_nn hpC1_nn) hden1_pos
      linarith
    have hval_nn : 0 ≤ c2 * (12 / 25) ^ 2 + c1 * (49 / 100) + c0 :=
      nonneg_of_mul_nonneg_left
        (hval_clear ▸ mul_nonneg (mul_nonneg hsub_nn ht_pos.le) hpVal_nn) hden2_pos
    rw [hq_eq]
    exact hval_nn.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hL0_sq_ge hc2_nn)
      (mul_le_mul_of_nonpos_left hL0_ub hc1_np)) le_rfl)
  · have hsub_np : (3 - s5) / 2 - t ≤ 0 := sub_nonpos.mpr ht_ge
    have hc2_np : c2 ≤ 0 := by
      rw [hc2_fact]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsub_np)
        h3p_pos
    have hc1_nn : 0 ≤ c1 := by
      have hneg := nonpos_of_mul_nonpos_left
        (hc1_clear ▸ mul_nonpos_of_nonpos_of_nonneg hsub_np hpC1_nn) hden1_pos
      linarith
    have hval_np : c2 * (12 / 25) ^ 2 + c1 * (49 / 100) + c0 ≤ 0 :=
      nonpos_of_mul_nonpos_left (hval_clear ▸ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hsub_np ht_pos.le) hpVal_nn) hden2_pos
    rw [hq_eq]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonpos_left hL0_sq_ge hc2_np)
      (mul_le_mul_of_nonneg_left hL0_ub hc1_nn)) le_rfl).trans hval_np

private lemma golden_log_decomp {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (let φ := (1 + Real.sqrt 5) / 2; let t := 1 - u; let L0 := Real.log φ;
      -Real.log u = L0 - Real.log ((1 - t) * φ) ∧
        Real.log (1 + u) = L0 + Real.log ((2 - t) / φ) ∧
        -Real.log (1 - u) = 2 * L0 + Real.log (1 / (φ ^ 2 * t))) := by
  dsimp only
  set φ := (1 + Real.sqrt 5) / 2; set t := 1 - u; set L0 := Real.log φ
  have hs5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hφ_pos : 0 < φ := by positivity
  have ht_pos : 0 < t := sub_pos.mpr hu1
  have h1t_pos : 0 < 1 - t := by dsimp only [t]; linarith
  have h2t_pos : 0 < 2 - t := by dsimp only [t]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hu_w1 : u = ((1 - t) * φ) / φ := by dsimp only [t]; field_simp; ring
    rw [hu_w1, Real.log_div (by positivity) hφ_pos.ne']; dsimp only [L0, t]; ring
  · have h1u_w2 : 1 + u = φ * ((2 - t) / φ) := by dsimp only [t]; field_simp; ring
    rw [h1u_w2, Real.log_mul hφ_pos.ne' (by positivity)]
  · have ht_u2 : (1 - u)⁻¹ = φ ^ 2 * (1 / (φ ^ 2 * t)) := by dsimp only [t]; field_simp
    rw [← Real.log_inv, ht_u2, Real.log_mul (pow_ne_zero 2 hφ_pos.ne') (by positivity),
      Real.log_pow]
    dsimp only [L0]; ring

private lemma sawin_deriv_num_nonneg_large {u : ℝ} (hu₀ : (Real.sqrt 5 - 1) / 2 ≤ u)
    (ht_ge : 1 / 4 ≤ 1 - u) :
    let X := -Real.log u
    let Y := -Real.log (1 - u)
    let Z := Real.log (1 + u)
    0 ≤ 2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) := by
  intro X Y Z
  set t := 1 - u
  set s5 := Real.sqrt 5
  have hs5_nn : 0 ≤ s5 := Real.sqrt_nonneg 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (2 : ℝ) < s5 := lt_of_pow_lt_pow_left₀ 2 hs5_nn (by rw [hs5_sq]; norm_num)
  have ht_ub0 : t ≤ (3 - s5) / 2 := by dsimp only [t, s5] at *; linarith
  have ht_ub12 : t ≤ 1 / 2 := by linarith
  have ht_pos : 0 < t := by linarith
  have hu_pos : 0 < u := by dsimp only [t, s5] at *; linarith
  have hu_lt1 : u < 1 := by dsimp only [t] at *; linarith
  set φ := (1 + s5) / 2
  obtain ⟨hφ_pos, hφ_sq⟩ : 0 < φ ∧ φ ^ 2 = φ + 1 := goldenRatio_pos_and_sq
  set L0 := Real.log φ
  have hL0_bounds := log_goldenRatio_bounds
  obtain ⟨hX_eq, hZ_eq, hY_eq⟩ := golden_log_decomp hu_pos hu_lt1
  set w1 := (1 - t) * φ; set w2 := (2 - t) / φ; set u2inv := 1 / (φ ^ 2 * t)
  have hw1_ge : 1 ≤ w1 := by
    have h1t : (s5 - 1) / 2 ≤ 1 - t := by dsimp only [t, s5] at *; linarith
    have hprod := mul_le_mul_of_nonneg_right h1t hφ_pos.le
    have hid : ((s5 - 1) / 2) * φ = 1 + 1 / 4 * (s5 ^ 2 - 5) := by dsimp only [φ]; ring
    rw [hid, hs5_sq] at hprod; dsimp only [w1]; linarith
  have hw2_ge : 1 ≤ w2 := by dsimp only [w2]; rw [le_div_iff₀ hφ_pos]; dsimp only [φ]; linarith
  have hu2inv_ge : 1 ≤ u2inv := by
    have hden_pos : 0 < φ ^ 2 * t := by positivity
    dsimp only [u2inv]; rw [le_div_iff₀ hden_pos, one_mul, hφ_sq]
    have hprod := mul_le_mul_of_nonneg_left ht_ub0 (by positivity : 0 ≤ φ + 1)
    have hid : (φ + 1) * ((3 - s5) / 2) = 1 - 1 / 4 * (s5 ^ 2 - 5) := by dsimp only [φ]; ring
    rw [hid, hs5_sq] at hprod; linarith
  set a := -((w1 ^ 2 - 1) / (2 * w1)); set c := -(2 * (w1 - 1) / (w1 + 1))
  set b := 2 * (w2 - 1) / (w2 + 1); set e := 2 * (u2inv - 1) / (u2inv + 1)
  set d := (u2inv ^ 2 - 1) / (2 * u2inv)
  have hX_lb : L0 + a ≤ X := by
    have h := log_le_sq_sub_div_two hw1_ge; dsimp only [X, L0, φ, t, s5, a, w1] at *; linarith
  have hX_ub : X ≤ L0 + c := by
    have h := log_ge_two_mul_sub_div_add hw1_ge; dsimp only [X, L0, φ, t, s5, c, w1] at *; linarith
  have hZ_lb : L0 + b ≤ Z := by
    have h := log_ge_two_mul_sub_div_add hw2_ge; dsimp only [Z, L0, φ, t, s5, b, w2] at *; linarith
  have hY_lb : 2 * L0 + e ≤ Y := by
    have h := log_ge_two_mul_sub_div_add hu2inv_ge
    dsimp only [Y, L0, φ, t, s5, e, u2inv] at *; linarith
  have hY_ub : Y ≤ 2 * L0 + d := by
    have h := log_le_sq_sub_div_two hu2inv_ge
    dsimp only [Y, L0, φ, t, s5, d, u2inv] at *; linarith
  have hX_nn : 0 ≤ X := by
    have hlog := Real.log_nonpos hu_pos.le hu_lt1.le; dsimp only [X]; linarith
  have hL0_lb : 12 / 25 ≤ L0 := hL0_bounds.1
  have hb_nn : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have he_nn : 0 ≤ e := div_nonneg (by linarith) (by positivity)
  have hZ_lb_nn : 0 ≤ L0 + b := by linarith
  have hY_nn : 0 ≤ Y := (by linarith : 0 ≤ 2 * L0 + e).trans hY_lb
  have hXZ : (L0 + a) * (L0 + b) ≤ X * Z :=
    (mul_le_mul_of_nonneg_right hX_lb hZ_lb_nn).trans (mul_le_mul_of_nonneg_left hZ_lb hX_nn)
  have hXY : X * Y ≤ (L0 + c) * (2 * L0 + d) := mul_le_mul hX_ub hY_ub hY_nn (hX_nn.trans hX_ub)
  have hYY : Y ^ 2 ≤ (2 * L0 + d) ^ 2 := sq_le_sq' (by linarith) hY_ub
  have hYZ : (2 * L0 + e) * (L0 + b) ≤ Y * Z := mul_le_mul hY_lb hZ_lb hZ_lb_nn hY_nn
  have hquad_le : goldenQuad t L0 ≤
      2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) := by
    rw [show 2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) =
      2 * (1 - t) * (X * Z) - 2 * t * (1 - t) * (X * Y) - t ^ 2 * Y ^ 2 + t ^ 2 * (Y * Z) by
      dsimp only [t]; ring]
    dsimp only [goldenQuad, s5, φ, w1, w2, u2inv, a, c, b, e, d] at *
    have h1t_nn : 0 ≤ 1 - t := by linarith
    have h1 := mul_le_mul_of_nonneg_left hXZ (show 0 ≤ 2 * (1 - t) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hXY (show 0 ≤ 2 * t * (1 - t) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hYY (sq_nonneg t)
    have h4 := mul_le_mul_of_nonneg_left hYZ (sq_nonneg t)
    linarith
  exact ((goldenQuad_sign ht_ge ht_ub12 hL0_bounds.1 hL0_bounds.2).1 ht_ub0).trans hquad_le

private lemma sawin_deriv_num_nonpos_large {u : ℝ} (hu_ge : 1 / 2 ≤ u)
    (hu₀ : u ≤ (Real.sqrt 5 - 1) / 2) :
    let X := -Real.log u
    let Y := -Real.log (1 - u)
    let Z := Real.log (1 + u)
    2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) ≤ 0 := by
  intro X Y Z
  set t := 1 - u; set s5 := Real.sqrt 5
  have hs5_nn : 0 ≤ s5 := Real.sqrt_nonneg 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_lt : s5 < 12 / 5 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hs5_sq]; norm_num)
  have ht_lb0 : (3 - s5) / 2 ≤ t := by dsimp only [t, s5] at *; linarith
  have ht_ge14 : 1 / 4 ≤ t := by linarith
  have ht_ub12 : t ≤ 1 / 2 := by dsimp only [t]; linarith
  have ht_pos : 0 < t := by linarith
  have hu_pos : 0 < u := by linarith
  have hu_lt1 : u < 1 := by dsimp only [t] at *; linarith
  set φ := (1 + s5) / 2
  obtain ⟨hφ_pos, hφ_sq⟩ : 0 < φ ∧ φ ^ 2 = φ + 1 := goldenRatio_pos_and_sq
  set L0 := Real.log φ
  have hL0_bounds := log_goldenRatio_bounds
  obtain ⟨hX_eq, hZ_eq, hY_eq⟩ := golden_log_decomp hu_pos hu_lt1
  set w1 := (1 - t) * φ; set w2 := (2 - t) / φ; set u2inv := 1 / (φ ^ 2 * t)
  have h1t_pos : 0 < 1 - t := by linarith
  have h2t_pos : 0 < 2 - t := by linarith
  have hw1_pos : 0 < w1 := by positivity
  have hw1_le : w1 ≤ 1 := by
    have h1t : 1 - t ≤ (s5 - 1) / 2 := by dsimp only [t, s5] at *; linarith
    have hprod := mul_le_mul_of_nonneg_right h1t hφ_pos.le
    have hid : ((s5 - 1) / 2) * φ = 1 + 1 / 4 * (s5 ^ 2 - 5) := by dsimp only [φ]; ring
    rw [hid, hs5_sq] at hprod; dsimp only [w1]; linarith
  have hw2_pos : 0 < w2 := by positivity
  have hw2_le : w2 ≤ 1 := by dsimp only [w2]; rw [div_le_one hφ_pos]; dsimp only [φ]; linarith
  have hu2inv_pos : 0 < u2inv := by positivity
  have hu2inv_le : u2inv ≤ 1 := by
    have hden_pos : 0 < φ ^ 2 * t := by positivity
    dsimp only [u2inv]; rw [div_le_one hden_pos, hφ_sq]
    have hprod := mul_le_mul_of_nonneg_left ht_lb0 (by positivity : 0 ≤ φ + 1)
    have hid : (φ + 1) * ((3 - s5) / 2) = 1 - 1 / 4 * (s5 ^ 2 - 5) := by dsimp only [φ]; ring
    rw [hid, hs5_sq] at hprod; linarith
  set a := -((w1 ^ 2 - 1) / (2 * w1)); set c := -(2 * (w1 - 1) / (w1 + 1))
  set b := 2 * (w2 - 1) / (w2 + 1); set e := 2 * (u2inv - 1) / (u2inv + 1)
  set d := (u2inv ^ 2 - 1) / (2 * u2inv)
  have hX_lb : L0 + c ≤ X := by
    have h := log_le_two_mul_sub_div_add_of_le_one hw1_pos hw1_le
    dsimp only [X, L0, φ, t, s5, c, w1] at *; linarith
  have hX_ub : X ≤ L0 + a := by
    have h := sq_sub_div_two_le_log_of_le_one hw1_pos hw1_le
    dsimp only [X, L0, φ, t, s5, a, w1] at *; linarith
  have hZ_ub : Z ≤ L0 + b := by
    have h := log_le_two_mul_sub_div_add_of_le_one hw2_pos hw2_le
    dsimp only [Z, L0, φ, t, s5, b, w2] at *; linarith
  have hY_lb : 2 * L0 + d ≤ Y := by
    have h := sq_sub_div_two_le_log_of_le_one hu2inv_pos hu2inv_le
    dsimp only [Y, L0, φ, t, s5, d, u2inv] at *; linarith
  have hY_ub : Y ≤ 2 * L0 + e := by
    have h := log_le_two_mul_sub_div_add_of_le_one hu2inv_pos hu2inv_le
    dsimp only [Y, L0, φ, t, s5, e, u2inv] at *; linarith
  have hL0_lb : 12 / 25 ≤ L0 := hL0_bounds.1
  have hc_nn : 0 ≤ c :=
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hX_nn : 0 ≤ X := (by linarith : 0 ≤ L0 + c).trans hX_lb
  have hZ_nn : 0 ≤ Z := Real.log_nonneg (by linarith)
  have hY_lb_nn : 0 ≤ 2 * L0 + d := by
    have hu2inv_ge : (20 : ℝ) / 27 ≤ u2inv := by
      have hden_pos : 0 < φ ^ 2 * t := by positivity
      dsimp only [u2inv]; rw [le_div_iff₀ hden_pos, hφ_sq]
      have hphi1 : φ + 1 ≤ 27 / 10 := by dsimp only [φ]; linarith
      nlinarith
    have hd_ge : -(1 : ℝ) / 2 ≤ d := by
      dsimp only [d]; rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hY_nn : 0 ≤ Y := hY_lb_nn.trans hY_lb
  have hXZ : X * Z ≤ (L0 + a) * (L0 + b) :=
    (mul_le_mul_of_nonneg_right hX_ub hZ_nn).trans
      (mul_le_mul_of_nonneg_left hZ_ub (hX_nn.trans hX_ub))
  have hXY : (L0 + c) * (2 * L0 + d) ≤ X * Y := mul_le_mul hX_lb hY_lb hY_lb_nn hX_nn
  have hYY : (2 * L0 + d) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hY_lb_nn hY_lb 2
  have hYZ : Y * Z ≤ (2 * L0 + e) * (L0 + b) := mul_le_mul hY_ub hZ_ub hZ_nn (hY_nn.trans hY_ub)
  have hquad_ge : 2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) ≤
      goldenQuad t L0 := by
    rw [show 2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) =
      2 * (1 - t) * (X * Z) - 2 * t * (1 - t) * (X * Y) - t ^ 2 * Y ^ 2 + t ^ 2 * (Y * Z) by
      dsimp only [t]; ring]
    dsimp only [goldenQuad, s5, φ, w1, w2, u2inv, a, c, b, e, d] at *
    have h1t_nn : 0 ≤ 1 - t := by linarith
    have h1 := mul_le_mul_of_nonneg_left hXZ (show 0 ≤ 2 * (1 - t) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hXY (show 0 ≤ 2 * t * (1 - t) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hYY (sq_nonneg t)
    have h4 := mul_le_mul_of_nonneg_left hYZ (sq_nonneg t)
    linarith
  exact hquad_ge.trans ((goldenQuad_sign ht_ge14 ht_ub12 hL0_bounds.1 hL0_bounds.2).2 ht_lb0)

/-- Nonnegativity of the derivative numerator
$2 u X (Z - (1 - u) Y) + (1 - u)^2 Y (Z - Y)$ on $[\frac{\sqrt{5} - 1}{2}, 1)$, where
$X = -\log u$, $Y = -\log(1 - u)$, and $Z = \log(1 + u)$. -/
theorem sawin_deriv_num_nonneg {u : ℝ} (hu₀ : (Real.sqrt 5 - 1) / 2 ≤ u) (hu₁ : u < 1) :
    let X := -Real.log u
    let Y := -Real.log (1 - u)
    let Z := Real.log (1 + u)
    0 ≤ 2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) := by
  by_cases ht : 1 - u ≤ 1 / 4
  · exact sawin_deriv_num_nonneg_small hu₁ ht
  · exact sawin_deriv_num_nonneg_large hu₀ (le_of_not_ge ht)

/-- Nonpositivity of the derivative numerator
$2 u X (Z - (1 - u) Y) + (1 - u)^2 Y (Z - Y)$ on $(0, \frac{\sqrt{5} - 1}{2}]$, where
$X = -\log u$, $Y = -\log(1 - u)$, and $Z = \log(1 + u)$. -/
theorem sawin_deriv_num_nonpos {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ (Real.sqrt 5 - 1) / 2) :
    let X := -Real.log u
    let Y := -Real.log (1 - u)
    let Z := Real.log (1 + u)
    2 * u * X * (Z - (1 - u) * Y) + (1 - u) ^ 2 * Y * (Z - Y) ≤ 0 := by
  by_cases hu : u ≤ 1 / 2
  · exact sawin_deriv_num_nonpos_small hu₀ hu
  · exact sawin_deriv_num_nonpos_large (le_of_not_ge hu) hu₁

/-! ### Piecewise monotonicity and minimum of `binEntropy (u ^ 2) / (u * binEntropy u)` -/

private lemma inv_goldenRatio_bounds :
    0 < (Real.sqrt 5 - 1) / 2 ∧ (Real.sqrt 5 - 1) / 2 < 1 := by
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt : (2 : ℝ) < Real.sqrt 5 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) (by rw [hs5_sq]; norm_num)
  have hs5_lt : Real.sqrt 5 < 3 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hs5_sq]; norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma binEntropy_eq_neg_mul_log (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring

private lemma hasDerivAt_binEntropy_sq_div_mul_binEntropy {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let X := -Real.log x
    let Y := -Real.log (1 - x)
    let Z := Real.log (1 + x)
    HasDerivAt (fun y : ℝ ↦ Real.binEntropy (y ^ 2) / (y * Real.binEntropy y))
      ((2 * x * X * (Z - (1 - x) * Y) + (1 - x) ^ 2 * Y * (Z - Y)) /
        (x * Real.binEntropy x) ^ 2) x := by
  intro X Y Z
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1px_pos : 0 < 1 + x := by linarith
  have hlog1 : Real.log (1 - x ^ 2) = Z - Y := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.log_mul h1x_pos.ne' h1px_pos.ne']
    dsimp only [Y, Z]; ring
  have hlog2 : Real.log (x ^ 2) = -2 * X := by rw [Real.log_pow]; dsimp only [X]; ring
  have hN : HasDerivAt (fun y : ℝ ↦ Real.binEntropy (y ^ 2)) (2 * x * (2 * X + Z - Y)) x := by
    have hcomp := HasDerivAt.comp (h := fun y : ℝ ↦ y ^ 2) x
      (Real.hasDerivAt_binEntropy hx2_pos.ne' hx2_lt1.ne) (hasDerivAt_pow 2 x)
    exact hcomp.congr_deriv (by rw [hlog1, hlog2]; ring)
  have hH : Real.binEntropy x = x * X + (1 - x) * Y := by
    rw [binEntropy_eq_neg_mul_log]; dsimp only [X, Y]; ring
  have hH2 : Real.binEntropy (x ^ 2) = 2 * x ^ 2 * X + (1 - x ^ 2) * (Y - Z) := by
    rw [binEntropy_eq_neg_mul_log, hlog1, hlog2]; ring
  have hD : HasDerivAt (fun y : ℝ ↦ y * Real.binEntropy y)
      (2 * x * X + (1 - 2 * x) * Y) x := by
    have hmul := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_binEntropy hx0.ne' hx1.ne)
    exact hmul.congr_deriv (by rw [hH]; dsimp only [X, Y]; ring)
  have hD_ne : x * Real.binEntropy x ≠ 0 :=
    mul_ne_zero hx0.ne' (Real.binEntropy_pos hx0 hx1).ne'
  refine (hN.fun_div hD hD_ne).congr_deriv ?_
  have hnum : 2 * x * (2 * X + Z - Y) * (x * Real.binEntropy x) -
      Real.binEntropy (x ^ 2) * (2 * x * X + (1 - 2 * x) * Y) =
      2 * x * X * (Z - (1 - x) * Y) + (1 - x) ^ 2 * Y * (Z - Y) := by
    rw [hH, hH2]; ring
  rw [hnum]

/-- For $\frac{\sqrt{5} - 1}{2} \le r \le u < 1$,
$\frac{\mathrm{binEntropy}(r^2)}{r\,\mathrm{binEntropy}(r)} \le
\frac{\mathrm{binEntropy}(u^2)}{u\,\mathrm{binEntropy}(u)}$. -/
theorem binEntropy_sq_div_mul_binEntropy_monoOn {r u : ℝ}
    (hr : (Real.sqrt 5 - 1) / 2 ≤ r) (hru : r ≤ u) (hu : u < 1) :
    Real.binEntropy (r ^ 2) / (r * Real.binEntropy r) ≤
      Real.binEntropy (u ^ 2) / (u * Real.binEntropy u) := by
  set a : ℝ := (Real.sqrt 5 - 1) / 2
  have ha0 : 0 < a := inv_goldenRatio_bounds.1
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.binEntropy (x ^ 2) / (x * Real.binEntropy x))
      (Ico a 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico a 1) ?_ ?_ ?_
    · refine ContinuousOn.div (Real.binEntropy_continuous.comp (continuous_pow 2)).continuousOn
        (continuous_id.mul Real.binEntropy_continuous).continuousOn fun x hx ↦ ?_
      have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
      exact mul_ne_zero hx0.ne' (Real.binEntropy_pos hx0 hx.2).ne'
    · intro x hx
      rw [interior_Ico] at hx
      exact (hasDerivAt_binEntropy_sq_div_mul_binEntropy (lt_trans ha0 hx.1)
        hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hasDerivAt_binEntropy_sq_div_mul_binEntropy (lt_trans ha0 hx.1) hx.2).deriv]
      exact div_nonneg (sawin_deriv_num_nonneg hx.1.le hx.2) (sq_nonneg _)
  exact hmono ⟨hr, hru.trans_lt hu⟩ ⟨hr.trans hru, hu⟩ hru

/-- For $0 < r \le u \le \frac{\sqrt{5} - 1}{2}$,
$\frac{\mathrm{binEntropy}(u^2)}{u\,\mathrm{binEntropy}(u)} \le
\frac{\mathrm{binEntropy}(r^2)}{r\,\mathrm{binEntropy}(r)}$. -/
theorem binEntropy_sq_div_mul_binEntropy_antiOn {r u : ℝ}
    (hr : 0 < r) (hru : r ≤ u) (hu : u ≤ (Real.sqrt 5 - 1) / 2) :
    Real.binEntropy (u ^ 2) / (u * Real.binEntropy u) ≤
      Real.binEntropy (r ^ 2) / (r * Real.binEntropy r) := by
  set a : ℝ := (Real.sqrt 5 - 1) / 2
  have ha1 : a < 1 := inv_goldenRatio_bounds.2
  have hanti : AntitoneOn (fun x : ℝ ↦ Real.binEntropy (x ^ 2) / (x * Real.binEntropy x))
      (Ioc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 a) ?_ ?_ ?_
    · refine ContinuousOn.div (Real.binEntropy_continuous.comp (continuous_pow 2)).continuousOn
        (continuous_id.mul Real.binEntropy_continuous).continuousOn fun x hx ↦
        mul_ne_zero hx.1.ne' (Real.binEntropy_pos hx.1 (hx.2.trans_lt ha1)).ne'
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hasDerivAt_binEntropy_sq_div_mul_binEntropy hx.1
        (lt_trans hx.2 ha1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_binEntropy_sq_div_mul_binEntropy hx.1 (lt_trans hx.2 ha1)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sawin_deriv_num_nonpos hx.1 hx.2.le) (sq_nonneg _)
  exact hanti ⟨hr, hru.trans hu⟩ ⟨hr.trans_le hru, hu⟩ hru

/-- Global golden-ratio inequality for squared arguments of binary entropy: for $u \in [0, 1]$,
$\frac{1 + \sqrt{5}}{2} u\,\mathrm{binEntropy}(u) \le \mathrm{binEntropy}(u^2)$. -/
theorem binEntropy_sq_ge_goldenRatio_mul_binEntropy {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    ((1 + Real.sqrt 5) / 2) * u * Real.binEntropy u ≤ Real.binEntropy (u ^ 2) := by
  obtain rfl | hu₀ := hu₀.eq_or_lt
  · simp
  obtain rfl | hu₁ := hu₁.eq_or_lt
  · simp
  set a : ℝ := (Real.sqrt 5 - 1) / 2
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨ha0, ha1⟩ := inv_goldenRatio_bounds
  have ha_sq : a ^ 2 = 1 - a := by
    dsimp only [a]
    calc ((Real.sqrt 5 - 1) / 2) ^ 2
        = 1 - (Real.sqrt 5 - 1) / 2 + 1 / 4 * ((Real.sqrt 5) ^ 2 - 5) := by ring
      _ = 1 - (Real.sqrt 5 - 1) / 2 := by rw [hs5_sq]; ring
  have ha_val : Real.binEntropy (a ^ 2) / (a * Real.binEntropy a) = (1 + Real.sqrt 5) / 2 := by
    have hHa_ne : Real.binEntropy a ≠ 0 := (Real.binEntropy_pos ha0 ha1).ne'
    have ha_ne : a ≠ 0 := ha0.ne'
    rw [ha_sq, Real.binEntropy_one_sub]
    have hdiv : Real.binEntropy a / (a * Real.binEntropy a) = 1 / a := by field_simp
    rw [hdiv, div_eq_div_iff ha_ne (by norm_num)]
    dsimp only [a]
    calc 1 * 2 = (1 + Real.sqrt 5) * ((Real.sqrt 5 - 1) / 2) -
        1 / 2 * ((Real.sqrt 5) ^ 2 - 5) := by ring
      _ = (1 + Real.sqrt 5) * ((Real.sqrt 5 - 1) / 2) := by rw [hs5_sq]; ring
  have hratio : (1 + Real.sqrt 5) / 2 ≤ Real.binEntropy (u ^ 2) / (u * Real.binEntropy u) := by
    rw [← ha_val]
    rcases le_total u a with hua | hau
    · exact binEntropy_sq_div_mul_binEntropy_antiOn hu₀ hua le_rfl
    · exact binEntropy_sq_div_mul_binEntropy_monoOn le_rfl hau hu₁
  rw [le_div_iff₀ (mul_pos hu₀ (Real.binEntropy_pos hu₀ hu₁))] at hratio
  linarith

/-! ### Boppana's log-exponential concavity and two-variable product entropy bounds -/

private lemma concaveOn_exp_mul_binEntropy_exp_neg :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun w : ℝ ↦ Real.exp w * Real.binEntropy (Real.exp (-w))) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0)
    (f' := fun w : ℝ ↦ -Real.exp w * Real.log (1 - Real.exp (-w)))
    (f'' := fun w : ℝ ↦ -Real.exp w * Real.log (1 - Real.exp (-w)) - 1 / (1 - Real.exp (-w)))
    ?_ ?_ ?_ ?_
  · exact (Real.continuous_exp.mul
      (Real.binEntropy_continuous.comp (Real.continuous_exp.comp continuous_neg))).continuousOn
  · intro w hw
    rw [interior_Ici] at hw
    set t := Real.exp (-w)
    have ht0 : 0 < t := Real.exp_pos (-w)
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hw])
    have hneg_exp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-t) w :=
      ((hasDerivAt_neg w).exp).congr_deriv (by dsimp only [t]; ring)
    have hbin : HasDerivAt (fun z : ℝ ↦ Real.binEntropy (Real.exp (-z)))
        ((Real.log (1 - t) - Real.log t) * (-t)) w :=
      HasDerivAt.comp (h := fun z : ℝ ↦ Real.exp (-z)) w
        (Real.hasDerivAt_binEntropy ht0.ne' ht1.ne) hneg_exp
    refine (((Real.hasDerivAt_exp w).fun_mul hbin).congr_deriv ?_).hasDerivWithinAt
    rw [binEntropy_eq_neg_mul_log t]; ring
  · intro w hw
    rw [interior_Ici] at hw
    set t := Real.exp (-w)
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hw])
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hexp_mul : Real.exp w * t = 1 := by
      dsimp only [t]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1sub : HasDerivAt (fun z : ℝ ↦ 1 - Real.exp (-z)) t w :=
      (((hasDerivAt_neg w).exp).const_sub 1).congr_deriv (by dsimp only [t]; ring)
    refine (((Real.hasDerivAt_exp w).neg.fun_mul (h1sub.log h1t_pos.ne')).congr_deriv
      ?_).hasDerivWithinAt
    calc -Real.exp w * Real.log (1 - t) + -Real.exp w * (t / (1 - t))
        = -Real.exp w * Real.log (1 - t) - (Real.exp w * t) / (1 - t) := by ring
      _ = -Real.exp w * Real.log (1 - t) - 1 / (1 - t) := by rw [hexp_mul]
  · intro w hw
    rw [interior_Ici] at hw
    set t := Real.exp (-w)
    have ht0 : 0 < t := Real.exp_pos (-w)
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp hw])
    set s := 1 - t
    have hs0 : 0 < s := sub_pos.mpr ht1
    have hs1 : s < 1 := by dsimp only [s]; linarith
    have hexp_mul : Real.exp w * t = 1 := by
      dsimp only [t]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul_log : 0 < s * Real.log s + (1 - s) := by
      have h := Real.self_sub_one_lt_mul_log hs0.le hs1.ne; linarith
    have hid : -Real.exp w * Real.log s - 1 / s =
        -(Real.exp w * (s * Real.log s + (1 - s)) / s) := by
      have hs_ne : s ≠ 0 := hs0.ne'
      rw [show 1 - s = t by dsimp only [s]; ring, ← hexp_mul]
      field_simp; ring
    change -Real.exp w * Real.log s - 1 / s ≤ 0
    rw [hid]
    have hpos : 0 < Real.exp w * (s * Real.log s + (1 - s)) / s := by positivity
    linarith

/-- Boppana's symmetric geometric-mean inequality for binary entropy: for $x, y \in [0, 1]$,
$x\,\mathrm{binEntropy}(y) + y\,\mathrm{binEntropy}(x) \le
2 \sqrt{xy}\,\mathrm{binEntropy}(\sqrt{xy})$. -/
theorem mul_binEntropy_add_mul_binEntropy_le {x y : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    x * Real.binEntropy y + y * Real.binEntropy x ≤
      2 * Real.sqrt (x * y) * Real.binEntropy (Real.sqrt (x * y)) := by
  obtain rfl | hx₀ := hx₀.eq_or_lt
  · simp
  obtain rfl | hy₀ := hy₀.eq_or_lt
  · simp
  set a := -Real.log x; set b := -Real.log y
  have ha : a ∈ Ici (0 : ℝ) := by
    rw [mem_Ici]; have h := Real.log_nonpos hx₀.le hx₁; dsimp only [a]; linarith
  have hb : b ∈ Ici (0 : ℝ) := by
    rw [mem_Ici]; have h := Real.log_nonpos hy₀.le hy₁; dsimp only [b]; linarith
  have hconc := concaveOn_exp_mul_binEntropy_exp_neg.2 ha hb
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hconc
  set u := Real.sqrt (x * y)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos hx₀ hy₀)
  have hu_sq : u ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx₀.le hy₀.le)
  have hexp_na : Real.exp (-a) = x := by dsimp only [a]; rw [neg_neg, Real.exp_log hx₀]
  have hexp_a : Real.exp a = x⁻¹ := by dsimp only [a]; rw [Real.exp_neg, Real.exp_log hx₀]
  have hexp_nb : Real.exp (-b) = y := by dsimp only [b]; rw [neg_neg, Real.exp_log hy₀]
  have hexp_b : Real.exp b = y⁻¹ := by dsimp only [b]; rw [Real.exp_neg, Real.exp_log hy₀]
  have hmid : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = -Real.log u := by
    have hlog_u : 2 * Real.log u = Real.log x + Real.log y := by
      have hp := Real.log_pow u 2
      rw [hu_sq, Real.log_mul hx₀.ne' hy₀.ne'] at hp
      norm_num at hp; exact hp.symm
    dsimp only [a, b]; linarith
  have hexp_nmid : Real.exp (-((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b)) = u := by
    rw [hmid, neg_neg, Real.exp_log hu_pos]
  have hexp_mid : Real.exp ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) = u⁻¹ := by
    rw [hmid, Real.exp_neg, Real.exp_log hu_pos]
  rw [hexp_a, hexp_na, hexp_b, hexp_nb, hexp_mid, hexp_nmid] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc (show 0 ≤ 2 * (x * y) by positivity)
  have hlhs : 2 * (x * y) * (1 / 2 * (x⁻¹ * Real.binEntropy x) +
      1 / 2 * (y⁻¹ * Real.binEntropy y)) =
      x * Real.binEntropy y + y * Real.binEntropy x := by
    have hx_ne : x ≠ 0 := hx₀.ne'; have hy_ne : y ≠ 0 := hy₀.ne'; field_simp; ring
  have hrhs : 2 * (x * y) * (u⁻¹ * Real.binEntropy u) = 2 * u * Real.binEntropy u := by
    have hu_ne : u ≠ 0 := hu_pos.ne'; rw [← hu_sq]; field_simp
  rwa [hlhs, hrhs] at hmul

/-- Boppana's golden-ratio product inequality for binary entropy: for $x, y \in [0, 1]$,
$\frac{1 + \sqrt{5}}{4}\bigl(x\,\mathrm{binEntropy}(y) + y\,\mathrm{binEntropy}(x)\bigr) \le
\mathrm{binEntropy}(xy)$. -/
theorem boppana_binEntropy_mul_ge {x y : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    ((1 + Real.sqrt 5) / 4) * (x * Real.binEntropy y + y * Real.binEntropy x) ≤
      Real.binEntropy (x * y) := by
  set u := Real.sqrt (x * y)
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg (x * y)
  have hu₁ : u ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have hu_sq : u ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx₀ hy₀)
  have h1 := mul_binEntropy_add_mul_binEntropy_le hx₀ hx₁ hy₀ hy₁
  have h2 := binEntropy_sq_ge_goldenRatio_mul_binEntropy hu₀ hu₁
  rw [hu_sq] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 + Real.sqrt 5) / 4 by positivity)
  exact h3.trans ((show ((1 + Real.sqrt 5) / 4) * (2 * u * Real.binEntropy u) =
    ((1 + Real.sqrt 5) / 2) * u * Real.binEntropy u by ring).trans_le h2)

end InformationTheory

end
