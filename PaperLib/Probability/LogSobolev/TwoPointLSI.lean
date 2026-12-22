module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Point and Two-Valued Complete-Graph Logarithmic Sobolev Inequalities

We establish the one-dimensional calculus and three-coordinate majorization inequalities underlying
the Diaconis–Saloff-Coste logarithmic Sobolev inequality on finite complete graphs $K_q$:

1. `ProbabilityTheory.three_coord_entropy_improve`: moving three ordered nonnegative coordinates
   $0 \le x_3 < x_2 \le x_1$ along the intersection of the hyperplane $\sum x_i = S$ and sphere
   $\sum x_i^2 = Q$ to $(a', b', b')$ with $0 < b' < a'$ strictly increases
   $\sum x_i^2 \log(x_i^2)$.
2. `ProbabilityTheory.twoPoint_logSobolev`: the sharp two-point ($q = 2$) logarithmic Sobolev
   inequality $\frac{1}{2}(a^2 \log(a^2) + b^2 \log(b^2)) \le \frac{1}{2}(a - b)^2$ for
   $a, b \ge 0$ with $a^2 + b^2 = 2$.
3. `ProbabilityTheory.twoValued_logSobolev`: the sharp two-valued ($q \ge 3$, $r = q - 1 > 1$)
   logarithmic Sobolev inequality on $K_q$.

## Main declarations

* `ProbabilityTheory.three_coord_entropy_improve`: strict entropy increase under three-coordinate
  circle-arc equalization.
* `ProbabilityTheory.twoPoint_logSobolev`: sharp two-point ($q = 2$) logarithmic Sobolev inequality.
* `ProbabilityTheory.twoValued_logSobolev`: sharp two-valued ($q \ge 3$) logarithmic Sobolev
  inequality.

## References

* Daniel M. Pellegrino, Anselmo Raposo Junior, *Subexponential Bohnenblust-Hille Inequalities on
  Finite Cyclic Groups*, arXiv:2608.05366 (2026) (source licensed under CC BY 4.0).
-/

open Filter Real Set
open scoped Topology

namespace ProbabilityTheory

private noncomputable def sqLogSq (x : ℝ) : ℝ :=
  x ^ 2 * Real.log (x ^ 2)

private lemma continuous_sqLogSq : Continuous sqLogSq := by
  have h : sqLogSq = fun x : ℝ ↦ x ^ 2 * Real.log (x ^ 2) := rfl
  rw [h]
  exact Real.continuous_mul_log.comp (continuous_pow 2)

private lemma hasDerivAt_sqLogSq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sqLogSq (4 * x * Real.log x + 2 * x) x := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2)) ((2 * x) / x ^ 2) x :=
    HasDerivAt.log h1 hx2
  have hmul : HasDerivAt sqLogSq (2 * x * Real.log (x ^ 2) + x ^ 2 * ((2 * x) / x ^ 2)) x :=
    h1.mul h2
  convert hmul using 1
  rw [Real.log_pow]
  field_simp [hx]
  ring

private lemma strictMonoOn_id_mul_log_div_sub_one :
    StrictMonoOn (fun u : ℝ ↦ u * Real.log u / (u - 1)) (Ioi 1) := by
  let g : ℝ → ℝ := fun u ↦ u * Real.log u / (u - 1)
  have hcont : ContinuousOn g (Ioi 1) := by
    refine ContinuousOn.div Real.continuous_mul_log.continuousOn
      (continuous_id.sub continuous_const).continuousOn ?_
    intro u hu; exact sub_ne_zero.mpr (ne_of_gt hu)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 1) hcont fun u hu ↦ ?_
  rw [isOpen_Ioi.interior_eq] at hu
  have hu' : 1 < u := hu
  have hu0 : u ≠ 0 := by linarith
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu'.ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log u + 1) u :=
    Real.hasDerivAt_mul_log hu0
  have hden : HasDerivAt (fun t : ℝ ↦ t - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have hg : HasDerivAt g (((Real.log u + 1) * (u - 1) - u * Real.log u * 1) / (u - 1) ^ 2) u :=
    hnum.div hden hu1
  rw [hg.deriv]
  have hlog : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos (by linarith) hu'.ne'
  have htop : 0 < (Real.log u + 1) * (u - 1) - u * Real.log u * 1 := by linarith
  have hbot : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero hu1
  exact div_pos htop hbot

private lemma three_coord_entropy_improve_aux {x₁ x₂ x₃ : ℝ}
    (hx₃ : 0 ≤ x₃) (hx₃₂ : x₃ < x₂) (hx₂₁ : x₂ ≤ x₁) :
    ∃ a' b' : ℝ, 0 < b' ∧ b' < a' ∧
      a' + 2 * b' = x₁ + x₂ + x₃ ∧
      a' ^ 2 + 2 * b' ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 ∧
      sqLogSq x₁ + sqLogSq x₂ + sqLogSq x₃ < sqLogSq a' + 2 * sqLogSq b' := by
  set S : ℝ := x₁ + x₂ + x₃
  set Q : ℝ := x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2
  have h3Q : 0 < 3 * Q - S ^ 2 := by
    have hid : 3 * Q - S ^ 2 = (x₁ - x₂) ^ 2 + (x₂ - x₃) ^ 2 + (x₁ - x₃) ^ 2 := by
      dsimp [S, Q]; ring
    rw [hid]
    have hpos : 0 < (x₂ - x₃) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx₃₂)
    linarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃)]
  set D₀ : ℝ := (3 * Q - S ^ 2) / 2
  have hD₀ : 0 < D₀ := half_pos h3Q
  set r : ℝ := Real.sqrt D₀
  have hr : 0 < r := Real.sqrt_pos.mpr hD₀
  have hr_sq : r ^ 2 = D₀ := Real.sq_sqrt hD₀.le
  set b' : ℝ := (S - r) / 3
  set a' : ℝ := (S + 2 * r) / 3
  have hb'_gt : x₃ < b' := by
    have hu : 0 < (x₁ - x₃) + (x₂ - x₃) := by linarith
    have hdiff : r ^ 2 < ((x₁ - x₃) + (x₂ - x₃)) ^ 2 := by
      rw [hr_sq]
      have hid : ((x₁ - x₃) + (x₂ - x₃)) ^ 2 - D₀ = 3 * (x₁ - x₃) * (x₂ - x₃) := by
        dsimp [D₀, S, Q]; ring
      have h13 : 0 < x₁ - x₃ := by linarith
      have h23 : 0 < x₂ - x₃ := by linarith
      have hprod : 0 < 3 * (x₁ - x₃) * (x₂ - x₃) := by positivity
      linarith
    have hr_lt : r < (x₁ - x₃) + (x₂ - x₃) := by nlinarith
    dsimp [b', S]
    linarith
  have hb'_pos : 0 < b' := lt_of_le_of_lt hx₃ hb'_gt
  have hba' : b' < a' := by dsimp [a', b']; linarith
  have hsum : a' + 2 * b' = x₁ + x₂ + x₃ := by dsimp [a', b', S]; ring
  have hsq : a' ^ 2 + 2 * b' ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 := by
    have hid : a' ^ 2 + 2 * b' ^ 2 = (S ^ 2 + 2 * r ^ 2) / 3 := by dsimp [a', b']; ring
    rw [hid, hr_sq]
    dsimp [D₀, Q]
    ring
  have hx₃_bound : 3 * (b' - x₃) ≤ r := by
    have h4r : ((x₁ - x₃) + (x₂ - x₃)) ^ 2 ≤ (2 * r) ^ 2 := by
      have hsq4 : (2 * r) ^ 2 = 4 * D₀ := by linear_combination 4 * hr_sq
      rw [hsq4]
      have hid : 4 * D₀ - ((x₁ - x₃) + (x₂ - x₃)) ^ 2 = 3 * (x₁ - x₂) ^ 2 := by
        dsimp [D₀, S, Q]; ring
      linarith [sq_nonneg (x₁ - x₂)]
    have hu : 0 < (x₁ - x₃) + (x₂ - x₃) := by linarith
    have h2r : (x₁ - x₃) + (x₂ - x₃) ≤ 2 * r := by nlinarith
    dsimp [b', S]
    linarith
  let Δ : ℝ → ℝ := fun y ↦ 2 * Q - S ^ 2 + 2 * S * y - 3 * y ^ 2
  have hΔ_fact (y : ℝ) : Δ y = (r - 3 * (b' - y)) * (r + (b' - y)) := by
    have hid : (r - 3 * (b' - y)) * (r + (b' - y)) =
        (4 * r ^ 2 - S ^ 2) / 3 + 2 * S * y - 3 * y ^ 2 := by
      dsimp [b']; ring
    rw [hid, hr_sq]
    dsimp [Δ, D₀]
    ring
  have hΔ_pos {y : ℝ} (hy1 : x₃ < y) (hy2 : y < b') : 0 < Δ y := by
    rw [hΔ_fact]
    have ht0 : 0 < b' - y := sub_pos.mpr hy2
    have ht1 : 3 * (b' - y) < r := by linarith
    have h1 : 0 < r - 3 * (b' - y) := sub_pos.mpr ht1
    have h2 : 0 < r + (b' - y) := by linarith
    positivity
  have hΔ_x₃ : Δ x₃ = (x₁ - x₂) ^ 2 := by dsimp [Δ, S, Q]; ring
  have hΔ_b' : Δ b' = r ^ 2 := by rw [hΔ_fact]; ring
  let y₁ : ℝ → ℝ := fun y ↦ (S - y + Real.sqrt (Δ y)) / 2
  let y₂ : ℝ → ℝ := fun y ↦ (S - y - Real.sqrt (Δ y)) / 2
  let Φ : ℝ → ℝ := fun y ↦ sqLogSq (y₁ y) + sqLogSq (y₂ y) + sqLogSq y
  have hy₁_x₃ : y₁ x₃ = x₁ := by
    dsimp [y₁]; rw [hΔ_x₃, Real.sqrt_sq (sub_nonneg.mpr hx₂₁)]; dsimp [S]; ring
  have hy₂_x₃ : y₂ x₃ = x₂ := by
    dsimp [y₂]; rw [hΔ_x₃, Real.sqrt_sq (sub_nonneg.mpr hx₂₁)]; dsimp [S]; ring
  have hy₁_b' : y₁ b' = a' := by
    dsimp [y₁]; rw [hΔ_b', Real.sqrt_sq hr.le]; dsimp [a', b']; ring
  have hy₂_b' : y₂ b' = b' := by
    dsimp [y₂]; rw [hΔ_b', Real.sqrt_sq hr.le]; dsimp [b']; ring
  have hΦ_cont : ContinuousOn Φ (Icc x₃ b') := by
    have hΔc : Continuous Δ := by dsimp [Δ]; fun_prop
    have hy1c : Continuous y₁ := by dsimp [y₁]; fun_prop
    have hy2c : Continuous y₂ := by dsimp [y₂]; fun_prop
    have h1 : Continuous (fun y ↦ sqLogSq (y₁ y)) := continuous_sqLogSq.comp hy1c
    have h2 : Continuous (fun y ↦ sqLogSq (y₂ y)) := continuous_sqLogSq.comp hy2c
    exact ((h1.add h2).add continuous_sqLogSq).continuousOn
  have hΦ_deriv : ∀ y ∈ interior (Icc x₃ b'), 0 < deriv Φ y := by
    intro y hy
    rw [interior_Icc] at hy
    have hyΔ : 0 < Δ y := hΔ_pos hy.1 hy.2
    set s : ℝ := Real.sqrt (Δ y)
    have hs : 0 < s := Real.sqrt_pos.mpr hyΔ
    have hs_sq : s ^ 2 = Δ y := Real.sq_sqrt hyΔ.le
    have hy₁₂ : y₂ y < y₁ y := by dsimp [y₁, y₂]; linarith
    have hy₂_gt : y < y₂ y := by
      set t : ℝ := b' - y
      have ht : 0 < t := sub_pos.mpr hy.2
      have hS3 : S - 3 * y = r + 3 * t := by dsimp [t, b']; ring
      have hquad : Δ y < (S - 3 * y) ^ 2 := by
        rw [hΔ_fact, hS3]
        change (r - 3 * t) * (r + t) < (r + 3 * t) ^ 2
        nlinarith
      have hs_lt : s < S - 3 * y := by nlinarith
      dsimp [y₂]
      linarith
    have hy_pos : 0 < y := lt_of_le_of_lt hx₃ hy.1
    have hy₂_pos : 0 < y₂ y := lt_trans hy_pos hy₂_gt
    have hy₁_pos : 0 < y₁ y := lt_trans hy₂_pos hy₁₂
    have hΔ_d : HasDerivAt Δ (2 * S - 6 * y) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Q - S ^ 2 + 2 * S * t) (2 * S) y := by
        simpa using ((hasDerivAt_id y).const_mul (2 * S)).const_add (2 * Q - S ^ 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * y) y := by
        convert ((hasDerivAt_pow 2 y).const_mul 3) using 1; ring
      exact h1.sub h2
    have hsq_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (Δ t)) ((2 * S - 6 * y) / (2 * s)) y := by
      have hrp : HasDerivAt (fun t : ℝ ↦ (Δ t) ^ ((1 : ℝ) / 2))
          ((2 * S - 6 * y) * ((1 : ℝ) / 2) * (Δ y) ^ ((1 : ℝ) / 2 - 1)) y :=
        hΔ_d.rpow_const (Or.inl hyΔ.ne')
      have hfun : (fun t : ℝ ↦ Real.sqrt (Δ t)) = fun t : ℝ ↦ (Δ t) ^ ((1 : ℝ) / 2) := by
        ext t; exact Real.sqrt_eq_rpow (Δ t)
      rw [hfun]
      convert hrp using 1
      have hsub : (Δ y) ^ ((1 : ℝ) / 2 - 1) = s / Δ y := by
        rw [Real.rpow_sub_one hyΔ.ne', ← Real.sqrt_eq_rpow]
      rw [hsub, ← hs_sq]
      field_simp [hs.ne']
    have hSy_d : HasDerivAt (fun t : ℝ ↦ S - t) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub S
    have hy₁_d : HasDerivAt y₁ ((y₂ y - y) / s) y := by
      convert (hSy_d.add hsq_d).div_const 2 using 1
      dsimp [y₂]
      field_simp [hs.ne']
      ring
    have hy₂_d : HasDerivAt y₂ (-(y₁ y - y) / s) y := by
      convert (hSy_d.sub hsq_d).div_const 2 using 1
      dsimp [y₁]
      field_simp [hs.ne']
      ring
    have hΦ_d : HasDerivAt Φ
        ((4 * y₁ y * Real.log (y₁ y) + 2 * y₁ y) * ((y₂ y - y) / s) +
          (4 * y₂ y * Real.log (y₂ y) + 2 * y₂ y) * (-(y₁ y - y) / s) +
          (4 * y * Real.log y + 2 * y)) y :=
      (((hasDerivAt_sqLogSq hy₁_pos.ne').comp y hy₁_d).add
        ((hasDerivAt_sqLogSq hy₂_pos.ne').comp y hy₂_d)).add (hasDerivAt_sqLogSq hy_pos.ne')
    rw [hΦ_d.deriv]
    have hs_diff : y₁ y - y₂ y = s := by dsimp [y₁, y₂]; ring
    have hrewrite :
        (4 * y₁ y * Real.log (y₁ y) + 2 * y₁ y) * ((y₂ y - y) / s) +
          (4 * y₂ y * Real.log (y₂ y) + 2 * y₂ y) * (-(y₁ y - y) / s) +
          (4 * y * Real.log y + 2 * y) =
        (4 * (y₁ y - y) * (y₂ y - y) / s) *
          ((y₁ y / y) * Real.log (y₁ y / y) / (y₁ y / y - 1) -
            (y₂ y / y) * Real.log (y₂ y / y) / (y₂ y / y - 1)) := by
      rw [Real.log_div hy₁_pos.ne' hy_pos.ne', Real.log_div hy₂_pos.ne' hy_pos.ne']
      have h1 : y₁ y - y ≠ 0 := by linarith
      have h2 : y₂ y - y ≠ 0 := by linarith
      generalize y₁ y = u, y₂ y = v at hy_pos h1 h2 hs_diff ⊢
      have h_id1 : (u / y) * (Real.log u - Real.log y) / (u / y - 1) =
          u * (Real.log u - Real.log y) / (u - y) := by
        field_simp [hy_pos.ne', h1]
      have h_id2 : (v / y) * (Real.log v - Real.log y) / (v / y - 1) =
          v * (Real.log v - Real.log y) / (v - y) := by
        field_simp [hy_pos.ne', h2]
      rw [h_id1, h_id2]
      field_simp [hs.ne', h1, h2]
      rw [← hs_diff]
      ring
    rw [hrewrite]
    have hu₂_gt : 1 < y₂ y / y := (one_lt_div hy_pos).mpr hy₂_gt
    have hu₁₂ : y₂ y / y < y₁ y / y := div_lt_div_of_pos_right hy₁₂ hy_pos
    have hg_lt : (y₂ y / y) * Real.log (y₂ y / y) / (y₂ y / y - 1) <
        (y₁ y / y) * Real.log (y₁ y / y) / (y₁ y / y - 1) :=
      strictMonoOn_id_mul_log_div_sub_one hu₂_gt (lt_trans hu₂_gt hu₁₂) hu₁₂
    have hpref : 0 < 4 * (y₁ y - y) * (y₂ y - y) / s := by
      have : 0 < y₁ y - y := by linarith
      have : 0 < y₂ y - y := by linarith
      positivity
    exact mul_pos hpref (sub_pos.mpr hg_lt)
  have hΦ_mono : StrictMonoOn Φ (Icc x₃ b') :=
    strictMonoOn_of_deriv_pos (convex_Icc x₃ b') hΦ_cont hΦ_deriv
  have hΦ_lt : Φ x₃ < Φ b' :=
    hΦ_mono (left_mem_Icc.mpr hb'_gt.le) (right_mem_Icc.mpr hb'_gt.le) hb'_gt
  refine ⟨a', b', hb'_pos, hba', hsum, hsq, ?_⟩
  have hleft : Φ x₃ = sqLogSq x₁ + sqLogSq x₂ + sqLogSq x₃ := by
    dsimp [Φ]; rw [hy₁_x₃, hy₂_x₃]
  have hright : Φ b' = sqLogSq a' + 2 * sqLogSq b' := by
    dsimp [Φ]; rw [hy₁_b', hy₂_b']; ring
  linarith

private lemma twoPoint_logSobolev_ordered {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hyx : y ≤ x) (hxy : x ^ 2 + y ^ 2 = 2) :
    (x ^ 2 * Real.log (x ^ 2) + y ^ 2 * Real.log (y ^ 2)) / 2 ≤ (x - y) ^ 2 / 2 := by
  set t : ℝ := (x ^ 2 - y ^ 2) / 2
  have hx2 : x ^ 2 = 1 + t := by dsimp [t]; linarith
  have hy2 : y ^ 2 = 1 - t := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := by have : y ^ 2 ≤ x ^ 2 := (by nlinarith); dsimp [t]; linarith
  have ht1 : t ≤ 1 := by have : 0 ≤ y ^ 2 := sq_nonneg y; dsimp [t]; linarith
  have hxy_prod : x * y = Real.sqrt (1 - t ^ 2) := by
    refine ((Real.sqrt_eq_iff_mul_self_eq (show 0 ≤ 1 - t ^ 2 by nlinarith)
      (mul_nonneg hx0 hy0)).mpr ?_).symm
    calc 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      _ = x ^ 2 * y ^ 2 := by rw [hx2, hy2]
      _ = (x * y) * (x * y) := by ring
  have hrhs : (x - y) ^ 2 / 2 = 1 - Real.sqrt (1 - t ^ 2) := by
    have h1 : (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * (x * y) := by ring
    rw [h1, hxy, hxy_prod]; ring
  rw [hx2, hy2, hrhs]
  rcases eq_or_lt_of_le ht1 with ht_eq1 | ht_lt1
  · rw [ht_eq1]
    simp only [sub_self, mul_zero, Real.log_zero, add_zero, one_pow, Real.sqrt_zero, sub_zero]
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  · let f : ℝ → ℝ := fun u ↦
      (1 - Real.sqrt (1 - u ^ 2)) - ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2
    let f' : ℝ → ℝ := fun u ↦
      u / Real.sqrt (1 - u ^ 2) - (Real.log (1 + u) - Real.log (1 - u)) / 2
    have hd_sqrt : ∀ {u : ℝ}, 0 ≤ u → u < 1 →
        HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - z ^ 2))
          ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2))) u := by
      intro u _ hu1
      have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
      have h1 : HasDerivAt (fun z : ℝ ↦ (1 - z ^ 2) ^ ((1 : ℝ) / 2))
          ((-2 * u) * ((1 : ℝ) / 2) * (1 - u ^ 2) ^ ((1 : ℝ) / 2 - 1)) u :=
        (((hasDerivAt_pow 2 u).const_sub 1).congr_deriv
          (by norm_num)).rpow_const (Or.inl h1u2.ne')
      simp_rw [← Real.sqrt_eq_rpow] at h1
      refine h1.congr_deriv ?_
      have hneg : (1 - u ^ 2) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (1 - u ^ 2))⁻¹ := by
        rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg h1u2.le,
          ← Real.sqrt_eq_rpow]
      rw [hneg]; field_simp [(Real.sqrt_pos.mpr h1u2).ne']
    have hd_f : ∀ {u : ℝ}, 0 ≤ u → u < 1 → HasDerivAt f (f' u) u := by
      intro u hu0 hu1
      have h1pu : 0 < 1 + u := by linarith
      have h1mu : 0 < 1 - u := by linarith
      have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hd_l1 : HasDerivAt (fun z : ℝ ↦ (1 + z) * Real.log (1 + z))
          (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u :=
        (((hasDerivAt_id' u).const_add 1).mul
          (((hasDerivAt_id' u).const_add 1).log h1pu.ne')).congr_deriv (by ring)
      have hd_l2 : HasDerivAt (fun z : ℝ ↦ (1 - z) * Real.log (1 - z))
          ((-1) * Real.log (1 - u) + (1 - u) * (-1 / (1 - u))) u :=
        (((hasDerivAt_id' u).const_sub 1).mul
          (((hasDerivAt_id' u).const_sub 1).log h1mu.ne')).congr_deriv (by ring)
      exact (((hd_sqrt hu0 hu1).const_sub 1).sub ((hd_l1.add hd_l2).div_const 2)).congr_deriv
        (by dsimp [f']; field_simp [hsqrt_pos.ne', h1pu.ne', h1mu.ne']; ring)
    have hd_f' : ∀ {u : ℝ}, 0 ≤ u → u < 1 →
        HasDerivAt f' (1 / ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2)) - 1 / (1 - u ^ 2)) u := by
      intro u hu0 hu1
      have h1pu : 0 < 1 + u := by linarith
      have h1mu : 0 < 1 - u := by linarith
      have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
      have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u2
      have hd_q := (hasDerivAt_id' u).div (hd_sqrt hu0 hu1) hsqrt_pos.ne'
      have hd_ld := ((((hasDerivAt_id' u).const_add 1).log h1pu.ne').sub
        (((hasDerivAt_id' u).const_sub 1).log h1mu.ne')).div_const 2
      refine (hd_q.sub hd_ld).congr_deriv ?_
      rw [Real.sq_sqrt h1u2.le]
      have h1 : (1 * Real.sqrt (1 - u ^ 2) - u * ((-2 * u) / (2 * Real.sqrt (1 - u ^ 2)))) /
          (1 - u ^ 2) = 1 / ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2)) := by
        have hsq2 : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 :=
          Real.mul_self_sqrt h1u2.le
        field_simp [h1u2.ne', hsqrt_pos.ne']; linarith
      have h2 : (1 / (1 + u) - -1 / (1 - u)) / 2 = 1 / (1 - u ^ 2) := by
        field_simp [h1pu.ne', h1mu.ne', h1u2.ne']; ring
      linarith
    have hsqrt_cont : Continuous (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
    have hlogp_cont : ContinuousOn (fun u : ℝ ↦ Real.log (1 + u)) (Set.Ico 0 1) :=
      Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun u hu ↦ ne_of_gt (by linarith [hu.1])
    have hlogm_cont : ContinuousOn (fun u : ℝ ↦ Real.log (1 - u)) (Set.Ico 0 1) :=
      Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun u hu ↦ ne_of_gt (by linarith [hu.2])
    have hf'_mono : MonotoneOn f' (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        ((continuousOn_id.div hsqrt_cont.continuousOn fun u hu ↦
          (Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])).ne').sub
          ((hlogp_cont.sub hlogm_cont).div_const 2))
        (fun u hu ↦ by
          rw [interior_Ico] at hu
          exact (hd_f' hu.1.le hu.2).differentiableAt.differentiableWithinAt)
        fun u hu ↦ ?_
      rw [interior_Ico] at hu; rw [(hd_f' hu.1.le hu.2).deriv]
      have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hsqrt_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u2
      linarith [one_div_le_one_div_of_le (mul_pos h1u2 hsqrt_pos)
        (mul_le_of_le_one_right h1u2.le (Real.sqrt_le_one.mpr (by nlinarith [hu.1])))]
    have hf_mono : MonotoneOn f (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        ((continuousOn_const.sub hsqrt_cont.continuousOn).sub
          ((((continuous_const.add continuous_id).continuousOn.mul hlogp_cont).add
            ((continuous_const.sub continuous_id).continuousOn.mul hlogm_cont)).div_const 2))
        (fun u hu ↦ by
          rw [interior_Ico] at hu
          exact (hd_f hu.1.le hu.2).differentiableAt.differentiableWithinAt)
        fun u hu ↦ ?_
      rw [interior_Ico] at hu; rw [(hd_f hu.1.le hu.2).deriv]
      have h0 := hf'_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu.1.le, hu.2⟩ hu.1.le
      have hf'0 : f' 0 = 0 := by dsimp [f']; simp
      linarith
    have hft := hf_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht_lt1⟩ ht0
    have hf0 : f 0 = 0 := by dsimp [f]; simp
    dsimp [f] at hft hf0; linarith

private lemma twoPoint_logSobolev_aux {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 2) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 ≤ (a - b) ^ 2 / 2 := by
  rcases le_total b a with hba | hab'
  · exact twoPoint_logSobolev_ordered ha0 hb0 hba hab
  · rw [add_comm (a ^ 2 * _), show (a - b) ^ 2 = (b - a) ^ 2 by ring]
    exact twoPoint_logSobolev_ordered hb0 ha0 hab' (by linarith)

private lemma twoValued_logSobolev_aux {r s : ℝ} (hr : 1 < r) (hs0 : 0 ≤ s) :
    (r / (r + 1)) * (s ^ 2 * Real.log (s ^ 2)) -
      ((1 + r * s ^ 2) / (r + 1)) * Real.log ((1 + r * s ^ 2) / (r + 1)) ≤
        (r * Real.log r / ((r - 1) * (r + 1))) * (1 - s) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hr_sub : 0 < r - 1 := by linarith
  have hr_add : 0 < r + 1 := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr
  let C : ℝ := Real.log r / (r - 1)
  have hsimpson : 2 / (r + 1) ≤ C := by
    have hmono : StrictMonoOn (fun x : ℝ ↦ (x + 1) * Real.log x - 2 * (x - 1)) (Set.Ici 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
      · refine ((continuous_id.add continuous_const).continuousOn.mul
          (Real.continuousOn_log.mono fun x hx ↦
            ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx)))).sub
          (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      · intro x hx; rw [interior_Ici] at hx
        have hx1 : 1 < x := hx
        have hx0 : 0 < x := by linarith
        have hd : HasDerivAt (fun z : ℝ ↦ (z + 1) * Real.log z - 2 * (z - 1))
            (Real.log x - (x - 1) / x) x :=
          ((((hasDerivAt_id' x).add_const 1).mul (Real.hasDerivAt_log hx0.ne')).sub
            (((hasDerivAt_id' x).sub_const 1).const_mul 2)).congr_deriv
              (by field_simp [hx0.ne']; ring)
        rw [hd.deriv]
        have h1 := Real.log_lt_sub_one_of_pos (inv_pos.mpr hx0) (inv_ne_one.mpr hx.ne')
        rw [Real.log_inv] at h1
        have h2 : 1 - x⁻¹ = (x - 1) / x := by field_simp [hx0.ne']
        linarith
    have h := hmono Set.self_mem_Ici hr.le hr
    dsimp at h; simp at h; dsimp [C]; rw [div_le_div_iff₀ hr_add hr_sub]; linarith
  let B : ℝ → ℝ := fun t ↦ t * Real.log ((1 + r * t ^ 2) / ((r + 1) * t ^ 2)) - C * (1 - t)
  let B' : ℝ → ℝ := fun t ↦ Real.log ((1 + r * t ^ 2) / ((r + 1) * t ^ 2)) - 2 / (1 + r * t ^ 2) + C
  let g : ℝ → ℝ := fun t ↦
    (r * Real.log r / ((r - 1) * (r + 1))) * (1 - t) ^ 2 +
      ((1 + r * t ^ 2) / (r + 1)) * Real.log ((1 + r * t ^ 2) / (r + 1)) -
      (r / (r + 1)) * (t ^ 2 * Real.log (t ^ 2))
  have hd_ratio : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun x : ℝ ↦ Real.log ((1 + r * x ^ 2) / ((r + 1) * x ^ 2)))
        (-2 / (t * (1 + r * t ^ 2))) t := by
    intro t ht
    have hnum : 0 < 1 + r * t ^ 2 := by positivity
    have hden : 0 < (r + 1) * t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + r * x ^ 2) (2 * r * t) t :=
      (((hasDerivAt_pow 2 t).const_mul r).const_add 1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (r + 1) * x ^ 2) (2 * (r + 1) * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (r + 1)).congr_deriv (by ring)
    exact ((hd1.div hd2 hden.ne').log (div_pos hnum hden).ne').congr_deriv
      (by dsimp; field_simp [ht.ne', hnum.ne', hr_add.ne']; ring)
  have hB'_d : ∀ {t : ℝ}, 0 < t →
      HasDerivAt B' (2 * (r * t ^ 2 - 1) / (t * (1 + r * t ^ 2) ^ 2)) t := by
    intro t ht
    have hnum : 0 < 1 + r * t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + r * x ^ 2) (2 * r * t) t :=
      (((hasDerivAt_pow 2 t).const_mul r).const_add 1).congr_deriv (by ring)
    have hd_inv : HasDerivAt (fun x : ℝ ↦ 2 / (1 + r * x ^ 2))
        (-4 * r * t / (1 + r * t ^ 2) ^ 2) t :=
      ((hd1.inv hnum.ne').const_mul 2).congr_deriv (by ring)
    exact (((hd_ratio ht).sub hd_inv).add_const C).congr_deriv
      (by field_simp [ht.ne', hnum.ne']; ring)
  have hB_d : ∀ {t : ℝ}, 0 < t → HasDerivAt B (B' t) t := by
    intro t ht
    have hnum : 0 < 1 + r * t ^ 2 := by positivity
    have hd_lin : HasDerivAt (fun x : ℝ ↦ C * (1 - x)) (-C) t :=
      (((hasDerivAt_id' t).const_sub 1).const_mul C).congr_deriv (by ring)
    exact (((hasDerivAt_id' t).mul (hd_ratio ht)).sub hd_lin).congr_deriv
      (by dsimp [B']; field_simp [ht.ne', hnum.ne']; ring)
  have hlog_ratio_cont : ∀ {s : Set ℝ}, (∀ x ∈ s, 0 < x) →
      ContinuousOn (fun x : ℝ ↦ Real.log ((1 + r * x ^ 2) / ((r + 1) * x ^ 2))) s := by
    intro s hs
    exact Real.continuousOn_log.comp (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx ↦ by have hx0 : 0 < x := hs x hx; positivity) fun x hx ↦
      ne_of_gt (div_pos (by have hx0 : 0 < x := hs x hx; positivity)
        (by have hx0 : 0 < x := hs x hx; positivity))
  have hB_cont_on : ∀ {s : Set ℝ}, (∀ x ∈ s, 0 < x) → ContinuousOn B s := fun hs ↦
    (continuousOn_id.mul (hlog_ratio_cont hs)).sub (by fun_prop)
  have hB'_cont_on : ∀ {s : Set ℝ}, (∀ x ∈ s, 0 < x) → ContinuousOn B' s := fun hs ↦
    ((hlog_ratio_cont hs).sub (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ by
      have hx0 : 0 < x := hs x hx; positivity)).add continuousOn_const
  have hB1 : B 1 = 0 := by
    dsimp [B]; rw [show (1 + r * (1 : ℝ) ^ 2) / ((r + 1) * (1 : ℝ) ^ 2) = 1 by
      field_simp [hr_add.ne']; ring]; simp
  have hB_inv : B (1 / r) = 0 := by
    dsimp [B]
    rw [show (1 + r * (1 / r) ^ 2) / ((r + 1) * (1 / r) ^ 2) = r by
      field_simp [hr0.ne', hr_add.ne']]
    dsimp [C]; field_simp [hr_sub.ne', hr0.ne']; ring
  have hB'_inv : 0 ≤ B' (1 / r) := by
    dsimp [B']
    rw [show (1 + r * (1 / r) ^ 2) / ((r + 1) * (1 / r) ^ 2) = r by
        field_simp [hr0.ne', hr_add.ne'],
      show 1 + r * (1 / r) ^ 2 = (r + 1) / r by field_simp [hr0.ne'],
      show Real.log r = C * (r - 1) by dsimp [C]; field_simp [hr_sub.ne'],
      show C * (r - 1) - 2 / ((r + 1) / r) + C = r * (C - 2 / (r + 1)) by
        field_simp [hr0.ne', hr_add.ne']; ring]
    exact mul_nonneg hr0.le (sub_nonneg.mpr hsimpson)
  let c : ℝ := 1 / Real.sqrt r
  have hc0 : 0 < c := by positivity
  have hrc : r * c ^ 2 = 1 := by
    dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt hr0.le]; field_simp [hr0.ne']
  have hinv_le_c : 1 / r ≤ c := by
    rw [div_le_div_iff₀ hr0 (Real.sqrt_pos.mpr hr0), one_mul, one_mul]
    calc Real.sqrt r ≤ Real.sqrt r * Real.sqrt r :=
          le_mul_of_one_le_left (Real.sqrt_nonneg _) ((Real.one_le_sqrt).mpr hr.le)
      _ = r := Real.mul_self_sqrt hr0.le
  have hB'_anti : AntitoneOn B' (Set.Ioc 0 c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 c)
      (hB'_cont_on fun _ hx ↦ (Set.mem_Ioc.mp hx).1)
      (fun x hx ↦
        (hB'_d (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioc, Set.mem_Ioo] at hx; rw [(hB'_d hx.1).deriv]
    have hx0 : 0 < x := hx.1
    have hxsq : x ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hx.1.le hx.2.le 2
    have hnum : r * x ^ 2 - 1 ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hxsq hr0.le]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hB'_mono : MonotoneOn B' (Set.Ici c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici c) (hB'_cont_on fun _ hx ↦ lt_of_lt_of_le hc0 hx)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact (hB'_d (lt_trans hc0 hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [(hB'_d (lt_trans hc0 hx)).deriv]
    have hx0 : 0 < x := lt_trans hc0 hx
    have hxsq : c ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hc0.le hx.le 2
    have hnum : 0 ≤ r * x ^ 2 - 1 := by nlinarith [mul_le_mul_of_nonneg_left hxsq hr0.le]
    positivity
  have hB'_qconv : ∀ {x y z : ℝ}, 0 < x → x ≤ y → y ≤ z → B' y ≤ max (B' x) (B' z) := by
    intro x y z hx hxy hyz
    rcases le_or_gt y c with hyc | hyc
    · exact le_trans (hB'_anti ⟨hx, hxy.trans hyc⟩ ⟨lt_of_lt_of_le hx hxy, hyc⟩ hxy)
        (le_max_left _ _)
    · exact le_trans (hB'_mono hyc.le (hyc.le.trans hyz) hyz) (le_max_right _ _)
  have hB_inv_nonpos : ∀ {t : ℝ}, 0 < t → t ≤ 1 / r → B t ≤ 0 := by
    have hB_mono_inv : MonotoneOn B (Set.Ioc 0 (1 / r)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / r))
        (hB_cont_on fun _ hx ↦ (Set.mem_Ioc.mp hx).1)
        (fun x hx ↦
          (hB_d (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ioc, Set.mem_Ioo] at hx; rw [(hB_d hx.1).deriv]
      exact hB'_inv.trans
        (hB'_anti ⟨hx.1, hx.2.le.trans hinv_le_c⟩ ⟨by positivity, hinv_le_c⟩ hx.2.le)
    intro t ht0 ht1; have hBt := hB_mono_inv ⟨ht0, ht1⟩ ⟨by positivity, le_rfl⟩ ht1
    rwa [hB_inv] at hBt
  have hB_nonneg : ∀ {t : ℝ}, 1 ≤ t → 0 ≤ B t := by
    have hB'1 : 0 ≤ B' 1 := by
      dsimp [B']; rw [show (1 + r * (1 : ℝ) ^ 2) / ((r + 1) * (1 : ℝ) ^ 2) = 1 by
        field_simp [hr_add.ne']; ring, Real.log_one]; ring_nf at *; linarith
    have hc_le_one : c ≤ 1 := by
      dsimp [c]; rw [div_le_one (Real.sqrt_pos.mpr hr0)]; exact (Real.one_le_sqrt).mpr hr.le
    have hB_mono : MonotoneOn B (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (hB_cont_on fun x (hx : (1 : ℝ) ≤ x) ↦ lt_of_lt_of_le zero_lt_one hx)
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          exact (hB_d (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Ici] at hx; rw [(hB_d (lt_trans zero_lt_one hx)).deriv]
          exact le_trans hB'1 (hB'_mono hc_le_one (hc_le_one.trans hx.le) hx.le)
    intro t ht; have hBt := hB_mono Set.self_mem_Ici ht ht; rwa [hB1] at hBt
  have hg_d : ∀ {t : ℝ}, 0 < t → HasDerivAt g ((2 * r / (r + 1)) * B t) t := by
    intro t ht
    have hnum : 0 < 1 + r * t ^ 2 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ (r * Real.log r / ((r - 1) * (r + 1))) * (1 - x) ^ 2)
        ((r * Real.log r / ((r - 1) * (r + 1))) * (2 * (1 - t) * (-1))) t :=
      (((hasDerivAt_id' t).const_sub 1).pow 2).const_mul _ |>.congr_deriv (by ring)
    have ha : HasDerivAt (fun x : ℝ ↦ (1 + r * x ^ 2) / (r + 1)) (2 * r * t / (r + 1)) t :=
      ((((hasDerivAt_pow 2 t).const_mul r).const_add 1).div_const (r + 1)).congr_deriv (by ring)
    have hsq_d : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    refine ((hd1.add (ha.mul (ha.log (div_pos hnum hr_add).ne'))).sub
      ((hsq_d.mul (hsq_d.log (sq_pos_of_pos ht).ne')).const_mul (r / (r + 1)))).congr_deriv ?_
    have hlog_split : Real.log ((1 + r * t ^ 2) / ((r + 1) * t ^ 2)) =
        Real.log ((1 + r * t ^ 2) / (r + 1)) - Real.log (t ^ 2) := by
      rw [← div_div, Real.log_div (div_pos hnum hr_add).ne' (sq_pos_of_pos ht).ne']
    dsimp [B, C]; rw [hlog_split]; field_simp [ht.ne', hnum.ne', hr_sub.ne', hr_add.ne']; ring
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ContinuousOn.sub (ContinuousOn.add (by fun_prop)
      (Real.continuous_mul_log.comp_continuousOn (by fun_prop)))
      (continuousOn_const.mul (Real.continuous_mul_log.comp (continuous_pow 2)).continuousOn)
  have hg1 : g 1 = 0 := by
    dsimp [g]; rw [show (1 + r * (1 : ℝ) ^ 2) / (r + 1) = 1 by field_simp [hr_add.ne']; ring]; simp
  have hg_inv : g (1 / r) = 0 := by
    dsimp [g]
    rw [show (1 + r * (1 / r) ^ 2) / (r + 1) = 1 / r by field_simp [hr0.ne', hr_add.ne'],
      show (1 / r) ^ 2 = (1 / r) ^ (2 : ℕ) by ring, Real.log_pow,
      Real.log_div one_ne_zero hr0.ne', Real.log_one, zero_sub]
    push_cast; field_simp [hr0.ne', hr_sub.ne', hr_add.ne']; ring
  suffices hgs : 0 ≤ g s by dsimp [g] at hgs; linarith
  rcases le_or_gt 1 s with hs1 | hs1
  · have hg_mono : MonotoneOn g (Set.Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1) (hg_cont.mono fun _ hx ↦ le_trans zero_le_one hx)
        (fun x hx ↦ by
          rw [interior_Ici] at hx
          exact (hg_d (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Ici] at hx; rw [(hg_d (lt_trans zero_lt_one hx)).deriv]
          exact mul_nonneg (by positivity) (hB_nonneg hx.le)
    linarith [hg_mono Set.self_mem_Ici hs1 hs1]
  · rcases le_or_gt s (1 / r) with hsinv | hsinv
    · have hg_anti : AntitoneOn g (Set.Icc 0 (1 / r)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / r)) (hg_cont.mono fun _ hx ↦ hx.1)
          (fun x hx ↦ by
            rw [interior_Icc] at hx
            exact (hg_d hx.1).differentiableAt.differentiableWithinAt)
          fun x hx ↦ by
            rw [interior_Icc] at hx; rw [(hg_d hx.1).deriv]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hB_inv_nonpos hx.1 hx.2.le)
      have h1r_nonneg : (0 : ℝ) ≤ 1 / r := by positivity
      linarith [hg_anti ⟨hs0, hsinv⟩ (right_mem_Icc.mpr h1r_nonneg) hsinv]
    · by_contra! hgs_neg
      have h1r_lt1 : 1 / r < 1 := (div_lt_one hr0).mpr hr
      obtain ⟨tmin, htmin_mem, htmin_le⟩ := isCompact_Icc.exists_isMinOn
        ⟨s, ⟨hsinv.le, hs1.le⟩⟩ (hg_cont.mono fun _ hx ↦ le_trans (by positivity) hx.1)
      have htmin_neg : g tmin < 0 := lt_of_le_of_lt (htmin_le ⟨hsinv.le, hs1.le⟩) hgs_neg
      have htmin_gt : 1 / r < tmin := lt_of_le_of_ne htmin_mem.1 (by rintro rfl; linarith)
      have htmin_lt : tmin < 1 := lt_of_le_of_ne htmin_mem.2 (by rintro rfl; linarith)
      have h1r_pos : (0 : ℝ) < 1 / r := by positivity
      have htmin_pos : 0 < tmin := lt_trans h1r_pos htmin_gt
      have hBtmin : B tmin = 0 := by
        have hd0 := (htmin_le.isLocalMin (Icc_mem_nhds htmin_gt htmin_lt)).hasDerivAt_eq_zero
          (hg_d htmin_pos)
        rw [mul_eq_zero] at hd0
        exact hd0.resolve_left (ne_of_gt (by positivity))
      have hg_slope {u v : ℝ} (hu : 0 < u) (huv : u < v) :
          ∃ x ∈ Set.Ioo u v, (2 * r / (r + 1)) * B x = (g v - g u) / (v - u) :=
        exists_hasDerivAt_eq_slope g (fun x ↦ (2 * r / (r + 1)) * B x) huv
          (hg_cont.mono fun _ hx ↦ le_trans hu.le hx.1) fun x hx ↦ hg_d (lt_trans hu hx.1)
      have hB_slope {u v : ℝ} (hu : 0 < u) (huv : u < v) :
          ∃ η ∈ Set.Ioo u v, B' η = (B v - B u) / (v - u) :=
        exists_hasDerivAt_eq_slope B B' huv
          (hB_cont_on fun _ hx ↦ lt_of_lt_of_le hu hx.1) fun x hx ↦ hB_d (lt_trans hu hx.1)
      obtain ⟨a, ha_mem, ha_eq⟩ := hg_slope h1r_pos htmin_gt
      have ha_pos : 0 < a := lt_trans h1r_pos ha_mem.1
      have hBa_neg : B a < 0 := by
        have h1 : (g tmin - g (1 / r)) / (tmin - 1 / r) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr htmin_gt)
        have h2 : (2 * r / (r + 1)) * B a < 0 := by linarith
        exact ((mul_neg_iff.mp h2).resolve_right
          fun h ↦ not_lt.mpr (by positivity : (0 : ℝ) ≤ 2 * r / (r + 1)) h.1).2
      obtain ⟨d, hd_mem, hd_eq⟩ := hg_slope htmin_pos htmin_lt
      have hd_pos : 0 < d := lt_trans htmin_pos hd_mem.1
      have hBd_pos : 0 < B d := by
        have h1 : 0 < (g 1 - g tmin) / (1 - tmin) := div_pos (by linarith) (sub_pos.mpr htmin_lt)
        have h2 : 0 < (2 * r / (r + 1)) * B d := by linarith
        exact ((mul_pos_iff.mp h2).resolve_right
          fun h ↦ not_lt.mpr (by positivity : (0 : ℝ) ≤ 2 * r / (r + 1)) h.1).2
      obtain ⟨η₁, hη₁_mem, hη₁_eq⟩ := hB_slope h1r_pos ha_mem.1
      have hη₁_neg : B' η₁ < 0 := by
        have : (B a - B (1 / r)) / (a - 1 / r) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ha_mem.1)
        linarith
      obtain ⟨η₂, hη₂_mem, hη₂_eq⟩ := hB_slope ha_pos (lt_trans ha_mem.2 hd_mem.1)
      have hη₂_pos : 0 < B' η₂ := by
        have : 0 < (B d - B a) / (d - a) :=
          div_pos (by linarith) (sub_pos.mpr (lt_trans ha_mem.2 hd_mem.1))
        linarith
      obtain ⟨η₃, hη₃_mem, hη₃_eq⟩ := hB_slope hd_pos hd_mem.2
      have hη₃_neg : B' η₃ < 0 := by
        have : (B 1 - B d) / (1 - d) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hd_mem.2)
        linarith
      have hq := hB'_qconv (lt_trans h1r_pos hη₁_mem.1)
        (le_trans hη₁_mem.2.le hη₂_mem.1.le) (le_trans hη₂_mem.2.le hη₃_mem.1.le)
      rcases le_max_iff.mp hq with h1 | h2 <;> linarith

/-- **Three-coordinate circle-arc entropy improvement**: if $0 \le x_3 < x_2 \le x_1$, moving
$(x_1, x_2, x_3)$ along the intersection of the hyperplane $x_1 + x_2 + x_3 = S$ and the sphere
$x_1^2 + x_2^2 + x_3^2 = Q$ to $(a', b', b')$ with $0 < b' < a'$ strictly increases
$\sum_i x_i^2 \log(x_i^2)$. -/
public theorem three_coord_entropy_improve {x₁ x₂ x₃ : ℝ}
    (hx₃ : 0 ≤ x₃) (hx₃₂ : x₃ < x₂) (hx₂₁ : x₂ ≤ x₁) :
    ∃ a' b' : ℝ, 0 < b' ∧ b' < a' ∧
      a' + 2 * b' = x₁ + x₂ + x₃ ∧
      a' ^ 2 + 2 * b' ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 ∧
      x₁ ^ 2 * Real.log (x₁ ^ 2) + x₂ ^ 2 * Real.log (x₂ ^ 2) + x₃ ^ 2 * Real.log (x₃ ^ 2) <
        a' ^ 2 * Real.log (a' ^ 2) + 2 * (b' ^ 2 * Real.log (b' ^ 2)) := by
  obtain ⟨a', b', hb', hba', hsum, hsq, hlt⟩ :=
    three_coord_entropy_improve_aux hx₃ hx₃₂ hx₂₁
  exact ⟨a', b', hb', hba', hsum, hsq, by simpa [sqLogSq] using hlt⟩

/-- **Sharp two-point logarithmic Sobolev inequality**: for $a, b \ge 0$ with $a^2 + b^2 = 2$,
$\frac{1}{2}(a^2 \log(a^2) + b^2 \log(b^2)) \le \frac{1}{2}(a - b)^2$. -/
public theorem twoPoint_logSobolev {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 2) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 ≤ (a - b) ^ 2 / 2 :=
  twoPoint_logSobolev_aux ha0 hb0 hab

/-- **Sharp two-valued logarithmic Sobolev inequality on $K_q$ ($q \ge 3$)**: for $r = q - 1 > 1$
and $s \ge 0$, $\frac{r}{r + 1} s^2 \log(s^2) - \frac{1 + r s^2}{r + 1} \log\frac{1 + r s^2}{r + 1}
\le \frac{r \log r}{(r - 1)(r + 1)} (1 - s)^2$. -/
public theorem twoValued_logSobolev {r s : ℝ} (hr : 1 < r) (hs0 : 0 ≤ s) :
    (r / (r + 1)) * (s ^ 2 * Real.log (s ^ 2)) -
      ((1 + r * s ^ 2) / (r + 1)) * Real.log ((1 + r * s ^ 2) / (r + 1)) ≤
      (r * Real.log r / ((r - 1) * (r + 1))) * (1 - s) ^ 2 :=
  twoValued_logSobolev_aux hr hs0

end ProbabilityTheory
