module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.SpecialFunctions.RieszMellin
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Ball's Sinc $L^p$ Inequality

This module establishes $L^p(\mathbb{R})$ integrability for $p > 1$, the exact $L^2(\mathbb{R})$
integral $\int_{\mathbb{R}} \mathrm{sinc}(u)^2\,\mathrm{d}u = \pi$, Keith Ball's sharp
one-dimensional sinc $L^p$ inequality
$$\int_{-\infty}^{\infty} |\mathrm{sinc}(u)|^p\,\mathrm{d}u \le \pi \sqrt{\frac{2}{p}}
  \qquad (p \ge 2)$$
together with its scaled corollary, and base-case / sharpness witnesses at $p = 1$,
$p \in (1, 2)$, $p = 2$, and $p = 4$.

## Main declarations

* `Real.integrableOn_abs_sinc_rpow_Ioi`, `Real.integrable_abs_sinc_rpow`: Lebesgue integrability
  of $u \mapsto |\mathrm{sinc}(u)|^p$ on $(0, \infty)$ and on $\mathbb{R}$ for $p > 1$.
* `Real.integral_sinc_sq_Ioi`, `Real.integral_sinc_sq`, `Real.integral_abs_sinc_sq`: exact
  evaluations $\int_0^\infty \mathrm{sinc}(u)^2\,\mathrm{d}u = \pi / 2$ and
  $\int_{\mathbb{R}} \mathrm{sinc}(u)^2\,\mathrm{d}u =
  \int_{\mathbb{R}} |\mathrm{sinc}(u)|^2\,\mathrm{d}u = \pi$.
* `Real.sinc_le_exp_neg_sq_sub_pow_four`, `Real.sinc_le_exp_neg_sq_div_six`,
  `Real.abs_sinc_le_one_fourth_of_pi_le_abs`: quartic and quadratic Gaussian upper bounds on
  $[-\pi, \pi]$ and the exterior bound $|\mathrm{sinc}(u)| \le 1 / 4$ for $|u| \ge \pi$.
* `Real.integral_abs_sinc_rpow_lt_of_four_le`, `Real.integral_abs_sinc_rpow_le`,
  `Real.integral_abs_sinc_mul_rpow_le`: strict Ball inequality for $p \ge 4$, Ball's
  one-dimensional sinc $L^p$ inequality for all $p \ge 2$, and its dilated form for $a \ne 0$.
* `Real.integral_abs_sinc_rpow_two`, `Real.integral_abs_sinc_pow_four_lt`,
  `Real.not_integrable_abs_sinc`, `Real.exists_mem_Ioo_one_two_integral_abs_sinc_rpow_gt`:
  sharp attainment at $p = 2$, strictness at $p = 4$, non-integrability at $p = 1$, and failure
  of Ball's bound on $(1, 2)$.

## References

* Sergey Bobkov, Gennadiy Chistyakov, Friedrich Götze, *Richter's local limit theorem, its
  refinement, and related results*, arXiv:2208.09534 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Integrability and Exact $L^2$ Energy -/

private lemma abs_sinc_le_inv {u : ℝ} (hu : 0 < u) : |Real.sinc u| ≤ u⁻¹ := by
  rw [Real.sinc_of_ne_zero hu.ne', abs_div, abs_of_pos hu, ← one_div]
  exact div_le_div_of_nonneg_right (abs_sin_le_one u) hu.le

private lemma sinc_abs_eq (u : ℝ) : Real.sinc |u| = Real.sinc u := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, Real.sinc_neg]

/-- For every `p > 1`, `u ↦ |Real.sinc u| ^ p` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_abs_sinc_rpow_Ioi {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun u : ℝ ↦ |Real.sinc u| ^ p) (Set.Ioi 0) volume := by
  have hp₀ : 0 ≤ p := by linarith
  have hcont : Continuous (fun u : ℝ ↦ |Real.sinc u| ^ p) :=
    continuous_sinc.abs.rpow_const fun _ ↦ Or.inr hp₀
  have hIoc : IntegrableOn (fun u : ℝ ↦ |Real.sinc u| ^ p) (Set.Ioc 0 1) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun u : ℝ ↦ |Real.sinc u| ^ p) (Set.Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -p) (c := 1) (by linarith) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu₀ : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
    calc
      |Real.sinc u| ^ p ≤ (u⁻¹) ^ p :=
        rpow_le_rpow (abs_nonneg _) (abs_sinc_le_inv hu₀) hp₀
      _ = u ^ (-p) := by rw [inv_rpow hu₀.le, rpow_neg hu₀.le]
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi

/-- For every `p > 1`, `u ↦ |Real.sinc u| ^ p` is Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_sinc_rpow {p : ℝ} (hp : 1 < p) :
    Integrable (fun u : ℝ ↦ |Real.sinc u| ^ p) volume := by
  have hIoi : IntegrableOn (fun u : ℝ ↦ |Real.sinc u| ^ p) (Set.Ioi 0) volume :=
    integrableOn_abs_sinc_rpow_Ioi hp
  have hIic : IntegrableOn (fun u : ℝ ↦ |Real.sinc u| ^ p) (Set.Iic 0) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hm : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [hm.integrableOn_map_iff]
    have hcomp : ((fun u : ℝ ↦ |Real.sinc u| ^ p) ∘ fun x : ℝ ↦ -x) =
        fun u : ℝ ↦ |Real.sinc u| ^ p := by
      ext u
      simp [Real.sinc_neg]
    rw [hcomp, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Half-line $L^2$ integral of `Real.sinc`: `∫ u in Ioi 0, Real.sinc u ^ 2 = π / 2`. -/
theorem integral_sinc_sq_Ioi : ∫ u in Set.Ioi (0 : ℝ), Real.sinc u ^ 2 = Real.pi / 2 := by
  have hriesz := Real.integral_one_sub_cos_mul_div_rpow_Ioi (α := 1) zero_lt_one one_lt_two 2
  rw [Real.fracLaplacianConst_one, abs_of_pos two_pos, rpow_one] at hriesz
  have hrhs : (2 : ℝ) * (2 * (1 / Real.pi))⁻¹ = Real.pi := by
    field_simp [pi_ne_zero]
  rw [hrhs] at hriesz
  have hcongr : ∫ z in Set.Ioi (0 : ℝ), (1 - cos (2 * z)) / z ^ ((1 : ℝ) + 1) =
      2 * ∫ u in Set.Ioi (0 : ℝ), Real.sinc u ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have hcos : 1 - cos (2 * z) = 2 * sin z ^ 2 := by
      have h2 := cos_two_mul z
      have hsc := sin_sq_add_cos_sq z
      linarith
    have hzpow : z ^ ((1 : ℝ) + 1) = z ^ 2 := by
      norm_num
    rw [hcos, hzpow, Real.sinc_of_ne_zero hz.ne']
    ring
  linarith [hriesz, hcongr]

/-- Full-line $L^2$ integral of `Real.sinc`: `∫ u : ℝ, Real.sinc u ^ 2 = π`. -/
theorem integral_sinc_sq : ∫ u : ℝ, Real.sinc u ^ 2 = Real.pi := by
  have heq : (fun u : ℝ ↦ Real.sinc u ^ 2) = fun u : ℝ ↦ Real.sinc |u| ^ 2 := by
    ext u
    rw [sinc_abs_eq]
  rw [heq, integral_comp_abs (f := fun u : ℝ ↦ Real.sinc u ^ 2), integral_sinc_sq_Ioi]
  ring

/-- Real-power $L^2$ integral of `|Real.sinc|`: `∫ u : ℝ, |Real.sinc u| ^ (2 : ℝ) = π`. -/
theorem integral_abs_sinc_sq : ∫ u : ℝ, |Real.sinc u| ^ (2 : ℝ) = Real.pi := by
  have heq : (fun u : ℝ ↦ |Real.sinc u| ^ (2 : ℝ)) = fun u : ℝ ↦ Real.sinc u ^ 2 := by
    ext u
    rw [rpow_two, sq_abs]
  rw [heq, integral_sinc_sq]

/-! ### Alternating Taylor Bounds and Sinc Envelope Inequalities -/

private lemma cos_le_deg4 {u : ℝ} (hu : 0 ≤ u) :
    cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (sin t - (t - t ^ 3 / 6)) t := by
      unfold f
      convert (((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t) using 1
      ring
    rw [hd.deriv]
    linarith [sin_gt_sub_cube ht]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma sin_le_deg5 {u : ℝ} (hu : 0 ≤ u) :
    sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) t := by
      unfold f
      convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t) using 1
      ring
    rw [hd.deriv]
    linarith [cos_le_deg4 ht.le]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma cos_ge_deg6 {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ cos u := by
  let f : ℝ → ℝ := fun t ↦ cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) t := by
      unfold f
      convert (hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720)) using 1
      ring
    rw [hd.deriv]
    linarith [sin_le_deg5 ht.le]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma sin_ge_deg7 {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 ≤ sin u := by
  let f : ℝ → ℝ := fun t ↦ sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
      unfold f
      convert (hasDerivAt_sin t).sub ((((hasDerivAt_id' t).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub
        ((hasDerivAt_pow 7 t).div_const 5040)) using 1
      ring
    rw [hd.deriv]
    linarith [cos_ge_deg6 ht.le]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma cos_le_deg8 {u : ℝ} (hu : 0 ≤ u) :
    cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t := by
      unfold f
      convert (((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub (hasDerivAt_cos t) using 1
      ring
    rw [hd.deriv]
    linarith [sin_ge_deg7 ht.le]
  have h0 : f 0 ≤ f u := hmono (by simp) hu hu
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma sin_mul_poly_sub_mul_cos_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 Real.pi) :
    0 < sin u * (1 - u ^ 2 / 3 - u ^ 4 / 45) - u * cos u := by
  have hu₀ : 0 < u := hu.1
  have hu_hi : u < 3.15 := hu.2.trans pi_lt_d2
  have ht_pos : 0 < u ^ 2 := sq_pos_of_pos hu₀
  have ht_lt : u ^ 2 < 10 := by nlinarith
  have hcos := cos_le_deg8 hu₀.le
  rcases le_or_gt 0 (1 - u ^ 2 / 3 - u ^ 4 / 45) with hr | hr
  · have ht_le_three : u ^ 2 ≤ 3 := by
      nlinarith [sq_nonneg (u ^ 2)]
    have hsin := sin_ge_deg7 hu₀.le
    have hmul : (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) * (1 - u ^ 2 / 3 - u ^ 4 / 45) ≤
        sin u * (1 - u ^ 2 / 3 - u ^ 4 / 45) :=
      mul_le_mul_of_nonneg_right hsin hr
    have hicos : u * cos u ≤
        u * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) :=
      mul_le_mul_of_nonneg_left hcos hu₀.le
    have hpoly : (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) * (1 - u ^ 2 / 3 - u ^ 4 / 45) -
        u * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) =
        u ^ 7 * (2 / 945 - (29 / 201600) * u ^ 2 + (1 / 226800) * u ^ 4) := by
      ring
    have hpos_factor : 0 < 2 / 945 - (29 / 201600) * u ^ 2 + (1 / 226800) * u ^ 4 := by
      nlinarith [sq_nonneg (u ^ 2)]
    have hu7 : 0 < u ^ 7 := pow_pos hu₀ 7
    nlinarith
  · have hsin := sin_le_deg5 hu₀.le
    have hmul : (u - u ^ 3 / 6 + u ^ 5 / 120) * (1 - u ^ 2 / 3 - u ^ 4 / 45) ≤
        sin u * (1 - u ^ 2 / 3 - u ^ 4 / 45) :=
      mul_le_mul_of_nonpos_right hsin hr.le
    have hicos : u * cos u ≤
        u * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) :=
      mul_le_mul_of_nonneg_left hcos hu₀.le
    have hpoly : (u - u ^ 3 / 6 + u ^ 5 / 120) * (1 - u ^ 2 / 3 - u ^ 4 / 45) -
        u * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) =
        u ^ 7 * ((1400 - 127 * u ^ 2) / 604800) := by
      ring
    have hu7 : 0 < u ^ 7 := pow_pos hu₀ 7
    have hpos_factor : 0 < (1400 - 127 * u ^ 2) / 604800 := by
      linarith
    nlinarith

/-- Quartic-exponential envelope for `Real.sinc` on `[-π, π]`:
`Real.sinc u ≤ Real.exp (-u ^ 2 / 6 - u ^ 4 / 180)`. -/
theorem sinc_le_exp_neg_sq_sub_pow_four {u : ℝ} (hu : |u| ≤ Real.pi) :
    Real.sinc u ≤ Real.exp (-u ^ 2 / 6 - u ^ 4 / 180) := by
  suffices hnonneg : ∀ x ∈ Set.Icc 0 Real.pi,
      Real.sinc x ≤ Real.exp (-x ^ 2 / 6 - x ^ 4 / 180) by
    have h := hnonneg |u| ⟨abs_nonneg u, hu⟩
    rwa [sinc_abs_eq, sq_abs, show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, sq_abs,
      show (u ^ 2) ^ 2 = u ^ 4 by ring] at h
  intro x hx
  let F : ℝ → ℝ := fun t ↦ Real.sinc t * Real.exp (t ^ 2 / 6 + t ^ 4 / 180)
  have hanti : AntitoneOn F (Set.Icc 0 Real.pi) := by
    refine (strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) (by fun_prop) fun t ht ↦ ?_).antitoneOn
    rw [interior_Icc] at ht
    have ht_ne : t ≠ 0 := ht.1.ne'
    have hdsinc := Real.hasDerivAt_sinc_of_ne_zero ht_ne
    have hdpoly : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 6 + r ^ 4 / 180) (t / 3 + t ^ 3 / 45) t := by
      convert ((hasDerivAt_pow 2 t).div_const 6).add ((hasDerivAt_pow 4 t).div_const 180) using 1
      ring
    have hdF : HasDerivAt F
        (-(Real.exp (t ^ 2 / 6 + t ^ 4 / 180) / t ^ 2) *
          (sin t * (1 - t ^ 2 / 3 - t ^ 4 / 45) - t * cos t)) t := by
      unfold F
      convert hdsinc.mul hdpoly.exp using 1
      rw [Real.sinc_of_ne_zero ht_ne]
      field_simp [ht_ne]
      ring
    rw [hdF.deriv]
    have hpos := sin_mul_poly_sub_mul_cos_pos ht
    have hexp : 0 < Real.exp (t ^ 2 / 6 + t ^ 4 / 180) / t ^ 2 :=
      div_pos (exp_pos _) (sq_pos_of_pos ht.1)
    nlinarith
  have hFx : F x ≤ F 0 := hanti ⟨le_rfl, pi_pos.le⟩ hx hx.1
  have hF0 : F 0 = 1 := by simp [F]
  rw [hF0] at hFx
  have hmul := mul_le_mul_of_nonneg_right hFx (exp_pos (-x ^ 2 / 6 - x ^ 4 / 180)).le
  calc
    Real.sinc x = F x * Real.exp (-x ^ 2 / 6 - x ^ 4 / 180) := by
      dsimp [F]
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
      rw [Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-x ^ 2 / 6 - x ^ 4 / 180) := hmul
    _ = Real.exp (-x ^ 2 / 6 - x ^ 4 / 180) := one_mul _

/-- Quadratic Gaussian upper bound for `Real.sinc` on `[-π, π]`:
`Real.sinc u ≤ Real.exp (-u ^ 2 / 6)`. -/
theorem sinc_le_exp_neg_sq_div_six {u : ℝ} (hu : |u| ≤ Real.pi) :
    Real.sinc u ≤ Real.exp (-u ^ 2 / 6) := by
  refine (sinc_le_exp_neg_sq_sub_pow_four hu).trans ?_
  rw [Real.exp_le_exp]
  have h4 : 0 ≤ u ^ 4 := by positivity
  linarith

/-- Exterior amplitude bound: for every `u : ℝ` with `π ≤ |u|`, `|Real.sinc u| ≤ 1 / 4`. -/
theorem abs_sinc_le_one_fourth_of_pi_le_abs {u : ℝ} (hu : Real.pi ≤ |u|) :
    |Real.sinc u| ≤ 1 / 4 := by
  suffices hpos : ∀ x : ℝ, Real.pi ≤ x → |Real.sinc x| ≤ 1 / 4 by
    simpa [sinc_abs_eq] using hpos |u| hu
  intro x hx
  have hx₀ : 0 < x := pi_pos.trans_le hx
  rcases le_or_gt x (4 * Real.pi / 3) with hx_lo | hx_hi
  · rw [Real.sinc_of_ne_zero hx₀.ne', abs_div, abs_of_pos hx₀]
    have hsin_eq : sin x = -sin (x - Real.pi) := by
      conv_lhs => rw [show x = (x - Real.pi) + Real.pi by ring, sin_add_pi]
    have hsub_nonneg : 0 ≤ x - Real.pi := sub_nonneg.mpr hx
    have hsin_nonneg : 0 ≤ sin (x - Real.pi) :=
      sin_nonneg_of_nonneg_of_le_pi hsub_nonneg (by linarith [pi_pos])
    have habs_sin : |sin x| ≤ x / 4 := by
      rw [hsin_eq, abs_neg, abs_of_nonneg hsin_nonneg]
      exact (sin_le hsub_nonneg).trans (by linarith)
    calc
      |sin x| / x ≤ (x / 4) / x := by gcongr
      _ = 1 / 4 := by field_simp [hx₀.ne']
  · calc
      |Real.sinc x| ≤ x⁻¹ := abs_sinc_le_inv hx₀
      _ ≤ (4 * Real.pi / 3)⁻¹ := inv_anti₀ (by positivity) hx_hi.le
      _ ≤ 1 / 4 := by
        rw [inv_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [pi_gt_three]

/-! ### Alternating Exponential Taylor Bounds -/

private lemma exp_neg_le_deg2 {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (Real.exp (-t) - (1 - t)) t := by
      unfold f
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_neg t).exp) using 1
      ring
    rw [hd.deriv]
    linarith [add_one_le_exp (-t)]
  have h0 : f 0 ≤ f w := hmono (by simp) hw hw
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma exp_neg_ge_deg3 {w : ℝ} (hw : 0 ≤ w) :
    1 - w + w ^ 2 / 2 - w ^ 3 / 6 ≤ Real.exp (-w) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (1 - t + t ^ 2 / 2 - Real.exp (-t)) t := by
      unfold f
      convert ((hasDerivAt_neg t).exp).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)) using 1
      ring
    rw [hd.deriv]
    linarith [exp_neg_le_deg2 ht.le]
  have h0 : f 0 ≤ f w := hmono (by simp) hw hw
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma exp_neg_le_deg4 {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (-w) ≤ 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) t := by
      unfold f
      convert (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_neg t).exp) using 1
      ring
    rw [hd.deriv]
    linarith [exp_neg_ge_deg3 ht.le]
  have h0 : f 0 ≤ f w := hmono (by simp) hw hw
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma exp_neg_ge_deg5 {w : ℝ} (hw : 0 ≤ w) :
    1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 - w ^ 5 / 120 ≤ Real.exp (-w) := by
  let f : ℝ → ℝ := fun t ↦
    Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - Real.exp (-t)) t := by
      unfold f
      convert ((hasDerivAt_neg t).exp).sub
        ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120)) using 1
      ring
    rw [hd.deriv]
    linarith [exp_neg_le_deg4 ht.le]
  have h0 : f 0 ≤ f w := hmono (by simp) hw hw
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private lemma one_sub_exp_neg_ge_deg6 {w : ℝ} (hw : 0 ≤ w) :
    w - w ^ 2 / 2 + w ^ 3 / 6 - w ^ 4 / 24 + w ^ 5 / 120 - w ^ 6 / 720 ≤ 1 - Real.exp (-w) := by
  let f : ℝ → ℝ := fun t ↦
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720 - Real.exp (-t)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt f
        (Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)) t := by
      unfold f
      convert (((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120)).add
        ((hasDerivAt_pow 6 t).div_const 720)).sub ((hasDerivAt_neg t).exp) using 1
      ring
    rw [hd.deriv]
    linarith [exp_neg_ge_deg5 ht.le]
  have h0 : f 0 ≤ f w := hmono (by simp) hw hw
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-! ### Case $p \ge 4$: Gaussian Plus Power-Law Tail -/

/-- Strict Ball sinc $L^p$ inequality in the regime `4 ≤ p`:
`∫ u : ℝ, |Real.sinc u| ^ p < π * √(2 / p)`. -/
theorem integral_abs_sinc_rpow_lt_of_four_le {p : ℝ} (hp : 4 ≤ p) :
    ∫ u : ℝ, |Real.sinc u| ^ p < Real.pi * Real.sqrt (2 / p) := by
  have hp₁ : 1 < p := by linarith
  have hp₀ : 0 < p := by linarith
  have hsymm : ∫ u : ℝ, |Real.sinc u| ^ p =
      2 * ∫ u in Set.Ioi (0 : ℝ), |Real.sinc u| ^ p := by
    have heq : (fun u : ℝ ↦ |Real.sinc u| ^ p) = fun u : ℝ ↦ |Real.sinc (|u|)| ^ p := by
      ext u
      rw [sinc_abs_eq]
    conv_lhs => rw [heq]
    exact integral_comp_abs (f := fun u : ℝ ↦ |Real.sinc u| ^ p)
  have hint_Ioi := integrableOn_abs_sinc_rpow_Ioi hp₁
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), |Real.sinc u| ^ p =
      (∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p) +
        ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ p := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hint_Ioi.mono_set (Set.Ioi_subset_Ioi pi_pos.le)),
      Set.Ioc_union_Ioi_eq_Ioi pi_pos.le]
  have hgauss_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(p / 6) * u ^ 2)) (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < p / 6)).integrableOn
  have hhead : ∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p ≤
      Real.sqrt (3 * Real.pi) / 2 * Real.sqrt (2 / p) := by
    have h1 : ∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p ≤
        ∫ u in Set.Ioc 0 Real.pi, Real.exp (-(p / 6) * u ^ 2) := by
      refine setIntegral_mono_on (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
        (hgauss_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
      have habs : |u| ≤ Real.pi := by rw [abs_of_pos hu.1]; exact hu.2
      rw [abs_of_nonneg (Real.sinc_nonneg habs)]
      calc
        Real.sinc u ^ p ≤ (Real.exp (-u ^ 2 / 6)) ^ p :=
          rpow_le_rpow (Real.sinc_nonneg habs)
            (sinc_le_exp_neg_sq_div_six habs) hp₀.le
        _ = Real.exp (-(p / 6) * u ^ 2) := by
          rw [← Real.exp_mul]
          congr 1
          ring
    have h2 : ∫ u in Set.Ioc 0 Real.pi, Real.exp (-(p / 6) * u ^ 2) ≤
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(p / 6) * u ^ 2) :=
      setIntegral_mono_set hgauss_int (ae_of_all _ fun u ↦ (exp_pos _).le)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have h3 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(p / 6) * u ^ 2) =
        Real.sqrt (3 * Real.pi) / 2 * Real.sqrt (2 / p) := by
      rw [integral_gaussian_Ioi (p / 6)]
      have hdiv : Real.pi / (p / 6) = (3 * Real.pi) * (2 / p) := by
        field_simp [hp₀.ne']
        ring
      rw [hdiv, Real.sqrt_mul (by positivity)]
      ring
    exact (h1.trans h2).trans_eq h3
  have htail : ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ p ≤ Real.pi ^ (1 - p) / (p - 1) := by
    have hrpow_int := integrableOn_Ioi_rpow_of_lt (a := -p) (c := Real.pi) (by linarith) pi_pos
    have h1 : ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ p ≤
        ∫ u in Set.Ioi Real.pi, u ^ (-p) := by
      refine setIntegral_mono_on (hint_Ioi.mono_set (Set.Ioi_subset_Ioi pi_pos.le))
        hrpow_int measurableSet_Ioi fun u (hu : Real.pi < u) ↦ ?_
      have hu₀ : 0 < u := pi_pos.trans hu
      calc
        |Real.sinc u| ^ p ≤ (u⁻¹) ^ p :=
          rpow_le_rpow (abs_nonneg _) (abs_sinc_le_inv hu₀) hp₀.le
        _ = u ^ (-p) := by rw [inv_rpow hu₀.le, rpow_neg hu₀.le]
    have h2 : ∫ u in Set.Ioi Real.pi, u ^ (-p) = Real.pi ^ (1 - p) / (p - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1) pi_pos,
        show -p + 1 = 1 - p by ring]
      have hne : (1 - p) ≠ 0 := by linarith
      have hne' : (p - 1) ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    exact h1.trans_eq h2
  have hsqrt_three_pi : Real.sqrt (3 * Real.pi) < 77 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have hpi := pi_lt_d2
    linarith
  have hpi_pow : Real.pi ^ (1 - p) ≤ 1 / 27 := by
    have h1 : Real.pi ^ (1 - p) ≤ Real.pi ^ (-3 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) (by linarith)
    have h2 : Real.pi ^ (-3 : ℝ) ≤ (3 : ℝ) ^ (-3 : ℝ) := by
      rw [rpow_neg pi_pos.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      exact inv_anti₀ (by positivity) (rpow_le_rpow (by norm_num) pi_gt_three.le (by norm_num))
    have h3 : (3 : ℝ) ^ (-3 : ℝ) = 1 / 27 := by norm_num
    exact h1.trans (h2.trans_eq h3)
  have hp_sub : (3 / 2 : ℝ) * Real.sqrt p ≤ p - 1 := by
    have hsq : ((3 / 2 : ℝ) * Real.sqrt p) ^ 2 ≤ (p - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp₀.le]
      nlinarith
    exact le_of_sq_le_sq hsq (by linarith)
  have hinv_sqrt_le : (Real.sqrt p)⁻¹ ≤ Real.sqrt (2 / p) := by
    rw [← Real.sqrt_inv, Real.sqrt_le_sqrt_iff (by positivity)]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hp₀.le
  have htail_two : 2 * (Real.pi ^ (1 - p) / (p - 1)) ≤
      (4 / 81 : ℝ) * Real.sqrt (2 / p) := by
    have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp₀
    calc
      2 * (Real.pi ^ (1 - p) / (p - 1))
          ≤ 2 * ((1 / 27 : ℝ) / ((3 / 2 : ℝ) * Real.sqrt p)) := by
            gcongr
      _ = (4 / 81 : ℝ) * (Real.sqrt p)⁻¹ := by
        field_simp [hsp_pos.ne']
        ring
      _ ≤ (4 / 81 : ℝ) * Real.sqrt (2 / p) := by gcongr
  have hsqrt_pos : 0 < Real.sqrt (2 / p) := Real.sqrt_pos.mpr (by positivity)
  calc
    ∫ u : ℝ, |Real.sinc u| ^ p
        = 2 * (∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p) +
            2 * ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ p := by
          rw [hsymm, hsplit, mul_add]
    _ ≤ Real.sqrt (3 * Real.pi) * Real.sqrt (2 / p) +
          (4 / 81 : ℝ) * Real.sqrt (2 / p) := by
        have hh : 2 * ∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p ≤
            Real.sqrt (3 * Real.pi) * Real.sqrt (2 / p) := by
          linarith [mul_le_mul_of_nonneg_left hhead zero_le_two]
        linarith [mul_le_mul_of_nonneg_left htail zero_le_two]
    _ = (Real.sqrt (3 * Real.pi) + 4 / 81) * Real.sqrt (2 / p) := by ring
    _ < Real.pi * Real.sqrt (2 / p) := by
        refine mul_lt_mul_of_pos_right ?_ hsqrt_pos
        linarith [pi_gt_d2]

/-! ### Case $2 < p \le 4$: Polynomial Moment Deficit via Bernstein Positivity -/

private lemma two_div_pi_gt : (3183 / 5000 : ℝ) < 2 / Real.pi := by
  rw [lt_div_iff₀ pi_pos]
  linarith [pi_lt_d4]

private lemma tail_sinc_sq_mass_ge :
    (389 / 5000 : ℝ) ≤ 1 - (2 / Real.pi) * ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 := by
  have hcont_poly : Continuous fun u : ℝ ↦ (1 - u ^ 2 / 6 + u ^ 4 / 120) ^ 2 := by fun_prop
  have hupper : ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 ≤
      ∫ u in (0 : ℝ)..Real.pi, (1 - u ^ 2 / 6 + u ^ 4 / 120) ^ 2 := by
    rw [intervalIntegral.integral_of_le pi_pos.le]
    refine setIntegral_mono_on
      ((continuous_sinc.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hcont_poly.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun u hu ↦ ?_
    have habs : |u| ≤ Real.pi := by rw [abs_of_pos hu.1]; exact hu.2
    have hsinc_nn : 0 ≤ Real.sinc u := Real.sinc_nonneg habs
    have hsinc_le : Real.sinc u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 := by
      rw [Real.sinc_of_ne_zero hu.1.ne']
      have hsin := sin_le_deg5 hu.1.le
      rw [div_le_iff₀ hu.1]
      linarith [show (1 - u ^ 2 / 6 + u ^ 4 / 120) * u = u - u ^ 3 / 6 + u ^ 5 / 120 by ring]
    exact pow_le_pow_left₀ hsinc_nn hsinc_le 2
  let G : ℝ → ℝ := fun u ↦
    u - u ^ 3 / 9 + (2 / 225 : ℝ) * u ^ 5 - (1 / 2520 : ℝ) * u ^ 7 + (1 / 129600 : ℝ) * u ^ 9
  have hftc : ∫ u in (0 : ℝ)..Real.pi, (1 - u ^ 2 / 6 + u ^ 4 / 120) ^ 2 = G Real.pi - G 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ ?_)
      (hcont_poly.intervalIntegrable 0 Real.pi)
    unfold G
    convert (((((hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const 9)).add
      ((hasDerivAt_pow 5 u).const_mul (2 / 225 : ℝ))).sub
      ((hasDerivAt_pow 7 u).const_mul (1 / 2520 : ℝ))).add
      ((hasDerivAt_pow 9 u).const_mul (1 / 129600 : ℝ))) using 1
    ring
  have hG0 : G 0 = 0 := by simp [G]
  have hmul : (2 / Real.pi) * (G Real.pi - G 0) =
      2 - (2 / 9 : ℝ) * Real.pi ^ 2 + (4 / 225 : ℝ) * Real.pi ^ 4 -
        (1 / 1260 : ℝ) * Real.pi ^ 6 + (1 / 64800 : ℝ) * Real.pi ^ 8 := by
    rw [hG0, sub_zero]
    dsimp [G]
    field_simp [pi_ne_zero]
    ring
  have hlo := pi_gt_d4
  have hhi := pi_lt_d4
  have hp2_lo : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by gcongr
  have hp4_hi : Real.pi ^ 4 ≤ (3.1416 : ℝ) ^ 4 := by gcongr
  have hp6_lo : (3.1415 : ℝ) ^ 6 ≤ Real.pi ^ 6 := by gcongr
  have hp8_hi : Real.pi ^ 8 ≤ (3.1416 : ℝ) ^ 8 := by gcongr
  have hnum : 1 - (2 - (2 / 9 : ℝ) * Real.pi ^ 2 + (4 / 225 : ℝ) * Real.pi ^ 4 -
      (1 / 1260 : ℝ) * Real.pi ^ 6 + (1 / 64800 : ℝ) * Real.pi ^ 8) ≥ 389 / 5000 := by
    linarith [show (389 / 5000 : ℝ) ≤ 1 - (2 - (2 / 9 : ℝ) * (3.1415 : ℝ) ^ 2 +
      (4 / 225 : ℝ) * (3.1416 : ℝ) ^ 4 - (1 / 1260 : ℝ) * (3.1415 : ℝ) ^ 6 +
      (1 / 64800 : ℝ) * (3.1416 : ℝ) ^ 8) by norm_num]
  have hstep : (2 / Real.pi) * ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 ≤
      (2 / Real.pi) * (G Real.pi - G 0) := by
    rw [← hftc]
    exact mul_le_mul_of_nonneg_left hupper (by positivity)
  linarith

private lemma one_fourth_rpow_le_poly_sq {s : ℝ} (hs₀ : 0 ≤ s) :
    (1 / 4 : ℝ) ^ s ≤
      (1 - (173 / 250 : ℝ) * s + (173 / 250 : ℝ) ^ 2 / 2 * s ^ 2 -
        (173 / 250 : ℝ) ^ 3 / 6 * s ^ 3 + (173 / 250 : ℝ) ^ 4 / 24 * s ^ 4) ^ 2 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(173 / 250 : ℝ)) := by
    have ha := exp_neg_ge_deg5 (w := (173 / 500 : ℝ)) (by norm_num)
    have ha_pos : (0 : ℝ) ≤ 1 - (173 / 500 : ℝ) + (173 / 500 : ℝ) ^ 2 / 2 -
        (173 / 500 : ℝ) ^ 3 / 6 + (173 / 500 : ℝ) ^ 4 / 24 - (173 / 500 : ℝ) ^ 5 / 120 := by
      norm_num
    have hsq : (1 / 2 : ℝ) ≤ (1 - (173 / 500 : ℝ) + (173 / 500 : ℝ) ^ 2 / 2 -
        (173 / 500 : ℝ) ^ 3 / 6 + (173 / 500 : ℝ) ^ 4 / 24 -
        (173 / 500 : ℝ) ^ 5 / 120) ^ 2 := by
      norm_num
    have hexp_sq : (Real.exp (-(173 / 500 : ℝ))) ^ 2 = Real.exp (-(173 / 250 : ℝ)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    exact hsq.trans ((pow_le_pow_left₀ ha_pos ha 2).trans_eq hexp_sq)
  let U : ℝ := 1 - (173 / 250 : ℝ) * s + (173 / 250 : ℝ) ^ 2 / 2 * s ^ 2 -
    (173 / 250 : ℝ) ^ 3 / 6 * s ^ 3 + (173 / 250 : ℝ) ^ 4 / 24 * s ^ 4
  have hhalf_s : (1 / 2 : ℝ) ^ s ≤ U := by
    calc
      (1 / 2 : ℝ) ^ s ≤ (Real.exp (-(173 / 250 : ℝ))) ^ s :=
        rpow_le_rpow (by norm_num) hhalf hs₀
      _ = Real.exp (-((173 / 250 : ℝ) * s)) := by
        rw [← Real.exp_mul]
        congr 1
        ring
      _ ≤ U := by
        have hdeg4 := exp_neg_le_deg4 (w := (173 / 250 : ℝ) * s) (by positivity)
        have hid : 1 - (173 / 250 : ℝ) * s + ((173 / 250 : ℝ) * s) ^ 2 / 2 -
            ((173 / 250 : ℝ) * s) ^ 3 / 6 + ((173 / 250 : ℝ) * s) ^ 4 / 24 = U := by
          dsimp [U]
          ring
        rwa [hid] at hdeg4
  have hquarter : (1 / 4 : ℝ) ^ s = ((1 / 2 : ℝ) ^ s) ^ 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
      mul_rpow (by norm_num) (by norm_num), sq]
  rw [hquarter]
  exact pow_le_pow_left₀ (by positivity) hhalf_s 2

private lemma integral_sincLoSq_mul_even_pow (m : ℕ) :
    ∫ u in (0 : ℝ)..3, (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2 * u ^ (2 * m) =
      3 ^ (2 * m + 1) / (2 * (m : ℝ) + 1) -
        (1 / 3 : ℝ) * (3 ^ (2 * m + 3) / (2 * (m : ℝ) + 3)) +
        (2 / 45 : ℝ) * (3 ^ (2 * m + 5) / (2 * (m : ℝ) + 5)) -
        (1 / 315 : ℝ) * (3 ^ (2 * m + 7) / (2 * (m : ℝ) + 7)) +
        (41 / 302400 : ℝ) * (3 ^ (2 * m + 9) / (2 * (m : ℝ) + 9)) -
        (1 / 302400 : ℝ) * (3 ^ (2 * m + 11) / (2 * (m : ℝ) + 11)) +
        (1 / 25401600 : ℝ) * (3 ^ (2 * m + 13) / (2 * (m : ℝ) + 13)) := by
  let F : ℝ → ℝ := fun u ↦
    u ^ (2 * m + 1) / (2 * (m : ℝ) + 1) -
      (1 / 3 : ℝ) * (u ^ (2 * m + 3) / (2 * (m : ℝ) + 3)) +
      (2 / 45 : ℝ) * (u ^ (2 * m + 5) / (2 * (m : ℝ) + 5)) -
      (1 / 315 : ℝ) * (u ^ (2 * m + 7) / (2 * (m : ℝ) + 7)) +
      (41 / 302400 : ℝ) * (u ^ (2 * m + 9) / (2 * (m : ℝ) + 9)) -
      (1 / 302400 : ℝ) * (u ^ (2 * m + 11) / (2 * (m : ℝ) + 11)) +
      (1 / 25401600 : ℝ) * (u ^ (2 * m + 13) / (2 * (m : ℝ) + 13))
  have hderiv : ∀ u : ℝ, HasDerivAt F
      ((1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2 * u ^ (2 * m)) u := by
    intro u
    have hp (k : ℕ) : HasDerivAt (fun t : ℝ ↦ t ^ (2 * m + k + 1) / (2 * (m : ℝ) + k + 1))
        (u ^ (2 * m + k)) u := by
      have hne : (2 * (m : ℝ) + k + 1) ≠ 0 := by positivity
      convert (hasDerivAt_pow (2 * m + k + 1) u).div_const (2 * (m : ℝ) + k + 1) using 1
      push_cast
      field_simp [hne]
    have h0 := hp 0
    have h2 := (hp 2).const_mul (1 / 3 : ℝ)
    have h4 := (hp 4).const_mul (2 / 45 : ℝ)
    have h6 := (hp 6).const_mul (1 / 315 : ℝ)
    have h8 := (hp 8).const_mul (41 / 302400 : ℝ)
    have h10 := (hp 10).const_mul (1 / 302400 : ℝ)
    have h12 := (hp 12).const_mul (1 / 25401600 : ℝ)
    unfold F
    convert (((((h0.sub h2).add h4).sub h6).add h8).sub h10).add h12 using 1
    · ext t
      norm_num [add_assoc]
    · simp only [pow_add]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]

private lemma sincLoSq_moment_bounds :
    (709 / 2500 : ℝ) ≤ ∫ u in (0 : ℝ)..3,
        (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2 * (u ^ 2 / 6 + u ^ 4 / 180) ∧
    (∫ u in (0 : ℝ)..3,
        (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2 *
          ((u ^ 2 / 6 + u ^ 4 / 180) ^ 2 / 2)) ≤ 7649 / 100000 ∧
    (1017 / 50000 : ℝ) ≤ ∫ u in (0 : ℝ)..3,
        (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2 *
          ((u ^ 2 / 6 + u ^ 4 / 180) ^ 3 / 6) ∧
    (∫ u in (0 : ℝ)..3,
        (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2 *
          ((u ^ 2 / 6 + u ^ 4 / 180) ^ 4 / 24)) ≤ 101 / 20000 ∧
    (23 / 20000 : ℝ) ≤ ∫ u in (0 : ℝ)..3,
        (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2 *
          ((u ^ 2 / 6 + u ^ 4 / 180) ^ 5 / 120) ∧
    (∫ u in (0 : ℝ)..3,
        (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2 *
          ((u ^ 2 / 6 + u ^ 4 / 180) ^ 6 / 720)) ≤ 1 / 4000 := by
  let Q : ℝ → ℝ := fun u ↦ (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2
  let M : ℕ → ℝ := fun m ↦
    3 ^ (2 * m + 1) / (2 * (m : ℝ) + 1) -
      (1 / 3 : ℝ) * (3 ^ (2 * m + 3) / (2 * (m : ℝ) + 3)) +
      (2 / 45 : ℝ) * (3 ^ (2 * m + 5) / (2 * (m : ℝ) + 5)) -
      (1 / 315 : ℝ) * (3 ^ (2 * m + 7) / (2 * (m : ℝ) + 7)) +
      (41 / 302400 : ℝ) * (3 ^ (2 * m + 9) / (2 * (m : ℝ) + 9)) -
      (1 / 302400 : ℝ) * (3 ^ (2 * m + 11) / (2 * (m : ℝ) + 11)) +
      (1 / 25401600 : ℝ) * (3 ^ (2 * m + 13) / (2 * (m : ℝ) + 13))
  have hm (m : ℕ) : ∫ u in (0 : ℝ)..3, Q u * u ^ (2 * m) = M m :=
    integral_sincLoSq_mul_even_pow m
  have hi (m : ℕ) : IntervalIntegrable (fun u ↦ Q u * u ^ (2 * m)) volume 0 3 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hadd {f₁ f₂ : ℝ → ℝ} (h₁ : IntervalIntegrable f₁ volume 0 3)
      (h₂ : IntervalIntegrable f₂ volume 0 3) :
      ∫ u in (0 : ℝ)..3, (f₁ u + f₂ u) = (∫ u in (0 : ℝ)..3, f₁ u) + ∫ u in (0 : ℝ)..3, f₂ u :=
    intervalIntegral.integral_add h₁ h₂
  have hcmul (c : ℝ) (m : ℕ) :
      ∫ u in (0 : ℝ)..3, c * (Q u * u ^ (2 * m)) = c * M m := by
    rw [intervalIntegral.integral_const_mul, hm]
  have hic (c : ℝ) (m : ℕ) : IntervalIntegrable (fun u ↦ c * (Q u * u ^ (2 * m))) volume 0 3 :=
    (hi m).const_mul c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun u : ℝ ↦ Q u * (u ^ 2 / 6 + u ^ 4 / 180)) =
        fun u ↦ (1 / 6 : ℝ) * (Q u * u ^ (2 * 1)) + (1 / 180 : ℝ) * (Q u * u ^ (2 * 2)) := by
      ext u; ring
    rw [heq, hadd (hic _ _) (hic _ _), hcmul, hcmul]
    norm_num [M]
  · have heq : (fun u : ℝ ↦ Q u * ((u ^ 2 / 6 + u ^ 4 / 180) ^ 2 / 2)) =
        fun u ↦ (1 / 72 : ℝ) * (Q u * u ^ (2 * 2)) +
          ((1 / 1080 : ℝ) * (Q u * u ^ (2 * 3)) + (1 / 64800 : ℝ) * (Q u * u ^ (2 * 4))) := by
      ext u; ring
    rw [heq, hadd (hic _ _) ((hic _ _).add (hic _ _)), hadd (hic _ _) (hic _ _),
      hcmul, hcmul, hcmul]
    norm_num [M]
  · have heq : (fun u : ℝ ↦ Q u * ((u ^ 2 / 6 + u ^ 4 / 180) ^ 3 / 6)) =
        fun u ↦ (1 / 1296 : ℝ) * (Q u * u ^ (2 * 3)) +
          ((1 / 12960 : ℝ) * (Q u * u ^ (2 * 4)) +
            ((1 / 388800 : ℝ) * (Q u * u ^ (2 * 5)) +
              (1 / 34992000 : ℝ) * (Q u * u ^ (2 * 6)))) := by
      ext u; ring
    rw [heq, hadd (hic _ _) ((hic _ _).add ((hic _ _).add (hic _ _))),
      hadd (hic _ _) ((hic _ _).add (hic _ _)), hadd (hic _ _) (hic _ _),
      hcmul, hcmul, hcmul, hcmul]
    norm_num [M]
  · have heq : (fun u : ℝ ↦ Q u * ((u ^ 2 / 6 + u ^ 4 / 180) ^ 4 / 24)) =
        fun u ↦ (1 / 31104 : ℝ) * (Q u * u ^ (2 * 4)) +
          ((1 / 233280 : ℝ) * (Q u * u ^ (2 * 5)) +
            ((1 / 4665600 : ℝ) * (Q u * u ^ (2 * 6)) +
              ((1 / 209952000 : ℝ) * (Q u * u ^ (2 * 7)) +
                (1 / 25194240000 : ℝ) * (Q u * u ^ (2 * 8))))) := by
      ext u; ring
    rw [heq, hadd (hic _ _) ((hic _ _).add ((hic _ _).add ((hic _ _).add (hic _ _)))),
      hadd (hic _ _) ((hic _ _).add ((hic _ _).add (hic _ _))),
      hadd (hic _ _) ((hic _ _).add (hic _ _)), hadd (hic _ _) (hic _ _),
      hcmul, hcmul, hcmul, hcmul, hcmul]
    norm_num [M]
  · have heq : (fun u : ℝ ↦ Q u * ((u ^ 2 / 6 + u ^ 4 / 180) ^ 5 / 120)) =
        fun u ↦ (1 / 933120 : ℝ) * (Q u * u ^ (2 * 5)) +
          ((1 / 5598720 : ℝ) * (Q u * u ^ (2 * 6)) +
            ((1 / 83980800 : ℝ) * (Q u * u ^ (2 * 7)) +
              ((1 / 2519424000 : ℝ) * (Q u * u ^ (2 * 8)) +
                ((1 / 151165440000 : ℝ) * (Q u * u ^ (2 * 9)) +
                  (1 / 22674816000000 : ℝ) * (Q u * u ^ (2 * 10)))))) := by
      ext u; ring
    rw [heq,
      hadd (hic _ _) ((hic _ _).add ((hic _ _).add ((hic _ _).add ((hic _ _).add (hic _ _))))),
      hadd (hic _ _) ((hic _ _).add ((hic _ _).add ((hic _ _).add (hic _ _)))),
      hadd (hic _ _) ((hic _ _).add ((hic _ _).add (hic _ _))),
      hadd (hic _ _) ((hic _ _).add (hic _ _)), hadd (hic _ _) (hic _ _),
      hcmul, hcmul, hcmul, hcmul, hcmul, hcmul]
    norm_num [M]
  · have heq : (fun u : ℝ ↦ Q u * ((u ^ 2 / 6 + u ^ 4 / 180) ^ 6 / 720)) =
        fun u ↦ (1 / 33592320 : ℝ) * (Q u * u ^ (2 * 6)) +
          ((1 / 167961600 : ℝ) * (Q u * u ^ (2 * 7)) +
            ((1 / 2015539200 : ℝ) * (Q u * u ^ (2 * 8)) +
              ((1 / 45349632000 : ℝ) * (Q u * u ^ (2 * 9)) +
                ((1 / 1813985280000 : ℝ) * (Q u * u ^ (2 * 10)) +
                  ((1 / 136048896000000 : ℝ) * (Q u * u ^ (2 * 11)) +
                    (1 / 24488801280000000 : ℝ) * (Q u * u ^ (2 * 12))))))) := by
      ext u; ring
    rw [heq,
      hadd (hic _ _) ((hic _ _).add ((hic _ _).add ((hic _ _).add ((hic _ _).add
        ((hic _ _).add (hic _ _)))))),
      hadd (hic _ _) ((hic _ _).add ((hic _ _).add ((hic _ _).add ((hic _ _).add (hic _ _))))),
      hadd (hic _ _) ((hic _ _).add ((hic _ _).add ((hic _ _).add (hic _ _)))),
      hadd (hic _ _) ((hic _ _).add ((hic _ _).add (hic _ _))),
      hadd (hic _ _) ((hic _ _).add (hic _ _)), hadd (hic _ _) (hic _ _),
      hcmul, hcmul, hcmul, hcmul, hcmul, hcmul, hcmul]
    norm_num [M]

private lemma head_deficit_integral_ge {s : ℝ} (hs₀ : 0 ≤ s) :
    (709 / 2500 : ℝ) * s - (7649 / 100000 : ℝ) * s ^ 2 + (1017 / 50000 : ℝ) * s ^ 3 -
        (101 / 20000 : ℝ) * s ^ 4 + (23 / 20000 : ℝ) * s ^ 5 - (1 / 4000 : ℝ) * s ^ 6 ≤
      ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s) := by
  have hint : IntegrableOn (fun u : ℝ ↦ Real.sinc u ^ 2 * (1 - Real.sinc u ^ s))
      (Set.Ioc 0 Real.pi) volume := by
    have hc : Continuous (fun u : ℝ ↦ |Real.sinc u| ^ 2 * (1 - |Real.sinc u| ^ s)) :=
      (continuous_sinc.abs.pow 2).mul
        (continuous_const.sub (continuous_sinc.abs.rpow_const fun _ ↦ Or.inr hs₀))
    refine (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioc
    have habs : |u| ≤ Real.pi := by rw [abs_of_pos hu.1]; exact hu.2
    dsimp only
    rw [abs_of_nonneg (Real.sinc_nonneg habs)]
  have hsub : Set.Ioc (0 : ℝ) 3 ⊆ Set.Ioc 0 Real.pi :=
    Set.Ioc_subset_Ioc_right pi_gt_three.le
  have hstep1 : ∫ u in Set.Ioc (0 : ℝ) 3, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s) ≤
      ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s) := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have habs : |u| ≤ Real.pi := by rw [abs_of_pos hu.1]; exact hu.2
    have hnn := Real.sinc_nonneg habs
    have hle1 : Real.sinc u ^ s ≤ 1 := rpow_le_one hnn (Real.sinc_le_one u) hs₀
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle1)
  let Q : ℝ → ℝ := fun u ↦ (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) ^ 2
  let g : ℝ → ℝ := fun u ↦ u ^ 2 / 6 + u ^ 4 / 180
  let E6 : ℝ → ℝ := fun w ↦ w - w ^ 2 / 2 + w ^ 3 / 6 - w ^ 4 / 24 + w ^ 5 / 120 - w ^ 6 / 720
  have hstep2 : ∫ u in (0 : ℝ)..3, Q u * E6 (s * g u) ≤
      ∫ u in Set.Ioc (0 : ℝ) 3, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s) := by
    have hcont_QE : Continuous fun u : ℝ ↦ Q u * E6 (s * g u) := by fun_prop
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    refine setIntegral_mono_on
      (hcont_QE.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (hint.mono_set hsub) measurableSet_Ioc fun u hu ↦ ?_
    have hu_pi : |u| ≤ Real.pi := by
      rw [abs_of_pos hu.1]
      exact hu.2.trans pi_gt_three.le
    have hpoly_nn : 0 ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040 := by
      have hsub9 : 0 ≤ 9 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hsos : 1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040 =
          (9 - u ^ 2) * ((1 / 5040 : ℝ) * (u ^ 2 - 33 / 2) ^ 2 + 361 / 6720) + 17 / 560 := by
        ring
      rw [hsos]
      positivity
    have hsinc_ge : 1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040 ≤ Real.sinc u := by
      rw [Real.sinc_of_ne_zero hu.1.ne', le_div_iff₀ hu.1]
      linarith [sin_ge_deg7 hu.1.le,
        show (1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040) * u =
          u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 by ring]
    have hQ_le : Q u ≤ Real.sinc u ^ 2 := pow_le_pow_left₀ hpoly_nn hsinc_ge 2
    have hsinc_exp : Real.sinc u ^ s ≤ Real.exp (-(s * g u)) := by
      calc
        Real.sinc u ^ s ≤ (Real.exp (-u ^ 2 / 6 - u ^ 4 / 180)) ^ s :=
          rpow_le_rpow (Real.sinc_nonneg hu_pi)
            (sinc_le_exp_neg_sq_sub_pow_four hu_pi) hs₀
        _ = Real.exp (-(s * g u)) := by
          rw [← Real.exp_mul]
          congr 1
          dsimp [g]
          ring
    have hexp_nn : 0 ≤ 1 - Real.exp (-(s * g u)) := by
      have hexp_le1 : Real.exp (-(s * g u)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hg_nn : 0 ≤ g u := by dsimp [g]; positivity
        nlinarith
      linarith
    calc
      Q u * E6 (s * g u) ≤ Q u * (1 - Real.exp (-(s * g u))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact one_sub_exp_neg_ge_deg6 (by dsimp [g]; positivity)
      _ ≤ Real.sinc u ^ 2 * (1 - Real.exp (-(s * g u))) :=
        mul_le_mul_of_nonneg_right hQ_le hexp_nn
      _ ≤ Real.sinc u ^ 2 * (1 - Real.sinc u ^ s) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := sincLoSq_moment_bounds
  have hsplit_int : ∫ u in (0 : ℝ)..3, Q u * E6 (s * g u) =
      s * (∫ u in (0 : ℝ)..3, Q u * g u) -
        s ^ 2 * (∫ u in (0 : ℝ)..3, Q u * (g u ^ 2 / 2)) +
        s ^ 3 * (∫ u in (0 : ℝ)..3, Q u * (g u ^ 3 / 6)) -
        s ^ 4 * (∫ u in (0 : ℝ)..3, Q u * (g u ^ 4 / 24)) +
        s ^ 5 * (∫ u in (0 : ℝ)..3, Q u * (g u ^ 5 / 120)) -
        s ^ 6 * (∫ u in (0 : ℝ)..3, Q u * (g u ^ 6 / 720)) := by
    have hi1 : IntervalIntegrable (fun u ↦ s * (Q u * g u)) volume 0 3 := by
      apply Continuous.intervalIntegrable; fun_prop
    have hi2 : IntervalIntegrable (fun u ↦ -(s ^ 2) * (Q u * (g u ^ 2 / 2))) volume 0 3 := by
      apply Continuous.intervalIntegrable; fun_prop
    have hi3 : IntervalIntegrable (fun u ↦ s ^ 3 * (Q u * (g u ^ 3 / 6))) volume 0 3 := by
      apply Continuous.intervalIntegrable; fun_prop
    have hi4 : IntervalIntegrable (fun u ↦ -(s ^ 4) * (Q u * (g u ^ 4 / 24))) volume 0 3 := by
      apply Continuous.intervalIntegrable; fun_prop
    have hi5 : IntervalIntegrable (fun u ↦ s ^ 5 * (Q u * (g u ^ 5 / 120))) volume 0 3 := by
      apply Continuous.intervalIntegrable; fun_prop
    have hi6 : IntervalIntegrable (fun u ↦ -(s ^ 6) * (Q u * (g u ^ 6 / 720))) volume 0 3 := by
      apply Continuous.intervalIntegrable; fun_prop
    have hfun : (fun u : ℝ ↦ Q u * E6 (s * g u)) =
        fun u ↦ s * (Q u * g u) +
          (-(s ^ 2) * (Q u * (g u ^ 2 / 2)) +
            (s ^ 3 * (Q u * (g u ^ 3 / 6)) +
              (-(s ^ 4) * (Q u * (g u ^ 4 / 24)) +
                (s ^ 5 * (Q u * (g u ^ 5 / 120)) +
                  -(s ^ 6) * (Q u * (g u ^ 6 / 720)))))) := by
      ext u; dsimp [E6]; ring
    rw [hfun,
      intervalIntegral.integral_add hi1 (hi2.add (hi3.add (hi4.add (hi5.add hi6)))),
      intervalIntegral.integral_add hi2 (hi3.add (hi4.add (hi5.add hi6))),
      intervalIntegral.integral_add hi3 (hi4.add (hi5.add hi6)),
      intervalIntegral.integral_add hi4 (hi5.add hi6),
      intervalIntegral.integral_add hi5 hi6]
    simp only [intervalIntegral.integral_const_mul]
    ring
  have hlo : (709 / 2500 : ℝ) * s - (7649 / 100000 : ℝ) * s ^ 2 + (1017 / 50000 : ℝ) * s ^ 3 -
      (101 / 20000 : ℝ) * s ^ 4 + (23 / 20000 : ℝ) * s ^ 5 - (1 / 4000 : ℝ) * s ^ 6 ≤
      ∫ u in (0 : ℝ)..3, Q u * E6 (s * g u) := by
    rw [hsplit_int]
    have h1 := mul_le_mul_of_nonneg_left hm1 hs₀
    have h2 := mul_le_mul_of_nonneg_left hm2 (sq_nonneg s)
    have h3 := mul_le_mul_of_nonneg_left hm3 (pow_nonneg hs₀ 3)
    have h4 := mul_le_mul_of_nonneg_left hm4 (pow_nonneg hs₀ 4)
    have h5 := mul_le_mul_of_nonneg_left hm5 (pow_nonneg hs₀ 5)
    have h6 := mul_le_mul_of_nonneg_left hm6 (pow_nonneg hs₀ 6)
    linarith
  exact hlo.trans (hstep2.trans hstep1)

private lemma poly_bernstein_steps {s : ℝ} (hs₀ : 0 ≤ s) (hs₂ : s ≤ 2) :
    let P1 := (709 / 2500 : ℝ) * s - (7649 / 100000 : ℝ) * s ^ 2 + (1017 / 50000 : ℝ) * s ^ 3 -
      (101 / 20000 : ℝ) * s ^ 4 + (23 / 20000 : ℝ) * s ^ 5 - (1 / 4000 : ℝ) * s ^ 6
    let U4 := 1 - (173 / 250 : ℝ) * s + (173 / 250 : ℝ) ^ 2 / 2 * s ^ 2 -
      (173 / 250 : ℝ) ^ 3 / 6 * s ^ 3 + (173 / 250 : ℝ) ^ 4 / 24 * s ^ 4
    let P2 := (173 / 125 : ℝ) * s - (95773 / 100000 : ℝ) * s ^ 2 +
      (44183 / 100000 : ℝ) * s ^ 3 - (1911 / 12500 : ℝ) * s ^ 4 +
      (3967 / 100000 : ℝ) * s ^ 5 - (763 / 100000 : ℝ) * s ^ 6 +
      (21 / 20000 : ℝ) * s ^ 7 - (1 / 10000 : ℝ) * s ^ 8
    let q3 := (27 / 100 : ℝ) * s - (97 / 1000 : ℝ) * s ^ 2 + (9 / 500 : ℝ) * s ^ 3
    0 ≤ P1 ∧ 0 ≤ P2 ∧ P2 ≤ 1 - U4 ^ 2 ∧
      q3 ≤ (3183 / 5000 : ℝ) * P1 + (389 / 5000 : ℝ) * P2 ∧
      0 ≤ 1 - q3 ∧ (2 + s) * (1 - q3) ^ 2 ≤ 2 := by
  have ht : 0 ≤ 2 - s := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb : (709 / 2500 : ℝ) * s - (7649 / 100000 : ℝ) * s ^ 2 + (1017 / 50000 : ℝ) * s ^ 3 -
        (101 / 20000 : ℝ) * s ^ 4 + (23 / 20000 : ℝ) * s ^ 5 - (1 / 4000 : ℝ) * s ^ 6 =
        s * ((709 / 80000 : ℝ) * (2 - s) ^ 5 + (63251 / 1600000 : ℝ) * s * (2 - s) ^ 4 +
          (14409 / 200000 : ℝ) * s ^ 2 * (2 - s) ^ 3 +
          (10609 / 160000 : ℝ) * s ^ 3 * (2 - s) ^ 2 +
          (12347 / 400000 : ℝ) * s ^ 4 * (2 - s) + (9099 / 1600000 : ℝ) * s ^ 5) := by
      ring
    rw [hb]
    positivity
  · have hb : (173 / 125 : ℝ) * s - (95773 / 100000 : ℝ) * s ^ 2 +
        (44183 / 100000 : ℝ) * s ^ 3 - (1911 / 12500 : ℝ) * s ^ 4 +
        (3967 / 100000 : ℝ) * s ^ 5 - (763 / 100000 : ℝ) * s ^ 6 +
        (21 / 20000 : ℝ) * s ^ 7 - (1 / 10000 : ℝ) * s ^ 8 =
        s * ((173 / 16000 : ℝ) * (2 - s) ^ 7 + (388627 / 6400000 : ℝ) * s * (2 - s) ^ 6 +
          (60433 / 400000 : ℝ) * s ^ 2 * (2 - s) ^ 5 +
          (1366083 / 6400000 : ℝ) * s ^ 3 * (2 - s) ^ 4 +
          (73583 / 400000 : ℝ) * s ^ 4 * (2 - s) ^ 3 +
          (616353 / 6400000 : ℝ) * s ^ 5 * (2 - s) ^ 2 +
          (11321 / 400000 : ℝ) * s ^ 6 * (2 - s) + (22889 / 6400000 : ℝ) * s ^ 7) := by
      ring
    rw [hb]
    positivity
  · have hdiff : 1 - (1 - (173 / 250 : ℝ) * s + (173 / 250 : ℝ) ^ 2 / 2 * s ^ 2 -
        (173 / 250 : ℝ) ^ 3 / 6 * s ^ 3 + (173 / 250 : ℝ) ^ 4 / 24 * s ^ 4) ^ 2 -
        ((173 / 125 : ℝ) * s - (95773 / 100000 : ℝ) * s ^ 2 +
          (44183 / 100000 : ℝ) * s ^ 3 - (1911 / 12500 : ℝ) * s ^ 4 +
          (3967 / 100000 : ℝ) * s ^ 5 - (763 / 100000 : ℝ) * s ^ 6 +
          (21 / 20000 : ℝ) * s ^ 7 - (1 / 10000 : ℝ) * s ^ 8) =
        (1 / 500000 : ℝ) * s ^ 2 + (347 / 187500000 : ℝ) * s ^ 3 +
          (36209 / 5859375000 : ℝ) * s ^ 4 + (2954593 / 3906250000000 : ℝ) * s ^ 5 +
          (15465417911 / 3515625000000000 : ℝ) * s ^ 6 +
          (23656513951397 / 4394531250000000000 : ℝ) * s ^ 7 +
          (76547071523908319 / 8789062500000000000000 : ℝ) * s ^ 8 := by
      ring
    have hnn : 0 ≤ (1 / 500000 : ℝ) * s ^ 2 + (347 / 187500000 : ℝ) * s ^ 3 +
        (36209 / 5859375000 : ℝ) * s ^ 4 + (2954593 / 3906250000000 : ℝ) * s ^ 5 +
        (15465417911 / 3515625000000000 : ℝ) * s ^ 6 +
        (23656513951397 / 4394531250000000000 : ℝ) * s ^ 7 +
        (76547071523908319 / 8789062500000000000000 : ℝ) * s ^ 8 := by
      positivity
    linarith
  · have hb : (3183 / 5000 : ℝ) * ((709 / 2500 : ℝ) * s - (7649 / 100000 : ℝ) * s ^ 2 +
        (1017 / 50000 : ℝ) * s ^ 3 - (101 / 20000 : ℝ) * s ^ 4 +
        (23 / 20000 : ℝ) * s ^ 5 - (1 / 4000 : ℝ) * s ^ 6) +
        (389 / 5000 : ℝ) * ((173 / 125 : ℝ) * s - (95773 / 100000 : ℝ) * s ^ 2 +
          (44183 / 100000 : ℝ) * s ^ 3 - (1911 / 12500 : ℝ) * s ^ 4 +
          (3967 / 100000 : ℝ) * s ^ 5 - (763 / 100000 : ℝ) * s ^ 6 +
          (21 / 20000 : ℝ) * s ^ 7 - (1 / 10000 : ℝ) * s ^ 8) -
        ((27 / 100 : ℝ) * s - (97 / 1000 : ℝ) * s ^ 2 + (9 / 500 : ℝ) * s ^ 3) =
        s * ((227687 / 1600000000 : ℝ) * (2 - s) ^ 7 +
          (4693429 / 8000000000 : ℝ) * s * (2 - s) ^ 6 +
          (23168287 / 16000000000 : ℝ) * s ^ 2 * (2 - s) ^ 5 +
          (39620121 / 16000000000 : ℝ) * s ^ 3 * (2 - s) ^ 4 +
          (10620289 / 4000000000 : ℝ) * s ^ 4 * (2 - s) ^ 3 +
          (6351489 / 4000000000 : ℝ) * s ^ 5 * (2 - s) ^ 2 +
          (7044071 / 16000000000 : ℝ) * s ^ 6 * (2 - s) +
          (432969 / 16000000000 : ℝ) * s ^ 7) := by
      ring
    have hnn : 0 ≤ s * ((227687 / 1600000000 : ℝ) * (2 - s) ^ 7 +
        (4693429 / 8000000000 : ℝ) * s * (2 - s) ^ 6 +
        (23168287 / 16000000000 : ℝ) * s ^ 2 * (2 - s) ^ 5 +
        (39620121 / 16000000000 : ℝ) * s ^ 3 * (2 - s) ^ 4 +
        (10620289 / 4000000000 : ℝ) * s ^ 4 * (2 - s) ^ 3 +
        (6351489 / 4000000000 : ℝ) * s ^ 5 * (2 - s) ^ 2 +
        (7044071 / 16000000000 : ℝ) * s ^ 6 * (2 - s) +
        (432969 / 16000000000 : ℝ) * s ^ 7) := by
      positivity
    linarith
  · have hb : 1 - ((27 / 100 : ℝ) * s - (97 / 1000 : ℝ) * s ^ 2 + (9 / 500 : ℝ) * s ^ 3) =
        (1 / 8 : ℝ) * (2 - s) ^ 3 + (123 / 400 : ℝ) * s * (2 - s) ^ 2 +
          (577 / 2000 : ℝ) * s ^ 2 * (2 - s) + (11 / 125 : ℝ) * s ^ 3 := by
      ring
    rw [hb]
    positivity
  · have hb : 2 - (2 + s) *
        (1 - ((27 / 100 : ℝ) * s - (97 / 1000 : ℝ) * s ^ 2 + (9 / 500 : ℝ) * s ^ 3)) ^ 2 =
        s * ((1 / 800 : ℝ) * (2 - s) ^ 6 + (1231 / 160000 : ℝ) * s * (2 - s) ^ 5 +
          (2817 / 200000 : ℝ) * s ^ 2 * (2 - s) ^ 4 +
          (42671 / 4000000 : ℝ) * s ^ 3 * (2 - s) ^ 3 +
          (5289 / 2000000 : ℝ) * s ^ 4 * (2 - s) ^ 2 +
          (79 / 1000000 : ℝ) * s ^ 5 * (2 - s) + (137 / 1000000 : ℝ) * s ^ 6) := by
      ring
    have hnn : 0 ≤ s * ((1 / 800 : ℝ) * (2 - s) ^ 6 + (1231 / 160000 : ℝ) * s * (2 - s) ^ 5 +
        (2817 / 200000 : ℝ) * s ^ 2 * (2 - s) ^ 4 +
        (42671 / 4000000 : ℝ) * s ^ 3 * (2 - s) ^ 3 +
        (5289 / 2000000 : ℝ) * s ^ 4 * (2 - s) ^ 2 +
        (79 / 1000000 : ℝ) * s ^ 5 * (2 - s) + (137 / 1000000 : ℝ) * s ^ 6) := by
      positivity
    linarith

private lemma integral_abs_sinc_rpow_le_of_mem_Icc {p : ℝ} (hp₂ : 2 ≤ p) (hp₄ : p ≤ 4) :
    ∫ u : ℝ, |Real.sinc u| ^ p ≤ Real.pi * Real.sqrt (2 / p) := by
  let s : ℝ := p - 2
  have hs₀ : 0 ≤ s := by dsimp [s]; linarith
  have hs₂ : s ≤ 2 := by dsimp [s]; linarith
  have hp_eq : p = 2 + s := by dsimp [s]; ring
  have hp₁ : 1 < p := by linarith
  have hint_p := integrableOn_abs_sinc_rpow_Ioi hp₁
  have hint_2 : IntegrableOn (fun u : ℝ ↦ Real.sinc u ^ 2) (Set.Ioi 0) volume := by
    refine (integrableOn_abs_sinc_rpow_Ioi one_lt_two).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [rpow_two, sq_abs]
  have hsymm_p : ∫ u : ℝ, |Real.sinc u| ^ p =
      2 * ∫ u in Set.Ioi (0 : ℝ), |Real.sinc u| ^ p := by
    have heq : (fun u : ℝ ↦ |Real.sinc u| ^ p) = fun u : ℝ ↦ |Real.sinc (|u|)| ^ p := by
      ext u; rw [sinc_abs_eq]
    conv_lhs => rw [heq]
    exact integral_comp_abs (f := fun u : ℝ ↦ |Real.sinc u| ^ p)
  have hsplit_p : ∫ u in Set.Ioi (0 : ℝ), |Real.sinc u| ^ p =
      (∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p) +
        ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ p := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_p.mono_set Set.Ioc_subset_Ioi_self)
      (hint_p.mono_set (Set.Ioi_subset_Ioi pi_pos.le)),
      Set.Ioc_union_Ioi_eq_Ioi pi_pos.le]
  have hsplit_2 : ∫ u in Set.Ioi (0 : ℝ), Real.sinc u ^ 2 =
      (∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2) +
        ∫ u in Set.Ioi Real.pi, Real.sinc u ^ 2 := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_2.mono_set Set.Ioc_subset_Ioi_self)
      (hint_2.mono_set (Set.Ioi_subset_Ioi pi_pos.le)),
      Set.Ioc_union_Ioi_eq_Ioi pi_pos.le]
  have hhead_eq : ∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p =
      (∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2) -
        ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s) := by
    have hint_diff : IntegrableOn (fun u : ℝ ↦ Real.sinc u ^ 2 * (1 - Real.sinc u ^ s))
        (Set.Ioc 0 Real.pi) volume := by
      have hc : Continuous (fun u : ℝ ↦ |Real.sinc u| ^ 2 * (1 - |Real.sinc u| ^ s)) :=
        (continuous_sinc.abs.pow 2).mul
          (continuous_const.sub (continuous_sinc.abs.rpow_const fun _ ↦ Or.inr hs₀))
      refine (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun u hu ↦ ?_) measurableSet_Ioc
      have habs : |u| ≤ Real.pi := by rw [abs_of_pos hu.1]; exact hu.2
      dsimp only
      rw [abs_of_nonneg (Real.sinc_nonneg habs)]
    rw [← integral_sub (hint_2.mono_set Set.Ioc_subset_Ioi_self) hint_diff]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have habs : |u| ≤ Real.pi := by rw [abs_of_pos hu.1]; exact hu.2
    have hnn := Real.sinc_nonneg habs
    rw [abs_of_nonneg hnn, hp_eq, rpow_add' hnn (by linarith), rpow_two]
    ring
  have htail_le : ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ p ≤
      (1 / 4 : ℝ) ^ s * ∫ u in Set.Ioi Real.pi, Real.sinc u ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_p.mono_set (Set.Ioi_subset_Ioi pi_pos.le))
      ((hint_2.mono_set (Set.Ioi_subset_Ioi pi_pos.le)).const_mul _) measurableSet_Ioi
      fun u (hu : Real.pi < u) ↦ ?_
    have habs : Real.pi ≤ |u| := hu.le.trans (le_abs_self u)
    rw [hp_eq, rpow_add' (abs_nonneg _) (by linarith), rpow_two, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (abs_nonneg _) (abs_sinc_le_one_fourth_of_pi_le_abs habs) hs₀) (sq_nonneg _)
  have hT2_eq : (2 / Real.pi) * ∫ u in Set.Ioi Real.pi, Real.sinc u ^ 2 =
      1 - (2 / Real.pi) * ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 := by
    have h := integral_sinc_sq_Ioi
    rw [hsplit_2] at h
    have hmul := congr_arg (fun x : ℝ ↦ (2 / Real.pi) * x) h
    rw [mul_add] at hmul
    have hr : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [pi_ne_zero]
    linarith
  have hnorm_le : (1 / Real.pi) * ∫ u : ℝ, |Real.sinc u| ^ p ≤
      1 - ((2 / Real.pi) * (∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s)) +
        (1 - (1 / 4 : ℝ) ^ s) *
          (1 - (2 / Real.pi) * ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2)) := by
    have h1 : (1 / Real.pi) * ∫ u : ℝ, |Real.sinc u| ^ p ≤
        (2 / Real.pi) * ((∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p) +
          (1 / 4 : ℝ) ^ s * ∫ u in Set.Ioi Real.pi, Real.sinc u ^ 2) := by
      have hrewrite : (1 / Real.pi) *
          (2 * ((∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p) +
            ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ p)) =
          (2 / Real.pi) * ((∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ p) +
            ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ p) := by
        ring
      rw [hsymm_p, hsplit_p, hrewrite]
      exact mul_le_mul_of_nonneg_left (add_le_add_right htail_le _) (by positivity)
    rw [hhead_eq] at h1
    rw [← hT2_eq]
    have hid : (2 / Real.pi) * (((∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2) -
          ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s)) +
        (1 / 4 : ℝ) ^ s * ∫ u in Set.Ioi Real.pi, Real.sinc u ^ 2) =
        ((2 / Real.pi) * (∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2) +
          (2 / Real.pi) * ∫ u in Set.Ioi Real.pi, Real.sinc u ^ 2) -
        ((2 / Real.pi) * (∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s)) +
          (1 - (1 / 4 : ℝ) ^ s) * ((2 / Real.pi) * ∫ u in Set.Ioi Real.pi, Real.sinc u ^ 2)) := by
      ring
    have hsum1 : (2 / Real.pi) * (∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2) +
        (2 / Real.pi) * ∫ u in Set.Ioi Real.pi, Real.sinc u ^ 2 = 1 := by
      linarith [hT2_eq]
    linarith
  obtain ⟨hP1_nn, hP2_nn, hP2_le, hq3_le, h1_sub_q3_nn, hfinal⟩ := poly_bernstein_steps hs₀ hs₂
  let q3 : ℝ := (27 / 100 : ℝ) * s - (97 / 1000 : ℝ) * s ^ 2 + (9 / 500 : ℝ) * s ^ 3
  have hhead_ge := head_deficit_integral_ge hs₀
  have hT2_ge := tail_sinc_sq_mass_ge
  have h14_ge : 1 - (1 - (173 / 250 : ℝ) * s + (173 / 250 : ℝ) ^ 2 / 2 * s ^ 2 -
      (173 / 250 : ℝ) ^ 3 / 6 * s ^ 3 + (173 / 250 : ℝ) ^ 4 / 24 * s ^ 4) ^ 2 ≤
      1 - (1 / 4 : ℝ) ^ s := by
    linarith [one_fourth_rpow_le_poly_sq hs₀]
  have hterm1 : (3183 / 5000 : ℝ) *
      ((709 / 2500 : ℝ) * s - (7649 / 100000 : ℝ) * s ^ 2 + (1017 / 50000 : ℝ) * s ^ 3 -
        (101 / 20000 : ℝ) * s ^ 4 + (23 / 20000 : ℝ) * s ^ 5 - (1 / 4000 : ℝ) * s ^ 6) ≤
      (2 / Real.pi) * ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2 * (1 - Real.sinc u ^ s) := by
    calc
      _ ≤ (2 / Real.pi) *
          ((709 / 2500 : ℝ) * s - (7649 / 100000 : ℝ) * s ^ 2 + (1017 / 50000 : ℝ) * s ^ 3 -
            (101 / 20000 : ℝ) * s ^ 4 + (23 / 20000 : ℝ) * s ^ 5 - (1 / 4000 : ℝ) * s ^ 6) :=
        mul_le_mul_of_nonneg_right two_div_pi_gt.le hP1_nn
      _ ≤ _ := mul_le_mul_of_nonneg_left hhead_ge (by positivity)
  have hterm2 : (389 / 5000 : ℝ) *
      ((173 / 125 : ℝ) * s - (95773 / 100000 : ℝ) * s ^ 2 +
        (44183 / 100000 : ℝ) * s ^ 3 - (1911 / 12500 : ℝ) * s ^ 4 +
        (3967 / 100000 : ℝ) * s ^ 5 - (763 / 100000 : ℝ) * s ^ 6 +
        (21 / 20000 : ℝ) * s ^ 7 - (1 / 10000 : ℝ) * s ^ 8) ≤
      (1 - (1 / 4 : ℝ) ^ s) *
        (1 - (2 / Real.pi) * ∫ u in Set.Ioc 0 Real.pi, Real.sinc u ^ 2) := by
    have hP2_14 := hP2_le.trans h14_ge
    calc
      _ ≤ (1 - (1 / 4 : ℝ) ^ s) * (389 / 5000 : ℝ) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hP2_14 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hT2_ge (hP2_nn.trans hP2_14)
  have hle_1_sub_q3 : (1 / Real.pi) * ∫ u : ℝ, |Real.sinc u| ^ p ≤ 1 - q3 := by
    dsimp only [q3]
    linarith [hnorm_le, hterm1, hterm2, hq3_le]
  have h1_sub_le_sqrt : 1 - q3 ≤ Real.sqrt (2 / p) := by
    rw [Real.le_sqrt h1_sub_q3_nn (by positivity), le_div_iff₀ (by linarith : 0 < p), hp_eq,
      mul_comm]
    exact hfinal
  have hdiv_le : (1 / Real.pi) * ∫ u : ℝ, |Real.sinc u| ^ p ≤ Real.sqrt (2 / p) :=
    hle_1_sub_q3.trans h1_sub_le_sqrt
  have hmul_pi := mul_le_mul_of_nonneg_left hdiv_le pi_pos.le
  rwa [← mul_assoc, mul_one_div_cancel pi_ne_zero, one_mul] at hmul_pi

/-! ### Ball's Sinc $L^p$ Inequality and Scaled Corollary -/

/-- **Ball's one-dimensional sinc $L^p$ inequality** (K. Ball, *Cube slicing in $\mathbb{R}^n$*,
1986, Lemma 3): for every `p ≥ 2`, `∫ u : ℝ, |Real.sinc u| ^ p ≤ π * √(2 / p)`. -/
theorem integral_abs_sinc_rpow_le {p : ℝ} (hp : 2 ≤ p) :
    ∫ u : ℝ, |Real.sinc u| ^ p ≤ Real.pi * Real.sqrt (2 / p) := by
  rcases le_or_gt p 4 with hp₄ | hp₄
  · exact integral_abs_sinc_rpow_le_of_mem_Icc hp hp₄
  · exact (integral_abs_sinc_rpow_lt_of_four_le hp₄.le).le

/-- Scaled form of Ball's sinc $L^p$ inequality: for `a ≠ 0` and `p ≥ 2`,
`∫ t : ℝ, |Real.sinc (a * t)| ^ p ≤ (π / |a|) * √(2 / p)`. -/
theorem integral_abs_sinc_mul_rpow_le {a p : ℝ} (ha : a ≠ 0) (hp : 2 ≤ p) :
    ∫ t : ℝ, |Real.sinc (a * t)| ^ p ≤ Real.pi / |a| * Real.sqrt (2 / p) := by
  rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ |Real.sinc u| ^ p) a, smul_eq_mul, abs_inv]
  have habs : 0 < |a| := abs_pos.mpr ha
  calc
    |a|⁻¹ * ∫ y : ℝ, |Real.sinc y| ^ p
        ≤ |a|⁻¹ * (Real.pi * Real.sqrt (2 / p)) :=
      mul_le_mul_of_nonneg_left (integral_abs_sinc_rpow_le hp) (inv_nonneg.mpr habs.le)
    _ = Real.pi / |a| * Real.sqrt (2 / p) := by ring

/-! ### Endpoint Attainment, Strictness, and Divergence / Sharpness Witnesses -/

/-- Sharp endpoint attainment of Ball's sinc $L^p$ inequality at `p = 2`. -/
theorem integral_abs_sinc_rpow_two :
    ∫ u : ℝ, |Real.sinc u| ^ (2 : ℝ) = Real.pi * Real.sqrt (2 / 2) := by
  rw [integral_abs_sinc_sq, div_self two_ne_zero, Real.sqrt_one, mul_one]

/-- Strict inequality in Ball's sinc $L^p$ inequality at `p = 4`. -/
theorem integral_abs_sinc_pow_four_lt :
    ∫ u : ℝ, |Real.sinc u| ^ (4 : ℝ) < Real.pi * Real.sqrt (2 / 4) :=
  integral_abs_sinc_rpow_lt_of_four_le le_rfl

private lemma abs_sinc_ge_on_arch (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioc (((k : ℝ) + 1 / 4) * Real.pi) (((k : ℝ) + 3 / 4) * Real.pi)) :
    (2 * Real.pi * ((k : ℝ) + 1))⁻¹ ≤ |Real.sinc u| := by
  have hu₀ : 0 < u := lt_trans (by positivity [pi_pos]) hu.1
  have hu_hi : u ≤ ((k : ℝ) + 1) * Real.pi := by linarith [pi_pos, hu.2]
  let θ : ℝ := u - (k : ℝ) * Real.pi
  have hθ_lo : Real.pi / 4 ≤ θ := by dsimp [θ]; linarith [hu.1]
  have hθ_hi : θ ≤ 3 * Real.pi / 4 := by dsimp [θ]; linarith [hu.2]
  have hsin_eq : |sin u| = sin θ := by
    have hu_eq : u = θ + (k : ℝ) * Real.pi := by dsimp [θ]; ring
    have hθ_nn : 0 ≤ sin θ :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [hu_eq, sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hθ_nn]
  have hsin_quarter : (1 / 2 : ℝ) ≤ sin (Real.pi / 4) := by
    rw [sin_pi_div_four]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt zero_le_one zero_le_two]
      norm_num
    linarith
  have hsin_θ : (1 / 2 : ℝ) ≤ sin θ := by
    rcases le_or_gt θ (Real.pi / 2) with hhalf | hhalf
    · exact hsin_quarter.trans (sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [pi_pos]) hhalf hθ_lo)
    · have hsub_lo : Real.pi / 4 ≤ Real.pi - θ := by linarith
      have hsub_hi : Real.pi - θ ≤ Real.pi / 2 := by linarith
      rw [← sin_pi_sub]
      exact hsin_quarter.trans (sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [pi_pos]) hsub_hi hsub_lo)
  rw [Real.sinc_of_ne_zero hu₀.ne', abs_div, abs_of_pos hu₀, hsin_eq]
  calc
    (2 * Real.pi * ((k : ℝ) + 1))⁻¹
        = (1 / 2 : ℝ) / (((k : ℝ) + 1) * Real.pi) := by field_simp [pi_ne_zero]
    _ ≤ sin θ / u := div_le_div₀ (by positivity) hsin_θ hu₀ hu_hi

private lemma sum_arch_rpow_le_integral {p : ℝ} (hp : 1 ≤ p)
    (hint : Integrable (fun u : ℝ ↦ |Real.sinc u| ^ p) volume) (N : ℕ) :
    (∑ k ∈ Finset.range N,
        (Real.pi / 2) * ((2 * Real.pi * ((k : ℝ) + 1))⁻¹) ^ p) ≤
      ∫ u : ℝ, |Real.sinc u| ^ p := by
  let J : ℕ → Set ℝ := fun k ↦
    Set.Ioc (((k : ℝ) + 1 / 4) * Real.pi) (((k : ℝ) + 3 / 4) * Real.pi)
  have hmeas : ∀ k ∈ Finset.range N, MeasurableSet (J k) := fun _ _ ↦ measurableSet_Ioc
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) J := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro u ⟨hui, huj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.add_one_le_iff.mpr hlt
      have : ((i : ℝ) + 3 / 4) * Real.pi < ((j : ℝ) + 1 / 4) * Real.pi := by
        nlinarith [pi_pos]
      linarith [hui.2, huj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.add_one_le_iff.mpr hgt
      have : ((j : ℝ) + 3 / 4) * Real.pi < ((i : ℝ) + 1 / 4) * Real.pi := by
        nlinarith [pi_pos]
      linarith [huj.2, hui.1]
  have hstep1 : (∑ k ∈ Finset.range N,
      (Real.pi / 2) * ((2 * Real.pi * ((k : ℝ) + 1))⁻¹) ^ p) ≤
      ∑ k ∈ Finset.range N, ∫ u in J k, |Real.sinc u| ^ p := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hconst : (Real.pi / 2) * ((2 * Real.pi * ((k : ℝ) + 1))⁻¹) ^ p =
        ∫ _ in J k, ((2 * Real.pi * ((k : ℝ) + 1))⁻¹) ^ p := by
      rw [setIntegral_const, smul_eq_mul]
      have hvol : volume.real (J k) = Real.pi / 2 := by
        dsimp [J]
        rw [Real.volume_real_Ioc_of_le (by linarith [pi_pos])]
        ring
      rw [hvol]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp [J]))
      hint.integrableOn measurableSet_Ioc fun u hu ↦ ?_
    exact rpow_le_rpow (by positivity) (abs_sinc_ge_on_arch k hu) (by linarith)
  have hstep2 : (∑ k ∈ Finset.range N, ∫ u in J k, |Real.sinc u| ^ p) =
      ∫ u in ⋃ k ∈ Finset.range N, J k, |Real.sinc u| ^ p :=
    (integral_biUnion_finset (Finset.range N) hmeas hdisj fun _ _ ↦ hint.integrableOn).symm
  have hstep3 : ∫ u in ⋃ k ∈ Finset.range N, J k, |Real.sinc u| ^ p ≤
      ∫ u : ℝ, |Real.sinc u| ^ p := by
    conv_rhs => rw [← Measure.restrict_univ (μ := volume)]
    exact setIntegral_mono_set hint.integrableOn
      (ae_of_all _ fun u ↦ rpow_nonneg (abs_nonneg _) p)
      (Eventually.of_forall (Set.subset_univ _))
  exact (hstep1.trans_eq hstep2).trans hstep3

/-- Divergence at the `L¹` endpoint `p = 1`: `u ↦ |Real.sinc u|` is not Lebesgue integrable
on `ℝ`. -/
theorem not_integrable_abs_sinc : ¬ Integrable (fun u : ℝ ↦ |Real.sinc u|) volume := by
  intro hint
  have hint1 : Integrable (fun u : ℝ ↦ |Real.sinc u| ^ (1 : ℝ)) volume := by
    simpa using hint
  obtain ⟨N, hN⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (4 * ∫ u : ℝ, |Real.sinc u|)).exists
  have harch := sum_arch_rpow_le_integral le_rfl hint1 N
  have hsimp : (∑ k ∈ Finset.range N,
      (Real.pi / 2) * ((2 * Real.pi * ((k : ℝ) + 1))⁻¹) ^ (1 : ℝ)) =
      (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rpow_one]
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [pi_ne_zero, hk_ne]
    ring
  have hint_eq : ∫ u : ℝ, |Real.sinc u| ^ (1 : ℝ) = ∫ u : ℝ, |Real.sinc u| := by
    simp
  rw [hsimp, hint_eq] at harch
  linarith

/-- Sharpness of the hypothesis `2 ≤ p` in Ball's sinc $L^p$ inequality: there exists an
integrable exponent `p ∈ (1, 2)` for which `π * √(2 / p) < ∫ u : ℝ, |Real.sinc u| ^ p`. -/
theorem exists_mem_Ioo_one_two_integral_abs_sinc_rpow_gt :
    ∃ p ∈ Set.Ioo (1 : ℝ) 2, Real.pi * Real.sqrt (2 / p) < ∫ u : ℝ, |Real.sinc u| ^ p := by
  obtain ⟨N, hN⟩ :=
    (tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (8 * Real.pi)).exists
  let Φ : ℝ → ℝ := fun p ↦
    ∑ k ∈ Finset.range N, (Real.pi / 2) * ((2 * Real.pi * ((k : ℝ) + 1))⁻¹) ^ p
  have hcont : Continuous Φ := by
    dsimp [Φ]
    classical
    induction (Finset.range N) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      refine (continuous_const.mul ?_).add ih
      exact continuous_const.rpow continuous_id fun _ ↦ Or.inl (by positivity)
  have hΦ1 : 2 * Real.pi < Φ 1 := by
    have heq : Φ 1 = (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) := by
      dsimp [Φ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [rpow_one]
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [pi_ne_zero, hk_ne]
      ring
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (Φ 1 - 2 * Real.pi) (by linarith)
  let p : ℝ := 1 + min (δ / 2) (1 / 2)
  have hp_mem : p ∈ Set.Ioo (1 : ℝ) 2 := by
    refine ⟨?_, ?_⟩
    · have : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      dsimp [p]; linarith
    · have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      dsimp [p]; linarith
  have hdist : dist p 1 < δ := by
    rw [Real.dist_eq]
    have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
    have hle : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    have hsub : p - 1 = min (δ / 2) (1 / 2) := by dsimp [p]; ring
    rw [hsub, abs_of_pos hpos]
    linarith
  have hΦp_gt : 2 * Real.pi < Φ p := by
    have hd := hδ hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hrhs_lt : Real.pi * Real.sqrt (2 / p) < 2 * Real.pi := by
    have hsqrt_lt : Real.sqrt (2 / p) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have : 2 / p < 2 := div_lt_self two_pos hp_mem.1
      linarith
    nlinarith [pi_pos]
  have harch := sum_arch_rpow_le_integral hp_mem.1.le (integrable_abs_sinc_rpow hp_mem.1) N
  exact ⟨p, hp_mem, (hrhs_lt.trans hΦp_gt).trans_le harch⟩

end Real
