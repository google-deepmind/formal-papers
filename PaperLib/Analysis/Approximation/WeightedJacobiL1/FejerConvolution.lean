module

public import PaperLib.Analysis.Approximation.WeightedJacobiL1.FejerKernel
public import PaperLib.Analysis.Approximation.WeightedJacobiL1.TrigWeight
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Trigonometric Jacobi Fejér-Convolution Estimates

Establishes weighted $L^1$ and $L^p$ (`1 ≤ p < ∞`) convolution estimates for
`Polynomial.fejerConv` with respect to the trigonometric Jacobi weight
`Polynomial.jacobiTrigWeight A B` when `D` is supported away from `0` and `π` at scale `1 / m`,
under standard Lean axioms.

## Main declarations

* `Polynomial.fejerConv_deriv_jacobiTrigWeight_le`: uniform weighted $L^1$ bound wrt
  `Polynomial.jacobiTrigWeight A B` for `Polynomial.fejerConv m s D` when `D` vanishes near `0`
  and `π` at scale `1 / m`.
* `Polynomial.fejerConv_sub_jacobiTrigWeight_rpow_le`: uniform $O(m^{-p})$ weighted $L^p$
  approximation error bound for `H - Polynomial.fejerConv m s H` wrt
  `Polynomial.jacobiTrigWeight A B` across `1 ≤ p < ∞`.
* `Polynomial.fejerConv_sub_jacobiTrigWeight_le`: $p = 1$ specialization of the weighted
  approximation error bound.
* `Polynomial.fejerConv_jacobiTrigWeight_witness_bump`: concrete non-degenerate witness for
  `A = B = 0`, `m = 2`, `s = 3`, and a compactly supported smooth bump derivative.

## References

* G. Mastroianni and G. V. Milovanović, *Interpolation Processes: Basic Theory and Applications*,
  Springer, 2008.
* G. Mastroianni and M. G. Russo, *Weighted Marcinkiewicz inequalities and boundedness of the
  Lagrange operator*, Constr. Approx. **32** (2010), 217–246.
* Concetta Laurita, *An error estimate for the Gauss-Jacobi-Lobatto quadrature rule*,
  arXiv:2201.08454 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Polynomial Real Topology

namespace Polynomial

/-! ### Section 1: Pointwise trigonometric support bounds and weighted kernel convolution -/

private lemma periodic_integral_add_right' {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (c : ℝ) :
    ∫ u in (-Real.pi)..Real.pi, f (u + c) = ∫ u in (-Real.pi)..Real.pi, f u := by
  rw [intervalIntegral.integral_comp_add_right f c]
  have hpeq := hf.intervalIntegral_add_eq (-Real.pi + c) (-Real.pi)
  rwa [show -Real.pi + c + 2 * Real.pi = Real.pi + c by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpeq

private lemma periodic_integral_sub_left' {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    ∫ u in (-Real.pi)..Real.pi, f (θ - u) = ∫ v in (-Real.pi)..Real.pi, f v := by
  have hcomp := intervalIntegral.integral_comp_sub_left f θ (a := -Real.pi) (b := Real.pi)
  have hpeq := hf.intervalIntegral_add_eq (θ - Real.pi) (-Real.pi)
  rw [show θ - Real.pi + 2 * Real.pi = θ - -Real.pi by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hpeq
  exact hcomp.trans hpeq

private lemma periodic_split_half_circle' {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi))
    (h1 : IntervalIntegrable f volume (-(Real.pi / 2)) (Real.pi / 2))
    (h2 : IntervalIntegrable f volume (Real.pi / 2) (3 * Real.pi / 2)) :
    ∫ θ in (-Real.pi)..Real.pi, f θ =
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ) +
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f (θ + Real.pi) := by
  have hper := hf.intervalIntegral_add_eq (-(Real.pi / 2)) (-Real.pi)
  rw [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  rw [← hper, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_comp_add_right f Real.pi,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
    show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring]

private lemma abs_abs_sin_sub_abs_sin_le' (x y : ℝ) :
    |(|Real.sin x|) - (|Real.sin y|)| ≤ |Real.sin (x - y)| := by
  set a : ℝ := |Real.sin x|; set b : ℝ := |Real.sin y|
  rcases eq_or_lt_of_le (by positivity : 0 ≤ a + b) with hab | hab
  · have ha0 : a = 0 := by linarith [abs_nonneg (Real.sin x), abs_nonneg (Real.sin y)]
    have hb0 : b = 0 := by linarith [abs_nonneg (Real.sin x), abs_nonneg (Real.sin y)]
    simp [ha0, hb0]
  · have hsq : a ^ 2 - b ^ 2 = Real.sin (x - y) * Real.sin (x + y) := by
      have h1 : a ^ 2 - b ^ 2 = Real.sin x ^ 2 * (Real.sin y ^ 2 + Real.cos y ^ 2) -
          Real.sin y ^ 2 * (Real.sin x ^ 2 + Real.cos x ^ 2) := by
        simp [a, b, sq_abs, Real.sin_sq_add_cos_sq]
      rw [h1, Real.sin_sub, Real.sin_add]; ring
    have hsum_bd : |Real.sin (x + y)| ≤ a + b := by
      rw [Real.sin_add]
      calc |Real.sin x * Real.cos y + Real.cos x * Real.sin y|
          ≤ a * |Real.cos y| + |Real.cos x| * b :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ a * 1 + 1 * b := by gcongr; exacts [Real.abs_cos_le_one _, Real.abs_cos_le_one _]
        _ = a + b := by ring
    refine le_of_mul_le_mul_right ?_ hab
    calc |a - b| * (a + b) = |a - b| * |a + b| := by rw [abs_of_pos hab]
      _ = |a ^ 2 - b ^ 2| := by rw [← abs_mul]; congr 1; ring
      _ = |Real.sin (x - y)| * |Real.sin (x + y)| := by rw [hsq, abs_mul]
      _ ≤ |Real.sin (x - y)| * (a + b) := mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)

private lemma abs_abs_cos_sub_abs_cos_le' (x y : ℝ) :
    |(|Real.cos x|) - (|Real.cos y|)| ≤ |Real.sin (x - y)| := by
  simpa only [Real.sin_add_pi_div_two, add_sub_add_right_eq_sub] using
    abs_abs_sin_sub_abs_sin_le' (x + Real.pi / 2) (y + Real.pi / 2)

private lemma cos_mem_Ioo_imp_quarter_div_le {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu : Real.cos u ∈ Ioo (-1 + 1 / (4 * (m : ℝ) ^ 2)) (1 - 1 / (4 * (m : ℝ) ^ 2))) :
    1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)| ∧ 1 / (4 * (m : ℝ)) ≤ |Real.cos (u / 2)| := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 1 - Real.cos u = 2 * |Real.sin (u / 2)| ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (u / 2)
    rw [show 2 * (u / 2) = u by ring, ← sq_abs] at h; linarith
  have hc : 1 + Real.cos u = 2 * |Real.cos (u / 2)| ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring, ← sq_abs] at h; linarith
  have hsq_le : (1 / (4 * (m : ℝ))) ^ 2 ≤ 1 / (8 * (m : ℝ) ^ 2) := by
    rw [div_pow, one_pow, mul_pow]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith [sq_pos_of_pos hm_pos])
  have h28 : 2 * (1 / (8 * (m : ℝ) ^ 2)) = 1 / (4 * (m : ℝ) ^ 2) := by ring
  constructor
  · have : (1 / (4 * (m : ℝ))) ^ 2 < |Real.sin (u / 2)| ^ 2 := by linarith [hu.2, hs, hsq_le, h28]
    nlinarith [abs_nonneg (Real.sin (u / 2))]
  · have : (1 / (4 * (m : ℝ))) ^ 2 < |Real.cos (u / 2)| ^ 2 := by linarith [hu.1, hc, hsq_le, h28]
    nlinarith [abs_nonneg (Real.cos (u / 2))]

private lemma rpow_bounds_of_quarter_div_le {m : ℕ} (hm : 1 ≤ m) (A : ℝ) {x : ℝ}
    (hx0 : 1 / (4 * (m : ℝ)) ≤ x) (hx1 : x ≤ 1) :
    x ^ A ≤ (4 * (m : ℝ)) ^ |A| ∧ (m : ℝ) ^ (-max 0 A) ≤ 4 ^ |A| * x ^ A := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx0
  have h4m_ge : (1 : ℝ) ≤ 4 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  constructor
  · rcases le_or_gt 0 A with hA | hA
    · exact (Real.rpow_le_rpow hx_pos.le hx1 hA).trans
        (by rw [Real.one_rpow]; exact Real.one_le_rpow h4m_ge (abs_nonneg A))
    · rw [abs_of_neg hA]
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hx0 hA.le).trans_eq
        (by rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)])
  · rcases le_or_gt 0 A with hA | hA
    · rw [max_eq_right hA, abs_of_nonneg hA]
      have h1 := Real.rpow_le_rpow (by positivity) hx0 hA
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.mul_rpow (by norm_num) hm_pos.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) A)
      rwa [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel,
        Real.rpow_zero, one_mul] at h2
    · rw [max_eq_left hA.le, neg_zero, Real.rpow_zero]
      have h1 : 1 ≤ x ^ A := by simpa using Real.rpow_le_rpow_of_nonpos hx_pos hx1 hA.le
      have h4 : (1 : ℝ) ≤ 4 ^ |A| := Real.one_le_rpow (by norm_num) (abs_nonneg A)
      nlinarith

private lemma jacobiTrigWeight_bounds_of_quarter_div_le {m : ℕ} (hm : 1 ≤ m) (A B : ℝ) {u : ℝ}
    (hs : 1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)|)
    (hc : 1 / (4 * (m : ℝ)) ≤ |Real.cos (u / 2)|) :
    jacobiTrigWeight A B u ≤ (4 * (m : ℝ)) ^ (|A| + |B|) ∧
      (m : ℝ) ^ (-(max 0 A + max 0 B)) ≤ 4 ^ (|A| + |B|) * jacobiTrigWeight A B u := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hA := rpow_bounds_of_quarter_div_le hm A hs (Real.abs_sin_le_one _)
  have hB := rpow_bounds_of_quarter_div_le hm B hc (Real.abs_cos_le_one _)
  rw [jacobiTrigWeight_apply]
  refine ⟨(mul_le_mul hA.1 hB.1 (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq
    (Real.rpow_add (by positivity) |A| |B|).symm, ?_⟩
  calc (m : ℝ) ^ (-(max 0 A + max 0 B))
      = (m : ℝ) ^ (-max 0 A) * (m : ℝ) ^ (-max 0 B) := by rw [neg_add, Real.rpow_add hm_pos]
    _ ≤ (4 ^ |A| * |Real.sin (u / 2)| ^ A) * (4 ^ |B| * |Real.cos (u / 2)| ^ B) :=
        mul_le_mul hA.2 hB.2 (by positivity) (by positivity)
    _ = 4 ^ (|A| + |B|) * (|Real.sin (u / 2)| ^ A * |Real.cos (u / 2)| ^ B) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; ring

private lemma intervalIntegrable_mul_jacobiTrigWeight_of_supp {A B : ℝ} (hA : -1 < A)
    (hB : -1 < B) {m : ℕ} (hm : 1 ≤ m) {g : ℝ → ℝ} (hg_nn : ∀ u, 0 ≤ g u)
    (hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi)
    (hg_supp : ∀ u : ℝ, g u ≠ 0 →
      Real.cos u ∈ Ioo (-1 + 1 / (4 * (m : ℝ) ^ 2)) (1 - 1 / (4 * (m : ℝ) ^ 2))) :
    IntervalIntegrable (fun u ↦ g u * jacobiTrigWeight A B u) volume (-Real.pi) Real.pi := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi] at hg_int ⊢
  have hW_int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp
    (intervalIntegrable_jacobiTrigWeight hA hB (-Real.pi) Real.pi)
  refine (hg_int.const_mul ((4 * (m : ℝ)) ^ (|A| + |B|))).mono'
    (hg_int.aestronglyMeasurable.mul hW_int.aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn u) (jacobiTrigWeight_nonneg A B u))]
  by_cases hgu : g u = 0
  · simp [hgu]
  · have hsc := cos_mem_Ioo_imp_quarter_div_le hm (hg_supp u hgu)
    exact (mul_le_mul_of_nonneg_left (jacobiTrigWeight_bounds_of_quarter_div_le hm A B
      hsc.1 hsc.2).1 (hg_nn u)).trans_eq (mul_comm _ _)

private lemma periodic_subinterval_le_full {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi) :
    ∫ x in a..b, f x ≤ ∫ x in (-Real.pi)..Real.pi, f x := by
  have hmono : ∫ x in a..b, f x ≤ ∫ x in a..(a + 2 * Real.pi), f x :=
    intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (Eventually.of_forall hf_nn) (hf_int a (a + 2 * Real.pi))
  have hper := hf.intervalIntegral_add_eq a (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper
  exact hmono.trans_eq hper

private lemma intervalIntegrable_abs_sin_rpow {A : ℝ} (hA : -1 < A) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ |Real.sin (θ / 2)| ^ A) volume a b :=
  (intervalIntegrable_jacobiTrigWeight hA (by norm_num : (-1 : ℝ) < 0) a b).congr
    fun θ _ ↦ by rw [jacobiTrigWeight_apply, Real.rpow_zero, mul_one]

private lemma rpow_le_two_pow_abs_of_half_le (B : ℝ) {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    x ^ B ≤ 2 ^ |B| := by
  rcases le_or_gt 0 B with hB0 | hB0
  · exact (Real.rpow_le_rpow (by linarith) hx1 hB0).trans
      (by rw [Real.one_rpow]; exact Real.one_le_rpow (by norm_num) (abs_nonneg B))
  · rw [abs_of_neg hB0]
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hx0 hB0.le).trans_eq
      (by rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le])

private lemma fejerReal_conv_jacobiTrigWeight_half_le {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {s : ℕ} (hs : |A| + |B| + 3 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ},
      1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)| →
      1 / (4 * (m : ℝ)) ≤ |Real.cos (u / 2)| →
      fejerPowNormConst m s *
          ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            fejerReal m (θ - u) ^ s * jacobiTrigWeight A B θ ≤
        C * jacobiTrigWeight A B u := by
  have hs2 : 2 ≤ s := by
    have : (3 : ℝ) ≤ 2 * s := by linarith [abs_nonneg A, abs_nonneg B]
    have : 3 ≤ 2 * s := by exact_mod_cast this
    omega
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := fejerReal_conv_sin_rpow_le hA hs2
    (by linarith [max_le (abs_nonneg A) (le_abs_self A), abs_nonneg B])
  set I_W : ℝ := ∫ θ in (-Real.pi)..Real.pi, jacobiTrigWeight A B θ
  have hI_W_nn : 0 ≤ I_W := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    fun θ _ ↦ jacobiTrigWeight_nonneg A B θ
  set C₂ : ℝ := (2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 64 ^ s * 4 ^ (|A| + |B|) * (I_W + 1)
  refine ⟨max (2 ^ |B| * 4 ^ |B| * C₁) C₂, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {m} hm {u} hu_sin hu_cos ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hKs_cont : Continuous (fun v ↦ fejerReal m v ^ s) := (continuous_fejerReal m).pow s
  have hint_W : ∀ a b : ℝ, IntervalIntegrable
      (fun θ ↦ fejerReal m (θ - u) ^ s * jacobiTrigWeight A B θ) volume a b := fun a b ↦
    (intervalIntegrable_jacobiTrigWeight hA hB a b).continuousOn_mul
      (hKs_cont.comp (continuous_id.sub continuous_const)).continuousOn
  have hcos_half : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 1 / 2 ≤ |Real.cos (θ / 2)| :=
    fun θ hθ ↦ by
      have h1 : |θ / 2| ≤ Real.pi / 3 := by
        rw [abs_div, abs_two]; have := abs_le.mpr hθ; linarith [Real.pi_pos]
      have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
      rw [Real.cos_pi_div_three, Real.cos_abs] at h2; exact h2.trans (le_abs_self _)
  by_cases hcu : 1 / 4 ≤ |Real.cos (u / 2)|
  · have hint_sin : ∀ a b : ℝ, IntervalIntegrable
        (fun θ ↦ fejerReal m (θ - u) ^ s * |Real.sin (θ / 2)| ^ A) volume a b := fun a b ↦
      (intervalIntegrable_abs_sin_rpow hA a b).continuousOn_mul
        (hKs_cont.comp (continuous_id.sub continuous_const)).continuousOn
    have hm1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hint_W (-(Real.pi / 2)) (Real.pi / 2))
      ((hint_sin (-(Real.pi / 2)) (Real.pi / 2)).const_mul (2 ^ |B|)) fun θ hθ ↦ by
        have hW : jacobiTrigWeight A B θ ≤ 2 ^ |B| * |Real.sin (θ / 2)| ^ A := by
          rw [jacobiTrigWeight_apply, mul_comm (2 ^ |B|)]
          exact mul_le_mul_of_nonneg_left
            (rpow_le_two_pow_abs_of_half_le B (hcos_half θ hθ) (Real.abs_cos_le_one _))
            (Real.rpow_nonneg (abs_nonneg _) _)
        exact (mul_le_mul_of_nonneg_left hW (pow_nonneg (fejerReal_nonneg m _) _)).trans_eq
          (by ring)
    rw [intervalIntegral.integral_const_mul] at hm1
    have hper_sub : Function.Periodic
        (fun θ ↦ fejerReal m (θ - u) ^ s * |Real.sin (θ / 2)| ^ A) (2 * Real.pi) := fun θ ↦ by
      dsimp only; rw [show θ + 2 * Real.pi - u = (θ - u) + 2 * Real.pi by ring,
        fejerReal_periodic m, show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring,
        Real.sin_add_pi, abs_neg]
    have hfull := periodic_subinterval_le_full hper_sub (fun θ ↦ mul_nonneg
        (pow_nonneg (fejerReal_nonneg m _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      hint_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)
      (by linarith [Real.pi_pos])
    have hshift : ∫ θ in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * |Real.sin (θ / 2)| ^ A =
        ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s * |Real.sin ((u + v) / 2)| ^ A := by
      have hper_v : Function.Periodic (fun v ↦
          fejerReal m v ^ s * |Real.sin ((u + v) / 2)| ^ A) (2 * Real.pi) := fun v ↦ by
        dsimp only; rw [fejerReal_periodic m,
          show (u + (v + 2 * Real.pi)) / 2 = (u + v) / 2 + Real.pi by ring,
          Real.sin_add_pi, abs_neg]
      rw [← periodic_integral_add_right' hper_v (-u)]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        rw [show u + (θ + -u) = θ by ring, show θ + -u = θ - u by ring]
    have hcu_bd : 1 ≤ 4 ^ |B| * |Real.cos (u / 2)| ^ B := by
      simpa using (rpow_bounds_of_quarter_div_le (m := 1) le_rfl B
        (by simpa using hcu) (Real.abs_cos_le_one _)).2
    have hnc_nn := (fejerPowNormConst_pos (n := m) (s := s) hm).le
    calc fejerPowNormConst m s * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          fejerReal m (θ - u) ^ s * jacobiTrigWeight A B θ
        ≤ 2 ^ |B| * (fejerPowNormConst m s * ∫ v in (-Real.pi)..Real.pi,
            fejerReal m v ^ s * |Real.sin ((u + v) / 2)| ^ A) := by
          rw [← hshift]
          exact (mul_le_mul_of_nonneg_left
            (hm1.trans (mul_le_mul_of_nonneg_left hfull (by positivity))) hnc_nn).trans_eq
            (by ring)
      _ ≤ 2 ^ |B| * (C₁ * |Real.sin (u / 2)| ^ A) * (4 ^ |B| * |Real.cos (u / 2)| ^ B) := by
          simpa only [mul_one] using mul_le_mul
            (mul_le_mul_of_nonneg_left (hC₁ hm hu_sin) (by positivity))
            hcu_bd zero_le_one (by positivity)
      _ = (2 ^ |B| * 4 ^ |B| * C₁) * jacobiTrigWeight A B u := by
          rw [jacobiTrigWeight_apply]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (jacobiTrigWeight_nonneg A B u)
  · push Not at hcu
    have hfe_far : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        fejerReal m (θ - u) ^ s ≤ 64 ^ s * (m : ℝ) ^ (-(s : ℝ)) := fun θ hθ ↦ by
      have hsin_lb : 1 / 4 ≤ |Real.sin ((θ - u) / 2)| := by
        have hdiff := abs_abs_cos_sub_abs_cos_le' (θ / 2) (u / 2)
        rw [show θ / 2 - u / 2 = (θ - u) / 2 by ring] at hdiff
        exact (show 1 / 4 ≤ |Real.cos (θ / 2)| - |Real.cos (u / 2)| by
          linarith [hcos_half θ hθ]).trans ((le_abs_self _).trans hdiff)
      have h1 : fejerReal m (θ - u) ≤ 64 * (m : ℝ)⁻¹ := by
        have hden : ((m : ℝ) / 4) ^ 2 ≤ (1 + (m : ℝ) * |Real.sin ((θ - u) / 2)|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) 2
        exact ((fejerReal_le_four_mul_div hm (θ - u)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)).trans_eq
          (by field_simp [hm_pos.ne']; ring)
      have hp := pow_le_pow_left₀ (fejerReal_nonneg m _) h1 s
      rwa [mul_pow, ← Real.rpow_natCast (m : ℝ)⁻¹ s, Real.inv_rpow hm_pos.le,
        ← Real.rpow_neg hm_pos.le] at hp
    have hm1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hint_W (-(Real.pi / 2)) (Real.pi / 2))
      ((intervalIntegrable_jacobiTrigWeight hA hB (-(Real.pi / 2)) (Real.pi / 2)).const_mul _)
      fun θ hθ ↦ mul_le_mul_of_nonneg_right (hfe_far θ hθ) (jacobiTrigWeight_nonneg A B θ)
    rw [intervalIntegral.integral_const_mul] at hm1
    have hW_full := periodic_subinterval_le_full (jacobiTrigWeight_periodic A B)
      (jacobiTrigWeight_nonneg A B) (intervalIntegrable_jacobiTrigWeight hA hB)
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2) (by linarith [Real.pi_pos])
    have hm_W : (m : ℝ) ^ (1 - 2 * (s : ℝ)) ≤ 4 ^ (|A| + |B|) * jacobiTrigWeight A B u :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by
        linarith [max_le (abs_nonneg A) (le_abs_self A),
          max_le (abs_nonneg B) (le_abs_self B)])).trans
        (jacobiTrigWeight_bounds_of_quarter_div_le hm A B hu_sin hu_cos).2
    have hint_nn : 0 ≤ ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        fejerReal m (θ - u) ^ s * jacobiTrigWeight A B θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦
        mul_nonneg (pow_nonneg (fejerReal_nonneg m _) _) (jacobiTrigWeight_nonneg A B θ)
    calc fejerPowNormConst m s * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          fejerReal m (θ - u) ^ s * jacobiTrigWeight A B θ
        ≤ ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * (m : ℝ) ^ (1 - (s : ℝ))) *
            (64 ^ s * (m : ℝ) ^ (-(s : ℝ)) * I_W) :=
          mul_le_mul (fejerPowNormConst_le (n := m) (s := s) hm)
            (hm1.trans (mul_le_mul_of_nonneg_left hW_full (by positivity)))
            hint_nn (by positivity)
      _ = ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 64 ^ s * I_W) *
            ((m : ℝ) ^ (1 - (s : ℝ)) * (m : ℝ) ^ (-(s : ℝ))) := by ring
      _ ≤ ((2 * (4 / Real.pi ^ 2) ^ s)⁻¹ * 64 ^ s * (I_W + 1)) *
            (4 ^ (|A| + |B|) * jacobiTrigWeight A B u) := by
          rw [← Real.rpow_add hm_pos, show 1 - (s : ℝ) + -(s : ℝ) = 1 - 2 * (s : ℝ) by ring]
          exact mul_le_mul (by gcongr; linarith) hm_W (by positivity) (by positivity)
      _ = C₂ * jacobiTrigWeight A B u := by dsimp only [C₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (jacobiTrigWeight_nonneg A B u)

private lemma fejerReal_conv_jacobiTrigWeight_le {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {s : ℕ} (hs : |A| + |B| + 3 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ},
      1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)| →
      1 / (4 * (m : ℝ)) ≤ |Real.cos (u / 2)| →
      fejerPowNormConst m s *
          ∫ θ in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * jacobiTrigWeight A B θ ≤
        C * jacobiTrigWeight A B u := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := fejerReal_conv_jacobiTrigWeight_half_le hA hB hs
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := fejerReal_conv_jacobiTrigWeight_half_le hB hA (by linarith)
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun {m} hm {u} hu_sin hu_cos ↦ ?_⟩
  have hKs_cont : Continuous (fun v ↦ fejerReal m v ^ s) := (continuous_fejerReal m).pow s
  let f : ℝ → ℝ := fun θ ↦ fejerReal m (θ - u) ^ s * jacobiTrigWeight A B θ
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    dsimp only [f]; rw [show θ + 2 * Real.pi - u = (θ - u) + 2 * Real.pi by ring,
      fejerReal_periodic m, jacobiTrigWeight_periodic A B θ]
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (intervalIntegrable_jacobiTrigWeight hA hB a b).continuousOn_mul
      (hKs_cont.comp (continuous_id.sub continuous_const)).continuousOn
  have hsplit := periodic_split_half_circle' hf_per (hf_int _ _) (hf_int _ _)
  have hu'_sin : 1 / (4 * (m : ℝ)) ≤ |Real.sin ((u - Real.pi) / 2)| := by
    rwa [show (u - Real.pi) / 2 = u / 2 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two, abs_neg]
  have hu'_cos : 1 / (4 * (m : ℝ)) ≤ |Real.cos ((u - Real.pi) / 2)| := by
    rwa [show (u - Real.pi) / 2 = u / 2 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have h2 := hC₂ hm hu'_sin hu'_cos
  have hW_eq : jacobiTrigWeight B A (u - Real.pi) = jacobiTrigWeight A B u := by
    simpa using (jacobiTrigWeight_add_pi A B (u - Real.pi)).symm
  have hf_shift : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f (θ + Real.pi) =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        fejerReal m (θ - (u - Real.pi)) ^ s * jacobiTrigWeight B A θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp only [f]
      rw [show θ + Real.pi - u = θ - (u - Real.pi) by ring, jacobiTrigWeight_add_pi]
  rw [hW_eq] at h2
  calc fejerPowNormConst m s * ∫ θ in (-Real.pi)..Real.pi, f θ
      = fejerPowNormConst m s * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ) +
          fejerPowNormConst m s * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f (θ + Real.pi)) := by
        rw [hsplit, mul_add]
    _ ≤ C₁ * jacobiTrigWeight A B u + C₂ * jacobiTrigWeight A B u := by
        rw [hf_shift]; exact add_le_add (hC₁ hm hu_sin hu_cos) h2
    _ = (C₁ + C₂) * jacobiTrigWeight A B u := by ring

/-- Uniform weighted $L^1$ bound wrt `Polynomial.jacobiTrigWeight A B` for `Polynomial.fejerConv`
applied to a `2π`-periodic locally integrable function `D` supported where
`cos u ∈ (-1 + 1 / (4 * m^2), 1 - 1 / (4 * m^2))`. -/
theorem fejerConv_deriv_jacobiTrigWeight_le {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {s : ℕ} (hs : |A| + |B| + 3 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {D : ℝ → ℝ},
      Function.Periodic D (2 * Real.pi) →
      (∀ a b : ℝ, IntervalIntegrable D volume a b) →
      (∀ u : ℝ, D u ≠ 0 →
        Real.cos u ∈ Ioo (-1 + 1 / (4 * (m : ℝ) ^ 2)) (1 - 1 / (4 * (m : ℝ) ^ 2))) →
      IntervalIntegrable (fun θ ↦ |fejerConv m s D θ| * jacobiTrigWeight A B θ)
        volume (-Real.pi) Real.pi ∧
      ∫ θ in (-Real.pi)..Real.pi, |fejerConv m s D θ| * jacobiTrigWeight A B θ ≤
        C * ∫ u in (-Real.pi)..Real.pi, |D u| * jacobiTrigWeight A B u := by
  obtain ⟨C, hC_pos, hC⟩ := fejerReal_conv_jacobiTrigWeight_le hA hB hs
  refine ⟨C, hC_pos, fun {m} hm {D} _ hD_int hD_supp ↦ ?_⟩
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hconv_int : IntervalIntegrable (fun θ ↦ |fejerConv m s D θ| * jacobiTrigWeight A B θ)
      volume (-Real.pi) Real.pi :=
    (intervalIntegrable_jacobiTrigWeight hA hB (-Real.pi) Real.pi).continuousOn_mul
      (continuous_fejerConv m s (hD_int (-Real.pi) Real.pi)).abs.continuousOn
  refine ⟨hconv_int, ?_⟩
  let S : Set ℝ := Ioc (-Real.pi) Real.pi
  have hW_S := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp
    (intervalIntegrable_jacobiTrigWeight hA hB (-Real.pi) Real.pi)
  have hD_S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp (hD_int (-Real.pi) Real.pi).abs
  let F : ℝ × ℝ → ℝ := fun p ↦ jacobiTrigWeight A B p.1 * |D p.2| * fejerReal m (p.1 - p.2) ^ s
  have hF_prod : Integrable F ((volume.restrict S).prod (volume.restrict S)) := by
    have hK_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fejerReal m (p.1 - p.2) ^ s)
        ((volume.restrict S).prod (volume.restrict S)) :=
      (((continuous_fejerReal m).comp (continuous_fst.sub continuous_snd)).pow s
        ).aestronglyMeasurable
    refine ((hW_S.mul_prod hD_S).const_mul ((m : ℝ) ^ s)).mono'
      ((hW_S.mul_prod hD_S).aestronglyMeasurable.mul hK_meas) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (jacobiTrigWeight_nonneg A B p.1)
      (abs_nonneg _)) (pow_nonneg (fejerReal_nonneg m _) _)), mul_comm _ (fejerReal m _ ^ s)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (fejerReal_nonneg m _) (fejerReal_le m _) s)
      (mul_nonneg (jacobiTrigWeight_nonneg A B p.1) (abs_nonneg _))
  have h_pt_θ : ∀ θ : ℝ, |fejerConv m s D θ| * jacobiTrigWeight A B θ ≤
      fejerPowNormConst m s * ∫ u in (-Real.pi)..Real.pi, F (θ, u) := fun θ ↦ by
    have hnc_nn := (fejerPowNormConst_pos (n := m) (s := s) hm).le
    have h1 : |fejerConv m s D θ| ≤
        fejerPowNormConst m s * ∫ u in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * |D u| := by
      rw [fejerConv_apply, abs_mul, abs_of_nonneg hnc_nn]
      exact mul_le_mul_of_nonneg_left
        ((intervalIntegral.abs_integral_le_integral_abs hpi).trans_eq
          (intervalIntegral.integral_congr fun u _ ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (fejerReal_nonneg m _) _)])) hnc_nn
    refine (mul_le_mul_of_nonneg_right h1 (jacobiTrigWeight_nonneg A B θ)).trans_eq ?_
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by dsimp only [F]; ring
  have h_rhs_θ_int : IntervalIntegrable (fun θ ↦ fejerPowNormConst m s *
      ∫ u in (-Real.pi)..Real.pi, F (θ, u)) volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    simpa [IntegrableOn, intervalIntegral.integral_of_le hpi] using
      hF_prod.integral_prod_left.const_mul (fejerPowNormConst m s)
  have hm1 := intervalIntegral.integral_mono_on hpi hconv_int h_rhs_θ_int fun θ _ ↦ h_pt_θ θ
  rw [intervalIntegral.integral_const_mul] at hm1
  have hswap : ∫ θ in (-Real.pi)..Real.pi, ∫ u in (-Real.pi)..Real.pi, F (θ, u) =
      ∫ u in (-Real.pi)..Real.pi, ∫ θ in (-Real.pi)..Real.pi, F (θ, u) := by
    simp_rw [intervalIntegral.integral_of_le hpi]
    exact (MeasureTheory.integral_prod F hF_prod).symm.trans
      (MeasureTheory.integral_prod_symm F hF_prod)
  rw [hswap, ← intervalIntegral.integral_const_mul] at hm1
  have hDW_int := intervalIntegrable_mul_jacobiTrigWeight_of_supp hA hB hm
    (fun u ↦ abs_nonneg (D u)) (hD_int (-Real.pi) Real.pi).abs
    (fun u hu ↦ hD_supp u (abs_ne_zero.mp hu))
  have h_slice_int : IntervalIntegrable (fun u ↦ fejerPowNormConst m s *
      ∫ θ in (-Real.pi)..Real.pi, F (θ, u)) volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    simpa [IntegrableOn, intervalIntegral.integral_of_le hpi] using
      hF_prod.integral_prod_right.const_mul (fejerPowNormConst m s)
  refine hm1.trans ((intervalIntegral.integral_mono_on hpi h_slice_int
    (hDW_int.const_mul C) fun u _ ↦ ?_).trans_eq (intervalIntegral.integral_const_mul _ _))
  by_cases hDu : D u = 0
  · simp [F, hDu]
  · have hsc := cos_mem_Ioo_imp_quarter_div_le hm (hD_supp u hDu)
    have hfactor : ∫ θ in (-Real.pi)..Real.pi, F (θ, u) =
        |D u| * ∫ θ in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * jacobiTrigWeight A B θ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [F]; ring
    rw [hfactor, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hC hm hsc.1 hsc.2) (abs_nonneg _)).trans_eq (by ring)

/-! ### Section 2: Weighted $L^p$ and $L^1$ approximation error bounds -/

private lemma intervalIntegrable_mono_Icc {f : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hc hd)

private lemma continuous_ball_integral {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) (u : ℝ) :
    Continuous (fun v ↦ ∫ θ in (u - v)..(u + v), f θ) := by
  let Φ : ℝ → ℝ := fun y ↦ ∫ θ in (0 : ℝ)..y, f θ
  have hΦ_cont : Continuous Φ := intervalIntegral.continuous_primitive hf 0
  have heq : (fun v : ℝ ↦ ∫ θ in (u - v)..(u + v), f θ) = fun v ↦ Φ (u + v) - Φ (u - v) :=
    _root_.funext fun v ↦ by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hf 0 (u - v)) (hf (u - v) (u + v))
      dsimp only [Φ]; linarith
  rw [heq]
  exact (hΦ_cont.comp (continuous_const.add continuous_id)).sub
    (hΦ_cont.comp (continuous_const.sub continuous_id))

private lemma intervalIntegrable_jacobiTrigWeight_ite {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    (P : ℝ → Prop) [DecidablePred P] (hP : MeasurableSet {θ : ℝ | P θ}) :
    ∀ a b : ℝ, IntervalIntegrable (fun θ ↦
      |Real.sin (θ / 2)| ^ A * (if P θ then (1 : ℝ) else 0) * |Real.cos (θ / 2)| ^ B)
      volume a b := fun a b ↦ by
  let Wp : ℝ → ℝ := fun θ ↦
    |Real.sin (θ / 2)| ^ A * (if P θ then (1 : ℝ) else 0) * |Real.cos (θ / 2)| ^ B
  have hmeas : AEStronglyMeasurable Wp (volume.restrict (uIoc a b)) :=
    (((((Real.continuous_sin.comp (continuous_id.div_const 2)).abs.measurable).pow_const A).mul
      (Measurable.ite hP measurable_const measurable_const)).mul
      (((Real.continuous_cos.comp (continuous_id.div_const 2)).abs.measurable).pow_const B)
      ).aestronglyMeasurable
  exact (intervalIntegrable_jacobiTrigWeight hA hB a b).mono_fun hmeas
    (Eventually.of_forall fun θ ↦ by
      change ‖Wp θ‖ ≤ ‖jacobiTrigWeight A B θ‖
      rw [Real.norm_of_nonneg (by dsimp only [Wp]; split_ifs <;> positivity),
        Real.norm_of_nonneg (jacobiTrigWeight_nonneg A B θ)]
      dsimp only [Wp]; rw [jacobiTrigWeight_apply]
      split_ifs <;> [rw [mul_one]; (simp only [mul_zero, zero_mul]; positivity)])

private lemma rpow_intervalIntegral_mul_le {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (hab : a ≤ b)
    {K g : ℝ → ℝ} (hK_nn : ∀ x, 0 ≤ K x) (hg_nn : ∀ x, 0 ≤ g x)
    (hK_int : IntervalIntegrable K volume a b)
    (hKg_int : IntervalIntegrable (fun x ↦ K x * g x) volume a b)
    (hKgp_int : IntervalIntegrable (fun x ↦ K x * g x ^ p) volume a b) :
    (∫ x in a..b, K x * g x) ^ p ≤
      (∫ x in a..b, K x) ^ (p - 1) * ∫ x in a..b, K x * g x ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, le_rfl]
  · set W : ℝ := ∫ x in a..b, K x
    set M : ℝ := ∫ x in a..b, K x * g x ^ p
    have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hab fun x _ ↦ hK_nn x
    have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg hab fun x _ ↦
      mul_nonneg (hK_nn x) (Real.rpow_nonneg (hg_nn x) p)
    have hp_pos : 0 < p := by linarith
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · have hae : ∀ᵐ x ∂(volume.restrict (Ioc a b)), K x = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hK_nn)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hK_int)).mp
          (by simpa [W, intervalIntegral.integral_of_le hab] using hW0.symm)
      have hLHS0 : ∫ x in a..b, K x * g x = 0 := by
        rw [intervalIntegral.integral_of_le hab]
        exact integral_eq_zero_of_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx, zero_mul]; rfl)
      rw [hLHS0, Real.zero_rpow hp_pos.ne']
      exact mul_nonneg (Real.rpow_nonneg hW_nn _) hM_nn
    · rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
      · have hae : ∀ᵐ x ∂(volume.restrict (Ioc a b)), K x * g x ^ p = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦
              mul_nonneg (hK_nn x) (Real.rpow_nonneg (hg_nn x) p))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hKgp_int)).mp
            (by simpa [M, intervalIntegral.integral_of_le hab] using hM0.symm)
        have hLHS0 : ∫ x in a..b, K x * g x = 0 := by
          rw [intervalIntegral.integral_of_le hab]
          refine integral_eq_zero_of_ae (hae.mono fun x hx ↦ ?_)
          rcases mul_eq_zero.mp hx with hK0 | hgp0
          · dsimp only; rw [hK0, zero_mul]; rfl
          · dsimp only; rw [(Real.rpow_eq_zero (hg_nn x) hp_pos.ne').mp hgp0, mul_zero]; rfl
        rw [hLHS0, Real.zero_rpow hp_pos.ne']
        exact mul_nonneg (Real.rpow_nonneg hW_nn _) hM_nn
      · set q : ℝ := p / (p - 1)
        have hq_pos : 0 < q := div_pos hp_pos (sub_pos.mpr hp_gt)
        have hpq_sum : 1 / p + 1 / q = 1 := by
          dsimp only [q]; field_simp [hp_pos.ne', (sub_pos.mpr hp_gt).ne']; ring
        have hpt : ∀ x : ℝ, K x * g x / (W ^ (1 - 1 / p) * M ^ (1 / p)) ≤
            (1 / q) * (K x / W) + (1 / p) * (K x * g x ^ p / M) := fun x ↦ by
          have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
            (div_nonneg (hK_nn x) hW_pos.le)
            (div_nonneg (mul_nonneg (hK_nn x) (Real.rpow_nonneg (hg_nn x) p)) hM_pos.le)
            (add_comm (1 / p) (1 / q) ▸ hpq_sum)
          have hlhs : (K x / W) ^ (1 / q) * (K x * g x ^ p / M) ^ (1 / p) =
              K x * g x / (W ^ (1 - 1 / p) * M ^ (1 / p)) := by
            rw [Real.div_rpow (hK_nn x) hW_pos.le,
              Real.div_rpow (mul_nonneg (hK_nn x) (Real.rpow_nonneg (hg_nn x) p)) hM_pos.le,
              Real.mul_rpow (hK_nn x) (Real.rpow_nonneg (hg_nn x) p),
              ← Real.rpow_mul (hg_nn x), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
              div_mul_div_comm, ← mul_assoc (K x ^ (1 / q)),
              ← Real.rpow_add' (hK_nn x) (by linarith : 1 / q + 1 / p ≠ 0),
              add_comm (1 / q) (1 / p), hpq_sum, Real.rpow_one,
              show 1 / q = 1 - 1 / p by linarith [hpq_sum] ]
          rwa [hlhs] at hgm
        have h_int_le := intervalIntegral.integral_mono_on hab
          (hKg_int.div_const _) ((hK_int.div_const _ |>.const_mul (1 / q)).add
            ((hKgp_int.div_const _).const_mul (1 / p))) fun x _ ↦ hpt x
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add
          ((hK_int.div_const _).const_mul _) ((hKgp_int.div_const _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_div, intervalIntegral.integral_div] at h_int_le
        have hrhs1 : (1 / q) * (W / W) + (1 / p) * (M / M) = 1 := by
          dsimp only [W, M]
          rw [div_self hW_pos.ne', div_self hM_pos.ne', mul_one, mul_one]; linarith [hpq_sum]
        dsimp only [W, M] at h_int_le; rw [hrhs1] at h_int_le
        have hden_pos : 0 < W ^ (1 - 1 / p) * M ^ (1 / p) :=
          mul_pos (Real.rpow_pos_of_pos hW_pos _) (Real.rpow_pos_of_pos hM_pos _)
        have hI_nn : 0 ≤ ∫ x in a..b, K x * g x :=
          intervalIntegral.integral_nonneg hab fun x _ ↦ mul_nonneg (hK_nn x) (hg_nn x)
        calc (∫ x in a..b, K x * g x) ^ p
            ≤ (W ^ (1 - 1 / p) * M ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow hI_nn ((div_le_one hden_pos).mp h_int_le) hp_pos.le
          _ = W ^ (p - 1) * M := by
              rw [Real.mul_rpow (Real.rpow_nonneg hW_pos.le _) (Real.rpow_nonneg hM_pos.le _),
                ← Real.rpow_mul hW_pos.le, ← Real.rpow_mul hM_pos.le,
                one_div_mul_cancel hp_pos.ne', Real.rpow_one,
                show (1 - 1 / p) * p = p - 1 by field_simp [hp_pos.ne'] ]

private lemma abs_integral_rpow_le {p : ℝ} (hp : 1 ≤ p) {D : ℝ → ℝ}
    (hD_int : ∀ a b : ℝ, IntervalIntegrable D volume a b)
    (hDp_int : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ |D u| ^ p) volume a b)
    {a b : ℝ} (hab : a ≤ b) :
    |∫ u in a..b, D u| ^ p ≤ (b - a) ^ (p - 1) * ∫ u in a..b, |D u| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hj := rpow_intervalIntegral_mul_le hp hab (fun _ ↦ zero_le_one) (fun u ↦ abs_nonneg (D u))
    intervalIntegrable_const (by simpa using (hD_int a b).abs) (by simpa using hDp_int a b)
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hj
  exact (Real.rpow_le_rpow (abs_nonneg _)
    (intervalIntegral.abs_integral_le_integral_abs hab) hp_pos.le).trans hj

private lemma integrable_mul_continuous_box_fst {W : ℝ → ℝ} {S T : Set ℝ} {a b c d : ℝ}
    (hS : S = Ioc a b) (hT : T = Ioc c d)
    (hW_S : IntegrableOn W S volume) {Φ : ℝ × ℝ → ℝ} (hΦ_cont : Continuous Φ)
    {Ψ : ℝ × ℝ → ℝ} (hΨ_ae : Ψ =ᵐ[(volume.restrict S).prod (volume.restrict T)] Φ) :
    Integrable (fun z : ℝ × ℝ ↦ Ψ z * W z.1) ((volume.restrict S).prod (volume.restrict T)) := by
  subst hS hT
  have hcpt : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hΦ_cont.continuousOn
  have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ Ψ z * W z.1)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) :=
    (hΦ_cont.aestronglyMeasurable.congr hΨ_ae.symm).mul hW_S.aestronglyMeasurable.comp_fst
  refine (hW_S.mul_prod (integrableOn_const (by simp) :
      Integrable (fun _ : ℝ ↦ |M|) (volume.restrict (Ioc c d)))).mono hmeas ?_
  have hS_ae : ∀ᵐ z ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      z.1 ∈ Ioc a b :=
    Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.preimage measurable_fst) |>.mpr
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Eventually.of_forall fun _ ↦ hx)
  have hT_ae : ∀ᵐ z ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))),
      z.2 ∈ Ioc c d :=
    Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.preimage measurable_snd) |>.mpr
      (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hS_ae, hT_ae, hΨ_ae] with z hzS hzT hz_eq
  have hbd := hM z ⟨⟨hzS.1.le, hzS.2⟩, ⟨hzT.1.le, hzT.2⟩⟩
  rw [Real.norm_eq_abs, ← hz_eq] at hbd
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_abs, mul_comm |W z.1| |M|]
  exact mul_le_mul_of_nonneg_right (hbd.trans (le_abs_self M)) (abs_nonneg _)

private lemma fejerReal_moment_jacobiTrigWeight_half_le {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {q : ℝ} (hq : 0 ≤ q) {s : ℕ} (hs : |A| + |B| + q + 4 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ},
      1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)| →
      1 / (4 * (m : ℝ)) ≤ |Real.cos (u / 2)| →
      fejerPowNormConst m s *
          ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q *
            (∫ θ in (u - v)..(u + v),
              |Real.sin (θ / 2)| ^ A * (if |Real.cos (θ / 2)| ≥ 1 / 2 then (1 : ℝ) else 0) *
                |Real.cos (θ / 2)| ^ B) ≤
        C * (m : ℝ) ^ (-(q + 1)) * jacobiTrigWeight A B u := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := fejerReal_moment_sin_rpow_le hA hq
    (by linarith [max_le (abs_nonneg A) (le_abs_self A), abs_nonneg B])
  set I_W : ℝ := ∫ θ in (-Real.pi)..Real.pi, jacobiTrigWeight A B θ
  have hI_W_nn : 0 ≤ I_W := intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    fun θ _ ↦ jacobiTrigWeight_nonneg A B θ
  set C_nc : ℝ := (2 * (4 / Real.pi ^ 2) ^ s)⁻¹
  have hC_nc_pos : 0 < C_nc := by dsimp only [C_nc]; positivity
  set C₂ : ℝ := C_nc * (4 * Real.pi ^ 2) ^ s * (I_W + 1) * Real.pi ^ (q + 1) *
      (8 : ℝ) ^ (2 * (s : ℝ)) * 4 ^ (|A| + |B|)
  refine ⟨max (2 ^ |B| * 4 ^ |B| * C₁) C₂, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {m} hm {u} hu_sin hu_cos ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hKs_cont : Continuous (fun v ↦ fejerReal m v ^ s) := (continuous_fejerReal m).pow s
  let W_half : ℝ → ℝ := fun θ ↦
    |Real.sin (θ / 2)| ^ A * (if |Real.cos (θ / 2)| ≥ 1 / 2 then (1 : ℝ) else 0) *
      |Real.cos (θ / 2)| ^ B
  have hW_half_nn : ∀ θ, 0 ≤ W_half θ := fun θ ↦ by dsimp only [W_half]; split_ifs <;> positivity
  have hW_half_le_W : ∀ θ, W_half θ ≤ jacobiTrigWeight A B θ := fun θ ↦ by
    dsimp only [W_half]; rw [jacobiTrigWeight_apply]
    split_ifs <;> [rw [mul_one]; (rw [mul_zero, zero_mul]; positivity)]
  have hW_half_le_sin : ∀ θ, W_half θ ≤ 2 ^ |B| * |Real.sin (θ / 2)| ^ A := fun θ ↦ by
    dsimp only [W_half]; split_ifs with hcos
    · rw [mul_one, mul_comm (2 ^ |B|)]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_two_pow_abs_of_half_le B hcos (Real.abs_cos_le_one _))
        (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [mul_zero, zero_mul]; positivity
  have hW_half_int : ∀ a b : ℝ, IntervalIntegrable W_half volume a b :=
    intervalIntegrable_jacobiTrigWeight_ite hA hB (fun θ ↦ |Real.cos (θ / 2)| ≥ 1 / 2)
      (measurableSet_le measurable_const
        (Real.continuous_cos.comp (continuous_id.div_const 2)).abs.measurable)
  let B_half : ℝ → ℝ := fun v ↦ ∫ θ in (u - v)..(u + v), W_half θ
  have hg_int : IntervalIntegrable (fun v ↦ fejerReal m v ^ s * v ^ q * B_half v)
      volume 0 Real.pi :=
    (((((hKs_cont.continuousOn).mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq)).mul
      (continuous_ball_integral hW_half_int u).continuousOn).mono
      (by rw [uIcc_of_le Real.pi_pos.le]))).intervalIntegrable
  by_cases hcu : 1 / 4 ≤ |Real.cos (u / 2)|
  · have hm_int : ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B_half v ≤
        2 ^ |B| * ∫ v in (0 : ℝ)..Real.pi,
          fejerReal m v ^ s * v ^ q * (∫ θ in (u - v)..(u + v), |Real.sin (θ / 2)| ^ A) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on Real.pi_pos.le hg_int
        ((continuousOn_const.mul ((hKs_cont.continuousOn.mul
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq)).mul (continuous_ball_integral
            (intervalIntegrable_abs_sin_rpow hA) u).continuousOn)).mono
          (by rw [uIcc_of_le Real.pi_pos.le]) |>.intervalIntegrable) fun v hv ↦ ?_
      have hB_le : B_half v ≤ 2 ^ |B| * ∫ θ in (u - v)..(u + v), |Real.sin (θ / 2)| ^ A := by
        have hm0 := intervalIntegral.integral_mono_on (by linarith [hv.1])
          (hW_half_int (u - v) (u + v))
          ((intervalIntegrable_abs_sin_rpow hA (u - v) (u + v)).const_mul (2 ^ |B|))
          fun θ _ ↦ hW_half_le_sin θ
        rwa [intervalIntegral.integral_const_mul] at hm0
      exact (mul_le_mul_of_nonneg_left hB_le
        (mul_nonneg (pow_nonneg (fejerReal_nonneg m v) _) (Real.rpow_nonneg hv.1 _))).trans_eq
        (by ring)
    have hcu_bd : 1 ≤ 4 ^ |B| * |Real.cos (u / 2)| ^ B := by
      simpa using (rpow_bounds_of_quarter_div_le (m := 1) le_rfl B
        (by simpa using hcu) (Real.abs_cos_le_one _)).2
    have hnc_nn := (fejerPowNormConst_pos (n := m) (s := s) hm).le
    calc fejerPowNormConst m s * ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B_half v
        ≤ 2 ^ |B| * (fejerPowNormConst m s * ∫ v in (0 : ℝ)..Real.pi,
            fejerReal m v ^ s * v ^ q * (∫ θ in (u - v)..(u + v), |Real.sin (θ / 2)| ^ A)) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hm_int hnc_nn
      _ ≤ 2 ^ |B| * (C₁ * (m : ℝ) ^ (-(q + 1)) * |Real.sin (u / 2)| ^ A) *
            (4 ^ |B| * |Real.cos (u / 2)| ^ B) := by
          simpa only [mul_one] using mul_le_mul
            (mul_le_mul_of_nonneg_left (hC₁ hm hu_sin) (by positivity))
            hcu_bd zero_le_one (by positivity)
      _ = (2 ^ |B| * 4 ^ |B| * C₁) * (m : ℝ) ^ (-(q + 1)) * jacobiTrigWeight A B u := by
          rw [jacobiTrigWeight_apply]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (jacobiTrigWeight_nonneg A B u)
  · push Not at hcu
    have hvanish : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 / 4 → B_half v = 0 := fun {v} hv0 hv4 ↦
      (intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [uIcc_of_le (by linarith)] at hθ
        have hlip := Real.lipschitzWith_cos.dist_le_mul (θ / 2) (u / 2)
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
          show θ / 2 - u / 2 = (θ - u) / 2 by ring, abs_div, abs_two] at hlip
        have htri := abs_sub_abs_le_abs_sub (Real.cos (θ / 2)) (Real.cos (u / 2))
        have hbd : |θ - u| ≤ 1 / 4 :=
          (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).trans hv4
        have hlt : |Real.cos (θ / 2)| < 1 / 2 := by linarith
        dsimp only [W_half]
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_le.mpr hlt), mul_zero, zero_mul]
      ).trans intervalIntegral.integral_zero
    have h_pi4 : (1 / 4 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hg0 := intervalIntegrable_mono_Icc Real.pi_pos.le
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨by norm_num, h_pi4⟩ hg_int
    have hg1 := intervalIntegrable_mono_Icc Real.pi_pos.le
      ⟨by norm_num, h_pi4⟩ ⟨Real.pi_pos.le, le_rfl⟩ hg_int
    have hg_split : ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B_half v =
        ∫ v in (1 / 4 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B_half v := by
      have hz : ∫ v in (0 : ℝ)..(1 / 4), fejerReal m v ^ s * v ^ q * B_half v = 0 :=
        (intervalIntegral.integral_congr fun v hv ↦ by
          rw [uIcc_of_le (by norm_num)] at hv; rw [hvanish hv.1 hv.2, mul_zero]).trans
          intervalIntegral.integral_zero
      rw [← intervalIntegral.integral_add_adjacent_intervals hg0 hg1, hz, zero_add]
    have h4_le : ∫ v in (1 / 4 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B_half v ≤
        (4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) * (8 : ℝ) ^ (2 * s) * Real.pi ^ q *
          (I_W + 1) * Real.pi := by
      have hm1 := intervalIntegral.integral_mono_on h_pi4 hg1
        (intervalIntegrable_const (c := (4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) *
          (8 : ℝ) ^ (2 * s) * Real.pi ^ q * (I_W + 1))) fun v hv ↦ by
          have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
          have hv_pow : v ^ (-(2 * (s : ℝ))) ≤ (8 : ℝ) ^ (2 * s) :=
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hv.1 (by norm_num)).trans (by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
                show 2 * (s : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
              gcongr; norm_num)
          have hfe := (fejerReal_pow_le_on_Icc hm hv_pos hv.2).trans
            (mul_le_mul_of_nonneg_left hv_pow (by positivity))
          have hB_bd : B_half v ≤ I_W + 1 :=
            ((intervalIntegral.integral_mono_on (by linarith [hv.1])
              (hW_half_int (u - v) (u + v)) (intervalIntegrable_jacobiTrigWeight hA hB _ _)
              fun θ _ ↦ hW_half_le_W θ).trans
              (periodic_subinterval_le_full (jacobiTrigWeight_periodic A B)
                (jacobiTrigWeight_nonneg A B) (intervalIntegrable_jacobiTrigWeight hA hB)
                (by linarith [hv.1] : u - v ≤ u + v) (by linarith [hv.2]))).trans (by linarith)
          exact mul_le_mul (mul_le_mul hfe (Real.rpow_le_rpow hv_pos.le hv.2 hq)
              (Real.rpow_nonneg hv_pos.le _) (by positivity)) hB_bd
            (intervalIntegral.integral_nonneg (by linarith [hv.1]) fun θ _ ↦ hW_half_nn θ)
            (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm1
      have hfac_nn : 0 ≤ (4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) * (8 : ℝ) ^ (2 * s) *
          Real.pi ^ q * (I_W + 1) := by positivity
      exact hm1.trans ((mul_le_mul_of_nonneg_right (by linarith : Real.pi - 1 / 4 ≤ Real.pi)
        hfac_nn).trans_eq (mul_comm _ _))
    have h_nn : 0 ≤ ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B_half v :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun v hv ↦
        mul_nonneg (mul_nonneg (pow_nonneg (fejerReal_nonneg m v) _) (Real.rpow_nonneg hv.1 _))
          (intervalIntegral.integral_nonneg (by linarith [hv.1]) fun θ _ ↦ hW_half_nn θ)
    have h_m_pow : (m : ℝ) ^ (1 - 2 * (s : ℝ)) ≤
        (m : ℝ) ^ (-(q + 1)) * (4 ^ (|A| + |B|) * jacobiTrigWeight A B u) :=
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by
        linarith [max_le (abs_nonneg A) (le_abs_self A),
          max_le (abs_nonneg B) (le_abs_self B)])).trans_eq (Real.rpow_add hm_pos _ _)).trans
        (mul_le_mul_of_nonneg_left
          (jacobiTrigWeight_bounds_of_quarter_div_le hm A B hu_sin hu_cos).2 (by positivity))
    calc fejerPowNormConst m s * ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B_half v
        ≤ (C_nc * (m : ℝ) ^ (1 - (s : ℝ))) *
            ((4 * Real.pi ^ 2) ^ s * (m : ℝ) ^ (-(s : ℝ)) * (8 : ℝ) ^ (2 * s) * Real.pi ^ q *
              (I_W + 1) * Real.pi) := by
          rw [hg_split]
          exact mul_le_mul (fejerPowNormConst_le (n := m) (s := s) hm) h4_le
            (hg_split ▸ h_nn) (by positivity)
      _ = C_nc * (4 * Real.pi ^ 2) ^ s * (I_W + 1) * (Real.pi ^ q * Real.pi) *
            (8 : ℝ) ^ (2 * (s : ℝ)) * ((m : ℝ) ^ (1 - (s : ℝ)) * (m : ℝ) ^ (-(s : ℝ))) := by
          rw [← Real.rpow_natCast (8 : ℝ) (2 * s), Nat.cast_mul, Nat.cast_ofNat]; ring
      _ ≤ C_nc * (4 * Real.pi ^ 2) ^ s * (I_W + 1) * Real.pi ^ (q + 1) *
            (8 : ℝ) ^ (2 * (s : ℝ)) *
            ((m : ℝ) ^ (-(q + 1)) * (4 ^ (|A| + |B|) * jacobiTrigWeight A B u)) := by
          rw [show Real.pi ^ q * Real.pi = Real.pi ^ (q + 1) by
              rw [Real.rpow_add Real.pi_pos, Real.rpow_one],
            ← Real.rpow_add hm_pos, show 1 - (s : ℝ) + -(s : ℝ) = 1 - 2 * (s : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left h_m_pow (by positivity)
      _ = C₂ * (m : ℝ) ^ (-(q + 1)) * jacobiTrigWeight A B u := by dsimp only [C₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (jacobiTrigWeight_nonneg A B u)

private lemma fejerReal_moment_jacobiTrigWeight_le {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {q : ℝ} (hq : 0 ≤ q) {s : ℕ} (hs : |A| + |B| + q + 4 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ},
      1 / (4 * (m : ℝ)) ≤ |Real.sin (u / 2)| →
      1 / (4 * (m : ℝ)) ≤ |Real.cos (u / 2)| →
      fejerPowNormConst m s *
          ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q *
            (∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ) ≤
        C * (m : ℝ) ^ (-(q + 1)) * jacobiTrigWeight A B u := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := fejerReal_moment_jacobiTrigWeight_half_le hA hB hq hs
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := fejerReal_moment_jacobiTrigWeight_half_le hB hA hq (by linarith)
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun {m} hm {u} hu_sin hu_cos ↦ ?_⟩
  have hKs_cont : Continuous (fun v ↦ fejerReal m v ^ s) := (continuous_fejerReal m).pow s
  let W₁ : ℝ → ℝ := fun θ ↦
    |Real.sin (θ / 2)| ^ A * (if |Real.cos (θ / 2)| ≥ 1 / 2 then (1 : ℝ) else 0) *
      |Real.cos (θ / 2)| ^ B
  let W₂ : ℝ → ℝ := fun θ ↦
    |Real.sin (θ / 2)| ^ A * (if |Real.sin (θ / 2)| ≥ 1 / 2 then (1 : ℝ) else 0) *
      |Real.cos (θ / 2)| ^ B
  have hW_split : ∀ θ : ℝ, jacobiTrigWeight A B θ ≤ W₁ θ + W₂ θ := fun θ ↦ by
    dsimp only [W₁, W₂]; rw [jacobiTrigWeight_apply]
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    have h12 : (1 / 2 : ℝ) ≤ |Real.cos (θ / 2)| ∨ (1 / 2 : ℝ) ≤ |Real.sin (θ / 2)| := by
      by_contra hnot; push Not at hnot
      nlinarith [sq_abs (Real.cos (θ / 2)), sq_abs (Real.sin (θ / 2)),
        abs_nonneg (Real.cos (θ / 2)), abs_nonneg (Real.sin (θ / 2))]
    rcases h12 with hc | hs'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, mul_one]
      refine le_add_of_nonneg_right ?_; split_ifs <;> positivity
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs' h, mul_one]
      refine le_add_of_nonneg_left ?_; split_ifs <;> positivity
  have hW₁_int : ∀ a b : ℝ, IntervalIntegrable W₁ volume a b :=
    intervalIntegrable_jacobiTrigWeight_ite hA hB (fun θ ↦ |Real.cos (θ / 2)| ≥ 1 / 2)
      (measurableSet_le measurable_const
        (Real.continuous_cos.comp (continuous_id.div_const 2)).abs.measurable)
  have hW₂_int : ∀ a b : ℝ, IntervalIntegrable W₂ volume a b :=
    intervalIntegrable_jacobiTrigWeight_ite hA hB (fun θ ↦ |Real.sin (θ / 2)| ≥ 1 / 2)
      (measurableSet_le measurable_const
        (Real.continuous_sin.comp (continuous_id.div_const 2)).abs.measurable)
  let B_W : ℝ → ℝ := fun v ↦ ∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ
  let B₁ : ℝ → ℝ := fun v ↦ ∫ θ in (u - v)..(u + v), W₁ θ
  let B₂ : ℝ → ℝ := fun v ↦ ∫ θ in (u - v)..(u + v), W₂ θ
  have hint_prod : ∀ (Bfn : ℝ → ℝ), Continuous Bfn →
      IntervalIntegrable (fun v ↦ fejerReal m v ^ s * v ^ q * Bfn v) volume 0 Real.pi :=
    fun Bfn hBfn ↦
      ((((hKs_cont.continuousOn).mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq)).mul
        hBfn.continuousOn).mono (by rw [uIcc_of_le Real.pi_pos.le])).intervalIntegrable
  have hB_le : ∀ v ∈ Icc (0 : ℝ) Real.pi, B_W v ≤ B₁ v + B₂ v := fun v hv ↦ by
    have hm0 := intervalIntegral.integral_mono_on (by linarith [hv.1])
      (intervalIntegrable_jacobiTrigWeight hA hB (u - v) (u + v))
      ((hW₁_int (u - v) (u + v)).add (hW₂_int (u - v) (u + v))) fun θ _ ↦ hW_split θ
    rwa [intervalIntegral.integral_add (hW₁_int (u - v) (u + v)) (hW₂_int (u - v) (u + v))] at hm0
  have hmono : ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B_W v ≤
      (∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B₁ v) +
      ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B₂ v := by
    have hI₁ := hint_prod B₁ (continuous_ball_integral hW₁_int u)
    have hI₂ := hint_prod B₂ (continuous_ball_integral hW₂_int u)
    refine (intervalIntegral.integral_mono_on Real.pi_pos.le
      (hint_prod B_W (continuous_ball_integral (intervalIntegrable_jacobiTrigWeight hA hB) u))
      (hI₁.add hI₂) fun v hv ↦ (mul_le_mul_of_nonneg_left (hB_le v hv)
        (mul_nonneg (pow_nonneg (fejerReal_nonneg m v) _) (Real.rpow_nonneg hv.1 _))).trans_eq
        (mul_add _ _ _)).trans_eq (intervalIntegral.integral_add hI₁ hI₂)
  have hu'_sin : 1 / (4 * (m : ℝ)) ≤ |Real.sin ((u - Real.pi) / 2)| := by
    rwa [show (u - Real.pi) / 2 = u / 2 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two, abs_neg]
  have hu'_cos : 1 / (4 * (m : ℝ)) ≤ |Real.cos ((u - Real.pi) / 2)| := by
    rwa [show (u - Real.pi) / 2 = u / 2 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have h2 := hC₂ hm hu'_sin hu'_cos
  have hW_eq : jacobiTrigWeight B A (u - Real.pi) = jacobiTrigWeight A B u := by
    simpa using (jacobiTrigWeight_add_pi A B (u - Real.pi)).symm
  have hB₂_eq : ∀ v : ℝ, B₂ v = ∫ θ in (u - Real.pi - v)..(u - Real.pi + v),
      |Real.sin (θ / 2)| ^ B * (if |Real.cos (θ / 2)| ≥ 1 / 2 then (1 : ℝ) else 0) *
        |Real.cos (θ / 2)| ^ A := fun v ↦ by
    dsimp only [B₂]
    have hcomp := intervalIntegral.integral_comp_add_right W₂ Real.pi
      (a := u - Real.pi - v) (b := u - Real.pi + v)
    rw [show u - Real.pi - v + Real.pi = u - v by ring,
      show u - Real.pi + v + Real.pi = u + v by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [W₂]; simp only [show (θ + Real.pi) / 2 = θ / 2 + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg]; ring
  rw [hW_eq] at h2
  have h2' : fejerPowNormConst m s * ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s * v ^ q * B₂ v ≤
      C₂ * (m : ℝ) ^ (-(q + 1)) * jacobiTrigWeight A B u := by simpa only [hB₂_eq] using h2
  have h0 := (mul_le_mul_of_nonneg_left hmono
    (fejerPowNormConst_pos (n := m) (s := s) hm).le).trans_eq (mul_add _ _ _)
  exact h0.trans ((add_le_add (hC₁ hm hu_sin hu_cos) h2').trans_eq (by ring))

/-- Weighted $L^p$ approximation error bound for `H - Polynomial.fejerConv m s H` wrt
`Polynomial.jacobiTrigWeight A B` across `1 ≤ p < ∞` when `H` is continuous, `2π`-periodic,
and has antiderivative derivative `D` supported where
`cos u ∈ (-1 + 1 / (4 * m^2), 1 - 1 / (4 * m^2))`. -/
theorem fejerConv_sub_jacobiTrigWeight_rpow_le {p A B : ℝ} (hp : 1 ≤ p) (hA : -1 < A)
    (hB : -1 < B) {s : ℕ} (hs : |A| + |B| + p + 3 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {H D : ℝ → ℝ},
      Continuous H → Function.Periodic H (2 * Real.pi) →
      (∀ a b : ℝ, IntervalIntegrable D volume a b) →
      (∀ a b : ℝ, IntervalIntegrable (fun u ↦ |D u| ^ p) volume a b) →
      (∀ y : ℝ, H y - H 0 = ∫ u in (0 : ℝ)..y, D u) →
      (∀ u : ℝ, D u ≠ 0 →
        Real.cos u ∈ Ioo (-1 + 1 / (4 * (m : ℝ) ^ 2)) (1 - 1 / (4 * (m : ℝ) ^ 2))) →
      IntervalIntegrable (fun θ ↦ |H θ - fejerConv m s H θ| ^ p * jacobiTrigWeight A B θ)
        volume (-Real.pi) Real.pi ∧
      ∫ θ in (-Real.pi)..Real.pi, |H θ - fejerConv m s H θ| ^ p * jacobiTrigWeight A B θ ≤
        C * (m : ℝ) ^ (-p) * ∫ u in (-Real.pi)..Real.pi, |D u| ^ p * jacobiTrigWeight A B u := by
  have hq : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have hp_pos : 0 < p := by linarith
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    fejerReal_moment_jacobiTrigWeight_le hA hB hq (s := s) (by linarith)
  refine ⟨2 * C₀, by positivity,
    fun {m} hm {H D} hH_cont hH_per hD_int hDp_int hftc hD_supp ↦ ?_⟩
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have herr_int : IntervalIntegrable (fun θ ↦
      |H θ - fejerConv m s H θ| ^ p * jacobiTrigWeight A B θ) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_jacobiTrigWeight hA hB (-Real.pi) Real.pi).continuousOn_mul
      ((hH_cont.sub (continuous_fejerConv m s (hH_cont.intervalIntegrable _ _))).abs.rpow_const
        fun _ ↦ Or.inr hp_pos.le).continuousOn
  refine ⟨herr_int, ?_⟩
  have hKs_cont : Continuous (fun v ↦ fejerReal m v ^ s) := (continuous_fejerReal m).pow s
  have hnc_pos := fejerPowNormConst_pos (n := m) (s := s) hm
  let K : ℝ → ℝ := fun v ↦ fejerPowNormConst m s * fejerReal m v ^ s
  have hK_nn : ∀ v, 0 ≤ K v := fun v ↦ mul_nonneg hnc_pos.le (pow_nonneg (fejerReal_nonneg m v) _)
  have hK_cont : Continuous K := continuous_const.mul hKs_cont
  have hK_even : ∀ v, K (-v) = K v := fun v ↦ by dsimp only [K]; rw [fejerReal_neg]
  have hK_one : ∫ v in (-Real.pi)..Real.pi, K v = 1 := by
    rw [intervalIntegral.integral_const_mul]
    exact fejerPowNormConst_mul_integral_fejerReal_pow hm
  have h_pt_θ : ∀ θ : ℝ, |H θ - fejerConv m s H θ| ^ p ≤
      ∫ v in (0 : ℝ)..Real.pi,
        K v * v ^ (p - 1) *
          ((∫ u in (θ - v)..θ, |D u| ^ p) + ∫ u in θ..(θ + v), |D u| ^ p) := fun θ ↦ by
    have hsub_eq : H θ - fejerConv m s H θ =
        ∫ v in (-Real.pi)..Real.pi, K v * (H θ - H (θ - v)) := by
      have hper : Function.Periodic (fun v ↦ fejerReal m v ^ s * H (θ - v)) (2 * Real.pi) :=
        fun v ↦ by dsimp only; rw [fejerReal_periodic m,
          show θ - (v + 2 * Real.pi) = (θ - v) - 2 * Real.pi by ring, hH_per.sub_eq]
      have hshift : ∫ u in (-Real.pi)..Real.pi, fejerReal m (θ - u) ^ s * H u =
          ∫ v in (-Real.pi)..Real.pi, fejerReal m v ^ s * H (θ - v) := by
        rw [← periodic_integral_sub_left' hper θ]
        exact intervalIntegral.integral_congr fun u _ ↦ by rw [sub_sub_cancel]
      have h1 : H θ = ∫ v in (-Real.pi)..Real.pi, K v * H θ := by
        rw [intervalIntegral.integral_mul_const, hK_one, one_mul]
      have h2 : fejerConv m s H θ = ∫ v in (-Real.pi)..Real.pi, K v * H (θ - v) := by
        rw [fejerConv_apply, hshift, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ ↦ by dsimp only [K]; ring
      have ha := (hK_cont.mul_const (H θ)).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
      have hb : IntervalIntegrable (fun v ↦ K v * H (θ - v)) volume (-Real.pi) Real.pi :=
        (hK_cont.mul (hH_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
      conv_lhs => rw [h1, h2]
      rw [← intervalIntegral.integral_sub ha hb]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring
    have h_tri_int : |H θ - fejerConv m s H θ| ≤
        ∫ v in (-Real.pi)..Real.pi, K v * |H θ - H (θ - v)| := by
      rw [hsub_eq]
      exact (intervalIntegral.abs_integral_le_integral_abs hpi).trans_eq
        (intervalIntegral.integral_congr fun v _ ↦ by rw [abs_mul, abs_of_nonneg (hK_nn v)])
    have h_diff_cont : Continuous (fun v ↦ |H θ - H (θ - v)|) :=
      (continuous_const.sub (hH_cont.comp (continuous_const.sub continuous_id))).abs
    have h_pow_int : IntervalIntegrable (fun v ↦ K v * |H θ - H (θ - v)| ^ p)
        volume (-Real.pi) Real.pi :=
      (hK_cont.mul (h_diff_cont.rpow_const fun _ ↦ Or.inr hp_pos.le)).intervalIntegrable _ _
    have hjen := rpow_intervalIntegral_mul_le hp hpi hK_nn (fun _ ↦ abs_nonneg _)
      (hK_cont.intervalIntegrable _ _)
      ((hK_cont.mul h_diff_cont).intervalIntegrable _ _) h_pow_int
    rw [hK_one, Real.one_rpow, one_mul] at hjen
    have hp1 : |H θ - fejerConv m s H θ| ^ p ≤
        ∫ v in (-Real.pi)..Real.pi, K v * |H θ - H (θ - v)| ^ p :=
      (Real.rpow_le_rpow (abs_nonneg _) h_tri_int hp_pos.le).trans hjen
    have h_jensen_pos : ∀ {v : ℝ}, 0 ≤ v →
        |H θ - H (θ - v)| ^ p ≤ v ^ (p - 1) * ∫ u in (θ - v)..θ, |D u| ^ p := fun {v} _ ↦ by
      rw [show H θ - H (θ - v) = ∫ u in (θ - v)..θ, D u by
        have := intervalIntegral.integral_add_adjacent_intervals
          (hD_int 0 (θ - v)) (hD_int (θ - v) θ)
        linarith [hftc θ, hftc (θ - v)] ]
      simpa [show θ - (θ - v) = v by ring] using
        abs_integral_rpow_le hp hD_int hDp_int (by linarith : θ - v ≤ θ)
    have h_jensen_neg : ∀ {v : ℝ}, 0 ≤ v →
        |H θ - H (θ + v)| ^ p ≤ v ^ (p - 1) * ∫ u in θ..(θ + v), |D u| ^ p := fun {v} _ ↦ by
      rw [show H θ - H (θ + v) = -(∫ u in θ..(θ + v), D u) by
        have := intervalIntegral.integral_add_adjacent_intervals (hD_int 0 θ) (hD_int θ (θ + v))
        linarith [hftc θ, hftc (θ + v)], abs_neg]
      simpa [show θ + v - θ = v by ring] using
        abs_integral_rpow_le hp hD_int hDp_int (by linarith : θ ≤ θ + v)
    have h_pow_neg_int : IntervalIntegrable (fun v ↦ K v * |H θ - H (θ - v)| ^ p)
        volume 0 Real.pi := intervalIntegrable_mono_Icc hpi
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ ⟨hpi, le_rfl⟩ h_pow_int
    have h_pow_pos_int : IntervalIntegrable (fun v ↦ K v * |H θ - H (θ + v)| ^ p)
        volume 0 Real.pi :=
      (hK_cont.mul ((continuous_const.sub (hH_cont.comp (continuous_const.add continuous_id))
        ).abs.rpow_const fun _ ↦ Or.inr hp_pos.le)).intervalIntegrable _ _
    have hsplit : ∫ v in (-Real.pi)..Real.pi, K v * |H θ - H (θ - v)| ^ p =
        ∫ v in (0 : ℝ)..Real.pi, K v * (|H θ - H (θ - v)| ^ p + |H θ - H (θ + v)| ^ p) := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_mono_Icc hpi ⟨le_rfl, hpi⟩
          ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩ h_pow_int) h_pow_neg_int
      have hcomp : ∫ v in (-Real.pi)..(0 : ℝ), K v * |H θ - H (θ - v)| ^ p =
          ∫ v in (0 : ℝ)..Real.pi, K v * |H θ - H (θ + v)| ^ p := by
        have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
          (fun v ↦ K v * |H θ - H (θ - v)| ^ p)
        rw [neg_zero] at hc; rw [← hc]
        exact intervalIntegral.integral_congr fun v _ ↦ by
          rw [hK_even, show θ - -v = θ + v by ring]
      rw [← hsp, hcomp, add_comm (∫ v in (0 : ℝ)..Real.pi, K v * |H θ - H (θ + v)| ^ p),
        ← intervalIntegral.integral_add h_pow_neg_int h_pow_pos_int]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring
    have hrhs_cont : ContinuousOn (fun v ↦ K v * v ^ (p - 1) *
        ((∫ u in (θ - v)..θ, |D u| ^ p) + ∫ u in θ..(θ + v), |D u| ^ p)) (Icc 0 Real.pi) := by
      let Ψ : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, |D u| ^ p
      have hΨ_cont : Continuous Ψ := intervalIntegral.continuous_primitive hDp_int 0
      rw [show (fun v ↦ K v * v ^ (p - 1) *
          ((∫ u in (θ - v)..θ, |D u| ^ p) + ∫ u in θ..(θ + v), |D u| ^ p)) =
          fun v ↦ K v * v ^ (p - 1) * ((Ψ θ - Ψ (θ - v)) + (Ψ (θ + v) - Ψ θ)) from
        _root_.funext fun v ↦ by
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hDp_int 0 (θ - v)) (hDp_int (θ - v) θ)
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            (hDp_int 0 θ) (hDp_int θ (θ + v))
          dsimp only [Ψ]; congr 1; linarith]
      exact (hK_cont.continuousOn.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq)).mul
        ((continuous_const.sub (hΨ_cont.comp (continuous_const.sub continuous_id))).add
          ((hΨ_cont.comp (continuous_const.add continuous_id)).sub continuous_const)).continuousOn
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
      ((h_pow_neg_int.add h_pow_pos_int).congr fun v _ ↦ (mul_add _ _ _).symm)
      (hrhs_cont.mono (by rw [uIcc_of_le Real.pi_pos.le])).intervalIntegrable fun v hv ↦ by
        have h1 := add_le_add (h_jensen_pos hv.1) (h_jensen_neg hv.1)
        rw [← mul_add] at h1
        exact (mul_le_mul_of_nonneg_left h1 (hK_nn v)).trans_eq (by ring)
    exact hp1.trans (hsplit ▸ hmono)
  have hD_ae_per : ∀ (k : ℤ), ∀ᵐ u ∂volume, D (u + (k : ℝ) * (2 * Real.pi)) = D u := fun k ↦ by
    set c : ℝ := (k : ℝ) * (2 * Real.pi)
    have hfun_eq : (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, D (u + c)) =
        fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, D u := _root_.funext fun y ↦ by
      have hc := intervalIntegral.integral_comp_add_right D c (a := (0 : ℝ)) (b := y)
      rw [zero_add] at hc
      have hsp := intervalIntegral.integral_add_adjacent_intervals (hD_int 0 c) (hD_int c (y + c))
      have hHy := (hH_per.int_mul k) y; have hHc := (hH_per.int_mul k) 0
      rw [zero_add] at hHc; dsimp only [c] at hsp hHy hHc hc ⊢
      linarith [hftc y, hftc (y + c), hftc c, hHy, hHc, hc]
    have h_ae_n : ∀ n : ℕ, ∀ᵐ u ∂volume, u ∈ uIcc (-(n : ℝ)) (n : ℝ) → D (u + c) = D u :=
      fun n ↦ by
      have hDc : IntervalIntegrable (fun u ↦ D (u + c)) volume (-(n : ℝ)) (n : ℝ) := by
        simpa only [add_sub_cancel_right] using
          (hD_int (-(n : ℝ) + c) ((n : ℝ) + c)).comp_add_right c
      filter_upwards [(hD_int (-(n : ℝ)) (n : ℝ)).ae_hasDerivAt_integral,
        hDc.ae_hasDerivAt_integral] with u hu₁ hu₂ hu_mem
      have h0_mem : (0 : ℝ) ∈ uIcc (-(n : ℝ)) (n : ℝ) := by
        rw [uIcc_of_le (by linarith : -(n : ℝ) ≤ (n : ℝ))]
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], Nat.cast_nonneg n⟩
      have hd₂ := hu₂ hu_mem 0 h0_mem; rw [hfun_eq] at hd₂
      exact hd₂.unique (hu₁ hu_mem 0 h0_mem)
    filter_upwards [ae_all_iff.mpr h_ae_n] with u hu
    obtain ⟨n, hn⟩ := exists_nat_ge |u|
    exact hu n (by rw [uIcc_of_le (by linarith : -(n : ℝ) ≤ (n : ℝ))]; exact abs_le.mp hn)
  have hDp_ae_shift : ∀ (k : ℤ), ∀ᵐ u ∂volume,
      |D (u + (k : ℝ) * (2 * Real.pi))| ^ p = |D u| ^ p := fun k ↦
    (hD_ae_per k).mono fun u hu ↦ by rw [hu]
  let S : Set ℝ := Ioc (-Real.pi) Real.pi
  let T : Set ℝ := Ioc 0 Real.pi
  let U : Set ℝ := Ioc (-2 * Real.pi) (2 * Real.pi)
  have hW_S : IntegrableOn (jacobiTrigWeight A B) S volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp
      (intervalIntegrable_jacobiTrigWeight hA hB (-Real.pi) Real.pi)
  have h_loc_le : ∀ {a b : ℝ}, a ≤ b →
      IntervalIntegrable (fun u ↦ |D u| ^ p * jacobiTrigWeight A B u) volume a b :=
    fun {a b} hab ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hW_ab := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
        (intervalIntegrable_jacobiTrigWeight hA hB a b)
      have hDp_ab := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hDp_int a b)
      refine (hDp_ab.const_mul ((4 * (m : ℝ)) ^ (|A| + |B|))).mono'
        (hDp_ab.aestronglyMeasurable.mul hW_ab.aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (jacobiTrigWeight_nonneg A B u))]
      by_cases hDu : D u = 0
      · simp [hDu, Real.zero_rpow hp_pos.ne']
      · have hsc := cos_mem_Ioo_imp_quarter_div_le hm (hD_supp u hDu)
        exact (mul_le_mul_of_nonneg_left (jacobiTrigWeight_bounds_of_quarter_div_le hm A B
          hsc.1 hsc.2).1 (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (mul_comm _ _)
  have h_loc_DpW : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ |D u| ^ p * jacobiTrigWeight A B u)
      volume a b := fun a b ↦ (le_total a b).elim (fun h ↦ h_loc_le h) (fun h ↦ (h_loc_le h).symm)
  have hDpW_two_pi : ∫ u in (-2 * Real.pi)..(2 * Real.pi), |D u| ^ p * jacobiTrigWeight A B u =
      2 * ∫ u in (-Real.pi)..Real.pi, |D u| ^ p * jacobiTrigWeight A B u := by
    have hshift2pi : ∀ a b : ℝ,
        ∫ u in (a + 2 * Real.pi)..(b + 2 * Real.pi), |D u| ^ p * jacobiTrigWeight A B u =
        ∫ u in a..b, |D u| ^ p * jacobiTrigWeight A B u := fun a b ↦ by
      rw [← intervalIntegral.integral_comp_add_right
        (fun u ↦ |D u| ^ p * jacobiTrigWeight A B u) (2 * Real.pi) (a := a) (b := b)]
      exact intervalIntegral.integral_congr_ae ((hDp_ae_shift 1).mono fun u hu _ ↦ by
        simp only [Int.cast_one, one_mul] at hu; rw [hu, jacobiTrigWeight_periodic A B u])
    have h_zero_2pi : ∫ u in (0 : ℝ)..(2 * Real.pi), |D u| ^ p * jacobiTrigWeight A B u =
        ∫ u in (-Real.pi)..Real.pi, |D u| ^ p * jacobiTrigWeight A B u := by
      have htail : ∫ u in Real.pi..(2 * Real.pi), |D u| ^ p * jacobiTrigWeight A B u =
          ∫ u in (-Real.pi)..0, |D u| ^ p * jacobiTrigWeight A B u := by
        simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
          hshift2pi (-Real.pi) 0
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (h_loc_DpW 0 Real.pi) (h_loc_DpW Real.pi (2 * Real.pi)), htail, add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (h_loc_DpW (-Real.pi) 0) (h_loc_DpW 0 Real.pi)]
    have h_neg2pi_zero : ∫ u in (-2 * Real.pi)..(0 : ℝ), |D u| ^ p * jacobiTrigWeight A B u =
        ∫ u in (-Real.pi)..Real.pi, |D u| ^ p * jacobiTrigWeight A B u := by
      rw [← h_zero_2pi]
      simpa [show -2 * Real.pi + 2 * Real.pi = (0 : ℝ) by ring, zero_add] using
        (hshift2pi (-2 * Real.pi) 0).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (h_loc_DpW (-2 * Real.pi) 0) (h_loc_DpW 0 (2 * Real.pi)),
      h_neg2pi_zero, h_zero_2pi, two_mul]
  let ΦD : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, |D u| ^ p
  have hΦD_cont : Continuous ΦD := intervalIntegral.continuous_primitive hDp_int 0
  have h_pt_θ' : ∀ θ : ℝ, |H θ - fejerConv m s H θ| ^ p * jacobiTrigWeight A B θ ≤
      ∫ v in (0 : ℝ)..Real.pi,
        K v * v ^ (p - 1) * (ΦD (θ + v) - ΦD (θ - v)) * jacobiTrigWeight A B θ := fun θ ↦ by
    have hsub_eq : ∀ v : ℝ, (∫ u in (θ - v)..θ, |D u| ^ p) + ∫ u in θ..(θ + v), |D u| ^ p =
        ΦD (θ + v) - ΦD (θ - v) := fun v ↦ by
      dsimp only [ΦD]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hDp_int 0 (θ - v)) (hDp_int (θ - v) θ)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hDp_int 0 θ) (hDp_int θ (θ + v))
      linarith
    have hpt := h_pt_θ θ; simp_rw [hsub_eq] at hpt
    exact (mul_le_mul_of_nonneg_right hpt (jacobiTrigWeight_nonneg A B θ)).trans_eq
      (intervalIntegral.integral_mul_const _ _).symm
  let G : ℝ × ℝ → ℝ := fun z ↦
    K z.2 * z.2 ^ (p - 1) * (ΦD (z.1 + z.2) - ΦD (z.1 - z.2)) * jacobiTrigWeight A B z.1
  have hG_prod : Integrable G ((volume.restrict S).prod (volume.restrict T)) := by
    have hT_ae : ∀ᵐ z ∂((volume.restrict S).prod (volume.restrict T)), z.2 ∈ T :=
      Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.preimage measurable_snd) |>.mpr
        (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
    exact integrable_mul_continuous_box_fst rfl rfl hW_S
      (((hK_cont.comp continuous_snd).mul (continuous_snd.abs.rpow_const fun _ ↦ Or.inr hq)).mul
        ((hΦD_cont.comp (continuous_fst.add continuous_snd)).sub
          (hΦD_cont.comp (continuous_fst.sub continuous_snd))))
      (hT_ae.mono fun z hz ↦ by
        change K z.2 * z.2 ^ (p - 1) * (ΦD (z.1 + z.2) - ΦD (z.1 - z.2)) =
          K z.2 * |z.2| ^ (p - 1) * (ΦD (z.1 + z.2) - ΦD (z.1 - z.2))
        rw [abs_of_pos hz.1])
  have h_rhs_θ_int : IntervalIntegrable
      (fun θ ↦ ∫ v in (0 : ℝ)..Real.pi, G (θ, v)) volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    simpa [IntegrableOn, intervalIntegral.integral_of_le Real.pi_pos.le] using
      hG_prod.integral_prod_left
  have hm1 := intervalIntegral.integral_mono_on hpi herr_int h_rhs_θ_int fun θ _ ↦ h_pt_θ' θ
  have hswap1 : ∫ θ in (-Real.pi)..Real.pi, ∫ v in (0 : ℝ)..Real.pi, G (θ, v) =
      ∫ v in (0 : ℝ)..Real.pi, ∫ θ in (-Real.pi)..Real.pi, G (θ, v) := by
    simp_rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le Real.pi_pos.le]
    exact (MeasureTheory.integral_prod G hG_prod).symm.trans
      (MeasureTheory.integral_prod_symm G hG_prod)
  have hDp_U : IntegrableOn (fun u ↦ |D u| ^ p) U volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp
      (hDp_int (-2 * Real.pi) (2 * Real.pi))
  let ΦW : ℝ → ℝ := fun y ↦ ∫ θ in (0 : ℝ)..y, jacobiTrigWeight A B θ
  have hΦW_cont : Continuous ΦW :=
    intervalIntegral.continuous_primitive (intervalIntegrable_jacobiTrigWeight hA hB) 0
  have hB_eq : ∀ a b : ℝ, ∫ θ in a..b, jacobiTrigWeight A B θ = ΦW b - ΦW a := fun a b ↦ by
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_jacobiTrigWeight hA hB 0 a)
      (intervalIntegrable_jacobiTrigWeight hA hB a b)
    dsimp only [ΦW]; linarith
  have h_fubini_v : ∀ v ∈ Ioc (0 : ℝ) Real.pi,
      ∫ θ in (-Real.pi)..Real.pi, G (θ, v) ≤
        ∫ u in (-2 * Real.pi)..(2 * Real.pi),
          |D u| ^ p * (K v * v ^ (p - 1) * ∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ) :=
    fun v hv ↦ by
      let F_v : ℝ × ℝ → ℝ := fun z ↦
        if z.1 - v < z.2 ∧ z.2 ≤ z.1 + v then jacobiTrigWeight A B z.1 * |D z.2| ^ p else 0
      have hF_v_prod : Integrable F_v ((volume.restrict S).prod (volume.restrict U)) := by
        have hprod0 : IntegrableOn (fun z : ℝ × ℝ ↦ jacobiTrigWeight A B z.1 * |D z.2| ^ p)
            (S ×ˢ U) volume := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact hW_S.mul_prod hDp_U
        have hm_set : MeasurableSet {z : ℝ × ℝ | z.1 - v < z.2 ∧ z.2 ≤ z.1 + v} :=
          (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
            (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
        have hK := hprod0.indicator hm_set
        rw [← show F_v = Set.indicator {z : ℝ × ℝ | z.1 - v < z.2 ∧ z.2 ≤ z.1 + v}
            (fun z ↦ jacobiTrigWeight A B z.1 * |D z.2| ^ p) by
          ext z; simp [F_v, indicator] ] at hK
        simpa [IntegrableOn, Measure.prod_restrict, ← Measure.volume_eq_prod] using hK
      have hlhs_row : ∫ θ in (-Real.pi)..Real.pi,
            (ΦD (θ + v) - ΦD (θ - v)) * jacobiTrigWeight A B θ =
          ∫ θ in S, ∫ u in U, F_v (θ, u) := by
        rw [intervalIntegral.integral_of_le hpi]
        refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
        have hΦ_eq : ΦD (θ + v) - ΦD (θ - v) = ∫ u in (θ - v)..(θ + v), |D u| ^ p := by
          have := intervalIntegral.integral_add_adjacent_intervals
            (hDp_int 0 (θ - v)) (hDp_int (θ - v) (θ + v))
          dsimp only [ΦD]; linarith
        have hset_eq : Ioc (θ - v) (θ + v) = U ∩ Ioc (θ - v) (θ + v) := by
          ext u; exact ⟨fun hu ↦ ⟨⟨by linarith [hθ.1, hv.2, hu.1],
            by linarith [hθ.2, hv.2, hu.2]⟩, hu⟩, fun h ↦ h.2⟩
        rw [hΦ_eq, mul_comm, intervalIntegral.integral_of_le (by linarith [hv.1]),
          ← integral_const_mul, hset_eq, ← setIntegral_indicator measurableSet_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [F_v, indicator]
      have hrhs_col : ∀ u ∈ U, ∫ θ in S, F_v (θ, u) ≤
          |D u| ^ p * ∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ := fun u _ ↦ by
        have hW_uv := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hv.1])).mp
          (intervalIntegrable_jacobiTrigWeight hA hB (u - v) (u + v))
        have hm_col : MeasurableSet {θ : ℝ | θ - v < u ∧ u ≤ θ + v} :=
          (measurableSet_lt (measurable_id.sub measurable_const) measurable_const).inter
            (measurableSet_le measurable_const (measurable_id.add measurable_const))
        have heq_ind : ∫ θ in S, F_v (θ, u) =
            ∫ θ in S ∩ {θ : ℝ | θ - v < u ∧ u ≤ θ + v}, jacobiTrigWeight A B θ * |D u| ^ p := by
          rw [← setIntegral_indicator hm_col]
          exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by simp [F_v, indicator]
        have h_icc_eq : ∫ θ in Icc (u - v) (u + v), jacobiTrigWeight A B θ * |D u| ^ p =
            |D u| ^ p * ∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ := by
          rw [← setIntegral_congr_set Ioc_ae_eq_Icc, integral_mul_const, mul_comm,
            intervalIntegral.integral_of_le (by linarith [hv.1])]
        rw [heq_ind, ← h_icc_eq]
        exact setIntegral_mono_set ((hW_uv.congr_set_ae Ioc_ae_eq_Icc.symm).mul_const _)
          (Eventually.of_forall fun θ ↦ mul_nonneg (jacobiTrigWeight_nonneg A B θ)
            (Real.rpow_nonneg (abs_nonneg _) _))
          (Eventually.of_forall fun θ ⟨_, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
      have hswap_v : ∫ θ in S, ∫ u in U, F_v (θ, u) = ∫ u in U, ∫ θ in S, F_v (θ, u) :=
        (MeasureTheory.integral_prod F_v hF_v_prod).symm.trans
          (MeasureTheory.integral_prod_symm F_v hF_v_prod)
      have hslice_eq : ∫ θ in (-Real.pi)..Real.pi, G (θ, v) = K v * v ^ (p - 1) *
          ∫ θ in (-Real.pi)..Real.pi, (ΦD (θ + v) - ΦD (θ - v)) * jacobiTrigWeight A B θ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [G]; ring
      have hB_cont_u :
          Continuous (fun u : ℝ ↦ ∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ) := by
        rw [show (fun u : ℝ ↦ ∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ) =
            fun u ↦ ΦW (u + v) - ΦW (u - v) from _root_.funext fun u ↦ hB_eq (u - v) (u + v)]
        exact (hΦW_cont.comp (continuous_id.add continuous_const)).sub
          (hΦW_cont.comp (continuous_id.sub continuous_const))
      have h_rhs_u_int : IntegrableOn
          (fun u ↦ |D u| ^ p * ∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ) U volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mp
          ((hDp_int (-2 * Real.pi) (2 * Real.pi)).continuousOn_mul hB_cont_u.continuousOn
            |>.congr fun u _ ↦ mul_comm _ _)
      have hmono_u := setIntegral_mono_on hF_v_prod.integral_prod_right h_rhs_u_int
        measurableSet_Ioc hrhs_col
      have hKv_nn : 0 ≤ K v * v ^ (p - 1) := mul_nonneg (hK_nn v) (Real.rpow_nonneg hv.1.le _)
      rw [hslice_eq, hlhs_row, hswap_v,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -2 * Real.pi ≤ 2 * Real.pi)]
      exact (mul_le_mul_of_nonneg_left hmono_u hKv_nn).trans_eq (by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring)
  let H_vu : ℝ × ℝ → ℝ := fun z ↦ |D z.2| ^ p *
    (K z.1 * z.1 ^ (p - 1) * ∫ θ in (z.2 - z.1)..(z.2 + z.1), jacobiTrigWeight A B θ)
  have hH_vu_prod : Integrable H_vu ((volume.restrict T).prod (volume.restrict U)) := by
    have hU_ae : ∀ᵐ z ∂((volume.restrict U).prod (volume.restrict T)), z.2 ∈ T :=
      Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.preimage measurable_snd) |>.mpr
        (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioc)
    have hswap_int : Integrable (fun z : ℝ × ℝ ↦
        (K z.2 * z.2 ^ (p - 1) * ∫ θ in (z.1 - z.2)..(z.1 + z.2), jacobiTrigWeight A B θ) *
          |D z.1| ^ p) ((volume.restrict U).prod (volume.restrict T)) :=
      integrable_mul_continuous_box_fst rfl rfl hDp_U
        (((hK_cont.comp continuous_snd).mul (continuous_snd.abs.rpow_const fun _ ↦ Or.inr hq)).mul
          ((hΦW_cont.comp (continuous_fst.add continuous_snd)).sub
            (hΦW_cont.comp (continuous_fst.sub continuous_snd))))
        (hU_ae.mono fun z hz ↦ by
          change K z.2 * z.2 ^ (p - 1) *
              ∫ θ in (z.1 - z.2)..(z.1 + z.2), jacobiTrigWeight A B θ =
            K z.2 * |z.2| ^ (p - 1) * (ΦW (z.1 + z.2) - ΦW (z.1 - z.2))
          rw [abs_of_pos hz.1, hB_eq (z.1 - z.2) (z.1 + z.2)])
    have hcomp_swap : Integrable (fun z : ℝ × ℝ ↦ (K z.1 * z.1 ^ (p - 1) *
        ∫ θ in (z.2 - z.1)..(z.2 + z.1), jacobiTrigWeight A B θ) * |D z.2| ^ p)
        ((volume.restrict T).prod (volume.restrict U)) := by
      rw [← (Measure.prod_swap : Measure.map Prod.swap
        ((volume.restrict T).prod (volume.restrict U)) = _)] at hswap_int
      exact hswap_int.comp_measurable measurable_swap
    exact hcomp_swap.congr (Eventually.of_forall fun z ↦ by dsimp only [H_vu]; ring)
  have hm2 : ∫ v in (0 : ℝ)..Real.pi, ∫ θ in (-Real.pi)..Real.pi, G (θ, v) ≤
      ∫ u in (-2 * Real.pi)..(2 * Real.pi), ∫ v in (0 : ℝ)..Real.pi, H_vu (v, u) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -2 * Real.pi ≤ 2 * Real.pi)]
    refine (setIntegral_mono_on ?_ hH_vu_prod.integral_prod_left measurableSet_Ioc fun v hv ↦ ?_
      ).trans_eq ((MeasureTheory.integral_prod H_vu hH_vu_prod).symm.trans
        (MeasureTheory.integral_prod_symm H_vu hH_vu_prod))
    · simpa [IntegrableOn, intervalIntegral.integral_of_le hpi] using hG_prod.integral_prod_right
    · simpa only [intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos] : -2 * Real.pi ≤ 2 * Real.pi), H_vu] using h_fubini_v v hv
  have h_pt_u : ∀ u : ℝ, ∫ v in (0 : ℝ)..Real.pi, H_vu (v, u) ≤
      C₀ * (m : ℝ) ^ (-p) * (|D u| ^ p * jacobiTrigWeight A B u) := fun u ↦ by
    by_cases hDu : D u = 0
    · simp [H_vu, hDu, Real.zero_rpow hp_pos.ne']
    · have hsc := cos_mem_Ioo_imp_quarter_div_le hm (hD_supp u hDu)
      have hfactor : ∫ v in (0 : ℝ)..Real.pi, H_vu (v, u) =
          |D u| ^ p * (fejerPowNormConst m s * ∫ v in (0 : ℝ)..Real.pi, fejerReal m v ^ s *
            v ^ (p - 1) * ∫ θ in (u - v)..(u + v), jacobiTrigWeight A B θ) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun v _ ↦ by dsimp only [H_vu, K]; ring
      have hmom := hC₀ hm hsc.1 hsc.2
      rw [show -(p - 1 + 1) = -p by ring] at hmom
      rw [hfactor]
      exact (mul_le_mul_of_nonneg_left hmom
        (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  have h_slice_u_int : IntervalIntegrable
      (fun u ↦ ∫ v in (0 : ℝ)..Real.pi, H_vu (v, u)) volume (-2 * Real.pi) (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le Real.pi_pos.le] using
      hH_vu_prod.integral_prod_right
  have hm3 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    h_slice_u_int ((h_loc_DpW (-2 * Real.pi) (2 * Real.pi)).const_mul (C₀ * (m : ℝ) ^ (-p)))
    fun u _ ↦ h_pt_u u
  rw [intervalIntegral.integral_const_mul, hDpW_two_pi] at hm3
  calc ∫ θ in (-Real.pi)..Real.pi, |H θ - fejerConv m s H θ| ^ p * jacobiTrigWeight A B θ
      ≤ ∫ θ in (-Real.pi)..Real.pi, ∫ v in (0 : ℝ)..Real.pi, G (θ, v) := hm1
    _ = ∫ v in (0 : ℝ)..Real.pi, ∫ θ in (-Real.pi)..Real.pi, G (θ, v) := hswap1
    _ ≤ ∫ u in (-2 * Real.pi)..(2 * Real.pi), ∫ v in (0 : ℝ)..Real.pi, H_vu (v, u) := hm2
    _ ≤ C₀ * (m : ℝ) ^ (-p) *
          (2 * ∫ u in (-Real.pi)..Real.pi, |D u| ^ p * jacobiTrigWeight A B u) := hm3
    _ = 2 * C₀ * (m : ℝ) ^ (-p) *
          ∫ u in (-Real.pi)..Real.pi, |D u| ^ p * jacobiTrigWeight A B u := by ring

/-- Weighted $L^1$ approximation error bound for `H - Polynomial.fejerConv m s H` wrt
`Polynomial.jacobiTrigWeight A B` (`p = 1` specialization of
`Polynomial.fejerConv_sub_jacobiTrigWeight_rpow_le`). -/
theorem fejerConv_sub_jacobiTrigWeight_le {A B : ℝ} (hA : -1 < A) (hB : -1 < B)
    {s : ℕ} (hs : |A| + |B| + 4 ≤ 2 * (s : ℝ)) :
    ∃ C > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ {H D : ℝ → ℝ},
      Continuous H → Function.Periodic H (2 * Real.pi) →
      (∀ a b : ℝ, IntervalIntegrable D volume a b) →
      (∀ y : ℝ, H y - H 0 = ∫ u in (0 : ℝ)..y, D u) →
      (∀ u : ℝ, D u ≠ 0 →
        Real.cos u ∈ Ioo (-1 + 1 / (4 * (m : ℝ) ^ 2)) (1 - 1 / (4 * (m : ℝ) ^ 2))) →
      IntervalIntegrable (fun θ ↦ |H θ - fejerConv m s H θ| * jacobiTrigWeight A B θ)
        volume (-Real.pi) Real.pi ∧
      ∫ θ in (-Real.pi)..Real.pi, |H θ - fejerConv m s H θ| * jacobiTrigWeight A B θ ≤
        C * (m : ℝ)⁻¹ * ∫ u in (-Real.pi)..Real.pi, |D u| * jacobiTrigWeight A B u := by
  obtain ⟨C, hC_pos, hC⟩ :=
    fejerConv_sub_jacobiTrigWeight_rpow_le (p := 1) le_rfl hA hB (by linarith)
  refine ⟨C, hC_pos, fun {m} hm {H D} hH_cont hH_per hD_int hftc hD_supp ↦ ?_⟩
  have hDp_int : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ |D u| ^ (1 : ℝ)) volume a b :=
    fun a b ↦ by simpa only [Real.rpow_one] using (hD_int a b).abs
  simpa only [Real.rpow_one, Real.rpow_neg_one] using
    hC hm hH_cont hH_per hD_int hDp_int hftc hD_supp

/-- Concrete non-degenerate witness for `fejerConv_deriv_jacobiTrigWeight_le` and
`fejerConv_sub_jacobiTrigWeight_le` at `A = B = 0`, `m = 2`, `s = 3` using the clamped linear
lift `H u = max (-1/2) (min (1/2) (cos u))`. -/
theorem fejerConv_jacobiTrigWeight_witness_bump :
    let H : ℝ → ℝ := fun u ↦ max (-1 / 2) (min (1 / 2) (Real.cos u))
    let D : ℝ → ℝ := fun u ↦ if Real.cos u ∈ Ioo (-1 / 2 : ℝ) (1 / 2) then -Real.sin u else 0
    Continuous H ∧ Function.Periodic H (2 * Real.pi) ∧ Function.Periodic D (2 * Real.pi) ∧
      (∀ u : ℝ, D u ≠ 0 →
        Real.cos u ∈ Ioo (-1 + 1 / (4 * (2 : ℝ) ^ 2)) (1 - 1 / (4 * (2 : ℝ) ^ 2))) ∧
      0 < ∫ u in (-Real.pi)..Real.pi, |D u| * jacobiTrigWeight 0 0 u := by
  intro H D
  refine ⟨continuous_const.max (continuous_const.min Real.continuous_cos),
    fun u ↦ by dsimp only [H]; rw [Real.cos_periodic u],
    fun u ↦ by dsimp only [D]; rw [Real.cos_periodic u, Real.sin_periodic u],
    fun u hu ↦ ?_, ?_⟩
  · dsimp only [D] at hu
    by_cases hc : Real.cos u ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    · exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hc) hu
  · have hD_int : IntervalIntegrable (fun u ↦ |D u| * jacobiTrigWeight 0 0 u)
        volume (-Real.pi) Real.pi := by
      have hmeas : AEStronglyMeasurable D (volume.restrict (uIoc (-Real.pi) Real.pi)) := by
        rw [show D = Set.indicator {u : ℝ | Real.cos u ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
            (fun u ↦ -Real.sin u) by ext u; simp [D, indicator] ]
        exact Real.continuous_sin.neg.aestronglyMeasurable.indicator
          (measurableSet_Ioo.preimage Real.continuous_cos.measurable)
      have hD_i : IntervalIntegrable D volume (-Real.pi) Real.pi :=
        (Real.continuous_sin.abs.intervalIntegrable (-Real.pi) Real.pi).mono_fun hmeas
          (Eventually.of_forall fun u ↦ by
            change ‖D u‖ ≤ ‖|Real.sin u|‖; dsimp only [D]; split_ifs <;> simp)
      exact intervalIntegrable_mul_jacobiTrigWeight_of_supp (by norm_num) (by norm_num)
        (m := 2) (by norm_num) (fun u ↦ abs_nonneg (D u)) hD_i.abs fun u hu ↦ by
          have hu' : D u ≠ 0 := abs_ne_zero.mp hu
          dsimp only [D] at hu'
          by_cases hc : Real.cos u ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
          · exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
          · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hc) hu'
    have h_pos_on : ∀ u ∈ Icc (Real.pi / 3 + 1 / 10) (Real.pi / 2),
        (1 / 2 : ℝ) ≤ |D u| * jacobiTrigWeight 0 0 u := fun u hu ↦ by
      have hcos_lt : Real.cos u < 1 / 2 := Real.cos_pi_div_three ▸
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith [Real.pi_pos, hu.2]) (by linarith [hu.1])
      have hcos_gt : -1 / 2 < Real.cos u := by
        linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩]
      have hsin_ge : 1 / 2 ≤ Real.sin u := Real.sin_pi_div_six ▸
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu.2
          (by linarith [Real.pi_gt_three, hu.1])
      dsimp only [D]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcos_gt, hcos_lt⟩ h, jacobiTrigWeight_apply,
        Real.rpow_zero, Real.rpow_zero, mul_one, mul_one, abs_neg, abs_of_nonneg (by linarith)]
      exact hsin_ge
    have ha_le_b : Real.pi / 3 + 1 / 10 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have h_sub_int := intervalIntegral.integral_mono_interval
      (by linarith [Real.pi_gt_three]) ha_le_b (by linarith [Real.pi_pos])
      (Eventually.of_forall fun u ↦ mul_nonneg (abs_nonneg _) (jacobiTrigWeight_nonneg 0 0 u))
      hD_int
    have h_lb := intervalIntegral.integral_mono_on ha_le_b intervalIntegrable_const
      (intervalIntegrable_mono_Icc (by linarith [Real.pi_pos])
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hD_int) h_pos_on
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_lb
    linarith [Real.pi_gt_three]

end Polynomial
end
