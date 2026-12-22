module

public import PaperLib.Analysis.BooleanFunction.ComplexSpectral
public import PaperLib.Analysis.BooleanFunction.TwoPoint

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# General Real and Complex Hypercontractivity on the Boolean Hypercube

General real-parameter Bonami–Beckner hypercontractivity across all $1 < p \le q$ via Gross's
two-point logarithmic Sobolev and Stroock–Varopoulos inequalities, its extension to complex-valued
functions on $(\iota \to \mathrm{Bool})$, Beckner's dual-exponent and Weissler's imaginary-parameter
complex hypercontractivity theorems, Weissler's infinitesimal quadratic criterion and open
conjecture, sharp `iff` characterizations on nonempty hypercubes, and homogeneous chaos corollaries.

## Main declarations
- `twoPointLpNorm_bonami_beckner_of_lt`, `cubeLpNorm_noiseOp_bonami_beckner_general`,
  `cubeLpNormC_complexNoiseOp_real_le`: general Bonami–Beckner hypercontractivity ($1 < p \le q$).
- `twoPoint_rpow_add_ge`, `twoPoint_beckner_complex_dual`,
  `cubeLpNormC_complexNoiseOp_beckner_dual_le`, `cubeLpNormC_complexNoiseOp_I_mul_le`: reverse
  Minkowski, Beckner dual-exponent, and Weissler imaginary-parameter complex hypercontractivity.
- `IsWeisslerQuadraticBound`, `WeisslerConjecture`, `isWeisslerQuadraticBound_zero`,
  `isWeisslerQuadraticBound_I_div_two`, `not_isWeisslerQuadraticBound_one_of_lt`,
  `isWeisslerQuadraticBound_I_mul_iff`, `isWeisslerQuadraticBound_real_iff`,
  `one_le_of_isWeisslerQuadraticBound`, `norm_le_min_of_isWeisslerQuadraticBound`: Weissler's
  infinitesimal quadratic criterion and canonical open conjecture predicate.
- `tendsto_twoPoint_complex_sub_one_div_sq`,
  `norm_le_one_of_forall_cubeLpNormC_complexNoiseOp_le`,
  `isWeisslerQuadraticBound_of_forall_cubeLpNormC_complexNoiseOp_le`,
  `forall_cubeLpNormC_complexNoiseOp_real_le_iff`,
  `forall_cubeLpNormC_complexNoiseOp_I_mul_le_iff`: asymptotics, necessities, and sharp `iff`s.
- `IsWalshHomogeneous.cubeLpNormC_le`, `IsWalshHomogeneous.cubeLpNormC_beckner_dual_le`,
  `IsWalshHomogeneous.min_mul_cubeLpNormC_le`, `IsWalshHomogeneous.cubeLpNormC_le_max`,
  `max_rpow_lt_div_rpow`: homogeneous degree-$d$ chaos moment comparison bounds.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open Filter Set
open scoped Topology BigOperators BooleanFunction

local notation "Ω[" ι "]" => (ι → Bool)

private lemma complex_norm_sq_eq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-! ### Gross's Two-Point Log-Sobolev Proof of General Bonami–Beckner ($1 < p \le q$) -/

section GrossTwoPoint

private lemma twoPoint_entropy_le_one_sub_sqrt_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / 2 ≤
      1 - Real.sqrt (1 - t ^ 2) := by
  let φ : ℝ → ℝ := fun u ↦
    1 - Real.sqrt (1 - u ^ 2) - ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2
  let φ' : ℝ → ℝ := fun u ↦
    u / Real.sqrt (1 - u ^ 2) - (Real.log (1 + u) - Real.log (1 - u)) / 2
  let φ'' : ℝ → ℝ := fun u ↦ 1 / ((1 - u ^ 2) * Real.sqrt (1 - u ^ 2)) - 1 / (1 - u ^ 2)
  have hsq_pos : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < 1 - u ^ 2 := fun u hu ↦ by nlinarith [hu.1, hu.2]
  have hl1 : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := fun u ↦ by
    simpa using (hasDerivAt_id' u).const_add (1 : ℝ)
  have hl2 : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := fun u ↦ by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
  have hd_sqrt : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-u / Real.sqrt (1 - u ^ 2)) u :=
    fun u hu ↦ by
      convert (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).sqrt
        (hsq_pos u hu).ne') using 1; ring
  have hderiv1 : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt φ (φ' u) u := fun u hu ↦ by
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2; have h1u : 0 < 1 + u := by linarith [hu.1]
    convert ((hasDerivAt_const u (1 : ℝ)).fun_sub (hd_sqrt u hu)).fun_sub
      ((((hl1 u).mul ((hl1 u).log h1u.ne')).fun_add
        ((hl2 u).mul ((hl2 u).log h1mu.ne'))).div_const 2) using 1
    dsimp [φ']; field_simp [h1u.ne', h1mu.ne']; ring
  have hderiv2 : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt φ' (φ'' u) u := fun u hu ↦ by
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2; have h1u : 0 < 1 + u := by linarith [hu.1]
    have hpos := hsq_pos u hu; have hs_pos := Real.sqrt_pos.mpr hpos
    convert ((hasDerivAt_id' u).fun_div (hd_sqrt u hu) hs_pos.ne').fun_sub
      ((((hl1 u).log h1u.ne').fun_sub ((hl2 u).log h1mu.ne')).div_const 2) using 1
    dsimp [φ'']; field_simp [hs_pos.ne', h1u.ne', h1mu.ne', hpos.ne']
    rw [show Real.sqrt (1 - u ^ 2) ^ 3 = (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) by
        rw [pow_succ, Real.sq_sqrt hpos.le],
      Real.sq_sqrt hpos.le]; ring
  have hsub : Ico (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 1 := fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
  have hmono_φ' : MonotoneOn φ' (Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ'') (convex_Ico 0 1)
      (fun u hu ↦ (hderiv2 u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv2 u (hsub (interior_subset hu))).hasDerivWithinAt)
      (fun u hu ↦ by
        have hp := hsq_pos u (hsub (interior_subset hu))
        have hs : Real.sqrt (1 - u ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg u])
        dsimp [φ'']; linarith [one_div_le_one_div_of_le (mul_pos hp (Real.sqrt_pos.mpr hp))
          (mul_le_of_le_one_right hp.le hs)])
  have hmono_φ : MonotoneOn φ (Ico 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Ico 0 1)
      (fun u hu ↦ (hderiv1 u (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hderiv1 u (hsub (interior_subset hu))).hasDerivWithinAt)
      (fun u hu ↦ by
        rw [← show φ' 0 = 0 by simp [φ']]
        exact hmono_φ' (left_mem_Ico.mpr zero_lt_one) (interior_subset hu) (interior_subset hu).1)
  have hφt : 0 ≤ φ t := by
    rw [← show φ 0 = 0 by simp [φ]]
    exact hmono_φ (left_mem_Ico.mpr zero_lt_one) ⟨ht0, ht1⟩ ht0
  dsimp [φ] at hφt; linarith

private lemma twoPoint_entropy_le_one_sub_sqrt {t : ℝ} (ht : |t| < 1) :
    ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / 2 ≤
      1 - Real.sqrt (1 - t ^ 2) := by
  rcases le_or_gt 0 t with ht0 | ht0
  · exact twoPoint_entropy_le_one_sub_sqrt_nonneg ht0 (by rwa [abs_of_nonneg ht0] at ht)
  · have h := twoPoint_entropy_le_one_sub_sqrt_nonneg (by linarith : 0 ≤ -t)
      (by rwa [abs_of_neg ht0] at ht)
    rwa [show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring, neg_sq, add_comm] at h

private lemma twoPoint_log_sobolev {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 -
      ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) ≤ (u - v) ^ 2 / 2 := by
  have hd : 0 < u ^ 2 + v ^ 2 := by positivity
  set s : ℝ := (u ^ 2 + v ^ 2) / 2; set t : ℝ := (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have ht_abs : |t| < 1 := by
    rw [abs_lt]; constructor <;> [rw [lt_div_iff₀ hd]; rw [div_lt_iff₀ hd]] <;>
      nlinarith [sq_pos_of_pos hu, sq_pos_of_pos hv]
  have h1pt : 1 + t = u ^ 2 / s := by dsimp [s, t]; field_simp [hd.ne']; ring
  have h1mt : 1 - t = v ^ 2 / s := by dsimp [s, t]; field_simp [hd.ne']; ring
  have hsqrt : Real.sqrt (1 - t ^ 2) = u * v / s := by
    rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, h1pt, h1mt,
      show u ^ 2 / s * (v ^ 2 / s) = (u * v / s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hent := mul_le_mul_of_nonneg_left (twoPoint_entropy_le_one_sub_sqrt ht_abs) hs.le
  rw [h1pt, h1mt, hsqrt, Real.log_div (sq_pos_of_pos hu).ne' hs.ne',
    Real.log_div (sq_pos_of_pos hv).ne' hs.ne'] at hent
  have hlhs : s * ((u ^ 2 / s * (Real.log (u ^ 2) - Real.log s) +
      v ^ 2 / s * (Real.log (v ^ 2) - Real.log s)) / 2) =
      (u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 - s * Real.log s := by
    field_simp [hs.ne']; dsimp [s]; ring
  have hrhs : s * (1 - u * v / s) = (u - v) ^ 2 / 2 := by field_simp [hs.ne']; dsimp [s]; ring
  linarith

private lemma stroock_varopoulos_twoPoint {p x y : ℝ} (hp1 : 1 < p) (hx : 0 < x) (hy : 0 < y) :
    (x ^ (p / 2) - y ^ (p / 2)) ^ 2 ≤
      (p ^ 2 / (4 * (p - 1))) * (x - y) * (x ^ (p - 1) - y ^ (p - 1)) := by
  have hle_case : ∀ {a b : ℝ}, 0 < b → b ≤ a →
      (a ^ (p / 2) - b ^ (p / 2)) ^ 2 ≤
        (p ^ 2 / (4 * (p - 1))) * (a - b) * (a ^ (p - 1) - b ^ (p - 1)) := fun {a b} hb hba ↦ by
    rcases hba.eq_or_lt with rfl | hlt; · simp
    have hp0 : 0 < p := zero_lt_one.trans hp1; have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * (a - b) - 2 * c * (2 / p) * (a ^ (p / 2) - b ^ (p / 2)) +
        (a ^ (p - 1) - b ^ (p - 1)) / (p - 1) := fun c ↦ by
      let φ : ℝ → ℝ := fun u ↦ c ^ 2 * (u - b) - 2 * c * (2 / p) * (u ^ (p / 2) - b ^ (p / 2)) +
        (u ^ (p - 1) - b ^ (p - 1)) / (p - 1)
      have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt φ ((c - u ^ (p / 2 - 1)) ^ 2) u := fun u hu ↦ by
        have hd1 := ((hasDerivAt_id' u).sub_const b).const_mul (c ^ 2)
        have hd2 := ((hasDerivAt_id' u).rpow_const (p := p / 2) (Or.inl hu.ne')).sub_const
          (b ^ (p / 2))
        have hd3 := (((hasDerivAt_id' u).rpow_const (p := p - 1) (Or.inl hu.ne')).sub_const
          (b ^ (p - 1))).div_const (p - 1)
        convert (hd1.fun_sub (hd2.const_mul (2 * c * (2 / p)))).fun_add hd3 using 1
        rw [show p - 1 - 1 = p - 2 by ring, show u ^ (p - 2) = (u ^ (p / 2 - 1)) ^ 2 by
          rw [← Real.rpow_two, ← Real.rpow_mul hu.le]; congr 1; ring]
        field_simp [hp0.ne', hp_sub.ne']; ring
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
        (fun u hu ↦ (hd u (hb.trans_le hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd u (hb.trans_le (interior_subset hu))).hasDerivWithinAt)
        (fun _ _ ↦ sq_nonneg _)
      rw [← show φ b = 0 by simp [φ]]; exact hmono le_rfl hlt.le hlt.le
    set A : ℝ := a - b; set B : ℝ := (2 / p) * (a ^ (p / 2) - b ^ (p / 2))
    set C : ℝ := (a ^ (p - 1) - b ^ (p - 1)) / (p - 1)
    have hA : 0 < A := sub_pos.mpr hlt
    have hspec := hquad (B / A)
    have hrew : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA.ne']; ring
    have hBC : B ^ 2 ≤ A * C :=
      ((div_le_iff₀ hA).mp (by dsimp [A, B, C] at hspec hrew ⊢; linarith)).trans_eq (mul_comm C A)
    have hmul := mul_le_mul_of_nonneg_left hBC (show 0 ≤ p ^ 2 / 4 by positivity)
    dsimp [A, B, C] at hmul
    exact le_trans (le_of_eq (by field_simp [hp0.ne']; ring))
      (hmul.trans_eq (by dsimp [A]; field_simp [hp_sub.ne']))
  rcases le_total y x with hyx | hxy
  · exact hle_case hy hyx
  · rw [show (x ^ (p / 2) - y ^ (p / 2)) ^ 2 = (y ^ (p / 2) - x ^ (p / 2)) ^ 2 by ring, mul_assoc,
      show (x - y) * (x ^ (p - 1) - y ^ (p - 1)) = (y - x) * (y ^ (p - 1) - x ^ (p - 1)) by ring,
      ← mul_assoc]
    exact hle_case hx hxy

private lemma twoPointLpNorm_bonami_beckner_pos {p q a b : ℝ} (hp1 : 1 < p) (hpq : p ≤ q)
    (hab : |b| < a) :
    twoPointLpNorm q (a + Real.sqrt ((p - 1) / (q - 1)) * b)
        (a - Real.sqrt ((p - 1) / (q - 1)) * b) ≤
      twoPointLpNorm p (a + b) (a - b) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1; have hq_sub : 0 < q - 1 := by linarith
  let P : ℝ → ℝ := fun t ↦ 1 + (p - 1) * Real.exp (2 * t)
  let X : ℝ → ℝ := fun t ↦ a + Real.exp (-t) * b; let Y : ℝ → ℝ := fun t ↦ a - Real.exp (-t) * b
  let M : ℝ → ℝ := fun t ↦ (X t ^ P t + Y t ^ P t) / 2
  let G : ℝ → ℝ := fun t ↦ (1 / P t) * Real.log (M t)
  have hP_gt : ∀ t : ℝ, 1 < P t := fun t ↦ by
    dsimp [P]; linarith [mul_pos hp_sub (Real.exp_pos (2 * t))]
  have h_abs : ∀ t ∈ Ici (0 : ℝ), |Real.exp (-t) * b| ≤ |b| := fun t ht ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
    exact mul_le_of_le_one_left (abs_nonneg b) (Real.exp_le_one_iff.mpr (by linarith [ht.out]))
  have hX_pos : ∀ t ∈ Ici (0 : ℝ), 0 < X t := fun t ht ↦ by
    dsimp [X]; linarith [h_abs t ht, neg_abs_le (Real.exp (-t) * b)]
  have hY_pos : ∀ t ∈ Ici (0 : ℝ), 0 < Y t := fun t ht ↦ by
    dsimp [Y]; linarith [h_abs t ht, le_abs_self (Real.exp (-t) * b)]
  have hM_pos : ∀ t ∈ Ici (0 : ℝ), 0 < M t := fun t ht ↦ by
    dsimp [M]; positivity [Real.rpow_pos_of_pos (hX_pos t ht) (P t),
      Real.rpow_pos_of_pos (hY_pos t ht) (P t)]
  have hdP : ∀ t : ℝ, HasDerivAt P (2 * (P t - 1)) t := fun t ↦ by
    convert ((((hasDerivAt_id' t).const_mul (2 : ℝ)).exp).const_mul (p - 1)).const_add 1 using 1
    dsimp [P]; ring
  have hdX : ∀ t : ℝ, HasDerivAt X (-(X t - Y t) / 2) t := fun t ↦ by
    convert (((hasDerivAt_id' t).neg.exp).mul_const b).const_add a using 1; dsimp [X, Y]; ring
  have hdY : ∀ t : ℝ, HasDerivAt Y ((X t - Y t) / 2) t := fun t ↦ by
    convert (hasDerivAt_const t a).fun_sub (((hasDerivAt_id' t).neg.exp).mul_const b) using 1
    dsimp [X, Y]; ring
  have hderivG : ∀ t ∈ Ici (0 : ℝ), ∃ d : ℝ, HasDerivAt G d t ∧ d ≤ 0 := fun t ht ↦ by
    have hx := hX_pos t ht; have hy := hY_pos t ht; have hm := hM_pos t ht
    have hpt := hP_gt t; have hpt0 : 0 < P t := zero_lt_one.trans hpt
    set m' : ℝ :=
      ((-(X t - Y t) / 2 * P t * X t ^ (P t - 1) + 2 * (P t - 1) * X t ^ P t * Real.log (X t)) +
       ((X t - Y t) / 2 * P t * Y t ^ (P t - 1) + 2 * (P t - 1) * Y t ^ P t * Real.log (Y t))) / 2
    have hdM : HasDerivAt M m' t :=
      (((hdX t).rpow (hdP t) hx).fun_add ((hdY t).rpow (hdP t) hy)).div_const 2
    have hdInvP : HasDerivAt (fun s : ℝ ↦ 1 / P s) (-(2 * (P t - 1)) / P t ^ 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).fun_div (hdP t) hpt0.ne' using 1; ring
    set g' : ℝ := (-(2 * (P t - 1)) / P t ^ 2) * Real.log (M t) + (1 / P t) * (m' / M t)
    refine ⟨g', hdInvP.mul (hdM.log hm.ne'), ?_⟩
    set u : ℝ := X t ^ (P t / 2); set v : ℝ := Y t ^ (P t / 2)
    have hsq : ∀ {z : ℝ}, 0 < z → (z ^ (P t / 2)) ^ 2 = z ^ P t := fun {z} hz ↦ by
      rw [← Real.rpow_two, ← Real.rpow_mul hz.le, div_mul_cancel₀ _ two_ne_zero]
    have hlsi := twoPoint_log_sobolev (Real.rpow_pos_of_pos hx (P t / 2))
      (Real.rpow_pos_of_pos hy (P t / 2))
    rw [hsq hx, hsq hy, Real.log_rpow hx, Real.log_rpow hy] at hlsi
    have hsv' : (P t - 1) * (u - v) ^ 2 ≤
        (P t ^ 2 / 4) * (X t - Y t) * (X t ^ (P t - 1) - Y t ^ (P t - 1)) :=
      (mul_le_mul_of_nonneg_left (stroock_varopoulos_twoPoint hpt hx hy)
        (sub_pos.mpr hpt).le).trans_eq (by field_simp [(sub_pos.mpr hpt).ne'])
    have hnum : P t * m' - 2 * (P t - 1) * M t * Real.log (M t) ≤ 0 := by
      rw [show P t * m' - 2 * (P t - 1) * M t * Real.log (M t) =
          2 * (P t - 1) * ((X t ^ P t * (P t * Real.log (X t)) +
            Y t ^ P t * (P t * Real.log (Y t))) / 2 - M t * Real.log (M t)) -
          (P t ^ 2 / 4) * (X t - Y t) * (X t ^ (P t - 1) - Y t ^ (P t - 1)) by dsimp [m']; ring]
      have hm2 := mul_le_mul_of_nonneg_left hlsi (show 0 ≤ 2 * (P t - 1) by linarith)
      dsimp [M] at hm2 ⊢; linarith
    rw [show g' = (P t * m' - 2 * (P t - 1) * M t * Real.log (M t)) / (P t ^ 2 * M t) by
      dsimp [g']; field_simp [hpt0.ne', hm.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have hanti : AntitoneOn G (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hderivG t ht).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hderivG t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by obtain ⟨d, hd, hdn⟩ := hderivG t (interior_subset ht); rwa [hd.deriv])
  let r₀ : ℝ := Real.sqrt ((p - 1) / (q - 1)); let T : ℝ := -Real.log r₀
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hp_sub hq_sub)
  have hT_nn : 0 ≤ T := by
    dsimp [T]; linarith [Real.log_nonpos hr₀_pos.le
      (Real.sqrt_le_one.mpr ((div_le_one hq_sub).mpr (by linarith)))]
  have hPT : P T = q := by
    have h2T : Real.exp (2 * T) = (q - 1) / (p - 1) := by
      rw [show 2 * T = -(2 * Real.log r₀) by dsimp [T]; ring, Real.exp_neg,
        show (2 : ℝ) * Real.log r₀ = (2 : ℕ) * Real.log r₀ by norm_num, Real.exp_natCast_mul,
        Real.exp_log hr₀_pos, Real.sq_sqrt (div_pos hp_sub hq_sub).le, inv_div]
    dsimp [P]; rw [h2T, mul_div_cancel₀ _ hp_sub.ne']; ring
  have hval : ∀ t ∈ Ici (0 : ℝ), Real.exp (G t) = twoPointLpNorm (P t) (X t) (Y t) := fun t ht ↦ by
    dsimp [G]; rw [mul_comm, ← Real.rpow_def_of_pos (hM_pos t ht), twoPointLpNorm_def,
      abs_of_pos (hX_pos t ht), abs_of_pos (hY_pos t ht)]
  have hexp_le := Real.exp_le_exp.mpr (hanti le_rfl hT_nn hT_nn)
  rw [hval T hT_nn, hval 0 le_rfl, hPT, show P 0 = p by simp [P]] at hexp_le
  simpa [X, Y, T, Real.exp_log hr₀_pos] using hexp_le

private lemma twoPointLpNorm_bonami_beckner_nonneg {p q a b : ℝ} (hp1 : 1 < p) (hpq : p ≤ q)
    (hab : |b| ≤ a) :
    twoPointLpNorm q (a + Real.sqrt ((p - 1) / (q - 1)) * b)
        (a - Real.sqrt ((p - 1) / (q - 1)) * b) ≤
      twoPointLpNorm p (a + b) (a - b) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hq0 : 0 < q := hp0.trans_le hpq
  have hcont : ∀ s : ℝ, 0 < s → ∀ r : ℝ,
      Continuous (fun ε : ℝ ↦ twoPointLpNorm s (a + ε + r * b) (a + ε - r * b)) := by
    intro s hs r
    have h1 : Continuous (fun ε : ℝ ↦ |a + ε + r * b| ^ s) := by fun_prop
    have h2 : Continuous (fun ε : ℝ ↦ |a + ε - r * b| ^ s) := by fun_prop
    have h3 : Continuous (fun ε : ℝ ↦ (|a + ε + r * b| ^ s + |a + ε - r * b| ^ s) / 2) :=
      (h1.add h2).div_const 2
    simpa only [twoPointLpNorm_def] using h3.rpow_const (fun _ ↦ Or.inr (by positivity))
  have hl : Tendsto (fun ε : ℝ ↦ twoPointLpNorm q (a + ε + Real.sqrt ((p - 1) / (q - 1)) * b)
      (a + ε - Real.sqrt ((p - 1) / (q - 1)) * b)) (𝓝[>] 0)
      (𝓝 (twoPointLpNorm q (a + Real.sqrt ((p - 1) / (q - 1)) * b)
        (a - Real.sqrt ((p - 1) / (q - 1)) * b))) := by
    simpa only [add_zero] using ((hcont q hq0 _).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hr : Tendsto (fun ε : ℝ ↦ twoPointLpNorm p (a + ε + b) (a + ε - b)) (𝓝[>] 0)
      (𝓝 (twoPointLpNorm p (a + b) (a - b))) := by
    simpa only [one_mul, add_zero] using ((hcont p hp0 1).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact twoPointLpNorm_bonami_beckner_pos hp1 hpq (by linarith)

private lemma twoPoint_complex_real_of_lt {p q r : ℝ} (hp1 : 1 < p) (hpq : p ≤ q)
    (hr : |r| ≤ Real.sqrt ((p - 1) / (q - 1))) (a b : ℂ) :
    ((‖a + (r : ℂ) * b‖ ^ q + ‖a - (r : ℂ) * b‖ ^ q) / 2) ^ (1 / q) ≤
      ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p) := by
  have hq0 : 0 < q := (zero_lt_one.trans hp1).trans_le hpq
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1; have hq_sub : 0 < q - 1 := by linarith
  let r₀ : ℝ := Real.sqrt ((p - 1) / (q - 1))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hp_sub hq_sub)
  have hr1 : |r| ≤ 1 := hr.trans (Real.sqrt_le_one.mpr ((div_le_one hq_sub).mpr (by linarith)))
  have hdiv : |r / r₀| ≤ 1 := by
    rw [abs_div, abs_of_pos hr₀_pos]; exact (div_le_one hr₀_pos).mpr hr
  let A : ℝ := (‖a + b‖ + ‖a - b‖) / 2; let B : ℝ := (‖a + b‖ - ‖a - b‖) / 2
  have hle : ∀ s : ℝ, |s| ≤ 1 → ‖a + (s : ℂ) * b‖ ≤ A + s * B := fun s hs ↦ by
    have hsl := abs_le.mp hs
    rw [show a + (s : ℂ) * b = (((1 + s) / 2 : ℝ) : ℂ) * (a + b) +
        (((1 - s) / 2 : ℝ) : ℂ) * (a - b) by push_cast; ring,
      show A + s * B = (1 + s) / 2 * ‖a + b‖ + (1 - s) / 2 * ‖a - b‖ by dsimp [A, B]; ring]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (1 + s) / 2 by linarith),
        abs_of_nonneg (show 0 ≤ (1 - s) / 2 by linarith)])
  have h2 : ‖a - (r : ℂ) * b‖ ≤ A - r * B := by
    simpa [sub_eq_add_neg, neg_mul] using hle (-r) (by rwa [abs_neg])
  have hBA : |(r / r₀) * B| ≤ A := by
    have hB : |B| ≤ A := abs_le.mpr (by
      dsimp [A, B]; constructor <;> linarith [norm_nonneg (a + b), norm_nonneg (a - b)])
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg B) hdiv).trans hB
  calc ((‖a + (r : ℂ) * b‖ ^ q + ‖a - (r : ℂ) * b‖ ^ q) / 2) ^ (1 / q)
      ≤ twoPointLpNorm q (A + r * B) (A - r * B) := by
        rw [twoPointLpNorm_def]
        exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (add_le_add
          (Real.rpow_le_rpow (norm_nonneg _) ((hle r hr1).trans (le_abs_self _)) hq0.le)
          (Real.rpow_le_rpow (norm_nonneg _) (h2.trans (le_abs_self _)) hq0.le)) zero_le_two)
          (by positivity)
    _ = twoPointLpNorm q (A + r₀ * ((r / r₀) * B)) (A - r₀ * ((r / r₀) * B)) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hr₀_pos.ne']
    _ ≤ twoPointLpNorm p (A + (r / r₀) * B) (A - (r / r₀) * B) :=
        twoPointLpNorm_bonami_beckner_nonneg hp1 hpq hBA
    _ ≤ twoPointLpNorm p (A + B) (A - B) := twoPointLpNorm_contractivity hp1.le hdiv A B
    _ = ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p) := by
        rw [twoPointLpNorm_def, show A + B = ‖a + b‖ by dsimp [A, B]; ring,
          show A - B = ‖a - b‖ by dsimp [A, B]; ring,
          abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]

/-- **General Two-Point Bonami–Beckner Inequality (Gross 1975)**: for all exponents $1 < p \le q$
(without requiring $p \le 2 \le q$), any correlation $\rho \in \mathbb{R}$ with
$|\rho| \le \sqrt{(p - 1) / (q - 1)}$, and all $a, b \in \mathbb{R}$,
$\Psi_q(a + \rho b, a - \rho b) \le \Psi_p(a + b, a - b)$. -/
theorem twoPointLpNorm_bonami_beckner_of_lt {p q ρ : ℝ} (hp1 : 1 < p) (hpq : p ≤ q)
    (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) (a b : ℝ) :
    twoPointLpNorm q (a + ρ * b) (a - ρ * b) ≤ twoPointLpNorm p (a + b) (a - b) := by
  have h := twoPoint_complex_real_of_lt hp1 hpq hρ (a : ℂ) (b : ℂ)
  simpa only [twoPointLpNorm_def, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h

end GrossTwoPoint

/-! ### Beckner's Dual-Exponent Complex Two-Point Inequality -/

section BecknerComplexTwoPoint

/-- **Two-Point Reverse Minkowski Inequality**: for $0 < s \le 1$ and nonnegative
$c_1, c_2, d_1, d_2 \in \mathbb{R}$,
$\bigl((c_1^s + c_2^s) / 2\bigr)^{1/s} + \bigl((d_1^s + d_2^s) / 2\bigr)^{1/s}
\le \bigl(((c_1 + d_1)^s + (c_2 + d_2)^s) / 2\bigr)^{1/s}$. -/
theorem twoPoint_rpow_add_ge {s c₁ c₂ d₁ d₂ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    ((c₁ ^ s + c₂ ^ s) / 2) ^ (1 / s) + ((d₁ ^ s + d₂ ^ s) / 2) ^ (1 / s) ≤
      (((c₁ + d₁) ^ s + (c₂ + d₂) ^ s) / 2) ^ (1 / s) := by
  let A : ℝ := ((c₁ ^ s + c₂ ^ s) / 2) ^ (1 / s); let B : ℝ := ((d₁ ^ s + d₂ ^ s) / 2) ^ (1 / s)
  have hpow : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      (((u ^ s + v ^ s) / 2) ^ (1 / s)) ^ s = (u ^ s + v ^ s) / 2 := fun {u v} _ _ ↦ by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hzero : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      0 = ((u ^ s + v ^ s) / 2) ^ (1 / s) → u = 0 ∧ v = 0 := fun {u v} hu hv h0 ↦ by
    have havg : (u ^ s + v ^ s) / 2 = 0 := by rw [← hpow hu hv, ← h0, Real.zero_rpow hs0.ne']
    exact ⟨(Real.rpow_eq_zero hu hs0.ne').mp (le_antisymm
      (by linarith [Real.rpow_nonneg hv s]) (Real.rpow_nonneg hu s)),
      (Real.rpow_eq_zero hv hs0.ne').mp (le_antisymm
        (by linarith [Real.rpow_nonneg hu s]) (Real.rpow_nonneg hv s))⟩
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · obtain ⟨h1, h2⟩ := hzero hc₁ hc₂ hA0
    change A + B ≤ _; rw [← hA0, zero_add, h1, h2, zero_add, zero_add]
  rcases hB_nn.eq_or_lt with hB0 | hB_pos
  · obtain ⟨h1, h2⟩ := hzero hd₁ hd₂ hB0
    change A + B ≤ _; rw [← hB0, add_zero, h1, h2, add_zero, add_zero]
  have hAB : 0 < A + B := add_pos hA_pos hB_pos; let θ : ℝ := A / (A + B)
  have hθ : θ + B / (A + B) = 1 := by dsimp [θ]; field_simp [hAB.ne']
  have hstep : ∀ {c d : ℝ}, 0 ≤ c → 0 ≤ d →
      θ * (c / A) ^ s + (B / (A + B)) * (d / B) ^ s ≤ ((c + d) / (A + B)) ^ s := by
    intro c d hc hd
    have h := (Real.concaveOn_rpow hs0.le hs1).2 (div_nonneg hc hA_pos.le)
      (div_nonneg hd hB_pos.le) (div_nonneg hA_pos.le hAB.le) (div_nonneg hB_pos.le hAB.le) hθ
    simp only [smul_eq_mul] at h
    rwa [show θ * (c / A) + (B / (A + B)) * (d / B) = (c + d) / (A + B) by
      dsimp [θ]; field_simp [hA_pos.ne', hB_pos.ne', hAB.ne']] at h
  have hsum : ∀ {u v M : ℝ}, 0 ≤ u → 0 ≤ v → 0 < M → M ^ s = (u ^ s + v ^ s) / 2 →
      ((u / M) ^ s + (v / M) ^ s) / 2 = 1 := fun {u v M} hu hv hM hMs ↦ by
    rw [Real.div_rpow hu hM.le, Real.div_rpow hv hM.le,
      show (u ^ s / M ^ s + v ^ s / M ^ s) / 2 = ((u ^ s + v ^ s) / 2) / M ^ s by ring,
      ← hMs, div_self (Real.rpow_pos_of_pos hM s).ne']
  have havg : 1 ≤ (((c₁ + d₁) / (A + B)) ^ s + ((c₂ + d₂) / (A + B)) ^ s) / 2 := by
    have hlin : θ * (((c₁ / A) ^ s + (c₂ / A) ^ s) / 2) +
        (B / (A + B)) * (((d₁ / B) ^ s + (d₂ / B) ^ s) / 2) = 1 := by
      rw [hsum hc₁ hc₂ hA_pos (hpow hc₁ hc₂), hsum hd₁ hd₂ hB_pos (hpow hd₁ hd₂), mul_one,
        mul_one, hθ]
    linarith [add_le_add (hstep hc₁ hd₁) (hstep hc₂ hd₂)]
  rw [Real.div_rpow (add_nonneg hc₁ hd₁) hAB.le, Real.div_rpow (add_nonneg hc₂ hd₂) hAB.le,
    show ((c₁ + d₁) ^ s / (A + B) ^ s + (c₂ + d₂) ^ s / (A + B) ^ s) / 2 =
      (((c₁ + d₁) ^ s + (c₂ + d₂) ^ s) / 2) / (A + B) ^ s by ring] at havg
  simpa only [← Real.rpow_mul hAB.le, mul_one_div_cancel hs0.ne', Real.rpow_one] using
    Real.rpow_le_rpow (Real.rpow_nonneg hAB.le s)
      ((one_le_div (Real.rpow_pos_of_pos hAB s)).mp havg) (by positivity : 0 ≤ 1 / s)

/-- **Beckner's Two-Point Complex Hypercontractivity (Dual Exponents)**: for $1 < p \le 2$,
$q = p / (p - 1)$, $\gamma = \sqrt{p - 1}$, and $a, b \in \mathbb{C}$,
$\Psi_q^{\mathbb{C}}(a + i\gamma b, a - i\gamma b) \le \Psi_p^{\mathbb{C}}(a + b, a - b)$. -/
theorem twoPoint_beckner_complex_dual {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (a b : ℂ) :
    ((‖a + Complex.I * (Real.sqrt (p - 1) : ℂ) * b‖ ^ (p / (p - 1)) +
        ‖a - Complex.I * (Real.sqrt (p - 1) : ℂ) * b‖ ^ (p / (p - 1))) / 2) ^
        (1 / (p / (p - 1))) ≤
      ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1; have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set q : ℝ := p / (p - 1); set γ : ℝ := Real.sqrt (p - 1)
  have hq2 : 2 ≤ q := (le_div_iff₀ hp_sub).mpr (by linarith); have hq0 : 0 < q := by linarith
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hp_sub
  have hγ_sq : γ ^ 2 = p - 1 := Real.sq_sqrt hp_sub.le
  by_cases ha : a = 0
  · subst ha
    have hn : ‖Complex.I * (γ : ℂ) * b‖ = γ * ‖b‖ := by
      simp [Complex.norm_real, abs_of_pos hγ_pos]
    simp only [zero_add, zero_sub, norm_neg, hn]
    rw [show ((γ * ‖b‖) ^ q + (γ * ‖b‖) ^ q) / 2 = (γ * ‖b‖) ^ q by ring,
      show (‖b‖ ^ p + ‖b‖ ^ p) / 2 = ‖b‖ ^ p by ring,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg b), mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact mul_le_of_le_one_left (norm_nonneg b) (Real.sqrt_le_one.mpr (by linarith))
  · let w : ℂ := b / a; have hba : b = a * w := by dsimp [w]; field_simp [ha]
    have hscale : ∀ (s : ℝ) (c : ℂ), 0 < s →
        ((‖a + c * b‖ ^ s + ‖a - c * b‖ ^ s) / 2) ^ (1 / s) =
          ‖a‖ * ((‖1 + c * w‖ ^ s + ‖1 - c * w‖ ^ s) / 2) ^ (1 / s) := fun s c hs ↦ by
      rw [show a + c * b = a * (1 + c * w) by rw [hba]; ring,
        show a - c * b = a * (1 - c * w) by rw [hba]; ring, norm_mul, norm_mul,
        Real.mul_rpow (norm_nonneg a) (norm_nonneg _),
        Real.mul_rpow (norm_nonneg a) (norm_nonneg _), ← mul_add, mul_div_assoc,
        Real.mul_rpow (Real.rpow_nonneg (norm_nonneg a) s) (by positivity),
        ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hs.ne', Real.rpow_one]
    rw [hscale q (Complex.I * (γ : ℂ)) hq0,
      show ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p) =
        ‖a‖ * ((‖1 + w‖ ^ p + ‖1 - w‖ ^ p) / 2) ^ (1 / p) by
          simpa only [one_mul] using hscale p 1 hp0]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    set x : ℝ := w.re; set y : ℝ := w.im
    have hnl1 : ‖1 + Complex.I * (γ : ℂ) * w‖ ^ 2 = (1 - γ * y) ^ 2 + (γ * x) ^ 2 := by
      rw [complex_norm_sq_eq]; simp [x, y]; ring
    have hnl2 : ‖1 - Complex.I * (γ : ℂ) * w‖ ^ 2 = (1 + γ * y) ^ 2 + (γ * x) ^ 2 := by
      rw [complex_norm_sq_eq]; simp [x, y]
    have hnr1 : ‖1 + w‖ ^ 2 = (1 + x) ^ 2 + y ^ 2 := by rw [complex_norm_sq_eq]; simp [x, y]
    have hnr2 : ‖1 - w‖ ^ 2 = (1 - x) ^ 2 + y ^ 2 := by rw [complex_norm_sq_eq]; simp [x, y]
    set L : ℝ := ((‖1 + Complex.I * (γ : ℂ) * w‖ ^ q +
        ‖1 - Complex.I * (γ : ℂ) * w‖ ^ q) / 2) ^ (1 / q)
    set R : ℝ := ((‖1 + w‖ ^ p + ‖1 - w‖ ^ p) / 2) ^ (1 / p)
    have hL_nn : 0 ≤ L := Real.rpow_nonneg (by positivity) _
    have hR_nn : 0 ≤ R := Real.rpow_nonneg (by positivity) _
    have hpow_h : ∀ (z : ℂ) (s : ℝ), ‖z‖ ^ s = (‖z‖ ^ 2) ^ (s / 2) := fun z s ↦ by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg z), mul_div_cancel₀ s two_ne_zero]
    have hreal_h : ∀ (u s : ℝ), |u| ^ s = (u ^ 2) ^ (s / 2) := fun u s ↦ by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg u), mul_div_cancel₀ s two_ne_zero]
    have hbb_q : twoPointLpNorm q (1 - γ * y) (1 + γ * y) ^ 2 ≤ 1 + y ^ 2 := by
      have hγ_q : |γ| ≤ 1 / Real.sqrt (q - 1) := by
        rw [abs_of_pos hγ_pos, show q - 1 = 1 / (p - 1) by dsimp [q]; field_simp [hp_sub.ne']; ring,
          Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div]
      rw [twoPointLpNorm_comm q (1 - γ * y) (1 + γ * y)]
      have hsq := pow_le_pow_left₀ (twoPointLpNorm_nonneg q _ _)
        (twoPointLpNorm_le_twoPointLpNorm_two hq2 hγ_q 1 y) 2
      rwa [twoPointLpNorm_two_add_sub_sq, one_pow] at hsq
    have hbb_p : 1 + (p - 1) * x ^ 2 ≤ twoPointLpNorm p (1 + x) (1 - x) ^ 2 := by
      have hsq := pow_le_pow_left₀ (twoPointLpNorm_nonneg 2 _ _)
        (twoPointLpNorm_two_le_twoPointLpNorm hp1 hp2 (by rw [abs_of_pos hγ_pos]) 1 x) 2
      rwa [twoPointLpNorm_two_add_sub_sq, one_pow, mul_pow, hγ_sq] at hsq
    have hsq_le : L ^ 2 ≤ R ^ 2 := calc
      L ^ 2 = twoPointLpNorm (q / 2) ((1 - γ * y) ^ 2 + (γ * x) ^ 2)
                ((1 + γ * y) ^ 2 + (γ * x) ^ 2) := by
          dsimp [L]; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), twoPointLpNorm_def,
            show (1 / q) * 2 = 1 / (q / 2) by ring, hpow_h _ q, hpow_h _ q, hnl1, hnl2,
            abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      _ ≤ twoPointLpNorm (q / 2) ((1 - γ * y) ^ 2) ((1 + γ * y) ^ 2) +
            twoPointLpNorm (q / 2) ((γ * x) ^ 2) ((γ * x) ^ 2) :=
          twoPointLpNorm_add_le (by linarith) _ _ _ _
      _ = twoPointLpNorm q (1 - γ * y) (1 + γ * y) ^ 2 + (γ * x) ^ 2 := by
          rw [twoPointLpNorm_same (by positivity), abs_of_nonneg (sq_nonneg _),
            twoPointLpNorm_def, twoPointLpNorm_def, abs_of_nonneg (sq_nonneg _),
            abs_of_nonneg (sq_nonneg _), ← hreal_h (1 - γ * y) q, ← hreal_h (1 + γ * y) q]
          conv_rhs => enter [1]; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
          congr 2; ring
      _ ≤ (1 + y ^ 2) + (p - 1) * x ^ 2 := by rw [mul_pow, hγ_sq]; linarith [hbb_q]
      _ ≤ twoPointLpNorm p (1 + x) (1 - x) ^ 2 + y ^ 2 := by linarith [hbb_p]
      _ = ((((1 + x) ^ 2) ^ (p / 2) + ((1 - x) ^ 2) ^ (p / 2)) / 2) ^ (1 / (p / 2)) +
            (((y ^ 2) ^ (p / 2) + (y ^ 2) ^ (p / 2)) / 2) ^ (1 / (p / 2)) := by
          congr 1
          · rw [twoPointLpNorm_def, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
              show (1 / p) * 2 = 1 / (p / 2) by ring, hreal_h (1 + x) p, hreal_h (1 - x) p]
          · symm; rw [show ((y ^ 2) ^ (p / 2) + (y ^ 2) ^ (p / 2)) / 2 = (y ^ 2) ^ (p / 2) by ring,
              ← Real.rpow_mul (sq_nonneg y), mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ ((((1 + x) ^ 2 + y ^ 2) ^ (p / 2) + ((1 - x) ^ 2 + y ^ 2) ^ (p / 2)) / 2) ^
            (1 / (p / 2)) :=
          twoPoint_rpow_add_ge (by positivity) (by linarith) (sq_nonneg _) (sq_nonneg _)
            (sq_nonneg _) (sq_nonneg _)
      _ = R ^ 2 := by
          symm; dsimp [R]; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
            show (1 / p) * 2 = 1 / (p / 2) by ring, hpow_h _ p, hpow_h _ p, hnr1, hnr2]
    nlinarith [sq_nonneg (R - L)]

end BecknerComplexTwoPoint

/-! ### Tensorized General Real and Complex Hypercontractivity -/

section Tensorization

private lemma cubeLpNorm_div_norm_rpow_aux {ι : Type*} [Fintype ι] {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (g : Ω[ι] → ℂ) :
    cubeLpNorm (q / p) (fun y ↦ ‖g y‖ ^ p) = cubeLpNormC q g ^ p := by
  have hfun : (fun y : Ω[ι] ↦ |‖g y‖ ^ p| ^ (q / p)) = fun y ↦ ‖g y‖ ^ q := funext fun y ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (g y)) p),
      ← Real.rpow_mul (norm_nonneg (g y)), mul_div_cancel₀ q hp.ne']
  rw [cubeLpNorm_def, hfun, cubeLpNormC_def,
    ← Real.rpow_mul (cubeExpect_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg (g y)) q)]
  congr 1; field_simp [hp.ne', hq.ne']

private lemma cubeLpNormC_complexNoiseOp_le_sliceBool {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {p q : ℝ} {z : ℂ} (hp0 : 0 < p) (hpq : p ≤ q)
    (htwo : ∀ a b : ℂ,
      ((‖a + z * b‖ ^ q + ‖a - z * b‖ ^ q) / 2) ^ (1 / q) ≤
        ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p))
    (f : Ω[ι] → ℂ)
    (h₀ : cubeLpNormC q (complexNoiseOp z (fun w ↦ f (sliceBool i false w))) ≤
      cubeLpNormC p (fun w ↦ f (sliceBool i false w)))
    (h₁ : cubeLpNormC q (complexNoiseOp z (fun w ↦ f (sliceBool i true w))) ≤
      cubeLpNormC p (fun w ↦ f (sliceBool i true w))) :
    cubeLpNormC q (complexNoiseOp z f) ≤ cubeLpNormC p f := by
  have hq0 : 0 < q := hp0.trans_le hpq; let r : ℝ := q / p
  have hr1 : 1 ≤ r := (one_le_div hp0).mpr hpq; have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let f₀ := fun w ↦ f (sliceBool i false w); let f₁ := fun w ↦ f (sliceBool i true w)
  let U₀ : ({j : ι // j ≠ i} → Bool) → ℝ := fun y ↦ ‖complexNoiseOp z f₀ y‖ ^ p
  let U₁ : ({j : ι // j ≠ i} → Bool) → ℝ := fun y ↦ ‖complexNoiseOp z f₁ y‖ ^ p
  have hpt : ∀ y : {j : ι // j ≠ i} → Bool,
      (‖complexNoiseOp z f (sliceBool i false y)‖ ^ q +
        ‖complexNoiseOp z f (sliceBool i true y)‖ ^ q) / 2 ≤ ((U₀ y + U₁ y) / 2) ^ r := fun y ↦ by
    let g₀ := complexNoiseOp z f₀ y; let g₁ := complexNoiseOp z f₁ y
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
      (htwo ((g₀ + g₁) / 2) ((g₀ - g₁) / 2)) hq0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
      show (g₀ + g₁) / 2 + (g₀ - g₁) / 2 = g₀ by ring,
      show (g₀ + g₁) / 2 - (g₀ - g₁) / 2 = g₁ by ring] at hpow
    rwa [complexNoiseOp_sliceBool_false i z f y, complexNoiseOp_sliceBool_true i z f y]
  have hexp_q : cubeLpNormC q (complexNoiseOp z f) ^ q ≤
      cubeLpNorm r (fun y ↦ (1 / 2 : ℝ) * (U₀ + U₁) y) ^ r := by
    rw [cubeLpNormC_rpow hq0, cubeExpect_eq_avg_sliceBool i, cubeLpNorm_rpow hr0,
      ← cubeExpect_add, div_eq_inv_mul, ← cubeExpect_smul]
    refine cubeExpect_mono fun y ↦ ?_
    rw [← div_eq_inv_mul, show (1 / 2 : ℝ) * (U₀ + U₁) y = (U₀ y + U₁ y) / 2 by
      change (1 / 2 : ℝ) * (U₀ y + U₁ y) = (U₀ y + U₁ y) / 2; ring,
      abs_of_nonneg (div_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
        (Real.rpow_nonneg (norm_nonneg _) p)) zero_le_two)]
    exact hpt y
  have hrpow_inv := Real.rpow_le_rpow (Real.rpow_nonneg (cubeLpNormC_nonneg q _) q) hexp_q
    (by positivity : 0 ≤ 1 / r)
  rw [← Real.rpow_mul (cubeLpNormC_nonneg q _), ← Real.rpow_mul (cubeLpNorm_nonneg r _),
    mul_one_div_cancel hr0.ne', Real.rpow_one,
    show q * (1 / r) = p by dsimp [r]; field_simp [hp0.ne', hq0.ne']] at hrpow_inv
  have hmink : cubeLpNorm r (fun y ↦ (1 / 2 : ℝ) * (U₀ + U₁) y) ≤
      (cubeLpNormC q (complexNoiseOp z f₀) ^ p + cubeLpNormC q (complexNoiseOp z f₁) ^ p) / 2 := by
    calc cubeLpNorm r (fun y ↦ (1 / 2 : ℝ) * (U₀ + U₁) y)
        = (1 / 2 : ℝ) * cubeLpNorm r (U₀ + U₁) := by
          rw [cubeLpNorm_smul hr0, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (cubeLpNorm r U₀ + cubeLpNorm r U₁) :=
          mul_le_mul_of_nonneg_left (cubeLpNorm_add_le hr1 U₀ U₁) (by norm_num)
      _ = _ := by
          rw [cubeLpNorm_div_norm_rpow_aux hp0 hq0, cubeLpNorm_div_norm_rpow_aux hp0 hq0]; ring
  have hp_pow : cubeLpNormC q (complexNoiseOp z f) ^ p ≤ cubeLpNormC p f ^ p := by
    have h₀' := (Real.rpow_le_rpow (cubeLpNormC_nonneg q _) h₀ hp0.le).trans_eq
      (cubeLpNormC_rpow hp0 _)
    have h₁' := (Real.rpow_le_rpow (cubeLpNormC_nonneg q _) h₁ hp0.le).trans_eq
      (cubeLpNormC_rpow hp0 _)
    rw [cubeLpNormC_rpow hp0 f, cubeExpect_eq_avg_sliceBool i (fun x ↦ ‖f x‖ ^ p)]
    linarith [hrpow_inv.trans hmink]
  simpa only [← Real.rpow_mul (cubeLpNormC_nonneg q _), ← Real.rpow_mul (cubeLpNormC_nonneg p _),
    mul_one_div_cancel hp0.ne', Real.rpow_one] using
    Real.rpow_le_rpow (Real.rpow_nonneg (cubeLpNormC_nonneg q _) p) hp_pow
      (by positivity : 0 ≤ 1 / p)

private lemma cubeLpNormC_complexNoiseOp_le_of_twoPoint_aux.{u} {p q : ℝ} {z : ℂ}
    (hp0 : 0 < p) (hpq : p ≤ q)
    (htwo : ∀ a b : ℂ,
      ((‖a + z * b‖ ^ q + ‖a - z * b‖ ^ q) / 2) ^ (1 / q) ≤
        ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p)) :
    ∀ (n : ℕ) {ι : Type u} [Fintype ι], Fintype.card ι = n →
      ∀ (f : Ω[ι] → ℂ), cubeLpNormC q (complexNoiseOp z f) ≤ cubeLpNormC p f := by
  intro n; induction n with
  | zero =>
    intro ι _ hcard f
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    rw [show f = fun _ : Ω[ι] ↦ f isEmptyElim from
        funext fun _ ↦ congr_arg f (funext fun i ↦ hempty.elim i),
      complexNoiseOp_const, cubeLpNormC_const (hp0.trans_le hpq), cubeLpNormC_const hp0]
  | succ n ih =>
    intro ι _ hcard f; classical
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hc : Fintype.card {j : ι // j ≠ i} = n := by
      have hadd : Fintype.card {j : ι // j ≠ i} + 1 = Fintype.card ι := by
        rw [Fintype.card_subtype_compl, show Fintype.card {j : ι // j = i} = 1 from
          Fintype.card_unique]
        exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
      omega
    exact cubeLpNormC_complexNoiseOp_le_sliceBool i hp0 hpq htwo f (ih hc _) (ih hc _)

/-- **Real-Parameter Bonami–Beckner Hypercontractivity (Complex)**: for $1 < p \le q$ and
$|r| \le \sqrt{(p - 1) / (q - 1)}$, $\|T_r f\|_q \le \|f\|_p$. -/
theorem cubeLpNormC_complexNoiseOp_real_le {ι : Type*} [Fintype ι] {p q r : ℝ}
    (hp1 : 1 < p) (hpq : p ≤ q) (hr : |r| ≤ Real.sqrt ((p - 1) / (q - 1))) (f : Ω[ι] → ℂ) :
    cubeLpNormC q (complexNoiseOp (r : ℂ) f) ≤ cubeLpNormC p f :=
  cubeLpNormC_complexNoiseOp_le_of_twoPoint_aux (zero_lt_one.trans hp1) hpq
    (twoPoint_complex_real_of_lt hp1 hpq hr) (Fintype.card ι) rfl f

/-- **General Bonami–Beckner Hypercontractivity (Real)**: for $1 < p \le q$ and
$|\rho| \le \sqrt{(p - 1) / (q - 1)}$, $\|T_\rho f\|_q \le \|f\|_p$. -/
theorem cubeLpNorm_noiseOp_bonami_beckner_general {ι : Type*} [Fintype ι] {p q ρ : ℝ}
    (hp1 : 1 < p) (hpq : p ≤ q) (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) (f : Ω[ι] → ℝ) :
    cubeLpNorm q (noiseOp ρ f) ≤ cubeLpNorm p f := by
  have h := cubeLpNormC_complexNoiseOp_real_le hp1 hpq hρ (fun x ↦ (f x : ℂ))
  rwa [show complexNoiseOp (ρ : ℂ) (fun x ↦ (f x : ℂ)) = fun x ↦ (noiseOp ρ f x : ℂ) from
      funext fun x ↦ complexNoiseOp_ofReal_eq_noiseOp ρ f x,
    cubeLpNormC_ofReal_eq_cubeLpNorm, cubeLpNormC_ofReal_eq_cubeLpNorm] at h

/-- **Beckner's Dual-Exponent Complex Hypercontractivity**: for $1 < p \le 2$,
$\|T_{i\sqrt{p - 1}} f\|_{p / (p - 1)} \le \|f\|_p$. -/
theorem cubeLpNormC_complexNoiseOp_beckner_dual_le {ι : Type*} [Fintype ι] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (f : Ω[ι] → ℂ) :
    cubeLpNormC (p / (p - 1)) (complexNoiseOp (Complex.I * (Real.sqrt (p - 1) : ℂ)) f) ≤
      cubeLpNormC p f :=
  cubeLpNormC_complexNoiseOp_le_of_twoPoint_aux (zero_lt_one.trans hp1)
    ((le_div_iff₀ (sub_pos.mpr hp1)).mpr (by nlinarith))
    (fun a b ↦ twoPoint_beckner_complex_dual hp1 hp2 a b) (Fintype.card ι) rfl f

/-- **Weissler's Imaginary-Parameter Complex Hypercontractivity**: for $1 \le p \le 2 \le q$ and
$|t| \le \min(\sqrt{p - 1}, 1 / \sqrt{q - 1})$, $\|T_{it} f\|_q \le \|f\|_p$. -/
theorem cubeLpNormC_complexNoiseOp_I_mul_le {ι : Type*} [Fintype ι] {p q t : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (ht : |t| ≤ min (Real.sqrt (p - 1)) (1 / Real.sqrt (q - 1))) (f : Ω[ι] → ℂ) :
    cubeLpNormC q (complexNoiseOp (Complex.I * (t : ℂ)) f) ≤ cubeLpNormC p f := by
  have hq0 : 0 < q := by linarith
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Complex.ofReal_zero, mul_zero, complexNoiseOp_zero_param, cubeLpNormC_const hq0]
    exact (norm_cubeExpectC_le f).trans ((cubeLpNormC_one f).symm.trans_le
      (cubeLpNormC_mono zero_lt_one hp1 f))
  · have hpos_case : ∀ s : ℝ, 0 < s → s ≤ min (Real.sqrt (p - 1)) (1 / Real.sqrt (q - 1)) →
        cubeLpNormC q (complexNoiseOp (Complex.I * (s : ℂ)) f) ≤ cubeLpNormC p f :=
      fun s hs_pos hs_le ↦ by
        have hq_sub : 0 < q - 1 := by linarith
        have hs_sq_p : s ^ 2 ≤ p - 1 := by
          have h := pow_le_pow_left₀ hs_pos.le (hs_le.trans (min_le_left _ _)) 2
          rwa [Real.sq_sqrt (by linarith)] at h
        have hs_sq_q : s ^ 2 * (q - 1) ≤ 1 := by
          have h := pow_le_pow_left₀ (mul_nonneg hs_pos.le (Real.sqrt_nonneg _))
            ((le_div_iff₀ (Real.sqrt_pos.mpr hq_sub)).mp (hs_le.trans (min_le_right _ _))) 2
          rwa [mul_pow, Real.sq_sqrt hq_sub.le, one_pow] at h
        let r : ℝ := 1 + s ^ 2
        have hr1 : 1 < r := by dsimp [r]; nlinarith
        have hrp : r ≤ p := by dsimp [r]; linarith
        calc cubeLpNormC q (complexNoiseOp (Complex.I * (s : ℂ)) f)
            ≤ cubeLpNormC (r / (r - 1)) (complexNoiseOp (Complex.I * (s : ℂ)) f) :=
              cubeLpNormC_mono hq0 ((le_div_iff₀ (sub_pos.mpr hr1)).mpr (by dsimp [r]; nlinarith)) _
          _ = cubeLpNormC (r / (r - 1))
                (complexNoiseOp (Complex.I * (Real.sqrt (r - 1) : ℂ)) f) := by
              rw [show r - 1 = s ^ 2 by dsimp [r]; ring, Real.sqrt_sq hs_pos.le]
          _ ≤ cubeLpNormC r f := cubeLpNormC_complexNoiseOp_beckner_dual_le hr1 (hrp.trans hp2) f
          _ ≤ cubeLpNormC p f := cubeLpNormC_mono (zero_lt_one.trans hr1) hrp f
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · rw [show complexNoiseOp (Complex.I * (t : ℂ)) f =
          fun x ↦ complexNoiseOp (Complex.I * ((-t : ℝ) : ℂ)) f (antipodal x) from funext fun x ↦ by
            rw [show Complex.I * (t : ℂ) = -(Complex.I * ((-t : ℝ) : ℂ)) by push_cast; ring,
              complexNoiseOp_neg], cubeLpNormC_antipodal]
      exact hpos_case (-t) (neg_pos.mpr hneg) (by rwa [abs_of_neg hneg] at ht)
    · exact hpos_case t hpos (by rwa [abs_of_pos hpos] at ht)

end Tensorization

/-! ### Weissler's Infinitesimal Quadratic Criterion, Conjecture, and Sharp Necessities -/

section WeisslerCriterion

/-- **Weissler's infinitesimal quadratic criterion**: $z \in \mathbb{C}$ satisfies the local
second-order condition for $L^p \to L^q$ contractivity of $T_z$ if for all $w \in \mathbb{C}$,
$(q - 2)(\mathrm{Re}(wz))^2 + \|wz\|^2 \le (p - 2)(\mathrm{Re}\, w)^2 + \|w\|^2$. -/
def IsWeisslerQuadraticBound (p q : ℝ) (z : ℂ) : Prop :=
  ∀ w : ℂ, (q - 2) * (w * z).re ^ 2 + ‖w * z‖ ^ 2 ≤ (p - 2) * w.re ^ 2 + ‖w‖ ^ 2

lemma isWeisslerQuadraticBound_def (p q : ℝ) (z : ℂ) :
    IsWeisslerQuadraticBound p q z =
      (∀ w : ℂ, (q - 2) * (w * z).re ^ 2 + ‖w * z‖ ^ 2 ≤ (p - 2) * w.re ^ 2 + ‖w‖ ^ 2) := rfl

@[simp, grind =] lemma isWeisslerQuadraticBound_iff {p q : ℝ} {z : ℂ} :
    IsWeisslerQuadraticBound p q z ↔
      ∀ w : ℂ, (q - 2) * (w * z).re ^ 2 + ‖w * z‖ ^ 2 ≤ (p - 2) * w.re ^ 2 + ‖w‖ ^ 2 := Iff.rfl

/-- At $z = 0$, Weissler's quadratic criterion holds whenever $1 \le p$. -/
lemma isWeisslerQuadraticBound_zero {p q : ℝ} (hp : 1 ≤ p) :
    IsWeisslerQuadraticBound p q 0 := fun w ↦ by
  simp only [mul_zero, Complex.zero_re, norm_zero, zero_pow two_ne_zero, add_zero]
  rw [complex_norm_sq_eq w]; nlinarith [sq_nonneg w.re, sq_nonneg w.im]

/-- On the purely imaginary axis $z = it$, Weissler's quadratic criterion is equivalent to
$t^2 \le p - 1$ and $(q - 1) t^2 \le 1$. -/
lemma isWeisslerQuadraticBound_I_mul_sq_iff (p q t : ℝ) :
    IsWeisslerQuadraticBound p q (Complex.I * (t : ℂ)) ↔
      t ^ 2 ≤ p - 1 ∧ (q - 1) * t ^ 2 ≤ 1 := by
  have hnorm : ∀ w : ℂ,
      ‖w * (Complex.I * (t : ℂ))‖ ^ 2 = (w.re ^ 2 + w.im ^ 2) * t ^ 2 := fun w ↦ by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, complex_norm_sq_eq w]
  rw [isWeisslerQuadraticBound_iff]; constructor
  · intro h; have h1 := h 1; have hi := h Complex.I
    rw [hnorm 1, show (1 * (Complex.I * (t : ℂ))).re = 0 by simp, complex_norm_sq_eq 1] at h1
    rw [hnorm Complex.I, show (Complex.I * (Complex.I * (t : ℂ))).re = -t by simp,
      complex_norm_sq_eq Complex.I] at hi
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at h1 hi
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ w
    rw [show (w * (Complex.I * (t : ℂ))).re = -(w.im * t) by simp, hnorm w, complex_norm_sq_eq w]
    nlinarith [sq_nonneg w.re, sq_nonneg w.im]

/-- Characterization of `BooleanFunction.IsWeisslerQuadraticBound` on the purely imaginary axis:
for $1 \le p$ and $1 < q$, $z = it$ satisfies Weissler's quadratic criterion iff
$|t| \le \min(\sqrt{p - 1}, 1 / \sqrt{q - 1})$. -/
theorem isWeisslerQuadraticBound_I_mul_iff {p q t : ℝ} (hp : 1 ≤ p) (hq : 1 < q) :
    IsWeisslerQuadraticBound p q (Complex.I * (t : ℂ)) ↔
      |t| ≤ min (Real.sqrt (p - 1)) (1 / Real.sqrt (q - 1)) := by
  have hp_sub : 0 ≤ p - 1 := sub_nonneg.mpr hp; have hq_sub : 0 < q - 1 := sub_pos.mpr hq
  rw [isWeisslerQuadraticBound_I_mul_sq_iff, le_min_iff]; constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1, ?_⟩
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_sub), ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (sq_nonneg t), Real.sqrt_le_one]; nlinarith
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩
    · have h := pow_le_pow_left₀ (abs_nonneg t) h1 2; rwa [sq_abs, Real.sq_sqrt hp_sub] at h
    · have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg _))
        ((le_div_iff₀ (Real.sqrt_pos.mpr hq_sub)).mp h2) 2
      rw [mul_pow, sq_abs, Real.sq_sqrt hq_sub.le, one_pow] at h; linarith

/-- Positive witness for `BooleanFunction.IsWeisslerQuadraticBound` at $z = i / 2$ whenever
$5 / 4 \le p$ and $q \le 5$. -/
lemma isWeisslerQuadraticBound_I_div_two {p q : ℝ} (hp : 5 / 4 ≤ p) (hq : q ≤ 5) :
    IsWeisslerQuadraticBound p q (Complex.I / 2) := by
  rw [show Complex.I / 2 = Complex.I * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    isWeisslerQuadraticBound_I_mul_sq_iff]; constructor <;> linarith

/-- Negative witness for `BooleanFunction.IsWeisslerQuadraticBound` at $z = 1$: if $p < q$, then
$z = 1$ fails Weissler's quadratic criterion. -/
lemma not_isWeisslerQuadraticBound_one_of_lt {p q : ℝ} (hpq : p < q) :
    ¬ IsWeisslerQuadraticBound p q 1 := fun h ↦ by
  have h1 := h 1; simp only [mul_one, Complex.one_re, norm_one, one_pow] at h1; linarith

/-- On the real axis $z = r$, Weissler's quadratic criterion is equivalent to
$(q - 1) r^2 \le p - 1$ and $r^2 \le 1$. -/
lemma isWeisslerQuadraticBound_real_sq_iff (p q r : ℝ) :
    IsWeisslerQuadraticBound p q (r : ℂ) ↔ (q - 1) * r ^ 2 ≤ p - 1 ∧ r ^ 2 ≤ 1 := by
  have hnorm : ∀ w : ℂ, ‖w * (r : ℂ)‖ ^ 2 = (w.re ^ 2 + w.im ^ 2) * r ^ 2 := fun w ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, complex_norm_sq_eq w]
  rw [isWeisslerQuadraticBound_iff]; constructor
  · intro h
    have h1 := h 1; have hi := h Complex.I
    rw [hnorm 1, show (1 * (r : ℂ)).re = r by simp, complex_norm_sq_eq 1] at h1
    rw [hnorm Complex.I, show (Complex.I * (r : ℂ)).re = 0 by simp,
      complex_norm_sq_eq Complex.I] at hi
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at h1 hi
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ w
    rw [show (w * (r : ℂ)).re = w.re * r by simp, hnorm w, complex_norm_sq_eq w]
    nlinarith [sq_nonneg w.re, sq_nonneg w.im]

/-- Characterization of `BooleanFunction.IsWeisslerQuadraticBound` on the real axis: for
$1 < p \le q$, $z = r \in \mathbb{R}$ satisfies Weissler's quadratic criterion iff
$|r| \le \sqrt{(p - 1) / (q - 1)}$. -/
theorem isWeisslerQuadraticBound_real_iff {p q r : ℝ} (hp1 : 1 < p) (hpq : p ≤ q) :
    IsWeisslerQuadraticBound p q (r : ℂ) ↔ |r| ≤ Real.sqrt ((p - 1) / (q - 1)) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1; have hq_sub : 0 < q - 1 := by linarith
  rw [isWeisslerQuadraticBound_real_sq_iff]; constructor
  · rintro ⟨h1, _⟩
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_div_iff₀' hq_sub).mpr h1)
  · intro h
    have hsq : r ^ 2 ≤ (p - 1) / (q - 1) := by
      have hp2 := pow_le_pow_left₀ (abs_nonneg r) h 2
      rwa [sq_abs, Real.sq_sqrt (div_nonneg hp_sub.le hq_sub.le)] at hp2
    exact ⟨(le_div_iff₀' hq_sub).mp hsq, hsq.trans ((div_le_one hq_sub).mpr (by linarith))⟩

/-- If $1 \le q$ and $z$ satisfies Weissler's quadratic criterion for $(p, q)$, then $1 \le p$. -/
theorem one_le_of_isWeisslerQuadraticBound {p q : ℝ} {z : ℂ} (hq : 1 ≤ q)
    (hz : IsWeisslerQuadraticBound p q z) : 1 ≤ p := by
  have h1 := hz 1; simp only [one_mul, Complex.one_re, norm_one, one_pow, mul_one] at h1
  rw [complex_norm_sq_eq z] at h1; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- **Sharp modulus ceiling under Weissler's quadratic criterion**: for $p \le 2 \le q$,
`BooleanFunction.IsWeisslerQuadraticBound p q z` implies
$\|z\| \le \min(\sqrt{p - 1}, 1 / \sqrt{q - 1})$. -/
theorem norm_le_min_of_isWeisslerQuadraticBound {p q : ℝ} {z : ℂ} (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hz : IsWeisslerQuadraticBound p q z) :
    ‖z‖ ≤ min (Real.sqrt (p - 1)) (1 / Real.sqrt (q - 1)) := by
  have hq_sub : 0 < q - 1 := by linarith
  refine le_min ?_ ?_
  · have h1 := hz 1; simp only [one_mul, Complex.one_re, norm_one, one_pow, mul_one] at h1
    rw [complex_norm_sq_eq z] at h1; rw [← Real.sqrt_sq (norm_nonneg z)]
    exact Real.sqrt_le_sqrt (by rw [complex_norm_sq_eq z]; nlinarith [sq_nonneg z.re])
  · by_cases hz0 : z = 0
    · subst hz0; rw [norm_zero]; positivity
    · have hs := hz (starRingEnd ℂ z)
      have hprod : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [show (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 by rw [hprod, Complex.ofReal_re],
        show ‖starRingEnd ℂ z * z‖ ^ 2 = (‖z‖ ^ 2) ^ 2 by
          rw [hprod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)],
        Complex.conj_re, Complex.norm_conj] at hs
      have hnz : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
      have hq2 : (q - 1) * ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg z.re]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hq_sub), ← Real.sqrt_sq (norm_nonneg z),
        ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_le_one]; linarith

/-- **Weissler's Complex Hypercontractivity Conjecture**: for $\|z\| \le 1$, $T_z$ is a contraction
$L^p \to L^q$ on $(\mathrm{Fin}\, n \to \mathrm{Bool}) \to \mathbb{C}$ for all $n \in \mathbb{N}$
iff `BooleanFunction.IsWeisslerQuadraticBound p q z`. -/
def WeisslerConjecture (p q : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 →
    ((∀ (n : ℕ) (f : Ω[Fin n] → ℂ), cubeLpNormC q (complexNoiseOp z f) ≤ cubeLpNormC p f) ↔
      IsWeisslerQuadraticBound p q z)

lemma weisslerConjecture_def (p q : ℝ) :
    WeisslerConjecture p q = (∀ z : ℂ, ‖z‖ ≤ 1 →
      ((∀ (n : ℕ) (f : Ω[Fin n] → ℂ), cubeLpNormC q (complexNoiseOp z f) ≤ cubeLpNormC p f) ↔
        IsWeisslerQuadraticBound p q z)) := rfl

@[simp, grind =] lemma weisslerConjecture_iff {p q : ℝ} :
    WeisslerConjecture p q ↔ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ((∀ (n : ℕ) (f : Ω[Fin n] → ℂ), cubeLpNormC q (complexNoiseOp z f) ≤ cubeLpNormC p f) ↔
        IsWeisslerQuadraticBound p q z) := Iff.rfl

/-- Positive witness for `BooleanFunction.WeisslerConjecture` at $(p, q) = (2, 2)$ via Parseval. -/
theorem weisslerConjecture_two_two : WeisslerConjecture 2 2 := fun z hz ↦ by
  refine ⟨fun _ w ↦ ?_, fun _ n f ↦ ?_⟩
  · simp only [sub_self, zero_mul, zero_add, norm_mul, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg z])
  · have hsq : cubeLpNormC 2 (complexNoiseOp z f) ^ 2 ≤ cubeLpNormC 2 f ^ 2 := by
      rw [parseval_C, parseval_C]; refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [fourierCoeffC_complexNoiseOp, norm_mul, norm_pow, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (pow_nonneg (norm_nonneg z) _) (pow_le_one₀ (norm_nonneg z) hz))
    nlinarith [cubeLpNormC_nonneg 2 (complexNoiseOp z f), cubeLpNormC_nonneg 2 f]

/-- Negative witness showing `BooleanFunction.WeisslerConjecture 1 0` fails at $z = 0$. -/
theorem not_weisslerConjecture_one_zero : ¬ WeisslerConjecture 1 0 := fun h ↦ by
  have hc := (h 0 (by simp)).mpr (isWeisslerQuadraticBound_zero le_rfl) 0 (0 : Ω[Fin 0] → ℂ)
  rw [complexNoiseOp_zero, cubeLpNormC_zero zero_lt_one, cubeLpNormC_def] at hc; norm_num at hc

/-- **Second-order complex two-point asymptotic**: for $s > 0$ and $w \in \mathbb{C}$,
$\bigl(\Psi_s^{\mathbb{C}}(1 + \varepsilon w, 1 - \varepsilon w) - 1\bigr) / \varepsilon^2 \to
((s - 2)(\mathrm{Re}\, w)^2 + \|w\|^2) / 2$ as $\varepsilon \to 0$. -/
theorem tendsto_twoPoint_complex_sub_one_div_sq {s : ℝ} (hs : 0 < s) (w : ℂ) :
    Tendsto (fun ε : ℝ ↦
      (((‖1 + (ε : ℂ) * w‖ ^ s + ‖1 - (ε : ℂ) * w‖ ^ s) / 2) ^ (1 / s) - 1) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (((s - 2) * w.re ^ 2 + ‖w‖ ^ 2) / 2)) := by
  set x : ℝ := w.re; set r2 : ℝ := ‖w‖ ^ 2; set α : ℝ := s / 2
  let u : ℝ → ℝ → ℝ := fun c ε ↦ 1 + 2 * c * x * ε + r2 * ε ^ 2
  let u' : ℝ → ℝ → ℝ := fun c ε ↦ 2 * c * x + 2 * r2 * ε
  let F : ℝ → ℝ := fun ε ↦ (u 1 ε ^ α + u (-1) ε ^ α) / 2 - 1
  let F' : ℝ → ℝ := fun ε ↦
    (α / 2) * (u' 1 ε * u 1 ε ^ (α - 1) + u' (-1) ε * u (-1) ε ^ (α - 1))
  have hdu : ∀ c ε : ℝ, HasDerivAt (u c) (u' c ε) ε := fun c ε ↦ by
    convert (((hasDerivAt_id' ε).const_mul (2 * c * x)).const_add 1).fun_add
      ((hasDerivAt_pow 2 ε).const_mul r2) using 1; dsimp [u']; ring
  have hu_pos : ∀ c : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < u c ε := fun c ↦
    (hdu c 0).continuousAt.eventually (Ioi_mem_nhds (by simp [u]))
  have hF_deriv : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt F (F' ε) ε := by
    filter_upwards [hu_pos 1, hu_pos (-1)] with ε h1 h2
    convert ((((hdu 1 ε).rpow_const (p := α) (Or.inl h1.ne')).fun_add
      ((hdu (-1) ε).rpow_const (p := α) (Or.inl h2.ne'))).div_const 2).sub_const 1 using 1
    dsimp [F']; ring
  have hF'_deriv0 : HasDerivAt F' (s * ((s - 2) * x ^ 2 + r2)) 0 := by
    have ht : ∀ c : ℝ, HasDerivAt (fun ε ↦ u' c ε * u c ε ^ (α - 1))
        (2 * r2 + (α - 1) * (2 * c * x) ^ 2) 0 := fun c ↦ by
      have hu0 : u c 0 = 1 := by simp [u]
      have hd' : HasDerivAt (u' c) (2 * r2) 0 := by
        simpa [u'] using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * r2)).const_add (2 * c * x)
      convert hd'.mul ((hdu c 0).rpow_const (p := α - 1) (Or.inl (by simp [hu0]))) using 1
      simp [hu0, u']; ring
    convert ((ht 1).fun_add (ht (-1))).const_mul (α / 2) using 1; dsimp [α]; ring
  have hF0_nhds : Tendsto F (𝓝 0) (𝓝 0) := by
    have hF0 : F 0 = 0 := by simp [F, u]
    simpa [hF0] using hF_deriv.self_of_nhds.continuousAt.tendsto
  have h_lhop : Tendsto (fun ε : ℝ ↦ F ε / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (s * ((s - 2) * x ^ 2 + r2) / 2)) := by
    have h0 : F' 0 = 0 := by dsimp [F', u, u']; norm_num
    have h_ne : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ∈ ({0}ᶜ : Set ℝ) := self_mem_nhdsWithin
    have hg0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto
    exact HasDerivAt.lhopital_zero_nhdsNE (eventually_nhdsWithin_of_eventually_nhds hF_deriv)
      (Eventually.of_forall fun ε ↦ by simpa using hasDerivAt_pow 2 ε)
      (h_ne.mono fun ε hε ↦ mul_ne_zero two_ne_zero hε)
      (tendsto_nhdsWithin_of_tendsto_nhds hF0_nhds) hg0
      ((hF'_deriv0.tendsto_slope_zero.div_const 2).congr fun ε ↦ by
        simp only [smul_eq_mul, zero_add, h0, sub_zero]; ring)
  let H : ℝ → ℝ := fun y ↦ (1 + y) ^ (1 / s)
  have hH0 : HasDerivAt H (1 / s) 0 := by
    simpa [H] using ((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := 1 / s)
      (Or.inl (by norm_num))
  have hprod := ((show Tendsto (dslope H 0) (𝓝 0) (𝓝 (1 / s)) by
      simpa [dslope_same, hH0.deriv] using
        (continuousAt_dslope_same.mpr hH0.differentiableAt).tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds hF0_nhds)).mul h_lhop
  rw [show (1 / s) * (s * ((s - 2) * x ^ 2 + r2) / 2) = ((s - 2) * x ^ 2 + r2) / 2 by
    field_simp [hs.ne']] at hprod
  refine hprod.congr' (Eventually.of_forall fun ε ↦ ?_); dsimp only [Function.comp_apply]
  have hstep := sub_smul_dslope H 0 (F ε)
  rw [sub_zero, smul_eq_mul, show H 0 = 1 by simp [H]] at hstep
  have hpow : ∀ z : ℂ, ‖z‖ ^ s = (‖z‖ ^ 2) ^ α := fun z ↦ by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg z), mul_div_cancel₀ s two_ne_zero]
  have hnorm : ((‖1 + (ε : ℂ) * w‖ ^ s + ‖1 - (ε : ℂ) * w‖ ^ s) / 2) ^ (1 / s) = H (F ε) := by
    rw [hpow, hpow, show ‖1 + (ε : ℂ) * w‖ ^ 2 = u 1 ε by
        rw [complex_norm_sq_eq]; simp [u, x, r2, complex_norm_sq_eq w]; ring,
      show ‖1 - (ε : ℂ) * w‖ ^ 2 = u (-1) ε by
        rw [complex_norm_sq_eq]; simp [u, x, r2, complex_norm_sq_eq w]; ring]
    dsimp [H, F]; congr 1; ring
  rw [hnorm, ← hstep]; ring

/-- Necessary modulus condition on a nonempty hypercube: if $T_z$ is an $L^p \to L^q$ contraction
with $p, q > 0$, then $\|z\| \le 1$. -/
theorem norm_le_one_of_forall_cubeLpNormC_complexNoiseOp_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q : ℝ} {z : ℂ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ f : Ω[ι] → ℂ, cubeLpNormC q (complexNoiseOp z f) ≤ cubeLpNormC p f) :
    ‖z‖ ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let f : Ω[ι] → ℂ := fun x ↦ (walshChar {i₀} x : ℂ)
  have hf_norm : ∀ s : ℝ, 0 < s → cubeLpNormC s f = 1 := fun s _ ↦ by
    rw [cubeLpNormC_def, show (fun x : Ω[ι] ↦ ‖f x‖ ^ s) = fun _ ↦ (1 : ℝ) from funext fun x ↦ by
      simp [f, Complex.norm_real, Real.norm_eq_abs], cubeExpect_const, Real.one_rpow]
  have hop : complexNoiseOp z f = fun x ↦ z * f x := by
    simpa only [Finset.card_singleton, pow_one] using complexNoiseOp_walshChar z ({i₀} : Finset ι)
  have htest := h f
  rwa [hop, cubeLpNormC_smul hq, hf_norm q hq, hf_norm p hp, mul_one] at htest

/-- **Necessity of Weissler's criterion**: on a nonempty hypercube with $p, q > 0$, if
$\|T_z f\|_q \le \|f\|_p$ for all $f$, then `BooleanFunction.IsWeisslerQuadraticBound p q z`. -/
theorem isWeisslerQuadraticBound_of_forall_cubeLpNormC_complexNoiseOp_le {ι : Type*} [Fintype ι]
    [Nonempty ι] {p q : ℝ} {z : ℂ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ f : Ω[ι] → ℂ, cubeLpNormC q (complexNoiseOp z f) ≤ cubeLpNormC p f) :
    IsWeisslerQuadraticBound p q z := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; intro w
  have hle : ((q - 2) * (w * z).re ^ 2 + ‖w * z‖ ^ 2) / 2 ≤ ((p - 2) * w.re ^ 2 + ‖w‖ ^ 2) / 2 := by
    refine le_of_tendsto_of_tendsto (tendsto_twoPoint_complex_sub_one_div_sq hq (w * z))
      (tendsto_twoPoint_complex_sub_one_div_sq hp w) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (_ : ε ≠ 0)
    have htest := h (fun x ↦ 1 + ((ε : ℂ) * w) * (walshChar {i₀} x : ℂ))
    rw [show complexNoiseOp z (fun x ↦ 1 + ((ε : ℂ) * w) * (walshChar {i₀} x : ℂ)) =
        fun x ↦ 1 + ((ε : ℂ) * (w * z)) * (walshChar {i₀} x : ℂ) by
          rw [complexNoiseOp_add, complexNoiseOp_const, complexNoiseOp_smul,
            complexNoiseOp_walshChar]; ext x; simp only [Finset.card_singleton, pow_one]; ring,
      cubeLpNormC_affine_singleton, cubeLpNormC_affine_singleton] at htest
    exact div_le_div_of_nonneg_right (sub_le_sub_right htest 1) (sq_nonneg ε)
  linarith

/-- Sharp real-parameter hypercontractivity ($1 < p \le q$): $\|T_r f\|_q \le \|f\|_p$ for all $f$
iff $|r| \le \sqrt{(p - 1) / (q - 1)}$. -/
theorem forall_cubeLpNormC_complexNoiseOp_real_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q r : ℝ} (hp1 : 1 < p) (hpq : p ≤ q) :
    (∀ f : Ω[ι] → ℂ, cubeLpNormC q (complexNoiseOp (r : ℂ) f) ≤ cubeLpNormC p f) ↔
      |r| ≤ Real.sqrt ((p - 1) / (q - 1)) :=
  ⟨fun h ↦ (isWeisslerQuadraticBound_real_iff hp1 hpq).mp
      (isWeisslerQuadraticBound_of_forall_cubeLpNormC_complexNoiseOp_le
        (zero_lt_one.trans hp1) ((zero_lt_one.trans hp1).trans_le hpq) h),
    fun hr f ↦ cubeLpNormC_complexNoiseOp_real_le hp1 hpq hr f⟩

/-- Sharp imaginary-parameter hypercontractivity ($1 \le p \le 2 \le q$):
$\|T_{it} f\|_q \le \|f\|_p$ for all $f$ iff $|t| \le \min(\sqrt{p - 1}, 1 / \sqrt{q - 1})$. -/
theorem forall_cubeLpNormC_complexNoiseOp_I_mul_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q t : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq : 2 ≤ q) :
    (∀ f : Ω[ι] → ℂ, cubeLpNormC q (complexNoiseOp (Complex.I * (t : ℂ)) f) ≤ cubeLpNormC p f) ↔
      |t| ≤ min (Real.sqrt (p - 1)) (1 / Real.sqrt (q - 1)) :=
  ⟨fun h ↦ (isWeisslerQuadraticBound_I_mul_iff hp1 (by linarith)).mp
      (isWeisslerQuadraticBound_of_forall_cubeLpNormC_complexNoiseOp_le
        (zero_lt_one.trans_le hp1) (by linarith) h),
    fun ht f ↦ cubeLpNormC_complexNoiseOp_I_mul_le hp1 hp2 hq ht f⟩

end WeisslerCriterion

/-! ### Homogeneous Chaos Hypercontractivity Corollaries -/

section HomogeneousCorollaries

variable {ι : Type*} [Fintype ι]

private lemma cubeLpNormC_complexNoiseOp_of_homogeneous {d : ℕ} {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous d h) {q : ℝ} (hq : 0 < q) (z : ℂ) :
    cubeLpNormC q (complexNoiseOp z h) = ‖z‖ ^ d * cubeLpNormC q h := by
  have heq : complexNoiseOp z h = fun x ↦ z ^ d * h x := by rw [hh.complexNoiseOp_eq z]; rfl
  rw [heq, cubeLpNormC_smul hq, norm_pow]

private lemma sqrt_rpow_nat_eq {c : ℝ} (hc : 0 ≤ c) (d : ℕ) :
    Real.sqrt c ^ d = c ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul hc]
  congr 1; ring

/-- Real hypercontractivity bound for degree-$d$ homogeneous chaoses ($1 < p \le q$):
$\|h\|_q \le \bigl((q - 1) / (p - 1)\bigr)^{d / 2}\,\|h\|_p$. -/
theorem IsWalshHomogeneous.cubeLpNormC_le {d : ℕ} {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous d h) {p q : ℝ} (hp1 : 1 < p) (hpq : p ≤ q) :
    cubeLpNormC q h ≤ ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) * cubeLpNormC p h := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1; have hq_sub : 0 < q - 1 := by linarith
  set r : ℝ := Real.sqrt ((p - 1) / (q - 1))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hp_sub hq_sub)
  have hbb := cubeLpNormC_complexNoiseOp_real_le hp1 hpq (r := r) (by rw [abs_of_pos hr_pos]) h
  rw [cubeLpNormC_complexNoiseOp_of_homogeneous hh ((zero_lt_one.trans hp1).trans_le hpq),
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
    sqrt_rpow_nat_eq (div_nonneg hp_sub.le hq_sub.le) d] at hbb
  have hinv : ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) * ((p - 1) / (q - 1)) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (q - 1) / (p - 1) * ((p - 1) / (q - 1)) = 1 by field_simp [hp_sub.ne', hq_sub.ne'],
      Real.one_rpow]
  have hmul := mul_le_mul_of_nonneg_left hbb
    (Real.rpow_nonneg (div_nonneg hq_sub.le hp_sub.le) ((d : ℝ) / 2))
  rwa [← mul_assoc, hinv, one_mul] at hmul

/-- Dual-exponent complex hypercontractivity bound for degree-$d$ homogeneous chaoses
($1 < p \le 2$): $\|h\|_{p / (p - 1)} \le (p - 1)^{-d / 2}\,\|h\|_p$. -/
theorem IsWalshHomogeneous.cubeLpNormC_beckner_dual_le {d : ℕ} {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous d h) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    cubeLpNormC (p / (p - 1)) h ≤ (1 / (p - 1) ^ ((d : ℝ) / 2)) * cubeLpNormC p h := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hbb := cubeLpNormC_complexNoiseOp_beckner_dual_le hp1 hp2 h
  rw [cubeLpNormC_complexNoiseOp_of_homogeneous hh (div_pos (zero_lt_one.trans hp1) hp_sub),
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), sqrt_rpow_nat_eq hp_sub.le d] at hbb
  rw [one_div, ← div_eq_inv_mul]; exact (le_div_iff₀' (Real.rpow_pos_of_pos hp_sub _)).mpr hbb

/-- Imaginary-hypercontractivity chaos bound (min form, including $p = 1$, $1 \le p \le 2 \le q$):
$\min\bigl((p - 1)^{d / 2}, 1 / (q - 1)^{d / 2}\bigr)\,\|h\|_q \le \|h\|_p$. -/
theorem IsWalshHomogeneous.min_mul_cubeLpNormC_le {d : ℕ} {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous d h) {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq : 2 ≤ q) :
    min ((p - 1) ^ ((d : ℝ) / 2)) (1 / (q - 1) ^ ((d : ℝ) / 2)) * cubeLpNormC q h ≤
      cubeLpNormC p h := by
  let t : ℝ := min (Real.sqrt (p - 1)) (1 / Real.sqrt (q - 1))
  have ht_nn : 0 ≤ t := le_min (Real.sqrt_nonneg _) (by positivity)
  have hbb := cubeLpNormC_complexNoiseOp_I_mul_le hp1 hp2 hq (t := t)
    (by rw [abs_of_nonneg ht_nn]) h
  rw [cubeLpNormC_complexNoiseOp_of_homogeneous hh (by linarith), norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nn] at hbb
  have hpm : t ^ d = min (Real.sqrt (p - 1) ^ d) ((1 / Real.sqrt (q - 1)) ^ d) := by
    dsimp [t]; rcases le_total (Real.sqrt (p - 1)) (1 / Real.sqrt (q - 1)) with hle | hle
    · rw [min_eq_left hle, min_eq_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle d)]
    · rw [min_eq_right hle, min_eq_right (pow_le_pow_left₀ (by positivity) hle d)]
  rwa [hpm, one_div_pow, sqrt_rpow_nat_eq (sub_nonneg.mpr hp1) d,
    sqrt_rpow_nat_eq (by linarith) d] at hbb

/-- Complex-hypercontractivity chaos bound ($1 < p \le 2 \le q$):
$\|h\|_q \le \max\bigl((q - 1)^{d / 2}, 1 / (p - 1)^{d / 2}\bigr)\,\|h\|_p$. -/
theorem IsWalshHomogeneous.cubeLpNormC_le_max {d : ℕ} {h : Ω[ι] → ℂ}
    (hh : IsWalshHomogeneous d h) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) :
    cubeLpNormC q h ≤
      max ((q - 1) ^ ((d : ℝ) / 2)) (1 / (p - 1) ^ ((d : ℝ) / 2)) * cubeLpNormC p h := by
  have ha : 0 < (p - 1) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (sub_pos.mpr hp1) _
  have hb : 0 < (q - 1) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hinv : max ((q - 1) ^ ((d : ℝ) / 2)) (1 / (p - 1) ^ ((d : ℝ) / 2)) *
      min ((p - 1) ^ ((d : ℝ) / 2)) (1 / (q - 1) ^ ((d : ℝ) / 2)) = 1 := by
    rcases le_total ((p - 1) ^ ((d : ℝ) / 2)) (1 / (q - 1) ^ ((d : ℝ) / 2)) with hle | hle
    · rw [min_eq_left hle,
        max_eq_right ((le_div_iff₀ ha).mpr (by linarith [(le_div_iff₀ hb).mp hle])),
        one_div_mul_cancel ha.ne']
    · rw [min_eq_right hle,
        max_eq_left ((div_le_iff₀ ha).mpr (by linarith [(div_le_iff₀ hb).mp hle])),
        mul_one_div_cancel hb.ne']
  have hmul := mul_le_mul_of_nonneg_left (hh.min_mul_cubeLpNormC_le hp1.le hp2 hq)
    (hb.le.trans (le_max_left _ (1 / (p - 1) ^ ((d : ℝ) / 2))))
  rwa [← mul_assoc, hinv, one_mul] at hmul

/-- Strict improvement of complex over real constants for $1 < p < 2 < q$ and $d \ge 1$:
$\max\bigl((q - 1)^{d / 2}, 1 / (p - 1)^{d / 2}\bigr) < \bigl((q - 1) / (p - 1)\bigr)^{d / 2}$. -/
theorem max_rpow_lt_div_rpow {p q : ℝ} {d : ℕ} (hp1 : 1 < p) (hp2 : p < 2) (hq : 2 < q)
    (hd : 1 ≤ d) :
    max ((q - 1) ^ ((d : ℝ) / 2)) (1 / (p - 1) ^ ((d : ℝ) / 2)) <
      ((q - 1) / (p - 1)) ^ ((d : ℝ) / 2) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1; have hq_sub : 0 < q - 1 := by linarith
  have hd_pos : 0 < (d : ℝ) / 2 := by positivity
  have hp_lt1 : (p - 1) ^ ((d : ℝ) / 2) < 1 := Real.rpow_lt_one hp_sub.le (by linarith) hd_pos
  have hq_gt1 : 1 < (q - 1) ^ ((d : ℝ) / 2) := Real.one_lt_rpow (by linarith) hd_pos
  have hp_pos : 0 < (p - 1) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hp_sub _
  rw [Real.div_rpow hq_sub.le hp_sub.le]
  exact max_lt ((lt_div_iff₀ hp_pos).mpr (by nlinarith)) (div_lt_div_of_pos_right hq_gt1 hp_pos)

end HomogeneousCorollaries

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive and negative witnesses for `BooleanFunction.IsWeisslerQuadraticBound`. -/
lemma exists_isWeisslerQuadraticBound_witness :
    (∃ z : ℂ, z ≠ 0 ∧ IsWeisslerQuadraticBound (3 / 2) 3 z) ∧
      (∃ z : ℂ, ¬ IsWeisslerQuadraticBound (3 / 2) 3 z) :=
  ⟨⟨Complex.I / 2, by simp [Complex.I_ne_zero],
      isWeisslerQuadraticBound_I_div_two (by norm_num) (by norm_num)⟩,
    ⟨1, not_isWeisslerQuadraticBound_one_of_lt (by norm_num)⟩⟩

end Witnesses

end BooleanFunction
