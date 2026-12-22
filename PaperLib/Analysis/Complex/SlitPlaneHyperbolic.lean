module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Principal Square Root on the Slit Plane and Hyperbolic Right-Half-Plane Bounds

This module establishes elementary algebraic, conjugation, and real-part identities (such as
`re_cpow_half_eq_sqrt`) for the principal complex square root `z ^ (1 / 2 : ℂ)` on `ℂ` and the
slit plane `Complex.slitPlane = ℂ \ (-∞, 0]`, together with nonvanishing, ratio, and uniform norm
bounds for hyperbolic functions (`Complex.sinh`, `Complex.cosh`, `Complex.tanh`, and
`Complex.coth`) in shifted right half-planes `{z | δ ≤ z.re}` for `δ > 0` and `{z | 1 ≤ z.re}`.

## References

* Deeksha Tomer, Bankim Chandra Mandal, *Dirichlet-Neumann and Neumann-Neumann Waveform
  Relaxation Methods for PDEs with Time Delay*, arXiv:2408.11171 (2024) (source licensed under
  CC BY 4.0).
-/

namespace Complex

public section

/-- Squaring the principal complex square root recovers the base point on all of `ℂ`. -/
theorem cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← cpow_mul_nat]
  norm_num

/-- The Euclidean norm of the principal complex square root is the real square root of `‖z‖`. -/
theorem norm_cpow_half (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  have hsq : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
    rw [← norm_pow, cpow_half_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- On the slit plane, the square of the real part of `z ^ (1 / 2 : ℂ)` equals
`(‖z‖ + z.re) / 2`. -/
theorem sq_re_cpow_half {z : ℂ} (_hz : z ∈ Complex.slitPlane) :
    (z ^ (1 / 2 : ℂ)).re ^ 2 = (‖z‖ + z.re) / 2 := by
  set w := z ^ (1 / 2 : ℂ)
  have hw2 : w ^ 2 = z := cpow_half_sq z
  have hre : z.re = w.re ^ 2 - w.im ^ 2 := by
    rw [← hw2, sq, mul_re]
    ring
  have hnorm : ‖z‖ = w.re ^ 2 + w.im ^ 2 := by
    rw [← hw2, norm_pow, ← normSq_eq_norm_sq, normSq_apply]
    ring
  linarith

/-- The principal complex square root has strictly positive real part on `Complex.slitPlane`. -/
theorem re_cpow_half_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  rw [cpow_def_of_ne_zero hz0, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (log z * (1 / 2 : ℂ)).im = arg z / 2 := by
    simp [mul_im, log_im]
    ring
  rw [him]
  have harg_gt : -Real.pi < arg z := neg_pi_lt_arg z
  have harg_lt : arg z < Real.pi := by
    rw [arg_lt_pi_iff]
    rw [slitPlane_eq_union] at hz
    rcases hz with hre | him'
    · exact Or.inl (le_of_lt hre)
    · exact Or.inr him'
  constructor <;> linarith

/-- Explicit formula `(z ^ (1 / 2 : ℂ)).re = Real.sqrt ((‖z‖ + z.re) / 2)` on the slit plane. -/
theorem re_cpow_half_eq_sqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (z ^ (1 / 2 : ℂ)).re = Real.sqrt ((‖z‖ + z.re) / 2) := by
  rw [← sq_re_cpow_half hz, Real.sqrt_sq (le_of_lt (re_cpow_half_pos hz))]

/-- Complex conjugation commutes with the principal square root on `Complex.slitPlane`. -/
theorem star_cpow_half {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    star (z ^ (1 / 2 : ℂ)) = (star z) ^ (1 / 2 : ℂ) := by
  have harg_lt : arg z < Real.pi := by
    rw [arg_lt_pi_iff]
    rw [slitPlane_eq_union] at hz
    rcases hz with hre | him'
    · exact Or.inl (le_of_lt hre)
    · exact Or.inr him'
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
  have hconj : z ^ (1 / 2 : ℂ) = star (star z ^ (1 / 2 : ℂ)) := by
    have h0 := cpow_conj z (1 / 2 : ℂ) (ne_of_lt harg_lt)
    rw [hhalf] at h0
    exact h0
  calc
    star (z ^ (1 / 2 : ℂ)) = star (star (star z ^ (1 / 2 : ℂ))) := congrArg star hconj
    _ = (star z) ^ (1 / 2 : ℂ) := star_star _

private lemma exp_neg_two_lt_third : Real.exp (-2 : ℝ) < 1 / 3 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (3 : ℝ) < Real.exp 2 := by
    have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    linarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
  linarith

private lemma two_div_one_sub_exp_neg_two_le_three :
    2 / (1 - Real.exp (-2 * 1)) ≤ (3 : ℝ) := by
  have hlt : Real.exp (-2 : ℝ) < 1 / 3 := exp_neg_two_lt_third
  have heq : (-2 * 1 : ℝ) = -2 := by norm_num
  rw [heq]
  have hpos : 0 < 1 - Real.exp (-2 : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  linarith

private lemma sinh_def_exp (z : ℂ) : Complex.sinh z = (exp z - exp (-z)) / 2 := rfl

private lemma cosh_def_exp (z : ℂ) : Complex.cosh z = (exp z + exp (-z)) / 2 := rfl

private lemma half_one_sub_exp_neg_two_mul_le_of_sub_le {δ : ℝ} {z : ℂ} {n : ℝ}
    (hz : δ ≤ z.re) (hsub : Real.exp z.re - Real.exp (-z.re) ≤ 2 * n) :
    ((1 - Real.exp (-2 * δ)) / 2) * Real.exp z.re ≤ n := by
  have hneg : Real.exp (-z.re) ≤ Real.exp (-2 * δ) * Real.exp z.re := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma half_one_sub_exp_neg_two_mul_le_norm_sinh {δ : ℝ} {z : ℂ} (hz : δ ≤ z.re) :
    ((1 - Real.exp (-2 * δ)) / 2) * Real.exp z.re ≤ ‖Complex.sinh z‖ := by
  have hsub : Real.exp z.re - Real.exp (-z.re) ≤ ‖exp z - exp (-z)‖ := by
    simpa [norm_exp] using norm_sub_norm_le (exp z) (exp (-z))
  rw [sinh_def_exp, norm_div, RCLike.norm_ofNat]
  exact half_one_sub_exp_neg_two_mul_le_of_sub_le hz (by linarith)

private lemma half_one_sub_exp_neg_two_mul_le_norm_cosh {δ : ℝ} {z : ℂ} (hz : δ ≤ z.re) :
    ((1 - Real.exp (-2 * δ)) / 2) * Real.exp z.re ≤ ‖Complex.cosh z‖ := by
  have hsub : Real.exp z.re - Real.exp (-z.re) ≤ ‖exp z + exp (-z)‖ := by
    simpa [norm_exp, sub_neg_eq_add] using norm_sub_norm_le (exp z) (-exp (-z))
  rw [cosh_def_exp, norm_div, RCLike.norm_ofNat]
  exact half_one_sub_exp_neg_two_mul_le_of_sub_le hz (by linarith)

private lemma norm_sinh_le_exp_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.sinh z‖ ≤ Real.exp z.re := by
  rw [sinh_def_exp, norm_div, RCLike.norm_ofNat]
  have htri : ‖exp z - exp (-z)‖ ≤ Real.exp z.re + Real.exp (-z.re) := by
    simpa [norm_exp] using norm_sub_le (exp z) (exp (-z))
  have hle : Real.exp (-z.re) ≤ Real.exp z.re := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma norm_cosh_le_exp_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.cosh z‖ ≤ Real.exp z.re := by
  rw [cosh_def_exp, norm_div, RCLike.norm_ofNat]
  have htri : ‖exp z + exp (-z)‖ ≤ Real.exp z.re + Real.exp (-z.re) := by
    simpa [norm_exp] using norm_add_le (exp z) (exp (-z))
  have hle : Real.exp (-z.re) ≤ Real.exp z.re := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma ne_zero_of_half_one_sub_exp_le_norm {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hle : ((1 - Real.exp (-2 * r)) / 2) * Real.exp r ≤ ‖w‖) : w ≠ 0 := by
  intro h0
  have hexp : Real.exp (-2 * r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc_pos : 0 < ((1 - Real.exp (-2 * r)) / 2) * Real.exp r :=
    mul_pos (by linarith) (Real.exp_pos r)
  rw [h0, norm_zero] at hle
  linarith

/-- `Complex.sinh z` does not vanish on the open right half-plane `0 < z.re`. -/
theorem sinh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.sinh z ≠ 0 :=
  ne_zero_of_half_one_sub_exp_le_norm hz (half_one_sub_exp_neg_two_mul_le_norm_sinh le_rfl)

/-- `Complex.cosh z` does not vanish on the open right half-plane `0 < z.re`. -/
theorem cosh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.cosh z ≠ 0 :=
  ne_zero_of_half_one_sub_exp_le_norm hz (half_one_sub_exp_neg_two_mul_le_norm_cosh le_rfl)

/-- `Complex.sinh z` does not vanish on the shifted right half-plane `1 ≤ z.re`. -/
theorem sinh_ne_zero_of_re_ge {z : ℂ} (hz : 1 ≤ z.re) : Complex.sinh z ≠ 0 :=
  sinh_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one hz)

/-- `Complex.cosh z` does not vanish on the shifted right half-plane `1 ≤ z.re`. -/
theorem cosh_ne_zero_of_re_ge {z : ℂ} (hz : 1 ≤ z.re) : Complex.cosh z ≠ 0 :=
  cosh_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one hz)

private lemma norm_div_le_of_re_ge {f g : ℂ → ℂ} {δ x L : ℝ} {ω : ℂ}
    (hδ : 0 < δ) (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : δ ≤ ω.re * L)
    (hf : ∀ w : ℂ, 0 ≤ w.re → ‖f w‖ ≤ Real.exp w.re)
    (hg : ∀ z : ℂ, δ ≤ z.re → ((1 - Real.exp (-2 * δ)) / 2) * Real.exp z.re ≤ ‖g z‖) :
    ‖f (ω * x) / g (ω * L)‖ ≤
      (2 / (1 - Real.exp (-2 * δ))) * Real.exp (-(ω.re * (L - x))) := by
  have hL_pos : 0 < L := by
    by_contra hL
    push Not at hL
    have hL_eq : L = 0 := by linarith
    rw [hL_eq, mul_zero] at hωL
    linarith
  have hω_pos : 0 < ω.re := by
    by_contra hω
    push Not at hω
    have : ω.re * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hω (le_of_lt hL_pos)
    linarith
  have hnum_re : (ω * (x : ℂ)).re = ω.re * x := by simp [mul_re]
  have hden_re : (ω * (L : ℂ)).re = ω.re * L := by simp [mul_re]
  have hnum : ‖f (ω * x)‖ ≤ Real.exp (ω.re * x) := by
    rw [← hnum_re]
    exact hf (ω * x) (hnum_re ▸ mul_nonneg hω_pos.le hx0)
  have hden : ((1 - Real.exp (-2 * δ)) / 2) * Real.exp (ω.re * L) ≤ ‖g (ω * L)‖ := by
    rw [← hden_re]
    exact hg (ω * L) (hden_re ▸ hωL)
  have hc_pos : 0 < (1 - Real.exp (-2 * δ)) / 2 := by
    have hexp : Real.exp (-2 * δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hc_ne : 1 - Real.exp (-2 * δ) ≠ 0 := by linarith
  have hexp_ne : Real.exp (ω.re * L) ≠ 0 := (Real.exp_pos _).ne'
  rw [norm_div]
  calc
    ‖f (ω * x)‖ / ‖g (ω * L)‖
        ≤ Real.exp (ω.re * x) / (((1 - Real.exp (-2 * δ)) / 2) * Real.exp (ω.re * L)) :=
      div_le_div₀ (Real.exp_nonneg _) hnum (mul_pos hc_pos (Real.exp_pos _)) hden
    _ = (2 / (1 - Real.exp (-2 * δ))) * (Real.exp (ω.re * x) * (Real.exp (ω.re * L))⁻¹) := by
      field_simp
    _ = (2 / (1 - Real.exp (-2 * δ))) * Real.exp (-(ω.re * (L - x))) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 2
      ring

/-- Exponential decay bound for `‖sinh (ω * x) / sinh (ω * L)‖` when `0 ≤ x ≤ L` and
`0 < δ ≤ ω.re * L`. -/
theorem norm_sinh_div_sinh_le_of_re_ge {δ x L : ℝ} {ω : ℂ}
    (hδ : 0 < δ) (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : δ ≤ ω.re * L) :
    ‖Complex.sinh (ω * x) / Complex.sinh (ω * L)‖ ≤
      (2 / (1 - Real.exp (-2 * δ))) * Real.exp (-(ω.re * (L - x))) :=
  norm_div_le_of_re_ge hδ hx0 hxL hωL (fun _ ↦ norm_sinh_le_exp_of_re_nonneg)
    (fun _ ↦ half_one_sub_exp_neg_two_mul_le_norm_sinh)

/-- Exponential decay bound for `‖cosh (ω * x) / sinh (ω * L)‖` when `0 ≤ x ≤ L` and
`0 < δ ≤ ω.re * L`. -/
theorem norm_cosh_div_sinh_le_of_re_ge {δ x L : ℝ} {ω : ℂ}
    (hδ : 0 < δ) (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : δ ≤ ω.re * L) :
    ‖Complex.cosh (ω * x) / Complex.sinh (ω * L)‖ ≤
      (2 / (1 - Real.exp (-2 * δ))) * Real.exp (-(ω.re * (L - x))) :=
  norm_div_le_of_re_ge hδ hx0 hxL hωL (fun _ ↦ norm_cosh_le_exp_of_re_nonneg)
    (fun _ ↦ half_one_sub_exp_neg_two_mul_le_norm_sinh)

/-- Exponential decay bound for `‖sinh (ω * x) / cosh (ω * L)‖` when `0 ≤ x ≤ L` and
`0 < δ ≤ ω.re * L`. -/
theorem norm_sinh_div_cosh_le_of_re_ge {δ x L : ℝ} {ω : ℂ}
    (hδ : 0 < δ) (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : δ ≤ ω.re * L) :
    ‖Complex.sinh (ω * x) / Complex.cosh (ω * L)‖ ≤
      (2 / (1 - Real.exp (-2 * δ))) * Real.exp (-(ω.re * (L - x))) :=
  norm_div_le_of_re_ge hδ hx0 hxL hωL (fun _ ↦ norm_sinh_le_exp_of_re_nonneg)
    (fun _ ↦ half_one_sub_exp_neg_two_mul_le_norm_cosh)

/-- Exponential decay bound for `‖cosh (ω * x) / cosh (ω * L)‖` when `0 ≤ x ≤ L` and
`0 < δ ≤ ω.re * L`. -/
theorem norm_cosh_div_cosh_le_of_re_ge {δ x L : ℝ} {ω : ℂ}
    (hδ : 0 < δ) (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : δ ≤ ω.re * L) :
    ‖Complex.cosh (ω * x) / Complex.cosh (ω * L)‖ ≤
      (2 / (1 - Real.exp (-2 * δ))) * Real.exp (-(ω.re * (L - x))) :=
  norm_div_le_of_re_ge hδ hx0 hxL hωL (fun _ ↦ norm_cosh_le_exp_of_re_nonneg)
    (fun _ ↦ half_one_sub_exp_neg_two_mul_le_norm_cosh)

/-- Exponential decay bound for `‖sinh (ω * x) / sinh (ω * L)‖` when `0 ≤ x ≤ L` and
`1 ≤ ω.re * L`. -/
theorem norm_sinh_div_sinh_le {x L : ℝ} {ω : ℂ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : 1 ≤ ω.re * L) :
    ‖Complex.sinh (ω * x) / Complex.sinh (ω * L)‖ ≤ 3 * Real.exp (-(ω.re * (L - x))) :=
  (norm_sinh_div_sinh_le_of_re_ge zero_lt_one hx0 hxL hωL).trans
    (mul_le_mul_of_nonneg_right two_div_one_sub_exp_neg_two_le_three (Real.exp_pos _).le)

/-- Exponential decay bound for `‖cosh (ω * x) / sinh (ω * L)‖` when `0 ≤ x ≤ L` and
`1 ≤ ω.re * L`. -/
theorem norm_cosh_div_sinh_le {x L : ℝ} {ω : ℂ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : 1 ≤ ω.re * L) :
    ‖Complex.cosh (ω * x) / Complex.sinh (ω * L)‖ ≤ 3 * Real.exp (-(ω.re * (L - x))) :=
  (norm_cosh_div_sinh_le_of_re_ge zero_lt_one hx0 hxL hωL).trans
    (mul_le_mul_of_nonneg_right two_div_one_sub_exp_neg_two_le_three (Real.exp_pos _).le)

/-- Exponential decay bound for `‖sinh (ω * x) / cosh (ω * L)‖` when `0 ≤ x ≤ L` and
`1 ≤ ω.re * L`. -/
theorem norm_sinh_div_cosh_le {x L : ℝ} {ω : ℂ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : 1 ≤ ω.re * L) :
    ‖Complex.sinh (ω * x) / Complex.cosh (ω * L)‖ ≤ 3 * Real.exp (-(ω.re * (L - x))) :=
  (norm_sinh_div_cosh_le_of_re_ge zero_lt_one hx0 hxL hωL).trans
    (mul_le_mul_of_nonneg_right two_div_one_sub_exp_neg_two_le_three (Real.exp_pos _).le)

/-- Exponential decay bound for `‖cosh (ω * x) / cosh (ω * L)‖` when `0 ≤ x ≤ L` and
`1 ≤ ω.re * L`. -/
theorem norm_cosh_div_cosh_le {x L : ℝ} {ω : ℂ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hωL : 1 ≤ ω.re * L) :
    ‖Complex.cosh (ω * x) / Complex.cosh (ω * L)‖ ≤ 3 * Real.exp (-(ω.re * (L - x))) :=
  (norm_cosh_div_cosh_le_of_re_ge zero_lt_one hx0 hxL hωL).trans
    (mul_le_mul_of_nonneg_right two_div_one_sub_exp_neg_two_le_three (Real.exp_pos _).le)

private lemma norm_div_le_two_div_one_sub_exp {num den : ℂ} {δ r : ℝ}
    (hδ : 0 < δ)
    (hnum : ‖num‖ ≤ Real.exp r)
    (hden : ((1 - Real.exp (-2 * δ)) / 2) * Real.exp r ≤ ‖den‖) :
    ‖num / den‖ ≤ 2 / (1 - Real.exp (-2 * δ)) := by
  have hc_pos : 0 < (1 - Real.exp (-2 * δ)) / 2 := by
    have hexp : Real.exp (-2 * δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hc_ne : 1 - Real.exp (-2 * δ) ≠ 0 := by linarith
  have hexp_ne : Real.exp r ≠ 0 := (Real.exp_pos _).ne'
  rw [norm_div]
  calc
    ‖num‖ / ‖den‖ ≤ Real.exp r / (((1 - Real.exp (-2 * δ)) / 2) * Real.exp r) :=
      div_le_div₀ (Real.exp_nonneg _) hnum (mul_pos hc_pos (Real.exp_pos _)) hden
    _ = 2 / (1 - Real.exp (-2 * δ)) := by field_simp

/-- Uniform upper bound `‖Complex.coth z‖ ≤ 2 / (1 - Real.exp (-2 * δ))` on the right half-plane
`0 < δ ≤ z.re`. -/
theorem norm_coth_le_of_re_ge {δ : ℝ} {z : ℂ} (hδ : 0 < δ) (hz : δ ≤ z.re) :
    ‖Complex.coth z‖ ≤ 2 / (1 - Real.exp (-2 * δ)) := by
  rw [coth_eq_cosh_div_sinh]
  exact norm_div_le_two_div_one_sub_exp hδ
    (norm_cosh_le_exp_of_re_nonneg (le_of_lt (lt_of_lt_of_le hδ hz)))
    (half_one_sub_exp_neg_two_mul_le_norm_sinh hz)

/-- Uniform upper bound `‖Complex.tanh z‖ ≤ 2 / (1 - Real.exp (-2 * δ))` on the right half-plane
`0 < δ ≤ z.re`. -/
theorem norm_tanh_le_of_re_ge {δ : ℝ} {z : ℂ} (hδ : 0 < δ) (hz : δ ≤ z.re) :
    ‖Complex.tanh z‖ ≤ 2 / (1 - Real.exp (-2 * δ)) := by
  rw [tanh_eq_sinh_div_cosh]
  exact norm_div_le_two_div_one_sub_exp hδ
    (norm_sinh_le_exp_of_re_nonneg (le_of_lt (lt_of_lt_of_le hδ hz)))
    (half_one_sub_exp_neg_two_mul_le_norm_cosh hz)

/-- Uniform upper bound `‖Complex.coth z‖ ≤ 3` on the shifted right half-plane `1 ≤ z.re`. -/
theorem norm_coth_le {z : ℂ} (hz : 1 ≤ z.re) : ‖Complex.coth z‖ ≤ 3 :=
  (norm_coth_le_of_re_ge zero_lt_one hz).trans two_div_one_sub_exp_neg_two_le_three

/-- Uniform upper bound `‖Complex.tanh z‖ ≤ 3` on the shifted right half-plane `1 ≤ z.re`. -/
theorem norm_tanh_le {z : ℂ} (hz : 1 ≤ z.re) : ‖Complex.tanh z‖ ≤ 3 :=
  (norm_tanh_le_of_re_ge zero_lt_one hz).trans two_div_one_sub_exp_neg_two_le_three

end

end Complex
