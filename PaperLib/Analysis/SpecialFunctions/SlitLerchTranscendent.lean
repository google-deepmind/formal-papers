module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Polygamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The Hurwitz–Lerch Transcendent on the Slit Plane

Constructs the Hurwitz–Lerch transcendent $\Phi(z, s, v)$ on $\mathbb{C} \setminus [1, \infty)$
($v \notin -\mathbb{N}$) and at $z = 1$, proves its power-series and Laplace–Mellin integral
representations, entireness in $s$, unit shift and $q$-fold distribution identities (together with
their $s$-derivatives), and closed-form special values and bridges to `HurwitzZeta.hurwitzZeta`,
`Complex.polygamma`, and log-trigonometric functions.

## Main declarations

* Cut-ray exclusion: `Complex.mem_ofReal_Ici_one_iff`,
  `Complex.not_mem_ofReal_Ici_one_of_norm_lt_one`, `Complex.not_mem_ofReal_Ici_one_of_norm_le_one`,
  `Complex.neg_one_not_mem_ofReal_Ici_one`, `Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt`,
  `Complex.neg_exp_two_I_mul_ofReal_not_mem_of_cos_ne_zero`.
* Core API: `Complex.lerchZeta`, `Complex.lerchZeta_def`, `Complex.lerchZeta_one_of_mem_Ioc`,
  `Complex.lerchZeta_shift`, `Complex.differentiableAt_lerchZeta_snd`,
  `Complex.differentiableAt_lerchZeta_neg_one_snd`, `Complex.lerchZetaDeriv`,
  `Complex.lerchZetaDeriv_def`, `Complex.hasDerivAt_lerchZeta_snd`, `Complex.lerchZetaDeriv_shift`,
  `Complex.lerchZeta_eq_integral_of_not_mem_Ici`, `Complex.lerchZeta_eq_integral`,
  `Complex.hasSum_lerchZeta`, `Complex.lerchZeta_eq_tsum`.
* Distribution & special values: `Complex.lerchZeta_mul_dist`, `Complex.lerchZetaDeriv_mul_dist`,
  `Complex.lerchZeta_zero_snd`, `Complex.lerchZeta_neg_one_snd`,
  `Complex.exp_mul_lerchZeta_one_one_half`, `Complex.exp_mul_lerchZeta_one_one_half_eq_log_tan`,
  `Complex.exp_mul_lerchZeta_one_one_half_eq_log_cot`, `Complex.lerchZeta_neg_one_one_one_half`,
  `Complex.lerchZeta_neg_one_one_symm`, `Complex.lerchZeta_neg_one_eq_hurwitzZeta`,
  `Complex.lerchZeta_neg_one_two_eq_polygamma`.

## References

* Robert Reynolds, *A note on a generalized double series*, arXiv:2309.03342 (2023) (source
  licensed under CC BY 4.0).
-/

public section
open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Complex

/-! ### 1. Ray Exclusion Criteria on `ℂ \ [1, ∞)` -/

/-- `z : ℂ` belongs to the real ray `[1, ∞)` if and only if `z.im = 0` and `1 ≤ z.re`. -/
theorem mem_ofReal_Ici_one_iff (z : ℂ) :
    z ∈ Complex.ofReal '' Set.Ici (1 : ℝ) ↔ z.im = 0 ∧ 1 ≤ z.re :=
  ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨ofReal_im x, hx⟩,
    fun ⟨him, hre⟩ ↦ ⟨z.re, hre, Complex.ext rfl (by simpa using him.symm)⟩⟩

/-- Every `z : ℂ` in the closed unit disk `‖z‖ ≤ 1` with `z ≠ 1` avoids the ray `[1, ∞)`. -/
theorem not_mem_ofReal_Ici_one_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    z ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rw [mem_ofReal_Ici_one_iff]; rintro ⟨him, hre⟩
  exact hz1 (Complex.ext (by simp [le_antisymm ((re_le_norm z).trans hz) hre]) (by simpa))

/-- Every `z : ℂ` in the open unit disk `‖z‖ < 1` avoids the ray `[1, ∞)`. -/
theorem not_mem_ofReal_Ici_one_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    z ∉ Complex.ofReal '' Set.Ici (1 : ℝ) :=
  not_mem_ofReal_Ici_one_of_norm_le_one hz.le fun h ↦ by simp [h] at hz

/-- The point `-1 : ℂ` does not belong to the ray `[1, ∞)`. -/
theorem neg_one_not_mem_ofReal_Ici_one : (-1 : ℂ) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) :=
  not_mem_ofReal_Ici_one_of_norm_le_one (by simp) (by norm_num)

/-- For `θ : ℂ` in the vertical strip `|θ.re| < π / 2`, `-exp (2 * I * θ)` avoids `[1, ∞)`. -/
theorem neg_exp_two_I_mul_not_mem_of_abs_re_lt {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    -Complex.exp (2 * I * θ) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rw [mem_ofReal_Ici_one_iff]; rintro ⟨him, hre⟩
  have h2re : (2 * I * θ).re = -2 * θ.im := by simp [mul_assoc, mul_re]
  have h2im : (2 * I * θ).im = 2 * θ.re := by simp [mul_assoc, mul_im]
  rw [neg_im, exp_im, h2re, h2im, neg_eq_zero, mul_eq_zero] at him; obtain ⟨h1, h2⟩ := abs_lt.mp hθ
  have hre0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp
    (him.resolve_left (Real.exp_pos _).ne')
  rw [neg_re, exp_re, h2re, h2im, hre0, Real.cos_zero, mul_one] at hre
  linarith [Real.exp_pos (-2 * θ.im)]

/-- For `x : ℝ` with `Real.cos x ≠ 0`, `-exp (2 * I * x)` avoids `[1, ∞)`. -/
theorem neg_exp_two_I_mul_ofReal_not_mem_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    -Complex.exp (2 * I * (x : ℂ)) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
  rw [mem_ofReal_Ici_one_iff]; rintro ⟨_, hre⟩
  rw [neg_re, exp_re, show (2 * I * (x : ℂ)).re = 0 by simp [mul_assoc],
    show (2 * I * (x : ℂ)).im = 2 * x by simp [mul_assoc], Real.exp_zero, one_mul,
    Real.cos_two_mul] at hre
  nlinarith [sq_pos_of_ne_zero hx]

/-! ### 2. Analytic Continuation of the Lerch Integral Kernel -/

private lemma add_natCast_ne_zero_of_re_pos {v : ℂ} (hv : 0 < v.re) (n : ℕ) : v + n ≠ 0 :=
  fun h ↦ by
    have hr := congrArg re h; simp only [add_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma norm_exp_neg_mul_ofReal (v : ℂ) (t : ℝ) :
    ‖Complex.exp (-v * t)‖ = Real.exp (-(v.re * t)) := by
  rw [norm_exp, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

private lemma continuousOn_ofReal_cpow_Ioi (a : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ a) (Set.Ioi 0) :=
  continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
    continuousAt_ofReal_cpow_const t a (Or.inr ht.ne')

private lemma eq_of_entire_of_re_gt {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (c : ℝ) (h : ∀ w : ℂ, c < w.re → f w = g w) (s : ℂ) : f s = g s := by
  have hev : f =ᶠ[𝓝 ((c + 1 : ℝ) : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by simp : c < ((c + 1 : ℝ) : ℂ).re)] with w hw using h w hw
  exact congrFun ((analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr hg) hev) s

private lemma one_add_exp_neg_ne_zero (t : ℝ) : 1 + Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 ↦ by
  have hr := congrArg re h0
  rw [add_re, one_re, ← ofReal_neg, exp_ofReal_re, zero_re] at hr; linarith [Real.exp_pos (-t)]

private lemma exists_lower_bound_exp_sub {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c * Real.exp t ≤ ‖Complex.exp t - z‖ := by
  let δ₀ : ℝ := if z.im ≠ 0 then |z.im| else 1 - z.re
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]; split_ifs with him
    · exact abs_pos.mpr him
    · linarith [lt_of_not_ge fun hge ↦ mt (mem_ofReal_Ici_one_iff z).mpr hz
        ⟨not_ne_iff.mp him, hge⟩]
  have hδ₀_le : ∀ t : ℝ, 0 ≤ t → δ₀ ≤ ‖Complex.exp t - z‖ := fun t ht ↦ by
    dsimp only [δ₀]; split_ifs with him
    · simpa [exp_ofReal_im] using abs_im_le_norm (Complex.exp t - z)
    · exact (sub_le_sub_right (Real.one_le_exp ht) z.re).trans
        (by simpa [exp_ofReal_re] using re_le_norm (Complex.exp t - z))
  let T₀ : ℝ := Real.log (2 * (‖z‖ + 1))
  refine ⟨min (δ₀ * Real.exp (-T₀)) (1 / 2),
    lt_min (mul_pos hδ₀_pos (Real.exp_pos _)) (by norm_num), fun t ht ↦ ?_⟩
  rcases le_or_gt t T₀ with htT | htT
  · exact (mul_le_mul (min_le_left _ _) (Real.exp_le_exp.mpr htT) (Real.exp_pos _).le
      (by positivity)).trans ((by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one] : _ = δ₀).le.trans (hδ₀_le t ht))
  · have hexp_ge : 2 * (‖z‖ + 1) ≤ Real.exp t :=
      (Real.exp_log (by linarith [norm_nonneg z] : 0 < 2 * (‖z‖ + 1))) ▸ Real.exp_le_exp.mpr htT.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans
      ((by linarith : (1 / 2) * Real.exp t ≤ Real.exp t - ‖z‖).trans
        (by simpa [norm_exp_ofReal] using norm_sub_norm_le (Complex.exp t) z))

private lemma exp_sub_ne_zero_of_not_mem_Ici {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Complex.exp (t : ℂ) - z ≠ 0 := fun h0 ↦ by
  obtain ⟨c, hc, hb⟩ := exists_lower_bound_exp_sub hz
  have := hb t ht; rw [h0, norm_zero] at this; linarith [mul_pos hc (Real.exp_pos t)]

private lemma norm_one_sub_mul_exp_neg_ge {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c ≤ ‖1 - z * Complex.exp (-t)‖ := by
  obtain ⟨c, hc, hb⟩ := exists_lower_bound_exp_sub hz; refine ⟨c, hc, fun t ht ↦ ?_⟩
  have hnorm : Real.exp t * ‖1 - z * Complex.exp (-t)‖ = ‖Complex.exp t - z‖ := by
    rw [← norm_exp_ofReal, ← norm_mul, mul_sub, mul_one, mul_left_comm, ← exp_add,
      add_neg_cancel, exp_zero, mul_one]
  exact le_of_mul_le_mul_left (hnorm.symm ▸ by simpa [mul_comm] using hb t ht) (Real.exp_pos t)

private noncomputable def lerchKernel (z v : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-v * t) * (1 - z * Complex.exp (-t)) ^ (-(n : ℤ))

private def lerchOpen (z : ℂ) : Set ℝ := {t : ℝ | 1 - z * Complex.exp (-t) ≠ 0}

private lemma isOpen_lerchOpen (z : ℂ) : IsOpen (lerchOpen z) := isOpen_ne.preimage (by fun_prop)

private lemma Ici_subset_lerchOpen {z : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    Set.Ici (0 : ℝ) ⊆ lerchOpen z := fun t ht h0 ↦ by
  obtain ⟨c, hc, hb⟩ := norm_one_sub_mul_exp_neg_ge hz
  have := hb t ht; rw [show 1 - z * Complex.exp (-t) = 0 from h0, norm_zero] at this; linarith

private lemma hasDerivAt_lerchKernel (z v : ℂ) (n : ℕ) {t : ℝ} (ht : t ∈ lerchOpen z) :
    HasDerivAt (lerchKernel z v n)
      (((n : ℂ) - v) * lerchKernel z v n t - (n : ℂ) * lerchKernel z v (n + 1) t) t := by
  set w : ℂ := 1 - z * Complex.exp (-t); have hφ_ne : w ≠ 0 := ht
  have hexp_d : HasDerivAt (fun u : ℝ ↦ Complex.exp (-v * u)) (Complex.exp (-v * t) * (-v)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).ofReal_comp.const_mul (-v)).cexp
  have hφ_d : HasDerivAt (fun u : ℝ ↦ 1 - z * Complex.exp (-u)) (z * Complex.exp (-t)) t := by
    simpa using (((hasDerivAt_id' t).ofReal_comp.neg.cexp).const_mul z).const_sub (1 : ℂ)
  have hzpow_d : HasDerivAt (fun u : ℝ ↦ (1 - z * Complex.exp (-u)) ^ (-(n : ℤ)))
      (((-(n : ℤ) : ℂ) * w ^ (-(n : ℤ) - 1)) * (z * Complex.exp (-t))) t := by
    refine (((hφ_d.pow n).inv (pow_ne_zero n hφ_ne)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [zpow_neg, zpow_natCast])).congr_deriv ?_
    change -((n : ℂ) * w ^ (n - 1) * (z * Complex.exp (-t))) / (w ^ n) ^ 2 = _
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    field_simp [hφ_ne, pow_ne_zero n hφ_ne]
    cases n <;> simp only [CharP.cast_eq_zero, zero_mul, neg_zero, Nat.add_sub_cancel,
      pow_succ'] <;> push_cast <;> ring
  refine (hexp_d.mul hzpow_d).congr_deriv ?_
  have hpow_rel : w ^ (-(n : ℤ) - 1) * (z * Complex.exp (-t)) =
      w ^ (-((n + 1 : ℕ) : ℤ)) - w ^ (-(n : ℤ)) := by
    rw [show z * Complex.exp (-t) = 1 - w by dsimp [w]; ring, mul_sub, mul_one,
      show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, ← zpow_add_one₀ hφ_ne,
      show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring]
  change (Complex.exp (-v * t) * (-v)) * w ^ (-(n : ℤ)) +
    Complex.exp (-v * t) * (((-(n : ℤ) : ℂ) * w ^ (-(n : ℤ) - 1)) * (z * Complex.exp (-t))) =
    ((n : ℂ) - v) * (Complex.exp (-v * t) * w ^ (-(n : ℤ))) -
      (n : ℂ) * (Complex.exp (-v * t) * w ^ (-((n + 1 : ℕ) : ℤ)))
  rw [mul_assoc (-(n : ℤ) : ℂ), hpow_rel]; push_cast; ring

private lemma contDiffOn_lerchKernel (z v : ℂ) (n : ℕ) :
    ContDiffOn ℝ ∞ (lerchKernel z v n) (lerchOpen z) := by
  rw [show lerchKernel z v n = fun t : ℝ ↦ Complex.exp (-v * t) *
      ((1 - z * Complex.exp (-t)) ^ n)⁻¹ from funext fun _ ↦ by simp [lerchKernel, zpow_neg]]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).contDiffOn.mul
    (((contDiff_const.sub (contDiff_const.mul Complex.ofRealCLM.contDiff.neg.cexp)).pow
      n).contDiffOn.inv fun _ ht ↦ pow_ne_zero n ht)

private lemma iteratedDeriv_lerchKernel_succ (z v : ℂ) (k n : ℕ) {t : ℝ} (ht : t ∈ lerchOpen z) :
    iteratedDeriv (k + 1) (lerchKernel z v n) t =
      ((n : ℂ) - v) * iteratedDeriv k (lerchKernel z v n) t -
        (n : ℂ) * iteratedDeriv k (lerchKernel z v (n + 1)) t := by
  have hev : deriv (lerchKernel z v n) =ᶠ[𝓝 t] fun u : ℝ ↦
      ((n : ℂ) - v) * lerchKernel z v n u - (n : ℂ) * lerchKernel z v (n + 1) u := by
    filter_upwards [(isOpen_lerchOpen z).mem_nhds ht] with u hu using
      (hasDerivAt_lerchKernel z v n hu).deriv
  have hcd (m : ℕ) : ContDiffAt ℝ (k : ℕ∞ω) (lerchKernel z v m) t :=
    ((contDiffOn_lerchKernel z v m).contDiffAt ((isOpen_lerchOpen z).mem_nhds ht)).of_le
      (by exact_mod_cast le_top)
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq,
    iteratedDeriv_fun_sub (contDiffAt_const.mul (hcd n)) (contDiffAt_const.mul (hcd (n + 1))),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private noncomputable def lerchBound (c : ℝ) (v : ℂ) : ℕ → ℕ → ℝ
  | 0, n => c⁻¹ ^ n
  | k + 1, n => ‖(n : ℂ) - v‖ * lerchBound c v k n + (n : ℝ) * lerchBound c v k (n + 1)

private lemma norm_iteratedDeriv_lerchKernel_le {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ) {t : ℝ}, 0 ≤ t →
      ‖iteratedDeriv k (lerchKernel z v n) t‖ ≤ lerchBound c v k n * Real.exp (-v.re * t) := by
  obtain ⟨c, hc, hb⟩ := norm_one_sub_mul_exp_neg_ge hz
  refine ⟨c, hc, fun k ↦ ?_⟩; induction k with
  | zero =>
    intro n t ht; rw [iteratedDeriv_zero, lerchKernel, lerchBound, norm_mul,
      norm_exp_neg_mul_ofReal, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow, mul_comm (Real.exp _),
      neg_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc (hb t ht)) n)
      (Real.exp_pos _).le
  | succ k ih =>
    intro n t ht; rw [iteratedDeriv_lerchKernel_succ z v k n (Ici_subset_lerchOpen hz ht)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_natCast, lerchBound, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih n ht) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (ih (n + 1) ht) (Nat.cast_nonneg _))

private noncomputable def lerchIntegralStep (z s v : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m / Complex.Gamma (s + m) *
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m - 1) * iteratedDeriv m (lerchKernel z v 1) t

private lemma continuousOn_iteratedDeriv_lerchKernel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) (m : ℕ) :
    ContinuousOn (iteratedDeriv m (lerchKernel z v 1)) (Set.Ici 0) :=
  (((contDiffOn_lerchKernel z v 1).continuousOn_iteratedDerivWithin (m := m)
    (by exact_mod_cast le_top) (isOpen_lerchOpen z).uniqueDiffOn).congr fun _ ht ↦
      (iteratedDerivWithin_of_isOpen (isOpen_lerchOpen z) ht).symm).mono (Ici_subset_lerchOpen hz)

private lemma hasDerivAt_iteratedDeriv_lerchKernel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (v : ℂ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (iteratedDeriv m (lerchKernel z v 1))
      (iteratedDeriv (m + 1) (lerchKernel z v 1) t) t := by
  have hnhds := (isOpen_lerchOpen z).mem_nhds (Ici_subset_lerchOpen hz ht)
  simpa only [iteratedDeriv_succ] using ((((contDiffOn_lerchKernel z v 1
    ).differentiableOn_iteratedDerivWithin (m := m)
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))
    (isOpen_lerchOpen z).uniqueDiffOn).differentiableAt hnhds).congr_of_eventuallyEq (by
    filter_upwards [hnhds] with u hu using (iteratedDerivWithin_of_isOpen (isOpen_lerchOpen z)
      hu).symm)).hasDerivAt

private lemma tendsto_iteratedDeriv_lerchKernel_atTop {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) (m : ℕ) :
    Tendsto (iteratedDeriv m (lerchKernel z v 1)) atTop (𝓝 0) := by
  obtain ⟨c, _, hb⟩ := norm_iteratedDeriv_lerchKernel_le hz v
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simpa using hb m 1 ht) ?_
  simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hv))).const_mul (lerchBound c v m 1)

private lemma integrableOn_lerchStepIntegrand {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) {m : ℕ} (hsm : 0 < s.re + m) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s + m - 1) * iteratedDeriv m (lerchKernel z v 1) t)
      (Set.Ioi 0) := by
  obtain ⟨c, _, hb⟩ := norm_iteratedDeriv_lerchKernel_le hz v
  refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hsm hv).const_mul
    (lerchBound c v m 1)).mono' (((continuousOn_ofReal_cpow_Ioi _).mul
      ((continuousOn_iteratedDeriv_lerchKernel hz v m).mono
        Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, add_re, natCast_re, one_re, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hb m 1 ht.le)
    (Real.rpow_pos_of_pos ht _).le

private lemma lerchIntegralStep_succ {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) {m : ℕ} (hsm : 0 < s.re + m) :
    lerchIntegralStep z s v m = lerchIntegralStep z s v (m + 1) := by
  obtain ⟨c, _, hb⟩ := norm_iteratedDeriv_lerchKernel_le hz v
  let fm : ℝ → ℂ := iteratedDeriv m (lerchKernel z v 1)
  let fm1 : ℝ → ℂ := iteratedDeriv (m + 1) (lerchKernel z v 1)
  have hint_m := integrableOn_lerchStepIntegrand hz hv hsm
  have hcast : s + ((m + 1 : ℕ) : ℂ) = s + m + 1 := by push_cast; ring
  have hint_m1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s + m) * fm1 t) (Set.Ioi 0) :=
    (integrableOn_lerchStepIntegrand hz hv (m := m + 1) (by push_cast; linarith)).congr_fun
      (fun _ _ ↦ by dsimp only [fm1]; rw [hcast, add_sub_cancel_right]) measurableSet_Ioi
  have hsm_ne : s + m ≠ 0 := fun h0 ↦ by
    have hr := congrArg re h0; simp only [add_re, natCast_re, zero_re] at hr; linarith
  have h_zero : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (s + m) * fm t) (𝓝[>] 0) (𝓝 0) := by
    have hc0 := (continuousAt_ofReal_cpow_const 0 (s + m) (Or.inl (by simp [hsm]))).tendsto
    rw [ofReal_zero, zero_cpow hsm_ne] at hc0
    simpa using (hc0.mono_left nhdsWithin_le_nhds).mul ((continuousOn_iteratedDeriv_lerchKernel hz
      v m 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  have h_top : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (s + m) * fm R) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ ↦
        lerchBound c v m 1 * (R ^ (s.re + m) * Real.exp (-(v.re * R)))) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_cpow_eq_rpow_re_of_pos hR, add_re,
        natCast_re, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by simpa [neg_mul] using hb m 1 hR.le)
        (Real.rpow_pos_of_pos hR _).le)
      (by simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s.re + m) v.re hv).const_mul _)
  have hibp := MeasureTheory.integral_Ioi_deriv_mul_eq_sub (a := (0 : ℝ))
    (u := fun t : ℝ ↦ (t : ℂ) ^ (s + m)) (u' := fun t : ℝ ↦ (s + m) * (t : ℂ) ^ (s + m - 1))
    (v := fm) (v' := fm1)
    (fun t ht ↦ by simpa using (HasDerivAt.cpow_const (hasDerivAt_id' (t : ℂ))
      (ofReal_mem_slitPlane.2 ht) (c := s + m)).comp_ofReal)
    (fun _ ht ↦ hasDerivAt_iteratedDeriv_lerchKernel hz v m ht.le)
    (IntegrableOn.congr_fun ((hint_m.const_mul (s + m)).add hint_m1)
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi) h_zero h_top
  have hrel : (s + m) * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m - 1) * fm t =
      -∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m) * fm1 t := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← integral_const_mul, ← integral_add (hint_m.const_mul _) hint_m1]
    exact (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring).trans
      (hibp.trans (sub_zero (0 : ℂ)))
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ) - 1) * fm1 t =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m) * fm1 t :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [hcast, add_sub_cancel_right]
  change (-1 : ℂ) ^ m / Complex.Gamma (s + m) *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m - 1) * fm t =
    (-1 : ℂ) ^ (m + 1) / Complex.Gamma (s + ((m + 1 : ℕ) : ℂ)) *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ) - 1) * fm1 t
  rw [hint_eq, hcast, Gamma_add_one _ hsm_ne, pow_succ]
  field_simp [hsm_ne, Gamma_ne_zero_of_re_pos (s := s + m) (by rw [add_re, natCast_re]; exact hsm)]
  linear_combination hrel

private lemma lerchIntegralStep_eq {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) {m₁ m₂ : ℕ}
    (hm₁ : 0 < s.re + m₁) (hm₂ : 0 < s.re + m₂) :
    lerchIntegralStep z s v m₁ = lerchIntegralStep z s v m₂ := by
  suffices hle : ∀ {a b : ℕ}, a ≤ b → 0 < s.re + a →
      lerchIntegralStep z s v a = lerchIntegralStep z s v b by
    exact (le_total m₁ m₂).elim (fun h ↦ hle h hm₁) fun h ↦ (hle h hm₂).symm
  intro a b hab ha; induction b with
  | zero => obtain rfl := Nat.le_zero.mp hab; rfl
  | succ b ih =>
    exact (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ rfl) fun hlt ↦
      have hab' := Nat.lt_succ_iff.mp hlt
      (ih hab').trans (lerchIntegralStep_succ hz hv
        (by linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab']))

private noncomputable def lerchZetaPos (z s v : ℂ) : ℂ :=
  lerchIntegralStep z s v (Nat.floor (-s.re) + 1)

private lemma pos_add_floor_neg_re_succ (s : ℂ) :
    0 < s.re + ((Nat.floor (-s.re) + 1 : ℕ) : ℝ) := by
  push_cast; rcases le_or_gt 0 (-s.re) with h | h
  · linarith [Nat.lt_floor_add_one (-s.re)]
  · rw [Nat.floor_of_nonpos h.le]; push_cast; linarith

private lemma lerchZetaPos_eq_step {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) {m : ℕ} (hm : 0 < s.re + m) :
    lerchZetaPos z s v = lerchIntegralStep z s v m :=
  lerchIntegralStep_eq hz hv (pos_add_floor_neg_re_succ s) hm

private lemma lerchKernel_one_eq_div {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    lerchKernel z v 1 t = Complex.exp (-(v - 1) * t) / (Complex.exp t - z) := by
  dsimp only [lerchKernel]; rw [Nat.cast_one, zpow_neg_one, ← div_eq_mul_inv]
  have h1 : (1 - z * Complex.exp (-(t : ℂ))) * Complex.exp t = Complex.exp t - z := by
    rw [sub_mul, one_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [div_eq_div_iff (fun h0 ↦ Ici_subset_lerchOpen hz ht h0)
    (exp_sub_ne_zero_of_not_mem_Ici hz ht), ← h1, ← mul_assoc, mul_right_comm, ← exp_add]
  congr 2; ring

private lemma lerchZetaPos_eq_integral {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) (hs : 0 < s.re) :
    lerchZetaPos z s v = (Complex.Gamma s)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(v - 1) * t) /
        (Complex.exp t - z) := by
  rw [lerchZetaPos_eq_step hz hv (m := 0) (by simpa using hs)]
  simp only [lerchIntegralStep, pow_zero, Nat.cast_zero, add_zero, one_div, iteratedDeriv_zero]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ (ht : 0 < _) ↦ by
    rw [lerchKernel_one_eq_div hz ht.le, mul_div_assoc]

private lemma integrableOn_lerchIntegral {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) (hs : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-(v - 1) * t) / (Complex.exp t - z))
      (Set.Ioi 0) :=
  (integrableOn_lerchStepIntegrand hz hv (m := 0) (by simpa using hs)).congr_fun (fun _ (ht : 0 < _)
    ↦ by dsimp only; rw [Nat.cast_zero, add_zero, iteratedDeriv_zero,
      lerchKernel_one_eq_div hz ht.le, mul_div_assoc]) measurableSet_Ioi

private lemma differentiableAt_lerchZetaPos_snd {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) (s₀ : ℂ) :
    DifferentiableAt ℂ (fun s ↦ lerchZetaPos z s v) s₀ := by
  obtain ⟨c, _, hb⟩ := norm_iteratedDeriv_lerchKernel_le hz v
  let m : ℕ := Nat.floor (-s₀.re) + 2
  have hm₀ : 1 < s₀.re + m := by
    have h1 := pos_add_floor_neg_re_succ s₀; dsimp [m]; push_cast at h1 ⊢; linarith
  have hfm_cont := continuousOn_iteratedDeriv_lerchKernel hz v m
  have hmellin : DifferentiableAt ℂ
      (fun s : ℂ ↦ mellin (iteratedDeriv m (lerchKernel z v 1)) (s + m)) s₀ :=
    (mellin_differentiableAt_of_isBigO_rpow_exp hv
      ((hfm_cont.mono Set.Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi)
      (Asymptotics.IsBigO.of_bound (lerchBound c v m 1) (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hb m 1 ht))
      ((((hfm_cont 0 self_mem_Ici).mono Set.Ioi_subset_Ici_self).isBigO_one ℝ).congr'
        EventuallyEq.rfl (by simp) : _ =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(0 : ℝ)))
      (by simpa using zero_lt_one.trans hm₀)).comp s₀ (differentiableAt_id.add_const _)
  have hΓ : DifferentiableAt ℂ (fun s : ℂ ↦ (-1 : ℂ) ^ m / Complex.Gamma (s + m)) s₀ :=
    DifferentiableAt.div (differentiableAt_const _)
      ((differentiableAt_Gamma (s₀ + m) fun k hk ↦ by
        have hr := congrArg re hk; simp only [add_re, natCast_re, neg_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) k]).comp s₀ (differentiableAt_id.add_const _))
      (Gamma_ne_zero_of_re_pos (by simp; linarith))
  refine (hΓ.mul hmellin).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const (continuous_re.add continuous_const)).mem_nhds
    (zero_lt_one.trans hm₀)] with s hs using lerchZetaPos_eq_step hz hv hs

private lemma integrableOn_cpow_mul_exp_neg_complex_Ioi {s v : ℂ} (hs : 0 < s.re) (hv : 0 < v.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-v * t)) (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hv).mono'
    (((continuousOn_ofReal_cpow_Ioi _).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, norm_exp_neg_mul_ofReal]

private lemma lerchZetaPos_shift {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) (s : ℂ) :
    lerchZetaPos z s v = v ^ (-s) + z * lerchZetaPos z s (v + 1) := by
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hv1 : 0 < (v + 1).re := by rw [add_re, one_re]; linarith
  refine eq_of_entire_of_re_gt (f := fun w ↦ lerchZetaPos z w v)
    (g := fun w ↦ v ^ (-w) + z * lerchZetaPos z w (v + 1)) (differentiableAt_lerchZetaPos_snd hz hv)
    (fun w ↦ (differentiableAt_id.neg.const_cpow (Or.inl hv_ne)).add
      ((differentiableAt_lerchZetaPos_snd hz hv1 w).const_mul z)) 0 (fun w hw ↦ ?_) s
  rw [lerchZetaPos_eq_integral hz hv hw, lerchZetaPos_eq_integral hz hv1 hw]
  let I (u : ℂ) := ∫ t in Set.Ioi (0 : ℝ),
    (t : ℂ) ^ (w - 1) * Complex.exp (-(u - 1) * t) / (Complex.exp t - z)
  have hint_diff : I v - z * I (v + 1) =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * Complex.exp (-v * t) := by
    dsimp only [I]; rw [← integral_const_mul, ← integral_sub (integrableOn_lerchIntegral hz hv hw)
      ((integrableOn_lerchIntegral hz hv1 hw).const_mul z)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [add_sub_cancel_right, show Complex.exp (-(v - 1) * (t : ℂ)) =
      Complex.exp (-v * t) * Complex.exp t by rw [← exp_add]; congr 1; ring]
    field_simp [exp_sub_ne_zero_of_not_mem_Ici hz ht.le]
  change (Complex.Gamma w)⁻¹ * I v = v ^ (-w) + z * ((Complex.Gamma w)⁻¹ * I (v + 1))
  have hlap : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * Complex.exp (-v * t) =
      Complex.Gamma w * v ^ (-w) := by
    simpa [neg_mul] using Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hw hv
  rw [show I v = z * I (v + 1) + ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * Complex.exp (-v * t)
      by linear_combination hint_diff,
    mul_add, hlap, mul_left_comm (Complex.Gamma w)⁻¹,
    inv_mul_cancel_left₀ (Gamma_ne_zero_of_re_pos hw), add_comm]

/-! ### 3. Definition, Holomorphy, Shift, Series, and Integral of `lerchZeta` -/

private noncomputable def shiftCount (v : ℂ) : ℕ :=
  if 0 < v.re then 0 else Nat.floor (-v.re) + 1

private lemma shiftCount_of_re_pos {v : ℂ} (hv : 0 < v.re) : shiftCount v = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hv h

private lemma re_add_shiftCount_pos (v : ℂ) : 0 < (v + shiftCount v).re := by
  dsimp only [shiftCount]; split_ifs with hv
  · simpa using hv
  · rw [add_re, natCast_re]; push_cast; linarith [Nat.lt_floor_add_one (-v.re)]

private lemma shiftCount_eq_succ_of_re_nonpos {v : ℂ} (hv : v.re ≤ 0) :
    shiftCount v = shiftCount (v + 1) + 1 := by
  rw [shiftCount, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)]
  by_cases hv1 : 0 < (v + 1).re
  · rw [shiftCount_of_re_pos hv1, zero_add,
      Nat.floor_eq_zero.mpr (by rw [add_re, one_re] at hv1; linarith)]
  · rw [shiftCount, ite_eq_right_iff.mpr fun h ↦ absurd h hv1,
      show -v.re = -(v + 1).re + 1 by simp only [add_re, one_re]; ring,
      Nat.floor_add_one (by linarith [not_lt.mp hv1])]

private lemma lerch_shift_induction {P : ℂ → Prop}
    (hbase : ∀ {v : ℂ}, 0 < v.re → (∀ n : ℕ, v + n ≠ 0) → P v)
    (hstep : ∀ {v : ℂ}, v.re ≤ 0 → (∀ n : ℕ, v + n ≠ 0) → P (v + 1) → P v) :
    ∀ {v : ℂ}, (∀ n : ℕ, v + n ≠ 0) → P v := by
  have hrec (k : ℕ) : ∀ w : ℂ, shiftCount w = k → (∀ n : ℕ, w + n ≠ 0) → P w := by
    induction k with
    | zero =>
      intro w hk hwn; by_cases hre : 0 < w.re
      · exact hbase hre hwn
      · rw [shiftCount_eq_succ_of_re_nonpos (not_lt.mp hre)] at hk; exact absurd hk (by simp)
    | succ k ih =>
      intro w hk hwn; by_cases hre : 0 < w.re
      · exact hbase hre hwn
      · have hle := not_lt.mp hre; have hs := shiftCount_eq_succ_of_re_nonpos hle
        exact hstep hle hwn (ih (w + 1) (by omega) fun n ↦ by
          simpa [add_assoc, add_comm (1 : ℂ)] using hwn (n + 1))
  exact fun {v} hv ↦ hrec (shiftCount v) v rfl hv

/-- The complex Hurwitz–Lerch transcendent $\Phi(z, s, v)$, analytically continued across
$s \in \mathbb{C}$ for $z \in \mathbb{C} \setminus [1, \infty)$ and $v \notin -\mathbb{N}$, and
defined at $z = 1$ via `HurwitzZeta.hurwitzZeta` for real $v > 0$ (and via the Laplace–Mellin
integral for general $\mathrm{Re}(v) > 0$ and $\mathrm{Re}(s) > 1$). -/
@[expose, pp_nodot]
noncomputable def lerchZeta (z s v : ℂ) : ℂ := by
  classical
  exact if z = 1 then
    if v.im = 0 ∧ 0 < v.re then
      let m : ℕ := Nat.ceil (v.re - 1); let x₀ : ℝ := v.re - (m : ℝ)
      HurwitzZeta.hurwitzZeta (x₀ : UnitAddCircle) s -
        ∑ k ∈ Finset.range m, (((k : ℝ) + x₀ : ℝ) : ℂ) ^ (-s)
    else if 0 < v.re ∧ 1 < s.re then (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * Complex.exp (-(v - 1) * t) / (Complex.exp t - 1)
    else 0
  else if z ∉ Complex.ofReal '' Set.Ici (1 : ℝ) ∧ (∀ n : ℕ, v + n ≠ 0) then
    let M : ℕ := if 0 < v.re then 0 else Nat.floor (-v.re) + 1; let m : ℕ := Nat.floor (-s.re) + 1
    (∑ k ∈ Finset.range M, z ^ k * (v + k) ^ (-s)) + z ^ M * ((-1 : ℂ) ^ m / Complex.Gamma (s + m) *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m - 1) * iteratedDeriv m (fun u : ℝ ↦
        Complex.exp (-(v + M) * u) * (1 - z * Complex.exp (-u)) ^ (-1 : ℤ)) t)
  else 0

/-- Definitional unfolding of `Complex.lerchZeta`. -/
theorem lerchZeta_def (z s v : ℂ) :
    lerchZeta z s v = by
      classical
      exact if z = 1 then
        if v.im = 0 ∧ 0 < v.re then
          let m : ℕ := Nat.ceil (v.re - 1); let x₀ : ℝ := v.re - (m : ℝ)
          HurwitzZeta.hurwitzZeta (x₀ : UnitAddCircle) s -
            ∑ k ∈ Finset.range m, (((k : ℝ) + x₀ : ℝ) : ℂ) ^ (-s)
        else if 0 < v.re ∧ 1 < s.re then (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * Complex.exp (-(v - 1) * t) / (Complex.exp t - 1)
        else 0
      else if z ∉ Complex.ofReal '' Set.Ici (1 : ℝ) ∧ (∀ n : ℕ, v + n ≠ 0) then
        let M : ℕ := if 0 < v.re then 0 else Nat.floor (-v.re) + 1
        let m : ℕ := Nat.floor (-s.re) + 1
        (∑ k ∈ Finset.range M, z ^ k * (v + k) ^ (-s)) +
          z ^ M * ((-1 : ℂ) ^ m / Complex.Gamma (s + m) *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + m - 1) * iteratedDeriv m (fun u : ℝ ↦
              Complex.exp (-(v + M) * u) * (1 - z * Complex.exp (-u)) ^ (-1 : ℤ)) t)
      else 0 := rfl

private lemma lerchZeta_of_not_mem_Ici {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : ∀ n : ℕ, v + n ≠ 0) (s : ℂ) :
    lerchZeta z s v = (∑ k ∈ Finset.range (shiftCount v), z ^ k * (v + k) ^ (-s)) +
      z ^ shiftCount v * lerchZetaPos z s (v + shiftCount v) := by
  classical
  rw [lerchZeta_def, ite_eq_right (fun h ↦ hz ⟨1, le_rfl, by simp [h]⟩), ite_eq_left ⟨hz, hv⟩]; rfl

private lemma lerchZeta_of_not_mem_Ici_of_re_pos {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) (s : ℂ) :
    lerchZeta z s v = lerchZetaPos z s v := by
  rw [lerchZeta_of_not_mem_Ici hz (add_natCast_ne_zero_of_re_pos hv) s,
    shiftCount_of_re_pos hv]; simp

/-- At $z = 1$ and $x \in (0, 1]$, `lerchZeta 1 s x` agrees with `HurwitzZeta.hurwitzZeta`. -/
@[simp] theorem lerchZeta_one_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (s : ℂ) :
    lerchZeta 1 s (x : ℂ) = HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s := by
  classical
  rw [lerchZeta_def, ite_eq_left rfl, ite_eq_left ⟨ofReal_im x, by simpa using hx.1⟩]
  dsimp only; rw [Nat.ceil_eq_zero.mpr (by simpa using sub_nonpos.mpr hx.2)]; simp

/-- Unit shift recurrence $\Phi(z, s, v) = v^{-s} + z\,\Phi(z, s, v + 1)$ for $z \notin [1, \infty)$
and $v \notin -\mathbb{N}$. -/
theorem lerchZeta_shift {z s v : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hv : ∀ n : ℕ, v + n ≠ 0) : lerchZeta z s v = v ^ (-s) + z * lerchZeta z s (v + 1) := by
  rw [lerchZeta_of_not_mem_Ici hz hv s, lerchZeta_of_not_mem_Ici hz
    (fun n ↦ by simpa [add_assoc, add_comm (1 : ℂ)] using hv (n + 1)) s]
  by_cases hre : 0 < v.re
  · rw [shiftCount_of_re_pos hre, shiftCount_of_re_pos (by rw [add_re, one_re]; linarith)]
    simpa using lerchZetaPos_shift hz hre s
  · set M₁ := shiftCount (v + 1)
    rw [shiftCount_eq_succ_of_re_nonpos (not_lt.mp hre), Finset.sum_range_succ', mul_add,
      Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ by
        rw [pow_succ', mul_assoc, show v + ((k + 1 : ℕ) : ℂ) = v + 1 + (k : ℂ) by push_cast; ring],
      show z ^ (M₁ + 1) * lerchZetaPos z s (v + ↑(M₁ + 1)) =
        z * (z ^ M₁ * lerchZetaPos z s (v + 1 + ↑M₁)) by
          rw [pow_succ', mul_assoc,
            show v + ((M₁ + 1 : ℕ) : ℂ) = v + 1 + (M₁ : ℂ) by push_cast; ring]]
    simp only [pow_zero, Nat.cast_zero, add_zero, one_mul]; ring

/-- For fixed $z \notin [1, \infty)$ and $v \notin -\mathbb{N}$, $s \mapsto \Phi(z, s, v)$ is
complex differentiable everywhere on $\mathbb{C}$. -/
theorem differentiableAt_lerchZeta_snd {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : ∀ n : ℕ, v + n ≠ 0) (s : ℂ) :
    DifferentiableAt ℂ (fun w ↦ lerchZeta z w v) s := by
  rw [show (fun w ↦ lerchZeta z w v) = _ from funext (lerchZeta_of_not_mem_Ici hz hv)]
  exact (DifferentiableAt.fun_sum fun k _ ↦
    (differentiableAt_id.neg.const_cpow (Or.inl (hv k))).const_mul _).add
    ((differentiableAt_lerchZetaPos_snd hz (re_add_shiftCount_pos v) s).const_mul _)

/-- For fixed $v \notin -\mathbb{N}$, $s \mapsto \Phi(-1, s, v)$ is entire on $\mathbb{C}$. -/
theorem differentiableAt_lerchZeta_neg_one_snd {v : ℂ} (hv : ∀ n : ℕ, v + n ≠ 0) (s : ℂ) :
    DifferentiableAt ℂ (fun w ↦ lerchZeta (-1) w v) s :=
  differentiableAt_lerchZeta_snd neg_one_not_mem_ofReal_Ici_one hv s

/-- Partial derivative $\Phi'(z, s, v) = \frac{\partial}{\partial s}\Phi(z, s, v)$ in $s$. -/
@[expose, pp_nodot] noncomputable def lerchZetaDeriv (z s v : ℂ) : ℂ :=
  deriv (fun w ↦ lerchZeta z w v) s

/-- Definitional unfolding of `Complex.lerchZetaDeriv`. -/
theorem lerchZetaDeriv_def (z s v : ℂ) :
    lerchZetaDeriv z s v = deriv (fun w ↦ lerchZeta z w v) s := rfl

/-- `HasDerivAt` form of `Complex.lerchZetaDeriv` in the second parameter for $z \notin [1, \infty)$
and $v \notin -\mathbb{N}$. -/
theorem hasDerivAt_lerchZeta_snd {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : ∀ n : ℕ, v + n ≠ 0) (s : ℂ) :
    HasDerivAt (fun w ↦ lerchZeta z w v) (lerchZetaDeriv z s v) s :=
  (differentiableAt_lerchZeta_snd hz hv s).hasDerivAt

/-- Unit shift recurrence $\Phi'(z, s, v) = -(\log v)\,v^{-s} + z\,\Phi'(z, s, v + 1)$ for
$z \notin [1, \infty)$ and $v \notin -\mathbb{N}$. -/
theorem lerchZetaDeriv_shift {z s v : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hv : ∀ n : ℕ, v + n ≠ 0) :
    lerchZetaDeriv z s v = -Complex.log v * v ^ (-s) + z * lerchZetaDeriv z s (v + 1) := by
  have hd_pow : HasDerivAt (fun w : ℂ ↦ v ^ (-w)) (-Complex.log v * v ^ (-s)) s := by
    simpa [mul_comm, neg_mul] using (hasDerivAt_id' s).neg.const_cpow (Or.inl (by simpa using hv 0))
  exact (hasDerivAt_lerchZeta_snd hz hv s).unique
    ((funext fun _ ↦ lerchZeta_shift hz hv : (fun w ↦ lerchZeta z w v) = _) ▸
      hd_pow.add ((hasDerivAt_lerchZeta_snd hz
        (fun n ↦ by simpa [add_assoc, add_comm (1 : ℂ)] using hv (n + 1)) s).const_mul z))

/-- Laplace–Mellin integral representation of $\Phi(z, s, v)$ across the cut plane
$z \notin [1, \infty)$ for $\mathrm{Re}(v) > 0$ and $\mathrm{Re}(s) > 0$. -/
theorem lerchZeta_eq_integral_of_not_mem_Ici {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) (hs : 0 < s.re) :
    lerchZeta z s v = (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * Complex.exp (-(v - 1) * t) / (Complex.exp t - z) := by
  rw [lerchZeta_of_not_mem_Ici_of_re_pos hz hv s, lerchZetaPos_eq_integral hz hv hs]

private lemma integral_lerch_eq_tsum {z s v : ℂ} (hv : 0 < v.re)
    (h : (‖z‖ < 1 ∧ 0 < s.re) ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(v - 1) * t) / (Complex.exp t - z) =
      Complex.Gamma s * ∑' n : ℕ, (v + n) ^ (-s) * z ^ n := by
  have hs_pos : 0 < s.re := h.elim (fun h1 ↦ h1.2) (fun h2 ↦ zero_lt_one.trans h2.2)
  have hz_le : ‖z‖ ≤ 1 := h.elim (fun h1 ↦ h1.1.le) (fun h2 ↦ h2.1)
  have hvn_re (n : ℕ) : 0 < (v + n).re := by
    rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : ℕ → ℝ → ℂ := fun n t ↦ (t : ℂ) ^ (s - 1) * (Complex.exp (-(v + n) * t) * z ^ n)
  have hF_int (n : ℕ) : IntegrableOn (F n) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_cpow_mul_exp_neg_complex_Ioi hs_pos
      (hvn_re n)).mul_const (z ^ n)) (fun _ _ ↦ by dsimp only [F]; ring) measurableSet_Ioi
  have hF_norm (n : ℕ) : ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
      ((1 / (v.re + n)) ^ s.re * Real.Gamma s.re) * ‖z‖ ^ n := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ show ‖F n t‖ =
        (t ^ (s.re - 1) * Real.exp (-((v.re + n) * t))) * ‖z‖ ^ n by
      dsimp only [F]; rw [norm_mul, norm_mul, norm_pow, norm_cpow_eq_rpow_re_of_pos ht, sub_re,
        one_re, norm_exp_neg_mul_ofReal, add_re, natCast_re, mul_assoc],
      integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hs_pos (by positivity)]
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_norm]; rcases h with ⟨hz_lt, _⟩ | ⟨_, hs_gt⟩
    · refine ((summable_geometric_of_lt_one (norm_nonneg z) hz_lt).mul_right
        ((1 / v.re) ^ s.re * Real.Gamma s.re)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [mul_comm (‖z‖ ^ n)]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (one_div_le_one_div_of_le hv
          (by linarith [Nat.cast_nonneg (α := ℝ) n])) hs_pos.le)
        (Real.Gamma_pos_of_pos hs_pos).le) (pow_nonneg (norm_nonneg _) n)
    · rw [← summable_nat_add_iff 1]
      refine (((Real.summable_one_div_nat_rpow.mpr hs_gt).mul_left
        (Real.Gamma s.re)).comp_injective (add_left_injective 1)).of_nonneg_of_le
          (fun _ ↦ by positivity) fun n ↦ ?_
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz_le) (by positivity)).trans
        ((by rw [mul_one, mul_comm, Real.div_rpow zero_le_one (by positivity) s.re, Real.one_rpow] :
          _ = Real.Gamma s.re * (1 / (v.re + ↑(n + 1)) ^ s.re)).le.trans
          (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
            (Real.rpow_le_rpow hn_pos.le (by push_cast; linarith) hs_pos.le))
            (Real.Gamma_pos_of_pos hs_pos).le))
  have htsum_eq : ∀ᵐ t ∂volume, t ∈ Set.Ioi (0 : ℝ) → (∑' n : ℕ, F n t) =
      (t : ℂ) ^ (s - 1) * Complex.exp (-(v - 1) * t) / (Complex.exp t - z) :=
    Eventually.of_forall fun t (ht : 0 < t) ↦ by
      have hnorm_lt : ‖z * Complex.exp (-(t : ℂ))‖ < 1 := by
        rw [norm_mul, norm_exp, neg_re, ofReal_re]
        exact (mul_le_mul_of_nonneg_right hz_le (Real.exp_pos _).le).trans_lt
          (by rw [one_mul]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
      have hgeom := ((hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left
        ((t : ℂ) ^ (s - 1) * Complex.exp (-v * t))).tsum_eq
      rw [show (fun n : ℕ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-v * t) *
          (z * Complex.exp (-(t : ℂ))) ^ n) = fun n ↦ F n t from funext fun n ↦ by
        dsimp only [F]; rw [mul_pow, ← exp_natCast_mul, mul_assoc ((t : ℂ) ^ (s - 1)),
          mul_left_comm (Complex.exp (-v * t)),
          show Complex.exp (-v * t) * Complex.exp (n * -(t : ℂ)) = Complex.exp (-(v + n) * t) by
            rw [← exp_add]; congr 1; ring, mul_comm (z ^ n)]] at hgeom
      rw [hgeom, mul_div_assoc, mul_assoc, ← div_eq_mul_inv]; congr 1
      have h1 : (1 - z * Complex.exp (-(t : ℂ))) * Complex.exp t = Complex.exp t - z := by
        rw [sub_mul, one_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      have hden1 : 1 - z * Complex.exp (-(t : ℂ)) ≠ 0 := fun h0 ↦ by
        have hn := congrArg norm h0; rw [norm_zero] at hn
        linarith [norm_sub_norm_le (1 : ℂ) (z * Complex.exp (-(t : ℂ))), norm_one (α := ℂ)]
      rw [div_eq_div_iff hden1 (fun h0 ↦ mul_ne_zero hden1 (exp_ne_zero t) (h1.trans h0)),
        ← h1, ← mul_assoc, mul_right_comm, ← exp_add]; congr 2; ring
  have hterm_int (n : ℕ) : ∫ t in Set.Ioi (0 : ℝ), F n t =
      Complex.Gamma s * ((v + n) ^ (-s) * z ^ n) := by
    have hlap : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(v + n) * t) =
        Complex.Gamma s * (v + n) ^ (-s) := by
      simpa only [neg_mul] using
        Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs_pos (hvn_re n)
    rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ show F n _ =
        ((_ : ℂ) ^ (s - 1) * Complex.exp (-(v + n) * _)) * z ^ n by dsimp only [F]; ring,
      integral_mul_const, hlap]; ring
  rw [← setIntegral_congr_ae measurableSet_Ioi htsum_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm,
    funext hterm_int, tsum_mul_left]

/-- Laplace–Mellin integral representation of the Hurwitz–Lerch transcendent: for
$\mathrm{Re}(v) > 0$ and either $\|z\| \le 1$, $z \ne 1$, $\mathrm{Re}(s) > 0$ or
$z = 1$, $\mathrm{Re}(s) > 1$,
$$\Phi(z, s, v) = \frac{1}{\Gamma(s)}\int_0^\infty \frac{t^{s-1} e^{-(v-1)t}}{e^t - z}\,dt.$$ -/
theorem lerchZeta_eq_integral {z s v : ℂ} (hv : 0 < v.re)
    (h : (‖z‖ ≤ 1 ∧ z ≠ 1 ∧ 0 < s.re) ∨ (z = 1 ∧ 1 < s.re)) :
    lerchZeta z s v = (Complex.Gamma s)⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(v - 1) * t) /
        (Complex.exp t - z) := by
  classical
  rcases h with ⟨hz_le, hz1, hs⟩ | ⟨rfl, hs⟩
  · exact lerchZeta_eq_integral_of_not_mem_Ici
      (not_mem_ofReal_Ici_one_of_norm_le_one hz_le hz1) hv hs
  · rw [lerchZeta_def, ite_eq_left rfl]
    by_cases hreal : v.im = 0 ∧ 0 < v.re
    · rw [ite_eq_left hreal, integral_lerch_eq_tsum hv (Or.inr ⟨by simp, hs⟩),
        inv_mul_cancel_left₀ (Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs))]
      dsimp only; set m : ℕ := Nat.ceil (v.re - 1); set x₀ : ℝ := v.re - (m : ℝ)
      have hx₀_mem : x₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by
        rcases le_or_gt v.re 1 with hle | hlt
        · simp [x₀, m, Nat.ceil_eq_zero.mpr (by linarith : v.re - 1 ≤ 0), hv]
        · linarith [Nat.ceil_lt_add_one (show 0 ≤ v.re - 1 by linarith)],
        by linarith [Nat.le_ceil (v.re - 1)]⟩
      have hhs0 : HasSum (fun n : ℕ ↦ (((n : ℝ) + x₀ : ℝ) : ℂ) ^ (-s))
          (HurwitzZeta.hurwitzZeta (x₀ : UnitAddCircle) s) :=
        (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx₀_mem.1.le, hx₀_mem.2⟩ hs).congr_fun
          fun n ↦ by rw [one_div, ← cpow_neg]; push_cast; rfl
      have hhs := (hasSum_nat_add_iff' m).mpr hhs0
      have hv_eq : v = (x₀ : ℂ) + m := Complex.ext (by simp [x₀, m]) (by simp [hreal.1])
      exact (hhs.congr_fun (g := fun n : ℕ ↦ (v + n) ^ (-s) * (1 : ℂ) ^ n) fun n ↦ by
        rw [hv_eq, one_pow, mul_one]; congr 1; push_cast; ring).tsum_eq.symm
    · rw [ite_eq_right hreal, ite_eq_left ⟨hv, hs⟩]

private lemma norm_add_natCast_cpow_neg_le {v : ℂ} (hv : 0 < v.re) (R : ℝ) (hR : 0 < R)
    (n : ℕ) {w : ℂ} (hwR : ‖w‖ ≤ R) :
    ‖(v + n) ^ (-w)‖ ≤ max (v.re⁻¹ ^ R) ((‖v‖ + 1) ^ Nat.ceil R) * Real.exp (R * Real.pi) *
      ((n + 1 : ℕ) : ℝ) ^ Nat.ceil R := by
  have hv_ne := add_natCast_ne_zero_of_re_pos hv
  have hvn_pos : 0 < ‖v + n‖ := norm_pos_iff.mpr (hv_ne n)
  have hvn_ge : v.re ≤ ‖v + n‖ := by
    linarith [re_le_norm (v + n), Nat.cast_nonneg (α := ℝ) n, show v.re + n = (v + n).re by simp]
  have hvn_le : ‖v + n‖ ≤ (‖v‖ + 1) * ((n + 1 : ℕ) : ℝ) := by
    have htri : ‖v + (n : ℂ)‖ ≤ ‖v‖ + n := (norm_add_le v n).trans_eq (by simp)
    push_cast; nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) n]
  have hw_re : |w.re| ≤ R := (abs_re_le_norm w).trans hwR
  rw [cpow_def_of_ne_zero (hv_ne n), norm_exp,
    show (Complex.log (v + n) * -w).re = -w.re * Real.log ‖v + n‖ + w.im * (v + n).arg by
      rw [mul_re, log_re, log_im, neg_re, neg_im]; ring, Real.exp_add, mul_right_comm (max _ _)]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul ((abs_im_le_norm w).trans hwR) (abs_arg_le_pi _) (abs_nonneg _) hR.le))))
    (Real.exp_pos _).le (by positivity)
  let K : ℕ := Nat.ceil R
  rcases le_or_gt ‖v + n‖ 1 with h1 | h1
  · have hexp1 : Real.exp (-w.re * Real.log ‖v + n‖) ≤ v.re⁻¹ ^ R := by
      rw [Real.rpow_def_of_pos (inv_pos.mpr hv), mul_comm (Real.log _), Real.log_inv]
      exact Real.exp_le_exp.mpr (by
        nlinarith [Real.log_le_log hv hvn_ge, Real.log_nonpos hvn_pos.le h1, abs_le.mp hw_re])
    exact (by linarith : Real.exp _ ≤ v.re⁻¹ ^ R * 1).trans (mul_le_mul (le_max_left _ _)
      (one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.succ_pos n))) zero_le_one
      (by positivity))
  · have hlog_pos : 0 < Real.log ‖v + n‖ := Real.log_pos h1
    exact (Real.exp_le_exp.mpr ((by nlinarith [abs_le.mp hw_re] :
        -w.re * Real.log ‖v + n‖ ≤ R * Real.log ‖v + n‖).trans
        ((mul_le_mul_of_nonneg_right (Nat.le_ceil R : (R : ℝ) ≤ K) hlog_pos.le).trans
          (mul_le_mul_of_nonneg_left (Real.log_le_log hvn_pos hvn_le)
            (Nat.cast_nonneg K))))).trans
      ((by rw [mul_comm (K : ℝ), ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast, mul_pow]
          : _ = (‖v‖ + 1) ^ K * ((n + 1 : ℕ) : ℝ) ^ K).le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

private lemma hasSum_lerchZeta_of_re_pos {z s v : ℂ} (hz : ‖z‖ < 1) (hv : 0 < v.re) :
    HasSum (fun n : ℕ ↦ (v + n) ^ (-s) * z ^ n) (lerchZeta z s v) := by
  have hv_ne := add_natCast_ne_zero_of_re_pos hv
  have hball_diff (s₀ : ℂ) : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' n : ℕ, (v + n) ^ (-w) * z ^ n) (Metric.ball s₀ 1) ∧
      Summable (fun n : ℕ ↦ (v + n) ^ (-s₀) * z ^ n) := by
    let R : ℝ := ‖s₀‖ + 1; let K : ℕ := Nat.ceil R
    let C : ℝ := max (v.re⁻¹ ^ R) ((‖v‖ + 1) ^ K) * Real.exp (R * Real.pi)
    let u : ℕ → ℝ := fun n ↦ C * ((n + 1 : ℕ) : ℝ) ^ K * ‖z‖ ^ n
    have hu : Summable u := by
      have hg : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ K * ‖z‖ ^ (n + 1)) :=
        (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ K * ‖z‖ ^ n) 1).mpr
          (summable_pow_mul_geometric_of_norm_lt_one K (by rwa [norm_norm]))
      by_cases hz0 : z = 0
      · exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
          simp [u, hz0, zero_pow (Finset.notMem_singleton.mp hn)]
      · refine (hg.mul_left (C * ‖z‖⁻¹)).congr fun n ↦ ?_
        dsimp only [u]; rw [pow_succ, mul_comm (C * ‖z‖⁻¹), mul_assoc, mul_assoc,
          mul_left_comm ‖z‖ C, mul_inv_cancel₀ (norm_pos_iff.mpr hz0).ne', mul_one]; ring
    have hbound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball s₀ 1) : ‖(v + n) ^ (-w) * z ^ n‖ ≤ u n := by
      have htri := norm_add_le (w - s₀) s₀; rw [sub_add_cancel] at htri
      have hw1 : ‖w - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right
        (norm_add_natCast_cpow_neg_le hv R (by positivity) n (by dsimp [R]; linarith))
        (pow_nonneg (norm_nonneg z) n)
    exact ⟨differentiableOn_tsum_of_summable_norm hu (fun n _ _ ↦
      ((differentiableAt_id.neg.const_cpow (Or.inl (hv_ne n))).mul_const _).differentiableWithinAt)
      Metric.isOpen_ball hbound,
      Summable.of_norm_bounded hu fun n ↦ hbound n s₀ (Metric.mem_ball_self zero_lt_one)⟩
  exact eq_of_entire_of_re_gt (fun w ↦ (hball_diff w).1.differentiableAt
      (Metric.ball_mem_nhds w zero_lt_one))
    (differentiableAt_lerchZeta_snd (not_mem_ofReal_Ici_one_of_norm_lt_one hz) hv_ne) 0
    (fun w hw ↦ by
      rw [lerchZeta_eq_integral_of_not_mem_Ici (not_mem_ofReal_Ici_one_of_norm_lt_one hz) hv hw,
        integral_lerch_eq_tsum hv (Or.inl ⟨hz, hw⟩),
        inv_mul_cancel_left₀ (Gamma_ne_zero_of_re_pos hw)]) s ▸ (hball_diff s).2.hasSum

/-- Power-series representation of the Hurwitz–Lerch transcendent on the open unit disk:
for $\|z\| < 1$, $v \notin -\mathbb{N}$, and every $s \in \mathbb{C}$,
$\sum_{n=0}^\infty (v + n)^{-s} z^n = \Phi(z, s, v)$. -/
theorem hasSum_lerchZeta {z s v : ℂ} (hz : ‖z‖ < 1) (hv : ∀ n : ℕ, v + n ≠ 0) :
    HasSum (fun n : ℕ ↦ (v + n) ^ (-s) * z ^ n) (lerchZeta z s v) := by
  refine lerch_shift_induction (fun {w} hw _ ↦ hasSum_lerchZeta_of_re_pos hz hw)
    (fun {w} _ hw ih ↦ ?_) hv
  rw [lerchZeta_shift (not_mem_ofReal_Ici_one_of_norm_lt_one hz) hw]
  refine (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (w + (n : ℂ)) ^ (-s) * z ^ n) 1).mp ?_
  simpa [Finset.sum_range_one, add_comm] using (ih.mul_left z).congr_fun
    (g := fun n : ℕ ↦ (w + ((n + 1 : ℕ) : ℂ)) ^ (-s) * z ^ (n + 1)) fun n ↦ by
      rw [pow_succ', show w + 1 + (n : ℂ) = w + ((n + 1 : ℕ) : ℂ) by push_cast; ring]; ring

/-- `tsum` form of `Complex.hasSum_lerchZeta` for $\|z\| < 1$ and $v \notin -\mathbb{N}$. -/
theorem lerchZeta_eq_tsum {z s v : ℂ} (hz : ‖z‖ < 1) (hv : ∀ n : ℕ, v + n ≠ 0) :
    lerchZeta z s v = ∑' n : ℕ, (v + n) ^ (-s) * z ^ n :=
  (hasSum_lerchZeta hz hv).tsum_eq.symm

/-! ### 4. Distribution Identity and Parameter Derivative -/

private lemma div_natCast_add_natCast_ne_zero {q : ℕ} (hq : 0 < q) {v : ℂ}
    (hv : ∀ n : ℕ, v + n ≠ 0) (r n : ℕ) : (v + r) / q + n ≠ 0 := by
  intro h0; have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hmul : ((v + r) / (q : ℂ) + n) * q = v + ((r + q * n : ℕ) : ℂ) := by
    field_simp [hq_ne]; push_cast; ring
  rw [h0, zero_mul] at hmul; exact hv (r + q * n) hmul.symm

private lemma lerchZeta_mul_dist_of_re_pos {q : ℕ} (hq : 0 < q) {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hzq : z ^ q ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) :
    lerchZeta z s v =
      (q : ℂ) ^ (-s) * ∑ r ∈ Finset.range q, z ^ r * lerchZeta (z ^ q) s ((v + r) / q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hv_ne := add_natCast_ne_zero_of_re_pos hv
  have hvr_re (r : ℕ) : 0 < ((v + r) / (q : ℂ)).re := by
    rw [show (v + r) / (q : ℂ) = (v + r) * (((q : ℝ)⁻¹ : ℝ) : ℂ) by
      rw [div_eq_mul_inv, ofReal_inv, ofReal_natCast], re_mul_ofReal]
    exact mul_pos (by rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) r])
      (inv_pos.mpr hq_pos)
  refine eq_of_entire_of_re_gt (f := fun w ↦ lerchZeta z w v)
    (g := fun w ↦ (q : ℂ) ^ (-w) * ∑ r ∈ Finset.range q, z ^ r * lerchZeta (z ^ q) w ((v + r) / q))
    (differentiableAt_lerchZeta_snd hz hv_ne)
    (fun w ↦ (differentiableAt_id.neg.const_cpow (Or.inl hq_ne)).mul
      (DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_lerchZeta_snd hzq
        (div_natCast_add_natCast_ne_zero hq hv_ne r) w).const_mul _)) 0 (fun w hw ↦ ?_) s
  rw [lerchZeta_eq_integral_of_not_mem_Ici hz hv hw]
  let g (r : ℕ) (u : ℝ) : ℂ := (u : ℂ) ^ (w - 1) *
    Complex.exp (-(((v + r) / q) - 1) * u) / (Complex.exp u - z ^ q)
  let H (r : ℕ) (t : ℝ) : ℂ := z ^ r * ((t : ℂ) ^ (w - 1) *
    Complex.exp (-((v + r - q) * t)) / (Complex.exp ((q : ℝ) * t) - z ^ q))
  have hg_eq (r : ℕ) (t : ℝ) : g r ((q : ℝ) * t) = (q : ℂ) ^ (w - 1) * ((t : ℂ) ^ (w - 1) *
      Complex.exp (-((v + r - q) * t)) / (Complex.exp ((q : ℝ) * t) - z ^ q)) := by
    dsimp only [g]; rw [ofReal_mul, ofReal_natCast,
      show ((q : ℂ) * t) ^ (w - 1) = (q : ℂ) ^ (w - 1) * (t : ℂ) ^ (w - 1) by
        simpa using Complex.ofReal_mul_cpow (Nat.cast_nonneg q) (t : ℂ) (w - 1),
      show -(((v + r) / (q : ℂ)) - 1) * ((q : ℂ) * t) = -((v + r - q) * t) by field_simp [hq_ne]]
    ring
  have hterm : ∀ r ∈ Finset.range q, z ^ r * lerchZeta (z ^ q) w ((v + r) / q) =
      (Complex.Gamma w)⁻¹ * ((q : ℂ) ^ w * ∫ t in Set.Ioi (0 : ℝ), H r t) := fun r _ ↦ by
    rw [lerchZeta_eq_integral_of_not_mem_Ici hzq (hvr_re r) hw]
    have hs1 := MeasureTheory.integral_comp_mul_left_Ioi' (g r) 0 hq_pos
    rw [mul_zero, real_smul, ofReal_natCast] at hs1
    have hqpow : (q : ℂ) * (q : ℂ) ^ (w - 1) = (q : ℂ) ^ w := by
      have h := (cpow_add (x := (q : ℂ)) 1 (w - 1) hq_ne).symm
      rwa [cpow_one, show (1 : ℂ) + (w - 1) = w by ring] at h
    change z ^ r * ((Complex.Gamma w)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), g r u) = _
    rw [← hs1, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hg_eq r t, integral_const_mul,
      ← mul_assoc (q : ℂ), hqpow, ← show z ^ r * ∫ t in Set.Ioi (0 : ℝ), _ =
        ∫ t in Set.Ioi (0 : ℝ), H r t from (integral_const_mul _ _).symm]; ring
  have hH_int : ∀ r ∈ Finset.range q, IntegrableOn (H r) (Set.Ioi 0) := fun r _ ↦ by
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (g r) 0 hq_pos).mpr
      (by rw [mul_zero]; exact integrableOn_lerchIntegral hzq (hvr_re r) hw)
    refine IntegrableOn.congr_fun (hcomp.const_mul (z ^ r * (q : ℂ) ^ (1 - w))) (fun t _ ↦ ?_)
      measurableSet_Ioi
    have hqp : (q : ℂ) ^ (1 - w) * (q : ℂ) ^ (w - 1) = 1 := by
      rw [← cpow_add _ _ hq_ne, show (1 - w) + (w - 1) = 0 by ring, cpow_zero]
    dsimp only [H]; rw [hg_eq]; linear_combination
      z ^ r * ((t : ℂ) ^ (w - 1) * Complex.exp (-((v + r - q) * t)) /
        (Complex.exp ((q : ℝ) * t) - z ^ q)) * hqp
  have hsum_congr : (∫ t in Set.Ioi (0 : ℝ), ∑ r ∈ Finset.range q, H r t) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (w - 1) * Complex.exp (-(v - 1) * t) / (Complex.exp t - z) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hdenq : Complex.exp ((q : ℂ) * t) - z ^ q ≠ 0 := by
      simpa [ofReal_mul, ofReal_natCast] using
        exp_sub_ne_zero_of_not_mem_Ici hzq (mul_nonneg hq_pos.le ht.le)
    have hgeom : (∑ r ∈ Finset.range q, (z * Complex.exp (-(t : ℂ))) ^ r) * (Complex.exp t - z) =
        Complex.exp t * (1 - (z * Complex.exp (-(t : ℂ))) ^ q) := by
      have h1 := geom_sum_mul_neg (z * Complex.exp (-(t : ℂ))) q
      rw [← show Complex.exp (t : ℂ) * (1 - z * Complex.exp (-(t : ℂ))) = Complex.exp t - z by
        rw [mul_sub, mul_one, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]]
      linear_combination Complex.exp (t : ℂ) * h1
    have hpow_exp : Complex.exp ((q : ℂ) * t) * (1 - (z * Complex.exp (-(t : ℂ))) ^ q) =
        Complex.exp ((q : ℂ) * t) - z ^ q := by
      rw [mul_pow, ← exp_natCast_mul, mul_sub, mul_one, mul_left_comm, ← exp_add,
        show (q : ℂ) * t + (q : ℂ) * -(t : ℂ) = 0 by ring, exp_zero, mul_one]
    have hterm_r (r : ℕ) : H r t = (t : ℂ) ^ (w - 1) * Complex.exp (-v * t) *
        Complex.exp ((q : ℂ) * t) * (z * Complex.exp (-(t : ℂ))) ^ r /
        (Complex.exp ((q : ℂ) * t) - z ^ q) := by
      dsimp only [H]; rw [mul_pow, ← exp_natCast_mul, ofReal_natCast,
        show Complex.exp (-((v + r - q) * (t : ℂ))) =
          Complex.exp (-v * t) * Complex.exp ((q : ℂ) * t) * Complex.exp (r * -(t : ℂ)) by
            rw [← exp_add, ← exp_add]; congr 1; ring]; ring
    simp_rw [hterm_r, ← Finset.sum_div, ← Finset.mul_sum]
    rw [div_eq_div_iff hdenq (exp_sub_ne_zero_of_not_mem_Ici hz ht.le),
      mul_assoc (_ * _ * _), hgeom, ← mul_assoc, mul_right_comm (_ * Complex.exp (-v * t)),
      mul_assoc (_ * Complex.exp (-v * t) * Complex.exp t), hpow_exp, mul_assoc ((t : ℂ) ^ (w - 1)),
      ← exp_add, show -v * (t : ℂ) + t = -(v - 1) * t by ring]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
    ← MeasureTheory.integral_finsetSum (Finset.range q) hH_int, hsum_congr,
    mul_left_comm ((q : ℂ) ^ (-w)) (Complex.Gamma w)⁻¹, ← mul_assoc ((q : ℂ) ^ (-w)),
    ← cpow_add _ _ hq_ne, neg_add_cancel, cpow_zero, one_mul]

/-- **Multiplication / distribution identity for the Hurwitz–Lerch transcendent** (DLMF 25.14.8):
for $q \ge 1$, $z \notin [1, \infty)$, $z^q \notin [1, \infty)$, and $v \notin -\mathbb{N}$,
$$\Phi(z, s, v) = q^{-s} \sum_{r=0}^{q-1} z^r\,\Phi\!\left(z^q, s, \frac{v + r}{q}\right).$$ -/
theorem lerchZeta_mul_dist {q : ℕ} (hq : 0 < q) {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hzq : z ^ q ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : ∀ n : ℕ, v + n ≠ 0) :
    lerchZeta z s v =
      (q : ℂ) ^ (-s) * ∑ r ∈ Finset.range q, z ^ r * lerchZeta (z ^ q) s ((v + r) / q) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine lerch_shift_induction
    (fun {w} hw _ ↦ lerchZeta_mul_dist_of_re_pos hq hz hzq hw) (fun {w} _ hw ih ↦ ?_) hv
  have h0_ne : ∀ n : ℕ, (w / q) + n ≠ 0 := by simpa using div_natCast_add_natCast_ne_zero hq hw 0
  have hq_pow : (q : ℂ) ^ (-s) * (w / (q : ℂ)) ^ (-s) = w ^ (-s) := by
    have hcp := (Complex.ofReal_mul_cpow (Nat.cast_nonneg q) (w / (q : ℂ)) (-s)).symm
    rwa [ofReal_natCast, show (q : ℂ) * (w / (q : ℂ)) = w by field_simp [hq_ne]] at hcp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.succ_eq_add_one] at hq_ne hzq h0_ne hq_pow ih ⊢
  rw [lerchZeta_shift hz hw, ih, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero, pow_zero, one_mul]
  conv_rhs => rw [lerchZeta_shift hzq h0_ne]
  rw [mul_add (((q' + 1 : ℕ) : ℂ) ^ (-s)), mul_add (((q' + 1 : ℕ) : ℂ) ^ (-s)),
    mul_add (((q' + 1 : ℕ) : ℂ) ^ (-s)), hq_pow, Finset.mul_sum, Finset.mul_sum,
    mul_add z, Finset.mul_sum,
    show z * (((q' + 1 : ℕ) : ℂ) ^ (-s) * (z ^ q' *
        lerchZeta (z ^ (q' + 1)) s ((w + 1 + q') / (q' + 1 : ℕ)))) =
      ((q' + 1 : ℕ) : ℂ) ^ (-s) * (z ^ (q' + 1) *
        lerchZeta (z ^ (q' + 1)) s (w / (q' + 1 : ℕ) + 1)) by
      rw [mul_left_comm z, ← mul_assoc z (z ^ q'), ← pow_succ']
      congr 3; field_simp [hq_ne]; push_cast; ring,
    Finset.sum_congr rfl fun (k : ℕ) _ ↦ show z * (((q' + 1 : ℕ) : ℂ) ^ (-s) *
        (z ^ k * lerchZeta (z ^ (q' + 1)) s ((w + 1 + k) / (q' + 1 : ℕ)))) =
      ((q' + 1 : ℕ) : ℂ) ^ (-s) * (z ^ (k + 1) *
        lerchZeta (z ^ (q' + 1)) s ((w + ((k + 1 : ℕ) : ℂ)) / (q' + 1 : ℕ))) by
      rw [mul_left_comm z, ← mul_assoc z (z ^ k), ← pow_succ']; congr 3; push_cast; ring]
  ring

/-- Parameter $s$-derivative of the $q$-fold distribution identity for `Complex.lerchZeta`. -/
theorem lerchZetaDeriv_mul_dist {q : ℕ} (hq : 0 < q) {z s v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hzq : z ^ q ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : ∀ n : ℕ, v + n ≠ 0) :
    lerchZetaDeriv z s v = -Complex.log q * lerchZeta z s v +
      (q : ℂ) ^ (-s) * ∑ r ∈ Finset.range q, z ^ r * lerchZetaDeriv (z ^ q) s ((v + r) / q) := by
  have hd_q : HasDerivAt (fun w : ℂ ↦ (q : ℂ) ^ (-w)) (-Complex.log q * (q : ℂ) ^ (-s)) s := by
    simpa [mul_comm, neg_mul] using
      (hasDerivAt_id' s).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hq.ne'))
  have hd_sum := HasDerivAt.fun_sum (u := Finset.range q) fun r _ ↦
    (hasDerivAt_lerchZeta_snd hzq (div_natCast_add_natCast_ne_zero hq hv r) s).const_mul (z ^ r)
  rw [(hasDerivAt_lerchZeta_snd hz hv s).unique ((hd_q.fun_mul hd_sum).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ lerchZeta_mul_dist hq hz hzq hv)),
    lerchZeta_mul_dist hq hz hzq hv]; ring

/-! ### 5. Closed-Form Special Values and Bridges -/

private lemma lerchZetaPos_zero_snd {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) :
    lerchZetaPos z 0 v = (1 - z)⁻¹ := by
  rw [lerchZetaPos_eq_step hz hv (m := 1) (by simp)]
  simp only [lerchIntegralStep, pow_one, zero_add, Nat.cast_one, sub_self, Gamma_one, div_one,
    cpow_zero, one_mul, iteratedDeriv_one]
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ by
      have hd := hasDerivAt_iteratedDeriv_lerchKernel hz v 0 ht
      rwa [iteratedDeriv_zero, iteratedDeriv_one] at hd)
    ((integrableOn_lerchStepIntegrand hz hv (m := 1) (s := 0) (by simp)).congr_fun
      (fun _ _ ↦ by simp [iteratedDeriv_one]) measurableSet_Ioi)
    (by simpa [iteratedDeriv_zero] using tendsto_iteratedDeriv_lerchKernel_atTop hz hv 0)]
  simp [lerchKernel]

/-- Evaluation of $\Phi(z, 0, v)$: for $z \notin [1, \infty)$ and $v \notin -\mathbb{N}$,
$\Phi(z, 0, v) = (1 - z)^{-1}$. -/
theorem lerchZeta_zero_snd {z v : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hv : ∀ n : ℕ, v + n ≠ 0) :
    lerchZeta z 0 v = (1 - z)⁻¹ := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨1, le_rfl, by simp [← h]⟩
  refine lerch_shift_induction (P := fun w ↦ lerchZeta z 0 w = (1 - z)⁻¹)
    (fun {w} hw _ ↦ by rw [lerchZeta_of_not_mem_Ici_of_re_pos hz hw 0, lerchZetaPos_zero_snd hz hw])
    (fun {w} _ hw ih ↦ by
      rw [lerchZeta_shift hz hw, ih, neg_zero, cpow_zero]; field_simp [hz1]; ring) hv

private lemma lerchZetaPos_neg_one_snd {z v : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) (hv : 0 < v.re) :
    lerchZetaPos z (-1) v = v / (1 - z) + z / (1 - z) ^ 2 := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨1, le_rfl, by simp [← h]⟩
  rw [lerchZetaPos_eq_step hz hv (m := 2) (by simp)]
  simp only [lerchIntegralStep, show (-1 : ℂ) + (2 : ℕ) = 1 by norm_num, Gamma_one, div_one,
    neg_one_sq, sub_self, cpow_zero, one_mul]
  have hf_int : IntegrableOn (deriv (iteratedDeriv 1 (lerchKernel z v 1))) (Set.Ioi 0) :=
    (integrableOn_lerchStepIntegrand hz hv (m := 2) (s := -1) (by simp)).congr_fun
      (fun _ _ ↦ by
        dsimp only; rw [iteratedDeriv_succ, show (-1 : ℂ) + (2 : ℕ) - 1 = 0 by norm_num,
          cpow_zero, one_mul]) measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrFun (iteratedDeriv_succ (n := 1)) t,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht ↦ (hasDerivAt_iteratedDeriv_lerchKernel hz v 1 ht).congr_deriv
        (congrFun (iteratedDeriv_succ (n := 1)) t))
      hf_int (tendsto_iteratedDeriv_lerchKernel_atTop hz hv 1), zero_sub, iteratedDeriv_one,
    (hasDerivAt_lerchKernel z v 1 (Ici_subset_lerchOpen hz le_rfl)).deriv]
  simp only [Nat.cast_one, lerchKernel, ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one,
    zpow_neg, zpow_natCast]
  field_simp [hz1]; ring

/-- Evaluation of $\Phi(z, -1, v)$: for $z \notin [1, \infty)$ and $v \notin -\mathbb{N}$,
$\Phi(z, -1, v) = \frac{v}{1 - z} + \frac{z}{(1 - z)^2}$. -/
theorem lerchZeta_neg_one_snd {z v : ℂ} (hz : z ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hv : ∀ n : ℕ, v + n ≠ 0) : lerchZeta z (-1) v = v / (1 - z) + z / (1 - z) ^ 2 := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hz ⟨1, le_rfl, by simp [← h]⟩
  refine lerch_shift_induction (P := fun w ↦ lerchZeta z (-1) w = w / (1 - z) + z / (1 - z) ^ 2)
    (fun {w} hw _ ↦ by
      rw [lerchZeta_of_not_mem_Ici_of_re_pos hz hw (-1), lerchZetaPos_neg_one_snd hz hw])
    (fun {w} _ hw ih ↦ by rw [lerchZeta_shift hz hw, ih, neg_neg, cpow_one]; field_simp [hz1]; ring)
    hv

private lemma I_mul_exp_I_im_pos {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    0 < (I * Complex.exp (I * θ)).im := by
  rw [mul_comm I, mul_I_im, exp_re, show (I * θ).re = -θ.im by simp [mul_re],
    show (I * θ).im = θ.re by simp [mul_im]]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))

/-- Logarithmic evaluation of $\Phi(-e^{2 i \theta}, 1, 1/2)$ on the strip
$|\mathrm{Re}(\theta)| < \pi / 2$:
$e^{i\theta}\,\Phi(-e^{2 i \theta}, 1, 1/2)
  = -i(\log(1 + i e^{i\theta}) - \log(1 - i e^{i\theta}))$. -/
theorem exp_mul_lerchZeta_one_one_half {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    Complex.exp (I * θ) * lerchZeta (-Complex.exp (2 * I * θ)) 1 (1 / 2) =
      -I * (Complex.log (1 + I * Complex.exp (I * θ)) -
        Complex.log (1 - I * Complex.exp (I * θ))) := by
  let w : ℂ := Complex.exp (I * θ); let e : ℝ → ℂ := fun t ↦ Complex.exp (-((t : ℂ) / 2))
  have him : 0 < (I * w).im := I_mul_exp_I_im_pos hθ
  have hslit_p (t : ℝ) : 1 + I * w * e t ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by
    rw [add_im, one_im, zero_add, show I * w * e t = (I * w) * ((Real.exp (-(t / 2)) : ℝ) : ℂ) by
      push_cast; rfl, im_mul_ofReal]; exact (mul_pos him (Real.exp_pos _)).ne'))
  have hslit_m (t : ℝ) : 1 - I * w * e t ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by
    rw [sub_im, one_im, zero_sub, show I * w * e t = (I * w) * ((Real.exp (-(t / 2)) : ℝ) : ℂ) by
      push_cast; rfl, im_mul_ofReal, neg_ne_zero]; exact (mul_pos him (Real.exp_pos _)).ne'))
  let F : ℝ → ℂ := fun t ↦ I * (Complex.log (1 + I * w * e t) - Complex.log (1 - I * w * e t))
  have hF_deriv (t : ℝ) (ht : t ≥ 0) : HasDerivAt F
      (w * (Complex.exp (-((1 / 2 : ℂ) - 1) * t) /
        (Complex.exp t - -Complex.exp (2 * I * θ)))) t := by
    have hexp_d : HasDerivAt e (e t * (-2⁻¹ : ℂ)) t :=
      (by simpa [div_eq_mul_inv] using
        (hasDerivAt_id' t).ofReal_comp.neg.div_const (2 : ℂ) : HasDerivAt _ _ t).cexp
    refine ((((hexp_d.const_mul (I * w)).const_add (1 : ℂ)).clog_real (hslit_p t)).sub
      (((hexp_d.const_mul (I * w)).const_sub (1 : ℂ)).clog_real (hslit_m t)) |>.const_mul I
      |>.congr_deriv ?_)
    have hp_ne := slitPlane_ne_zero (hslit_p t); have hm_ne := slitPlane_ne_zero (hslit_m t)
    have hden_eq : (1 + I * w * e t) * (1 - I * w * e t) * Complex.exp t =
        Complex.exp t - -Complex.exp (2 * I * θ) := by
      rw [← show w ^ 2 = Complex.exp (2 * I * θ) by
          dsimp [w]; rw [← exp_natCast_mul]; congr 1; push_cast; ring,
        show (1 + I * w * e t) * (1 - I * w * e t) = 1 - I ^ 2 * w ^ 2 * (e t * e t) by ring, I_sq,
        show e t * e t = Complex.exp (-(t : ℂ)) by dsimp [e]; rw [← exp_add]; congr 1; ring,
        show 1 - -1 * w ^ 2 * Complex.exp (-(t : ℂ)) = 1 + w ^ 2 * Complex.exp (-(t : ℂ)) by ring,
        add_mul, one_mul, mul_assoc (w ^ 2), ← exp_add, neg_add_cancel, exp_zero, mul_one,
        sub_neg_eq_add]
    rw [div_sub_div _ _ hp_ne hm_ne, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (mul_ne_zero hp_ne hm_ne)
        (exp_sub_ne_zero_of_not_mem_Ici (neg_exp_two_I_mul_not_mem_of_abs_re_lt hθ) ht), ← hden_eq,
      show I * ((I * w * (e t * -2⁻¹) * (1 - I * w * e t) -
          (1 + I * w * e t) * -(I * w * (e t * -2⁻¹)))) = w * e t by ring_nf; rw [I_sq]; ring,
      ← show e t * Complex.exp t = Complex.exp (-((1 / 2 : ℂ) - 1) * t) by
        dsimp [e]; rw [← exp_add]; congr 1; ring]; ring
  have hF_int : IntegrableOn (fun t : ℝ ↦ w * (Complex.exp (-((1 / 2 : ℂ) - 1) * t) /
      (Complex.exp t - -Complex.exp (2 * I * θ)))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_lerchIntegral (neg_exp_two_I_mul_not_mem_of_abs_re_lt hθ)
      (by simp : (0 : ℝ) < (1 / 2 : ℂ).re) (by simp : (0 : ℝ) < (1 : ℂ).re)).const_mul w)
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hexp_t : Tendsto e atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      ((Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
        (by norm_num : (-2⁻¹ : ℝ) < 0))).congr fun t ↦ by
          dsimp [e]; rw [norm_exp]; congr 1; simp [div_eq_mul_inv, mul_comm])
    have h1slit : (1 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl one_pos)
    have hp := (continuousAt_clog h1slit).tendsto.comp
      (by simpa using (tendsto_const_nhds (x := (1 : ℂ))).add (hexp_t.const_mul (I * w)))
    have hm := (continuousAt_clog h1slit).tendsto.comp
      (by simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (hexp_t.const_mul (I * w)))
    simpa [F, log_one] using (hp.sub hm).const_mul I
  have hlerch := lerchZeta_eq_integral_of_not_mem_Ici (neg_exp_two_I_mul_not_mem_of_abs_re_lt hθ)
    (by simp : (0 : ℝ) < (1 / 2 : ℂ).re) (by simp : (0 : ℝ) < (1 : ℂ).re)
  rw [Gamma_one, inv_one, one_mul] at hlerch
  rw [hlerch, setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ show
      (_ : ℂ) ^ ((1 : ℂ) - 1) * Complex.exp (-((1 / 2 : ℂ) - 1) * _) / _ =
      Complex.exp (-((1 / 2 : ℂ) - 1) * _) / _ by rw [sub_self, cpow_zero, one_mul],
    ← integral_const_mul,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hF_int hF_tend, zero_sub]
  simp [F, w, e]

private lemma exp_mul_I_tan_eq {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    -I * Complex.tan ((2 * θ + Real.pi) / 4) =
      (1 - I * Complex.exp (I * θ)) / (1 + I * Complex.exp (I * θ)) := by
  let w : ℂ := Complex.exp (I * θ); let α : ℂ := (2 * θ + Real.pi) / 4
  have hp_ne : 1 + I * w ≠ 0 := fun h ↦ by
    have := congrArg im h; simp at this
    linarith [I_mul_exp_I_im_pos hθ, show w.re = (I * w).im by simp]
  have h1 : Complex.exp (α * I) * Complex.exp (α * I) = I * w := by
    rw [← exp_add, show α * I + α * I = Real.pi / 2 * I + I * θ by dsimp [α]; ring,
      exp_add, exp_pi_div_two_mul_I]
  have hneg : Complex.exp (-α * I) * Complex.exp (α * I) = 1 := by
    rw [← exp_add, show -α * I + α * I = 0 by ring, exp_zero]
  have hcos_ne : Complex.exp (α * I) + Complex.exp (-α * I) ≠ 0 := fun h0 ↦ by
    have hm := congrArg (· * Complex.exp (α * I)) h0
    rw [add_mul, h1, hneg, zero_mul, add_comm] at hm; exact hp_ne hm
  change -I * Complex.tan α = (1 - I * w) / (1 + I * w)
  rw [tan_eq_sin_div_cos, Complex.sin, Complex.cos,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0), mul_div_assoc',
    div_eq_div_iff hcos_ne hp_ne,
    show -I * ((Complex.exp (-α * I) - Complex.exp (α * I)) * I) =
      Complex.exp (-α * I) - Complex.exp (α * I) by ring_nf; rw [I_sq]; ring]
  refine mul_right_cancel₀ (exp_ne_zero (α * I)) ?_
  linear_combination ((1 + I * w) - (1 - I * w)) * hneg - ((1 + I * w) + (1 - I * w)) * h1

/-- Logarithmic tangent evaluation of $\Phi(-e^{2 i \theta}, 1, 1/2)$ on the strip
$|\mathrm{Re}(\theta)| < \pi / 2$:
$e^{i\theta}\,\Phi(-e^{2 i \theta}, 1, 1/2)
  = i\,\log\!\left(-i \tan\frac{2\theta + \pi}{4}\right)$. -/
theorem exp_mul_lerchZeta_one_one_half_eq_log_tan {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    Complex.exp (I * θ) * lerchZeta (-Complex.exp (2 * I * θ)) 1 (1 / 2) =
      I * Complex.log (-I * Complex.tan ((2 * θ + Real.pi) / 4)) := by
  let w : ℂ := Complex.exp (I * θ)
  have him : 0 < (I * w).im := I_mul_exp_I_im_pos hθ
  have hp_im : 0 < (1 + I * w).im := by simpa using him
  have hm_im : (1 - I * w).im < 0 := by simpa using him
  have hp_ne : 1 + I * w ≠ 0 := fun h ↦ by simp [h] at hp_im
  have hm_ne : 1 - I * w ≠ 0 := fun h ↦ by simp [h] at hm_im
  have harg_p_lt : (1 + I * w).arg < Real.pi := arg_lt_pi_iff.mpr (Or.inr hp_im.ne')
  have hconj_ne := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hm_ne
  have hconj_im : 0 < (starRingEnd ℂ (1 - I * w)).im := by rw [conj_im]; linarith
  have hprod_im : 0 < ((1 + I * w) * starRingEnd ℂ (1 - I * w)).im := by
    rw [mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im, one_re, one_im]; linarith
  have harg_sum_lt : (1 + I * w).arg + (starRingEnd ℂ (1 - I * w)).arg < Real.pi := by
    by_contra hge; push Not at hge
    have hlt_2pi : (1 + I * w).arg + (starRingEnd ℂ (1 - I * w)).arg < 2 * Real.pi := by
      linarith [harg_p_lt, arg_lt_pi_iff.mpr (Or.inr hconj_im.ne')]
    have hsin_le : Real.sin ((1 + I * w).arg + (starRingEnd ℂ (1 - I * w)).arg) ≤ 0 := by
      linarith [Real.sin_sub_pi ((1 + I * w).arg + (starRingEnd ℂ (1 - I * w)).arg),
        Real.sin_nonneg_of_nonneg_of_le_pi (x := (1 + I * w).arg +
          (starRingEnd ℂ (1 - I * w)).arg - Real.pi) (by linarith) (by linarith)]
    have hsin_prod : Real.sin ((1 + I * w).arg + (starRingEnd ℂ (1 - I * w)).arg) =
        ((1 + I * w) * starRingEnd ℂ (1 - I * w)).im /
          ‖(1 + I * w) * starRingEnd ℂ (1 - I * w)‖ := by
      rw [Real.sin_add, sin_arg, cos_arg hp_ne, sin_arg, cos_arg hconj_ne, norm_mul, mul_im]
      field_simp [norm_ne_zero_iff.mpr hp_ne, norm_ne_zero_iff.mpr hconj_ne]; ring
    linarith [hsin_prod ▸ hsin_le, div_pos hprod_im (norm_pos_iff.mpr (mul_ne_zero hp_ne hconj_ne))]
  have harg_conj : (starRingEnd ℂ (1 - I * w)).arg = -(1 - I * w).arg := by
    rw [arg_conj, ite_eq_right (arg_lt_pi_iff.mpr (Or.inr hm_im.ne)).ne]
  have harg_mem : (1 - I * w).arg + (1 + I * w)⁻¹.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [arg_inv, ite_eq_right harg_p_lt.ne]
    exact ⟨by linarith [harg_conj ▸ harg_sum_lt],
      by linarith [arg_nonneg_iff.mpr hp_im.le, arg_neg_iff.mpr hm_im]⟩
  rw [exp_mul_lerchZeta_one_one_half hθ, exp_mul_I_tan_eq hθ, div_eq_mul_inv,
    (log_mul_eq_add_log_iff hm_ne (inv_ne_zero hp_ne)).mpr harg_mem,
    log_inv (1 + I * w) harg_p_lt.ne]; ring

/-- Logarithmic cotangent evaluation of $\Phi(-e^{2 i \theta}, 1, 1/2)$ on the strip
$|\mathrm{Re}(\theta)| < \pi / 2$:
$e^{i\theta}\,\Phi(-e^{2 i \theta}, 1, 1/2)
  = -i\,\log\!\left(i \cot\frac{2\theta + \pi}{4}\right)$. -/
theorem exp_mul_lerchZeta_one_one_half_eq_log_cot {θ : ℂ} (hθ : |θ.re| < Real.pi / 2) :
    Complex.exp (I * θ) * lerchZeta (-Complex.exp (2 * I * θ)) 1 (1 / 2) =
      -I * Complex.log (I * Complex.cot ((2 * θ + Real.pi) / 4)) := by
  let w : ℂ := Complex.exp (I * θ); let α : ℂ := (2 * θ + Real.pi) / 4
  have him : 0 < (I * w).im := I_mul_exp_I_im_pos hθ
  have hp_ne : 1 + I * w ≠ 0 := fun h0 ↦ by
    have := congrArg im h0; simp [add_im] at this; linarith [show w.re = (I * w).im by simp]
  have htan_im : (-I * Complex.tan α).im < 0 := by
    rw [exp_mul_I_tan_eq hθ, div_im, ← sub_div,
      show (1 - I * w).im * (1 + I * w).re - (1 - I * w).re * (1 + I * w).im = -2 * (I * w).im by
        simp [add_re, add_im, sub_re, sub_im]; ring]
    exact div_neg_of_neg_of_pos (by linarith) (normSq_pos.mpr hp_ne)
  rw [exp_mul_lerchZeta_one_one_half_eq_log_tan hθ, show I * Complex.cot α = (-I * Complex.tan α)⁻¹
      by rw [tan_eq_sin_div_cos, cot_eq_cos_div_sin, mul_inv, inv_div,
        show (-I)⁻¹ = I by rw [inv_eq_iff_eq_inv, inv_I]],
    log_inv _ (arg_lt_pi_iff.mpr (Or.inr htan_im.ne)).ne]; ring

/-- Special value $\Phi(-1, 1, 1/2) = \pi / 2$. -/
theorem lerchZeta_neg_one_one_one_half : lerchZeta (-1) 1 (1 / 2) = Real.pi / 2 := by
  have h := exp_mul_lerchZeta_one_one_half_eq_log_tan (θ := 0) (by simp [Real.pi_pos])
  rw [mul_zero, exp_zero, one_mul, mul_zero, exp_zero,
    show Complex.tan ((2 * (0 : ℂ) + (Real.pi : ℂ)) / 4) = 1 by
      rw [show (2 * (0 : ℂ) + (Real.pi : ℂ)) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_tan, Real.tan_pi_div_four, ofReal_one], mul_one, log_neg_I] at h
  rw [h, show I * (-(Real.pi / 2 : ℂ) * I) = -(I ^ 2) * (Real.pi / 2 : ℂ) by ring, I_sq]; ring

private lemma real_digamma_sub_digamma_eq_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.digamma b - Real.digamma a =
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-a * u) - Real.exp (-b * u)) / (1 - Real.exp (-u)) := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hsub : Complex.digamma b - Complex.digamma a =
      ∫ x in Set.Ioi (1 : ℝ), ((x : ℂ) ^ (-(a : ℂ)) - (x : ℂ) ^ (-(b : ℂ))) / ((x : ℂ) - 1) := by
    have hdiff : Complex.digamma b - Complex.digamma a =
        (Complex.digamma b + Real.eulerMascheroniConstant) -
          (Complex.digamma a + Real.eulerMascheroniConstant) := by ring
    rw [hdiff, Complex.digamma_add_eulerMascheroniConstant_eq_integral hb',
      Complex.digamma_add_eulerMascheroniConstant_eq_integral ha',
      ← integral_sub (Complex.integrableOn_inv_sub_cpow_neg_div_sub_one hb')
        (Complex.integrableOn_inv_sub_cpow_neg_div_sub_one ha')]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  have hreal : Real.digamma b - Real.digamma a =
      ∫ x in Set.Ioi (1 : ℝ), (x ^ (-a) - x ^ (-b)) / (x - 1) := by
    have hcongr : (∫ x in Set.Ioi (1 : ℝ),
          ((x : ℂ) ^ (-(a : ℂ)) - (x : ℂ) ^ (-(b : ℂ))) / ((x : ℂ) - 1)) =
        (((∫ x in Set.Ioi (1 : ℝ), (x ^ (-a) - x ^ (-b)) / (x - 1)) : ℝ) : ℂ) := by
      have hfun : (∫ x in Set.Ioi (1 : ℝ),
            ((x : ℂ) ^ (-(a : ℂ)) - (x : ℂ) ^ (-(b : ℂ))) / ((x : ℂ) - 1)) =
          ∫ x in Set.Ioi (1 : ℝ), ((((x ^ (-a) - x ^ (-b)) / (x - 1) : ℝ)) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
        have hx0 : 0 ≤ x := by linarith
        rw [ofReal_div, ofReal_sub, ofReal_sub, ofReal_one, ofReal_cpow hx0, ofReal_cpow hx0,
          ofReal_neg, ofReal_neg]
      exact hfun.trans (by
        simpa using integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (1 : ℝ)))
          (f := fun x : ℝ ↦ (x ^ (-a) - x ^ (-b)) / (x - 1)))
    have hre := congrArg Complex.re (hsub.trans hcongr)
    simpa [Complex.digamma_ofReal] using hre
  rw [hreal]
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact Real.one_lt_exp_iff.mpr hu
    · intro hx; exact ⟨Real.log x, Real.log_pos hx, Real.exp_log (zero_lt_one.trans hx)⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) (Real.exp_injective.injOn)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  rw [abs_of_pos (Real.exp_pos u), smul_eq_mul,
    Real.rpow_def_of_pos (Real.exp_pos u), Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]
  have h1 : Real.exp u - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hu).ne'
  have h2 : 1 - Real.exp (-u) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)).ne'
  have hmul : Real.exp u * (1 - Real.exp (-u)) = Real.exp u - 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [mul_div_assoc', div_eq_div_iff h1 h2, mul_comm u (-a), mul_comm u (-b),
    show Real.exp u * (Real.exp (-a * u) - Real.exp (-b * u)) * (1 - Real.exp (-u)) =
      (Real.exp (-a * u) - Real.exp (-b * u)) * (Real.exp u * (1 - Real.exp (-u))) by ring, hmul]

private lemma lerchZeta_neg_one_one_ofReal {y : ℝ} (hy : 0 < y) :
    lerchZeta (-1) 1 (y : ℂ) = ((Real.digamma ((y + 1) / 2) - Real.digamma (y / 2)) / 2 : ℂ) := by
  rw [lerchZeta_eq_integral_of_not_mem_Ici neg_one_not_mem_ofReal_Ici_one
    (by simpa using hy) (by simp), Gamma_one, inv_one, one_mul]
  have h1 : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) * Complex.exp (-((y : ℂ) - 1) * t) /
        (Complex.exp t - -1)) =
      (((∫ t in Set.Ioi (0 : ℝ), Real.exp (-y * t) / (1 + Real.exp (-t))) : ℝ) : ℂ) := by
    have hcongr : (∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((1 : ℂ) - 1) * Complex.exp (-((y : ℂ) - 1) * t) / (Complex.exp t - -1)) =
        ∫ t in Set.Ioi (0 : ℝ), (((Real.exp (-y * t) / (1 + Real.exp (-t)) : ℝ)) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp only [sub_self, cpow_zero, one_mul, sub_neg_eq_add]
        have hden1 : Complex.exp (t : ℂ) + 1 ≠ 0 := fun h0 ↦ by
          have hr := congrArg re h0; simp [exp_ofReal_re] at hr; linarith [Real.exp_pos t]
        rw [ofReal_div, ofReal_add, ofReal_one, ofReal_exp, ofReal_exp, ofReal_neg, ofReal_mul,
          ofReal_neg, div_eq_div_iff hden1 (one_add_exp_neg_ne_zero t), mul_add, mul_add, mul_one,
          mul_one, ← exp_add, ← exp_add,
          show -((y : ℂ) - 1) * (t : ℂ) + -((t : ℂ)) = -(y : ℂ) * t by ring,
          show -(y : ℂ) * (t : ℂ) + (t : ℂ) = -((y : ℂ) - 1) * t by ring, add_comm]
    exact hcongr.trans (by
      simpa using integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (f := fun t : ℝ ↦ Real.exp (-y * t) / (1 + Real.exp (-t))))
  have h2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y * t) / (1 + Real.exp (-t)) =
      (Real.digamma ((y + 1) / 2) - Real.digamma (y / 2)) / 2 := by
    rw [real_digamma_sub_digamma_eq_integral (half_pos hy) (by linarith)]
    have hsc := MeasureTheory.integral_comp_mul_left_Ioi' (fun u : ℝ ↦
      (Real.exp (-(y / 2) * u) - Real.exp (-((y + 1) / 2) * u)) / (1 - Real.exp (-u))) 0
      (by norm_num : (0 : ℝ) < 2)
    rw [mul_zero, smul_eq_mul] at hsc
    rw [← hsc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hne := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne'
    have hne2 : 1 + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
    rw [show Real.exp (-(y / 2) * (2 * t)) = Real.exp (-y * t) by congr 1; ring,
      show Real.exp (-((y + 1) / 2) * (2 * t)) = Real.exp (-y * t) * Real.exp (-t) by
        rw [← Real.exp_add]; congr 1; ring,
      show 1 - Real.exp (-(2 * t)) = (1 - Real.exp (-t)) * (1 + Real.exp (-t)) by
        rw [show Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) by
          rw [← Real.exp_add]; congr 1; ring]; ring,
      div_eq_div_iff hne2 (mul_ne_zero hne hne2)]; ring
  rw [h1, h2]; push_cast; rfl

/-- Secant reflection identity for $\Phi(-1, 1, \cdot)$: for $|x| < 1/2$,
$\Phi(-1, 1, 1/2 - x) + \Phi(-1, 1, 1/2 + x) = \pi / \cos(\pi x)$. -/
theorem lerchZeta_neg_one_one_symm {x : ℝ} (hx : |x| < 1 / 2) :
    lerchZeta (-1) 1 (1 / 2 - x) + lerchZeta (-1) 1 (1 / 2 + x) =
      Real.pi / Real.cos (Real.pi * x) := by
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  have h1 := lerchZeta_neg_one_one_ofReal (by linarith : 0 < (1 / 2 - x : ℝ))
  have h2 := lerchZeta_neg_one_one_ofReal (by linarith : 0 < (1 / 2 + x : ℝ))
  rw [show ((1 / 2 - x : ℝ) : ℂ) = 1 / 2 - x by push_cast; rfl] at h1
  rw [show ((1 / 2 + x : ℝ) : ℂ) = 1 / 2 + x by push_cast; rfl] at h2
  have hnotZ (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) (n : ℤ) (h : (y : ℂ) = n) : False := by
    have hr : y = (n : ℝ) := by exact_mod_cast h
    have : (0 : ℤ) < n := by exact_mod_cast (hr ▸ hy0)
    have : n < (1 : ℤ) := by exact_mod_cast (hr ▸ hy1)
    omega
  set a : ℝ := 1 / 2 - x
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hr1 := Complex.digamma_one_sub (s := ((a / 2 : ℝ) : ℂ))
    (hnotZ _ (by linarith) (by linarith))
  have hr2 := Complex.digamma_one_sub (s := (((a + 1) / 2 : ℝ) : ℂ))
    (hnotZ _ (by linarith) (by linarith))
  rw [show (1 : ℂ) - ((a / 2 : ℝ) : ℂ) = (((1 / 2 + x + 1) / 2 : ℝ) : ℂ) by
      dsimp [a]; push_cast; ring, Complex.digamma_ofReal, Complex.digamma_ofReal] at hr1
  rw [show (1 : ℂ) - (((a + 1) / 2 : ℝ) : ℂ) = (((1 / 2 + x) / 2 : ℝ) : ℂ) by
      dsimp [a]; push_cast; ring, Complex.digamma_ofReal, Complex.digamma_ofReal] at hr2
  rw [h1, h2, show ((Real.digamma ((a + 1) / 2) - Real.digamma (a / 2)) / 2 : ℂ) +
      ((Real.digamma ((1 / 2 + x + 1) / 2) - Real.digamma ((1 / 2 + x) / 2)) / 2 : ℂ) =
      (Real.pi : ℂ) / 2 * (Complex.cot (Real.pi * ((a / 2 : ℝ) : ℂ)) -
        Complex.cot (Real.pi * (((a + 1) / 2 : ℝ) : ℂ))) by linear_combination (hr1 - hr2) / 2,
    cot_eq_cos_div_sin, cot_eq_cos_div_sin,
    show (Real.pi : ℂ) * (((a + 1) / 2 : ℝ) : ℂ) =
      (Real.pi : ℂ) * ((a / 2 : ℝ) : ℂ) + Real.pi / 2 by push_cast; ring,
    cos_add_pi_div_two, sin_add_pi_div_two]
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * ((a / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * ((a / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_cos]; exact ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩).ne'
  rw [show (Real.cos (Real.pi * x) : ℂ) = 2 * Complex.sin ((Real.pi : ℂ) * ((a / 2 : ℝ) : ℂ)) *
        Complex.cos ((Real.pi : ℂ) * ((a / 2 : ℝ) : ℂ)) by
      rw [← Complex.sin_two_mul, show 2 * ((Real.pi : ℂ) * ((a / 2 : ℝ) : ℂ)) =
        ((Real.pi / 2 - Real.pi * x : ℝ) : ℂ) by dsimp [a]; push_cast; ring,
        ← ofReal_sin, Real.sin_pi_div_two_sub]]
  field_simp [hsin_ne, hcos_ne]
  linear_combination Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * ((a / 2 : ℝ) : ℂ))

/-- Bridge between $\Phi(-1, s, x)$ and `HurwitzZeta.hurwitzZeta` for $x \in (0, 1]$:
$\Phi(-1, s, x) = 2^{-s}(\zeta(s, x/2) - \zeta(s, (x + 1)/2))$. -/
theorem lerchZeta_neg_one_eq_hurwitzZeta {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (s : ℂ) :
    lerchZeta (-1) s (x : ℂ) = (2 : ℂ) ^ (-s) *
      (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) s) := by
  refine eq_of_entire_of_re_gt (f := fun w ↦ lerchZeta (-1) w (x : ℂ))
    (g := fun w ↦ (2 : ℂ) ^ (-w) * (HurwitzZeta.hurwitzZeta ((x / 2 : ℝ) : UnitAddCircle) w -
      HurwitzZeta.hurwitzZeta (((x + 1) / 2 : ℝ) : UnitAddCircle) w))
    (differentiableAt_lerchZeta_neg_one_snd (add_natCast_ne_zero_of_re_pos (by simpa using hx.1)))
    (fun w ↦ (differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))).mul
      ((HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ _) w)) 1 (fun w hw ↦ ?_) s
  rw [lerchZeta_eq_integral_of_not_mem_Ici neg_one_not_mem_ofReal_Ici_one (by simpa using hx.1)
      (zero_lt_one.trans hw), integral_lerch_eq_tsum (by simpa using hx.1) (Or.inr ⟨by simp, hw⟩),
    inv_mul_cancel_left₀ (Gamma_ne_zero_of_re_pos (zero_lt_one.trans hw)), mul_sub]
  have hterm (y : ℝ) (k : ℕ) : (2 : ℂ) ^ (-w) * (1 / ((k : ℂ) + y) ^ w) =
      ((2 * y : ℂ) + (2 * k : ℕ)) ^ (-w) := by
    have hmul := (Complex.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 2) ((k : ℂ) + y) (-w)).symm
    rw [ofReal_ofNat] at hmul; rw [one_div, ← cpow_neg, hmul]; congr 1; push_cast; ring
  have he := ((HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := x / 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ hw).mul_left ((2 : ℂ) ^ (-w))).congr_fun
    (g := fun k ↦ ((x : ℂ) + (2 * k : ℕ)) ^ (-w) * (-1) ^ (2 * k)) fun k ↦ by
      rw [hterm, show (2 : ℂ) * ((x / 2 : ℝ) : ℂ) = x by push_cast; ring, pow_mul, neg_one_sq,
        one_pow, mul_one]
  have ho := ((HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (x + 1) / 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ hw).mul_left ((2 : ℂ) ^ (-w))).neg.congr_fun
    (g := fun k ↦ ((x : ℂ) + (2 * k + 1 : ℕ)) ^ (-w) * (-1) ^ (2 * k + 1)) fun k ↦ by
      rw [hterm, show (2 : ℂ) * (((x + 1) / 2 : ℝ) : ℂ) + ((2 * k : ℕ) : ℂ) =
          (x : ℂ) + ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
        pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg, mul_one]
  simpa [sub_eq_add_neg] using (he.even_add_odd ho).tsum_eq

private lemma hasSum_quarter_polygamma_one {u : ℂ} (hu : 0 < u.re) :
    HasSum (fun k : ℕ ↦ 1 / ((2 : ℂ) * (u + k)) ^ 2) ((1 / 4 : ℂ) * Complex.polygamma 1 u) :=
  ((Complex.hasSum_polygamma (le_refl 1) (fun m hm ↦
    add_natCast_ne_zero_of_re_pos hu m (by rw [hm, neg_add_cancel]))).mul_left
    (1 / 4 : ℂ)).congr_fun fun k ↦ by
    rw [Nat.factorial_one, Nat.cast_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, mul_one,
      show (1 + 1 : ℕ) = 2 by rfl, add_comm (k : ℂ) u, mul_pow,
      show (2 : ℂ) ^ 2 = 4 by norm_num, one_div_mul_one_div]

private lemma polygamma_one_add_one {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) :
    Complex.polygamma 1 (z + 1) = Complex.polygamma 1 z - 1 / z ^ 2 := by
  have hz' : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦ hz m (by rw [hm, neg_add_cancel])
  have hz1' : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := fun m hm ↦
    hz (m + 1) (by push_cast; linear_combination hm)
  have h0 : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + z) ^ 2) (Complex.polygamma 1 z) :=
    (Complex.hasSum_polygamma (le_refl 1) hz').congr_fun fun k ↦ by
      rw [Nat.factorial_one, Nat.cast_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, mul_one,
        show (1 + 1 : ℕ) = 2 by rfl]
  have h1 : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + (z + 1)) ^ 2) (Complex.polygamma 1 (z + 1)) :=
    (Complex.hasSum_polygamma (le_refl 1) hz1').congr_fun fun k ↦ by
      rw [Nat.factorial_one, Nat.cast_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, mul_one,
        show (1 + 1 : ℕ) = 2 by rfl]
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ 1 / ((k : ℂ) + z) ^ 2) 1).mpr h0
  rw [Finset.sum_range_one, Nat.cast_zero, zero_add] at hshift
  refine h1.unique (hshift.congr_fun fun k ↦ ?_)
  push_cast; ring

private lemma lerchZeta_neg_one_two_eq_polygamma_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    lerchZeta (-1) 2 w = (Complex.polygamma 1 (w / 2) - Complex.polygamma 1 ((w + 1) / 2)) / 4 := by
  have hsq (u : ℂ) : u ^ (-(2 : ℂ)) = 1 / u ^ 2 := by
    rw [cpow_neg, one_div]; congr 1; exact_mod_cast cpow_natCast u 2
  have h2pos : (0 : ℝ) < (2 : ℂ).re := by simp
  let f (n : ℕ) : ℂ := (w + n) ^ (-(2 : ℂ)) * (-1 : ℂ) ^ n
  have htsum : lerchZeta (-1) 2 w = ∑' n : ℕ, f n := by
    rw [lerchZeta_eq_integral_of_not_mem_Ici neg_one_not_mem_ofReal_Ici_one hw h2pos,
      integral_lerch_eq_tsum hw (Or.inr ⟨by simp, by simp⟩),
      inv_mul_cancel_left₀ (Gamma_ne_zero_of_re_pos h2pos)]
  have he : HasSum (fun k : ℕ ↦ f (2 * k)) ((1 / 4 : ℂ) * Complex.polygamma 1 (w / 2)) :=
    (hasSum_quarter_polygamma_one (u := w / 2) (by
      rw [show w / 2 = w * (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]; positivity)
      ).congr_fun fun k ↦ by
      dsimp only [f]; rw [hsq, pow_mul (-1 : ℂ), neg_one_sq, one_pow, mul_one,
        show (2 : ℂ) * (w / 2 + (k : ℂ)) = w + ((2 * k : ℕ) : ℂ) by push_cast; ring]
  have ho : HasSum (fun k : ℕ ↦ f (2 * k + 1))
      (-((1 / 4 : ℂ) * Complex.polygamma 1 ((w + 1) / 2))) :=
    (hasSum_quarter_polygamma_one (u := (w + 1) / 2) (by
      rw [show (w + 1) / 2 = (w + 1) * (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
        re_mul_ofReal, add_re, one_re]; positivity)).neg.congr_fun fun k ↦ by
      dsimp only [f]; rw [hsq, pow_succ (-1 : ℂ), pow_mul (-1 : ℂ), neg_one_sq, one_pow, one_mul,
        mul_neg, mul_one,
        show (2 : ℂ) * ((w + 1) / 2 + (k : ℂ)) = w + ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring]
  rw [htsum, (he.even_add_odd ho).tsum_eq]; ring

/-- Trigamma evaluation $\Phi(-1, 2, v) = (\psi^{(1)}(v / 2) - \psi^{(1)}((v + 1) / 2)) / 4$
for all $v \notin -\mathbb{N}$. -/
theorem lerchZeta_neg_one_two_eq_polygamma {v : ℂ} (hv : ∀ n : ℕ, v + n ≠ 0) :
    lerchZeta (-1) 2 v = (Complex.polygamma 1 (v / 2) - Complex.polygamma 1 ((v + 1) / 2)) / 4 := by
  refine lerch_shift_induction (P := fun w ↦ lerchZeta (-1) 2 w =
      (Complex.polygamma 1 (w / 2) - Complex.polygamma 1 ((w + 1) / 2)) / 4)
    (fun {w} hw _ ↦ lerchZeta_neg_one_two_eq_polygamma_of_re_pos hw) (fun {w} _ hw ih ↦ ?_) hv
  have hw2_ne : ∀ k : ℕ, w / 2 + k ≠ 0 := by
    simpa using div_natCast_add_natCast_ne_zero (by norm_num : 0 < 2) hw 0
  have hw0 : w ≠ 0 := by simpa using hw 0
  rw [lerchZeta_shift neg_one_not_mem_ofReal_Ici_one hw, ih,
    show (w + 1 + 1) / 2 = w / 2 + 1 by ring, polygamma_one_add_one hw2_ne,
    cpow_neg, show w ^ (2 : ℂ) = w ^ 2 by exact_mod_cast cpow_natCast w 2, div_pow,
    show (2 : ℂ) ^ 2 = 4 by norm_num]
  field_simp [hw0]; ring


end Complex
