module

public import PaperLib.Analysis.Polynomial.RestrictedZeros.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Half-Disk Sublevel Bounds and Komarov's Reverse Markov Inequality

Logarithmic-derivative sublevel measure estimates and uniform reverse Markov inequalities on
$[-1, 1]$ for degree-$n$ complex polynomials in $\Pi_n(D^+)$ (`Polynomial.upperHalfDiskZeroClass`)
all of whose complex zeros lie in the closed upper unit half-disk
$D^+ = \{z \in \mathbb{C} : \|z\| \le 1,\ \mathrm{Im}\,z \ge 0\}$.

## Main declarations

- `Polynomial.volume_Icc_ne_zero_norm_logDeriv_le_lt_fifteen_pi`,
  `Polynomial.volume_Icc_norm_logDeriv_le_lt_fifteen_pi`,
  `Polynomial.volume_Icc_norm_logDeriv_le_lt_seventy_exp`,
  `Polynomial.volume_Icc_norm_derivative_le_lt_fifteen_pi`,
  `Polynomial.volume_Icc_norm_derivative_le_lt_seventy_exp`: refined Govorov–Lapenko weak-type
  $(1, 1)$ Lebesgue measure bounds $< 15\pi\alpha < 70 e \alpha$ for the logarithmic-derivative
  sublevel sets on $[-1, 1]$.
- `Polynomial.lpNorm_Icc_top_le_three_mul_derivative_of_closedBall`: universal uniform derivative
  floor $\frac{1}{3}\|P\|_{L^\infty[-1, 1]} \le \|P'\|_{L^\infty[-1, 1]}$ for polynomials in
  $\Pi_n(\overline{\mathbb{D}})$.
- `Polynomial.komarovHalfDiskConst`, `Polynomial.komarovHalfDiskConst_def`,
  `Polynomial.komarovHalfDiskConst_pos`: Komarov's explicit constant
  $2 / (3\sqrt{210 e})$.
- `Polynomial.lpNorm_derivative_Icc_top_gt_of_mem_upperHalfDiskZeroClass_pi`,
  `Polynomial.lpNorm_derivative_Icc_top_gt_of_mem_upperHalfDiskZeroClass`: Komarov's half-disk
  reverse Markov inequalities
  $\|P'\|_{L^\infty[-1, 1]} > \sqrt{2 / (135\pi)}\,\sqrt{n}\,\|P\|_{L^\infty[-1, 1]}
  > \frac{2}{3\sqrt{210 e}}\,\sqrt{n}\,\|P\|_{L^\infty[-1, 1]}$.
- `Polynomial.X_sub_I_pow_mem_upperHalfDiskZeroClass`,
  `Polynomial.X_sub_I_pow_notMem_unitIntervalZeroClass`,
  `Polynomial.lpNorm_derivative_div_lpNorm_X_sub_C_eq`: non-real witness $(X - i)^n \in \Pi_n(D^+)
  \setminus \Pi_n$ and unbounded-root sharpness counterexample $X - R$ ($R > 1$).

## References

* Mikhail A. Komarov, *On reverse Markov-Nikol'skii inequalities for polynomials with restricted
  zeros*, arXiv:2405.19158 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial ENNReal

namespace Polynomial

open MeasureTheory

/-! ### Private algebraic, calculus, and Cayley-kernel helpers -/

private lemma re_sq_add_im_sq_le_sq {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
  have h1 : Complex.normSq z ≤ r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg z]) hz
  simpa [Complex.normSq_apply, sq] using h1

private lemma im_inv_natCast_mul_sum {n : ℕ} (g : Fin n → ℂ) :
    (((n : ℂ))⁻¹ * ∑ k : Fin n, g k).im = (n : ℝ)⁻¹ * ∑ k : Fin n, (g k).im := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]

private lemma finite_setOf_eval_ofReal_eq_zero {P : ℂ[X]} (hP : P ≠ 0) :
    {x : ℝ | P.eval (x : ℂ) = 0}.Finite := by
  refine ((P.rootSet_finite ℂ).preimage Complex.ofReal_injective.injOn).subset fun x hx ↦ ?_
  change (x : ℂ) ∈ P.rootSet ℂ
  rw [mem_rootSet_of_ne hP, coe_aeval_eq_eval]
  exact hx

private lemma volume_setOf_eval_ofReal_eq_zero {P : ℂ[X]} (hP : P ≠ 0) :
    volume {x : ℝ | P.eval (x : ℂ) = 0} = 0 :=
  (finite_setOf_eval_ofReal_eq_zero hP).measure_zero volume

private lemma sub_root_ne_zero_of_eval_ne_zero {n : ℕ} {c : ℂ} {z : Fin n → ℂ} {P : ℂ[X]}
    (hP_eq : P = C c * ∏ k : Fin n, (X - C (z k))) {w : ℂ} (hw : P.eval w ≠ 0) (k : Fin n) :
    w - z k ≠ 0 := by
  rw [hP_eq, eval_mul, eval_C, eval_prod] at hw
  have hprod : (∏ i : Fin n, (X - C (z i)).eval w) ≠ 0 := right_ne_zero_of_mul hw
  rw [Finset.prod_ne_zero_iff] at hprod
  simpa using hprod k (Finset.mem_univ k)

private lemma eval_derivative_eq_eval_mul_sum_inv {n : ℕ} {c : ℂ} {z : Fin n → ℂ} {P : ℂ[X]}
    (hP_eq : P = C c * ∏ k : Fin n, (X - C (z k))) {w : ℂ} (hw : P.eval w ≠ 0) :
    P.derivative.eval w = P.eval w * ∑ k : Fin n, (w - z k)⁻¹ := by
  have hne : ∀ k : Fin n, w - z k ≠ 0 := sub_root_ne_zero_of_eval_ne_zero hP_eq hw
  rw [hP_eq, derivative_C_mul, derivative_prod_finset, ← coe_evalRingHom, map_mul, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, derivative_X_sub_C, mul_one, eval_prod, eval_sub,
    eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_mul := Finset.prod_erase_mul Finset.univ (fun j ↦ w - z j) (Finset.mem_univ k)
  calc
    c * ∏ j ∈ Finset.univ.erase k, (w - z j)
      = c * ((∏ j ∈ Finset.univ.erase k, (w - z j)) * (w - z k) * (w - z k)⁻¹) := by
        rw [mul_inv_cancel_right₀ (hne k)]
    _ = c * (∏ j : Fin n, (w - z j)) * (w - z k)⁻¹ := by rw [hk_mul, mul_assoc]

private lemma norm_eval_sub_le_lpNorm_derivative_mul (P : ℂ[X]) {x y : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖P.eval (y : ℂ) - P.eval (x : ℂ)‖ ≤
      lpNorm (fun t : ℝ ↦ P.derivative.eval (t : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) * |y - x| := by
  have hcont' : ContinuousOn (fun t : ℝ ↦ P.derivative.eval (t : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (P.derivative.continuous.comp Complex.continuous_ofReal).continuousOn
  have hderiv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ P.eval (u : ℂ)) (P.derivative.eval (t : ℂ))
        (Set.Icc (-1 : ℝ) 1) t :=
    fun t _ ↦ (P.hasDerivAt (t : ℂ)).comp_ofReal.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖P.derivative.eval (t : ℂ)‖ ≤
        lpNorm (fun u : ℝ ↦ P.derivative.eval (u : ℂ)) ⊤
          (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    fun t ht ↦ norm_le_lpNorm_restrict_Icc_top (by norm_num) hcont' ht
  simpa [Real.norm_eq_abs] using
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx hy

private noncomputable def psiAux (α : ℝ) (w : ℂ) : ℂ :=
  (α : ℂ) * Complex.I / ((α : ℂ) * Complex.I + w)

private lemma psiAux_denom_ne_zero {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : 0 ≤ w.im) :
    (α : ℂ) * Complex.I + w ≠ 0 := by
  intro h0
  have him : ((α : ℂ) * Complex.I + w).im = 0 := by rw [h0, Complex.zero_im]
  have him' : ((α : ℂ) * Complex.I + w).im = α + w.im := by simp
  linarith

private lemma psiAux_re_eq (α : ℝ) (w : ℂ) :
    (psiAux α w).re = α * (α + w.im) / (w.re ^ 2 + (α + w.im) ^ 2) := by
  unfold psiAux
  rw [Complex.div_re, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, zero_mul, zero_div, zero_add, Complex.mul_im, add_zero,
    Complex.add_re, Complex.add_im]
  ring_nf

private lemma psiAux_re_bounds {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : 0 ≤ w.im) :
    0 ≤ (psiAux α w).re ∧ (psiAux α w).re ≤ 1 := by
  rw [psiAux_re_eq]
  have hden : 0 < w.re ^ 2 + (α + w.im) ^ 2 := by positivity
  refine ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr ?_⟩
  nlinarith [sq_nonneg w.re, sq_nonneg w.im]

private lemma half_le_psiAux_re_of_norm_le {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : 0 ≤ w.im)
    (hnorm : ‖w‖ ≤ α) :
    (1 / 2 : ℝ) ≤ (psiAux α w).re := by
  rw [psiAux_re_eq]
  have hsq : w.re ^ 2 + w.im ^ 2 ≤ α ^ 2 := re_sq_add_im_sq_le_sq hnorm
  have hden : 0 < w.re ^ 2 + (α + w.im) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden]
  nlinarith

private lemma psiAux_re_lt_three_mul {α : ℝ} (hα : 0 < α) {w : ℂ} (hw : (1 / 3 : ℝ) ≤ w.im) :
    (psiAux α w).re < 3 * α := by
  rw [psiAux_re_eq, div_lt_iff₀ (by positivity)]
  have h1 : α + w.im < 3 * (w.re ^ 2 + (α + w.im) ^ 2) := by
    nlinarith [sq_nonneg w.re, mul_pos hα hα]
  have h2 := mul_lt_mul_of_pos_left h1 hα
  linarith

private lemma im_neg_two_I_sub_inv_ge_third {z : ℂ} (hz : z ∈ Complex.closedUpperHalfDisk) :
    -2 * Complex.I - z ≠ 0 ∧ (1 / 3 : ℝ) ≤ ((-2 * Complex.I - z)⁻¹).im := by
  obtain ⟨hnorm, him⟩ := Complex.mem_closedUpperHalfDisk.mp hz
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by simpa using re_sq_add_im_sq_le_sq hnorm
  have hre : (-2 * Complex.I - z).re = -z.re := by simp
  have him2 : (-2 * Complex.I - z).im = -2 - z.im := by simp
  have hne : -2 * Complex.I - z ≠ 0 := by
    intro h0
    have h0im : (-2 * Complex.I - z).im = 0 := by rw [h0, Complex.zero_im]
    linarith
  refine ⟨hne, ?_⟩
  rw [Complex.inv_im, Complex.normSq_apply, hre, him2]
  have hden : 0 < -z.re * -z.re + (-2 - z.im) * (-2 - z.im) := by nlinarith
  rw [le_div_iff₀ hden]
  have hzim_le : z.im ≤ 1 := by nlinarith [sq_nonneg z.re]
  nlinarith

private noncomputable def logDerivModel {n : ℕ} (z : Fin n → ℂ) (ζ : ℂ) : ℂ :=
  ((n : ℂ))⁻¹ * ∑ k : Fin n, (ζ - z k)⁻¹

private lemma continuousAt_re_psiAux_logDerivModel {n : ℕ} {z : Fin n → ℂ} {α : ℝ} (hα : 0 < α)
    {ζ : ℂ} (hne : ∀ k, ζ - z k ≠ 0) (him : 0 ≤ (logDerivModel z ζ).im) :
    ContinuousAt (fun u : ℂ ↦ (psiAux α (logDerivModel z u)).re) ζ := by
  have hF : ContinuousAt (logDerivModel z) ζ := by
    unfold logDerivModel
    refine continuousAt_const.mul (tendsto_finsetSum _ fun k _ ↦ ?_)
    exact (continuousAt_id.sub continuousAt_const).inv₀ (hne k)
  have hPsi : ContinuousAt (fun u : ℂ ↦ psiAux α (logDerivModel z u)) ζ :=
    continuousAt_const.div (continuousAt_const.add hF) (psiAux_denom_ne_zero hα him)
  exact Complex.continuous_re.continuousAt.comp hPsi

private noncomputable def cayleyMap (ε : ℝ) (w : ℂ) : ℂ :=
  -Complex.I * (ε : ℂ) - 2 * Complex.I * ((1 + w) / (1 - w))

private noncomputable def diskDenom (ε : ℝ) (z w : ℂ) : ℂ :=
  (-Complex.I * (ε : ℂ) - 2 * Complex.I - z) + (Complex.I * (ε : ℂ) - 2 * Complex.I + z) * w

private noncomputable def diskTerm (ε : ℝ) (z w : ℂ) : ℂ :=
  (1 - w) / diskDenom ε z w

private lemma diskDenom_eq_mul_cayleyMap (ε : ℝ) (z : ℂ) {w : ℂ} (hw : w ≠ 1) :
    diskDenom ε z w = (1 - w) * (cayleyMap ε w - z) := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  unfold diskDenom cayleyMap
  field_simp [h1w]
  ring

private lemma diskTerm_eq_inv_of_ne_one (ε : ℝ) (z : ℂ) {w : ℂ} (hw : w ≠ 1) :
    diskTerm ε z w = (cayleyMap ε w - z)⁻¹ := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  rw [diskTerm, diskDenom_eq_mul_cayleyMap ε z hw, div_mul_eq_div_div, div_self h1w, one_div]

private lemma cayleyMap_im_le_neg {ε : ℝ} {w : ℂ} (hball : ‖w‖ ≤ 1) (hw : w ≠ 1) :
    (cayleyMap ε w).im ≤ -ε := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by simpa using re_sq_add_im_sq_le_sq hball
  have hre_nonneg : 0 ≤ ((1 + w) / (1 - w)).re := by
    rw [Complex.div_re, ← add_div]
    have hns : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w
    have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - (w.re ^ 2 + w.im ^ 2) := by
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        zero_add, Complex.sub_im, zero_sub]
      ring
    rw [hnum]
    exact div_nonneg (by linarith) hns.le
  have hcim : (cayleyMap ε w).im = -ε - 2 * ((1 + w) / (1 - w)).re := by simp [cayleyMap]
  linarith

private lemma diskDenom_ne_zero_and_diskTerm_im_nonneg {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ Complex.closedUpperHalfDisk) {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    diskDenom ε z w ≠ 0 ∧ 0 ≤ (diskTerm ε z w).im := by
  have hnorm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  have hzim : 0 ≤ z.im := (Complex.mem_closedUpperHalfDisk.mp hz).2
  by_cases hw1 : w = 1
  · subst hw1
    have hd : diskDenom ε z 1 = -4 * Complex.I := by unfold diskDenom; ring
    exact ⟨hd ▸ mul_ne_zero (by norm_num) Complex.I_ne_zero, by simp [diskTerm]⟩
  · have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
    have him_neg : (cayleyMap ε w - z).im < 0 := by
      have hc := cayleyMap_im_le_neg (ε := ε) hnorm hw1
      rw [Complex.sub_im]
      linarith
    have hcz_ne : cayleyMap ε w - z ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_im] at him_neg; exact lt_irrefl 0 him_neg
    refine ⟨diskDenom_eq_mul_cayleyMap ε z hw1 ▸ mul_ne_zero h1w hcz_ne, ?_⟩
    rw [diskTerm_eq_inv_of_ne_one ε z hw1, Complex.inv_im]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

private noncomputable def cayleyAngle (x : ℝ) : ℝ :=
  Real.pi - 2 * Real.arctan (x / 2)

private lemma hasDerivAt_cayleyAngle (x : ℝ) :
    HasDerivAt cayleyAngle (-4 / (x ^ 2 + 4)) x := by
  unfold cayleyAngle
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  refine ((hasDerivAt_const x Real.pi).sub (h1.arctan.const_mul 2)).congr_deriv ?_
  have hpos : 1 + (x / 2) ^ 2 ≠ 0 := by positivity
  have hpos' : x ^ 2 + 4 ≠ 0 := by positivity
  field_simp [hpos, hpos']; ring

private lemma cayleyAngle_bounds :
    0 ≤ cayleyAngle 1 ∧ cayleyAngle 1 ≤ cayleyAngle (-1) ∧ cayleyAngle (-1) ≤ 2 * Real.pi := by
  unfold cayleyAngle
  have hlt := Real.arctan_lt_pi_div_two (1 / 2 : ℝ)
  have hgt := Real.neg_pi_div_two_lt_arctan (-1 / 2 : ℝ)
  have hmono := Real.arctan_mono (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma circleMap_cayleyAngle_ne_one_and_cayleyMap_eq (ε x : ℝ) :
    circleMap 0 1 (cayleyAngle x) ≠ 1 ∧
      cayleyMap ε (circleMap 0 1 (cayleyAngle x)) = (x : ℂ) - Complex.I * (ε : ℂ) := by
  set t := Real.arctan (x / 2)
  have hcos_pos : 0 < Real.cos t := Real.cos_arctan_pos (x / 2)
  have hsin : Real.sin t = (x / 2) * Real.cos t := by
    rw [← Real.tan_arctan (x / 2), Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_pos.ne']
  have hw : circleMap 0 1 (cayleyAngle x) =
      ((-Real.cos (2 * t) : ℝ) : ℂ) + ((Real.sin (2 * t) : ℝ) : ℂ) * Complex.I := by
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, cayleyAngle, Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg]
  have hcos2 := Real.cos_two_mul' t
  have hsin2 := Real.sin_two_mul t
  have hpyth := Real.cos_sq_add_sin_sq t
  have h1_sub_cos : 1 - Real.cos (2 * t) = 2 * Real.sin t ^ 2 := by linarith
  have h1_add_cos : 1 + Real.cos (2 * t) = 2 * Real.cos t ^ 2 := by linarith
  have hne1 : circleMap 0 1 (cayleyAngle x) ≠ 1 := fun h1 ↦ by
    have hre : (circleMap 0 1 (cayleyAngle x)).re = 1 := by rw [h1, Complex.one_re]
    have hre' : (circleMap 0 1 (cayleyAngle x)).re = -Real.cos (2 * t) := by
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hw]
    nlinarith [mul_pos hcos_pos hcos_pos]
  refine ⟨hne1, ?_⟩
  have h1w : 1 - circleMap 0 1 (cayleyAngle x) ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hrel : 1 + circleMap 0 1 (cayleyAngle x) =
      ((x / 2 : ℝ) : ℂ) * Complex.I * (1 - circleMap 0 1 (cayleyAngle x)) := by
    apply Complex.ext
    · have hl : (1 + circleMap 0 1 (cayleyAngle x)).re = 1 - Real.cos (2 * t) := by
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hw]; ring
      have hr : (((x / 2 : ℝ) : ℂ) * Complex.I * (1 - circleMap 0 1 (cayleyAngle x))).re =
          (x / 2) * Real.sin (2 * t) := by simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hw]
      rw [hl, hr, h1_sub_cos, hsin2, hsin]; ring
    · have hl : (1 + circleMap 0 1 (cayleyAngle x)).im = Real.sin (2 * t) := by
        simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hw]
      have hr : (((x / 2 : ℝ) : ℂ) * Complex.I * (1 - circleMap 0 1 (cayleyAngle x))).im =
          (x / 2) * (1 + Real.cos (2 * t)) := by simp [-Complex.ofReal_cos, -Complex.ofReal_sin, hw]
      rw [hl, hr, h1_add_cos, hsin2, hsin]; ring
  unfold cayleyMap
  rw [hrel, mul_div_cancel_right₀ _ h1w]; push_cast
  calc
    -Complex.I * (ε : ℂ) - 2 * Complex.I * ((x : ℂ) / 2 * Complex.I)
      = -Complex.I * (ε : ℂ) - (x : ℂ) * (Complex.I * Complex.I) := by ring
    _ = (x : ℂ) - Complex.I * (ε : ℂ) := by rw [Complex.I_mul_I]; ring

private lemma integral_psiAux_sub_I_eps_le {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ k, z k ∈ Complex.closedUpperHalfDisk) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    (4 / 5 : ℝ) * ∫ x in Set.Icc (-1 : ℝ) 1,
        (psiAux α (logDerivModel z ((x : ℂ) - Complex.I * (ε : ℂ)))).re ≤
      2 * Real.pi * (psiAux α (logDerivModel z (-Complex.I * ((2 + ε : ℝ) : ℂ)))).re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Ftilde : ℂ → ℂ := fun w ↦ ((n : ℂ))⁻¹ * ∑ k : Fin n, diskTerm ε (z k) w
  let Psitilde : ℂ → ℂ := fun w ↦ psiAux α (Ftilde w)
  have hFtilde_im : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ (Ftilde w).im := fun w hw ↦ by
    rw [im_inv_natCast_mul_sum]
    exact mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun k _ ↦ (diskDenom_ne_zero_and_diskTerm_im_nonneg hε (hz k) hw).2)
  have hDiff : DifferentiableOn ℂ Psitilde (Metric.closedBall (0 : ℂ) 1) := fun w hw ↦ by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hdF : DifferentiableAt ℂ Ftilde w :=
      (DifferentiableAt.fun_sum fun k _ ↦
        ((differentiableAt_const 1).sub differentiableAt_id).div
          ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
          (diskDenom_ne_zero_and_diskTerm_im_nonneg hε (hz k) hw).1).const_mul _
    exact (differentiableAt_const _).div ((differentiableAt_const _).add hdF)
      (psiAux_denom_ne_zero hα (hFtilde_im w hw))
  have hDC : DiffContOnCl ℂ Psitilde (Metric.ball (0 : ℂ) |(1 : ℝ)|) := by
    simpa using (hDiff.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hMVC : Real.circleAverage Psitilde 0 1 = Psitilde 0 := hDC.circleAverage
  have hcball_circle : ∀ θ : ℝ, circleMap 0 1 θ ∈ Metric.closedBall (0 : ℂ) 1 := fun θ ↦ by
    simp [Metric.mem_closedBall, circleMap]
  have hCont_circle : Continuous (fun θ : ℝ ↦ (Psitilde (circleMap 0 1 θ)).re) :=
    Complex.continuous_re.comp
      (hDiff.continuousOn.comp_continuous (continuous_circleMap 0 1) hcball_circle)
  have hCInt : CircleIntegrable Psitilde 0 1 :=
    ContinuousOn.circleIntegrable (by positivity)
      (hDiff.continuousOn.mono (by simpa using Metric.sphere_subset_closedBall))
  have hRe_avg :
      ∫ θ in (0 : ℝ)..2 * Real.pi, (Psitilde (circleMap 0 1 θ)).re =
        2 * Real.pi * (Psitilde 0).re := by
    have hcomm := Complex.reCLM.circleAverage_comp_comm hCInt
    rw [hMVC, Real.circleAverage_def, smul_eq_mul] at hcomm
    simp only [Function.comp_apply, Complex.reCLM_apply] at hcomm
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    calc
      ∫ θ in (0 : ℝ)..2 * Real.pi, (Psitilde (circleMap 0 1 θ)).re
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, (Psitilde (circleMap 0 1 θ)).re) := by field_simp [h2pi]
      _ = 2 * Real.pi * (Psitilde 0).re := by rw [hcomm]
  have hPsitilde0 : Psitilde 0 = psiAux α (logDerivModel z (-Complex.I * ((2 + ε : ℝ) : ℂ))) := by
    have hc0 : cayleyMap ε 0 = -Complex.I * ((2 + ε : ℝ) : ℂ) := by
      unfold cayleyMap; push_cast; ring
    simp only [Psitilde, Ftilde, logDerivModel, diskTerm_eq_inv_of_ne_one ε _ zero_ne_one, hc0]
  obtain ⟨hb1, hb2, hb3⟩ := cayleyAngle_bounds
  have h_nonneg : ∀ θ : ℝ, 0 ≤ (Psitilde (circleMap 0 1 θ)).re := fun θ ↦
    (psiAux_re_bounds hα (hFtilde_im _ (hcball_circle θ))).1
  have h_arc_le :
      ∫ θ in cayleyAngle 1..cayleyAngle (-1), (Psitilde (circleMap 0 1 θ)).re ≤
        2 * Real.pi * (psiAux α (logDerivModel z (-Complex.I * ((2 + ε : ℝ) : ℂ)))).re := by
    rw [← hPsitilde0, ← hRe_avg]
    exact intervalIntegral.integral_mono_interval hb1 hb2 hb3
      (Filter.Eventually.of_forall h_nonneg) (hCont_circle.intervalIntegrable _ _)
  have hw_cont : Continuous (fun x : ℝ ↦ 4 / (x ^ 2 + 4)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) fun x ↦ by dsimp; positivity
  have h_subst :
      ∫ x in (-1 : ℝ)..1,
          (Psitilde (circleMap 0 1 (cayleyAngle x))).re * (4 / (x ^ 2 + 4)) =
        ∫ θ in cayleyAngle 1..cayleyAngle (-1), (Psitilde (circleMap 0 1 θ)).re := by
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt cayleyAngle (-4 / (x ^ 2 + 4)) x :=
      fun x _ ↦ hasDerivAt_cayleyAngle x
    have hcont_d : ContinuousOn (fun x : ℝ ↦ -4 / (x ^ 2 + 4)) (Set.uIcc (-1 : ℝ) 1) :=
      (continuous_const.div ((continuous_pow 2).add continuous_const)
        fun x ↦ by dsimp; positivity).continuousOn
    have hcv := intervalIntegral.integral_comp_mul_deriv hderiv hcont_d hCont_circle
    rw [intervalIntegral.integral_symm (cayleyAngle 1) (cayleyAngle (-1))] at hcv
    have hneg : ∫ x in (-1 : ℝ)..1,
        ((fun θ ↦ (Psitilde (circleMap 0 1 θ)).re) ∘ cayleyAngle) x * (-4 / (x ^ 2 + 4)) =
          -∫ x in (-1 : ℝ)..1,
            (Psitilde (circleMap 0 1 (cayleyAngle x))).re * (4 / (x ^ 2 + 4)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [Function.comp_apply]; ring
    linarith
  have h_ident : ∀ x : ℝ,
      Psitilde (circleMap 0 1 (cayleyAngle x)) =
        psiAux α (logDerivModel z ((x : ℂ) - Complex.I * (ε : ℂ))) := fun x ↦ by
    obtain ⟨hne1, hceq⟩ := circleMap_cayleyAngle_ne_one_and_cayleyMap_eq ε x
    simp only [Psitilde, Ftilde, logDerivModel, diskTerm_eq_inv_of_ne_one ε _ hne1, hceq]
  have hcay_cont : Continuous cayleyAngle :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cayleyAngle x).continuousAt
  have hCont_lhs : Continuous
      (fun x : ℝ ↦ (psiAux α (logDerivModel z ((x : ℂ) - Complex.I * (ε : ℂ)))).re) := by
    have heq : (fun x : ℝ ↦ (psiAux α (logDerivModel z ((x : ℂ) - Complex.I * (ε : ℂ)))).re) =
        fun x : ℝ ↦ (Psitilde (circleMap 0 1 (cayleyAngle x))).re := by
      ext x; rw [h_ident]
    exact heq ▸ hCont_circle.comp hcay_cont
  have h_lower :
      (4 / 5 : ℝ) * ∫ x in (-1 : ℝ)..1,
          (psiAux α (logDerivModel z ((x : ℂ) - Complex.I * (ε : ℂ)))).re ≤
        ∫ x in (-1 : ℝ)..1,
          (Psitilde (circleMap 0 1 (cayleyAngle x))).re * (4 / (x ^ 2 + 4)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul hCont_lhs).intervalIntegrable _ _)
      (((hCont_circle.comp hcay_cont).mul hw_cont).intervalIntegrable _ _) fun x hx ↦ ?_
    rw [h_ident]
    have hre0 : 0 ≤ (psiAux α (logDerivModel z ((x : ℂ) - Complex.I * (ε : ℂ)))).re := by
      rw [← h_ident]; exact h_nonneg (cayleyAngle x)
    have hw_le : (4 / 5 : ℝ) ≤ 4 / (x ^ 2 + 4) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [hx.1, hx.2]
    linarith [mul_le_mul_of_nonneg_left hw_le hre0]
  rw [← intervalIntegral.integral_of_le (by norm_num) |>.trans
    MeasureTheory.integral_Icc_eq_integral_Ioc.symm]
  exact (h_lower.trans_eq h_subst).trans h_arc_le

/-! ### Govorov–Lapenko Half-Disk Sublevel Bounds -/

/-- **Govorov–Lapenko logarithmic-derivative sublevel bound** (punctured quotient form): for every
$n \ge 1$, every $P \in \Pi_n(D^+)$, and every $\alpha > 0$, the Lebesgue measure of
$\{x \in [-1, 1] : P(x) \ne 0 \wedge \|P'(x) / (n P(x))\| \le \alpha\}$ is strictly less than
$15\pi\alpha$. -/
theorem volume_Icc_ne_zero_norm_logDeriv_le_lt_fifteen_pi {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ upperHalfDiskZeroClass n) {α : ℝ} (hα : 0 < α) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 | P.eval (x : ℂ) ≠ 0 ∧
        ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} <
      ENNReal.ofReal (15 * Real.pi * α) := by
  have hP_rc : P ∈ restrictedZeroClass n Complex.closedUpperHalfDisk := by simpa using hP
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP_rc
  obtain ⟨c, z, _, hz, hP_eq⟩ := exists_fin_roots_of_mem_restrictedZeroClass hP_rc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let μ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  let Hm : ℕ → ℝ → ℝ := fun m x ↦
    (psiAux α (logDerivModel z ((x : ℂ) - Complex.I * (ε m : ℂ)))).re
  let H : ℝ → ℝ := fun x ↦ (psiAux α (logDerivModel z (x : ℂ))).re
  have h_low_ne : ∀ (r : ℝ), 0 < r → ∀ (x : ℝ) (k : Fin n),
      (x : ℂ) - Complex.I * (r : ℂ) - z k ≠ 0 := fun r hr x k h0 ↦ by
    have him : ((x : ℂ) - Complex.I * (r : ℂ) - z k).im = -r - (z k).im := by simp
    have h0im : ((x : ℂ) - Complex.I * (r : ℂ) - z k).im = 0 := by rw [h0, Complex.zero_im]
    linarith [(Complex.mem_closedUpperHalfDisk.mp (hz k)).2]
  have hF_im_eps : ∀ (m : ℕ) (x : ℝ),
      0 ≤ (logDerivModel z ((x : ℂ) - Complex.I * (ε m : ℂ))).im := fun m x ↦ by
    rw [logDerivModel, im_inv_natCast_mul_sum]
    refine mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ ?_)
    rw [Complex.inv_im]
    have him : ((x : ℂ) - Complex.I * (ε m : ℂ) - z k).im = -ε m - (z k).im := by simp
    rw [him]
    exact div_nonneg (by linarith [hε_pos m, (Complex.mem_closedUpperHalfDisk.mp (hz k)).2])
      (Complex.normSq_nonneg _)
  have hHm_cont : ∀ m : ℕ, Continuous (Hm m) := fun m ↦ by
    have hc_sub : Continuous (fun y : ℝ ↦ (y : ℂ) - Complex.I * (ε m : ℂ)) :=
      Complex.continuous_ofReal.sub continuous_const
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact ContinuousAt.comp
      (g := fun u : ℂ ↦ (psiAux α (logDerivModel z u)).re)
      (f := fun y : ℝ ↦ (y : ℂ) - Complex.I * (ε m : ℂ))
      (continuousAt_re_psiAux_logDerivModel hα (h_low_ne (ε m) (hε_pos m) x) (hF_im_eps m x))
      hc_sub.continuousAt
  have hF_im_real : ∀ x : ℝ, 0 ≤ (logDerivModel z (x : ℂ)).im := fun x ↦ by
    rw [logDerivModel, im_inv_natCast_mul_sum]
    refine mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ ?_)
    rw [Complex.inv_im]
    have him : ((x : ℂ) - z k).im = -(z k).im := by simp
    rw [him, neg_neg]
    exact div_nonneg (Complex.mem_closedUpperHalfDisk.mp (hz k)).2 (Complex.normSq_nonneg _)
  have hae_ne : ∀ᵐ x : ℝ ∂μ, P.eval (x : ℂ) ≠ 0 := by
    refine ae_restrict_of_ae (μ := volume) ?_
    rw [ae_iff]
    simp only [Classical.not_not]
    exact volume_setOf_eval_ofReal_eq_zero hP0
  have h_lim : ∀ᵐ x ∂μ, Filter.Tendsto (fun m ↦ Hm m x) Filter.atTop (nhds (H x)) := by
    filter_upwards [hae_ne] with x hx0
    have hz_tend : Filter.Tendsto (fun m : ℕ ↦ (x : ℂ) - Complex.I * (ε m : ℂ))
        Filter.atTop (nhds (x : ℂ)) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp hε_tendsto))
    exact (continuousAt_re_psiAux_logDerivModel hα
      (sub_root_ne_zero_of_eval_ne_zero hP_eq hx0) (hF_im_real x)).tendsto.comp hz_tend
  have h_bnd : ∀ m : ℕ, ∀ᵐ x ∂μ, ‖Hm m x‖ ≤ (1 : ℝ) := fun m ↦
    Filter.Eventually.of_forall fun x ↦ by
      obtain ⟨h0, h1⟩ := psiAux_re_bounds hα (hF_im_eps m x)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hInt_const : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := by
    have : Fact (volume (Set.Icc (-1 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
    exact integrable_const (1 : ℝ)
  have hDCT : Filter.Tendsto (fun m ↦ ∫ x, Hm m x ∂μ) Filter.atTop (nhds (∫ x, H x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (hHm_cont m).aestronglyMeasurable) hInt_const h_bnd h_lim
  have hF_2I_im : (1 / 3 : ℝ) ≤ (logDerivModel z (-2 * Complex.I)).im := by
    rw [logDerivModel, im_inv_natCast_mul_sum]
    have hsum : (n : ℝ) * (1 / 3 : ℝ) ≤ ∑ k : Fin n, ((-2 * Complex.I - z k)⁻¹).im := by
      calc
        (n : ℝ) * (1 / 3 : ℝ) = ∑ _k : Fin n, (1 / 3 : ℝ) := by simp
        _ ≤ ∑ k : Fin n, ((-2 * Complex.I - z k)⁻¹).im :=
          Finset.sum_le_sum fun k _ ↦ (im_neg_two_I_sub_inv_ge_third (hz k)).2
    calc
      (1 / 3 : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) * (1 / 3 : ℝ)) := by field_simp [hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, ((-2 * Complex.I - z k)⁻¹).im :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
  have hRHS_tend : Filter.Tendsto
      (fun m : ℕ ↦ 2 * Real.pi *
        (psiAux α (logDerivModel z (-Complex.I * ((2 + ε m : ℝ) : ℂ)))).re)
      Filter.atTop (nhds (2 * Real.pi * (psiAux α (logDerivModel z (-2 * Complex.I))).re)) := by
    have hz_t : Filter.Tendsto (fun m : ℕ ↦ -Complex.I * ((2 + ε m : ℝ) : ℂ))
        Filter.atTop (nhds (-2 * Complex.I)) := by
      have hr : Filter.Tendsto (fun m : ℕ ↦ 2 + ε m) Filter.atTop (nhds 2) := by
        simpa using tendsto_const_nhds.add hε_tendsto
      have hc := tendsto_const_nhds (x := -Complex.I).mul
        ((Complex.continuous_ofReal.tendsto 2).comp hr)
      simpa [mul_comm] using hc
    exact tendsto_const_nhds.mul ((continuousAt_re_psiAux_logDerivModel hα
      (fun k ↦ (im_neg_two_I_sub_inv_ge_third (hz k)).1) (by linarith)).tendsto.comp hz_t)
  have h_lim_ineq :
      (4 / 5 : ℝ) * ∫ x, H x ∂μ ≤
        2 * Real.pi * (psiAux α (logDerivModel z (-2 * Complex.I))).re :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hDCT) hRHS_tend
      (Filter.Eventually.of_forall fun m ↦ integral_psiAux_sub_I_eps_le hn hz hα (hε_pos m))
  have hInt_lt : ∫ x, H x ∂μ < (15 / 2 : ℝ) * Real.pi * α := by
    nlinarith [psiAux_re_lt_three_mul hα hF_2I_im, Real.pi_pos]
  let S := {x ∈ Set.Icc (-1 : ℝ) 1 | P.eval (x : ℂ) ≠ 0 ∧
      ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α}
  have hS_sub : S ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hx ↦ hx.1
  have hS_meas : MeasurableSet S := by
    have hcP : Continuous (fun x : ℝ ↦ P.eval (x : ℂ)) :=
      P.continuous.comp Complex.continuous_ofReal
    have hcP' : Continuous (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) :=
      P.derivative.continuous.comp Complex.continuous_ofReal
    exact measurableSet_Icc.inter (((isClosed_singleton.preimage hcP).measurableSet.compl).inter
      (isClosed_Iic.measurableSet.preimage
        (hcP'.measurable.div (measurable_const.mul hcP.measurable)).norm))
  have hH_int : Integrable H μ := by
    refine hInt_const.mono'
      (aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun m ↦ (hHm_cont m).aestronglyMeasurable) h_lim)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    obtain ⟨h0, h1⟩ := psiAux_re_bounds hα (hF_im_real x)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hS_fin : volume S < ⊤ := (measure_mono hS_sub).trans_lt (by simp [Real.volume_Icc])
  have hμS : μ S = volume S := by
    rw [Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub]
  have hInd_int : Integrable (S.indicator fun _ : ℝ ↦ (1 / 2 : ℝ)) μ := by
    have : Fact (volume (Set.Icc (-1 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
    exact (integrable_const (1 / 2 : ℝ)).indicator hS_meas
  have hInd_le : ∀ᵐ x ∂μ, S.indicator (fun _ : ℝ ↦ (1 / 2 : ℝ)) x ≤ H x :=
    Filter.Eventually.of_forall fun x ↦ by
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
        have hFeq : logDerivModel z (x : ℂ) =
            P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ)) := by
          rw [eval_derivative_eq_eval_mul_sum_inv hP_eq hxS.2.1]
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          unfold logDerivModel
          field_simp [hn0, hxS.2.1]
        exact half_le_psiAux_re_of_norm_le hα (hF_im_real x) (hFeq ▸ hxS.2.2)
      · rw [Set.indicator_of_notMem hxS]
        exact (psiAux_re_bounds hα (hF_im_real x)).1
  have h_meas_real : (1 / 2 : ℝ) * (volume S).toReal ≤ ∫ x, H x ∂μ := by
    have hi := integral_mono_ae hInd_int hH_int hInd_le
    rw [integral_indicator hS_meas, setIntegral_const, Measure.real_def, hμS, smul_eq_mul,
      mul_comm] at hi
    exact hi
  rw [← ENNReal.ofReal_toReal hS_fin.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

/-- **Govorov–Lapenko logarithmic-derivative sublevel bound** (quotient form): for every $n \ge 1$,
every $P \in \Pi_n(D^+)$, and every $\alpha > 0$,
$m\{x \in [-1, 1] : \|P'(x) / (n P(x))\| \le \alpha\} < 15\pi\alpha$. -/
theorem volume_Icc_norm_logDeriv_le_lt_fifteen_pi {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ upperHalfDiskZeroClass n) {α : ℝ} (hα : 0 < α) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} <
      ENNReal.ofReal (15 * Real.pi * α) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass (by simpa using hP)
  have hsub :
      {x ∈ Set.Icc (-1 : ℝ) 1 |
          ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} ⊆
        {x ∈ Set.Icc (-1 : ℝ) 1 | P.eval (x : ℂ) ≠ 0 ∧
            ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} ∪
          {x : ℝ | P.eval (x : ℂ) = 0} := fun x hx ↦
    if h0 : P.eval (x : ℂ) = 0 then Or.inr h0 else Or.inl ⟨hx.1, h0, hx.2⟩
  calc
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α}
      ≤ volume {x ∈ Set.Icc (-1 : ℝ) 1 | P.eval (x : ℂ) ≠ 0 ∧
            ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} +
          volume {x : ℝ | P.eval (x : ℂ) = 0} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = volume {x ∈ Set.Icc (-1 : ℝ) 1 | P.eval (x : ℂ) ≠ 0 ∧
            ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} := by
      rw [volume_setOf_eval_ofReal_eq_zero hP0, add_zero]
    _ < ENNReal.ofReal (15 * Real.pi * α) :=
      volume_Icc_ne_zero_norm_logDeriv_le_lt_fifteen_pi hn hP hα

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_lt_exp one_ne_zero

/-- **Govorov–Lapenko logarithmic-derivative sublevel bound** ($70 e \alpha$ quotient form): for
every $n \ge 1$, every $P \in \Pi_n(D^+)$, and every $\alpha > 0$,
$m\{x \in [-1, 1] : \|P'(x) / (n P(x))\| \le \alpha\} < 70 e \alpha$. -/
theorem volume_Icc_norm_logDeriv_le_lt_seventy_exp {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ upperHalfDiskZeroClass n) {α : ℝ} (hα : 0 < α) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖P.derivative.eval (x : ℂ) / ((n : ℂ) * P.eval (x : ℂ))‖ ≤ α} <
      ENNReal.ofReal (70 * Real.exp 1 * α) :=
  (volume_Icc_norm_logDeriv_le_lt_fifteen_pi hn hP hα).trans
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by nlinarith [Real.pi_lt_four, two_lt_exp_one, hα]))

/-- **Govorov–Lapenko logarithmic-derivative sublevel bound** (cleared-denominator $15\pi\alpha$
form): for every $n \ge 1$, every $P \in \Pi_n(D^+)$, and every $\alpha > 0$,
$m\{x \in [-1, 1] : \|P'(x)\| \le \alpha n \|P(x)\|\} < 15\pi\alpha$. -/
theorem volume_Icc_norm_derivative_le_lt_fifteen_pi {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ upperHalfDiskZeroClass n) {α : ℝ} (hα : 0 < α) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖P.derivative.eval (x : ℂ)‖ ≤ α * (n : ℝ) * ‖P.eval (x : ℂ)‖} <
      ENNReal.ofReal (15 * Real.pi * α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (measure_mono ?_).trans_lt (volume_Icc_norm_logDeriv_le_lt_fifteen_pi hn hP hα)
  intro x hx
  refine ⟨hx.1, ?_⟩
  by_cases h0 : P.eval (x : ℂ) = 0
  · simp [h0, hα.le]
  · rw [norm_div, norm_mul, Complex.norm_natCast,
      div_le_iff₀ (mul_pos hn_pos (norm_pos_iff.mpr h0))]
    linarith [hx.2]

/-- **Govorov–Lapenko logarithmic-derivative sublevel bound** (cleared-denominator $70 e \alpha$
form): for every $n \ge 1$, every $P \in \Pi_n(D^+)$, and every $\alpha > 0$,
$m\{x \in [-1, 1] : \|P'(x)\| \le \alpha n \|P(x)\|\} < 70 e \alpha$. -/
theorem volume_Icc_norm_derivative_le_lt_seventy_exp {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ upperHalfDiskZeroClass n) {α : ℝ} (hα : 0 < α) :
    volume {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖P.derivative.eval (x : ℂ)‖ ≤ α * (n : ℝ) * ‖P.eval (x : ℂ)‖} <
      ENNReal.ofReal (70 * Real.exp 1 * α) :=
  (volume_Icc_norm_derivative_le_lt_fifteen_pi hn hP hα).trans
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by nlinarith [Real.pi_lt_four, two_lt_exp_one, hα]))

/-! ### Universal Derivative Floor for Unit-Disk-Rooted Polynomials -/

/-- **Universal derivative floor on $\Pi_n(\overline{\mathbb{D}})$**: for every $n \ge 1$ and every
degree-$n$ complex polynomial $P$ all of whose complex roots lie in the closed unit disk
`Metric.closedBall 0 1`, one has
$\frac{1}{3}\|P\|_{L^\infty[-1, 1]} \le \|P'\|_{L^\infty[-1, 1]}$. -/
theorem lpNorm_Icc_top_le_three_mul_derivative_of_closedBall {n : ℕ} (hn : 1 ≤ n) {P : ℂ[X]}
    (hP : P ∈ restrictedZeroClass n (Metric.closedBall (0 : ℂ) 1)) :
    (1 / 3 : ℝ) * lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ≤
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP
  obtain ⟨c, z, _, hz, hP_eq⟩ := exists_fin_roots_of_mem_restrictedZeroClass hP
  have hcont : ContinuousOn (fun x : ℝ ↦ P.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (P.continuous.comp Complex.continuous_ofReal).continuousOn
  have hcont' : ContinuousOn (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (P.derivative.continuous.comp Complex.continuous_ofReal).continuousOn
  let M := lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let M' := lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
    (volume.restrict (Set.Icc (-1 : ℝ) 1))
  have hM_pos : 0 < M := lpNorm_eval_Icc_pos (by norm_num) ENNReal.top_ne_zero hP0
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hball : ∀ k : Fin n, (z k).re ^ 2 + (z k).im ^ 2 ≤ 1 := fun k ↦ by
    have hk : ‖z k‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz k
    simpa [one_pow] using re_sq_add_im_sq_le_sq hk
  by_cases h1 : (2 / 3 : ℝ) * M ≤ ‖P.eval ((1 : ℝ) : ℂ)‖
  · have hev1 : P.eval ((1 : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hne : ∀ k : Fin n, ((1 : ℝ) : ℂ) - z k ≠ 0 :=
      sub_root_ne_zero_of_eval_ne_zero hP_eq hev1
    have hre_sum : (1 / 2 : ℝ) ≤ (∑ k : Fin n, (((1 : ℝ) : ℂ) - z k)⁻¹).re := by
      rw [Complex.re_sum]
      calc
        (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) := by linarith
        _ = ∑ _k : Fin n, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ k : Fin n, ((((1 : ℝ) : ℂ) - z k)⁻¹).re := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hns : 0 < Complex.normSq (((1 : ℝ) : ℂ) - z k) := Complex.normSq_pos.mpr (hne k)
          rw [Complex.inv_re, le_div_iff₀ hns, Complex.normSq_apply]
          simp only [Complex.ofReal_one, Complex.sub_re, Complex.one_re, Complex.sub_im,
            Complex.one_im, zero_sub]
          nlinarith [hball k]
    have hnorm_sum : (1 / 2 : ℝ) ≤ ‖∑ k : Fin n, (((1 : ℝ) : ℂ) - z k)⁻¹‖ :=
      hre_sum.trans (Complex.re_le_norm _)
    have hle := norm_le_lpNorm_restrict_Icc_top (by norm_num) hcont' (by norm_num : (1 : ℝ) ∈ _)
    rw [eval_derivative_eq_eval_mul_sum_inv hP_eq hev1, norm_mul] at hle
    change (1 / 3 : ℝ) * M ≤ M'
    nlinarith [norm_nonneg (P.eval ((1 : ℝ) : ℂ))]
  · by_cases hm1 : (2 / 3 : ℝ) * M ≤ ‖P.eval ((-1 : ℝ) : ℂ)‖
    · have hevm1 : P.eval ((-1 : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
      have hne : ∀ k : Fin n, ((-1 : ℝ) : ℂ) - z k ≠ 0 :=
        sub_root_ne_zero_of_eval_ne_zero hP_eq hevm1
      have hre_sum : (1 / 2 : ℝ) ≤ -(∑ k : Fin n, (((-1 : ℝ) : ℂ) - z k)⁻¹).re := by
        rw [Complex.re_sum, ← Finset.sum_neg_distrib]
        calc
          (1 / 2 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) := by linarith
          _ = ∑ _k : Fin n, (1 / 2 : ℝ) := by simp
          _ ≤ ∑ k : Fin n, -((((-1 : ℝ) : ℂ) - z k)⁻¹).re := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hns : 0 < Complex.normSq (((-1 : ℝ) : ℂ) - z k) := Complex.normSq_pos.mpr (hne k)
            rw [Complex.inv_re, ← neg_div, le_div_iff₀ hns, Complex.normSq_apply]
            simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.sub_re, Complex.neg_re,
              Complex.one_re, Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, zero_sub]
            nlinarith [hball k]
      have hnorm_sum : (1 / 2 : ℝ) ≤ ‖∑ k : Fin n, (((-1 : ℝ) : ℂ) - z k)⁻¹‖ :=
        hre_sum.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
      have hle := norm_le_lpNorm_restrict_Icc_top (by norm_num) hcont'
        (by norm_num : (-1 : ℝ) ∈ _)
      rw [eval_derivative_eq_eval_mul_sum_inv hP_eq hevm1, norm_mul] at hle
      change (1 / 3 : ℝ) * M ≤ M'
      nlinarith [norm_nonneg (P.eval ((-1 : ℝ) : ℂ))]
    · push Not at h1 hm1
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_Icc_norm_eq_lpNorm_top (by norm_num) hcont
      have hx₀_M : ‖P.eval (x₀ : ℂ)‖ = M := hx₀_eq
      have hM'_nonneg : 0 ≤ M' := lpNorm_nonneg
      by_cases hx₀_nonneg : 0 ≤ x₀
      · have hmvt := norm_eval_sub_le_lpNorm_derivative_mul P (by norm_num : (1 : ℝ) ∈ _) hx₀
        have habs : |x₀ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
        have htri : M - ‖P.eval ((1 : ℝ) : ℂ)‖ ≤ ‖P.eval (x₀ : ℂ) - P.eval ((1 : ℝ) : ℂ)‖ := by
          rw [← hx₀_M]; exact norm_sub_norm_le _ _
        change (1 / 3 : ℝ) * M ≤ M'
        linarith [mul_le_mul_of_nonneg_left habs hM'_nonneg]
      · have hmvt := norm_eval_sub_le_lpNorm_derivative_mul P (by norm_num : (-1 : ℝ) ∈ _) hx₀
        have habs : |x₀ - (-1)| ≤ 1 := abs_le.mpr ⟨by linarith [hx₀.1], by linarith⟩
        have htri : M - ‖P.eval ((-1 : ℝ) : ℂ)‖ ≤
            ‖P.eval (x₀ : ℂ) - P.eval ((-1 : ℝ) : ℂ)‖ := by
          rw [← hx₀_M]; exact norm_sub_norm_le _ _
        change (1 / 3 : ℝ) * M ≤ M'
        linarith [mul_le_mul_of_nonneg_left habs hM'_nonneg]

/-! ### Komarov's Half-Disk Reverse Markov Inequality and Sharpness -/

/-- Komarov's explicit half-disk reverse Markov constant $2 / (3\sqrt{210 e})$. -/
noncomputable def komarovHalfDiskConst : ℝ :=
  2 / (3 * √(210 * Real.exp 1))

/-- Unfolding equation for `Polynomial.komarovHalfDiskConst`. -/
theorem komarovHalfDiskConst_def : komarovHalfDiskConst = 2 / (3 * √(210 * Real.exp 1)) := rfl

/-- Komarov's half-disk constant `Polynomial.komarovHalfDiskConst` is strictly positive. -/
theorem komarovHalfDiskConst_pos : 0 < komarovHalfDiskConst := by
  rw [komarovHalfDiskConst_def]
  positivity

/-- **Komarov's half-disk reverse Markov inequality** (sharp $\sqrt{2 / (135\pi)}$ constant): for
every $n \ge 1$ and every $P \in \Pi_n(D^+)$,
$\sqrt{2 / (135\pi)}\,\sqrt{n}\,\|P\|_{L^\infty[-1, 1]} < \|P'\|_{L^\infty[-1, 1]}$. -/
theorem lpNorm_derivative_Icc_top_gt_of_mem_upperHalfDiskZeroClass_pi {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ upperHalfDiskZeroClass n) :
    √(2 / (135 * Real.pi)) * √(n : ℝ) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hP_ball : P ∈ restrictedZeroClass n (Metric.closedBall (0 : ℂ) 1) :=
    upperHalfDiskZeroClass_subset_closedBall n hP
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP_ball
  have hcont : ContinuousOn (fun x : ℝ ↦ P.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (P.continuous.comp Complex.continuous_ofReal).continuousOn
  have hcont' : ContinuousOn (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
    (P.derivative.continuous.comp Complex.continuous_ofReal).continuousOn
  let L₀ := lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let L₁ := lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
    (volume.restrict (Set.Icc (-1 : ℝ) 1))
  have hL₀_pos : 0 < L₀ := lpNorm_eval_Icc_pos (by norm_num) ENNReal.top_ne_zero hP0
  have hfloor : (1 / 3 : ℝ) * L₀ ≤ L₁ :=
    lpNorm_Icc_top_le_three_mul_derivative_of_closedBall hn hP_ball
  have hL₁_pos : 0 < L₁ := by linarith
  let M := L₁ / L₀
  have hM_ge : (1 / 3 : ℝ) ≤ M := (le_div_iff₀ hL₀_pos).mpr hfloor
  have hM_pos : 0 < M := by linarith
  have hL₁_eq : L₁ = M * L₀ := (div_mul_cancel₀ L₁ hL₀_pos.ne').symm
  let h := (3 * M)⁻¹
  have hh_pos : 0 < h := by positivity
  have hh_le_one : h ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := exists_mem_Icc_norm_eq_lpNorm_top (by norm_num) hcont
  have hx₀_L₀ : ‖P.eval (x₀ : ℂ)‖ = L₀ := hx₀_eq
  let a : ℝ := if x₀ ≤ 0 then x₀ else x₀ - h
  let b : ℝ := if x₀ ≤ 0 then x₀ + h else x₀
  have hab_len : b - a = h := by by_cases hx0 : x₀ ≤ 0 <;> simp [a, b, hx0]
  have hJ_sub_Icc : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ by
    by_cases hx0 : x₀ ≤ 0 <;> simp only [a, b, hx0, ↓reduceIte, Set.mem_Icc] at hx
    · exact ⟨by linarith [hx₀.1], by linarith⟩
    · exact ⟨by linarith, by linarith [hx₀.2]⟩
  have hJ_dist : ∀ x ∈ Set.Icc a b, |x - x₀| ≤ h := fun x hx ↦ by
    by_cases hx0 : x₀ ≤ 0 <;> simp only [a, b, hx0, ↓reduceIte, Set.mem_Icc] at hx <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let α := 3 * M / (2 * (n : ℝ))
  have hα_pos : 0 < α := by positivity
  have hJ_sub_sublevel :
      Set.Icc a b ⊆ {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖P.derivative.eval (x : ℂ)‖ ≤ α * (n : ℝ) * ‖P.eval (x : ℂ)‖} := fun x hx ↦ by
    have hxIcc := hJ_sub_Icc hx
    refine ⟨hxIcc, ?_⟩
    have hmvt := norm_eval_sub_le_lpNorm_derivative_mul P hx₀ hxIcc
    have htri : L₀ - ‖P.eval (x : ℂ)‖ ≤ ‖P.eval (x : ℂ) - P.eval (x₀ : ℂ)‖ := by
      rw [← hx₀_L₀, norm_sub_rev]; exact norm_sub_norm_le _ _
    have hstep : L₁ * |x - x₀| ≤ (1 / 3 : ℝ) * L₀ := by
      calc
        L₁ * |x - x₀| ≤ L₁ * h := mul_le_mul_of_nonneg_left (hJ_dist x hx) hL₁_pos.le
        _ = M * L₀ * (3 * M)⁻¹ := by rw [hL₁_eq]
        _ = (1 / 3 : ℝ) * L₀ := by field_simp [hM_pos.ne']
    have hPx_ge : (2 / 3 : ℝ) * L₀ ≤ ‖P.eval (x : ℂ)‖ := by linarith
    have hP'x_le : ‖P.derivative.eval (x : ℂ)‖ ≤ M * L₀ :=
      hL₁_eq ▸ norm_le_lpNorm_restrict_Icc_top (by norm_num) hcont' hxIcc
    have hαn : α * (n : ℝ) = 3 * M / 2 := by simp only [α]; field_simp [hn_pos.ne']
    rw [hαn]; nlinarith
  have hvol_lt : ENNReal.ofReal h < ENNReal.ofReal (15 * Real.pi * α) :=
    (by rw [Real.volume_Icc, hab_len] : ENNReal.ofReal h = volume (Set.Icc a b)).trans_le
      (measure_mono hJ_sub_sublevel) |>.trans_lt
      (volume_Icc_norm_derivative_le_lt_fifteen_pi hn hP hα_pos)
  have hh_lt : h < 15 * Real.pi * α :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hvol_lt
  have hsq_lt : (2 / (135 * Real.pi)) * (n : ℝ) * L₀ ^ 2 < L₁ ^ 2 := by
    have h1 : (3 * M)⁻¹ < 15 * Real.pi * (3 * M / (2 * (n : ℝ))) := hh_lt
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at h1
    have h1' : 1 < 3 * M * (15 * Real.pi * (3 * M / (2 * (n : ℝ)))) := by linarith
    have h2 := lt_mul_of_one_lt_right (by positivity : 0 < 2 * (n : ℝ)) h1'
    have hsimp : 2 * (n : ℝ) * (3 * M * (15 * Real.pi * (3 * M / (2 * (n : ℝ))))) =
        135 * Real.pi * M ^ 2 := by field_simp [hn_pos.ne']; ring
    have hdiv : (2 / (135 * Real.pi)) * (n : ℝ) < M ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
    rw [hL₁_eq, mul_pow]
    exact mul_lt_mul_of_pos_right hdiv (sq_pos_of_pos hL₀_pos)
  have hsqrt := Real.sqrt_lt_sqrt (by positivity) hsq_lt
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq hL₀_pos.le, Real.sqrt_sq hL₁_pos.le] at hsqrt

/-- **Komarov's half-disk reverse Markov inequality**: for every $n \ge 1$ and every
$P \in \Pi_n(D^+)$,
$\frac{2}{3\sqrt{210 e}}\,\sqrt{n}\,\|P\|_{L^\infty[-1, 1]} < \|P'\|_{L^\infty[-1, 1]}$. -/
theorem lpNorm_derivative_Icc_top_gt_of_mem_upperHalfDiskZeroClass {n : ℕ} (hn : 1 ≤ n)
    {P : ℂ[X]} (hP : P ∈ upperHalfDiskZeroClass n) :
    komarovHalfDiskConst * √(n : ℝ) *
        lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) ⊤ (volume.restrict (Set.Icc (-1 : ℝ) 1)) <
      lpNorm (fun x : ℝ ↦ P.derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass (by simpa using hP)
  have hL₀_pos := lpNorm_eval_Icc_pos (by norm_num : (-1 : ℝ) < 1) ENNReal.top_ne_zero hP0
  have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hconst_lt : komarovHalfDiskConst < √(2 / (135 * Real.pi)) := by
    have hpos_e : (0 : ℝ) < 210 * Real.exp 1 := by positivity
    have hsq_eq : komarovHalfDiskConst ^ 2 = 2 / (945 * Real.exp 1) := by
      rw [komarovHalfDiskConst_def, div_pow, mul_pow, Real.sq_sqrt hpos_e.le]
      field_simp [hpos_e.ne']; ring
    have hfrac_lt : 2 / (945 * Real.exp 1) < 2 / (135 * Real.pi) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_lt_four, two_lt_exp_one]
    rw [← Real.sqrt_sq komarovHalfDiskConst_pos.le, hsq_eq]
    exact Real.sqrt_lt_sqrt (by positivity) hfrac_lt
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hconst_lt hn_pos) hL₀_pos).trans
    (lpNorm_derivative_Icc_top_gt_of_mem_upperHalfDiskZeroClass_pi hn hP)

/-- For every $n \in \mathbb{N}$, the polynomial $(X - i)^n$ belongs to $\Pi_n(D^+)$. -/
theorem X_sub_I_pow_mem_upperHalfDiskZeroClass (n : ℕ) :
    (X - C Complex.I) ^ n ∈ upperHalfDiskZeroClass n := by
  rw [mem_upperHalfDiskZeroClass]
  refine ⟨by rw [degree_pow, degree_X_sub_C, nsmul_one], fun z hz ↦ ?_⟩
  have hne : (X - C Complex.I) ^ n ≠ 0 := pow_ne_zero n (X_sub_C_ne_zero Complex.I)
  rw [mem_rootSet_of_ne hne, coe_aeval_eq_eval, eval_pow, eval_sub, eval_X, eval_C] at hz
  rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)]
  simp [Complex.mem_closedUpperHalfDisk]

/-- For every $n \ge 1$, the polynomial $(X - i)^n$ has non-real root $i$ and therefore does not
belong to $\Pi_n$. -/
theorem X_sub_I_pow_notMem_unitIntervalZeroClass {n : ℕ} (hn : 1 ≤ n) :
    (X - C Complex.I) ^ n ∉ unitIntervalZeroClass n := by
  intro hmem
  rw [mem_unitIntervalZeroClass] at hmem
  have hne : (X - C Complex.I) ^ n ≠ 0 := pow_ne_zero n (X_sub_C_ne_zero Complex.I)
  have hI_mem : Complex.I ∈ ((X - C Complex.I) ^ n).rootSet ℂ := by
    rw [mem_rootSet_of_ne hne, coe_aeval_eq_eval, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (by omega)]
  obtain ⟨x, _, hx_eq⟩ := hmem.2 hI_mem
  simpa using congr_arg Complex.im hx_eq

/-- Without a bounded-zero hypothesis, for every $R > 1$ the degree-$1$ real-rooted polynomial
$P_R(X) = X - R$ has uniform derivative-to-norm ratio
$\|P_R'\|_{L^\infty[-1, 1]} / \|P_R\|_{L^\infty[-1, 1]} = (R + 1)^{-1}$, which tends to $0$ as
$R \to \infty$. -/
theorem lpNorm_derivative_div_lpNorm_X_sub_C_eq {R : ℝ} (hR : 1 < R) :
    lpNorm (fun x : ℝ ↦ (X - C (R : ℂ)).derivative.eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) /
      lpNorm (fun x : ℝ ↦ (X - C (R : ℂ)).eval (x : ℂ)) ⊤
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) = (R + 1)⁻¹ := by
  have hnum : lpNorm (fun x : ℝ ↦ (X - C (R : ℂ)).derivative.eval (x : ℂ)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) = 1 := by
    have hcont1 : ContinuousOn (fun x : ℝ ↦ (X - C (R : ℂ)).derivative.eval (x : ℂ))
        (Set.Icc (-1 : ℝ) 1) := by
      simp only [derivative_X_sub_C, eval_one]; exact continuousOn_const
    rw [lpNorm_restrict_Icc_top_eq_sSup (by norm_num) hcont1]
    simp only [derivative_X_sub_C, eval_one, norm_one]
    rw [(Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)).image_const]
    exact csSup_singleton 1
  have hden : lpNorm (fun x : ℝ ↦ (X - C (R : ℂ)).eval (x : ℂ)) ⊤
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) = R + 1 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (X - C (R : ℂ)).eval (x : ℂ)) (Set.Icc (-1 : ℝ) 1) :=
      ((X - C (R : ℂ)).continuous.comp Complex.continuous_ofReal).continuousOn
    rw [lpNorm_restrict_Icc_top_eq_sSup (by norm_num) hcont]
    have hnorm_eq : ∀ x : ℝ, ‖(X - C (R : ℂ)).eval (x : ℂ)‖ = |x - R| := fun x ↦ by
      simp [← Complex.ofReal_sub, Complex.norm_real]
    refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hnorm_eq, abs_of_neg (by linarith [hx.2])]
      linarith [hx.1]
    · refine le_csSup (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove
        ⟨-1, by norm_num, ?_⟩
      dsimp only; rw [hnorm_eq, abs_of_neg (by linarith)]; ring
  rw [hnum, hden, one_div]

end Polynomial
