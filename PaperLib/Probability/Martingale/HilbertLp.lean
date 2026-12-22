module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Hilbert-Space $L^p$ Martingale Inequalities ($1 < p \le 2$)

This module establishes Biggins' Hilbert-space analogue of the von Bahr–Esseen $L^p$ martingale
inequality for exponents $1 < p \le 2$ under standard Lean axioms, together with complex-valued
specializations and a finite-product Rademacher counterexample demonstrating sharpness of the
exponent threshold $p \le 2$:

1. **Pointwise inner-product power inequality**: for every real inner product space $E$, exponent
   $p \in [1, 2]$, and vectors $u, v \in E$,
   $\|u + v\|^p \le \|u\|^p + \psi_p(u, v) + 2^p \|v\|^p$, where
   $\psi_p(u, v) = p \|u\|^{p - 2} \langle u, v \rangle$ for $u \ne 0$ and $\psi_p(0, v) = 0$.
2. **Conditional and unconditional $L^p$ martingale increment bounds**: for $1 < p \le 2$ and any
   step-by-step or global martingale $(M_k)$ in a real Hilbert space $E$ (in particular
   $E = \mathbb{C}$),
   $\mathbb{E}[\|M_{n + j} - M_n\|^p \mid \mathcal{G}_n] \le
   2^p \sum_{k = 0}^{j - 1} \mathbb{E}[\|M_{n + k + 1} - M_{n + k}\|^p \mid \mathcal{G}_n]$
   almost surely, and similarly for unconditional expectations.
3. **Sharpness at $p = 4$**: on the uniform product space `Fin 7 → Bool`, the partial sums of $7$
   independent symmetric Rademacher increments satisfy
   $\mathbb{E}[|M_7 - M_0|^4] = 133 > 112 = 2^4 \sum_{k = 0}^{6} \mathbb{E}[|M_{k + 1} - M_k|^4]$.

## Main declarations

* `ProbabilityTheory.innerProduct_norm_add_rpow_le`: pointwise Hilbert-space inequality
  $\|u + v\|^p \le \|u\|^p + \psi_p(u, v) + 2^p \|v\|^p$ for $1 \le p \le 2$.
* `ProbabilityTheory.condExp_hilbert_martingale_sub_rpow_le`,
  `ProbabilityTheory.integral_hilbert_martingale_sub_rpow_le`: conditional and unconditional
  $L^p$ ($1 < p \le 2$) bounds for step-by-step Hilbert-space martingales on $[n, n + j]$.
* `ProbabilityTheory.condExp_martingale_sub_rpow_le`,
  `ProbabilityTheory.integral_martingale_sub_rpow_le`: conditional and unconditional $L^p$
  ($1 < p \le 2$) bounds for global Hilbert-space martingales.
* `ProbabilityTheory.condExp_complex_martingale_sub_rpow_le`,
  `ProbabilityTheory.integral_complex_martingale_sub_rpow_le`: specializations to complex-valued
  martingales on $[n, n + j]$.
* `ProbabilityTheory.exists_rademacher_martingale_rpow_four_counterexample`: $p = 4$ Rademacher
  sharpness witness on `Fin 7 → Bool`.

## References

* Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  arXiv:2607.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise Hilbert-space power inequality -/

section PointwiseInequality

private lemma one_add_mul_two_rpow_le {p : ℝ} (hp₁ : 1 ≤ p) :
    1 + p * (2 : ℝ) ^ (1 - p) ≤ (2 : ℝ) ^ p := by
  have h_exp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)] : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2))
      (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.exp_zero] at h1
    linarith
  have h_log2 : 1 ≤ 2 * Real.log 2 := by
    rw [← Real.exp_le_exp, two_mul, Real.exp_add, Real.exp_log two_pos]
    calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
      _ ≤ 2 * 2 := mul_le_mul h_exp_half h_exp_half (Real.exp_pos _).le zero_le_two
  set x : ℝ := p - 1
  set y : ℝ := (2 : ℝ) ^ x
  have hy1 : 1 ≤ y := Real.one_le_rpow one_le_two (sub_nonneg.mpr hp₁)
  have hy_exp : 1 + x * Real.log 2 ≤ y := by
    have heq : y = Real.exp (x * Real.log 2) := by
      dsimp [y]; rw [Real.rpow_def_of_pos two_pos, mul_comm]
    rw [heq]; linarith [Real.add_one_le_exp (x * Real.log 2)]
  have hquad : p ≤ y * (2 * y - 1) := by
    have hx : 0 ≤ x := sub_nonneg.mpr hp₁
    calc p = 1 + 1 * x := by simp [x]
      _ ≤ 1 + (2 * Real.log 2) * x := by gcongr
      _ ≤ 2 * y - 1 := by linarith
      _ ≤ y * (2 * y - 1) := le_mul_of_one_le_left (by linarith) hy1
  have h1 : (2 : ℝ) ^ (1 - p) * y = 1 := by
    dsimp [y, x]
    rw [← Real.rpow_add two_pos, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
  have h2 : (2 : ℝ) ^ p * y = 2 * y ^ 2 := by
    dsimp [y, x]
    rw [sq, ← mul_assoc, ← Real.rpow_add two_pos,
      ← Real.rpow_one_add' zero_le_two (by linarith : 1 + (p - 1) ≠ 0),
      ← Real.rpow_add two_pos]
    congr 1; ring
  exact le_of_mul_le_mul_right (by
    calc (1 + p * (2 : ℝ) ^ (1 - p)) * y = y + p * ((2 : ℝ) ^ (1 - p) * y) := by ring
      _ = y + p := by rw [h1, mul_one]
      _ ≤ 2 * y ^ 2 := by nlinarith
      _ = (2 : ℝ) ^ p * y := h2.symm) (zero_lt_one.trans_le hy1)

private lemma unit_quad_rpow_le {p r t : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hr : 0 < r)
    (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) :
    (1 + 2 * r * t + r ^ 2) ^ (p / 2) ≤ 1 + p * r * t + (2 : ℝ) ^ p * r ^ p := by
  let Q : ℝ → ℝ := fun s ↦ 1 + 2 * r * s + r ^ 2
  let f : ℝ → ℝ := fun s ↦ Q s ^ (p / 2) - 1 - p * r * s
  have hQ_pos : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < Q s := fun s hs ↦ by
    dsimp [Q]; nlinarith [sq_nonneg (1 - r), hs.1]
  have hf_cont : Continuous f := by
    have hQc : Continuous Q :=
      (continuous_const.add (continuous_const.mul continuous_id)).add continuous_const
    exact ((hQc.rpow_const fun _ ↦ Or.inr (by positivity)).sub continuous_const).sub
      (continuous_const.mul continuous_id)
  have hf_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (p * r * (Q s ^ (p / 2 - 1) - 1)) s :=
    fun s hs ↦ by
      have hdQ : HasDerivAt Q (2 * r) s := by
        simpa only [mul_one, add_zero] using
          (((hasDerivAt_id' s).const_mul (2 * r)).const_add (1 : ℝ)).add_const (r ^ 2)
      have hd1 : HasDerivAt (fun x ↦ Q x ^ (p / 2)) (p / 2 * Q s ^ (p / 2 - 1) * (2 * r)) s :=
        (Real.hasDerivAt_rpow_const (Or.inl (hQ_pos s hs).ne')).comp s hdQ
      have hd2 : HasDerivAt (fun x ↦ p * r * x) (p * r) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (p * r)
      convert (hd1.sub_const (1 : ℝ)).fun_sub hd2 using 1; ring
  have hexp : p / 2 - 1 ≤ 0 := by linarith
  have hft : f t ≤ (2 : ℝ) ^ p * r ^ p := by
    rcases le_or_gt r 2 with hr2 | hr2
    · set t₀ : ℝ := -r / 2
      have ht₀_lo : -1 ≤ t₀ := by dsimp [t₀]; linarith
      have ht₀_hi : t₀ ≤ 1 := by dsimp [t₀]; linarith
      have h_inc : MonotoneOn f (Icc (-1) t₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (-1) t₀) hf_cont.continuousOn
        · rw [interior_Icc]
          exact fun s hs ↦ (hf_deriv s ⟨hs.1, hs.2.trans_le ht₀_hi⟩).differentiableAt
            |>.differentiableWithinAt
        · rw [interior_Icc]; intro s hs
          have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht₀_hi⟩
          rw [(hf_deriv s hs').deriv]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr
            (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hQ_pos s hs')
              (by dsimp [Q, t₀] at hs ⊢; nlinarith [hs.2]) hexp))
      have h_dec : AntitoneOn f (Icc t₀ 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ 1) hf_cont.continuousOn
        · rw [interior_Icc]
          exact fun s hs ↦ (hf_deriv s ⟨ht₀_lo.trans_lt hs.1, hs.2⟩).differentiableAt
            |>.differentiableWithinAt
        · rw [interior_Icc]; intro s hs
          have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨ht₀_lo.trans_lt hs.1, hs.2⟩
          rw [(hf_deriv s hs').deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
            (Real.rpow_le_one_of_one_le_of_nonpos
              (by dsimp [Q, t₀] at hs ⊢; nlinarith [hs.1]) hexp))
      have hmax : f t ≤ f t₀ := (le_total t t₀).elim
        (fun h ↦ h_inc ⟨ht₁, h⟩ ⟨ht₀_lo, le_rfl⟩ h)
        (fun h ↦ h_dec ⟨le_rfl, ht₀_hi⟩ ⟨h, ht₂⟩ h)
      have hft₀ : f t₀ = p / 2 * r ^ 2 := by
        dsimp [f, Q, t₀]
        rw [show 1 + 2 * r * (-r / 2) + r ^ 2 = 1 by ring, Real.one_rpow]; ring
      have hr_split : r ^ 2 = r ^ (2 - p) * r ^ p := by
        rw [← Real.rpow_add hr, show 2 - p + p = (2 : ℝ) by ring, Real.rpow_two]
      have h2_le : (2 : ℝ) ^ (2 - p) ≤ (2 : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hr_le : r ^ (2 - p) ≤ (2 : ℝ) ^ (2 - p) :=
        Real.rpow_le_rpow hr.le hr2 (by linarith)
      calc f t ≤ p / 2 * r ^ 2 := hft₀ ▸ hmax
        _ ≤ 1 * r ^ 2 := by gcongr; linarith
        _ = r ^ (2 - p) * r ^ p := by rw [one_mul, hr_split]
        _ ≤ (2 : ℝ) ^ (2 - p) * r ^ p := by gcongr
        _ ≤ (2 : ℝ) ^ p * r ^ p := by gcongr
    · have h_dec : AntitoneOn f (Icc (-1) 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (-1) 1) hf_cont.continuousOn
        · rw [interior_Icc]
          exact fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro s hs; rw [(hf_deriv s hs).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
            (Real.rpow_le_one_of_one_le_of_nonpos (by dsimp [Q]; nlinarith [hs.1]) hexp))
      have hr1_pos : 0 < r - 1 := by linarith
      have hfm1 : f (-1) = (r - 1) ^ p - 1 + p * r := by
        dsimp [f, Q]; rw [show 1 + 2 * r * (-1) + r ^ 2 = (r - 1) ^ 2 by ring,
          ← Real.rpow_natCast (r - 1) 2, ← Real.rpow_mul hr1_pos.le]
        push_cast; rw [mul_div_cancel₀ p two_ne_zero]; ring
      have hr1_le : (r - 1) ^ p ≤ r ^ p :=
        Real.rpow_le_rpow hr1_pos.le (by linarith) (by linarith)
      have hpr : p * r = p * r ^ (1 - p) * r ^ p := by
        have hs : r = r ^ (1 - p) * r ^ p := by
          nth_rw 1 [← Real.rpow_one r]
          rw [← Real.rpow_add hr, show 1 - p + p = (1 : ℝ) by ring]
        conv_lhs => rw [hs]
        ring
      have hr_1p : r ^ (1 - p) ≤ (2 : ℝ) ^ (1 - p) := by
        rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hr.le, Real.rpow_neg zero_le_two]
        exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
          (Real.rpow_le_rpow zero_le_two hr2.le (by linarith))
      calc f t ≤ (r - 1) ^ p - 1 + p * r := hfm1 ▸ h_dec ⟨le_rfl, by norm_num⟩ ⟨ht₁, ht₂⟩ ht₁
        _ ≤ r ^ p + p * r := by linarith
        _ = (1 + p * r ^ (1 - p)) * r ^ p := by rw [hpr]; ring
        _ ≤ (1 + p * (2 : ℝ) ^ (1 - p)) * r ^ p := by gcongr
        _ ≤ (2 : ℝ) ^ p * r ^ p := by gcongr; exact one_add_mul_two_rpow_le hp₁
  dsimp [f, Q] at hft; linarith

/-- Pointwise Hilbert-space inequality underlying Biggins' $L^p$ martingale bound: for every real
inner product space $E$, exponent $p \in [1, 2]$, and vectors $u, v \in E$,
$\|u + v\|^p \le \|u\|^p + \psi_p(u, v) + 2^p \|v\|^p$, where
$\psi_p(u, v) = p \|u\|^{p - 2} \langle u, v \rangle$ for $u \neq 0$ and $\psi_p(0, v) = 0$. -/
theorem innerProduct_norm_add_rpow_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (u v : E) :
    ‖u + v‖ ^ p ≤
      ‖u‖ ^ p + (@ite ℝ (u = 0) (Classical.propDecidable _) 0
        (p * ‖u‖ ^ (p - 2) * @inner ℝ E _ u v)) + (2 : ℝ) ^ p * ‖v‖ ^ p := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp₁
  by_cases hu : u = 0
  · subst hu; simp only [zero_add, norm_zero, Real.zero_rpow hp0.ne', ↓reduceIte]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg v) p)
      (Real.one_le_rpow one_le_two hp0.le)
  · simp only [hu, ↓reduceIte]
    by_cases hv : v = 0
    · subst hv; simp [Real.zero_rpow hp0.ne']
    · set a : ℝ := ‖u‖
      have ha : 0 < a := norm_pos_iff.mpr hu
      let u' : E := a⁻¹ • u
      let v' : E := a⁻¹ • v
      have hu'_norm : ‖u'‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
        exact inv_mul_cancel₀ ha.ne'
      set r : ℝ := ‖v'‖
      have hr : 0 < r := by
        dsimp [r, v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
        exact mul_pos (inv_pos.mpr ha) (norm_pos_iff.mpr hv)
      set t : ℝ := inner ℝ u' v' / r
      have hcs : |inner ℝ u' v'| ≤ r := by
        simpa only [hu'_norm, one_mul, r] using abs_real_inner_le_norm u' v'
      have ht : t ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, div_le_iff₀ hr, le_div_iff₀ hr]
        exact ⟨by linarith [(abs_le.mp hcs).1], by linarith [(abs_le.mp hcs).2]⟩
      have hrt : r * t = inner ℝ u' v' := mul_div_cancel₀ _ hr.ne'
      have hnorm_p : ‖u' + v'‖ ^ p = (1 + 2 * r * t + r ^ 2) ^ (p / 2) := by
        have hsq : ‖u' + v'‖ ^ 2 = 1 + 2 * r * t + r ^ 2 := by
          rw [norm_add_sq_real, hu'_norm, ← hrt]; ring
        rw [← hsq, ← Real.rpow_natCast ‖u' + v'‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        push_cast; rw [mul_div_cancel₀ p two_ne_zero]
      have hmul := mul_le_mul_of_nonneg_left (show ‖u' + v'‖ ^ p ≤ 1 + p * inner ℝ u' v' +
        (2 : ℝ) ^ p * ‖v'‖ ^ p by
          rw [hnorm_p, ← hrt, show p * (r * t) = p * r * t by ring]
          exact unit_quad_rpow_le hp₁ hp₂ hr ht.1 ht.2) (Real.rpow_nonneg ha.le p)
      have h_lhs : a ^ p * ‖u' + v'‖ ^ p = ‖u + v‖ ^ p := by
        rw [← Real.mul_rpow ha.le (norm_nonneg _), ← Real.norm_of_nonneg ha.le, ← norm_smul,
          smul_add, smul_inv_smul₀ ha.ne', smul_inv_smul₀ ha.ne']
      have h_mid : a ^ p * (p * inner ℝ u' v') = p * a ^ (p - 2) * inner ℝ u v := by
        have h_in : inner ℝ u' v' = a⁻¹ ^ 2 * inner ℝ u v := by
          simp only [u', v', real_inner_smul_left, real_inner_smul_right]; ring
        have ha_pow : a ^ p * a⁻¹ ^ 2 = a ^ (p - 2) := by
          rw [inv_pow, ← Real.rpow_natCast a 2, ← div_eq_mul_inv, ← Real.rpow_sub ha]
          push_cast; rfl
        rw [h_in]; calc a ^ p * (p * (a⁻¹ ^ 2 * inner ℝ u v))
            = p * (a ^ p * a⁻¹ ^ 2) * inner ℝ u v := by ring
          _ = p * a ^ (p - 2) * inner ℝ u v := by rw [ha_pow]
      have h_rhs : a ^ p * ((2 : ℝ) ^ p * ‖v'‖ ^ p) = (2 : ℝ) ^ p * ‖v‖ ^ p := by
        have hv_eq : a ^ p * ‖v'‖ ^ p = ‖v‖ ^ p := by
          rw [← Real.mul_rpow ha.le (norm_nonneg _), ← Real.norm_of_nonneg ha.le, ← norm_smul,
            smul_inv_smul₀ ha.ne']
        calc a ^ p * ((2 : ℝ) ^ p * ‖v'‖ ^ p)
            = (2 : ℝ) ^ p * (a ^ p * ‖v'‖ ^ p) := by ring
          _ = (2 : ℝ) ^ p * ‖v‖ ^ p := by rw [hv_eq]
      change ‖u + v‖ ^ p ≤ a ^ p + p * a ^ (p - 2) * inner ℝ u v + (2 : ℝ) ^ p * ‖v‖ ^ p
      linarith

end PointwiseInequality

/-! ### 2. Conditional and unconditional Hilbert-space $L^p$ martingale bounds -/

section MartingaleBounds

private def hilbertPsiVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (u : E) : E := (p * ‖u‖ ^ (p - 2)) • u

private lemma norm_hilbertPsiVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp₁ : 1 < p) (u : E) : ‖hilbertPsiVec p u‖ = p * ‖u‖ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hp1 : 0 < p - 1 := sub_pos.mpr hp₁
  dsimp [hilbertPsiVec]; by_cases hu : u = 0
  · simp [hu, Real.zero_rpow hp1.ne']
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hun.le _)),
      mul_assoc, ← Real.rpow_add_one hun.ne', show p - 2 + 1 = p - 1 by ring]

private lemma continuous_hilbertPsiVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp₁ : 1 < p) : Continuous (hilbertPsiVec (E := E) p) := by
  rw [continuous_iff_continuousAt]; intro u; by_cases hu : u = 0
  · subst hu; rw [Metric.continuousAt_iff]; intro ε hε
    have hp0 : 0 < p := zero_lt_one.trans hp₁
    have hp1 : 0 < p - 1 := sub_pos.mpr hp₁
    have hcont0 : ContinuousAt (fun t : ℝ ↦ p * |t| ^ (p - 1)) 0 :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le)).continuousAt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
    refine ⟨δ, hδ, fun v hv ↦ ?_⟩
    rw [dist_zero_right] at hv
    have hb := hδ_lt (show dist ‖v‖ 0 < δ by simpa [Real.dist_eq] using hv)
    rw [show p * |(0 : ℝ)| ^ (p - 1) = 0 by simp [Real.zero_rpow hp1.ne'], Real.dist_eq,
      sub_zero] at hb
    rw [show hilbertPsiVec p (0 : E) = 0 by simp [hilbertPsiVec], dist_zero_right,
      norm_hilbertPsiVec hp₁]
    simpa [abs_of_pos hp0, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _)] using hb
  · exact ((continuousAt_const.mul
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hu)))).smul
        continuousAt_id)

private lemma integrable_norm_rpow_of_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] {p : ℝ} (hp : 0 < p) {X : Ω → E}
    (hX : MemLp X (ENNReal.ofReal p) P) : Integrable (fun ω ↦ ‖X ω‖ ^ p) P := by
  refine ⟨(hX.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hX.aestronglyMeasurable).mp hX.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at hlt
  refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
  rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]

private lemma condExp_hilbert_step_rpow_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {U V : Ω → E} {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (hU_sm : StronglyMeasurable[m] U)
    (hU_lp : MemLp U (ENNReal.ofReal p) P) (hV_lp : MemLp V (ENNReal.ofReal p) P)
    (hV_mart : P[V | m] =ᵐ[P] 0) :
    P[fun ω ↦ ‖U ω + V ω‖ ^ p | m] ≤ᵐ[P]
      fun ω ↦ ‖U ω‖ ^ p + (2 : ℝ) ^ p * P[fun ω' ↦ ‖V ω'‖ ^ p | m] ω := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hp1 : 0 < p - 1 := sub_pos.mpr hp₁
  have hU_int := integrable_norm_rpow_of_memLp hp0 hU_lp
  have hV_int := integrable_norm_rpow_of_memLp hp0 hV_lp
  have hV_boch : Integrable V P := hV_lp.integrable (by rw [ENNReal.one_le_ofReal]; exact hp₁.le)
  have hpsi_lp : MemLp (fun ω ↦ hilbertPsiVec p (U ω)) (ENNReal.ofReal (p / (p - 1))) P := by
    set q : ℝ := p / (p - 1)
    have hq0 : 0 < q := div_pos hp0 hp1
    have h_asm :=
      (continuous_hilbertPsiVec hp₁).comp_aestronglyMeasurable hU_lp.aestronglyMeasurable
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top h_asm, ENNReal.toReal_ofReal hq0.le]
    have hU_lt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hU_lp.aestronglyMeasurable).mp hU_lp.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at hU_lt
    have hpt : ∀ ω, ‖hilbertPsiVec p (U ω)‖ₑ ^ q = ENNReal.ofReal (p ^ q) * ‖U ω‖ₑ ^ p :=
      fun ω ↦ by
        rw [← ofReal_norm, norm_hilbertPsiVec hp₁, ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg hp0.le (Real.rpow_nonneg (norm_nonneg _) _)) hq0.le,
          Real.mul_rpow hp0.le (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _),
          show (p - 1) * q = p by dsimp [q]; field_simp [hp1.ne'],
          ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    simp_rw [hpt]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU_lt
  let ψ : Ω → ℝ := fun ω ↦ inner ℝ (hilbertPsiVec p (U ω)) (V ω)
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := ⟨by
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos (div_pos hp0 hp1), ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr (div_pos hp0 hp1).le) (inv_nonneg.mpr hp0.le),
      show (p / (p - 1))⁻¹ + p⁻¹ = 1 by field_simp [hp0.ne', hp1.ne']; ring, ENNReal.ofReal_one]⟩
  have hψ_int : Integrable ψ P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hpsi_lp hV_lp)
  have hpull : P[ψ | m] =ᵐ[P] fun ω ↦ inner ℝ (hilbertPsiVec p (U ω)) (P[V | m] ω) :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
      ((continuous_hilbertPsiVec hp₁).comp_stronglyMeasurable hU_sm) hψ_int hV_boch
  have hψ_zero : P[ψ | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hV_mart] with ω hp hz
    rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]
  have hmono := condExp_mono (m := m) (integrable_norm_rpow_of_memLp hp0 (hU_lp.add hV_lp))
    ((hU_int.add hψ_int).add (hV_int.const_mul _)) (Filter.Eventually.of_forall fun ω ↦ by
      classical
      have hin : ψ ω = if U ω = 0 then 0 else p * ‖U ω‖ ^ (p - 2) * inner ℝ (U ω) (V ω) := by
        dsimp [ψ, hilbertPsiVec]; split_ifs with hu <;> simp [hu, real_inner_smul_left]
      simp only [Pi.add_apply, hin]
      exact innerProduct_norm_add_rpow_le hp₁.le hp₂ (U ω) (V ω))
  have hU_ce : P[fun ω ↦ ‖U ω‖ ^ p | m] = fun ω ↦ ‖U ω‖ ^ p :=
    condExp_of_stronglyMeasurable hm (hU_sm.norm.measurable.pow_const p).stronglyMeasurable hU_int
  have hsmul : P[fun ω ↦ (2 : ℝ) ^ p * ‖V ω‖ ^ p | m] =ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ p * P[fun ω' ↦ ‖V ω'‖ ^ p | m] ω :=
    condExp_smul ((2 : ℝ) ^ p) (fun ω ↦ ‖V ω‖ ^ p) m
  filter_upwards [hmono, condExp_add (hU_int.add hψ_int) (hV_int.const_mul ((2 : ℝ) ^ p)) m,
    condExp_add hU_int hψ_int m, hψ_zero, hsmul] with ω hm1 ha2 ha1 hz hs
  rw [ha2, Pi.add_apply, ha1, Pi.add_apply, hU_ce, hz, Pi.zero_apply, add_zero, hs] at hm1
  exact hm1

/-- Conditional Biggins $L^p$ inequality ($1 < p \le 2$) for a step-by-step martingale in a real
Hilbert space $E$ on an interval $[n, n + j]$. -/
theorem condExp_hilbert_martingale_sub_rpow_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → E} {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (n j : ℕ)
    (hLp : ∀ k ∈ Finset.Icc n (n + j),
      StronglyMeasurable[𝒢 k] (M k) ∧ MemLp (M k) (ENNReal.ofReal p) P)
    (hMart : ∀ k ∈ Finset.Ico n (n + j),
      P[fun ω ↦ M (k + 1) ω - M k ω | 𝒢 k] =ᵐ[P] 0) :
    P[fun ω ↦ ‖M (n + j) ω - M n ω‖ ^ p | 𝒢 n] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ p *
        ∑ k ∈ Finset.range j, P[fun ω' ↦ ‖M (n + k + 1) ω' - M (n + k) ω'‖ ^ p | 𝒢 n] ω := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  induction j with
  | zero =>
    simp only [add_zero, sub_self, norm_zero, Real.zero_rpow hp0.ne', Finset.range_zero,
      Finset.sum_empty, mul_zero]
    change P[(0 : Ω → ℝ) | 𝒢 n] ≤ᵐ[P] 0; rw [condExp_zero]
  | succ i ih =>
    have h_ih := ih (fun k hk ↦ hLp k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ _)⟩))
      (fun k hk ↦ hMart k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
        (Finset.mem_Ico.mp hk).2.trans_le (Nat.le_succ _)⟩))
    let U : Ω → E := fun ω ↦ M (n + i) ω - M n ω
    let V : Ω → E := fun ω ↦ M (n + i + 1) ω - M (n + i) ω
    have hn_m : n ∈ Finset.Icc n (n + (i + 1)) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hni_m : n + i ∈ Finset.Icc n (n + (i + 1)) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hni1_m : n + (i + 1) ∈ Finset.Icc n (n + (i + 1)) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hU_lp : MemLp U (ENNReal.ofReal p) P := (hLp _ hni_m).2.sub (hLp n hn_m).2
    have hV_lp : MemLp V (ENNReal.ofReal p) P := by
      have hV_eq : V = M (n + (i + 1)) - M (n + i) := by ext ω; simp [V, Nat.add_assoc]
      rw [hV_eq]; exact (hLp _ hni1_m).2.sub (hLp _ hni_m).2
    have hstep := condExp_hilbert_step_rpow_le (𝒢.le (n + i)) hp₁ hp₂
      ((hLp _ hni_m).1.sub ((hLp n hn_m).1.mono (𝒢.mono (by omega)))) hU_lp hV_lp
      (hMart (n + i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hUV_eq : (fun ω ↦ ‖M (n + (i + 1)) ω - M n ω‖ ^ p) = fun ω ↦ ‖U ω + V ω‖ ^ p := by
      ext ω; dsimp [U, V]; rw [show n + (i + 1) = n + i + 1 by omega, sub_add_sub_cancel']
    have hU_int := integrable_norm_rpow_of_memLp hp0 hU_lp
    have hce_V : Integrable (P[fun ω' ↦ ‖V ω'‖ ^ p | 𝒢 (n + i)]) P := integrable_condExp
    have hce_UV : Integrable (P[fun ω ↦ ‖U ω + V ω‖ ^ p | 𝒢 (n + i)]) P := integrable_condExp
    have hcond_smul : P[fun ω ↦ (2 : ℝ) ^ p * P[fun ω' ↦ ‖V ω'‖ ^ p | 𝒢 (n + i)] ω | 𝒢 n] =ᵐ[P]
        fun ω ↦ (2 : ℝ) ^ p * P[P[fun ω' ↦ ‖V ω'‖ ^ p | 𝒢 (n + i)] | 𝒢 n] ω :=
      condExp_smul ((2 : ℝ) ^ p) (P[fun ω' ↦ ‖V ω'‖ ^ p | 𝒢 (n + i)]) (𝒢 n)
    rw [hUV_eq]
    filter_upwards
      [(𝒢.condExp_condExp (μ := P) (fun ω ↦ ‖U ω + V ω‖ ^ p) (by omega : n ≤ n + i)).symm,
      condExp_mono (m := 𝒢 n) hce_UV (hU_int.add (hce_V.const_mul ((2 : ℝ) ^ p))) hstep,
      condExp_add hU_int (hce_V.const_mul ((2 : ℝ) ^ p)) (𝒢 n), hcond_smul,
      (𝒢.condExp_condExp (μ := P) (fun ω ↦ ‖V ω‖ ^ p) (by omega : n ≤ n + i)).symm, h_ih]
      with ω htl hcm hca hcs htv hi
    rw [htl, Finset.sum_range_succ, mul_add]
    calc P[P[fun ω ↦ ‖U ω + V ω‖ ^ p | 𝒢 (n + i)] | 𝒢 n] ω
        ≤ P[(fun ω ↦ ‖U ω‖ ^ p) +
            fun ω ↦ (2 : ℝ) ^ p * P[fun ω' ↦ ‖V ω'‖ ^ p | 𝒢 (n + i)] ω | 𝒢 n] ω := hcm
      _ = P[fun ω ↦ ‖U ω‖ ^ p | 𝒢 n] ω +
            (2 : ℝ) ^ p * P[fun ω' ↦ ‖V ω'‖ ^ p | 𝒢 n] ω := by
            rw [hca]; dsimp only [Pi.add_apply]; rw [hcs, htv]
      _ ≤ _ := add_le_add_left hi _

/-- Unconditional Biggins $L^p$ inequality ($1 < p \le 2$) for a step-by-step martingale in a real
Hilbert space $E$ on $[n, n + j]$. -/
theorem integral_hilbert_martingale_sub_rpow_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → E} {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (n j : ℕ)
    (hLp : ∀ k ∈ Finset.Icc n (n + j),
      StronglyMeasurable[𝒢 k] (M k) ∧ MemLp (M k) (ENNReal.ofReal p) P)
    (hMart : ∀ k ∈ Finset.Ico n (n + j),
      P[fun ω ↦ M (k + 1) ω - M k ω | 𝒢 k] =ᵐ[P] 0) :
    ∫ ω, ‖M (n + j) ω - M n ω‖ ^ p ∂P ≤
      (2 : ℝ) ^ p * ∑ k ∈ Finset.range j, ∫ ω, ‖M (n + k + 1) ω - M (n + k) ω‖ ^ p ∂P := by
  have hmono := integral_mono_ae integrable_condExp
    ((integrable_finsetSum _ fun _ _ ↦ integrable_condExp).const_mul _)
    (condExp_hilbert_martingale_sub_rpow_le hp₁ hp₂ n j hLp hMart)
  rw [integral_condExp (𝒢.le n), integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ integrable_condExp] at hmono
  exact hmono.trans_eq (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ integral_condExp (𝒢.le n)))

private lemma martingale_step_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M 𝒢 P) (k : ℕ) :
    P[fun ω ↦ M (k + 1) ω - M k ω | 𝒢 k] =ᵐ[P] 0 := by
  refine (condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (𝒢 k)).trans ?_
  filter_upwards [hM.condExp_ae_eq (Nat.le_succ k), (condExp_of_stronglyMeasurable (𝒢.le k)
    (hM.stronglyMeasurable k) (hM.integrable k)).eventuallyEq] with ω h1 h2
  simp [h1, h2]

/-- Conditional Biggins $L^p$ inequality ($1 < p \le 2$) for a global Hilbert-space martingale. -/
theorem condExp_martingale_sub_rpow_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → E} {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hM : Martingale M 𝒢 P) (hLp : ∀ k, MemLp (M k) (ENNReal.ofReal p) P) (n j : ℕ) :
    P[fun ω ↦ ‖M (n + j) ω - M n ω‖ ^ p | 𝒢 n] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ p *
        ∑ k ∈ Finset.range j, P[fun ω' ↦ ‖M (n + k + 1) ω' - M (n + k) ω'‖ ^ p | 𝒢 n] ω :=
  condExp_hilbert_martingale_sub_rpow_le hp₁ hp₂ n j
    (fun k _ ↦ ⟨hM.stronglyMeasurable k, hLp k⟩) (fun k _ ↦ martingale_step_zero hM k)

/-- Unconditional Biggins $L^p$ inequality ($1 < p \le 2$) for a global Hilbert-space martingale. -/
theorem integral_martingale_sub_rpow_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → E} {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2)
    (hM : Martingale M 𝒢 P) (hLp : ∀ k, MemLp (M k) (ENNReal.ofReal p) P) (n j : ℕ) :
    ∫ ω, ‖M (n + j) ω - M n ω‖ ^ p ∂P ≤
      (2 : ℝ) ^ p * ∑ k ∈ Finset.range j, ∫ ω, ‖M (n + k + 1) ω - M (n + k) ω‖ ^ p ∂P :=
  integral_hilbert_martingale_sub_rpow_le hp₁ hp₂ n j
    (fun k _ ↦ ⟨hM.stronglyMeasurable k, hLp k⟩) (fun k _ ↦ martingale_step_zero hM k)

/-- Conditional Biggins $L^p$ inequality ($1 < p \le 2$) for complex-valued step-by-step
martingales on $[n, n + j]$. -/
theorem condExp_complex_martingale_sub_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → ℂ} {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (n j : ℕ)
    (hLp : ∀ k ∈ Finset.Icc n (n + j),
      StronglyMeasurable[𝒢 k] (M k) ∧ MemLp (M k) (ENNReal.ofReal p) P)
    (hMart : ∀ k ∈ Finset.Ico n (n + j),
      P[fun ω ↦ M (k + 1) ω - M k ω | 𝒢 k] =ᵐ[P] 0) :
    P[fun ω ↦ ‖M (n + j) ω - M n ω‖ ^ p | 𝒢 n] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ p *
        ∑ k ∈ Finset.range j, P[fun ω' ↦ ‖M (n + k + 1) ω' - M (n + k) ω'‖ ^ p | 𝒢 n] ω :=
  condExp_hilbert_martingale_sub_rpow_le hp₁ hp₂ n j hLp hMart

/-- Unconditional Biggins $L^p$ inequality ($1 < p \le 2$) for complex-valued step-by-step
martingales on $[n, n + j]$. -/
theorem integral_complex_martingale_sub_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ} {M : ℕ → Ω → ℂ} {p : ℝ}
    (hp₁ : 1 < p) (hp₂ : p ≤ 2) (n j : ℕ)
    (hLp : ∀ k ∈ Finset.Icc n (n + j),
      StronglyMeasurable[𝒢 k] (M k) ∧ MemLp (M k) (ENNReal.ofReal p) P)
    (hMart : ∀ k ∈ Finset.Ico n (n + j),
      P[fun ω ↦ M (k + 1) ω - M k ω | 𝒢 k] =ᵐ[P] 0) :
    ∫ ω, ‖M (n + j) ω - M n ω‖ ^ p ∂P ≤
      (2 : ℝ) ^ p * ∑ k ∈ Finset.range j, ∫ ω, ‖M (n + k + 1) ω - M (n + k) ω‖ ^ p ∂P :=
  integral_hilbert_martingale_sub_rpow_le hp₁ hp₂ n j hLp hMart

end MartingaleBounds

/-! ### 3. Sharpness counterexample for $p = 4$ on `Fin 7 → Bool` -/

section SharpnessCounterexample

private lemma rademacher_fourth_moment_eq :
    ∀ n : ℕ,
      (∑ ω : Fin n → Bool,
        ((∑ i : Fin n, if ω i then (1 : ℝ) else -1) : ℝ) ^ 4) =
        ((3 * n ^ 2 - 2 * n : ℤ) : ℝ) * (2 : ℝ) ^ n := by
  intro n
  have h_sq : ∀ m : ℕ,
      ∑ ω : Fin m → Bool, (∑ i : Fin m, if ω i then (1 : ℝ) else -1) ^ 2 =
        (m : ℝ) * (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun ω ↦ (ω 0, Fin.tail ω)
          left_inv := fun ⟨b, ω⟩ ↦ by simp
          right_inv := fun ω ↦ Fin.cons_self_tail ω }
      rw [← Fintype.sum_equiv e
        (fun p ↦ (∑ i : Fin (k + 1), if e p i then (1 : ℝ) else -1) ^ 2)
        _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]
      have hsplit : ∀ (b : Bool) (ω : Fin k → Bool),
          (∑ i : Fin (k + 1), if e (b, ω) i then (1 : ℝ) else -1) =
            (if b then (1 : ℝ) else -1) + ∑ i : Fin k, if ω i then (1 : ℝ) else -1 :=
        fun b ω ↦ by simp [e, Fin.sum_univ_succ]
      simp_rw [hsplit]
      have h1 : ∀ ω : Fin k → Bool,
          (1 + ∑ i : Fin k, if ω i then (1 : ℝ) else -1) ^ 2 +
            (-1 + ∑ i : Fin k, if ω i then (1 : ℝ) else -1) ^ 2 =
            2 * (∑ i : Fin k, if ω i then (1 : ℝ) else -1) ^ 2 + 2 := fun _ ↦ by ring
      rw [← Finset.sum_add_distrib]
      simp only [↓reduceIte, Bool.false_eq_true]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
  induction n with
  | zero => simp
  | succ k ih =>
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun ω ↦ (ω 0, Fin.tail ω)
        left_inv := fun ⟨b, ω⟩ ↦ by simp
        right_inv := fun ω ↦ Fin.cons_self_tail ω }
    rw [← Fintype.sum_equiv e
      (fun p ↦ (∑ i : Fin (k + 1), if e p i then (1 : ℝ) else -1) ^ 4)
      _ (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool]
    have hsplit : ∀ (b : Bool) (ω : Fin k → Bool),
        (∑ i : Fin (k + 1), if e (b, ω) i then (1 : ℝ) else -1) =
          (if b then (1 : ℝ) else -1) + ∑ i : Fin k, if ω i then (1 : ℝ) else -1 :=
      fun b ω ↦ by simp [e, Fin.sum_univ_succ]
    simp_rw [hsplit]
    have h1 : ∀ ω : Fin k → Bool,
        (1 + ∑ i : Fin k, if ω i then (1 : ℝ) else -1) ^ 4 +
          (-1 + ∑ i : Fin k, if ω i then (1 : ℝ) else -1) ^ 4 =
          2 * (∑ i : Fin k, if ω i then (1 : ℝ) else -1) ^ 4 +
            12 * (∑ i : Fin k, if ω i then (1 : ℝ) else -1) ^ 2 + 2 := fun _ ↦ by ring
    rw [← Finset.sum_add_distrib]
    simp only [↓reduceIte, Bool.false_eq_true]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ih, h_sq k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-- Sharpness witness for the exponent upper bound $p \le 2$ in Biggins' $L^p$ martingale
inequality: on the uniform product space `Fin 7 → Bool`, the partial sums of $7$ independent
symmetric Rademacher increments form a real martingale whose $4$-th moment satisfies
$\mathbb{E}[|M_7 - M_0|^4] = 133 > 112 = 2^4 \sum_{k = 0}^{6} \mathbb{E}[|M_{k + 1} - M_k|^4]$. -/
theorem exists_rademacher_martingale_rpow_four_counterexample :
    ∃ (P : Measure (Fin 7 → Bool))
      (𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Fin 7 → Bool)))
      (M : ℕ → (Fin 7 → Bool) → ℝ),
      IsProbabilityMeasure P ∧ Martingale M 𝒢 P ∧
      (∀ k, MemLp (M k) (ENNReal.ofReal 4) P) ∧
      (2 : ℝ) ^ (4 : ℝ) * ∑ k ∈ Finset.range 7, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ (4 : ℝ) ∂P <
        ∫ ω, ‖M 7 ω - M 0 ω‖ ^ (4 : ℝ) ∂P := by
  let coin : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let P : Measure (Fin 7 → Bool) := Measure.pi (fun _ : Fin 7 ↦ coin)
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ξ : Fin 7 → (Fin 7 → Bool) → ℝ := fun i ω ↦ r (ω i)
  have hξ_indep : iIndepFun ξ P :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ r) (fun _ ↦ Measurable.of_discrete)
  let X : ℕ → (Fin 7 → Bool) → ℝ := fun k ω ↦ if h : k < 7 then ξ ⟨k, h⟩ ω else 0
  have hX_sm : ∀ k, StronglyMeasurable (X k) := fun _ ↦ Measurable.of_discrete.stronglyMeasurable
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Fin 7 → Bool)) :=
    { seq := fun k ↦ ⨆ (j : ℕ) (_ : j < k), MeasurableSpace.comap (X j) inferInstance
      mono' := fun i j hij ↦ iSup₂_mono' fun m hm ↦ ⟨m, lt_of_lt_of_le hm hij, le_rfl⟩
      le' := fun _ ↦ iSup₂_le fun j _ ↦ (hX_sm j).measurable.comap_le }
  let M : ℕ → (Fin 7 → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, X k ω
  have hM_adp : StronglyAdapted 𝒢 M := fun n ↦ by
    have hsum : M n = ∑ k ∈ Finset.range n, X k := by ext ω; simp [M]
    rw [hsum]
    exact Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦
      (comap_measurable (X k)).stronglyMeasurable.mono
        (le_iSup₂_of_le k (Finset.mem_range.mp hk) le_rfl)
  have hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    by_cases hk : k < 7
    · simp only [X, hk, ↓reduceDIte, ξ]
      have hmap : Measure.map (fun ω : Fin 7 → Bool ↦ ω ⟨k, hk⟩) P = coin :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin 7 ↦ coin) ⟨k, hk⟩).map_eq
      rw [← integral_map (measurable_pi_apply _).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, hmap]
      simp [coin, ProbabilityTheory.integral_bernoulliMeasure, r]; norm_num
    · simp [X, hk]
  have hM_mart : Martingale M 𝒢 P := by
    refine martingale_nat hM_adp (fun _ ↦ Integrable.of_finite) fun n ↦ ?_
    have hsucc : M (n + 1) = M n + X n := by
      ext ω; simp [M, Finset.sum_range_succ]
    have hce_Mn :=
      condExp_of_stronglyMeasurable (μ := P) (𝒢.le n) (hM_adp n) Integrable.of_finite
    have hce_Xn : P[X n | 𝒢 n] =ᵐ[P] 0 := by
      by_cases hn : n < 7
      · have hind : Indep (MeasurableSpace.comap (X n) inferInstance) (𝒢 n) P := by
          have h_eq : MeasurableSpace.comap (X n) inferInstance =
              ⨆ i ∈ ({⟨n, hn⟩} : Set (Fin 7)), MeasurableSpace.comap (ξ i) inferInstance := by
            simp [X, hn]
          have hle_g : 𝒢 n ≤ ⨆ i ∈ {i : Fin 7 | (i : ℕ) < n},
              MeasurableSpace.comap (ξ i) inferInstance := by
            refine iSup₂_le fun j hj ↦ ?_
            have hj7 : j < 7 := hj.trans hn
            have heq : X j = ξ ⟨j, hj7⟩ := by ext ω; simp [X, hj7]
            rw [heq]; exact le_iSup₂_of_le ⟨j, hj7⟩ hj le_rfl
          rw [h_eq]
          refine indep_of_indep_of_le_right (indep_iSup_of_disjoint
            (fun i ↦ (Measurable.of_discrete (f := ξ i)).comap_le) hξ_indep ?_) hle_g
          rw [Set.disjoint_singleton_left]
          intro hmem; exact Nat.lt_irrefl n hmem
        refine (condExp_indep_eq (hX_sm n).measurable.comap_le (𝒢.le n)
          (comap_measurable (X n)).stronglyMeasurable hind).trans ?_
        exact Filter.Eventually.of_forall fun _ ↦ hX_mean n
      · have h0 : X n = 0 := by ext ω; simp [X, hn]
        rw [h0, condExp_zero]
    rw [hsucc]
    filter_upwards [(condExp_add (f := M n) (g := X n)
      Integrable.of_finite Integrable.of_finite (𝒢 n)).symm, hce_Xn] with ω ha hz
    rw [← ha, Pi.add_apply, hce_Mn, hz, Pi.zero_apply, add_zero]
  have hP_singleton : ∀ ω : Fin 7 → Bool, P.real {ω} = (1 / 128 : ℝ) := fun ω ↦ by
    rw [Measure.real_def, Measure.pi_singleton]
    have hcoin_pt : ∀ b : Bool, coin {b} = (2⁻¹ : ℝ≥0∞) := fun b ↦ by
      have h12 : unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ = (2⁻¹ : ℝ≥0) := by
        ext; norm_num
      have h12' : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) =
          (2⁻¹ : ℝ≥0) := by ext; norm_num
      cases b
      · rw [show coin {false} =
            unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ • (0 : ℝ≥0∞) +
            unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) • 1 by
              simp [coin, ProbabilityTheory.bernoulliMeasure, Measure.dirac_apply']]
        rw [h12', smul_zero, zero_add, ENNReal.smul_def, smul_eq_mul, mul_one]; norm_num
      · rw [show coin {true} =
            unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ • (1 : ℝ≥0∞) +
            unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) • 0 by
              simp [coin, ProbabilityTheory.bernoulliMeasure, Measure.dirac_apply']]
        rw [h12, smul_zero, add_zero, ENNReal.smul_def, smul_eq_mul, mul_one]; norm_num
    simp_rw [hcoin_pt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have h_rhs : ∫ ω, ‖M 7 ω - M 0 ω‖ ^ (4 : ℝ) ∂P = 133 := by
    rw [integral_fintype Integrable.of_finite]
    simp_rw [hP_singleton, smul_eq_mul, ← Finset.mul_sum]
    have hpt : ∀ ω : Fin 7 → Bool, ‖M 7 ω - M 0 ω‖ ^ (4 : ℝ) =
        (∑ i : Fin 7, if ω i then (1 : ℝ) else -1) ^ 4 := fun ω ↦ by
      have hm0 : M 0 ω = 0 := by simp [M]
      have hm7 : M 7 ω = ∑ i : Fin 7, if ω i then (1 : ℝ) else -1 := by
        dsimp [M]; rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases h : ω i <;> simp [X, i.isLt, ξ, r, h]
      rw [hm0, sub_zero, hm7, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    simp_rw [hpt, rademacher_fourth_moment_eq 7]
    norm_num
  have h_lhs : (2 : ℝ) ^ (4 : ℝ) *
      ∑ k ∈ Finset.range 7, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ (4 : ℝ) ∂P = 112 := by
    have hterm : ∀ k ∈ Finset.range 7, ∫ ω, ‖M (k + 1) ω - M k ω‖ ^ (4 : ℝ) ∂P = 1 :=
      fun k hk ↦ by
        have hk7 : k < 7 := Finset.mem_range.mp hk
        have h1 : ∀ ω, ‖M (k + 1) ω - M k ω‖ ^ (4 : ℝ) = 1 := fun ω ↦ by
          simp only [M, Finset.sum_range_succ, add_sub_cancel_left, X, hk7, ↓reduceDIte, ξ, r]
          cases ω ⟨k, hk7⟩ <;> norm_num
        simp_rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  refine ⟨P, 𝒢, M, inferInstance, hM_mart, fun k ↦ MemLp.of_bound
    ((hM_adp k).mono (𝒢.le k)).aestronglyMeasurable (k : ℝ) (.of_forall fun ω ↦ ?_), by
      rw [h_lhs, h_rhs]; norm_num⟩
  calc ‖M k ω‖ ≤ ∑ j ∈ Finset.range k, ‖X j ω‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        dsimp [X]; split_ifs with hj
        · cases h : ω ⟨j, hj⟩ <;> simp [ξ, r, h]
        · simp
    _ = (k : ℝ) := by simp

end SharpnessCounterexample

end ProbabilityTheory
