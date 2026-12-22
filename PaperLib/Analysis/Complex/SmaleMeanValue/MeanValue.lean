module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.SmaleMeanValue.AnalyticLift
import PaperLib.Analysis.Complex.SmaleMeanValue.InverseCoeff
import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Smale's Mean Value Theorem and Higher-Order Bounds

This module proves Smale's 1981 mean value theorem and higher-order coefficient bounds for
non-linear complex polynomials $P \in \mathbb{C}[z]$ ($\deg P \ge 2$):
1. **Existential Smale MVT & Higher-Order Bounds**
   (`Polynomial.exists_crit_norm_sub_div_le_four_mul`): if $P'(z) \ne 0$, there exists a critical
   point $w$ of $P$ ($P'(w) = 0$) satisfying both
   $$\left\|\frac{P(z) - P(w)}{z - w}\right\| \le 4\,\|P'(z)\|$$
   and
   $$\frac{\|(P^{[k]})(z)\|}{k!} \frac{\|P(z) - P(w)\|^{k - 1}}{\|P'(z)\|^k} \le 4^{k - 1}
   \qquad (2 \le k \le \deg P).$$
2. **Minimum-Form Smale MVT** (`Polynomial.sInf_crit_norm_sub_div_le_four_mul`): equivalently,
   $$\inf_{w \in \mathbb{C},\; P'(w) = 0} \left\|\frac{P(z) - P(w)}{z - w}\right\|
   \le 4\,\|P'(z)\|.$$

## Main declarations

* `Polynomial.exists_crit_norm_sub_div_le_four_mul`: Smale's mean value theorem together with the
  higher-order inequalities for $2 \le k \le \deg P$.
* `Polynomial.sInf_crit_norm_sub_div_le_four_mul`: infimum/minimum formulation of Smale's mean
  value theorem over the finite nonempty critical set of $P$.

## References

* K. Mahesh Krishna, *C*-algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean
  Value Conjecture*, arXiv:2206.08154 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Polynomial

private lemma exists_crit_minimizing_norm_sub {P : ℂ[X]} (hP : 2 ≤ P.natDegree) (z : ℂ) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ∀ v : ℂ, P.derivative.eval v = 0 → ‖P.eval z - P.eval w‖ ≤ ‖P.eval z - P.eval v‖ := by
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  have hsplits : P.derivative.Splits := IsAlgClosed.splits P.derivative
  have hroots_ne : P.derivative.roots ≠ 0 := hsplits.roots_ne_zero (by omega)
  obtain ⟨w0, hw0⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  let S : Finset ℂ := P.derivative.roots.toFinset
  have hS_ne : S.Nonempty := ⟨w0, Multiset.mem_toFinset.mpr hw0⟩
  obtain ⟨w, hwS, hw_min⟩ :=
    Finset.exists_min_image S (fun v : ℂ ↦ ‖P.eval z - P.eval v‖) hS_ne
  refine ⟨w, (mem_roots hP'_ne).mp (Multiset.mem_toFinset.mp hwS), fun v hv ↦ ?_⟩
  exact hw_min v (Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv))

/-- **Smale's Mean Value Theorem (ordinary and higher-order):** for every polynomial $P \in
\mathbb{C}[z]$ of degree $n \ge 2$ and every non-critical point $z \in \mathbb{C}$ ($P'(z) \ne 0$),
there exists a critical point $w \in \mathbb{C}$ of $P$ ($P'(w) = 0$) satisfying both
$\|P(z) - P(w)\| / \|z - w\| \le 4\,\|P'(z)\|$ and, for all $2 \le k \le n$,
$\|(P^{[k]})(z)\| / k! \cdot \|P(z) - P(w)\|^{k - 1} / \|P'(z)\|^k \le 4^{k - 1}$. -/
theorem exists_crit_norm_sub_div_le_four_mul {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.eval z - P.eval w‖ / ‖z - w‖ ≤ 4 * ‖P.derivative.eval z‖ ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ P.natDegree →
        (‖(Polynomial.derivative^[k] P).eval z‖ / (k.factorial : ℝ)) *
          (‖P.eval z - P.eval w‖ ^ (k - 1) / ‖P.derivative.eval z‖ ^ k) ≤ (4 : ℝ) ^ (k - 1) := by
  obtain ⟨w, hw, hw_min⟩ := exists_crit_minimizing_norm_sub hP z
  refine ⟨w, hw, ?_⟩
  let R : ℝ := ‖P.eval z - P.eval w‖
  by_cases hR0 : R = 0
  · have hPeq : P.eval z - P.eval w = 0 := norm_eq_zero.mp hR0
    rw [hPeq, norm_zero, zero_div]
    refine ⟨mul_nonneg (by norm_num) (norm_nonneg _), fun k hk _ ↦ ?_⟩
    have hk1 : k - 1 ≠ 0 := by omega
    rw [zero_pow hk1, zero_div, mul_zero]
    positivity
  have hR : 0 < R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR0)
  have hP1 : 1 ≤ P.natDegree := le_trans (by norm_num) hP
  obtain ⟨h, hh_an, hh0, hh_deriv, hP_comp⟩ :=
    exists_analyticOnNhd_localInverse_ball hP1 hz hR hw_min
  let c : ℂ := P.derivative.eval z / (R : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero hz (Complex.ofReal_ne_zero.mpr hR.ne')
  have hnorm_c : ‖c‖ = ‖P.derivative.eval z‖ / R := by
    simp [c, Complex.norm_real, Real.norm_of_nonneg hR.le]
  let g : ℂ → ℂ := fun ζ ↦ c * (h (P.eval z + (R : ℂ) * ζ) - z)
  have hg_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      P.eval z + (R : ℂ) * ζ ∈ Metric.ball (P.eval z) R := by
    intro ζ hζ
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    intro ζ hζ
    have hlin : DifferentiableAt ℂ (fun x : ℂ ↦ P.eval z + (R : ℂ) * x) ζ :=
      ((differentiableAt_id.const_mul (R : ℂ)).const_add (P.eval z))
    have hh_at : DifferentiableAt ℂ h (P.eval z + (R : ℂ) * ζ) :=
      (hh_an _ (hg_maps ζ hζ)).differentiableAt
    exact ((hh_at.comp ζ hlin).sub_const z).const_mul c |>.differentiableWithinAt
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have h1 : h (P.eval z + (R : ℂ) * ζ₁) = h (P.eval z + (R : ℂ) * ζ₂) := by
      have hdiff : c * ((h (P.eval z + (R : ℂ) * ζ₁) - z) - (h (P.eval z + (R : ℂ) * ζ₂) - z)) =
          0 := by linear_combination heq
      have := (mul_eq_zero.mp hdiff).resolve_left hc_ne
      linear_combination this
    have hp1 := hP_comp _ (hg_maps ζ₁ hζ₁)
    have hp2 := hP_comp _ (hg_maps ζ₂ hζ₂)
    have hη : P.eval z + (R : ℂ) * ζ₁ = P.eval z + (R : ℂ) * ζ₂ := by
      rw [← hp1, h1, hp2]
    have hR0' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    exact mul_left_cancel₀ hR0' (by linear_combination hη)
  have hg0 : g 0 = 0 := by simp [g, hh0]
  have hdg0 : deriv g 0 = 1 := by
    have hlin : HasDerivAt (fun x : ℂ ↦ P.eval z + (R : ℂ) * x) (R : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)).const_add (P.eval z)
    have hh_at : HasDerivAt h (deriv h (P.eval z)) (P.eval z + (R : ℂ) * 0) := by
      simpa using (hh_an _ (mem_ball_self hR)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ h (P.eval z + (R : ℂ) * x))
        (deriv h (P.eval z) * (R : ℂ)) 0 :=
      hh_at.comp 0 hlin
    have hg_at : HasDerivAt g (c * (deriv h (P.eval z) * (R : ℂ))) 0 :=
      (hcomp.sub_const z).const_mul c
    rw [hg_at.deriv, hh_deriv]
    dsimp [c]
    have hR0' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hz, hR0']
  have hg_sch : Complex.IsSchlicht g :=
    Complex.isSchlicht_iff.mpr ⟨hg_diff, hg_inj, hg0, hdg0⟩
  have h_notMem : c * (w - z) ∉ g '' Metric.ball 0 1 := by
    rintro ⟨ζ, hζ, hgeq⟩
    have hw_eq : w = h (P.eval z + (R : ℂ) * ζ) := by
      have hdiff : c * ((h (P.eval z + (R : ℂ) * ζ) - z) - (w - z)) = 0 := by
        linear_combination hgeq
      have hsub := (mul_eq_zero.mp hdiff).resolve_left hc_ne
      linear_combination -hsub
    have hPw : P.eval w = P.eval z + (R : ℂ) * ζ := by
      rw [hw_eq]; exact hP_comp _ (hg_maps ζ hζ)
    have hlt : ‖P.eval z - P.eval w‖ < R := by
      rw [hPw, show P.eval z - (P.eval z + (R : ℂ) * ζ) = -((R : ℂ) * ζ) by ring,
        norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      nlinarith
    exact hlt.ne rfl
  have hkoebe := Complex.one_fourth_le_norm_of_notMem_image_of_isSchlicht hg_sch h_notMem
  rw [norm_mul, hnorm_c, norm_sub_rev] at hkoebe
  have hzw_ne : z - w ≠ 0 := by
    intro h0
    have heq : w = z := sub_eq_zero.mp h0 |>.symm
    exact hz (heq ▸ hw)
  have hzw_pos : 0 < ‖z - w‖ := norm_pos_iff.mpr hzw_ne
  have hmain1 : R / ‖z - w‖ ≤ 4 * ‖P.derivative.eval z‖ := by
    rw [div_le_iff₀ hzw_pos]
    have h1 : R / 4 ≤ ‖P.derivative.eval z‖ * ‖z - w‖ := by
      have h2 := mul_le_mul_of_nonneg_right hkoebe hR.le
      have hrhs : (‖P.derivative.eval z‖ / R * ‖z - w‖) * R =
          ‖P.derivative.eval z‖ * ‖z - w‖ := by
        field_simp [hR.ne']
      linarith [hrhs]
    linarith
  refine ⟨hmain1, fun k hk2 _ ↦ ?_⟩
  let f : ℂ → ℂ := fun u ↦ (R : ℂ)⁻¹ * (P.eval (z + c⁻¹ * u) - P.eval z)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_an : AnalyticAt ℂ f 0 := by
    have haff : AnalyticAt ℂ (fun u : ℂ ↦ z + c⁻¹ * u) 0 :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hcomp : AnalyticAt ℂ (fun u : ℂ ↦ P.eval (z + c⁻¹ * u)) 0 := by
      simpa [aeval_def, eval₂_eq_eval_map] using haff.aeval_polynomial P
    exact analyticAt_const.mul (hcomp.sub analyticAt_const)
  have hfg : (fun u ↦ f (g u)) =ᶠ[𝓝 0] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with ζ hζ
    dsimp [f, g]
    have hinv_c : c⁻¹ * (c * (h (P.eval z + (R : ℂ) * ζ) - z)) =
        h (P.eval z + (R : ℂ) * ζ) - z := by
      field_simp [hc_ne]
    rw [hinv_c, show z + (h (P.eval z + (R : ℂ) * ζ) - z) =
      h (P.eval z + (R : ℂ) * ζ) by ring, hP_comp _ (hg_maps ζ hζ)]
    have hR0' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hR0']
    ring
  have hbound :=
    Complex.norm_iteratedDeriv_inverse_div_factorial_le_four_pow hf0 hg_sch hf_an hfg hk2
  have hf_deriv : iteratedDeriv k f 0 = (R : ℂ)⁻¹ * (c⁻¹ ^ k * iteratedDeriv k P.eval z) := by
    have hk_pos : 0 < k := by omega
    have hP_cd : ContDiff ℂ k (fun w : ℂ ↦ P.eval w) := by
      have ha : AnalyticOnNhd ℂ P.eval Set.univ := AnalyticOnNhd.eval_polynomial P
      exact contDiffOn_univ.mp (ha.contDiffOn uniqueDiffOn_univ)
    have hshift : ContDiff ℂ k (fun w : ℂ ↦ P.eval (z + w)) :=
      hP_cd.comp (contDiff_const.add contDiff_id)
    have hsub_const : iteratedDeriv k f 0 =
        iteratedDeriv k (fun u ↦ (R : ℂ)⁻¹ * P.eval (z + c⁻¹ * u)) 0 := by
      have h_eq : f = fun u ↦ -((R : ℂ)⁻¹ * P.eval z) + (R : ℂ)⁻¹ * P.eval (z + c⁻¹ * u) := by
        ext u; simp [f]; ring
      rw [h_eq, iteratedDeriv_const_add hk_pos]
    rw [hsub_const, iteratedDeriv_const_mul_field]
    have hcomp_mul : iteratedDeriv k (fun u ↦ P.eval (z + c⁻¹ * u)) 0 =
        c⁻¹ ^ k * iteratedDeriv k (fun w ↦ P.eval (z + w)) 0 := by
      simpa using (congrFun (iteratedDeriv_comp_const_mul hshift c⁻¹) 0)
    have hcomp_add : iteratedDeriv k (fun w ↦ P.eval (z + w)) 0 = iteratedDeriv k P.eval z := by
      simpa using (congrFun (iteratedDeriv_comp_const_add (n := k) (f := P.eval) z) 0)
    rw [hcomp_mul, hcomp_add]
  rw [hf_deriv, Polynomial.iteratedDeriv] at hbound
  have heq_lhs : ‖(R : ℂ)⁻¹ * (c⁻¹ ^ k * (Polynomial.derivative^[k] P).eval z) /
      (k.factorial : ℂ)‖ =
      (‖(Polynomial.derivative^[k] P).eval z‖ / (k.factorial : ℝ)) *
        (R ^ (k - 1) / ‖P.derivative.eval z‖ ^ k) := by
    rw [norm_div, norm_mul, norm_mul, norm_inv, norm_pow, norm_inv, hnorm_c, Complex.norm_real,
      Real.norm_of_nonneg hR.le, Complex.norm_natCast]
    have hk_fac : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hP'_ne : ‖P.derivative.eval z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hR_pow : R ^ k = R * R ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [inv_div, div_pow, hR_pow]
    field_simp [hR.ne', hP'_ne, hk_fac]
  exact heq_lhs ▸ hbound

/-- **Smale's Mean Value Theorem (minimum/infimum form):** for every polynomial $P \in
\mathbb{C}[z]$ of degree $\ge 2$ and every $z \in \mathbb{C}$ with $P'(z) \ne 0$,
$\inf_{w \in \mathbb{C},\; P'(w) = 0} \|P(z) - P(w)\| / \|z - w\| \le 4\,\|P'(z)\|$. -/
theorem sInf_crit_norm_sub_div_le_four_mul {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    sInf ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0}) ≤
      4 * ‖P.derivative.eval z‖ := by
  obtain ⟨w, hw, hle, _⟩ := exists_crit_norm_sub_div_le_four_mul hP hz
  have hbdd : BddBelow
      ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) '' {w : ℂ | P.derivative.eval w = 0}) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩
  exact (csInf_le hbdd ⟨w, hw, rfl⟩).trans hle

end Polynomial
