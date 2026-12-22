module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.SmaleMeanValue.AnalyticLift
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dubinin--Sugawa Dual Mean Value Theorem for Complex Polynomials

This module proves the 2009 Dubinin--Sugawa dual counterpart to Smale's mean value theorem for
non-linear complex polynomials $P \in \mathbb{C}[z]$ ($\deg P \ge 2$):
1. **Existential Dual Smale MVT** (`Polynomial.exists_crit_norm_div_le_norm_sub_div`): if
   $P'(z) \ne 0$, there exists a critical point $w$ of $P$ ($P'(w) = 0$) satisfying
   $$\frac{\|P'(z)\|}{n\,4^n} \le \left\|\frac{P(z) - P(w)}{z - w}\right\|, \qquad n = \deg P.$$
2. **Supremum-Form Dual Smale MVT** (`Polynomial.le_sSup_crit_norm_sub_div`): equivalently,
   $$\frac{\|P'(z)\|}{n\,4^n} \le \sup_{w \in \mathbb{C},\; P'(w) = 0}
     \left\|\frac{P(z) - P(w)}{z - w}\right\|.$$

## Main declarations

* `Polynomial.exists_crit_norm_div_le_norm_sub_div`: existential form of the Dubinin--Sugawa dual
  mean value theorem for complex polynomials of degree $n \ge 2$.
* `Polynomial.le_sSup_crit_norm_sub_div`: supremum/maximum formulation of the Dubinin--Sugawa dual
  mean value theorem over the finite nonempty critical set of $P$.

## References

* K. Mahesh Krishna, *C*-algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean
  Value Conjecture*, arXiv:2206.08154 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Polynomial

private lemma exists_crit_maximizing_norm_sub {P : ℂ[X]} (hP : 2 ≤ P.natDegree) (z : ℂ) :
    ∃ v₀ : ℂ, P.derivative.eval v₀ = 0 ∧
      ∀ v : ℂ, P.derivative.eval v = 0 → ‖P.eval z - P.eval v‖ ≤ ‖P.eval z - P.eval v₀‖ := by
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  have hsplits : P.derivative.Splits := IsAlgClosed.splits P.derivative
  have hroots_ne : P.derivative.roots ≠ 0 := hsplits.roots_ne_zero (by omega)
  obtain ⟨w0, hw0⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  let S : Finset ℂ := P.derivative.roots.toFinset
  have hS_ne : S.Nonempty := ⟨w0, Multiset.mem_toFinset.mpr hw0⟩
  obtain ⟨v₀, hv₀S, hv₀_max⟩ :=
    Finset.exists_max_image S (fun v : ℂ ↦ ‖P.eval z - P.eval v‖) hS_ne
  refine ⟨v₀, (mem_roots hP'_ne).mp (Multiset.mem_toFinset.mp hv₀S), fun v hv ↦ ?_⟩
  exact hv₀_max v (Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv))

private lemma exists_crit_maximizing_norm {Q : ℂ[X]} (hQ : 2 ≤ Q.natDegree) :
    ∃ w_star : ℂ, Q.derivative.eval w_star = 0 ∧
      ∀ w : ℂ, Q.derivative.eval w = 0 → ‖w‖ ≤ ‖w_star‖ := by
  have hQ'_deg : 1 ≤ Q.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hQ'_ne : Q.derivative ≠ 0 := fun h ↦ by simp [h] at hQ'_deg
  have hsplits : Q.derivative.Splits := IsAlgClosed.splits Q.derivative
  have hroots_ne : Q.derivative.roots ≠ 0 := hsplits.roots_ne_zero (by omega)
  obtain ⟨w0, hw0⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  let T : Finset ℂ := Q.derivative.roots.toFinset
  have hT_ne : T.Nonempty := ⟨w0, Multiset.mem_toFinset.mpr hw0⟩
  obtain ⟨w_star, hwT, hw_max⟩ := Finset.exists_max_image T (fun w : ℂ ↦ ‖w‖) hT_ne
  refine ⟨w_star, (mem_roots hQ'_ne).mp (Multiset.mem_toFinset.mp hwT), fun w hw ↦ ?_⟩
  exact hw_max w (Multiset.mem_toFinset.mpr ((mem_roots hQ'_ne).mpr hw))

/-- **Dubinin--Sugawa Dual Mean Value Theorem:** for every polynomial $P \in \mathbb{C}[z]$ of
degree $n \ge 2$ and every non-critical point $z \in \mathbb{C}$ ($P'(z) \ne 0$), there exists a
critical point $w \in \mathbb{C}$ of $P$ ($P'(w) = 0$) satisfying
$\|P'(z)\| / (n\,4^n) \le \|P(z) - P(w)\| / \|z - w\|$. -/
theorem exists_crit_norm_div_le_norm_sub_div {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ w : ℂ, P.derivative.eval w = 0 ∧
      ‖P.derivative.eval z‖ / ((P.natDegree : ℝ) * (4 : ℝ) ^ P.natDegree) ≤
        ‖P.eval z - P.eval w‖ / ‖z - w‖ := by
  let n : ℕ := P.natDegree
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hP
  have hn4_pos : 0 < (n : ℝ) * (4 : ℝ) ^ n := by positivity
  have hPz'_pos : 0 < ‖P.derivative.eval z‖ := norm_pos_iff.mpr hz
  let c : ℂ := (P.derivative.eval z)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hz
  let Q : ℂ[X] := C c * (P.comp (C z + X) - C (P.eval z))
  have hshift_deg : (C z + X).natDegree = 1 := by
    rw [add_comm]
    exact natDegree_X_add_C z
  have hcomp_deg : (P.comp (C z + X)).natDegree = n := by
    rw [natDegree_comp, hshift_deg, mul_one]
  have hsub_deg : (P.comp (C z + X) - C (P.eval z)).natDegree = n := by
    have hlt : (C (P.eval z)).natDegree < (P.comp (C z + X)).natDegree := by
      rw [natDegree_C, hcomp_deg]
      exact hn_pos
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hcomp_deg
  have hQ_deg : Q.natDegree = n := by
    dsimp [Q]
    rw [natDegree_C_mul hc_ne, hsub_deg]
  have hQ2 : 2 ≤ Q.natDegree := by omega
  have hQ_eval : ∀ w : ℂ, Q.eval w = c * (P.eval (z + w) - P.eval z) := by
    intro w
    simp [Q, eval_comp]
  have hQ0 : Q.eval 0 = 0 := by
    simp [hQ_eval]
  have hQ_deriv : Q.derivative = C c * P.derivative.comp (C z + X) := by
    dsimp [Q]
    rw [derivative_C_mul, derivative_sub, derivative_C, sub_zero, derivative_comp, derivative_add,
      derivative_C, derivative_X, zero_add, one_mul]
  have hQ'_eval : ∀ w : ℂ, Q.derivative.eval w = c * P.derivative.eval (z + w) := by
    intro w
    simp [hQ_deriv, eval_comp]
  have hQ1 : Q.derivative.eval 0 = 1 := by
    rw [hQ'_eval, add_zero]
    exact inv_mul_cancel₀ hz
  have hQ'_iff : ∀ w : ℂ, Q.derivative.eval w = 0 ↔ P.derivative.eval (z + w) = 0 := by
    intro w
    rw [hQ'_eval, mul_eq_zero]
    exact or_iff_right hc_ne
  obtain ⟨v₀, hv₀, hv₀_max⟩ := exists_crit_maximizing_norm_sub hP z
  let R_max : ℝ := ‖P.eval z - P.eval v₀‖
  have hR_nonneg : 0 ≤ R_max := norm_nonneg _
  have hQ_crit_bound : ∀ w : ℂ, Q.derivative.eval w = 0 →
      ‖Q.eval w‖ ≤ R_max / ‖P.derivative.eval z‖ := by
    intro w hw
    rw [hQ_eval, norm_mul, norm_inv, norm_sub_rev, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hv₀_max (z + w) ((hQ'_iff w).mp hw)) hPz'_pos.le
  obtain ⟨w_star, hw_star, hw_star_max⟩ := exists_crit_maximizing_norm hQ2
  let W : ℝ := ‖w_star‖
  have hw_star_ne : w_star ≠ 0 := by
    intro h0
    rw [h0, hQ1] at hw_star
    exact one_ne_zero hw_star
  have hW_pos : 0 < W := norm_pos_iff.mpr hw_star_ne
  have hQ'_deg : Q.derivative.natDegree = n - 1 := by
    rw [natDegree_derivative, hQ_deg]
  have hQ'_ne : Q.derivative ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hQ'_deg
    omega
  have hQ'_splits : Q.derivative.Splits := IsAlgClosed.splits Q.derivative
  have hQ'_lead : Q.derivative.leadingCoeff = (n : ℂ) * Q.coeff n := by
    have hn1 : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    rw [leadingCoeff, hQ'_deg, coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n), mul_comm,
      hn1]
  have hQ'_roots_card : Q.derivative.roots.card = n - 1 := by
    rw [← hQ'_splits.natDegree_eq_card_roots, hQ'_deg]
  have hW_lower : W ≤ (n : ℝ) * ‖Q.coeff n‖ * W ^ n := by
    have hprod_le_aux : ∀ m : Multiset ℂ, (∀ r ∈ m, ‖r‖ ≤ W) →
        ‖(m.map (0 - ·)).prod‖ ≤ W ^ m.card := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _; simp
      | cons r s ih =>
        intro hm
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
        have hr : ‖r‖ ≤ W := hm r (Multiset.mem_cons_self r s)
        have hr0 : ‖0 - r‖ ≤ W := by simpa using hr
        exact mul_le_mul hr0 (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))
          (norm_nonneg _) (le_trans (norm_nonneg _) hr0)
    have hprod_le : ‖(Q.derivative.roots.map (0 - ·)).prod‖ ≤ W ^ Q.derivative.roots.card :=
      hprod_le_aux Q.derivative.roots fun r hr ↦ hw_star_max r ((mem_roots hQ'_ne).mp hr)
    have h1_eq : (1 : ℝ) = ((n : ℝ) * ‖Q.coeff n‖) * ‖(Q.derivative.roots.map (0 - ·)).prod‖ := by
      have hev0 := hQ'_splits.eval_eq_prod_roots 0
      rw [hQ1, hQ'_lead] at hev0
      have hnorm := congrArg norm hev0
      simpa [norm_mul, Complex.norm_natCast] using hnorm
    have h1_le : 1 ≤ (n : ℝ) * ‖Q.coeff n‖ * W ^ (n - 1) := by
      rw [h1_eq, ← hQ'_roots_card]
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right h1_le hW_pos.le
    rw [one_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)] at hmul
    exact hmul
  have hW_bound_t : ∀ t : ℝ, R_max / ‖P.derivative.eval z‖ < t →
      W ≤ (n : ℝ) * (t * (4 : ℝ) ^ n) := by
    intro t ht_gt
    have ht_pos : 0 < t := lt_of_le_of_lt (div_nonneg hR_nonneg hPz'_pos.le) ht_gt
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    obtain ⟨u, _, hu0, hu0_pow, _, hg_sch, hcrit_omitted⟩ :=
      exists_analyticOnNhd_dubininSugawa_lift hQ2 hQ0 hQ1 ht_pos
        (fun w hw ↦ (hQ_crit_bound w hw).trans_lt ht_gt)
    rw [hQ_deg] at hu0_pow
    obtain ⟨_, hnotMem⟩ := hcrit_omitted w_star hw_star
    have hkoebe := Complex.one_fourth_le_norm_of_notMem_image_of_isSchlicht hg_sch hnotMem
    rw [norm_inv, norm_mul] at hkoebe
    have hu0_pos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
    have huW_pos : 0 < ‖u 0‖ * W := mul_pos hu0_pos hW_pos
    have huW_le : ‖u 0‖ * W ≤ 4 := by
      have h1 := mul_le_mul_of_nonneg_right hkoebe
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) huW_pos.le)
      have hlhs : (1 / 4 : ℝ) * (4 * (‖u 0‖ * W)) = ‖u 0‖ * W := by ring
      have hrhs : (‖u 0‖ * W)⁻¹ * (4 * (‖u 0‖ * W)) = 4 := by
        field_simp [huW_pos.ne']
      linarith [hlhs, hrhs]
    have huW_pow : (‖u 0‖ * W) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ huW_pos.le huW_le n
    rw [mul_pow, ← norm_pow, hu0_pow, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le] at huW_pow
    have hQW_le : ‖Q.coeff n‖ * W ^ n ≤ t * (4 : ℝ) ^ n := by
      have h1 := mul_le_mul_of_nonneg_right huW_pow ht_pos.le
      have hlhs : (‖Q.coeff n‖ / t * W ^ n) * t = ‖Q.coeff n‖ * W ^ n := by
        field_simp [ht_pos.ne']
      linarith [hlhs]
    calc W ≤ (n : ℝ) * ‖Q.coeff n‖ * W ^ n := hW_lower
      _ = (n : ℝ) * (‖Q.coeff n‖ * W ^ n) := by ring
      _ ≤ (n : ℝ) * (t * (4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hQW_le (by positivity)
  have hW_bound : W ≤ (n : ℝ) * ((R_max / ‖P.derivative.eval z‖) * (4 : ℝ) ^ n) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / ((n : ℝ) * (4 : ℝ) ^ n)
    have hδ_pos : 0 < δ := div_pos hε hn4_pos
    have h1 := hW_bound_t (R_max / ‖P.derivative.eval z‖ + δ) (lt_add_of_pos_right _ hδ_pos)
    have hrhs : (n : ℝ) * ((R_max / ‖P.derivative.eval z‖ + δ) * (4 : ℝ) ^ n) =
        (n : ℝ) * ((R_max / ‖P.derivative.eval z‖) * (4 : ℝ) ^ n) + ε := by
      dsimp [δ]
      field_simp [hn4_pos.ne']
    linarith [hrhs]
  refine ⟨v₀, hv₀, ?_⟩
  have hw₀_crit : Q.derivative.eval (v₀ - z) = 0 := by
    rw [hQ'_iff, add_sub_cancel]
    exact hv₀
  have hzv₀_le_W : ‖z - v₀‖ ≤ W := by
    rw [norm_sub_rev]
    exact hw_star_max (v₀ - z) hw₀_crit
  have hzv₀_ne : z - v₀ ≠ 0 := by
    intro h0
    have heq : v₀ = z := (sub_eq_zero.mp h0).symm
    exact hz (heq ▸ hv₀)
  have hzv₀_pos : 0 < ‖z - v₀‖ := norm_pos_iff.mpr hzv₀_ne
  have hdist_le : ‖z - v₀‖ ≤ (n : ℝ) * ((R_max / ‖P.derivative.eval z‖) * (4 : ℝ) ^ n) :=
    hzv₀_le_W.trans hW_bound
  rw [div_le_div_iff₀ hn4_pos hzv₀_pos]
  have h1 := mul_le_mul_of_nonneg_right hdist_le hPz'_pos.le
  have hrhs : (n : ℝ) * ((R_max / ‖P.derivative.eval z‖) * (4 : ℝ) ^ n) * ‖P.derivative.eval z‖ =
      R_max * ((n : ℝ) * (4 : ℝ) ^ n) := by
    field_simp [hPz'_pos.ne']
  linarith [hrhs]

/-- **Dubinin--Sugawa Dual Mean Value Theorem (maximum/supremum form):** for every polynomial
$P \in \mathbb{C}[z]$ of degree $n \ge 2$ and every $z \in \mathbb{C}$ with $P'(z) \ne 0$,
$\|P'(z)\| / (n\,4^n) \le \sup_{w \in \mathbb{C},\; P'(w) = 0} \|P(z) - P(w)\| / \|z - w\|$. -/
theorem le_sSup_crit_norm_sub_div {P : ℂ[X]} (hP : 2 ≤ P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ‖P.derivative.eval z‖ / ((P.natDegree : ℝ) * (4 : ℝ) ^ P.natDegree) ≤
      sSup ((fun w : ℂ ↦ ‖P.eval z - P.eval w‖ / ‖z - w‖) ''
        {w : ℂ | P.derivative.eval w = 0}) := by
  obtain ⟨w, hw, hle⟩ := exists_crit_norm_div_le_norm_sub_div hP hz
  have hP'_deg : 1 ≤ P.derivative.natDegree := by
    rw [natDegree_derivative]
    omega
  have hP'_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hP'_deg
  let f : ℂ → ℝ := fun v ↦ ‖P.eval z - P.eval v‖ / ‖z - v‖
  have hbdd : BddAbove (f '' {v : ℂ | P.derivative.eval v = 0}) := by
    refine (P.derivative.roots.toFinset.image f).bddAbove.mono ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨v, Multiset.mem_toFinset.mpr ((mem_roots hP'_ne).mpr hv), rfl⟩
  exact hle.trans (le_csSup hbdd ⟨w, hw, rfl⟩)

end Polynomial
