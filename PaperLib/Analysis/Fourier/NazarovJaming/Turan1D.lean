module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mahler's Derivative Inequality and the One-Dimensional Torus Turán L² Lemma

This module proves three self-contained estimates under standard Lean axioms for complex
polynomials and univariate trigonometric polynomials on the unit circle:

1. **Mahler's derivative inequality** (`PaperLib.mahlerMeasure_derivative_le`): for every complex
   polynomial `p : ℂ[X]` of degree at most `d`, `M(p') ≤ d · M(p)`.
2. **Sharp sparse Mahler supremum bound** (`PaperLib.norm_eval_le_two_pow_mul_mahlerMeasure`):
   for every `p : ℂ[X]` with at most `n ≥ 1` nonzero coefficients and every `z` on the unit
   circle, `‖p(z)‖ ≤ 2 ^ (n - 1) · M(p)`.
3. **One-dimensional torus Turán `L²` lemma** (`PaperLib.turan_l2_one_dim_of_pos` and
   `PaperLib.turan_l2_one_dim`): for any sparse trigonometric polynomial
   `p(t) = ∑ m ∈ S, c m * exp (2πi m t)` and any measurable subset `E ⊆ [0, 1)`:
   - for any `0 < volume E`,
     `∫ t in Ico 0 1, ‖p t‖ ^ 2 ≤ (64 / (volume E).toReal) ^ (2 * S.card) * ∫ t in E, ‖p t‖ ^ 2`,
     proved via Nazarov's Herglotz weak-`(1, 1)` bound on `p' / p` and sparse Mahler induction;
   - for `(1 / 4 : ℝ≥0∞) ≤ volume E`, the explicit-constant bound
     `∫ t in Ico 0 1, ‖p t‖ ^ 2 ≤ 2 ^ (8 * S.card) * ∫ t in E, ‖p t‖ ^ 2`.

## Main results

* `PaperLib.mahlerMeasure_derivative_le`: Mahler's derivative inequality `M(p') ≤ d · M(p)`.
* `PaperLib.norm_eval_le_two_pow_mul_mahlerMeasure`: sparse unit-circle supremum bound in terms
  of the Mahler measure.
* `PaperLib.turan_l2_one_dim_of_pos`: one-dimensional torus Turán `L²` inequality for arbitrary
  measurable sets of positive Lebesgue measure.
* `PaperLib.turan_l2_one_dim`: one-dimensional torus Turán `L²` inequality for measurable sets of
  Lebesgue measure at least `1 / 4`.

## References

* F. L. Nazarov, *Local estimates for exponential polynomials and their applications to
  inequalities of the uncertainty principle type*, Algebra i Analiz 5(4) (1993), 3–66; English
  transl. St. Petersburg Math. J. 5(4) (1994), 663–717.
* P. Jaming, *Nazarov's uncertainty principles in higher dimension*, J. Approx. Theory 149(1)
  (2007), 30–41, `doi:10.1016/j.jat.2007.04.005`.
* K. Mahler, *On two extremum properties of polynomials*, Illinois J. Math. 5 (1961), 608–614.
* V. Havin and B. Jöricke, *The Uncertainty Principle in Harmonic Analysis*, Springer, 1994,
  `doi:10.1007/978-3-642-78377-7`.
-/

public section

noncomputable section

open MeasureTheory Polynomial Real Set
open scoped ENNReal

namespace PaperLib

section MahlerDerivative

private lemma eval_derivative_prod_div (M : Multiset ℂ[X]) (z : ℂ)
    (hM : M.prod.eval z ≠ 0) :
    (Polynomial.derivative M.prod).eval z / M.prod.eval z =
      (M.map fun q ↦ (Polynomial.derivative q).eval z / q.eval z).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons q M ih =>
    simp only [Multiset.prod_cons, Polynomial.eval_mul, ne_eq, mul_eq_zero, not_or] at hM
    simp only [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
    rw [add_div, mul_div_mul_right _ _ hM.2, mul_div_mul_left _ _ hM.1, ih hM.2]

private lemma eval_multiset_prod (M : Multiset ℂ[X]) (z : ℂ) :
    M.prod.eval z = (M.map fun q ↦ q.eval z).prod := by
  induction M using Multiset.induction_on with | empty => simp | cons q M ih => simp [ih]

private lemma norm_multiset_prod (M : Multiset ℂ) :
    ‖M.prod‖ = (M.map fun x ↦ ‖x‖).prod := by
  induction M using Multiset.induction_on with | empty => simp | cons x M ih => simp [ih]

private lemma multiset_prod_ne_zero (M : Multiset ℂ) (h : ∀ x ∈ M, x ≠ 0) : M.prod ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (h x (Multiset.mem_cons_self x M))
      (ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy))

private lemma re_multiset_sum (M : Multiset ℂ) : M.sum.re = (M.map Complex.re).sum := by
  induction M using Multiset.induction_on with | empty => simp | cons x M ih => simp [ih]

private lemma star_multiset_sum (M : Multiset ℂ) :
    starRingEnd ℂ M.sum = (M.map (starRingEnd ℂ)).sum := by
  induction M using Multiset.induction_on with | empty => simp | cons x M ih => simp [ih]

private lemma multiset_sum_map_le {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private lemma multiset_sum_map_sub {α : Type*} (s : Multiset α) (f g : α → ℂ) :
    (s.map fun a ↦ f a - g a).sum = (s.map f).sum - (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma derivative_eq_zero_of_natDegree_zero {p : ℂ[X]} (h : p.natDegree = 0) :
    Polynomial.derivative p = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.derivative_C]

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h ↦ by
  rw [(sub_eq_zero.mp h).symm, norm_one] at hw; exact lt_irrefl 1 hw

private lemma re_inv_one_sub_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < ((1 - w)⁻¹).re := by
  rw [Complex.inv_re]
  refine div_pos ?_ (Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one hw))
  simpa using lt_of_le_of_lt (Complex.re_le_norm w) hw

private lemma norm_one_sub_conj_mul_eq_norm_sub {a z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - starRingEnd ℂ a * z‖ = ‖z - a‖ := by
  have hzz : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  rw [show 1 - starRingEnd ℂ a * z = (starRingEnd ℂ z - starRingEnd ℂ a) * z by rw [sub_mul, hzz],
    norm_mul, ← map_sub, Complex.norm_conj, hz, mul_one]

private lemma inv_one_sub_conj_mul_eq_conj_div {a z : ℂ} (hz : ‖z‖ = 1) :
    (1 - starRingEnd ℂ a * z)⁻¹ = starRingEnd ℂ (z / (z - a)) := by
  have hzz : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; exact zero_ne_one hz
  rw [map_div₀, map_sub,
    show 1 - starRingEnd ℂ a * z = (starRingEnd ℂ z - starRingEnd ℂ a) * z by rw [sub_mul, hzz],
    mul_inv, mul_comm, div_eq_mul_inv]
  congr 1; exact mul_right_cancel₀ hz0 (by rw [inv_mul_cancel₀ hz0, hzz])

private lemma re_div_sub_ge_half {u v : ℂ} (hnorm : ‖v‖ ≤ ‖u‖) (hne : u - v ≠ 0) :
    1 / 2 ≤ (u / (u - v)).re := by
  have hsq : Complex.normSq v ≤ Complex.normSq u := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hre : (u / (u - v)).re =
      (Complex.normSq u - (u.re * v.re + u.im * v.im)) / Complex.normSq (u - v) := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have hsub : Complex.normSq (u - v) =
      Complex.normSq u - 2 * (u.re * v.re + u.im * v.im) + Complex.normSq v := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [hre, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (Complex.normSq_pos.mpr hne)]; linarith

private lemma norm_eval_zero_eq_mahlerMeasure_of_no_disk_roots {R : ℂ[X]} (hR : R ≠ 0)
    (hroots : ∀ z : ℂ, ‖z‖ < 1 → R.eval z ≠ 0) : R.mahlerMeasure = ‖R.eval 0‖ := by
  rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  have hev0 : R.eval 0 = R.leadingCoeff * (R.roots.map fun a ↦ -a).prod := by
    conv_lhs => rw [(IsAlgClosed.splits R).eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_multiset_prod, Multiset.map_map]; simp
  rw [hev0, norm_mul, norm_multiset_prod, Multiset.map_map]
  congr 1; refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha ↦ ?_)
  have hge : 1 ≤ ‖a‖ := by
    by_contra hlt; push Not at hlt; exact hroots a hlt ((Polynomial.mem_roots hR).mp ha)
  simp [max_eq_right hge]

private lemma poly_majorant_R {p : ℂ[X]} (hp : p ≠ 0) (hm_pos : 1 ≤ p.natDegree) :
    ∃ R : ℂ[X], R ≠ 0 ∧ R.mahlerMeasure = (p.natDegree : ℝ) * p.mahlerMeasure ∧
      (∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0 →
        ‖(Polynomial.derivative p).eval z‖ ≤ ‖R.eval z‖ ∧
        ‖(Polynomial.derivative p).eval z / p.eval z‖ ≤
          ‖((p.roots.filter (fun a ↦ ‖a‖ < 1)).map fun a ↦
              (1 - starRingEnd ℂ a * z)⁻¹).sum +
            ((p.roots.filter (fun a ↦ ¬ ‖a‖ < 1)).map fun a ↦ (1 - z / a)⁻¹).sum‖) := by
  set m : ℕ := p.natDegree
  set s₁ : Multiset ℂ := p.roots.filter (fun a ↦ ‖a‖ < 1)
  set s₂ : Multiset ℂ := p.roots.filter (fun a ↦ ¬ ‖a‖ < 1)
  have hs_add : s₁ + s₂ = p.roots := Multiset.filter_add_not (fun a ↦ ‖a‖ < 1) p.roots
  have hs_card : s₁.card + s₂.card = m := by
    rw [← Multiset.card_add, hs_add, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  set M₁ : Multiset ℂ[X] := s₁.map (fun a ↦ 1 - C (starRingEnd ℂ a) * X) with hM₁_def
  set M₂ : Multiset ℂ[X] := s₂.map (fun a ↦ X - C a) with hM₂_def
  set Q : ℂ[X] := C p.leadingCoeff * M₁.prod * M₂.prod
  set R : ℂ[X] := C (m : ℂ) * Q - X * Polynomial.derivative Q
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hQ0_norm : ‖Q.eval 0‖ = p.mahlerMeasure := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, ← hs_add, Multiset.map_add,
      Multiset.prod_add]
    have hM1_0 : M₁.prod.eval 0 = 1 := by
      rw [hM₁_def, eval_multiset_prod, Multiset.map_map,
        Multiset.map_congr rfl (fun a _ ↦ by simp : ∀ a ∈ s₁,
          ((fun q : ℂ[X] ↦ q.eval 0) ∘ fun b ↦ 1 - C (starRingEnd ℂ b) * X) a = 1),
        Multiset.map_const', Multiset.prod_replicate, one_pow]
    have hM2_0 : ‖M₂.prod.eval 0‖ = (s₂.map fun a ↦ max 1 ‖a‖).prod := by
      rw [hM₂_def, eval_multiset_prod, norm_multiset_prod, Multiset.map_map, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun a ha ↦ by
        simp [max_eq_right (not_lt.mp (Multiset.mem_filter.mp ha).2)])
    have hs1_prod : (s₁.map fun a ↦ max 1 ‖a‖).prod = 1 := by
      rw [Multiset.map_congr rfl (fun a ha ↦ max_eq_left (Multiset.mem_filter.mp ha).2.le),
        Multiset.map_const', Multiset.prod_replicate, one_pow]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, hM1_0, mul_one, norm_mul, hM2_0,
      hs1_prod, one_mul]
  have hR0_norm : ‖R.eval 0‖ = (m : ℝ) * p.mahlerMeasure := by simp [R, hQ0_norm]
  have hR_ne : R ≠ 0 := fun hR0 ↦ by
    rw [hR0, Polynomial.eval_zero, norm_zero] at hR0_norm
    linarith [mul_pos (Nat.cast_pos.mpr hm_pos) (Polynomial.mahlerMeasure_pos_of_ne_zero hp)]
  have hRQ_formula : ∀ z : ℂ, Q.eval z ≠ 0 →
      R.eval z / Q.eval z =
        (s₁.map fun a ↦ (1 - starRingEnd ℂ a * z)⁻¹).sum +
        (s₂.map fun a ↦ a / (a - z)).sum := fun z hQz ↦ by
    have hQ_fac : Q = C p.leadingCoeff * (M₁ + M₂).prod := by simp [Q, Multiset.prod_add, mul_assoc]
    have hM12_ne : (M₁ + M₂).prod.eval z ≠ 0 := fun h0 ↦
      hQz (by rw [hQ_fac, Polynomial.eval_mul, h0, mul_zero])
    have hderQ : (Polynomial.derivative Q).eval z / Q.eval z =
      (M₁.map fun q ↦ (Polynomial.derivative q).eval z / q.eval z).sum +
        (M₂.map fun q ↦ (Polynomial.derivative q).eval z / q.eval z).sum := by
      rw [hQ_fac, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, mul_div_mul_left _ _ hlc,
        eval_derivative_prod_div (M₁ + M₂) z hM12_ne, Multiset.map_add, Multiset.sum_add]
    have hM1_sum : z * (M₁.map fun q ↦ (Polynomial.derivative q).eval z / q.eval z).sum =
        (s₁.map fun a ↦ -(starRingEnd ℂ a * z / (1 - starRingEnd ℂ a * z))).sum := by
      rw [hM₁_def, Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ ↦ by
        simp [Function.comp_apply]; ring)
    have hM2_sum : z * (M₂.map fun q ↦ (Polynomial.derivative q).eval z / q.eval z).sum =
        (s₂.map fun a ↦ z / (z - a)).sum := by
      rw [hM₂_def, Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ ↦ by
        simp [Function.comp_apply, div_eq_mul_inv])
    have h1_s1 : ∀ a ∈ s₁, 1 - starRingEnd ℂ a * z ≠ 0 := fun a ha h0 ↦ hM12_ne <| by
      rw [Multiset.prod_add, Polynomial.eval_mul, eval_multiset_prod, hM₁_def, Multiset.map_map,
        Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, ha, by simpa using h0⟩), zero_mul]
    have h1_s2 : ∀ a ∈ s₂, a - z ≠ 0 := fun a ha h0 ↦ hM12_ne <| by
      have hM2z : M₂.prod.eval z = 0 := by
        rw [eval_multiset_prod, hM₂_def, Multiset.map_map]
        exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
          ⟨a, ha, by simp [show z - a = 0 by linear_combination -h0]⟩)
      rw [Multiset.prod_add, Polynomial.eval_mul, hM2z, mul_zero]
    have hstep1 : (s₁.card : ℂ) -
        (s₁.map fun a ↦ -(starRingEnd ℂ a * z / (1 - starRingEnd ℂ a * z))).sum =
        (s₁.map fun a ↦ (1 - starRingEnd ℂ a * z)⁻¹).sum := by
      rw [show (s₁.card : ℂ) = (s₁.map fun _ ↦ (1 : ℂ)).sum by simp [Multiset.map_const'],
        ← multiset_sum_map_sub]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦ by
        have := h1_s1 a ha; field_simp [this]; ring)
    have hstep2 : (s₂.card : ℂ) - (s₂.map fun a ↦ z / (z - a)).sum =
        (s₂.map fun a ↦ a / (a - z)).sum := by
      rw [show (s₂.card : ℂ) = (s₂.map fun _ ↦ (1 : ℂ)).sum by simp [Multiset.map_const'],
        ← multiset_sum_map_sub]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦ by
        have hne := h1_s2 a ha; have hne' : z - a ≠ 0 := fun h ↦ hne (by linear_combination -h)
        field_simp [hne, hne']; ring)
    have hRdiv : R.eval z / Q.eval z =
        (m : ℂ) - z * ((Polynomial.derivative Q).eval z / Q.eval z) := by
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [sub_div, mul_div_cancel_right₀ _ hQz, mul_div_assoc]
    have hm_split : (m : ℂ) = (s₁.card : ℂ) + (s₂.card : ℂ) := by exact_mod_cast hs_card.symm
    rw [hRdiv, hderQ, mul_add, hM1_sum, hM2_sum, hm_split]; linear_combination hstep1 + hstep2
  have hR_no_disk : ∀ z : ℂ, ‖z‖ < 1 → R.eval z ≠ 0 := fun z hz hRz ↦ by
    have hQz : Q.eval z ≠ 0 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, ne_eq, mul_eq_zero, not_or]
      refine ⟨⟨hlc, ?_⟩, ?_⟩
      · rw [hM₁_def, eval_multiset_prod, Multiset.map_map]
        refine multiset_prod_ne_zero _ fun x hx ↦ ?_
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        have ha1 : ‖a‖ < 1 := (Multiset.mem_filter.mp ha).2
        simpa using one_sub_ne_zero_of_norm_lt_one (by
          rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z])
      · rw [hM₂_def, eval_multiset_prod, Multiset.map_map]
        refine multiset_prod_ne_zero _ fun x hx ↦ ?_
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        have ha1 : 1 ≤ ‖a‖ := not_lt.mp (Multiset.mem_filter.mp ha).2
        simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        intro h0; have : z = a := sub_eq_zero.mp h0; rw [this] at hz; linarith
    have hzero := hRQ_formula z hQz; rw [hRz, zero_div] at hzero
    have hre0 : ((s₁.map fun a ↦ (1 - starRingEnd ℂ a * z)⁻¹).sum +
        (s₂.map fun a ↦ a / (a - z)).sum).re = 0 := by rw [← hzero]; simp
    simp only [Complex.add_re, re_multiset_sum, Multiset.map_map] at hre0
    have h1_pos : ∀ a ∈ s₁, 0 < ((1 - starRingEnd ℂ a * z)⁻¹).re := fun a ha ↦
      re_inv_one_sub_pos (by
        have ha1 : ‖a‖ < 1 := (Multiset.mem_filter.mp ha).2
        rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z])
    have h2_pos : ∀ a ∈ s₂, 0 < (a / (a - z)).re := fun a ha ↦ by
      have ha1 : 1 ≤ ‖a‖ := not_lt.mp (Multiset.mem_filter.mp ha).2
      have ha0 : a ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha1; linarith
      rw [show a / (a - z) = (1 - z / a)⁻¹ by field_simp [ha0]]
      exact re_inv_one_sub_pos (by
        rw [norm_div, div_lt_one (lt_of_lt_of_le zero_lt_one ha1)]; exact lt_of_lt_of_le hz ha1)
    have hpos_sum : ∀ {s : Multiset ℂ} {f : ℂ → ℝ}, (∀ a ∈ s, 0 < f a) →
        0 ≤ (s.map f).sum ∧ (s ≠ 0 → 0 < (s.map f).sum) := fun {s f} hf ↦
      ⟨Multiset.sum_nonneg fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; exact (hf a ha).le,
       fun hs ↦ by
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
        obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
        have htnn : 0 ≤ (t.map f).sum := Multiset.sum_nonneg fun x hx ↦ by
          rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
          exact (hf b (Multiset.mem_cons_of_mem hb)).le
        simpa using add_pos_of_pos_of_nonneg (hf a (Multiset.mem_cons_self a t)) htnn⟩
    have ⟨h1_nn, h1_pos'⟩ := hpos_sum h1_pos; have ⟨h2_nn, h2_pos'⟩ := hpos_sum h2_pos
    change (s₁.map fun a ↦ ((1 - starRingEnd ℂ a * z)⁻¹).re).sum +
        (s₂.map fun a ↦ (a / (a - z)).re).sum = 0 at hre0
    by_cases hs1_ne : s₁ = 0
    · have hs2_ne : s₂ ≠ 0 := fun hs20 ↦ by
        have : (0 : ℕ) + 0 = m := by simpa [hs1_ne, hs20] using hs_card
        omega
      exact (add_pos_of_nonneg_of_pos h1_nn (h2_pos' hs2_ne)).ne' hre0
    · exact (add_pos_of_pos_of_nonneg (h1_pos' hs1_ne) h2_nn).ne' hre0
  have hR_mahler : R.mahlerMeasure = (m : ℝ) * p.mahlerMeasure := by
    rw [norm_eval_zero_eq_mahlerMeasure_of_no_disk_roots hR_ne hR_no_disk, hR0_norm]
  refine ⟨R, hR_ne, hR_mahler, fun z hz hpz ↦ ?_⟩
  have hp_fac : p = C p.leadingCoeff * ((s₁.map fun a ↦ X - C a) + M₂).prod := by
    rw [hM₂_def, ← Multiset.map_add, hs_add]; exact (IsAlgClosed.splits p).eq_prod_roots
  have hnorm_QP : ‖Q.eval z‖ = ‖p.eval z‖ := by
    conv_rhs => rw [hp_fac, Multiset.prod_add, ← mul_assoc]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, norm_mul]; congr 2
    rw [hM₁_def, eval_multiset_prod, eval_multiset_prod, norm_multiset_prod, norm_multiset_prod,
      Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by
      simpa using norm_one_sub_conj_mul_eq_norm_sub hz)
  have hQz : Q.eval z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm_QP; exact hpz (norm_eq_zero.mp hnorm_QP.symm)
  have h_ne_s2 : ∀ a ∈ s₂, a - z ≠ 0 := fun a ha h0 ↦ hpz <| by
    have hM2z : M₂.prod.eval z = 0 := by
      rw [eval_multiset_prod, hM₂_def, Multiset.map_map]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
        ⟨a, ha, by simp [show z - a = 0 by linear_combination -h0]⟩)
    rw [hp_fac, Multiset.prod_add, Polynomial.eval_mul, Polynomial.eval_mul, hM2z, mul_zero,
      mul_zero]
  set U : ℂ := (s₁.map fun a ↦ z / (z - a)).sum
  set V : ℂ := (s₂.map fun a ↦ a / (a - z)).sum with hV_def
  have hRQ_UV : R.eval z / Q.eval z = starRingEnd ℂ U + V := by
    rw [hRQ_formula z hQz, star_multiset_sum, Multiset.map_map]; congr 1
    exact congrArg Multiset.sum
      (Multiset.map_congr rfl fun a _ ↦ inv_one_sub_conj_mul_eq_conj_div hz)
  have hP'_UV : z * (Polynomial.derivative p).eval z / p.eval z = U + (s₂.card : ℂ) - V := by
    have hprod_ne : ((s₁.map fun a ↦ X - C a) + M₂).prod.eval z ≠ 0 := fun h0 ↦
      hpz (by rw [hp_fac, Polynomial.eval_mul, h0, mul_zero])
    have hderP : (Polynomial.derivative p).eval z / p.eval z =
        ((s₁.map fun a ↦ X - C a).map fun q ↦ (Polynomial.derivative q).eval z / q.eval z).sum +
        (M₂.map fun q ↦ (Polynomial.derivative q).eval z / q.eval z).sum := by
      conv_lhs => rw [hp_fac]
      rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, mul_div_mul_left _ _ hlc,
        eval_derivative_prod_div _ z hprod_ne, Multiset.map_add, Multiset.sum_add]
    have h1 : z * ((s₁.map fun a ↦ X - C a).map fun q ↦
        (Polynomial.derivative q).eval z / q.eval z).sum = U := by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ ↦ by
        simp [Function.comp_apply, div_eq_mul_inv])
    have h2 : z * (M₂.map fun q ↦ (Polynomial.derivative q).eval z / q.eval z).sum =
        (s₂.card : ℂ) - V := by
      rw [hM₂_def, Multiset.map_map, ← Multiset.sum_map_mul_left,
        show (s₂.card : ℂ) = (s₂.map fun _ ↦ (1 : ℂ)).sum by simp [Multiset.map_const'],
        hV_def, ← multiset_sum_map_sub]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦ by
        have hne := h_ne_s2 a ha; have hne' : z - a ≠ 0 := fun h ↦ hne (by linear_combination -h)
        simp only [Function.comp_apply, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, Polynomial.eval_one, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hne, hne']; ring)
    rw [mul_div_assoc, hderP, mul_add, h1, h2]; ring
  have hU_re : (s₁.card : ℝ) / 2 ≤ U.re := by
    rw [re_multiset_sum, Multiset.map_map,
      show (s₁.card : ℝ) / 2 = (s₁.map fun _ ↦ (1 / 2 : ℝ)).sum by
        simp [Multiset.map_const', div_eq_mul_inv]]
    exact multiset_sum_map_le s₁ _ _ fun a ha ↦
      re_div_sub_ge_half (by rw [hz]; exact (Multiset.mem_filter.mp ha).2.le) (fun h0 ↦ by
        have hlt := (Multiset.mem_filter.mp ha).2
        have : z = a := sub_eq_zero.mp h0; rw [this] at hz; linarith)
  have hV_re : (s₂.card : ℝ) / 2 ≤ V.re := by
    rw [re_multiset_sum, Multiset.map_map,
      show (s₂.card : ℝ) / 2 = (s₂.map fun _ ↦ (1 / 2 : ℝ)).sum by
        simp [Multiset.map_const', div_eq_mul_inv]]
    exact multiset_sum_map_le s₂ _ _ fun a ha ↦
      re_div_sub_ge_half (by rw [hz]; exact not_lt.mp (Multiset.mem_filter.mp ha).2) (h_ne_s2 a ha)
  have hns_le : Complex.normSq (z * (Polynomial.derivative p).eval z / p.eval z) ≤
      Complex.normSq (R.eval z / Q.eval z) := by
    rw [hP'_UV, hRQ_UV]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im,
      add_zero]
    have hfac1 : 0 ≤ 2 * U.re + (s₂.card : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) s₁.card, Nat.cast_nonneg (α := ℝ) s₂.card]
    have hfac2 : 0 ≤ 2 * V.re - (s₂.card : ℝ) := by linarith
    nlinarith
  have hnorm_div_le : ‖(Polynomial.derivative p).eval z / p.eval z‖ ≤ ‖R.eval z / Q.eval z‖ := by
    have h1 : ‖z * (Polynomial.derivative p).eval z / p.eval z‖ ≤ ‖R.eval z / Q.eval z‖ := by
      rw [Complex.norm_def, Complex.norm_def]; exact Real.sqrt_le_sqrt hns_le
    simpa [norm_div, norm_mul, hz] using h1
  refine ⟨?_, ?_⟩
  · rw [norm_div, norm_div, hnorm_QP] at hnorm_div_le
    exact (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hpz)).mp hnorm_div_le
  · refine hnorm_div_le.trans_eq (congrArg norm ?_)
    rw [hRQ_formula z hQz]; congr 1
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦ by
      have ha1 : 1 ≤ ‖a‖ := not_lt.mp (Multiset.mem_filter.mp ha).2
      have ha0 : a ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha1; linarith
      field_simp [ha0])

/-- **Mahler's derivative inequality** (Mahler 1961): for every complex polynomial `p : ℂ[X]`
with `p.natDegree ≤ d`, the Mahler measure of its derivative satisfies
`M(p') ≤ d · M(p)`. -/
theorem mahlerMeasure_derivative_le (p : ℂ[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    (Polynomial.derivative p).mahlerMeasure ≤ (d : ℝ) * p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hdeg0 : p.natDegree = 0
  · rw [derivative_eq_zero_of_natDegree_zero hdeg0, Polynomial.mahlerMeasure_zero]
    positivity [p.mahlerMeasure_nonneg]
  obtain ⟨R, hR_ne, hR_mahler, hcircle⟩ := poly_majorant_R hp (Nat.one_le_iff_ne_zero.mpr hdeg0)
  have hmah_deg :
      (Polynomial.derivative p).mahlerMeasure ≤ (p.natDegree : ℝ) * p.mahlerMeasure := by
    by_cases hp' : Polynomial.derivative p = 0
    · rw [hp', Polynomial.mahlerMeasure_zero]; positivity [p.mahlerMeasure_nonneg]
    rw [← hR_mahler, Polynomial.mahlerMeasure_def_of_ne_zero hp',
      Polynomial.mahlerMeasure_def_of_ne_zero hR_ne]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine intervalIntegral.integral_mono_ae_restrict (by positivity)
      (Polynomial.derivative p).intervalIntegrable_mahlerMeasure R.intervalIntegrable_mahlerMeasure
      ?_
    have hbad_fin : ({θ : ℝ | θ ∈ Set.uIoc 0 (2 * π) ∧ (p.eval (circleMap 0 1 θ) = 0 ∨
        (Polynomial.derivative p).eval (circleMap 0 1 θ) = 0)}).Finite :=
      Set.Finite.of_finite_image (f := circleMap 0 1)
        ((p * Polynomial.derivative p).roots.finite_toSet.subset fun z ⟨θ, ⟨_, hz⟩, ht⟩ ↦
          ht ▸ (Polynomial.mem_roots (mul_ne_zero hp hp')).mpr
            (by simpa [Polynomial.eval_mul] using hz))
        ((injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)).mono fun _ h ↦ h.1)
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * π) →
        p.eval (circleMap 0 1 θ) ≠ 0 ∧ (Polynomial.derivative p).eval (circleMap 0 1 θ) ≠ 0 := by
      rw [ae_iff, show {θ : ℝ | ¬ (θ ∈ Set.uIoc 0 (2 * π) → p.eval (circleMap 0 1 θ) ≠ 0 ∧
            (Polynomial.derivative p).eval (circleMap 0 1 θ) ≠ 0)} =
          {θ : ℝ | θ ∈ Set.uIoc 0 (2 * π) ∧ (p.eval (circleMap 0 1 θ) = 0 ∨
            (Polynomial.derivative p).eval (circleMap 0 1 θ) = 0)} from by
        ext θ; simp only [Set.mem_ofPred_eq]; tauto]
      exact hbad_fin.measure_zero volume
    rw [Filter.EventuallyLE, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π), ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with θ hθ hmem
    exact Real.log_le_log (norm_pos_iff.mpr (hθ hmem).2)
      (hcircle _ (by simp [circleMap]) (hθ hmem).1).1
  exact hmah_deg.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) p.mahlerMeasure_nonneg)

end MahlerDerivative

section SparseMahler

private def reciprocalPoly (d : ℕ) (q : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (d - i) (q.coeff i)

private lemma coeff_reciprocalPoly {d : ℕ} {q : ℂ[X]} {j : ℕ} (hj : j ≤ d) :
    (reciprocalPoly d q).coeff j = q.coeff (d - j) := by
  classical
  rw [reciprocalPoly, coeff_finset_sum_poly, Finset.sum_eq_single (d - j)]
  · rw [Polynomial.coeff_monomial, show d - (d - j) = j by omega]; exact Finsupp.single_eq_same
  · intro i hi hne; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (by omega)
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim

private lemma natDegree_reciprocalPoly_le (d : ℕ) (q : ℂ[X]) :
    (reciprocalPoly d q).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [reciprocalPoly, coeff_finset_sum_poly]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (by omega)

private lemma eval_reciprocalPoly {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (reciprocalPoly d q).eval z = z ^ d * q.eval z⁻¹ := by
  rw [reciprocalPoly, eval_finset_sum_poly,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_monomial]
  have hpow : z ^ (d - i) = z ^ d * (z⁻¹) ^ i := by
    rw [inv_pow, ← zpow_natCast z d, ← zpow_natCast z i, ← zpow_natCast z (d - i),
      ← zpow_neg, ← zpow_add₀ hz]; congr 1; omega
  rw [hpow]; ring

private lemma norm_reciprocalPoly_circleMap {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d) (θ : ℝ) :
    ‖(reciprocalPoly d q).eval (circleMap 0 1 θ)‖ = ‖q.eval (circleMap 0 1 (2 * π - θ))‖ := by
  have hz0 : circleMap 0 1 θ ≠ 0 := by simp [circleMap]
  have hinv : (circleMap 0 1 θ)⁻¹ = circleMap 0 1 (2 * π - θ) := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_neg]
    rw [show (↑(2 * π - θ) : ℂ) * Complex.I = (2 * π * Complex.I) + (-(↑θ * Complex.I)) by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [eval_reciprocalPoly hq hz0, norm_mul, norm_pow,
    show ‖circleMap 0 1 θ‖ = 1 by simp [circleMap], one_pow, one_mul, hinv]

private lemma mahlerMeasure_reciprocalPoly {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d) :
    (reciprocalPoly d q).mahlerMeasure = q.mahlerMeasure := by
  by_cases hq0 : q = 0
  · subst hq0; simp [reciprocalPoly]
  have hrec0 : reciprocalPoly d q ≠ 0 := fun h0 ↦ hq0 <| by
    ext j; by_cases hj : j ≤ d
    · have := congrArg (fun r : ℂ[X] ↦ r.coeff (d - j)) h0
      rw [coeff_reciprocalPoly (by omega), show d - (d - j) = j by omega] at this
      simpa using this
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [Polynomial.mahlerMeasure_def_of_ne_zero hrec0, Polynomial.mahlerMeasure_def_of_ne_zero hq0]
  congr 2; simp_rw [norm_reciprocalPoly_circleMap hq]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun θ ↦ Real.log ‖q.eval (circleMap 0 1 θ)‖) (2 * π) (a := (0 : ℝ)) (b := 2 * π)

private lemma support_card_reciprocalPoly {d : ℕ} {q : ℂ[X]} (hq : q.natDegree ≤ d) :
    (reciprocalPoly d q).support.card = q.support.card := by
  refine Finset.card_bij (fun j _ ↦ d - j) ?_ ?_ ?_
  · intro j hj
    have hj_le := (Polynomial.le_natDegree_of_mem_supp j hj).trans (natDegree_reciprocalPoly_le d q)
    rw [Polynomial.mem_support_iff] at hj ⊢; rwa [coeff_reciprocalPoly hj_le] at hj
  · intro j₁ hj₁ j₂ hj₂ h
    have h1 := (Polynomial.le_natDegree_of_mem_supp j₁ hj₁).trans (natDegree_reciprocalPoly_le d q)
    have h2 := (Polynomial.le_natDegree_of_mem_supp j₂ hj₂).trans (natDegree_reciprocalPoly_le d q)
    omega
  · intro i hi; have hi_le := (Polynomial.le_natDegree_of_mem_supp i hi).trans hq
    refine ⟨d - i, ?_, by omega⟩
    rw [Polynomial.mem_support_iff, coeff_reciprocalPoly (by omega), show d - (d - i) = i by omega]
    exact Polynomial.mem_support_iff.mp hi

private lemma support_card_derivative_lt {r : ℂ[X]} (hr0 : r.coeff 0 ≠ 0) :
    (Polynomial.derivative r).support.card + 1 ≤ r.support.card := by
  have h0_mem : (0 : ℕ) ∈ r.support := Polynomial.mem_support_iff.mpr hr0
  have hcard_erase : (r.support.erase 0).card + 1 = r.support.card := by
    rw [Finset.card_erase_of_mem h0_mem]; have := Finset.card_pos.mpr ⟨0, h0_mem⟩; omega
  have hinj : (Polynomial.derivative r).support.card ≤ (r.support.erase 0).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ j + 1) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
    rw [Finset.mem_coe, Finset.mem_erase, Polynomial.mem_support_iff]
    refine ⟨Nat.succ_ne_zero j, fun h ↦ ?_⟩
    rw [Finset.mem_coe, Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hj
    exact hj (by simp [h])
  omega

private lemma eval_mul_natDegree_eq_add_derivative_reciprocal {d : ℕ} {q : ℂ[X]}
    (hq : q.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (d : ℂ) * q.eval z = z * (Polynomial.derivative q).eval z +
      z ^ (d - 1) * (Polynomial.derivative (reciprocalPoly d q)).eval z⁻¹ := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [derivative_eq_zero_of_natDegree_zero (Nat.le_zero.mp hq),
      derivative_eq_zero_of_natDegree_zero (Nat.le_zero.mp (natDegree_reciprocalPoly_le 0 q))]
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  have hder_q : z * (Polynomial.derivative q).eval z =
      ∑ i ∈ Finset.range (d + 1), (i : ℂ) * q.coeff i * z ^ i := by
    have hdeg : (Polynomial.derivative q).natDegree < d + 1 :=
      lt_of_le_of_lt ((Polynomial.natDegree_derivative_le (p := q)).trans (Nat.sub_le _ _))
        (Nat.lt_succ_of_le hq)
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum,
      Finset.sum_range_succ' (fun i ↦ (i : ℂ) * q.coeff i * z ^ i) d]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, zero_mul, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.coeff_derivative]; push_cast; rw [pow_succ']; ring
  have hder_rec : z ^ (d - 1) * (Polynomial.derivative (reciprocalPoly d q)).eval z⁻¹ =
      ∑ i ∈ Finset.range (d + 1), ((d - i : ℕ) : ℂ) * q.coeff i * z ^ i := by
    have hdeg : (Polynomial.derivative (reciprocalPoly d q)).natDegree < d + 1 :=
      lt_of_le_of_lt ((Polynomial.natDegree_derivative_le (p := reciprocalPoly d q)).trans
        (Nat.sub_le _ _)) (Nat.lt_succ_of_le (natDegree_reciprocalPoly_le d q))
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum, Finset.sum_range_succ,
      Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_reciprocalPoly_le d q) (Nat.lt_succ_self d)),
      zero_mul, zero_mul, mul_zero, add_zero, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.sum_range_reflect (fun j ↦
      z ^ (d - 1) * ((Polynomial.derivative (reciprocalPoly d q)).coeff j * (z⁻¹) ^ j)) d]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    have hidx : d - 1 - i + 1 = d - i := by omega
    have hcast : ((d - 1 - i : ℕ) : ℂ) + 1 = ((d - i : ℕ) : ℂ) := by exact_mod_cast hidx
    rw [Polynomial.coeff_derivative, hidx, hcast, coeff_reciprocalPoly (by omega),
      show d - (d - i) = i by omega, inv_pow, ← zpow_natCast z (d - 1),
      ← zpow_natCast z (d - 1 - i), ← zpow_natCast z i]
    have hpow : z ^ ((d - 1 : ℕ) : ℤ) * (z ^ ((d - 1 - i : ℕ) : ℤ))⁻¹ = z ^ (i : ℤ) := by
      rw [← zpow_neg, ← zpow_add₀ hz]; congr 1; omega
    calc
      z ^ ((d - 1 : ℕ) : ℤ) * (q.coeff i * ((d - i : ℕ) : ℂ) * (z ^ ((d - 1 - i : ℕ) : ℤ))⁻¹)
        = ((d - i : ℕ) : ℂ) * q.coeff i *
            (z ^ ((d - 1 : ℕ) : ℤ) * (z ^ ((d - 1 - i : ℕ) : ℤ))⁻¹) := by ring
      _ = ((d - i : ℕ) : ℂ) * q.coeff i * z ^ (i : ℤ) := by rw [hpow]
  rw [hder_q, hder_rec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcast : (i : ℂ) + ((d - i : ℕ) : ℂ) = (d : ℂ) := by
    exact_mod_cast Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  linear_combination q.coeff i * z ^ i * hcast.symm

private lemma natDegree_reciprocalPoly_eq {q : ℂ[X]} (hq0 : q.coeff 0 ≠ 0) :
    (reciprocalPoly q.natDegree q).natDegree = q.natDegree :=
  le_antisymm (natDegree_reciprocalPoly_le _ _) (Polynomial.le_natDegree_of_ne_zero
    (by rw [coeff_reciprocalPoly le_rfl, Nat.sub_self]; exact hq0))

private lemma mahlerMeasure_X_pow (t : ℕ) : (X ^ t : ℂ[X]).mahlerMeasure = 1 := by
  have hX : (X : ℂ[X]).mahlerMeasure = 1 := by simpa using Polynomial.mahlerMeasure_X_sub_C 0
  induction t with
  | zero => simp | succ s ih => simp [pow_succ, Polynomial.mahlerMeasure_mul, ih, hX]

private lemma eq_monomial_of_support_card_le_one {p : ℂ[X]} (hp : p ≠ 0)
    (hc : p.support.card ≤ 1) :
    ∃ m : ℕ, p.coeff m ≠ 0 ∧ p = Polynomial.monomial m (p.coeff m) := by
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp
    (le_antisymm hc (Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hp)))
  have hp_mon : p = Polynomial.monomial m (p.coeff m) := by
    ext j; by_cases hj : j = m
    · subst hj; simp
    · rw [Polynomial.notMem_support_iff.mp (by rw [hm]; simpa using hj), Polynomial.coeff_monomial]
      exact (Finsupp.single_eq_of_ne (a := m) (a' := j) (b := p.coeff m) hj).symm
  exact ⟨m, fun h0 ↦ hp (by rw [hp_mon, h0, map_zero]), hp_mon⟩

private lemma factor_X_pow_mul_nz {p : ℂ[X]} (hp : p ≠ 0) (hp2 : 2 ≤ p.support.card) :
    ∃ (t : ℕ) (q : ℂ[X]), p = X ^ t * q ∧ q ≠ 0 ∧ q.coeff 0 ≠ 0 ∧
      q.support.card = p.support.card ∧ 1 ≤ q.natDegree := by
  have hsupp_ne := Polynomial.support_nonempty.mpr hp; set t := p.support.min' hsupp_ne
  set q : ℂ[X] := ∑ j ∈ p.support, Polynomial.monomial (j - t) (p.coeff j)
  have hp_eq : p = X ^ t * q := by
    ext j; rw [Polynomial.coeff_X_pow_mul']
    split_ifs with htj
    · rw [coeff_finset_sum_poly]
      by_cases hmem : j ∈ p.support
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_same.symm
        · intro i hi _; have := Finset.min'_le _ i hi
          rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (by omega)
        · exact fun hnot ↦ (hnot hmem).elim
      · rw [Polynomial.notMem_support_iff.mp hmem]; symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have := Finset.min'_le _ i hi; rw [Polynomial.coeff_monomial]
        exact Finsupp.single_eq_of_ne (fun h ↦ hmem (by rwa [show j = i by omega]))
    · exact Polynomial.notMem_support_iff.mp fun hmem ↦ htj (Finset.min'_le _ j hmem)
  have hq_coeff0 : q.coeff 0 ≠ 0 := by
    have ht_mem := Finset.min'_mem _ hsupp_ne
    have hq0 : q.coeff 0 = p.coeff t := by
      rw [coeff_finset_sum_poly, Finset.sum_eq_single t]
      · rw [Polynomial.coeff_monomial, Nat.sub_self]; exact Finsupp.single_eq_same
      · intro i hi _; have := Finset.min'_le _ i hi
        rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne (by omega)
      · exact fun hnot ↦ (hnot ht_mem).elim
    rw [hq0]; exact Polynomial.mem_support_iff.mp ht_mem
  have hq_ne : q ≠ 0 := fun h0 ↦ hq_coeff0 (by simp [h0])
  have hq_card : q.support.card = p.support.card :=
    Finset.card_bij (fun i _ ↦ i + t)
      (fun i hi ↦ by
        rw [Polynomial.mem_support_iff] at hi ⊢
        have := congrArg (fun r : ℂ[X] ↦ r.coeff (i + t)) hp_eq
        rw [Polynomial.coeff_X_pow_mul'] at this; simpa [this] using hi)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        have hj_ge := Finset.min'_le _ j hj
        refine ⟨j - t, ?_, by omega⟩
        rw [Polynomial.mem_support_iff]
        have := congrArg (fun r : ℂ[X] ↦ r.coeff j) hp_eq
        rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ (h hj_ge).elim)] at this
        rw [← this]; exact Polynomial.mem_support_iff.mp hj)
  have hd_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have hsub : q.support ⊆ {0} := fun i hi ↦ by
      have : i ≤ 0 := (by omega : q.natDegree = 0) ▸ Polynomial.le_natDegree_of_mem_supp i hi
      simp [Nat.le_zero.mp this]
    have : q.support.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp); omega
  exact ⟨t, q, hp_eq, hq_ne, hq_coeff0, hq_card, hd_pos⟩

private lemma reciprocal_deriv_support_card_le {q : ℂ[X]} (hq : q ≠ 0) (hq0 : q.coeff 0 ≠ 0) :
    (Polynomial.derivative q).support.card + 1 ≤ q.support.card ∧
      (Polynomial.derivative (reciprocalPoly q.natDegree q)).support.card + 1 ≤ q.support.card ∧
      (reciprocalPoly q.natDegree q).natDegree = q.natDegree ∧
      reciprocalPoly q.natDegree q ≠ 0 := by
  have hrec0 : (reciprocalPoly q.natDegree q).coeff 0 ≠ 0 := by
    rw [coeff_reciprocalPoly (Nat.zero_le _), Nat.sub_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq
  refine ⟨support_card_derivative_lt hq0, ?_, natDegree_reciprocalPoly_eq hq0,
    fun h0 ↦ hrec0 (by simp [h0])⟩
  have h1 := support_card_derivative_lt hrec0
  rw [support_card_reciprocalPoly (q := q) le_rfl] at h1; exact h1

private lemma norm_eval_le_of_deriv_bounds {q : ℂ[X]} (hq_deg : 1 ≤ q.natDegree)
    {z : ℂ} (hz : ‖z‖ = 1) {B : ℝ}
    (hb1 : ‖(Polynomial.derivative q).eval z‖ ≤ (q.natDegree : ℝ) * B)
    (hb2 : ‖(Polynomial.derivative (reciprocalPoly q.natDegree q)).eval z⁻¹‖ ≤
      (q.natDegree : ℝ) * B) :
    ‖q.eval z‖ ≤ 2 * B := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hd_mul : (q.natDegree : ℝ) * ‖q.eval z‖ ≤ (q.natDegree : ℝ) * (2 * B) := by
    rw [show (q.natDegree : ℝ) * ‖q.eval z‖ = ‖(q.natDegree : ℂ) * q.eval z‖ by
        rw [norm_mul, Complex.norm_natCast],
      eval_mul_natDegree_eq_add_derivative_reciprocal (q := q) le_rfl hz0]
    calc
      ‖z * (Polynomial.derivative q).eval z +
          z ^ (q.natDegree - 1) *
            (Polynomial.derivative (reciprocalPoly q.natDegree q)).eval z⁻¹‖
        ≤ ‖z * (Polynomial.derivative q).eval z‖ +
          ‖z ^ (q.natDegree - 1) *
            (Polynomial.derivative (reciprocalPoly q.natDegree q)).eval z⁻¹‖ := norm_add_le _ _
      _ = ‖(Polynomial.derivative q).eval z‖ +
          ‖(Polynomial.derivative (reciprocalPoly q.natDegree q)).eval z⁻¹‖ := by
          simp [norm_pow, hz]
      _ ≤ (q.natDegree : ℝ) * B + (q.natDegree : ℝ) * B := add_le_add hb1 hb2
      _ = (q.natDegree : ℝ) * (2 * B) := by ring
  exact le_of_mul_le_mul_left hd_mul (Nat.cast_pos.mpr hq_deg)

/-- **Sharp sparse Mahler supremum bound**: for every `p : ℂ[X]` with at most `n ≥ 1` nonzero
coefficients and every `z : ℂ` on the unit circle (`‖z‖ = 1`),
`‖p.eval z‖ ≤ 2 ^ (n - 1) * p.mahlerMeasure`. -/
theorem norm_eval_le_two_pow_mul_mahlerMeasure (p : ℂ[X]) (n : ℕ) (hn : 1 ≤ n)
    (hcard : p.support.card ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval z‖ ≤ (2 : ℝ) ^ (n - 1) * p.mahlerMeasure := by
  induction n generalizing p z with
  | zero => omega
  | succ k ih =>
    by_cases hp : p = 0
    · simp [hp]
    cases k with
    | zero =>
      obtain ⟨m, hc0, hp_mon⟩ := eq_monomial_of_support_card_le_one hp hcard
      have hmah : p.mahlerMeasure = ‖p.coeff m‖ := by
        have hmon_ne : Polynomial.monomial m (p.coeff m) ≠ 0 := by rwa [← hp_mon]
        conv_lhs => rw [hp_mon]
        rw [Polynomial.mahlerMeasure, ite_eq_left_iff.mpr (fun h ↦ (h hmon_ne).elim),
          Polynomial.logMahlerMeasure_monomial, Real.exp_log (norm_pos_iff.mpr hc0)]
      rw [Nat.add_sub_cancel, pow_zero, one_mul, hmah]
      conv_lhs => rw [hp_mon]; simp [Polynomial.eval_monomial, hz]
    | succ k' =>
      by_cases hle : p.support.card ≤ k' + 1
      · exact (ih p (by omega) hle hz).trans <| mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) p.mahlerMeasure_nonneg
      obtain ⟨t, q, hp_eq, hq_ne, hq_coeff0, hq_card, hd_pos⟩ := factor_X_pow_mul_nz hp (by omega)
      have hnorm_pq : ‖p.eval z‖ = ‖q.eval z‖ := by
        rw [hp_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul,
          norm_pow, hz, one_pow, one_mul]
      have hmah_pq : p.mahlerMeasure = q.mahlerMeasure := by
        rw [hp_eq, Polynomial.mahlerMeasure_mul, mahlerMeasure_X_pow, one_mul]
      set d := q.natDegree; set qrec := reciprocalPoly d q
      obtain ⟨hder_q, hder_rec, _, _⟩ := reciprocal_deriv_support_card_le hq_ne hq_coeff0
      change (Polynomial.derivative qrec).support.card + 1 ≤ q.support.card at hder_rec
      have hzinv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k' := pow_nonneg (by norm_num) k'
      have hbound1 : ‖(Polynomial.derivative q).eval z‖ ≤
          (d : ℝ) * ((2 : ℝ) ^ k' * q.mahlerMeasure) := (ih _ (by omega) (by omega) hz).trans <| by
        simpa [mul_left_comm] using mul_le_mul_of_nonneg_left
          (mahlerMeasure_derivative_le q d le_rfl) hpow_nn
      have hbound2 : ‖(Polynomial.derivative qrec).eval z⁻¹‖ ≤
          (d : ℝ) * ((2 : ℝ) ^ k' * q.mahlerMeasure) :=
        (ih _ (by omega) (by omega) hzinv).trans <| by
          have hbm := mul_le_mul_of_nonneg_left
            (mahlerMeasure_derivative_le qrec d (natDegree_reciprocalPoly_le d q)) hpow_nn
          rw [mahlerMeasure_reciprocalPoly (q := q) le_rfl] at hbm; simpa [mul_left_comm] using hbm
      rw [hnorm_pq, hmah_pq, Nat.add_sub_cancel]
      exact (norm_eval_le_of_deriv_bounds hd_pos hz hbound1 hbound2).trans_eq
        (by rw [pow_succ]; ring)

end SparseMahler

section Turan1D

private lemma integrableOn_log_norm_eval_Ico (p : ℂ[X]) :
    IntegrableOn (fun t : ℝ ↦ Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖)
      (Set.Ico (0 : ℝ) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp <| by
    simpa [mul_zero, mul_one] using p.intervalIntegrable_mahlerMeasure.comp_mul_left (c := 2 * π)

private lemma finite_zeros_on_Ico {p : ℂ[X]} (hp : p ≠ 0) :
    ({t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ p.eval (circleMap 0 1 (2 * π * t)) = 0}).Finite := by
  refine Set.Finite.of_finite_image (f := fun t ↦ circleMap 0 1 (2 * π * t))
    (p.roots.finite_toSet.subset fun z ⟨t, ⟨_, h0⟩, ht⟩ ↦
      ht ▸ (Polynomial.mem_roots hp).mpr h0) fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (by simpa [circleMap] using heq)
  have hk' : (2 * π * t₁ : ℝ) = 2 * π * t₂ + (k : ℝ) * (2 * π) := by
    have := congrArg Complex.im hk; simp at this; linarith
  have hk_eq : (k : ℝ) = t₁ - t₂ :=
    mul_right_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by linarith)
  have hk0 : k = 0 := by
    have h2 : |k| < 1 := by
      exact_mod_cast (show (|k| : ℝ) < 1 by
        simpa [Int.cast_abs, hk_eq] using abs_lt.mpr
          ⟨by linarith [ht₁.1.1, ht₂.1.2], by linarith [ht₁.1.2, ht₂.1.1]⟩)
    exact abs_lt.mp h2 |> fun ⟨_, _⟩ ↦ by omega
  rw [hk0, Int.cast_zero] at hk_eq; linarith

private lemma norm_circleMap_unit (t : ℝ) : ‖circleMap 0 1 (2 * π * t)‖ = 1 := by
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

private lemma ae_eval_circle_ne_zero {p : ℂ[X]} (hp : p ≠ 0) {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1) :
    ∀ᵐ t ∂(volume.restrict E), p.eval (circleMap 0 1 (2 * π * t)) ≠ 0 := by
  rw [ae_restrict_iff' hE_meas]
  have hae : ∀ᵐ t ∂volume, ¬ (t ∈ Set.Ico (0 : ℝ) 1 ∧
      p.eval (circleMap 0 1 (2 * π * t)) = 0) := by
    rw [ae_iff]; simpa only [not_not] using (finite_zeros_on_Ico hp).measure_zero volume
  filter_upwards [hae] with t ht htE h0; exact ht ⟨hE_sub htE, h0⟩

private lemma integrableOn_norm_sq_Ico (p : ℂ[X]) :
    IntegrableOn (fun t : ℝ ↦ ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2)
      (Set.Ico (0 : ℝ) 1) volume :=
  (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private lemma integral_log_norm_sq_le_vol_mul_log {p : ℂ[X]} (hp : p ≠ 0)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Ico (0 : ℝ) 1)
    (hA_pos : 0 < (volume A).toReal) {M : ℝ} (hM_pos : 0 < M)
    (hI_le : ∫ t in A, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2 ≤ M) :
    2 * ∫ t in A, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖ ≤
      (volume A).toReal * Real.log (M / (volume A).toReal) := by
  set a : ℝ := (volume A).toReal
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hA_sub)
  have hint_log := (integrableOn_log_norm_eval_Ico p).mono_set hA_sub
  have hint_sq := (integrableOn_norm_sq_Ico p).mono_set hA_sub
  have hint_const : IntegrableOn (fun _ : ℝ ↦ Real.log (M / a)) A volume :=
    integrableOn_const hA_fin
  have hint_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) A volume := integrableOn_const hA_fin
  have hmono : ∫ t in A, (2 * Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖ - Real.log (M / a)) ≤
      ∫ t in A, (‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2 / (M / a) - 1) := by
    refine integral_mono_ae ((hint_log.const_mul 2).sub hint_const)
      ((hint_sq.div_const (M / a)).sub hint_one) ?_
    filter_upwards [ae_eval_circle_ne_zero hp hA_meas hA_sub] with t ht
    have hpos_sq := sq_pos_of_pos (norm_pos_iff.mpr ht)
    have hMa : 0 < M / a := div_pos hM_pos hA_pos
    rw [show 2 * Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖ - Real.log (M / a) =
        Real.log (‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2 / (M / a)) by
      rw [Real.log_div hpos_sq.ne' hMa.ne', Real.log_pow]; push_cast; rfl]
    exact Real.log_le_sub_one_of_pos (div_pos hpos_sq hMa)
  rw [integral_sub (hint_log.const_mul 2) hint_const, integral_const_mul,
    integral_sub (hint_sq.div_const (M / a)) hint_one, integral_div] at hmono
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hmono
  have hdiv_le : (∫ t in A, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2) / (M / a) ≤ a := by
    rw [div_le_iff₀ (div_pos hM_pos hA_pos)]; exact hI_le.trans_eq (by field_simp [hA_pos.ne'])
  linarith

private lemma herglotz_cont_diff (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ < 1) :
    ContinuousOn (fun z ↦ (W.map fun w ↦ (1 - w * z)⁻¹).sum) (Metric.closedBall 0 1) ∧
      DifferentiableOn ℂ (fun z ↦ (W.map fun w ↦ (1 - w * z)⁻¹).sum) (Metric.ball 0 1) := by
  induction W using Multiset.induction_on with
  | empty => exact ⟨by simp [continuousOn_const], by simp [differentiableOn_const]⟩
  | cons w W ih =>
    have hw_lt : ‖w‖ < 1 := hW w (Multiset.mem_cons_self w W)
    have hih := ih fun u hu ↦ hW u (Multiset.mem_cons_of_mem hu)
    have hnz : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 1 - w * z ≠ 0 := fun z hz ↦ by
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact one_sub_ne_zero_of_norm_lt_one <| by
        rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) hz1) hw_lt
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine ⟨((continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.inv₀ hnz).add
        hih.1,
      ((differentiableOn_id.const_mul w).const_sub (1 : ℂ)).inv
        (fun z hz ↦ hnz z (Metric.ball_subset_closedBall hz)) |>.add hih.2⟩

private lemma herglotz_weak_one_one (W : Multiset ℂ) (hW : ∀ w ∈ W, ‖w‖ < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧
        lam ≤ ‖(W.map fun w ↦ (1 - w * circleMap 0 1 (2 * π * t))⁻¹).sum‖} ≤
      ENNReal.ofReal (2 * (W.card : ℝ) / lam) := by
  let H : ℂ → ℂ := fun z ↦ (W.map fun w ↦ (1 - w * z)⁻¹).sum
  have hre_H : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, 0 ≤ (H z).re := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simp only [H, re_multiset_sum, Multiset.map_map]
    refine Multiset.sum_nonneg fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
    exact (re_inv_one_sub_pos <| by
      rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) hz1) (hW w hw)).le
  have hne_denom : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (lam : ℂ) + H z ≠ 0 := fun z hz h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this; linarith [hre_H z hz]
  obtain ⟨hH_cont, hH_diff⟩ := herglotz_cont_diff W hW
  let g : ℂ → ℂ := fun z ↦ 1 - (lam : ℂ) / ((lam : ℂ) + H z)
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_const.sub (continuousOn_const.div (continuousOn_const.add hH_cont) hne_denom)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const (lam : ℂ)).div
      (hH_diff.const_add (lam : ℂ)) fun z hz ↦ hne_denom z (Metric.ball_subset_closedBall hz))
  have hg_dcl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) |1|) :=
    ⟨by simpa [abs_one] using hg_diff,
      by simpa [abs_one, closure_ball (0 : ℂ) one_ne_zero] using hg_cont⟩
  have hg0_re : (g 0).re ≤ (W.card : ℝ) / lam := by
    have hH0 : H 0 = (W.card : ℂ) := by simp [H, Multiset.map_const']
    have hne : (lam : ℂ) + (W.card : ℂ) ≠ 0 := by
      simpa [hH0] using hne_denom 0 (Metric.mem_closedBall_self zero_le_one)
    have h0 : g 0 = (W.card : ℂ) / ((lam : ℂ) + (W.card : ℂ)) := by
      simp only [g, hH0]; field_simp [hne]; ring
    rw [show (g 0).re = (W.card : ℝ) / (lam + (W.card : ℝ)) by
      rw [h0, ← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_div,
        Complex.ofReal_re]]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlam
      (by linarith [Nat.cast_nonneg (α := ℝ) W.card])
  let φ : ℝ → ℝ := fun t ↦ (g (circleMap 0 1 (2 * π * t))).re
  have havg_re : ∫ t in Set.Ico (0 : ℝ) 1, φ t ≤ (W.card : ℝ) / lam := by
    have h1 := Complex.reCLM.circleAverage_comp_comm
      ((hg_cont.mono Metric.sphere_subset_closedBall).circleIntegrable zero_le_one)
    change circleAverage (fun z ↦ (g z).re) 0 1 = (circleAverage g 0 1).re at h1
    rw [hg_dcl.circleAverage, circleAverage_def, smul_eq_mul] at h1
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x ↦ (g (circleMap 0 1 x)).re) (show (2 * π : ℝ) ≠ 0 by positivity) (a := 0) (b := 1)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at h1
    change ∫ t in Set.Ico (0 : ℝ) 1, φ t ≤ (W.card : ℝ) / lam; linarith
  have hmem_cb : ∀ t : ℝ, circleMap 0 1 (2 * π * t) ∈ Metric.closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_unit]
  have hφ_cont : Continuous φ := Complex.continuous_re.comp (hg_cont.comp_continuous
    ((continuous_circleMap 0 1).comp (continuous_const.mul continuous_id)) hmem_cb)
  have hre_formula : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (g z).re = ((H z).re * (lam + (H z).re) + (H z).im ^ 2) /
        Complex.normSq ((lam : ℂ) + H z) := fun z hz ↦ by
    have hne := hne_denom z hz
    rw [show g z = H z / ((lam : ℂ) + H z) by simp only [g]; field_simp [hne]; ring,
      div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hφ_nn : 0 ≤ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] φ := Filter.Eventually.of_forall fun t ↦ by
    rw [show φ t = (g (circleMap 0 1 (2 * π * t))).re from rfl, hre_formula _ (hmem_cb t)]
    exact div_nonneg
      (by have := hre_H _ (hmem_cb t); nlinarith [sq_nonneg (H (circleMap 0 1 (2 * π * t))).im])
      (Complex.normSq_nonneg _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hφ_nn
    (hφ_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) (1 / 2 : ℝ)
  rw [Measure.real_def] at hmarkov
  have hsub : {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ lam ≤ ‖H (circleMap 0 1 (2 * π * t))‖} ⊆
      {t : ℝ | 1 / 2 ≤ φ t} ∩ Set.Ico (0 : ℝ) 1 := fun t ⟨htIco, hlam_le⟩ ↦ by
    refine ⟨?_, htIco⟩; change 1 / 2 ≤ (g (circleMap 0 1 (2 * π * t))).re
    rw [hre_formula _ (hmem_cb t), div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
      (Complex.normSq_pos.mpr (hne_denom _ (hmem_cb t)))]
    have hns_eq : Complex.normSq ((lam : ℂ) + H (circleMap 0 1 (2 * π * t))) =
        (lam + (H (circleMap 0 1 (2 * π * t))).re) ^ 2 +
          (H (circleMap 0 1 (2 * π * t))).im ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have hsq_u : lam ^ 2 ≤ (H (circleMap 0 1 (2 * π * t))).re ^ 2 +
        (H (circleMap 0 1 (2 * π * t))).im ^ 2 := by
      rw [show (H (circleMap 0 1 (2 * π * t))).re ^ 2 + (H (circleMap 0 1 (2 * π * t))).im ^ 2 =
          Complex.normSq (H (circleMap 0 1 (2 * π * t))) by rw [Complex.normSq_apply]; ring,
        Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ hlam.le hlam_le 2
    rw [hns_eq]; nlinarith
  have hmeas_le : volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ lam ≤ ‖H (circleMap 0 1 (2 * π * t))‖} ≤
      (volume.restrict (Set.Ico (0 : ℝ) 1)) {t : ℝ | 1 / 2 ≤ φ t} := by
    rw [Measure.restrict_apply' measurableSet_Ico]; exact measure_mono hsub
  have hfin_rhs : (volume.restrict (Set.Ico (0 : ℝ) 1)) {t : ℝ | 1 / 2 ≤ φ t} ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤)
      (by rw [Measure.restrict_apply' measurableSet_Ico]; exact measure_mono Set.inter_subset_right)
  have hfin_lhs :
      volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ lam ≤ ‖H (circleMap 0 1 (2 * π * t))‖} ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono fun _ h ↦ h.1)
  have hle_half : 1 / 2 * (volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧
        lam ≤ ‖H (circleMap 0 1 (2 * π * t))‖}).toReal ≤ (W.card : ℝ) / lam :=
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin_rhs hmeas_le) (by norm_num)).trans
      (hmarkov.trans havg_re)
  refine (ENNReal.le_ofReal_iff_toReal_le hfin_lhs (by positivity)).mpr ?_
  rw [mul_div_assoc]; linarith

private lemma tendsto_multiset_sum_nat {α : Type*} (s : Multiset α) (f : ℕ → α → ℂ) (g : α → ℂ)
    (h : ∀ a ∈ s, Filter.Tendsto (fun n ↦ f n a) Filter.atTop (nhds (g a))) :
    Filter.Tendsto (fun n ↦ (s.map fun a ↦ f n a).sum) Filter.atTop (nhds (s.map g).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private lemma weak_one_one_deriv_div {p : ℂ[X]} (hp : p ≠ 0) (hm : 1 ≤ p.natDegree)
    {lam : ℝ} (hlam : 0 < lam) :
    volume {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧
        lam < ‖(Polynomial.derivative p).eval (circleMap 0 1 (2 * π * t)) /
          p.eval (circleMap 0 1 (2 * π * t))‖} ≤
      ENNReal.ofReal (2 * (p.natDegree : ℝ) / lam) := by
  obtain ⟨_, _, _, hcircle⟩ := poly_majorant_R hp hm
  set s₁ := p.roots.filter (fun a ↦ ‖a‖ < 1); set s₂ := p.roots.filter (fun a ↦ ¬ ‖a‖ < 1)
  have hs_add : s₁ + s₂ = p.roots := Multiset.filter_add_not (fun a ↦ ‖a‖ < 1) p.roots
  have hs_card : s₁.card + s₂.card = p.natDegree := by
    rw [← Multiset.card_add, hs_add, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hr_tend : Filter.Tendsto r Filter.atTop (nhds 1) := by
    have ht0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) 1
    simpa [r] using tendsto_const_nhds.sub ht0
  let W : ℕ → Multiset ℂ := fun n ↦ s₁.map (starRingEnd ℂ) + s₂.map (fun a ↦ ((r n : ℂ) * a⁻¹))
  have hW_lt : ∀ n : ℕ, ∀ w ∈ W n, ‖w‖ < 1 := fun n w hw ↦ by
    rcases Multiset.mem_add.mp hw with hw₁ | hw₂
    · rcases Multiset.mem_map.mp hw₁ with ⟨a, ha, rfl⟩
      simpa [Complex.norm_conj] using (Multiset.mem_filter.mp ha).2
    · rcases Multiset.mem_map.mp hw₂ with ⟨a, ha, rfl⟩
      have ha1 : 1 ≤ ‖a‖ := not_lt.mp (Multiset.mem_filter.mp ha).2
      rw [norm_mul, Complex.norm_of_nonneg (hr_pos n).le, norm_inv]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (hr_pos n).le (inv_le_one_of_one_le₀ ha1))
        (hr_lt n)
  have hW_card : ∀ n : ℕ, (W n).card = p.natDegree := fun n ↦ by
    simp [W, Multiset.card_add, Multiset.card_map, hs_card]
  let A : ℕ → Set ℝ := fun n ↦ {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧
    lam ≤ ‖((W n).map fun w ↦ (1 - w * circleMap 0 1 (2 * π * t))⁻¹).sum‖}
  let B : ℕ → Set ℝ := fun N ↦ ⋂ n ≥ N, A n
  have hB_mono : Monotone B := fun _ _ h _ hx ↦
    Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun hn ↦ Set.mem_iInter₂.mp hx n (h.trans hn)
  let Z : Set ℝ := {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧ p.eval (circleMap 0 1 (2 * π * t)) = 0}
  let T : Set ℝ := {t : ℝ | t ∈ Set.Ico (0 : ℝ) 1 ∧
    lam < ‖(Polynomial.derivative p).eval (circleMap 0 1 (2 * π * t)) /
      p.eval (circleMap 0 1 (2 * π * t))‖}
  have hT_sub : T ⊆ (⋃ N : ℕ, B N) ∪ Z := fun t ht ↦ by
    by_cases hp0 : p.eval (circleMap 0 1 (2 * π * t)) = 0
    · exact Or.inr ⟨ht.1, hp0⟩
    left; set z : ℂ := circleMap 0 1 (2 * π * t)
    have hlt := lt_of_lt_of_le ht.2 (hcircle z (norm_circleMap_unit t) hp0).2
    have htend1 : Filter.Tendsto (fun n ↦ ((W n).map fun w ↦ (1 - w * z)⁻¹).sum)
        Filter.atTop (nhds ((s₁.map fun a ↦ (1 - starRingEnd ℂ a * z)⁻¹).sum +
          (s₂.map fun a ↦ (1 - z / a)⁻¹).sum)) := by
      simp_rw [show ∀ n : ℕ, ((W n).map fun w ↦ (1 - w * z)⁻¹).sum =
          (s₁.map fun a ↦ (1 - starRingEnd ℂ a * z)⁻¹).sum +
            (s₂.map fun a ↦ (1 - ((r n : ℂ) * a⁻¹) * z)⁻¹).sum from fun n ↦ by
        simp [W, Multiset.map_add, Multiset.sum_add, Multiset.map_map]]
      refine tendsto_const_nhds.add (tendsto_multiset_sum_nat s₂ _ _ fun a ha ↦ ?_)
      have ha_root := (Polynomial.mem_roots hp).mp (hs_add ▸ Multiset.mem_add.mpr (.inr ha))
      have ha1 : 1 ≤ ‖a‖ := not_lt.mp (Multiset.mem_filter.mp ha).2
      have ha0 : a ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha1; linarith
      refine Filter.Tendsto.inv₀ ?_ (fun h ↦
        hp0 (((div_eq_one_iff_eq ha0).mp (sub_eq_zero.mp h).symm) ▸ ha_root))
      have hrc : Filter.Tendsto (fun n : ℕ ↦ (r n : ℂ)) Filter.atTop (nhds (1 : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
      simpa [div_eq_mul_inv, mul_assoc, mul_comm a⁻¹ z] using
        tendsto_const_nhds.sub ((hrc.mul tendsto_const_nhds).mul tendsto_const_nhds)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_const_nhds.eventually_lt htend1.norm hlt)
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun hn ↦
      ⟨ht.1, (hN n hn).le⟩⟩
  have hZ0 : volume Z = 0 := (finite_zeros_on_Ico hp).measure_zero volume
  calc
    volume T ≤ volume ((⋃ N : ℕ, B N) ∪ Z) := measure_mono hT_sub
    _ ≤ volume (⋃ N : ℕ, B N) + volume Z := measure_union_le _ _
    _ = ⨆ N : ℕ, volume (B N) := by rw [hZ0, add_zero, hB_mono.measure_iUnion]
    _ ≤ ENNReal.ofReal (2 * (p.natDegree : ℝ) / lam) := iSup_le fun N ↦
        (measure_mono fun _ h ↦ Set.mem_iInter₂.mp h N le_rfl).trans
          ((herglotz_weak_one_one (W N) (hW_lt N) hlam).trans_eq (by rw [hW_card N]))

private lemma hasSum_nat_add_one_mul_half_pow :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) 4 := by
  have h12 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).add
    (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  rw [show (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 + (1 - 1 / 2)⁻¹ = 4 by norm_num] at h12
  exact h12.congr_fun fun k ↦ by ring

private lemma integral_log_deriv_sub_le {p : ℂ[X]} (hp : p ≠ 0) (hm : 1 ≤ p.natDegree)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1)
    (hE_pos : 0 < (volume E).toReal) :
    (∫ t in E, Real.log ‖(Polynomial.derivative p).eval (circleMap 0 1 (2 * π * t))‖) -
      (∫ t in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖) ≤
      (volume E).toReal * Real.log (32 * (p.natDegree : ℝ) / (volume E).toReal) := by
  set a : ℝ := (volume E).toReal; set d : ℕ := p.natDegree; set u₀ : ℝ := 2 * (d : ℝ) / a
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu₀_pos : 0 < u₀ := by positivity
  have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hE_sub)
  set p' : ℂ[X] := Polynomial.derivative p
  have hp' : p' ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  let f : ℝ → ℝ :=
    fun t ↦ ‖p'.eval (circleMap 0 1 (2 * π * t)) / p.eval (circleMap 0 1 (2 * π * t))‖
  have hf_meas : Measurable f := by fun_prop
  have hint1 := (integrableOn_log_norm_eval_Ico p').mono_set hE_sub
  have hint2 := (integrableOn_log_norm_eval_Ico p).mono_set hE_sub
  have hae_nz := (ae_eval_circle_ne_zero hp hE_meas hE_sub).and
    (ae_eval_circle_ne_zero hp' hE_meas hE_sub)
  have hae_log_f :
      (fun t ↦ Real.log ‖p'.eval (circleMap 0 1 (2 * π * t))‖ -
          Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖) =ᵐ[volume.restrict E]
        fun t ↦ Real.log (f t) := by
    filter_upwards [hae_nz] with t ht
    simp only [f, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.mpr ht.2) (norm_ne_zero_iff.mpr ht.1)]
  have hint_log_f : IntegrableOn (fun t ↦ Real.log (f t)) E volume :=
    (hint1.sub hint2).congr_fun_ae hae_log_f
  have hint_const : IntegrableOn (fun _ : ℝ ↦ Real.log u₀) E volume := integrableOn_const hE_fin
  have hint_pos : IntegrableOn (fun t ↦ max (Real.log (f t / u₀)) 0) E volume := by
    refine ((hint_log_f.sub hint_const).congr_fun_ae ?_).pos_part
    filter_upwards [hae_nz] with t ht
    exact (Real.log_div (norm_pos_iff.mpr (div_ne_zero ht.2 ht.1)).ne' hu₀_pos.ne').symm
  let E_pos : Set ℝ := {t ∈ E | u₀ < f t}
  let E_k : ℕ → Set ℝ := fun k ↦ {t ∈ E | (2 : ℝ) ^ k * u₀ < f t ∧ f t ≤ (2 : ℝ) ^ (k + 1) * u₀}
  have hE_pos_meas : MeasurableSet E_pos :=
    hE_meas.inter (measurableSet_lt measurable_const hf_meas)
  have hE_pos_union : E_pos ⊆ ⋃ k : ℕ, E_k k := fun t ⟨htE, htu⟩ ↦ by
    classical
    have hex : ∃ m : ℕ, f t ≤ (2 : ℝ) ^ (m + 1) * u₀ :=
      ((((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (Filter.tendsto_add_atTop_nat 1)).atTop_mul_const hu₀_pos).eventually_ge_atTop (f t)).exists
    let k : ℕ := Nat.find hex
    have hk_gt : (2 : ℝ) ^ k * u₀ < f t := by
      cases hk : k with
      | zero => simpa using htu
      | succ m => exact lt_of_not_ge (Nat.find_min hex (by omega : m < k))
    exact Set.mem_iUnion.mpr ⟨k, htE, hk_gt, Nat.find_spec hex⟩
  have hlint_bound : ∫⁻ t in E, ENNReal.ofReal (max (Real.log (f t / u₀)) 0) ≤
      ENNReal.ofReal (a * Real.log 16) := by
    have hae0 : ∀ᵐ t ∂volume, t ∈ E → ENNReal.ofReal (max (Real.log (f t / u₀)) 0) ≤
          E_pos.indicator (fun t ↦ ENNReal.ofReal (max (Real.log (f t / u₀)) 0)) t :=
      Filter.Eventually.of_forall fun t htE ↦ by
        by_cases htu : u₀ < f t
        · rw [Set.indicator_of_mem (show t ∈ E_pos from ⟨htE, htu⟩)]
        · have hlog_le : Real.log (f t / u₀) ≤ 0 := by
            by_cases hf0 : f t = 0
            · simp [hf0]
            · exact Real.log_nonpos (div_nonneg (norm_nonneg _) hu₀_pos.le)
                ((div_le_one hu₀_pos).mpr (le_of_not_gt htu))
          simp [max_eq_right hlog_le]
    calc
      ∫⁻ t in E, ENNReal.ofReal (max (Real.log (f t / u₀)) 0)
        ≤ ∫⁻ t in E, E_pos.indicator (fun s ↦ ENNReal.ofReal (max (Real.log (f s / u₀)) 0)) t :=
          setLIntegral_mono_ae' hE_meas hae0
      _ ≤ ∫⁻ t, E_pos.indicator (fun s ↦ ENNReal.ofReal (max (Real.log (f s / u₀)) 0)) t :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ t in E_pos, ENNReal.ofReal (max (Real.log (f t / u₀)) 0) :=
          lintegral_indicator hE_pos_meas _
      _ ≤ ∫⁻ t in ⋃ k : ℕ, E_k k, ENNReal.ofReal (max (Real.log (f t / u₀)) 0) :=
          lintegral_mono' (Measure.restrict_mono hE_pos_union le_rfl) le_rfl
      _ ≤ ∑' k : ℕ, ∫⁻ t in E_k k, ENNReal.ofReal (max (Real.log (f t / u₀)) 0) :=
          lintegral_iUnion_le E_k _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (a * Real.log 2 * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := by
          refine tsum_le_tsum fun k ↦ ?_
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have hbound_k : ∀ t ∈ E_k k, ENNReal.ofReal (max (Real.log (f t / u₀)) 0) ≤
              ENNReal.ofReal (((k : ℝ) + 1) * Real.log 2) := fun t ht ↦ by
            refine ENNReal.ofReal_le_ofReal (max_le ?_ (by positivity))
            have hf_pos : 0 < f t := lt_trans (by positivity) ht.2.1
            exact (Real.log_le_log (div_pos hf_pos hu₀_pos)
              ((div_le_iff₀ hu₀_pos).mpr ht.2.2)).trans_eq (by rw [Real.log_pow]; push_cast; ring)
          have hEk_vol : volume (E_k k) ≤ ENNReal.ofReal (a * (1 / 2 : ℝ) ^ k) := by
            have hwk := weak_one_one_deriv_div hp hm (by positivity : 0 < (2 : ℝ) ^ k * u₀)
            rw [show 2 * (d : ℝ) / ((2 : ℝ) ^ k * u₀) = a * (1 / 2 : ℝ) ^ k by
              simp only [u₀, one_div, inv_pow]; field_simp [hd_pos.ne', hE_pos.ne']] at hwk
            exact (measure_mono fun t ht ↦
              by dsimp only [E_k] at ht; exact ⟨hE_sub ht.1, ht.2.1⟩).trans hwk
          calc
            ∫⁻ t in E_k k, ENNReal.ofReal (max (Real.log (f t / u₀)) 0)
              ≤ ∫⁻ _ in E_k k, ENNReal.ofReal (((k : ℝ) + 1) * Real.log 2) :=
                setLIntegral_mono measurable_const hbound_k
            _ = ENNReal.ofReal (((k : ℝ) + 1) * Real.log 2) * volume (E_k k) :=
                setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (((k : ℝ) + 1) * Real.log 2) *
                  ENNReal.ofReal (a * (1 / 2 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left hEk_vol (by positivity)
            _ = ENNReal.ofReal (a * Real.log 2 * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k)) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ = ENNReal.ofReal (a * Real.log 16) := by
          have hsum := hasSum_nat_add_one_mul_half_pow.mul_left (a * Real.log 2)
          rw [show a * Real.log 2 * 4 = a * Real.log 16 by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
            push_cast; ring] at hsum
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum.summable, hsum.tsum_eq]
  have hint_pos_le : ∫ t in E, max (Real.log (f t / u₀)) 0 ≤ a * Real.log 16 := by
    have hofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_pos
      (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    rw [← hofReal] at hlint_bound
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_bound
  have hlog_eq_sub : (∫ t in E, Real.log ‖p'.eval (circleMap 0 1 (2 * π * t))‖) -
        (∫ t in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖) = ∫ t in E, Real.log (f t) := by
    rw [← integral_sub hint1 hint2]; exact integral_congr_ae hae_log_f
  have hint_f_le : ∫ t in E, Real.log (f t) ≤
      a * Real.log u₀ + ∫ t in E, max (Real.log (f t / u₀)) 0 := by
    have hmono : ∫ t in E, Real.log (f t) ≤
        ∫ t in E, (Real.log u₀ + max (Real.log (f t / u₀)) 0) := by
      refine integral_mono_ae hint_log_f (hint_const.add hint_pos) ?_
      filter_upwards [hae_nz] with t ht
      have hf_pos := norm_pos_iff.mpr (div_ne_zero ht.2 ht.1)
      rw [show Real.log (f t) = Real.log u₀ + Real.log (f t / u₀) by
        rw [Real.log_div hf_pos.ne' hu₀_pos.ne']; ring]
      linarith [le_max_left (Real.log (f t / u₀)) 0]
    rw [integral_add hint_const hint_pos] at hmono
    simpa [setIntegral_const, smul_eq_mul, Measure.real_def] using hmono
  have hlog32 : a * Real.log u₀ + a * Real.log 16 = a * Real.log (32 * (d : ℝ) / a) := by
    rw [← mul_add, ← Real.log_mul hu₀_pos.ne' (by norm_num)]; congr 2; simp only [u₀]; ring
  linarith

private lemma exp_inv_mul_integral_log_deriv_le {p : ℂ[X]} (hp : p ≠ 0) (hm : 1 ≤ p.natDegree)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1)
    (hE_pos : 0 < (volume E).toReal) :
    Real.exp ((volume E).toReal⁻¹ *
        ∫ t in E, Real.log ‖(Polynomial.derivative p).eval (circleMap 0 1 (2 * π * t))‖) ≤
      (32 * (p.natDegree : ℝ) / (volume E).toReal) *
        Real.exp ((volume E).toReal⁻¹ *
          ∫ t in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖) := by
  set a : ℝ := (volume E).toReal
  have h1 := mul_le_mul_of_nonneg_left (integral_log_deriv_sub_le hp hm hE_meas hE_sub hE_pos)
    (inv_nonneg.mpr hE_pos.le)
  rw [mul_sub, ← mul_assoc a⁻¹ a, inv_mul_cancel₀ hE_pos.ne', one_mul] at h1
  have hd_pos : (0 : ℝ) < (p.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    Real.exp (a⁻¹ * ∫ t in E, Real.log ‖(Polynomial.derivative p).eval (circleMap 0 1 (2 * π * t))‖)
      ≤ Real.exp (Real.log (32 * (p.natDegree : ℝ) / a) +
          a⁻¹ * ∫ t in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (32 * (p.natDegree : ℝ) / a) *
          Real.exp (a⁻¹ * ∫ t in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]

private lemma norm_eval_le_pow_mul_exp_integral_log (p : ℂ[X]) (n : ℕ) (hn : 1 ≤ n)
    (hcard : p.support.card ≤ n) {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1) (hE_pos : 0 < (volume E).toReal)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval z‖ ≤ (64 / (volume E).toReal) ^ (n - 1) *
      Real.exp ((volume E).toReal⁻¹ *
        ∫ t in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖) := by
  induction n generalizing p E z with
  | zero => omega
  | succ k ih =>
    by_cases hp : p = 0
    · simp only [hp, Polynomial.eval_zero, norm_zero]; positivity
    have ha_le1 : (volume E).toReal ≤ 1 := by
      simpa using
        ENNReal.toReal_mono (by simp : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤) (measure_mono hE_sub)
    have h64_ge1 : 1 ≤ 64 / (volume E).toReal := (one_le_div hE_pos).mpr (by linarith)
    cases k with
    | zero =>
      obtain ⟨m, hc0, hp_mon⟩ := eq_monomial_of_support_card_le_one hp hcard
      have hnorm_t : ∀ t : ℝ, ‖p.eval (circleMap 0 1 (2 * π * t))‖ = ‖p.coeff m‖ := fun t ↦ by
        conv_lhs => rw [hp_mon]; simp [Polynomial.eval_monomial, norm_circleMap_unit t]
      have hint_eq : ∫ t in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖ =
          (volume E).toReal * Real.log ‖p.coeff m‖ := by
        simp_rw [hnorm_t]; simp [smul_eq_mul, Measure.real_def]
      rw [Nat.add_sub_cancel, pow_zero, one_mul, hint_eq,
        ← mul_assoc, inv_mul_cancel₀ hE_pos.ne', one_mul, Real.exp_log (norm_pos_iff.mpr hc0)]
      conv_lhs => rw [hp_mon]; simp [Polynomial.eval_monomial, hz]
    | succ k' =>
      by_cases hle : p.support.card ≤ k' + 1
      · exact (ih p (by omega) hle hE_meas hE_sub hE_pos hz).trans <|
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h64_ge1 (by omega)) (by positivity)
      obtain ⟨t, q, hp_eq, hq_ne, hq_coeff0, hq_card, hd_pos⟩ := factor_X_pow_mul_nz hp (by omega)
      have hnorm_eq : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ = ‖q.eval w‖ := fun w hw ↦ by
        rw [hp_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul,
          norm_pow, hw, one_pow, one_mul]
      have hint_pq : ∫ s in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * s))‖ =
          ∫ s in E, Real.log ‖q.eval (circleMap 0 1 (2 * π * s))‖ :=
        setIntegral_congr_fun hE_meas fun s _ ↦ by rw [hnorm_eq _ (norm_circleMap_unit s)]
      set d : ℕ := q.natDegree; set qrec : ℂ[X] := reciprocalPoly d q
      obtain ⟨hder_q, hder_rec, hqrec_deg, hqrec_ne⟩ :=
        reciprocal_deriv_support_card_le hq_ne hq_coeff0
      change (Polynomial.derivative qrec).support.card + 1 ≤ q.support.card at hder_rec
      change qrec.natDegree = d at hqrec_deg
      have hzinv : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
      set a : ℝ := (volume E).toReal
      set expE : ℝ := Real.exp (a⁻¹ * ∫ s in E, Real.log ‖q.eval (circleMap 0 1 (2 * π * s))‖)
      have hbound1 : ‖(Polynomial.derivative q).eval z‖ ≤
          (d : ℝ) * ((64 / a) ^ k' * ((32 / a) * expE)) :=
        (ih _ (by omega) (by omega) hE_meas hE_sub hE_pos hz).trans <| by
          rw [Nat.add_sub_cancel]
          exact (mul_le_mul_of_nonneg_left
            (exp_inv_mul_integral_log_deriv_le hq_ne hd_pos hE_meas hE_sub hE_pos)
            (by positivity)).trans_eq (by ring)
      let E_neg : Set ℝ := {s : ℝ | s ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 - s ∈ E}
      have hE_neg_meas : MeasurableSet E_neg :=
        measurableSet_Ioo.inter ((measurable_const.sub measurable_id) hE_meas)
      have hE_neg_sub : E_neg ⊆ Set.Ico (0 : ℝ) 1 := fun _ hs ↦ Set.Ioo_subset_Ico_self hs.1
      have hE_neg_ae : E_neg =ᵐ[volume] (fun s ↦ 1 - s) ⁻¹' E := ae_iff.mpr <|
        measure_mono_null (fun s hs ↦ by
          by_contra hs1; apply hs
          exact ⟨fun h ↦ h.2, fun h ↦
            ⟨⟨lt_of_le_of_ne (by linarith [(hE_sub h).2]) (fun h0 ↦ by linarith [(hE_sub h).2]),
              lt_of_le_of_ne (by linarith [(hE_sub h).1]) hs1⟩, h⟩⟩) (measure_singleton 1)
      have hvol_neg : volume E_neg = volume E := (measure_congr hE_neg_ae).trans
        ((Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
          hE_meas.nullMeasurableSet)
      have hE_neg_pos : 0 < (volume E_neg).toReal := by rw [hvol_neg]; exact hE_pos
      have hint_rec_eq : ∫ s in E_neg, Real.log ‖qrec.eval (circleMap 0 1 (2 * π * s))‖ =
          ∫ s in E, Real.log ‖q.eval (circleMap 0 1 (2 * π * s))‖ := by
        simp_rw [show ∀ s : ℝ, ‖qrec.eval (circleMap 0 1 (2 * π * s))‖ =
            ‖q.eval (circleMap 0 1 (2 * π * (1 - s)))‖ from fun s ↦ by
          simpa [mul_sub, mul_one] using norm_reciprocalPoly_circleMap (q := q) le_rfl (2 * π * s)]
        rw [setIntegral_congr_set hE_neg_ae]
        exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).setIntegral_preimage_emb
          (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
          (fun s ↦ Real.log ‖q.eval (circleMap 0 1 (2 * π * s))‖) E
      have hbound2 : ‖(Polynomial.derivative qrec).eval z⁻¹‖ ≤
          (d : ℝ) * ((64 / a) ^ k' * ((32 / a) * expE)) :=
        (ih _ (by omega) (by omega) hE_neg_meas hE_neg_sub hE_neg_pos hzinv).trans <| by
          have hexp2 := exp_inv_mul_integral_log_deriv_le hqrec_ne (by omega : 1 ≤ qrec.natDegree)
            hE_neg_meas hE_neg_sub hE_neg_pos
          rw [hvol_neg, hint_rec_eq, hqrec_deg] at hexp2; rw [hvol_neg, Nat.add_sub_cancel]
          exact (mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans_eq (by ring)
      rw [hnorm_eq z hz, hint_pq, Nat.add_sub_cancel]
      exact (norm_eval_le_of_deriv_bounds hd_pos hz hbound1 hbound2).trans_eq
        (by rw [pow_succ]; ring)

private lemma trigPoly_eq_eval_circleMap {S : Finset ℤ} (hS_ne : S.Nonempty) (c : ℤ → ℂ) :
    let p : ℂ[X] := ∑ m ∈ S, Polynomial.monomial (m - S.min' hS_ne).toNat (c m)
    p.support.card ≤ S.card ∧
      ∀ t : ℝ, ‖∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ =
        ‖p.eval (circleMap 0 1 (2 * π * t))‖ := by
  set m₀ : ℤ := S.min' hS_ne; set p : ℂ[X] := ∑ m ∈ S, Polynomial.monomial (m - m₀).toNat (c m)
  refine ⟨?_, fun t ↦ ?_⟩
  · have hsub : p.support ⊆ S.image (fun m ↦ (m - m₀).toNat) := fun k hk ↦ by
      rw [Polynomial.mem_support_iff, coeff_finset_sum_poly] at hk
      by_contra hnot; refine hk (Finset.sum_eq_zero fun m hm ↦ ?_)
      rw [Polynomial.coeff_monomial]
      exact Finsupp.single_eq_of_ne (fun h ↦ hnot (Finset.mem_image.mpr ⟨m, hm, h.symm⟩))
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · have hfactor : ∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (m₀ : ℂ) * (t : ℂ)) *
          p.eval (circleMap 0 1 (2 * π * t)) := by
      rw [eval_finset_sum_poly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_ge : m₀ ≤ m := Finset.min'_le S m hm
      simp only [Polynomial.eval_monomial, circleMap, zero_add, Complex.ofReal_one, one_mul]
      rw [← Complex.exp_natCast_mul, mul_left_comm (Complex.exp _), ← Complex.exp_add]; congr 2
      have htoNat : ((m - m₀).toNat : ℂ) = (m : ℂ) - (m₀ : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [htoNat]; push_cast; ring
    rw [hfactor, norm_mul, show 2 * Real.pi * Complex.I * (m₀ : ℂ) * (t : ℂ) =
        ↑(2 * Real.pi * (m₀ : ℝ) * t) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma setIntegral_sq_pos_of_ne_zero {p : ℂ[X]} (hp : p ≠ 0) {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1) (hE_vol : 0 < volume E) :
    0 < ∫ t in E, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2 := by
  refine (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((integrableOn_norm_sq_Ico p).mono_set hE_sub)).mpr ?_
  have hsupp : Function.support (fun t : ℝ ↦ ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2) =ᵐ[
      volume.restrict E] Set.univ := by
    filter_upwards [ae_eval_circle_ne_zero hp hE_meas hE_sub] with t ht
    simp only [Set.mem_univ, iff_true, Function.mem_support]
    exact (sq_pos_of_pos (norm_pos_iff.mpr ht)).ne'
  rw [measure_congr hsupp, Measure.restrict_apply_univ]; exact hE_vol

private lemma setIntegral_sq_Ico_le_sq_of_bound {p : ℂ[X]} {B : ℝ}
    (hB : ∀ t : ℝ, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ≤ B) :
    ∫ t in Set.Ico (0 : ℝ) 1, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2 ≤ B ^ 2 :=
  (setIntegral_mono_on (integrableOn_norm_sq_Ico p) (integrableOn_const (by simp))
    measurableSet_Ico fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hB t) 2).trans_eq (by simp)

/-- **One-dimensional torus Turán `L²` lemma**: for any finite set of integer frequencies
`S : Finset ℤ`, complex coefficients `c : ℤ → ℂ`, and measurable subset `E ⊆ [0, 1)` of positive
Lebesgue measure `0 < volume E`,
`∫ t in Ico 0 1, ‖∑ m ∈ S, c m * exp (2πi m t)‖ ^ 2 ≤`
`(64 / (volume E).toReal) ^ (2 * S.card) * ∫ t in E, ‖∑ m ∈ S, c m * exp (2πi m t)‖ ^ 2`. -/
theorem turan_l2_one_dim {S : Finset ℤ} (c : ℤ → ℂ) {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ico (0 : ℝ) 1)
    (hE_vol : 0 < volume E) :
    ∫ t in Set.Ico (0 : ℝ) 1,
        ‖∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 ≤
      (64 / (volume E).toReal) ^ (2 * S.card) *
        ∫ t in E,
          ‖∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 := by
  by_cases hS : S = ∅
  · subst hS; simp
  have hS_ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
  set p : ℂ[X] := ∑ m ∈ S, Polynomial.monomial (m - S.min' hS_ne).toNat (c m)
  obtain ⟨hp_card, hnorm_eq⟩ := trigPoly_eq_eval_circleMap hS_ne c; simp_rw [hnorm_eq]
  change ∫ t in Set.Ico (0 : ℝ) 1, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2 ≤
    (64 / (volume E).toReal) ^ (2 * S.card) *
      ∫ t in E, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2
  by_cases hp : p = 0
  · simp [hp]
  set n : ℕ := S.card; have hn_pos : 1 ≤ n := Finset.card_pos.mpr hS_ne
  set I := ∫ t in Set.Ico (0 : ℝ) 1, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2
  set I_E := ∫ t in E, ‖p.eval (circleMap 0 1 (2 * π * t))‖ ^ 2
  have hE_fin : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp) (measure_mono hE_sub)
  set a : ℝ := (volume E).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos (ne_of_gt hE_vol) hE_fin
  have ha_le1 : a ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤) (measure_mono hE_sub)
  have hI_E_pos : 0 < I_E := setIntegral_sq_pos_of_ne_zero hp hE_meas hE_sub hE_vol
  set L := ∫ t in E, Real.log ‖p.eval (circleMap 0 1 (2 * π * t))‖
  have hI_le : I ≤ (64 / a) ^ (2 * (n - 1)) * (Real.exp (a⁻¹ * L)) ^ 2 := by
    simpa [mul_pow, ← pow_mul, mul_comm (n - 1) 2] using setIntegral_sq_Ico_le_sq_of_bound fun t ↦
      norm_eval_le_pow_mul_exp_integral_log p n hn_pos hp_card hE_meas hE_sub ha_pos
        (norm_circleMap_unit t)
  have hexp_le : (Real.exp (a⁻¹ * L)) ^ 2 ≤ I_E / a := by
    rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (a⁻¹ * L) = a⁻¹ * (2 * L) by ring]
    have h1 := mul_le_mul_of_nonneg_left
      (integral_log_norm_sq_le_vol_mul_log hp hE_meas hE_sub ha_pos hI_E_pos le_rfl)
      (inv_nonneg.mpr ha_pos.le)
    rw [← mul_assoc a⁻¹ a, inv_mul_cancel₀ ha_pos.ne', one_mul] at h1
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (div_pos hI_E_pos ha_pos))
  have ha_inv_le : a⁻¹ ≤ (64 / a) ^ 2 := by
    have h64 : a⁻¹ ≤ 64 / a := by
      rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_nonneg.mpr ha_pos.le) (by norm_num)
    exact h64.trans (le_self_pow₀ ((one_le_div ha_pos).mpr (by linarith)) (by norm_num))
  calc
    I ≤ (64 / a) ^ (2 * (n - 1)) * (I_E / a) :=
        hI_le.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    _ = ((64 / a) ^ (2 * (n - 1)) * a⁻¹) * I_E := by ring
    _ ≤ ((64 / a) ^ (2 * (n - 1)) * (64 / a) ^ 2) * I_E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_inv_le (by positivity)) hI_E_pos.le
    _ = (64 / a) ^ (2 * n) * I_E := by rw [← pow_add, show 2 * (n - 1) + 2 = 2 * n by omega]

example : ∫ t in Set.Ico (0 : ℝ) 1, ‖∑ m ∈ ({0, 1} : Finset ℤ), (1 : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 ≤
    (64 / (volume (Set.Ico (0 : ℝ) (1 / 2))).toReal) ^ (2 * ({0, 1} : Finset ℤ).card) *
      ∫ t in Set.Ico (0 : ℝ) (1 / 2), ‖∑ m ∈ ({0, 1} : Finset ℤ), (1 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))‖ ^ 2 :=
  turan_l2_one_dim (fun _ ↦ 1) measurableSet_Ico
    (Set.Ico_subset_Ico_right (by norm_num)) (by simp)

end Turan1D
end PaperLib
