module

public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.RadialProduct

import PaperLib.Algebra.Polynomial.BinomialPoly
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerAddition
import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.RadialMoments
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Koornwinder–Schwartz Four-Variable Product Formula on the Parabolic Biangle

This module establishes the full four-variable Koornwinder–Schwartz product formula for the
Koornwinder orthogonal polynomial basis on the parabolic biangle
$\Pi = \{(x_1, x_2) \in \mathbb{R}^2 : x_1^2 \le x_2 \le 1\}$ for all real parameters
$0 \le b \le a$, all degrees $0 \le k \le n$, and all $x, y \in \Pi$, proved completely under
standard Lean axioms.

## Main results

* `PaperLib.ParabolicBiangle.integral_parabolicPolar2_jacobiPoly`: the symmetric Jacobi
  (ultraspherical) product integral against `parabolicPolarMeasure2 b` for all $b \ge 0$
  (including the degenerate two-point boundary $b = 0$).
* `PaperLib.ParabolicBiangle.integral_parabolicPolar12_rot`: orthogonal rotation invariance of
  the two-angle product measure `(parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)` for
  all $b \ge 0$.
* `PaperLib.ParabolicBiangle.koornwinder_schwartz_product_formula`: the full four-variable
  Koornwinder–Schwartz product formula
  $P_{k, n}^{a, b}(x) P_{k, n}^{a, b}(y) = P_{k, n}^{a, b}(1, 1)\, T_x^{a, b} P_{k, n}^{a, b}(y)$.

## References

* T. H. Koornwinder and A. L. Schwartz, *Product formulas and associated hypergroups for orthogonal
  polynomials on the simplex and on a parabolic biangle*, Constructive Approximation 13 (1997),
  537–567.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ParabolicBiangle Polynomial
open PaperLib.Polynomial (eval_ascPochhammer_pos choosePoly choosePoly_def eval_choosePoly)
open scoped Topology ENNReal Polynomial

namespace PaperLib.ParabolicBiangle

private abbrev JB := jacobiBetaConst

private abbrev GW := gegenbauerWeightConst

/-! ### Section 1: Symmetric Jacobi product integral against `parabolicPolarMeasure2` -/

section Polar2JacobiProduct

private lemma eval_one_jacobiPoly_symm_pos {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    0 < (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 := by
  rw [eval_one_jacobiPoly, ← eval_choosePoly, choosePoly_def, eval_mul, eval_C, eval_prod]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
    (Finset.prod_pos fun i hi ↦ ?_)
  simp only [eval_sub, eval_X, eval_C]
  have hi' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi)
  linarith

private lemma ascPochhammer_eval_split (x : ℝ) {n N : ℕ} (hnN : n ≤ N) :
    (ascPochhammer ℝ N).eval x =
      (ascPochhammer ℝ n).eval x * ∏ i ∈ Ico n N, (x + (i : ℝ)) := by
  induction N with
  | zero => rw [Nat.eq_zero_of_le_zero hnN]; simp
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hnN with rfl | hlt
    · simp
    · have hle : n ≤ N := Nat.lt_succ_iff.mp hlt
      rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih hle,
        prod_Ico_succ_top hle, mul_assoc]

private lemma cos_image_Ioo_zero_pi :
    Real.cos '' Set.Ioo (0 : ℝ) Real.pi = Set.Ioo (-1 : ℝ) 1 := by
  ext t; refine ⟨fun ⟨ψ, hψ, h⟩ ↦ h ▸ ?_, fun ht ↦ ⟨Real.arccos t,
    ⟨Real.arccos_pos.mpr ht.2, Real.arccos_lt_pi.mpr ht.1⟩, Real.cos_arccos ht.1.le ht.2.le⟩⟩
  have hs : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
  have hsq : Real.cos ψ ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq ψ, sq_pos_of_pos hs]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma integral_parabolicPolarMeasure2_zero (f : ℝ → ℝ) :
    ∫ ψ, f ψ ∂(parabolicPolarMeasure2 0) = (1 / 2 : ℝ) * (f 0 + f Real.pi) := by
  rw [parabolicPolarMeasure2_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)),
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma integral_parabolicPolarMeasure2_cos_comp {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ ψ, g (Real.cos ψ) ∂(parabolicPolarMeasure2 b) =
      GW (b - 1 / 2) * ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (b - 1) := by
  have hc : 0 < GW (b - 1 / 2) := gegenbauerWeightConst_pos (by linarith)
  set ρ : ℝ → ℝ := fun ψ ↦ GW (b - 1 / 2) * (Real.sin ψ) ^ (2 * b - 1)
  have hρ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] ρ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun ψ hψ ↦
      mul_nonneg hc.le (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)
  rw [parabolicPolarMeasure2_def, ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by dsimp only [ρ]; fun_prop) hρ_nn]
  have hsub := integral_image_eq_integral_abs_deriv_smul (f := Real.cos)
    (f' := fun ψ : ℝ ↦ -Real.sin ψ) measurableSet_Ioo
    (fun ψ _ ↦ (Real.hasDerivAt_cos ψ).hasDerivWithinAt)
    (fun ψ₁ h₁ ψ₂ h₂ h ↦ Real.injOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ h)
    (fun t : ℝ ↦ g t * (1 - t ^ 2) ^ (b - 1))
  rw [cos_image_Ioo_zero_pi] at hsub
  have hcongr : ∫ ψ in Set.Ioo (0 : ℝ) Real.pi, ρ ψ • g (Real.cos ψ) =
      GW (b - 1 / 2) * ∫ ψ in Set.Ioo (0 : ℝ) Real.pi,
        |-Real.sin ψ| • (g (Real.cos ψ) * (1 - Real.cos ψ ^ 2) ^ (b - 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ψ hψ ↦ ?_
    have hs : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
    have hps : Real.sin ψ * (Real.sin ψ ^ 2) ^ (b - 1) = (Real.sin ψ) ^ (2 * b - 1) := by
      rw [← Real.rpow_natCast (Real.sin ψ) 2, ← Real.rpow_mul hs.le,
        show ((2 : ℕ) : ℝ) * (b - 1) = 2 * b - 2 by push_cast; ring,
        show Real.sin ψ * (Real.sin ψ) ^ (2 * b - 2) =
          (Real.sin ψ) ^ (1 : ℝ) * (Real.sin ψ) ^ (2 * b - 2) by rw [Real.rpow_one],
        ← Real.rpow_add hs, show (1 : ℝ) + (2 * b - 2) = 2 * b - 1 by ring]
    simp only [ρ, smul_eq_mul, abs_neg, abs_of_pos hs,
      show 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 by linarith [Real.sin_sq_add_cos_sq ψ]]
    rw [← hps]; ring
  rw [hcongr, ← hsub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma integrableOn_Ioo_one_sub_sq_rpow {μ : ℝ} (hμ : -1 < μ) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ μ) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hj := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    (intervalIntegrable_jacobiWeight_mul hμ hμ (f := fun _ ↦ (1 : ℝ)) continuousOn_const)
  refine hj.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only; rw [mul_one, ← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]; congr 1; ring

private lemma integral_parabolicPolarMeasure2_cos_pow {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    ∫ ψ, (Real.cos ψ) ^ q ∂(parabolicPolarMeasure2 b) =
      if Odd q then 0
      else (ascPochhammer ℝ (q / 2)).eval (1 / 2) / (ascPochhammer ℝ (q / 2)).eval (b + 1 / 2) := by
  by_cases hbp : 0 < b
  · rw [integral_parabolicPolarMeasure2_cos_comp hbp (fun t ↦ t ^ q)]
    split_ifs with hodd
    · have hsym := intervalIntegral.integral_comp_neg
        (f := fun t : ℝ ↦ t ^ q * (1 - t ^ 2) ^ (b - 1)) (a := (-1 : ℝ)) (b := 1)
      simp only [neg_neg, hodd.neg_pow, neg_sq, neg_mul, intervalIntegral.integral_neg] at hsym
      rw [show ∫ t in (-1 : ℝ)..1, t ^ q * (1 - t ^ 2) ^ (b - 1) = 0 by linarith, mul_zero]
    · have heven : Even q := Nat.not_odd_iff_even.mp hodd
      set l := q / 2; have hq : q = 2 * l := by obtain ⟨m, hm⟩ := heven; omega
      have hint_all : IntervalIntegrable (fun t : ℝ ↦ t ^ q * (1 - t ^ 2) ^ (b - 1))
          volume (-1) 1 := by
        simpa [mul_comm] using
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
            (integrableOn_Ioo_one_sub_sq_rpow (by linarith))).mul_continuousOn
            (continuous_pow q).continuousOn
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (Set.uIcc_subset_uIcc_left
          (Set.mem_uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one)))
        (hint_all.mono_set (Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one)))
      have hneg : ∫ t in (-1 : ℝ)..0, t ^ q * (1 - t ^ 2) ^ (b - 1) =
          ∫ t in (0 : ℝ)..1, t ^ q * (1 - t ^ 2) ^ (b - 1) := by
        have hs := intervalIntegral.integral_comp_neg
          (f := fun t : ℝ ↦ t ^ q * (1 - t ^ 2) ^ (b - 1)) (a := (0 : ℝ)) (b := 1)
        simp only [neg_zero, heven.neg_pow, neg_sq] at hs; exact hs.symm
      rw [show ∫ t in (-1 : ℝ)..1, t ^ q * (1 - t ^ 2) ^ (b - 1) =
          ∫ t in Set.Ioo (0 : ℝ) 1, 2 * t ^ q * (1 - t ^ 2) ^ (b - 1) by
        rw [← hsplit, hneg, ← two_mul, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring]
      have himg : (fun t : ℝ ↦ t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext u; refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩,
          fun hu ↦ ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1,
            by simpa using Real.sqrt_lt_sqrt hu.1.le hu.2⟩, Real.sq_sqrt hu.1.le⟩⟩
      have hsub := integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ t ^ 2)
        (f' := fun t : ℝ ↦ 2 * t) measurableSet_Ioo
        (fun t _ ↦ ((hasDerivAt_pow 2 t).hasDerivWithinAt).congr_deriv (by ring))
        (fun t₁ (h₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1) t₂ (h₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1) h ↦
          (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id fun _ ↦ by exfalso; linarith [h₁.1, h₂.1])
        (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ) + (l : ℝ)) * (1 - u) ^ (b - 1))
      rw [himg] at hsub
      have hcongr : ∫ t in Set.Ioo (0 : ℝ) 1, 2 * t ^ q * (1 - t ^ 2) ^ (b - 1) =
          ∫ t in Set.Ioo (0 : ℝ) 1, |2 * t| •
            ((t ^ 2) ^ (-(1 / 2 : ℝ) + (l : ℝ)) * (1 - t ^ 2) ^ (b - 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hpt : t * (t ^ 2) ^ (-(1 / 2 : ℝ) + (l : ℝ)) = t ^ q := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le,
            show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) + (l : ℝ)) = (q : ℝ) - 1 by rw [hq]; push_cast; ring,
            show t * t ^ ((q : ℝ) - 1) = t ^ (1 : ℝ) * t ^ ((q : ℝ) - 1) by rw [Real.rpow_one],
            ← Real.rpow_add ht.1, add_sub_cancel, Real.rpow_natCast]
        simp only [smul_eq_mul, abs_of_pos (by linarith [ht.1] : 0 < 2 * t)]; rw [← hpt]; ring
      have hgw_eq : GW (b - 1 / 2) = JB (-(1 / 2 : ℝ)) (b - 1) := by
        rw [GW, JB, gegenbauerWeightConst_def, jacobiBetaConst_def]
        congr 1; · congr 1; ring
        · congr 1 <;> (congr 1; ring)
      rw [hcongr, ← hsub, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral_rpow_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith),
        hgw_eq, ← div_eq_mul_inv, jacobiBetaConst_div_add_nat (by norm_num) (by linarith) l,
        show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by ring,
        show (-(1 / 2 : ℝ)) + (b - 1) + 2 = b + 1 / 2 by ring]
  · have hb0 : b = 0 := le_antisymm (not_lt.mp hbp) hb; subst hb0
    rw [integral_parabolicPolarMeasure2_zero]; simp only [Real.cos_zero, one_pow, Real.cos_pi]
    split_ifs with hodd
    · rw [hodd.neg_one_pow]; ring
    · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow, zero_add,
        div_self (eval_ascPochhammer_pos (by norm_num : (0 : ℝ) < 1 / 2) (q / 2)).ne']; ring

private lemma integral_parabolicPolar2_jacobiPoly_of_half_lt {b : ℝ} (hb : 1 / 2 < b) (k : ℕ)
    {u v : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ψ, (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval
        (u * v + Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) * Real.cos ψ)
        ∂(parabolicPolarMeasure2 b) =
      (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval u *
        (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval v /
        (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 := by
  have hb0 : 0 < b := by linarith
  have hnorm_pos := normalizedJacobiNormSq_pos (α := b - 1 / 2) (β := b - 1 / 2)
    (by linarith) (by linarith) k
  have hp1_pos := eval_one_jacobiPoly_symm_pos hb0.le k
  set c : ℝ := (((k : ℝ) + b) / b) * (normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) k /
    (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1)
  have hc_pos : 0 < c := by positivity
  have hrel : jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k = C c * gegenbauerPoly ℝ b k := by
    have hmul := congrArg (fun p ↦ C (normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) k /
        (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1) * p)
      ((zonalGegenbauerPoly_eq_jacobi_div (by linarith : -1 / 2 < b) k).symm.trans
        (zonalGegenbauerPoly_eq_gegenbauerPoly hb0 k))
    simp only [← mul_assoc, ← C_mul] at hmul
    have hinv : normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) k /
        (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 *
        ((jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 /
          normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) k) = 1 := by
      rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero hp1_pos.ne' hnorm_pos.ne')]
    rw [hinv, map_one, one_mul] at hmul; simpa [c, mul_comm] using hmul
  have hxs : u ^ 2 + (Real.sqrt (1 - u ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hu.1, hu.2])]; ring
  have hyt : v ^ 2 + (Real.sqrt (1 - v ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hv.1, hv.2])]; ring
  rw [integral_parabolicPolarMeasure2_cos_comp hb0
    (fun t ↦ (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval
      (u * v + Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) * t))]
  simp only [hrel, eval_mul, eval_C]
  rw [show ∫ t in (-1 : ℝ)..1,
      c * (gegenbauerPoly ℝ b k).eval (u * v + Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) * t) *
        (1 - t ^ 2) ^ (b - 1) =
      c * ∫ t in (-1 : ℝ)..1,
        (gegenbauerPoly ℝ b k).eval (u * v + Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) * t) *
          (1 - t ^ 2) ^ (b - 1) by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ ↦ by
        ring,
    integral_gegenbauerPoly_mul_add_mul hb k hxs hyt]
  have hgw := intervalIntegral_one_sub_sq_rpow (lam := b - 1 / 2) (by linarith)
  rw [show b - 1 / 2 - 1 / 2 = b - 1 by ring] at hgw
  have hgw_pos : 0 < GW (b - 1 / 2) := gegenbauerWeightConst_pos (by linarith)
  set Pu := (gegenbauerPoly ℝ b k).eval u; set Pv := (gegenbauerPoly ℝ b k).eval v
  set P1 := (gegenbauerPoly ℝ b k).eval 1
  rw [hgw, show GW (b - 1 / 2) * (c * ((GW (b - 1 / 2))⁻¹ * (Pu * Pv / P1))) =
      (GW (b - 1 / 2) * (GW (b - 1 / 2))⁻¹) * (c * (Pu * Pv / P1)) by ring,
    mul_inv_cancel₀ hgw_pos.ne', one_mul,
    show c * Pu * (c * Pv) / (c * P1) = (c * (c * (Pu * Pv))) / (c * P1) by ring,
    mul_div_mul_left _ _ hc_pos.ne']; ring

/-- **Symmetric Jacobi product integral against `parabolicPolarMeasure2`**: for every `b ≥ 0`,
`k : ℕ`, and `u, v ∈ [-1, 1]`,
`∫ ψ, P_k^{(b - 1/2, b - 1/2)}(u v + √(1 - u²) √(1 - v²) cos ψ) dμ_b^{(2)}(ψ) =
 P_k(u) P_k(v) / P_k(1)`. -/
theorem integral_parabolicPolar2_jacobiPoly {b : ℝ} (hb : 0 ≤ b) (k : ℕ)
    {u v : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ψ, (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval
        (u * v + Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) * Real.cos ψ)
        ∂(parabolicPolarMeasure2 b) =
      (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval u *
        (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval v /
        (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 := by
  set A : ℝ := u * v; set B : ℝ := Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2)
  let R : ℕ → ℝ[X] := fun j ↦
    (C (2⁻¹ * (A - 1)) + C (2⁻¹ * B) * X) ^ (k - j) * (C (2⁻¹ * (A + 1)) + C (2⁻¹ * B) * X) ^ j
  have hlin_deg (c₀ c₁ : ℝ) : (C c₀ + C c₁ * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; omega)
      (natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])))
  have hR_deg (j : ℕ) (hj : j ≤ k) : (R j).natDegree ≤ k := by
    have h1 : ((C (2⁻¹ * (A - 1)) + C (2⁻¹ * B) * X) ^ (k - j)).natDegree ≤ k - j :=
      natDegree_pow_le.trans
        (by simpa only [mul_one] using Nat.mul_le_mul_left (k - j) (hlin_deg _ _))
    have h2 : ((C (2⁻¹ * (A + 1)) + C (2⁻¹ * B) * X) ^ j).natDegree ≤ j :=
      natDegree_pow_le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left j (hlin_deg _ _))
    exact natDegree_mul_le.trans (by omega)
  let P_eval (x : ℝ) : ℝ[X] := ∑ j ∈ range (k + 1),
    (choosePoly ℝ j).comp (X + C ((k : ℝ) - 1 / 2)) *
    (choosePoly ℝ (k - j)).comp (X + C ((k : ℝ) - 1 / 2)) *
    C ((2⁻¹ * (x - 1)) ^ (k - j) * (2⁻¹ * (x + 1)) ^ j)
  have hP_eval (x t : ℝ) : (P_eval x).eval t = (jacobiPoly ℝ (t - 1 / 2) (t - 1 / 2) k).eval x := by
    rw [jacobiPoly_def]; simp only [P_eval, eval_finsetSum, eval_mul, eval_comp, eval_add, eval_X,
      eval_C, eval_choosePoly, eval_pow, eval_sub, eval_one]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show t + ((k : ℝ) - 1 / 2) = t - 1 / 2 + (k : ℝ) by ring]; ring
  let pochPoly : ℝ[X] := (ascPochhammer ℝ (k / 2)).comp (X + C (1 / 2))
  let LHS_poly : ℝ[X] := ∑ j ∈ range (k + 1),
    (choosePoly ℝ j).comp (X + C ((k : ℝ) - 1 / 2)) *
    (choosePoly ℝ (k - j)).comp (X + C ((k : ℝ) - 1 / 2)) *
    ∑ r ∈ range (k + 1), if Odd r then 0
      else C ((R j).coeff r * (ascPochhammer ℝ (r / 2)).eval (1 / 2)) *
        ∏ i ∈ Ico (r / 2) (k / 2), (X + C (1 / 2 + (i : ℝ)))
  let Φ : ℝ[X] := LHS_poly * P_eval 1 - P_eval u * P_eval v * pochPoly
  have hLHS_eval (t : ℝ) (ht : 0 ≤ t) :
      LHS_poly.eval t = (ascPochhammer ℝ (k / 2)).eval (t + 1 / 2) *
        ∫ ψ, (jacobiPoly ℝ (t - 1 / 2) (t - 1 / 2) k).eval (A + B * Real.cos ψ)
          ∂(parabolicPolarMeasure2 t) := by
    have := isProbabilityMeasure_parabolicPolarMeasure2 t
    have hpoint (ψ : ℝ) : (jacobiPoly ℝ (t - 1 / 2) (t - 1 / 2) k).eval (A + B * Real.cos ψ) =
        ∑ j ∈ range (k + 1), (Ring.choose (t - 1 / 2 + (k : ℝ)) j *
          Ring.choose (t - 1 / 2 + (k : ℝ)) (k - j)) * (R j).eval (Real.cos ψ) := by
      rw [jacobiPoly_def]; simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub,
        eval_add, eval_X, eval_one, R]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show 2⁻¹ * (A + B * Real.cos ψ - 1) = 2⁻¹ * (A - 1) + 2⁻¹ * B * Real.cos ψ by ring,
        show 2⁻¹ * (A + B * Real.cos ψ + 1) = 2⁻¹ * (A + 1) + 2⁻¹ * B * Real.cos ψ by ring]; ring
    simp_rw [hpoint]
    have hint_R (j : ℕ) : Integrable (fun ψ ↦ (Ring.choose (t - 1 / 2 + (k : ℝ)) j *
        Ring.choose (t - 1 / 2 + (k : ℝ)) (k - j)) * (R j).eval (Real.cos ψ))
        (parabolicPolarMeasure2 t) := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (Polynomial.continuous (R j)).continuousOn
      exact (Integrable.of_bound
        ((Polynomial.continuous (R j)).comp Real.continuous_cos).aestronglyMeasurable M
        (ae_of_all _ fun ψ ↦
          hM (Real.cos ψ) ⟨Real.neg_one_le_cos ψ, Real.cos_le_one ψ⟩)).const_mul _
    rw [integral_finsetSum _ fun j _ ↦ hint_R j]; simp_rw [integral_const_mul]; rw [Finset.mul_sum]
    simp only [LHS_poly, eval_finsetSum, eval_mul, eval_comp, eval_add, eval_X, eval_C,
      eval_choosePoly]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show t + ((k : ℝ) - 1 / 2) = t - 1 / 2 + (k : ℝ) by ring]
    have hR_sum (ψ : ℝ) : (R j).eval (Real.cos ψ) =
        ∑ r ∈ range (k + 1), (R j).coeff r * (Real.cos ψ) ^ r :=
      eval_eq_sum_range' (lt_of_le_of_lt (hR_deg j hjle) (Nat.lt_succ_self k)) (Real.cos ψ)
    simp_rw [hR_sum]
    have hint_pow (r : ℕ) : Integrable (fun ψ : ℝ ↦ (R j).coeff r * (Real.cos ψ) ^ r)
        (parabolicPolarMeasure2 t) :=
      (Integrable.of_bound (Real.continuous_cos.pow r).aestronglyMeasurable 1 (ae_of_all _ fun ψ ↦
        by change |Real.cos ψ ^ r| ≤ 1
           rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one ψ))).const_mul _
    rw [integral_finsetSum _ fun r _ ↦ hint_pow r]
    simp_rw [integral_const_mul, integral_parabolicPolarMeasure2_cos_pow ht]
    rw [mul_left_comm ((ascPochhammer ℝ (k / 2)).eval (t + 1 / 2))]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r / 2 ≤ k / 2 := Nat.div_le_div_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    split_ifs with hodd
    · simp
    · simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X]
      have hpos : (ascPochhammer ℝ (r / 2)).eval (t + 1 / 2) ≠ 0 :=
        (eval_ascPochhammer_pos (by linarith : 0 < t + 1 / 2) (r / 2)).ne'
      rw [show (∏ i ∈ Ico (r / 2) (k / 2), (t + (1 / 2 + (i : ℝ)))) =
          ∏ i ∈ Ico (r / 2) (k / 2), (t + 1 / 2 + (i : ℝ)) from
            Finset.prod_congr rfl fun i _ ↦ by ring,
        ascPochhammer_eval_split (t + 1 / 2) hrle,
        show (ascPochhammer ℝ (r / 2)).eval (t + 1 / 2) *
          (∏ i ∈ Ico (r / 2) (k / 2), (t + 1 / 2 + (i : ℝ))) * ((R j).coeff r *
            ((ascPochhammer ℝ (r / 2)).eval (1 / 2) /
              (ascPochhammer ℝ (r / 2)).eval (t + 1 / 2))) =
          ((ascPochhammer ℝ (r / 2)).eval (t + 1 / 2) /
            (ascPochhammer ℝ (r / 2)).eval (t + 1 / 2)) * ((R j).coeff r *
              (ascPochhammer ℝ (r / 2)).eval (1 / 2) *
              ∏ i ∈ Ico (r / 2) (k / 2), (t + 1 / 2 + (i : ℝ))) by ring, div_self hpos, one_mul]
  have hΦ_zero_gt (t : ℝ) (ht : 1 / 2 < t) : Φ.eval t = 0 := by
    simp only [Φ, eval_sub, eval_mul, hLHS_eval t (by linarith), hP_eval, pochPoly, eval_comp,
      eval_add, eval_X, eval_C]
    rw [integral_parabolicPolar2_jacobiPoly_of_half_lt ht k hu hv, mul_assoc,
      div_mul_cancel₀ _ (eval_one_jacobiPoly_symm_pos (by linarith) k).ne']; ring
  have hΦ_eq_zero : Φ = 0 := by
    by_contra hne
    obtain ⟨t, ht_mem, ht_not_root⟩ :=
      (Set.Ioi_infinite (1 / 2 : ℝ)).exists_notMem_finset Φ.roots.toFinset
    exact ht_not_root (Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hΦ_zero_gt t ht_mem)))
  have hΦ_b : Φ.eval b = 0 := by rw [hΦ_eq_zero, eval_zero]
  simp only [Φ, eval_sub, eval_mul, hLHS_eval b hb, hP_eval, pochPoly, eval_comp, eval_add,
    eval_X, eval_C] at hΦ_b
  rw [eq_div_iff (eval_one_jacobiPoly_symm_pos hb k).ne']
  exact mul_left_cancel₀ (eval_ascPochhammer_pos (by linarith : 0 < b + 1 / 2) (k / 2)).ne'
    (by linarith [sub_eq_zero.mp hΦ_b])

end Polar2JacobiProduct

/-! ### Section 2: Rotation invariance of `parabolicPolarMeasure1 b ⊗ parabolicPolarMeasure2 b` -/

section Polar12Rotation

private def rotLinearEquiv (γ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun u := (Real.cos γ * u.1 + Real.sin γ * u.2, -Real.sin γ * u.1 + Real.cos γ * u.2)
  invFun w := (Real.cos γ * w.1 - Real.sin γ * w.2, Real.sin γ * w.1 + Real.cos γ * w.2)
  map_add' u v := by ext <;> dsimp <;> ring
  map_smul' c u := by ext <;> dsimp <;> ring
  left_inv u := by
    ext <;> dsimp
    · linear_combination u.1 * Real.cos_sq_add_sin_sq γ
    · linear_combination u.2 * Real.cos_sq_add_sin_sq γ
  right_inv w := by
    ext <;> dsimp
    · linear_combination w.1 * Real.cos_sq_add_sin_sq γ
    · linear_combination w.2 * Real.cos_sq_add_sin_sq γ

private lemma measurePreserving_rotLinearEquiv (γ : ℝ) :
    MeasurePreserving (rotLinearEquiv γ) volume volume := by
  let φ : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.finTwoArrow ℝ ℝ
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (φ.trans (rotLinearEquiv γ)).trans φ.symm
  have hφ : MeasurePreserving φ volume volume := volume_preserving_finTwoArrow ℝ
  have hφs : MeasurePreserving φ.symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm (MeasurableEquiv.finTwoArrow)
  have he : MeasurePreserving e volume volume := by
    have hmeas : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
    refine ⟨hmeas, ?_⟩
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearEquiv]
    have hdet : LinearMap.det (e.symm : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1 := by
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
      simp [e, φ, rotLinearEquiv]; linear_combination Real.cos_sq_add_sin_sq γ
    rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]
  have hcomp : (⇑φ ∘ ⇑e) ∘ ⇑φ.symm = ⇑(rotLinearEquiv γ) := by ext u <;> simp [e, φ]
  simpa only [hcomp] using (hφ.comp he).comp hφs

private lemma integrable_polar12_comp {b : ℝ} (hb : 0 ≤ b) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun p : ℝ × ℝ ↦ G (Real.cos p.1, Real.sin p.1 * Real.cos p.2))
      ((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) := by
  have := isProbabilityMeasure_parabolicPolarMeasure1 (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicPolarMeasure2 b
  have hcont : Continuous (fun p : ℝ × ℝ ↦ G (Real.cos p.1, Real.sin p.1 * Real.cos p.2)) :=
    hG.comp ((Real.continuous_cos.comp continuous_fst).prodMk
      ((Real.continuous_sin.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
      hG.continuousOn
  refine Integrable.of_bound hcont.aestronglyMeasurable M (ae_of_all _ fun p ↦ hM _
    ⟨⟨Real.neg_one_le_cos p.1, Real.cos_le_one p.1⟩,
      abs_le.mp (by rw [abs_mul]; nlinarith [abs_nonneg (Real.sin p.1), abs_nonneg (Real.cos p.2),
        Real.abs_sin_le_one p.1, Real.abs_cos_le_one p.2])⟩)

private lemma scale_Ioo_image {s : ℝ} (hs : 0 < s) :
    (fun t : ℝ ↦ s * t) '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-s) s := by
  ext u₂; refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩,
    fun hu₂ ↦ ⟨u₂ / s, ⟨by rw [lt_div_iff₀ hs]; linarith [hu₂.1],
      by rw [div_lt_iff₀ hs]; linarith [hu₂.2]⟩, mul_div_cancel₀ u₂ hs.ne'⟩⟩

private lemma integrableOn_slice_rpow {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    IntegrableOn (fun u₂ : ℝ ↦ (s ^ 2 - u₂ ^ 2) ^ (b - 1)) (Set.Ioo (-s) s) volume := by
  have hbase : Integrable ((Set.Ioo (-1 : ℝ) 1).indicator (fun t : ℝ ↦ (1 - t ^ 2) ^ (b - 1)))
      volume :=
    (integrableOn_Ioo_one_sub_sq_rpow (by linarith)).integrable_indicator measurableSet_Ioo
  have hcomp : IntegrableOn (fun u₂ : ℝ ↦ (1 - (u₂ / s) ^ 2) ^ (b - 1))
      (Set.Ioo (-s) s) volume := by
    refine (hbase.comp_div hs.ne').integrableOn.congr_fun (fun u₂ hu₂ ↦ ?_) measurableSet_Ioo
    have hmem : u₂ / s ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by rw [lt_div_iff₀ hs]; linarith [hu₂.1], by rw [div_lt_iff₀ hs]; linarith [hu₂.2]⟩
    simp [Set.indicator_of_mem hmem]
  refine IntegrableOn.congr_fun (hcomp.const_mul (s ^ (2 * b - 2))) (fun u₂ hu₂ ↦ ?_)
    measurableSet_Ioo
  have hpos1 : 0 ≤ 1 - (u₂ / s) ^ 2 := by
    rw [div_pow, sub_nonneg, div_le_one (sq_pos_of_pos hs)]; nlinarith [hu₂.1, hu₂.2]
  rw [show (2 * b - 2 : ℝ) = ((2 : ℕ) : ℝ) * (b - 1) by push_cast; ring,
    Real.rpow_mul hs.le, Real.rpow_natCast, ← Real.mul_rpow (sq_nonneg s) hpos1]
  congr 1; field_simp [hs.ne']

private lemma integral_slice_rpow {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    ∫ u₂ in Set.Ioo (-s) s, (s ^ 2 - u₂ ^ 2) ^ (b - 1) =
      (GW (b - 1 / 2))⁻¹ * (s ^ 2) ^ (b - 1 / 2) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (-1 : ℝ) 1)
    (f := fun t : ℝ ↦ s * t) (f' := fun _ ↦ s) measurableSet_Ioo
    (fun t _ ↦ ((hasDerivAt_id t).const_mul s).hasDerivWithinAt.congr_deriv (by ring))
    (fun t₁ _ t₂ _ h ↦ mul_left_cancel₀ hs.ne' h) (fun u₂ ↦ (s ^ 2 - u₂ ^ 2) ^ (b - 1))
  rw [scale_Ioo_image hs] at hsub; rw [hsub]
  have hcongr : ∫ t in Set.Ioo (-1 : ℝ) 1, |s| • (s ^ 2 - (s * t) ^ 2) ^ (b - 1) =
      (s ^ 2) ^ (b - 1 / 2) * ∫ t in Set.Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [smul_eq_mul, abs_of_pos hs]
    rw [show s ^ 2 - (s * t) ^ 2 = s ^ 2 * (1 - t ^ 2) by ring,
      Real.mul_rpow (sq_nonneg s) (by nlinarith [ht.1, ht.2]), ← Real.rpow_natCast s 2,
      ← Real.rpow_mul hs.le, ← mul_assoc,
      show s * s ^ (((2 : ℕ) : ℝ) * (b - 1)) =
        s ^ (1 : ℝ) * s ^ (((2 : ℕ) : ℝ) * (b - 1)) by rw [Real.rpow_one],
      ← Real.rpow_add hs, ← Real.rpow_mul hs.le]
    congr 2; push_cast; ring
  have hgw := intervalIntegral_one_sub_sq_rpow (lam := b - 1 / 2) (by linarith)
  rw [show b - 1 / 2 - 1 / 2 = b - 1 by ring] at hgw
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hgw]; ring

private lemma not_mem_disk_of_not_Ioo {u₁ u₂ : ℝ} (hu1 : u₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (hu₂ : u₂ ∉ Set.Ioo (-Real.sqrt (1 - u₁ ^ 2)) (Real.sqrt (1 - u₁ ^ 2))) :
    ¬ (u₁ ^ 2 + u₂ ^ 2 < 1) := by
  have hs_pos : 0 < Real.sqrt (1 - u₁ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hu1.1, hu1.2])
  have hs_sq : (Real.sqrt (1 - u₁ ^ 2)) ^ 2 = 1 - u₁ ^ 2 :=
    Real.sq_sqrt (by nlinarith [hu1.1, hu1.2])
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hu₂
  rcases hu₂ with h1 | h2 <;> nlinarith

private lemma not_mem_disk_of_fst_not_Ioo {u₁ u₂ : ℝ} (hu₁ : u₁ ∉ Set.Ioo (-1 : ℝ) 1) :
    ¬ (u₁ ^ 2 + u₂ ^ 2 < 1) := fun h ↦
  hu₁ ⟨by nlinarith [sq_nonneg u₂], by nlinarith [sq_nonneg u₂]⟩

private lemma integrableOn_disk_rpow {b : ℝ} (hb : 0 < b) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun u : ℝ × ℝ ↦
        if u.1 ^ 2 + u.2 ^ 2 < 1 then G u * (1 - u.1 ^ 2 - u.2 ^ 2) ^ (b - 1) else 0)
      (volume.prod volume) := by
  let D : Set (ℝ × ℝ) := {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1}
  have hD_open : IsOpen D :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  let H : ℝ × ℝ → ℝ := fun u ↦ if u ∈ D then G u * (1 - u.1 ^ 2 - u.2 ^ 2) ^ (b - 1) else 0
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
    (Measurable.ite hD_open.measurableSet (by fun_prop) measurable_const).aestronglyMeasurable
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
      hG.continuousOn
  have hD_sub : D ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := fun u hu ↦ by
    change u.1 ^ 2 + u.2 ^ 2 < 1 at hu
    exact ⟨⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.2]⟩,
      ⟨by nlinarith [sq_nonneg u.1], by nlinarith [sq_nonneg u.1]⟩⟩
  have hslice_bound (u₁ : ℝ) (hu1 : u₁ ∈ Set.Ioo (-1 : ℝ) 1) (u₂ : ℝ)
      (hu₂ : u₂ ∈ Set.Ioo (-Real.sqrt (1 - u₁ ^ 2)) (Real.sqrt (1 - u₁ ^ 2))) :
      ‖H (u₁, u₂)‖ ≤ M * ((Real.sqrt (1 - u₁ ^ 2)) ^ 2 - u₂ ^ 2) ^ (b - 1) := by
    have hs_sq : (Real.sqrt (1 - u₁ ^ 2)) ^ 2 = 1 - u₁ ^ 2 :=
      Real.sq_sqrt (by nlinarith [hu1.1, hu1.2])
    have hmem : (u₁, u₂) ∈ D := by change u₁ ^ 2 + u₂ ^ 2 < 1; nlinarith [hs_sq, hu₂.1, hu₂.2]
    have hnn : 0 ≤ 1 - u₁ ^ 2 - u₂ ^ 2 := by change u₁ ^ 2 + u₂ ^ 2 < 1 at hmem; linarith
    simp only [H, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hnn _)]
    rw [show 1 - u₁ ^ 2 - u₂ ^ 2 = (Real.sqrt (1 - u₁ ^ 2)) ^ 2 - u₂ ^ 2 by linarith [hs_sq]]
    exact mul_le_mul_of_nonneg_right (hM (u₁, u₂) (hD_sub hmem))
      (Real.rpow_nonneg (by nlinarith [hu₂.1, hu₂.2] : 0 ≤ (Real.sqrt (1 - u₁ ^ 2)) ^ 2 - u₂ ^ 2) _)
  have hslice_int (u₁ : ℝ) : Integrable (fun u₂ ↦ H (u₁, u₂)) volume := by
    by_cases hu1 : u₁ ∈ Set.Ioo (-1 : ℝ) 1
    · set s := Real.sqrt (1 - u₁ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [hu1.1, hu1.2])
      have hdom : Integrable ((Set.Ioo (-s) s).indicator
          (fun u₂ : ℝ ↦ M * (s ^ 2 - u₂ ^ 2) ^ (b - 1))) volume :=
        IntegrableOn.integrable_indicator ((integrableOn_slice_rpow hb hs_pos).const_mul M)
          measurableSet_Ioo
      refine hdom.mono' ((Measurable.ite (hD_open.measurableSet.preimage
        (measurable_const.prodMk measurable_id))
          (by fun_prop) measurable_const).aestronglyMeasurable)
        (ae_of_all _ fun u₂ ↦ ?_)
      by_cases hu₂ : u₂ ∈ Set.Ioo (-s) s
      · rw [Set.indicator_of_mem hu₂]; exact hslice_bound u₁ hu1 u₂ hu₂
      · rw [Set.indicator_of_notMem hu₂]
        have hnot : (u₁, u₂) ∉ D := fun h ↦ not_mem_disk_of_not_Ioo hu1 hu₂ h
        simp [H, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    · rw [show (fun u₂ ↦ H (u₁, u₂)) = 0 from funext fun u₂ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_mem_disk_of_fst_not_Ioo hu1)]
      exact integrable_zero _ _ _
  have houter_int : Integrable (fun u₁ ↦ ∫ u₂, ‖H (u₁, u₂)‖) volume := by
    have hdom : Integrable ((Set.Ioo (-1 : ℝ) 1).indicator
        (fun u₁ : ℝ ↦ M * (GW (b - 1 / 2))⁻¹ * (1 - u₁ ^ 2) ^ (b - 1 / 2))) volume :=
      IntegrableOn.integrable_indicator ((integrableOn_Ioo_one_sub_sq_rpow (by linarith)).const_mul
        (M * (GW (b - 1 / 2))⁻¹)) measurableSet_Ioo
    refine hdom.mono' (AEStronglyMeasurable.integral_prod_right' hH_meas.norm)
      (ae_of_all _ fun u₁ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hu1 : u₁ ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hu1]; set s := Real.sqrt (1 - u₁ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [hu1.1, hu1.2])
      have hs_sq : s ^ 2 = 1 - u₁ ^ 2 := Real.sq_sqrt (by nlinarith [hu1.1, hu1.2])
      rw [(setIntegral_eq_integral_of_forall_compl_eq_zero fun u₂ hu₂ ↦ by
        have hnot : (u₁, u₂) ∉ D := fun h ↦ not_mem_disk_of_not_Ioo hu1 hu₂ h
        simp [H, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]).symm]
      calc ∫ u₂ in Set.Ioo (-s) s, ‖H (u₁, u₂)‖
          ≤ ∫ u₂ in Set.Ioo (-s) s, M * (s ^ 2 - u₂ ^ 2) ^ (b - 1) :=
            integral_mono_ae (hslice_int u₁).norm.integrableOn
              ((integrableOn_slice_rpow hb hs_pos).const_mul M)
              ((ae_restrict_mem measurableSet_Ioo).mono fun u₂ hu₂ ↦ hslice_bound u₁ hu1 u₂ hu₂)
        _ = M * (GW (b - 1 / 2))⁻¹ * (1 - u₁ ^ 2) ^ (b - 1 / 2) := by
            rw [integral_const_mul, integral_slice_rpow hb hs_pos, hs_sq]; ring
    · rw [Set.indicator_of_notMem hu1, show (fun u₂ ↦ ‖H (u₁, u₂)‖) = 0 from funext fun u₂ ↦ by
        have hnot : (u₁, u₂) ∉ D := fun h ↦ not_mem_disk_of_fst_not_Ioo hu1 h
        simp [H, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]]; simp
  exact (integrable_prod_iff hH_meas).mpr ⟨ae_of_all _ hslice_int, houter_int⟩

private lemma integral_parabolicPolar12_eq_disk {b : ℝ} (hb : 0 < b)
    {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ p : ℝ × ℝ, G (Real.cos p.1, Real.sin p.1 * Real.cos p.2)
        ∂((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) =
      GW b * GW (b - 1 / 2) * ∫ u in {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1},
        G u * (1 - u.1 ^ 2 - u.2 ^ 2) ^ (b - 1) := by
  have := isProbabilityMeasure_parabolicPolarMeasure1 (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicPolarMeasure2 b
  rw [integral_prod _ (integrable_polar12_comp hb.le hG)]
  have hc1 : 0 < GW b := gegenbauerWeightConst_pos (by linarith)
  set ρ₁ : ℝ → ℝ := fun ψ ↦ GW b * (Real.sin ψ) ^ (2 * b)
  have hρ₁_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] ρ₁ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun ψ hψ ↦
      mul_nonneg hc1.le (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)
  rw [parabolicPolarMeasure1_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by dsimp only [ρ₁]; fun_prop) hρ₁_nn]
  let D : Set (ℝ × ℝ) := {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1}
  have hD_open : IsOpen D :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  let H : ℝ × ℝ → ℝ := fun u ↦ if u ∈ D then G u * (1 - u.1 ^ 2 - u.2 ^ 2) ^ (b - 1) else 0
  have hH_disk : ∫ u in D, G u * (1 - u.1 ^ 2 - u.2 ^ 2) ^ (b - 1) =
      ∫ u₁ in Set.Ioo (-1 : ℝ) 1,
        ∫ u₂ in Set.Ioo (-Real.sqrt (1 - u₁ ^ 2)) (Real.sqrt (1 - u₁ ^ 2)),
          G (u₁, u₂) * (1 - u₁ ^ 2 - u₂ ^ 2) ^ (b - 1) := by
    rw [show ∫ u in D, G u * (1 - u.1 ^ 2 - u.2 ^ 2) ^ (b - 1) = ∫ u, H u by
        rw [← integral_indicator hD_open.measurableSet]
        exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [Set.indicator, H]),
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod H (integrableOn_disk_rpow hb hG),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo (-1 : ℝ) 1)]
    · refine setIntegral_congr_fun measurableSet_Ioo fun u₁ hu₁ ↦ ?_
      set s := Real.sqrt (1 - u₁ ^ 2)
      have hs_sq : s ^ 2 = 1 - u₁ ^ 2 := Real.sq_sqrt (by nlinarith [hu₁.1, hu₁.2])
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo (-s) s)]
      · refine setIntegral_congr_fun measurableSet_Ioo fun u₂ hu₂ ↦ ?_
        have hmem : (u₁, u₂) ∈ D := by change u₁ ^ 2 + u₂ ^ 2 < 1; nlinarith [hs_sq, hu₂.1, hu₂.2]
        simp [H, ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      · intro u₂ hu₂
        have hnot : (u₁, u₂) ∉ D := fun h ↦ not_mem_disk_of_not_Ioo hu₁ hu₂ h
        simp [H, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    · intro u₁ hu₁
      rw [show (fun u₂ ↦ H (u₁, u₂)) = 0 from funext fun u₂ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_mem_disk_of_fst_not_Ioo hu₁)]; simp
  rw [hH_disk]
  have hsub1 := integral_image_eq_integral_abs_deriv_smul (f := Real.cos)
    (f' := fun ψ : ℝ ↦ -Real.sin ψ) measurableSet_Ioo
    (fun ψ _ ↦ (Real.hasDerivAt_cos ψ).hasDerivWithinAt)
    (fun ψ₁ h₁ ψ₂ h₂ h ↦ Real.injOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ h)
    (fun u₁ : ℝ ↦ ∫ u₂ in Set.Ioo (-Real.sqrt (1 - u₁ ^ 2)) (Real.sqrt (1 - u₁ ^ 2)),
      G (u₁, u₂) * (1 - u₁ ^ 2 - u₂ ^ 2) ^ (b - 1))
  rw [cos_image_Ioo_zero_pi] at hsub1; rw [hsub1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ψ₁ hψ₁ ↦ ?_
  have hs1 : 0 < Real.sin ψ₁ := Real.sin_pos_of_pos_of_lt_pi hψ₁.1 hψ₁.2
  rw [show Real.sqrt (1 - Real.cos ψ₁ ^ 2) = Real.sin ψ₁ by
      rw [show 1 - Real.cos ψ₁ ^ 2 = Real.sin ψ₁ ^ 2 by linarith [Real.sin_sq_add_cos_sq ψ₁],
        Real.sqrt_sq hs1.le],
    integral_parabolicPolarMeasure2_cos_comp hb (fun t ↦ G (Real.cos ψ₁, Real.sin ψ₁ * t))]
  have hsub2 := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (-1 : ℝ) 1)
    (f := fun t : ℝ ↦ Real.sin ψ₁ * t) (f' := fun _ ↦ Real.sin ψ₁) measurableSet_Ioo
    (fun t _ ↦ ((hasDerivAt_id t).const_mul (Real.sin ψ₁)).hasDerivWithinAt.congr_deriv (by ring))
    (fun t₁ _ t₂ _ h ↦ mul_left_cancel₀ hs1.ne' h)
    (fun u₂ : ℝ ↦ G (Real.cos ψ₁, u₂) * (1 - Real.cos ψ₁ ^ 2 - u₂ ^ 2) ^ (b - 1))
  rw [scale_Ioo_image hs1] at hsub2; rw [hsub2]
  have hinner : ∫ t in Set.Ioo (-1 : ℝ) 1, |Real.sin ψ₁| • (G (Real.cos ψ₁, Real.sin ψ₁ * t) *
        (1 - Real.cos ψ₁ ^ 2 - (Real.sin ψ₁ * t) ^ 2) ^ (b - 1)) =
      (Real.sin ψ₁) ^ (2 * b - 1) * ∫ t in (-1 : ℝ)..1,
        G (Real.cos ψ₁, Real.sin ψ₁ * t) * (1 - t ^ 2) ^ (b - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [smul_eq_mul, abs_of_pos hs1]
    rw [show 1 - Real.cos ψ₁ ^ 2 - (Real.sin ψ₁ * t) ^ 2 = Real.sin ψ₁ ^ 2 * (1 - t ^ 2) by
        linear_combination -Real.sin_sq_add_cos_sq ψ₁,
      Real.mul_rpow (sq_nonneg _) (by nlinarith [ht.1, ht.2]),
      ← Real.rpow_natCast (Real.sin ψ₁) 2, ← Real.rpow_mul hs1.le]
    have hpow : Real.sin ψ₁ * (Real.sin ψ₁) ^ (((2 : ℕ) : ℝ) * (b - 1)) =
        (Real.sin ψ₁) ^ (2 * b - 1) := by
      rw [show 2 * b - 1 = 1 + ((2 : ℕ) : ℝ) * (b - 1) by push_cast; ring,
        Real.rpow_add hs1, Real.rpow_one]
    linear_combination (G (Real.cos ψ₁, Real.sin ψ₁ * t) * (1 - t ^ 2) ^ (b - 1)) * hpow
  rw [hinner]; simp only [ρ₁, smul_eq_mul, abs_neg, abs_of_pos hs1]
  have hpow2 : Real.sin ψ₁ * (Real.sin ψ₁) ^ (2 * b - 1) = (Real.sin ψ₁) ^ (2 * b) := by
    conv_rhs => rw [show 2 * b = 1 + (2 * b - 1) by ring, Real.rpow_add hs1, Real.rpow_one]
  linear_combination -(GW b * GW (b - 1 / 2) *
    ∫ t in (-1 : ℝ)..1, G (Real.cos ψ₁, Real.sin ψ₁ * t) * (1 - t ^ 2) ^ (b - 1)) * hpow2

private lemma integral_parabolicPolar12_zero_eq_circle {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ p : ℝ × ℝ, G (Real.cos p.1, Real.sin p.1 * Real.cos p.2)
        ∂((parabolicPolarMeasure1 0).prod (parabolicPolarMeasure2 0)) =
      (GW 0 / 2) * ∫ θ in (-Real.pi)..Real.pi, G (Real.cos θ, Real.sin θ) := by
  have := isProbabilityMeasure_parabolicPolarMeasure1 (by norm_num : -1 / 2 < (0 : ℝ))
  have := isProbabilityMeasure_parabolicPolarMeasure2 0
  rw [integral_prod _ (integrable_polar12_comp le_rfl hG)]
  have hinner (ψ₁ : ℝ) : ∫ ψ₂, G (Real.cos ψ₁, Real.sin ψ₁ * Real.cos ψ₂)
      ∂(parabolicPolarMeasure2 0) =
      (1 / 2 : ℝ) * (G (Real.cos ψ₁, Real.sin ψ₁) + G (Real.cos (-ψ₁), Real.sin (-ψ₁))) := by
    rw [integral_parabolicPolarMeasure2_zero]
    simp only [Real.cos_zero, mul_one, Real.cos_pi, mul_neg_one, Real.cos_neg, Real.sin_neg]
  simp_rw [hinner]
  have hρ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)]
      fun ψ : ℝ ↦ GW 0 * (Real.sin ψ) ^ (2 * (0 : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun ψ hψ ↦
      mul_nonneg (gegenbauerWeightConst_pos (by norm_num)).le
        (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)
  rw [parabolicPolarMeasure1_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop) hρ_nn]
  have hrew : (∫ ψ₁ in Set.Ioo (0 : ℝ) Real.pi,
      (GW 0 * (Real.sin ψ₁) ^ (2 * (0 : ℝ))) •
        ((1 / 2 : ℝ) * (G (Real.cos ψ₁, Real.sin ψ₁) + G (Real.cos (-ψ₁), Real.sin (-ψ₁))))) =
      (GW 0 / 2) * ∫ ψ₁ in (0 : ℝ)..Real.pi,
        (G (Real.cos ψ₁, Real.sin ψ₁) + G (Real.cos (-ψ₁), Real.sin (-ψ₁))) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [mul_zero, Real.rpow_zero, mul_one, smul_eq_mul]; ring
  rw [hrew]; congr 1
  have hcont : Continuous (fun θ : ℝ ↦ G (Real.cos θ, Real.sin θ)) := by fun_prop
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ ↦ G (Real.cos (-θ),
      Real.sin (-θ))).intervalIntegrable _ _),
    show ∫ θ in (0 : ℝ)..Real.pi, G (Real.cos (-θ), Real.sin (-θ)) =
      ∫ θ in (-Real.pi)..0, G (Real.cos θ, Real.sin θ) by
        simpa [neg_zero] using (intervalIntegral.integral_comp_neg
          (f := fun θ : ℝ ↦ G (Real.cos θ, Real.sin θ)) (a := (0 : ℝ)) (b := Real.pi)),
    add_comm, intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]

/-- **Orthogonal rotation invariance of the two-angle polar measure**: for every `b ≥ 0`,
angle `γ : ℝ`, and continuous `f : ℝ × ℝ → ℝ`, integrating
`f (cos ψ₁, cos γ cos ψ₁ + sin γ sin ψ₁ cos ψ₂)` against
`(parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)` equals integrating
`f (cos γ cos ψ₁ - sin γ sin ψ₁ cos ψ₂, cos ψ₁)`. -/
theorem integral_parabolicPolar12_rot {b : ℝ} (hb : 0 ≤ b) (γ : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ p : ℝ × ℝ, f (Real.cos p.1,
        Real.cos γ * Real.cos p.1 + Real.sin γ * Real.sin p.1 * Real.cos p.2)
        ∂((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) =
      ∫ p : ℝ × ℝ, f (Real.cos γ * Real.cos p.1 - Real.sin γ * Real.sin p.1 * Real.cos p.2,
        Real.cos p.1)
        ∂((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) := by
  let G₁ : ℝ × ℝ → ℝ := fun u ↦ f (u.1, Real.cos γ * u.1 + Real.sin γ * u.2)
  let G₂ : ℝ × ℝ → ℝ := fun u ↦ f (Real.cos γ * u.1 - Real.sin γ * u.2, u.1)
  have hG₁ : Continuous G₁ := by dsimp only [G₁]; fun_prop
  have hG₂ : Continuous G₂ := by dsimp only [G₂]; fun_prop
  have hL : (∫ p : ℝ × ℝ, f (Real.cos p.1,
        Real.cos γ * Real.cos p.1 + Real.sin γ * Real.sin p.1 * Real.cos p.2)
        ∂((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b))) =
      ∫ p : ℝ × ℝ, G₁ (Real.cos p.1, Real.sin p.1 * Real.cos p.2)
        ∂((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only [G₁]; congr 2; ring)
  have hR : (∫ p : ℝ × ℝ, f (Real.cos γ * Real.cos p.1 -
        Real.sin γ * Real.sin p.1 * Real.cos p.2, Real.cos p.1)
        ∂((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b))) =
      ∫ p : ℝ × ℝ, G₂ (Real.cos p.1, Real.sin p.1 * Real.cos p.2)
        ∂((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only [G₂]; congr 2; ring)
  rw [hL, hR]
  rcases eq_or_lt_of_le hb with rfl | hbp
  · rw [integral_parabolicPolar12_zero_eq_circle hG₁, integral_parabolicPolar12_zero_eq_circle hG₂]
    congr 1
    rw [show (fun θ : ℝ ↦ G₁ (Real.cos θ, Real.sin θ)) =
        fun θ : ℝ ↦ f (Real.cos θ, Real.cos (θ - γ)) from
          funext fun θ ↦ by simp only [G₁, Real.cos_sub]; congr 2; ring,
      show (fun θ : ℝ ↦ G₂ (Real.cos θ, Real.sin θ)) =
        fun θ : ℝ ↦ f (Real.cos (θ + γ), Real.cos θ) from
          funext fun θ ↦ by simp only [G₂, Real.cos_add]; congr 2; ring]
    have hper : Function.Periodic (fun θ : ℝ ↦ f (Real.cos θ, Real.cos (θ - γ))) (2 * Real.pi) :=
      fun θ ↦ by simp only [Real.cos_add_two_pi,
        show θ + 2 * Real.pi - γ = (θ - γ) + 2 * Real.pi by ring]
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun θ : ℝ ↦ f (Real.cos θ, Real.cos (θ - γ))) (a := -Real.pi) (b := Real.pi) γ
    simp only [add_sub_cancel_right] at hshift; rw [hshift]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show -Real.pi + γ + 2 * Real.pi = Real.pi + γ by ring] using
      hper.intervalIntegral_add_eq (-Real.pi) (-Real.pi + γ)
  · rw [integral_parabolicPolar12_eq_disk hbp hG₁, integral_parabolicPolar12_eq_disk hbp hG₂]
    congr 1
    let D : Set (ℝ × ℝ) := {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1}; let e := rotLinearEquiv γ
    have hnorm (u : ℝ × ℝ) : (e u).1 ^ 2 + (e u).2 ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
      simp only [e, rotLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination (u.1 ^ 2 + u.2 ^ 2) * Real.cos_sq_add_sin_sq γ
    have heq := (measurePreserving_rotLinearEquiv γ).setIntegral_preimage_emb
      e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      (fun w : ℝ × ℝ ↦ G₂ w * (1 - w.1 ^ 2 - w.2 ^ 2) ^ (b - 1)) D
    rw [show e ⁻¹' D = D by
        ext u; change (e u).1 ^ 2 + (e u).2 ^ 2 < 1 ↔ u.1 ^ 2 + u.2 ^ 2 < 1; rw [hnorm]] at heq
    rw [← heq]
    refine setIntegral_congr_fun (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      continuous_const).measurableSet fun u _ ↦ ?_
    have hG : G₂ (e u) = G₁ u := by
      simp only [G₁, G₂, e, rotLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; ext
      · dsimp; linear_combination u.1 * Real.cos_sq_add_sin_sq γ
      · rfl
    rw [hG, show 1 - (e u).1 ^ 2 - (e u).2 ^ 2 = 1 - u.1 ^ 2 - u.2 ^ 2 by linarith [hnorm u]]

end Polar12Rotation

/-! ### Section 3: Full four-variable Koornwinder–Schwartz product formula -/

section FullProductFormula

private def parabolicHarmonicBinom (b : ℝ) (k : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  ∑ j ∈ range (k / 2 + 1),
    (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j) * z₁ ^ (k - 2 * j) * z₂ ^ j

private lemma parabolicHarmonicBinom_eq_eval_jacobiPoly (b : ℝ) (k : ℕ) (z₁ : ℝ) {z₂ : ℝ}
    (hz₂ : 0 < z₂) :
    parabolicHarmonicBinom b k z₁ z₂ =
      z₂ ^ ((k : ℝ) / 2) * (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval (z₁ / Real.sqrt z₂) := by
  have hr : 0 < Real.sqrt z₂ := Real.sqrt_pos.mpr hz₂
  rw [parabolicHarmonicBinom, eval_jacobiPoly_symm_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : 2 * j ≤ k := by have := Finset.mem_range.mp hj; omega
  have hpow : z₂ ^ ((k : ℝ) / 2) * (z₁ / Real.sqrt z₂) ^ (k - 2 * j) =
      z₁ ^ (k - 2 * j) * z₂ ^ j := by
    rw [div_pow, show z₂ ^ ((k : ℝ) / 2) = (Real.sqrt z₂) ^ k by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz₂.le]; ring_nf,
      show (Real.sqrt z₂) ^ k = (Real.sqrt z₂) ^ (k - 2 * j) * (Real.sqrt z₂) ^ (2 * j) by
        rw [← pow_add, Nat.sub_add_cancel hj2], pow_mul, Real.sq_sqrt hz₂.le]
    field_simp [(pow_pos hr (k - 2 * j)).ne']
  linear_combination (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j) * hpow.symm

private lemma parabolicBasisFun_eq_mul_harmonicBinom (a b : ℝ) (k n : ℕ) {z : ℝ × ℝ}
    (hz : z ∈ parabolicBiangle) :
    parabolicBasisFun a b k n z =
      (jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * z.2) *
        parabolicHarmonicBinom b k z.1 z.2 := by
  have hsq : z.1 ^ 2 + (Real.sqrt (z.2 - z.1 ^ 2)) ^ 2 = z.2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr (mem_parabolicBiangle_iff.mp hz).1)]; ring
  rw [← hsq, show parabolicHarmonicBinom b k z.1 (z.1 ^ 2 + (Real.sqrt (z.2 - z.1 ^ 2)) ^ 2) =
    parabolicHarmonicPoly b k z.1 (Real.sqrt (z.2 - z.1 ^ 2)) from
      (parabolicHarmonicPoly_def b k z.1 _).symm,
    parabolicHarmonicPoly_eq_eval_jacobiPoly, hsq, parabolicBasisFun_def, mul_assoc]

private lemma integral_parabolicPolarMeasure2_pi_sub (b : ℝ) (f : ℝ → ℝ) :
    ∫ χ, f (Real.pi - χ) ∂(parabolicPolarMeasure2 b) =
      ∫ χ, f χ ∂(parabolicPolarMeasure2 b) := by
  rw [parabolicPolarMeasure2_def]; split_ifs with hbp
  · have hc : 0 < GW (b - 1 / 2) := gegenbauerWeightConst_pos (by linarith)
    set ρ : ℝ → ℝ := fun ψ ↦ GW (b - 1 / 2) * (Real.sin ψ) ^ (2 * b - 1)
    have hρ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] ρ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun ψ hψ ↦
        mul_nonneg hc.le (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal (by dsimp only [ρ]; fun_prop) hρ_nn,
      TauCeti.MeasureTheory.integral_withDensity_ofReal (by dsimp only [ρ]; fun_prop) hρ_nn,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hsym := intervalIntegral.integral_comp_sub_left
      (f := fun χ : ℝ ↦ ρ χ • f χ) (a := 0) (b := Real.pi) Real.pi
    simp only [sub_self, sub_zero] at hsym; rw [← hsym]
    exact intervalIntegral.integral_congr fun χ _ ↦ by simp only [ρ, Real.sin_pi_sub]
  · have h0 : (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac Real.pi =
        parabolicPolarMeasure2 0 := by simp [parabolicPolarMeasure2_def]
    rw [h0, integral_parabolicPolarMeasure2_zero, integral_parabolicPolarMeasure2_zero]
    simp [add_comm]

private lemma integral_parabolicPolar2_harmonicBinom {b : ℝ} (hb : 0 ≤ b) (k : ℕ)
    (A B : ℝ) (hB : 0 ≤ B) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγpi : γ ≤ Real.pi) :
    ∫ χ, parabolicHarmonicBinom b k
        (A * Real.cos γ - B * Real.sin γ * Real.cos χ) (A ^ 2 + B ^ 2)
        ∂(parabolicPolarMeasure2 b) =
      parabolicHarmonicPoly b k A B *
        ((jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval (Real.cos γ) /
          (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1) := by
  have := isProbabilityMeasure_parabolicPolarMeasure2 b
  by_cases hAB : A ^ 2 + B ^ 2 = 0
  · have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    subst hA0; subst hB0
    simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, integral_const, probReal_univ, one_smul]
    cases k with
    | zero => simp [parabolicHarmonicBinom, parabolicHarmonicPoly_zero]
    | succ m =>
      have hzero_b : parabolicHarmonicBinom b (m + 1) 0 0 = 0 := by
        rw [parabolicHarmonicBinom]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have : 2 * j ≤ m + 1 := by have := Finset.mem_range.mp hj; omega
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp [zero_pow hj0]
      have hzero_p : parabolicHarmonicPoly b (m + 1) 0 0 = 0 := by
        rw [parabolicHarmonicPoly_def]; simpa [parabolicHarmonicBinom] using hzero_b
      rw [hzero_b, hzero_p, zero_mul]
  · have hAB_pos : 0 < A ^ 2 + B ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hAB)
    set R := Real.sqrt (A ^ 2 + B ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hAB_pos
    have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hAB_pos.le
    set u' := A / R; set v' := Real.cos γ
    have hu' : u' ∈ Set.Icc (-1 : ℝ) 1 := by
      have hsq : u' ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hR_pos), hR_sq]; nlinarith [sq_nonneg B]
      exact ⟨by nlinarith, by nlinarith⟩
    have hv' : v' ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos γ, Real.cos_le_one γ⟩
    have hsu' : Real.sqrt (1 - u' ^ 2) = B / R := by
      rw [show 1 - u' ^ 2 = (B / R) ^ 2 by
        dsimp only [u']; rw [div_pow, div_pow, one_sub_div (sq_pos_of_pos hR_pos).ne', hR_sq]
        congr 1; ring, Real.sqrt_sq (div_nonneg hB hR_pos.le)]
    have hsv' : Real.sqrt (1 - v' ^ 2) = Real.sin γ := by
      rw [show 1 - v' ^ 2 = Real.sin γ ^ 2 by linarith [Real.sin_sq_add_cos_sq γ],
        Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hγ0 hγpi)]
    simp_rw [parabolicHarmonicBinom_eq_eval_jacobiPoly b k _ hAB_pos]
    rw [integral_const_mul]
    have harg (χ : ℝ) : (A * Real.cos γ - B * Real.sin γ * Real.cos χ) / R =
        u' * v' + Real.sqrt (1 - u' ^ 2) * Real.sqrt (1 - v' ^ 2) * Real.cos (Real.pi - χ) := by
      rw [hsu', hsv', Real.cos_pi_sub]; dsimp only [u', v']; ring
    have hsub : (∫ χ, (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval
          ((A * Real.cos γ - B * Real.sin γ * Real.cos χ) / R) ∂(parabolicPolarMeasure2 b)) =
        ∫ χ, (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval
          (u' * v' + Real.sqrt (1 - u' ^ 2) * Real.sqrt (1 - v' ^ 2) * Real.cos (Real.pi - χ))
          ∂(parabolicPolarMeasure2 b) :=
      integral_congr_ae (ae_of_all _ fun χ ↦ by dsimp only; rw [harg χ])
    rw [hsub, integral_parabolicPolarMeasure2_pi_sub b (fun χ ↦
        (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval
          (u' * v' + Real.sqrt (1 - u' ^ 2) * Real.sqrt (1 - v' ^ 2) * Real.cos χ)),
      integral_parabolicPolar2_jacobiPoly hb k hu' hv', parabolicHarmonicPoly_eq_eval_jacobiPoly]
    dsimp only [u', v', R]; ring

private lemma trig_comb_mem_Icc (α β θ : ℝ) :
    Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos θ ∈ Set.Icc (-2 : ℝ) 2 ∧
    Real.cos α * Real.cos β - Real.sin α * Real.sin β * Real.cos θ ∈ Set.Icc (-2 : ℝ) 2 := by
  have h1 : |Real.cos α * Real.cos β| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (Real.cos α), abs_nonneg (Real.cos β),
      Real.abs_cos_le_one α, Real.abs_cos_le_one β]
  have h2 : |Real.sin α * Real.sin β * Real.cos θ| ≤ 1 := by
    have hab : |Real.sin α * Real.sin β| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.sin α), abs_nonneg (Real.sin β),
        Real.abs_sin_le_one α, Real.abs_sin_le_one β]
    rw [abs_mul]; nlinarith [abs_nonneg (Real.sin α * Real.sin β), abs_nonneg (Real.cos θ),
      hab, Real.abs_cos_le_one θ]
  rw [abs_le] at h1 h2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma koornwinder_schwartz_product_formula_interior
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {k n : ℕ}
    {x y : ℝ × ℝ} (hx : x.1 ^ 2 < x.2 ∧ x.2 < 1) (hy : y.1 ^ 2 < y.2 ∧ y.2 < 1) :
    parabolicBasisFun a b k n x * parabolicBasisFun a b k n y =
      parabolicBasisFun a b k n parabolicCorner *
        parabolicTranslate a b x (parabolicBasisFun a b k n) y := by
  have hx_mem : x ∈ parabolicBiangle := mem_parabolicBiangle_iff.mpr ⟨hx.1.le, hx.2.le⟩
  have hy_mem : y ∈ parabolicBiangle := mem_parabolicBiangle_iff.mpr ⟨hy.1.le, hy.2.le⟩
  have hx2_pos : 0 < x.2 := lt_of_le_of_lt (sq_nonneg x.1) hx.1
  have hy2_pos : 0 < y.2 := lt_of_le_of_lt (sq_nonneg y.1) hy.1
  have := isProbabilityMeasure_parabolicRadialMeasure (by linarith : -1 < b) hba
  have := isProbabilityMeasure_parabolicPolarMeasure1 (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicPolarMeasure2 b
  have := isProbabilityMeasure_parabolicProductMeasure hb hba
  set s : ℝ := Real.sqrt (x.2 * y.2); set t₀ : ℝ := Real.sqrt ((1 - x.2) * (1 - y.2))
  set u : ℝ := x.1 / Real.sqrt x.2; set v : ℝ := y.1 / Real.sqrt y.2
  have hu : u ∈ Set.Icc (-1 : ℝ) 1 := by
    have : u ^ 2 < 1 := by rw [div_pow, Real.sq_sqrt hx2_pos.le, div_lt_one hx2_pos]; exact hx.1
    exact ⟨by nlinarith, by nlinarith⟩
  have hv : v ∈ Set.Icc (-1 : ℝ) 1 := by
    have : v ^ 2 < 1 := by rw [div_pow, Real.sq_sqrt hy2_pos.le, div_lt_one hy2_pos]; exact hy.1
    exact ⟨by nlinarith, by nlinarith⟩
  let cγ : ℝ → ℝ := fun ψ₂ ↦ u * v + Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - v ^ 2) * Real.cos ψ₂
  let γ : ℝ → ℝ := fun ψ₂ ↦ Real.arccos (cγ ψ₂)
  have haux_eq (ψ₂ : ℝ) : parabolicProductAux x y ψ₂ = s * cγ ψ₂ := by
    rw [parabolicProductAux_def]
    have hsu : Real.sqrt (1 - u ^ 2) = Real.sqrt (x.2 - x.1 ^ 2) / Real.sqrt x.2 := by
      rw [show 1 - u ^ 2 = (x.2 - x.1 ^ 2) / x.2 by
        dsimp only [u]; rw [div_pow, Real.sq_sqrt hx2_pos.le, one_sub_div hx2_pos.ne'],
        Real.sqrt_div (by linarith [hx.1])]
    have hsv : Real.sqrt (1 - v ^ 2) = Real.sqrt (y.2 - y.1 ^ 2) / Real.sqrt y.2 := by
      rw [show 1 - v ^ 2 = (y.2 - y.1 ^ 2) / y.2 by
        dsimp only [v]; rw [div_pow, Real.sq_sqrt hy2_pos.le, one_sub_div hy2_pos.ne'],
        Real.sqrt_div (by linarith [hy.1])]
    dsimp only [cγ, s]; rw [hsu, hsv, Real.sqrt_mul hx2_pos.le, Real.sqrt_mul (by linarith [hx.1])]
    dsimp only [u, v]
    field_simp [(Real.sqrt_pos.mpr hx2_pos).ne', (Real.sqrt_pos.mpr hy2_pos).ne']
  have hcγ_mem (ψ₂ : ℝ) : cγ ψ₂ ∈ Set.Icc (-1 : ℝ) 1 := by
    have hle := parabolicProductAux_sq_le hx_mem hy_mem ψ₂
    rw [haux_eq ψ₂, mul_pow, Real.sq_sqrt (mul_nonneg hx2_pos.le hy2_pos.le)] at hle
    have : (cγ ψ₂) ^ 2 ≤ 1 := by nlinarith [mul_pos hx2_pos hy2_pos]
    exact ⟨by nlinarith, by nlinarith⟩
  have hcos_γ (ψ₂ : ℝ) : Real.cos (γ ψ₂) = cγ ψ₂ := Real.cos_arccos (hcγ_mem ψ₂).1 (hcγ_mem ψ₂).2
  have hB_eq (ψ₂ : ℝ) :
      Real.sqrt (x.2 * y.2 - (parabolicProductAux x y ψ₂) ^ 2) = s * Real.sin (γ ψ₂) := by
    rw [haux_eq ψ₂, Real.sin_arccos, show x.2 * y.2 - (s * cγ ψ₂) ^ 2 =
      (x.2 * y.2) * (1 - (cγ ψ₂) ^ 2) by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hx2_pos.le hy2_pos.le)]; ring,
      Real.sqrt_mul (mul_nonneg hx2_pos.le hy2_pos.le)]
  let F : ℝ × ℝ → ℝ := fun z ↦
    (jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * z.2) * parabolicHarmonicBinom b k z.1 z.2
  have hF_cont : Continuous F := by
    dsimp only [F, parabolicHarmonicBinom]; fun_prop
  have hmap_rew (r ψ₁ ψ₂ ψ₃ : ℝ) :
      parabolicProductMap x y (r, ψ₁, ψ₂, ψ₃) = (s * Real.cos (γ ψ₂) + r * t₀ * Real.cos ψ₁,
        x.2 * y.2 + r ^ 2 * (1 - x.2) * (1 - y.2) + 2 * r * t₀ * s *
          (Real.cos (γ ψ₂) * Real.cos ψ₁ + Real.sin (γ ψ₂) * Real.sin ψ₁ * Real.cos ψ₃)) := by
    rw [parabolicProductMap_def, hB_eq ψ₂, haux_eq ψ₂, ← hcos_γ ψ₂]
    exact Prod.ext (by ring) (by ring)
  have hF_eq : parabolicTranslate a b x (parabolicBasisFun a b k n) y =
      ∫ ω, F (parabolicProductMap x y ω) ∂(parabolicProductMeasure a b) := by
    rw [parabolicTranslate_def]
    exact integral_congr_ae ((ae_parabolicProductMeasure_mem hb hba).mono fun ω hω ↦
      parabolicBasisFun_eq_mul_harmonicBinom a b k n
        (parabolicProductMap_mem_parabolicBiangle hx_mem hy_mem hω))
  obtain ⟨MF, hMF⟩ : ∃ M : ℝ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ ψ₁ ψ₂ ψ₃ : ℝ,
      ‖F (parabolicProductMap x y (r, ψ₁, ψ₂, ψ₃))‖ ≤ M := by
    have hcont : Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ F (s * q.2.2.1 + q.1 * t₀ * q.2.1,
        x.2 * y.2 + q.1 ^ 2 * (1 - x.2) * (1 - y.2) + 2 * q.1 * t₀ * s * q.2.2.2)) := by
      refine hF_cont.comp (Continuous.prodMk ?_ ?_) <;> fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2)))).exists_bound_of_continuousOn
          hcont.continuousOn
    exact ⟨M, fun r hr ψ₁ ψ₂ ψ₃ ↦ by
      rw [hmap_rew]; exact hM (r, Real.cos ψ₁, Real.cos (γ ψ₂), _)
        ⟨hr, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩,
          (trig_comb_mem_Icc (γ ψ₂) ψ₁ ψ₃).1⟩⟩
  have hF_int : Integrable (fun ω ↦ F (parabolicProductMap x y ω))
      ((parabolicRadialMeasure a b).prod ((parabolicPolarMeasure1 b).prod
        ((parabolicPolarMeasure2 b).prod (parabolicPolarMeasure2 b)))) := by
    rw [← parabolicProductMeasure_def]
    exact Integrable.of_bound (hF_cont.comp (continuous_parabolicProductMap.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable MF
      ((ae_parabolicProductMeasure_mem hb hba).mono fun ω hω ↦ hMF ω.1 hω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
  have hstep1 (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      ∫ ω' : ℝ × ℝ × ℝ, F (parabolicProductMap x y (r, ω'))
          ∂((parabolicPolarMeasure1 b).prod ((parabolicPolarMeasure2 b).prod
            (parabolicPolarMeasure2 b))) =
        (∫ ψ₂, (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval (cγ ψ₂) /
            (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 ∂(parabolicPolarMeasure2 b)) *
          ∫ φ, (jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * (x.2 * y.2 +
              r ^ 2 * (1 - x.2) * (1 - y.2) + 2 * r * s * t₀ * Real.cos φ)) *
            parabolicHarmonicPoly b k (s + r * t₀ * Real.cos φ) (r * t₀ * Real.sin φ)
            ∂(parabolicPolarMeasure1 b) := by
    have hcont3 : Continuous (fun ω' : ℝ × ℝ × ℝ ↦ F (parabolicProductMap x y (r, ω'))) :=
      hF_cont.comp (continuous_parabolicProductMap.comp
        (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
    rw [integral_prod _ (Integrable.of_bound hcont3.aestronglyMeasurable MF
      (ae_of_all _ fun ω' ↦ hMF r hr ω'.1 ω'.2.1 ω'.2.2))]
    have hinner_int (ψ₁ : ℝ) : Integrable
        (fun q : ℝ × ℝ ↦ F (parabolicProductMap x y (r, ψ₁, q.1, q.2)))
        ((parabolicPolarMeasure2 b).prod (parabolicPolarMeasure2 b)) :=
      Integrable.of_bound (hcont3.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        MF (ae_of_all _ fun q ↦ hMF r hr ψ₁ q.1 q.2)
    simp_rw [integral_prod _ (hinner_int _)]
    have hswap_int : Integrable (Function.uncurry fun ψ₁ ψ₂ ↦
        ∫ ψ₃, F (parabolicProductMap x y (r, ψ₁, ψ₂, ψ₃)) ∂(parabolicPolarMeasure2 b))
        ((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) := by
      have hc3 : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ F (parabolicProductMap x y (r, p.1.1, p.1.2,
          p.2))) := hcont3.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      have hc2 : Continuous (fun p : ℝ × ℝ ↦
          ∫ ψ₃, F (parabolicProductMap x y (r, p.1, p.2, ψ₃)) ∂(parabolicPolarMeasure2 b)) :=
        continuous_of_dominated (bound := fun _ ↦ MF)
          (fun _ ↦ (hc3.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun p ↦ ae_of_all _ fun ψ₃ ↦ hMF r hr p.1 p.2 ψ₃) (integrable_const MF)
          (ae_of_all _ fun _ ↦ hc3.comp (continuous_id.prodMk continuous_const))
      refine Integrable.of_bound hc2.aestronglyMeasurable MF (ae_of_all _ fun p ↦
        (norm_integral_le_integral_norm _).trans ((integral_mono_ae (Integrable.of_bound
          (hc3.comp (continuous_const.prodMk continuous_id)).norm.aestronglyMeasurable MF
          (ae_of_all _ fun ψ₃ ↦ by simpa using hMF r hr p.1 p.2 ψ₃))
          (integrable_const MF) (ae_of_all _ fun ψ₃ ↦ hMF r hr p.1 p.2 ψ₃)).trans (by simp)))
    rw [integral_integral_swap hswap_int]
    have hpsi2 (ψ₂ : ℝ) :
        ∫ ψ₁, ∫ ψ₃, F (parabolicProductMap x y (r, ψ₁, ψ₂, ψ₃))
            ∂(parabolicPolarMeasure2 b) ∂(parabolicPolarMeasure1 b) =
          ((jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval (cγ ψ₂) /
            (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1) *
          ∫ φ, (jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * (x.2 * y.2 +
              r ^ 2 * (1 - x.2) * (1 - y.2) + 2 * r * s * t₀ * Real.cos φ)) *
            parabolicHarmonicPoly b k (s + r * t₀ * Real.cos φ) (r * t₀ * Real.sin φ)
            ∂(parabolicPolarMeasure1 b) := by
      let f_rot : ℝ × ℝ → ℝ := fun w ↦ F (s * Real.cos (γ ψ₂) + r * t₀ * w.1,
        x.2 * y.2 + r ^ 2 * (1 - x.2) * (1 - y.2) + 2 * r * t₀ * s * w.2)
      have hf_rot : Continuous f_rot := by dsimp only [f_rot]; fun_prop
      have hpair_int : Integrable (fun p : ℝ × ℝ ↦ f_rot (Real.cos p.1,
            Real.cos (γ ψ₂) * Real.cos p.1 + Real.sin (γ ψ₂) * Real.sin p.1 * Real.cos p.2))
          ((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) :=
        Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable MF
          (ae_of_all _ fun p ↦ by simpa only [f_rot, ← hmap_rew] using hMF r hr p.1 ψ₂ p.2)
      rw [show (∫ ψ₁, ∫ ψ₃, F (parabolicProductMap x y (r, ψ₁, ψ₂, ψ₃))
            ∂(parabolicPolarMeasure2 b) ∂(parabolicPolarMeasure1 b)) =
          ∫ p : ℝ × ℝ, f_rot (Real.cos p.1, Real.cos (γ ψ₂) * Real.cos p.1 +
              Real.sin (γ ψ₂) * Real.sin p.1 * Real.cos p.2)
            ∂((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) by
          rw [integral_prod _ hpair_int]
          exact integral_congr_ae (ae_of_all _ fun ψ₁ ↦
            integral_congr_ae (ae_of_all _ fun ψ₃ ↦ by simp only [f_rot, hmap_rew])),
        integral_parabolicPolar12_rot hb (γ ψ₂) hf_rot]
      have hrot_int : Integrable (fun p : ℝ × ℝ ↦ f_rot (Real.cos (γ ψ₂) * Real.cos p.1 -
            Real.sin (γ ψ₂) * Real.sin p.1 * Real.cos p.2, Real.cos p.1))
          ((parabolicPolarMeasure1 b).prod (parabolicPolarMeasure2 b)) := by
        obtain ⟨M2, hM2⟩ := (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
            hf_rot.continuousOn
        exact Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable M2
          (ae_of_all _ fun p ↦ hM2 _ ⟨(trig_comb_mem_Icc (γ ψ₂) p.1 p.2).2,
            ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩)
      rw [integral_prod _ hrot_int, ← integral_const_mul]
      have hφ_ae : ∀ᵐ φ ∂(parabolicPolarMeasure1 b), φ ∈ Set.Icc (0 : ℝ) Real.pi := by
        rw [parabolicPolarMeasure1_def]
        exact withDensity_absolutelyContinuous _ _
          ((ae_restrict_mem measurableSet_Ioo).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩)
      refine integral_congr_ae (hφ_ae.mono fun φ hφ ↦ ?_)
      have hz2_eq : x.2 * y.2 + r ^ 2 * (1 - x.2) * (1 - y.2) + 2 * r * t₀ * s * Real.cos φ =
          (s + r * t₀ * Real.cos φ) ^ 2 + (r * t₀ * Real.sin φ) ^ 2 := by
        have hs2 : s ^ 2 = x.2 * y.2 := Real.sq_sqrt (mul_nonneg hx2_pos.le hy2_pos.le)
        have ht2 : t₀ ^ 2 = (1 - x.2) * (1 - y.2) :=
          Real.sq_sqrt (mul_nonneg (by linarith [hx.2]) (by linarith [hy.2]))
        linear_combination -hs2 - r ^ 2 * ht2 - r ^ 2 * t₀ ^ 2 * Real.cos_sq_add_sin_sq φ
      have hchi_eq (χ : ℝ) : f_rot (Real.cos (γ ψ₂) * Real.cos φ -
            Real.sin (γ ψ₂) * Real.sin φ * Real.cos χ, Real.cos φ) =
          (jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * (x.2 * y.2 +
              r ^ 2 * (1 - x.2) * (1 - y.2) + 2 * r * s * t₀ * Real.cos φ)) *
            parabolicHarmonicBinom b k ((s + r * t₀ * Real.cos φ) * Real.cos (γ ψ₂) -
                (r * t₀ * Real.sin φ) * Real.sin (γ ψ₂) * Real.cos χ)
              ((s + r * t₀ * Real.cos φ) ^ 2 + (r * t₀ * Real.sin φ) ^ 2) := by
        dsimp only [f_rot, F]; congr 1
        · congr 1; ring
        · rw [hz2_eq]; congr 1; ring
      simp_rw [hchi_eq]
      rw [integral_const_mul, integral_parabolicPolar2_harmonicBinom hb k
        (s + r * t₀ * Real.cos φ) (r * t₀ * Real.sin φ)
        (mul_nonneg (mul_nonneg hr.1 (Real.sqrt_nonneg _))
          (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2))
        (Real.arccos_nonneg _) (Real.arccos_le_pi _), hcos_γ]; ring
    simp_rw [hpsi2]; rw [integral_mul_const]
  rw [hF_eq, parabolicProductMeasure_def, integral_prod _ hF_int,
    integral_congr_ae ((ae_parabolicRadialMeasure_mem_Icc a b).mono fun r hr ↦ hstep1 r hr),
    integral_const_mul, integral_div, integral_parabolicPolar2_jacobiPoly hb k hu hv,
    integral_parabolicRadial_polar1_basis hb hba k (n - k)
      ⟨hx2_pos.le, hx.2.le⟩ ⟨hy2_pos.le, hy.2.le⟩]
  have hcorner : parabolicBasisFun a b k n parabolicCorner =
      (jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (-1) *
        (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 := by
    rw [parabolicBasisFun_def, parabolicCorner_fst, parabolicCorner_snd,
      show (1 : ℝ) - 2 * 1 = -1 by ring, Real.sqrt_one, div_one, Real.one_rpow, mul_one]
  set P1 := (jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1
  set Pm := (jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (-1)
  have hp1_ne : P1 ≠ 0 := (eval_one_jacobiPoly_symm_pos hb k).ne'
  have hpm_ne : Pm ≠ 0 := eval_neg_one_jacobiPoly_ne_zero (by linarith : 0 ≤ a) k (n - k)
  rw [hcorner, parabolicBasisFun_def, parabolicBasisFun_def, Real.mul_rpow hx2_pos.le hy2_pos.le]
  dsimp only [u, v]; field_simp [hp1_ne, hpm_ne]

/-- **Four-variable Koornwinder–Schwartz product formula on the parabolic biangle**:
for all real parameters `0 ≤ b ≤ a`, degrees `k ≤ n`, and points `x, y ∈ parabolicBiangle`,
`parabolicBasisFun a b k n x * parabolicBasisFun a b k n y =
 parabolicBasisFun a b k n parabolicCorner *
   parabolicTranslate a b x (parabolicBasisFun a b k n) y`. -/
theorem koornwinder_schwartz_product_formula
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) {k n : ℕ} (_hkn : k ≤ n)
    {x y : ℝ × ℝ} (hx : x ∈ parabolicBiangle) (hy : y ∈ parabolicBiangle) :
    parabolicBasisFun a b k n x * parabolicBasisFun a b k n y =
      parabolicBasisFun a b k n parabolicCorner *
        parabolicTranslate a b x (parabolicBasisFun a b k n) y := by
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := parabolicBiangle ×ˢ parabolicBiangle
  let LHS : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    parabolicBasisFun a b k n p.1 * parabolicBasisFun a b k n p.2
  let RHS : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    parabolicBasisFun a b k n parabolicCorner *
      parabolicTranslate a b p.1 (parabolicBasisFun a b k n) p.2
  change LHS (x, y) = RHS (x, y)
  have hLHS_cont : ContinuousOn LHS S :=
    ((continuousOn_parabolicBasisFun a b k n).comp continuousOn_fst fun _ (h : _ ∈ S) ↦ h.1).mul
      ((continuousOn_parabolicBasisFun a b k n).comp continuousOn_snd fun _ (h : _ ∈ S) ↦ h.2)
  have hRHS_cont : ContinuousOn RHS S := by
    have := isProbabilityMeasure_parabolicProductMeasure hb hba
    let F : ℝ × ℝ → ℝ := fun z ↦
      (jacobiPoly ℝ (b + (k : ℝ)) a (n - k)).eval (1 - 2 * z.2) * parabolicHarmonicBinom b k z.1 z.2
    have hcomp_cont : Continuous (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ × ℝ × ℝ) ↦
        F (parabolicProductMap q.1.1 q.1.2 q.2)) :=
      (by dsimp only [F, parabolicHarmonicBinom]; fun_prop : Continuous F).comp
        (continuous_parabolicProductMap.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    let Ω : Set (ℝ × ℝ × ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) Real.pi ×ˢ
      (Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (0 : ℝ) Real.pi))
    obtain ⟨M, hM⟩ := ((isCompact_parabolicBiangle.prod isCompact_parabolicBiangle).prod
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))) :
      IsCompact (S ×ˢ Ω)).exists_bound_of_continuousOn hcomp_cont.continuousOn
    have htrans_cont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ∫ ω, F (parabolicProductMap p.1 p.2 ω) ∂(parabolicProductMeasure a b)) S :=
      continuousOn_of_dominated (bound := fun _ ↦ M)
        (fun _ _ ↦ (hcomp_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (fun p hp ↦ (ae_parabolicProductMeasure_mem hb hba).mono fun ω hω ↦
          hM (p, ω) ⟨hp, ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2⟩⟩) (integrable_const M)
        (ae_of_all _ fun _ ↦ (hcomp_cont.comp (continuous_id.prodMk continuous_const)).continuousOn)
    refine ((continuousOn_const (c := parabolicBasisFun a b k n parabolicCorner)).mul
      htrans_cont).congr fun p hp ↦ ?_
    dsimp only [RHS]; congr 1; rw [parabolicTranslate_def]
    exact integral_congr_ae ((ae_parabolicProductMeasure_mem hb hba).mono fun ω hω ↦
      parabolicBasisFun_eq_mul_harmonicBinom a b k n
        (parabolicProductMap_mem_parabolicBiangle hp.1 hp.2 hω))
  let IntS : Set S :=
    {q : S | (q.val.1.1 ^ 2 < q.val.1.2 ∧ q.val.1.2 < 1) ∧ (q.val.2.1 ^ 2 < q.val.2.2 ∧
        q.val.2.2 < 1)}
  have hEq_sub : Set.EqOn (S.domRestrict LHS) (S.domRestrict RHS) IntS :=
    fun q hq ↦ koornwinder_schwartz_product_formula_interior hb hba hq.1 hq.2
  have hmem_clos : (⟨(x, y), ⟨hx, hy⟩⟩ : S) ∈ closure IntS := by
    rw [Metric.mem_closure_iff]; intro ε hε
    have hshift (z : ℝ × ℝ) (hz : z ∈ parabolicBiangle) :
        ∃ z' : ℝ × ℝ, (z'.1 ^ 2 < z'.2 ∧ z'.2 < 1) ∧ dist z z' < ε := by
      set θ : ℝ := min (ε / 4) (1 / 2)
      have hθ0 : 0 < θ := lt_min (by linarith) (by norm_num)
      have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨((1 - θ) * z.1, (1 - θ) * z.2 + θ / 2), ⟨?_, ?_⟩, ?_⟩
      · have := (mem_parabolicBiangle_iff.mp hz).1
        nlinarith [sq_nonneg z.1, mul_nonneg hθ0.le (sub_nonneg.mpr hθ1.le)]
      · nlinarith [(mem_parabolicBiangle_iff.mp hz).2]
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hz1 : |z.1| ≤ 1 := abs_le.mpr (fst_mem_Icc_of_mem_parabolicBiangle hz)
        have hz2 := snd_mem_Icc_of_mem_parabolicBiangle hz
        have hd1 : |z.1 - (1 - θ) * z.1| ≤ θ := by
          rw [show z.1 - (1 - θ) * z.1 = θ * z.1 by ring, abs_mul, abs_of_pos hθ0]; nlinarith
        have hd2 : |z.2 - ((1 - θ) * z.2 + θ / 2)| ≤ θ := by
          rw [show z.2 - ((1 - θ) * z.2 + θ / 2) = θ * (z.2 - 1 / 2) by ring, abs_mul,
            abs_of_pos hθ0]
          have : |z.2 - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hz2.1], by linarith [hz2.2]⟩
          nlinarith
        exact lt_of_le_of_lt (max_le hd1 hd2) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    obtain ⟨x', hx'_int, hx'_dist⟩ := hshift x hx; obtain ⟨y', hy'_int, hy'_dist⟩ := hshift y hy
    refine ⟨⟨(x', y'), ⟨mem_parabolicBiangle_iff.mpr ⟨hx'_int.1.le, hx'_int.2.le⟩,
      mem_parabolicBiangle_iff.mpr ⟨hy'_int.1.le, hy'_int.2.le⟩⟩⟩, ⟨hx'_int, hy'_int⟩, ?_⟩
    change dist (x, y) (x', y') < ε; rw [Prod.dist_eq]; exact max_lt hx'_dist hy'_dist
  exact (hEq_sub.closure (continuousOn_iff_continuous_domRestrict.mp hLHS_cont)
    (continuousOn_iff_continuous_domRestrict.mp hRHS_cont)) hmem_clos

end FullProductFormula

end PaperLib.ParabolicBiangle
