module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalPolynomialAverage
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.ProductTranslate
public import PaperLib.Analysis.OrthogonalPolynomials.ParabolicBiangle.SphericalAverage

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Algebra.MvPolynomial.HomogeneousRename
import PaperLib.Algebra.Polynomial.BinomialPoly
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Radial–Polar Monomial Moments and Half-Integer Polynomial Reduction

This module computes the monomial moments of the radial and first polar angle measures on the
parabolic biangle, constructs the bivariate integrand polynomial in $(r^2, r \cos \varphi)$,
matches these moments with spherical averages on $S^{r - 1}$, and proves the half-integer
polynomial reduction principle for the Koornwinder–Schwartz radial–polar product formula,
formalized under standard Lean axioms.

## Main definitions and results

* `PaperLib.ParabolicBiangle.integrandPolyReal`,
  `PaperLib.ParabolicBiangle.eval_integrandPolyReal`, and
  `PaperLib.ParabolicBiangle.eval_integrandPolyReal_polar`: the bivariate polynomial representing
  the radial–polar integrand in $(R, W) = (r^2, r \cos \varphi)$.
* `PaperLib.ParabolicBiangle.integral_parabolicRadial_polar1_eval_mvPoly` and
  `PaperLib.ParabolicBiangle.sphereAvg_RW_moment`: exact evaluation of bivariate polynomial
  integrals against `parabolicRadialMeasure a b ⊗ parabolicPolarMeasure1 b` and matching with
  `sphereAvg`.
* `PaperLib.ParabolicBiangle.reduction_to_half_int`: polynomial identity principle reducing the
  radial–polar product formula for all $0 \le b \le a$ to half-integer parameters
  $b = p / 2 - 1$, $a = r / 2 - 1$ with integers $4 \le p < r$.

## References

* T. H. Koornwinder and A. L. Schwartz, *Product formulas and associated hypergroups for orthogonal
  polynomials on the simplex and on a parabolic biangle*, Constructive Approximation 13 (1997),
  537–567.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory ParabolicBiangle PaperLib.Polynomial PaperLib.MvPolynomial
open scoped Topology ENNReal Polynomial RealInnerProductSpace

namespace PaperLib.ParabolicBiangle

private abbrev JB := Polynomial.jacobiBetaConst

private abbrev GW := Polynomial.gegenbauerWeightConst

section MomentsAndPolynomialReduction

open _root_.MvPolynomial

private lemma ascPochhammer_eval_split (x : ℝ) {n N : ℕ} (hnN : n ≤ N) :
    (ascPochhammer ℝ N).eval x =
      (ascPochhammer ℝ n).eval x * ∏ i ∈ Ico n N, (x + (i : ℝ)) := by
  induction N with
  | zero =>
    have h0 : n = 0 := Nat.eq_zero_of_le_zero hnN
    subst h0; simp
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hnN with rfl | hlt
    · simp
    · have hle : n ≤ N := Nat.lt_succ_iff.mp hlt
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ih hle, prod_Ico_succ_top hle, mul_assoc]

private lemma integral_parabolicRadialMeasure_pow_two_mul
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (p : ℕ) :
    ∫ r, r ^ (2 * p) ∂(parabolicRadialMeasure a b) =
      (ascPochhammer ℝ p).eval (b + 1) / (ascPochhammer ℝ p).eval (a + 1) := by
  rw [parabolicRadialMeasure_def]; split_ifs with hlt
  · set c := JB b (a - b - 1)
    have hc : 0 < c := Polynomial.jacobiBetaConst_pos (by linarith) (by linarith)
    set ρ : ℝ → ℝ := fun r ↦ 2 * c * r ^ (2 * b + 1) * (1 - r ^ 2) ^ (a - b - 1)
    have hρ_m : AEMeasurable ρ (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by dsimp only [ρ]; fun_prop
    have hρ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] ρ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hc.le) (Real.rpow_nonneg hr.1.le _))
          (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hr.1, hr.2])) _)
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hρ_m hρ_nn]
    have himg : (fun r : ℝ ↦ r ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext u; refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩,
        fun hu ↦ ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1,
          by simpa using Real.sqrt_lt_sqrt hu.1.le hu.2⟩, Real.sq_sqrt hu.1.le⟩⟩
    have hsub := integral_image_eq_integral_abs_deriv_smul (f := fun r : ℝ ↦ r ^ 2)
      (f' := fun r : ℝ ↦ 2 * r) measurableSet_Ioo
      (fun r _ ↦ ((hasDerivAt_pow 2 r).hasDerivWithinAt).congr_deriv (by ring))
      (fun r1 (h1 : r1 ∈ Set.Ioo (0 : ℝ) 1) r2 (h2 : r2 ∈ Set.Ioo (0 : ℝ) 1) h ↦
        (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id fun heq ↦ by exfalso; linarith [h1.1, h2.1])
      (fun u : ℝ ↦ c * (u ^ (b + (p : ℝ)) * (1 - u) ^ (a - b - 1)))
    rw [himg] at hsub
    have hcongr : ∫ r in Set.Ioo (0 : ℝ) 1, ρ r • r ^ (2 * p) =
        ∫ r in Set.Ioo (0 : ℝ) 1,
          |2 * r| • (c * ((r ^ 2) ^ (b + (p : ℝ)) * (1 - r ^ 2) ^ (a - b - 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      simp only [smul_eq_mul, abs_of_nonneg (by linarith [hr.1] : 0 ≤ 2 * r), ρ]
      have hpow : r * (r ^ 2) ^ (b + (p : ℝ)) = r ^ (2 * b + 1) * r ^ (2 * p) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le,
          show ((2 : ℕ) : ℝ) * (b + (p : ℝ)) = 2 * b + ((2 * p : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_add hr.1, Real.rpow_natCast,
          show r * (r ^ (2 * b) * r ^ (2 * p)) = (r ^ (2 * b) * r ^ (1 : ℝ)) * r ^ (2 * p) by
            rw [Real.rpow_one]; ring, ← Real.rpow_add hr.1]
      linear_combination (2 * c * (1 - r ^ 2) ^ (a - b - 1)) * hpow.symm
    rw [hcongr, ← hsub, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      Polynomial.intervalIntegral_rpow_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) p])
        (by linarith),
      ← div_eq_mul_inv, Polynomial.jacobiBetaConst_div_add_nat (by linarith) (by linarith) p]
    congr 2; ring
  · have hab : b = a := le_antisymm hba (not_lt.mp hlt)
    subst hab
    have hpos : (ascPochhammer ℝ p).eval (b + 1) ≠ 0 :=
      (eval_ascPochhammer_pos (by linarith : 0 < b + 1) p).ne'
    simp [div_self hpos]

private lemma integral_parabolicPolarMeasure1_cos_pow {b : ℝ} (hb : 0 ≤ b) (q : ℕ) :
    ∫ φ, (Real.cos φ) ^ q ∂(parabolicPolarMeasure1 b) =
      if Odd q then 0
      else (ascPochhammer ℝ (q / 2)).eval (1 / 2) / (ascPochhammer ℝ (q / 2)).eval (b + 1) := by
  have hc : 0 < GW b := Polynomial.gegenbauerWeightConst_pos (by linarith)
  set ρ : ℝ → ℝ := fun ψ ↦ GW b * (Real.sin ψ) ^ (2 * b)
  have hρ_m : AEMeasurable ρ (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    dsimp only [ρ]; fun_prop
  have hρ_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Real.pi)] ρ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun ψ hψ ↦
      mul_nonneg hc.le (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).le _)
  rw [parabolicPolarMeasure1_def, TauCeti.MeasureTheory.integral_withDensity_ofReal hρ_m hρ_nn]
  have hrew : (∫ φ in Set.Ioo (0 : ℝ) Real.pi, ρ φ • (Real.cos φ) ^ q) =
      GW b * ∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ by simp only [ρ, smul_eq_mul]; ring
  rw [hrew]; split_ifs with hodd
  · have hsym := intervalIntegral.integral_comp_sub_left
      (f := fun φ : ℝ ↦ (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q) (a := 0) (b := Real.pi) Real.pi
    simp only [sub_self, sub_zero, Real.sin_pi_sub, Real.cos_pi_sub, hodd.neg_pow,
      mul_neg, intervalIntegral.integral_neg] at hsym
    rw [show ∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q = 0 by linarith,
      mul_zero]
  · have heven : Even q := Nat.not_odd_iff_even.mp hodd
    set l := q / 2; have hq : q = 2 * l := by obtain ⟨m, hm⟩ := heven; omega
    have hcont : ContinuousOn (fun φ : ℝ ↦ (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q)
        (Set.Icc 0 Real.pi) :=
      (ContinuousOn.rpow_const Real.continuous_sin.continuousOn fun _ _ ↦ Or.inr (by linarith)).mul
        (Real.continuous_cos.pow q).continuousOn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))).intervalIntegrable_of_Icc
        (μ := volume) (by positivity))
      ((hcont.mono (Set.Icc_subset_Icc_left (show (0 : ℝ) ≤
        Real.pi / 2 by positivity))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith [Real.pi_pos]))
    have hhalf : ∫ φ in (Real.pi / 2)..Real.pi, (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q =
        ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q := by
      have hs := intervalIntegral.integral_comp_sub_left
        (f := fun φ : ℝ ↦ (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q)
        (a := Real.pi / 2) (b := Real.pi) Real.pi
      have hp2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      simp only [sub_self, hp2, Real.sin_pi_sub, Real.cos_pi_sub, heven.neg_pow] at hs; exact hs
    have hdbl : ∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q =
        ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), 2 * (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q := by
      rw [← hsplit, hhalf, ← two_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hdbl]
    have himg : (fun φ : ℝ ↦ (Real.cos φ) ^ 2) '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo 0 1 := by
      ext u; refine ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ ?_, fun hu ↦ ?_⟩
      · have hc' : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
        have hs' : 0 < Real.sin φ :=
          Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
        exact ⟨sq_pos_of_pos hc', by nlinarith [Real.sin_sq_add_cos_sq φ, sq_pos_of_pos hs']⟩
      · exact ⟨Real.arccos (Real.sqrt u),
          ⟨Real.arccos_pos.mpr (by simpa using Real.sqrt_lt_sqrt hu.1.le hu.2),
           Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr hu.1)⟩,
          by dsimp only; rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg u])
            (by simpa using Real.sqrt_le_sqrt hu.2.le), Real.sq_sqrt hu.1.le]⟩
    have hsub := integral_image_eq_integral_abs_deriv_smul (f := fun φ : ℝ ↦ (Real.cos φ) ^ 2)
      (f' := fun φ : ℝ ↦ -2 * Real.cos φ * Real.sin φ) measurableSet_Ioo
      (fun φ _ ↦ (((Real.hasDerivAt_cos φ).pow 2).hasDerivWithinAt).congr_deriv (by ring))
      (fun φ₁ (h₁ : φ₁ ∈ Set.Ioo 0 (Real.pi / 2)) φ₂ (h₂ : φ₂ ∈ Set.Ioo 0 (Real.pi / 2)) h ↦ by
        have hc1 : 0 < Real.cos φ₁ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [h₁.1, Real.pi_pos], h₁.2⟩
        have hc2 : 0 < Real.cos φ₂ :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩
        exact Real.injOn_cos ⟨h₁.1.le, by linarith [h₁.2, Real.pi_pos]⟩
          ⟨h₂.1.le, by linarith [h₂.2, Real.pi_pos]⟩
          ((sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id fun _ ↦ by exfalso; linarith))
      (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ) + (l : ℝ)) * (1 - u) ^ (b - 1 / 2))
    rw [himg] at hsub
    have hcongr : ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          2 * (Real.sin φ) ^ (2 * b) * (Real.cos φ) ^ q =
        ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2), |-2 * Real.cos φ * Real.sin φ| •
          (((Real.cos φ) ^ 2) ^ (-(1 / 2 : ℝ) +
            (l : ℝ)) * (1 - (Real.cos φ) ^ 2) ^ (b - 1 / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
      have hc' : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
      have hs' : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
      have hpc : Real.cos φ * ((Real.cos φ) ^ 2) ^ (-(1 / 2 : ℝ) + (l : ℝ)) = (Real.cos φ) ^ q := by
        rw [← Real.rpow_natCast (Real.cos φ) 2, ← Real.rpow_mul hc'.le,
          show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ) + (l : ℝ)) = (q : ℝ) - 1 by rw [hq]; push_cast; ring,
          show Real.cos φ * (Real.cos φ) ^ ((q : ℝ) - 1) =
            (Real.cos φ) ^ (1 : ℝ) * (Real.cos φ) ^ ((q : ℝ) - 1) by rw [Real.rpow_one],
          ← Real.rpow_add hc', add_sub_cancel, Real.rpow_natCast]
      have hps : Real.sin φ * ((Real.sin φ) ^ 2) ^ (b - 1 / 2) = (Real.sin φ) ^ (2 * b) := by
        rw [← Real.rpow_natCast (Real.sin φ) 2, ← Real.rpow_mul hs'.le,
          show ((2 : ℕ) : ℝ) * (b - 1 / 2) = 2 * b - 1 by push_cast; ring,
          show Real.sin φ * (Real.sin φ) ^ (2 * b - 1) =
            (Real.sin φ) ^ (1 : ℝ) * (Real.sin φ) ^ (2 * b - 1) by rw [Real.rpow_one],
          ← Real.rpow_add hs', add_sub_cancel]
      simp only [smul_eq_mul, abs_of_neg (by nlinarith : -2 * Real.cos φ * Real.sin φ < 0),
        show 1 - (Real.cos φ) ^ 2 = (Real.sin φ) ^ 2 by linarith [Real.sin_sq_add_cos_sq φ]]
      rw [← hpc, ← hps]; ring
    have hgw_eq : GW b = JB (-(1 / 2 : ℝ)) (b - 1 / 2) := by
      rw [GW, JB, Polynomial.gegenbauerWeightConst_def, Polynomial.jacobiBetaConst_def]
      congr 1 <;> congr 1 <;> ring_nf
    rw [hcongr, ← hsub, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      Polynomial.intervalIntegral_rpow_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) l])
        (by linarith),
      hgw_eq, ← div_eq_mul_inv,
        Polynomial.jacobiBetaConst_div_add_nat (by norm_num) (by linarith) l]
    congr 2 <;> ring

private lemma integral_parabolicRadial_polar1_RW
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (j q : ℕ) :
    ∫ r, ∫ φ, (r ^ 2) ^ j * (r * Real.cos φ) ^ q
      ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b) =
      if Odd q then 0
      else ((ascPochhammer ℝ (j + q / 2)).eval (b + 1) /
            (ascPochhammer ℝ (j + q / 2)).eval (a + 1)) *
           ((ascPochhammer ℝ (q / 2)).eval (1 / 2) /
            (ascPochhammer ℝ (q / 2)).eval (b + 1)) := by
  have hin (r : ℝ) : ∫ φ, (r ^ 2) ^ j * (r * Real.cos φ) ^ q ∂(parabolicPolarMeasure1 b) =
      r ^ (2 * j + q) * ∫ φ, (Real.cos φ) ^ q ∂(parabolicPolarMeasure1 b) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun φ ↦ by
      dsimp only; rw [mul_pow, ← pow_mul, pow_add]; ring)
  simp_rw [hin, integral_mul_const, integral_parabolicPolarMeasure1_cos_pow hb q]
  split_ifs with hodd
  · simp
  · obtain ⟨l, hl⟩ := Nat.not_odd_iff_even.mp hodd
    rw [show 2 * j + q = 2 * (j + q / 2) by omega,
      integral_parabolicRadialMeasure_pow_two_mul hb hba (j + q / 2)]

private abbrev PolyAB := MvPolynomial (Fin 2) ℝ

private def jacobiPolyMv (pA pB : PolyAB) (n : ℕ) : PolyAB[X] :=
  ∑ k ∈ range (n + 1),
    Polynomial.C (Polynomial.aeval (pA + C (n : ℝ)) (choosePoly ℝ k) *
      Polynomial.aeval (pB + C (n : ℝ)) (choosePoly ℝ (n - k))) *
    (Polynomial.C (C (2 : ℝ)⁻¹) * (Polynomial.X - 1)) ^ (n - k) *
    (Polynomial.C (C (2 : ℝ)⁻¹) * (Polynomial.X + 1)) ^ k

private lemma map_eval_jacobiPolyMv (pA pB : PolyAB) (n : ℕ) (a b : ℝ) :
    (jacobiPolyMv pA pB n).map (eval ![a, b]) =
      Polynomial.jacobiPoly ℝ (eval ![a, b] pA) (eval ![a, b] pB) n := by
  have hae (q : ℝ[X]) (v : PolyAB) :
      eval ![a, b] (Polynomial.aeval v q) = q.eval (eval ![a, b] v) := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | monomial k c => simp
  rw [jacobiPolyMv, Polynomial.jacobiPoly_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_sub,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, map_mul, eval_C, hae,
    map_add, eval_choosePoly]

private lemma mvPolynomial_fin2_eq_zero_of_eval_half_int {Q : PolyAB}
    (hQ : ∀ p r : ℕ, 4 ≤ p → p < r → eval ![((r : ℝ) / 2 - 1), ((p : ℝ) / 2 - 1)] Q = 0) :
    Q = 0 := by
  set e := finSuccEquiv ℝ 1
  suffices h : e Q = 0 by exact e.injective (by simpa using h)
  ext d; rw [Polynomial.coeff_zero]
  have hc_zero (p : ℕ) (hp : 4 ≤ p) : eval ![(p : ℝ) / 2 - 1] ((e Q).coeff d) = 0 := by
    set q : ℝ[X] := (e Q).map (eval ![(p : ℝ) / 2 - 1])
    have hq_zero : q = 0 := by
      by_contra hne
      have hinj : Function.Injective (fun n : ℕ ↦ ((p + 1 + n : ℕ) : ℝ) / 2 - 1) := by
        intro m n h
        have h1 : ((p + 1 + m : ℕ) : ℝ) = ((p + 1 + n : ℕ) : ℝ) := by linarith
        have h2 : p + 1 + m = p + 1 + n := Nat.cast_injective h1
        omega
      have hinf : Set.Infinite {x : ℝ | q.IsRoot x} :=
        (Set.infinite_range_of_injective hinj).mono <| by
          rintro _ ⟨n, rfl⟩
          change q.eval (((p + 1 + n : ℕ) : ℝ) / 2 - 1) = 0
          have hfin : (Fin.cons (((p + 1 + n : ℕ) : ℝ) / 2 - 1) ![(p : ℝ) / 2 - 1] : Fin 2 → ℝ) =
              ![((p + 1 + n : ℕ) : ℝ) / 2 - 1, (p : ℝ) / 2 - 1] := by ext i; fin_cases i <;> rfl
          have h2 : q.eval (((p + 1 + n : ℕ) : ℝ) / 2 - 1) =
              eval ![((p + 1 + n : ℕ) : ℝ) / 2 - 1, (p : ℝ) / 2 - 1] Q := by
            rw [← hfin, eval_eq_eval_mv_eval']
          rw [h2]; exact hQ p (p + 1 + n) hp (by omega)
      exact hinf (Polynomial.finite_setOfPred_isRoot hne)
    simpa [q] using congrArg (fun f : ℝ[X] ↦ f.coeff d) hq_zero
  have hf_eval (P : MvPolynomial (Fin 1) ℝ) (y : ℝ) :
      (aeval (fun _ : Fin 1 ↦ Polynomial.X) P).eval y = eval ![y] P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ i h => fin_cases i; simp [h]
  set f : ℝ[X] := aeval (fun _ : Fin 1 ↦ Polynomial.X) ((e Q).coeff d)
  have hf_zero : f = 0 := by
    by_contra hne
    have hinj : Function.Injective (fun n : ℕ ↦ ((4 + n : ℕ) : ℝ) / 2 - 1) := by
      intro m n h
      have h1 : ((4 + m : ℕ) : ℝ) = ((4 + n : ℕ) : ℝ) := by linarith
      have h2 : 4 + m = 4 + n := Nat.cast_injective h1
      omega
    have hinf : Set.Infinite {y : ℝ | f.IsRoot y} :=
      (Set.infinite_range_of_injective hinj).mono <| by
        rintro _ ⟨n, rfl⟩
        change f.eval (((4 + n : ℕ) : ℝ) / 2 - 1) = 0
        rw [hf_eval]; exact hc_zero (4 + n) (by omega)
    exact hinf (Polynomial.finite_setOfPred_isRoot hne)
  have hinv (P : MvPolynomial (Fin 1) ℝ) :
      Polynomial.aeval (X (0 : Fin 1)) (aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℝ[X])) P) = P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ i h => fin_cases i; simp [h]
  rw [← hinv ((e Q).coeff d),
    show aeval (fun _ : Fin 1 ↦ (Polynomial.X : ℝ[X])) ((e Q).coeff d) = f from rfl,
    hf_zero, map_zero]

private def Z_poly (s t₀ : ℝ) : MvPolynomial (Fin 2) PolyAB :=
  C (C (s ^ 2)) + C (C (t₀ ^ 2)) * X 0 + C (C (2 * s * t₀)) * X 1

private def U_poly (s t₀ : ℝ) : MvPolynomial (Fin 2) PolyAB :=
  C (C s) + C (C t₀) * X 1

private def integrandPoly (k m : ℕ) (s t₀ : ℝ) : MvPolynomial (Fin 2) PolyAB :=
  Polynomial.aeval (1 - C (C (2 : ℝ)) * Z_poly s t₀)
      (jacobiPolyMv (X 1 + C (k : ℝ)) (X 0) m) *
    ∑ j ∈ range (k / 2 + 1),
      C ((jacobiPolyMv (X 1 - C (1 / 2)) (X 1 - C (1 / 2)) k).coeff (k - 2 * j)) *
        U_poly s t₀ ^ (k - 2 * j) * Z_poly s t₀ ^ j

/-- Bivariate real polynomial in `(R, W)` representing the radial–polar integrand at
`R = r^2` and `W = r cos φ`. -/
def integrandPolyReal (a b : ℝ) (k m : ℕ) (s t₀ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  map (eval ![a, b]) (integrandPoly k m s t₀)

private lemma totalDegree_sum_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (n : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact le_trans (totalDegree_add _ _) (max_le (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))

private lemma totalDegree_integrandPoly_le (k m : ℕ) (s t₀ : ℝ) :
    (integrandPoly k m s t₀).totalDegree ≤ m + k := by
  have hZ : (Z_poly s t₀).totalDegree ≤ 1 := by
    rw [Z_poly]
    refine le_trans (totalDegree_add _ _)
      (max_le (le_trans (totalDegree_add _ _) (max_le ?_ ?_)) ?_)
    · rw [totalDegree_C]; exact Nat.zero_le _
    · exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X])
    · exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X])
  have hU : (U_poly s t₀).totalDegree ≤ 1 := by
    rw [U_poly]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · rw [totalDegree_C]; exact Nat.zero_le _
    · exact le_trans (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X])
  have hJm : (jacobiPolyMv (X 1 + C (k : ℝ)) (X 0) m).natDegree ≤ m := by
    rw [jacobiPolyMv]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    rw [mem_range] at hj
    have h1 : (Polynomial.C (C (2 : ℝ)⁻¹ : PolyAB) * (Polynomial.X - 1)).natDegree ≤ 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C]
    have h2 : (Polynomial.C (C (2 : ℝ)⁻¹ : PolyAB) * (Polynomial.X + 1)).natDegree ≤ 1 := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add, ← map_one Polynomial.C, Polynomial.natDegree_X_add_C]
    refine le_trans Polynomial.natDegree_mul_le ?_
    refine le_trans (add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le) ?_
    refine le_trans (add_le_add (add_le_add (show _ ≤ 0 by rw [Polynomial.natDegree_C])
      Polynomial.natDegree_pow_le) le_rfl) ?_
    have := Nat.mul_le_mul_left (m - j) h1; have := Nat.mul_le_mul_left j h2; omega
  have h1Z : (1 - C (C (2 : ℝ)) * Z_poly s t₀).totalDegree ≤ 1 :=
    le_trans (totalDegree_sub _ _) (max_le (by simp) (le_trans (totalDegree_mul _ _) (by simpa)))
  refine le_trans (totalDegree_mul _ _) (add_le_add ?_ ?_)
  · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hJm)]
    refine totalDegree_sum_le _ _ m fun i hi ↦ ?_
    rw [mem_range] at hi
    exact le_trans (totalDegree_smul_le _ _) (le_trans (totalDegree_pow _ _) (by nlinarith))
  · refine totalDegree_sum_le _ _ k fun j hj ↦ ?_
    rw [mem_range] at hj
    refine le_trans (totalDegree_mul _ _) ?_
    refine le_trans (add_le_add (totalDegree_mul _ _) (totalDegree_pow _ _)) ?_
    refine le_trans (add_le_add (add_le_add (show _ ≤
      0 by rw [totalDegree_C]) (totalDegree_pow _ _)) le_rfl) ?_
    have := Nat.mul_le_mul_left (k - 2 * j) hU; have := Nat.mul_le_mul_left j hZ; omega

/-- Explicit formula for evaluating `integrandPolyReal` at `(R, W)`. -/
theorem eval_integrandPolyReal (a b : ℝ) (k m : ℕ) (s t₀ R W : ℝ) :
    eval ![R, W] (integrandPolyReal a b k m s t₀) =
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval
        (1 - 2 * (s ^ 2 + t₀ ^ 2 * R + 2 * s * t₀ * W)) *
      ∑ j ∈ range (k / 2 + 1),
        (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).coeff (k - 2 * j) *
          (s + t₀ * W) ^ (k - 2 * j) * (s ^ 2 + t₀ ^ 2 * R + 2 * s * t₀ * W) ^ j := by
  have hZ : eval ![R, W] (map (eval ![a, b]) (Z_poly s t₀)) =
    s ^ 2 + t₀ ^ 2 * R + 2 * s * t₀ * W := by
    simp [Z_poly]
  have hU : eval ![R, W] (map (eval ![a, b]) (U_poly s t₀)) = s + t₀ * W := by simp [U_poly]
  have hma (p : PolyAB[X]) (f : MvPolynomial (Fin 2) PolyAB) :
      eval ![R, W] (map (eval ![a, b]) (Polynomial.aeval f p)) =
        (p.map (eval ![a, b])).eval (eval ![R, W] (map (eval ![a, b]) f)) := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | monomial n c => simp
  rw [integrandPolyReal, integrandPoly, map_mul, eval_mul]; congr 1
  · rw [hma, map_eval_jacobiPolyMv]; simp [hZ]
  · rw [map_sum, map_sum]; refine sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, map_C, eval_C, hU, hZ]
    rw [← Polynomial.coeff_map, map_eval_jacobiPolyMv]; simp

/-- Evaluating `integrandPolyReal` at `(u^2, u cos φ)` recovers the radial–polar integrand. -/
theorem eval_integrandPolyReal_polar (a b : ℝ) (k m : ℕ)
    {x₂ y₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) (r φ : ℝ) :
    eval ![r ^ 2, r * Real.cos φ]
        (integrandPolyReal a b k m (Real.sqrt (x₂ * y₂)) (Real.sqrt ((1 - x₂) * (1 - y₂)))) =
      (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval
        (1 - 2 * (x₂ * y₂ + r ^ 2 * (1 - x₂) * (1 - y₂) +
          2 * r * Real.sqrt (x₂ * y₂) * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)) *
      parabolicHarmonicPoly b k
        (Real.sqrt (x₂ * y₂) + r * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)
        (r * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.sin φ) := by
  set s := Real.sqrt (x₂ * y₂); set t₀ := Real.sqrt ((1 - x₂) * (1 - y₂))
  have hs2 : s ^ 2 = x₂ * y₂ := Real.sq_sqrt (mul_nonneg hx₂.1 hy₂.1)
  have ht2 : t₀ ^ 2 = (1 - x₂) * (1 - y₂) :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hx₂.2) (sub_nonneg.mpr hy₂.2))
  have hz : s ^ 2 + t₀ ^ 2 * r ^ 2 + 2 * s * t₀ * (r * Real.cos φ) =
      x₂ * y₂ + r ^ 2 * (1 - x₂) * (1 - y₂) + 2 * r * s * t₀ * Real.cos φ := by rw [hs2, ht2]; ring
  have huv : (s + r * t₀ * Real.cos φ) ^ 2 + (r * t₀ * Real.sin φ) ^ 2 =
      s ^ 2 + t₀ ^ 2 * r ^ 2 + 2 * s * t₀ * (r * Real.cos φ) := by
    linear_combination (r * t₀) ^ 2 * Real.cos_sq_add_sin_sq φ
  rw [eval_integrandPolyReal, parabolicHarmonicPoly_def, hz]; congr 1
  exact sum_congr rfl fun j _ ↦ by rw [huv, hz]; ring

/-- `parabolicRadialMeasure a b` is supported on `[0, 1]`. -/
theorem ae_parabolicRadialMeasure_mem_Icc (a b : ℝ) :
    ∀ᵐ r ∂(parabolicRadialMeasure a b), r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [parabolicRadialMeasure_def]; split_ifs
  · exact withDensity_absolutelyContinuous _ _
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩)
  · simp

/-- Integrating a bivariate polynomial evaluated at `(u^2, u cos φ)` against
`parabolicRadialMeasure a b ⊗ parabolicPolarMeasure1 b` expands linearly over its support. -/
theorem integral_parabolicRadial_polar1_eval_mvPoly
    {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (P : MvPolynomial (Fin 2) ℝ) :
    ∫ r, ∫ φ, eval ![r ^ 2, r * Real.cos φ] P
      ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b) =
      ∑ d ∈ P.support, P.coeff d *
        ∫ r, ∫ φ, (r ^ 2) ^ (d 0) * (r * Real.cos φ) ^ (d 1)
          ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b) := by
  have := isProbabilityMeasure_parabolicPolarMeasure1 (by linarith : -1 / 2 < b)
  have := isProbabilityMeasure_parabolicRadialMeasure (by linarith : -1 < b) hba
  have hcos (q : ℕ) : Integrable (fun φ : ℝ ↦ (Real.cos φ) ^ q) (parabolicPolarMeasure1 b) :=
    Integrable.of_bound (Real.continuous_cos.pow q).aestronglyMeasurable 1 (ae_of_all _ fun φ ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ))
  have hrpow (n : ℕ) : Integrable (fun r : ℝ ↦ r ^ n) (parabolicRadialMeasure a b) :=
    Integrable.of_bound (continuous_pow n).aestronglyMeasurable 1 <|
      (ae_parabolicRadialMeasure_mem_Icc a b).mono fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hr.1]; exact pow_le_one₀ hr.1 hr.2
  have hev (r φ : ℝ) : eval ![r ^ 2, r * Real.cos φ] P =
      ∑ d ∈ P.support, P.coeff d * ((r ^ 2) ^ (d 0) * (r * Real.cos φ) ^ (d 1)) := by
    rw [eval_eq']; exact sum_congr rfl fun d _ ↦ by rw [Fin.prod_univ_two]; rfl
  simp_rw [hev]
  have hin (r : ℝ) : ∫ φ, ∑ d ∈ P.support, P.coeff d * ((r ^ 2) ^ (d 0) * (r * Real.cos φ) ^ (d 1))
      ∂(parabolicPolarMeasure1 b) =
      ∑ d ∈ P.support, P.coeff d *
        ∫ φ, (r ^ 2) ^ (d 0) * (r * Real.cos φ) ^ (d 1) ∂(parabolicPolarMeasure1 b) := by
    rw [integral_finsetSum]
    · exact sum_congr rfl fun d _ ↦ integral_const_mul _ _
    · intro d _
      rw [show (fun φ ↦ P.coeff d * ((r ^ 2) ^ (d 0) * (r * Real.cos φ) ^ (d 1))) =
        fun φ ↦ (P.coeff d * (r ^ 2) ^ (d 0) * r ^ (d 1)) * (Real.cos φ) ^ (d 1) by
        ext φ; rw [mul_pow]; ring]
      exact (hcos (d 1)).const_mul _
  simp_rw [hin]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun d _ ↦ integral_const_mul _ _
  · intro d _
    rw [show (fun r : ℝ ↦ P.coeff d *
        ∫ φ, (r ^ 2) ^ (d 0) * (r * Real.cos φ) ^ (d 1) ∂(parabolicPolarMeasure1 b)) =
      fun r ↦ (P.coeff d * ∫ φ, (Real.cos φ) ^ (d 1) ∂(parabolicPolarMeasure1 b)) *
        r ^ (2 * d 0 + d 1) by
      ext r
      rw [show (fun φ : ℝ ↦ (r ^ 2) ^ (d 0) * (r * Real.cos φ) ^ (d 1)) =
        fun φ ↦ r ^ (2 * d 0 + d 1) * (Real.cos φ) ^ (d 1) by
        ext φ; rw [mul_pow, ← pow_mul, pow_add]; ring, integral_const_mul]; ring]
    exact (hrpow _).const_mul _

private def clearedMomentPoly (N j q : ℕ) : PolyAB :=
  if Odd q then 0
  else
    Polynomial.aeval (X 1 + 1) (ascPochhammer ℝ (j + q / 2)) *
    (∏ i ∈ Ico (j + q / 2) N, (X 0 + C ((i : ℝ) + 1))) *
    C ((ascPochhammer ℝ (q / 2)).eval (1 / 2)) *
    (∏ i ∈ Ico (q / 2) N, (X 1 + C ((i : ℝ) + 1)))

private lemma eval_clearedMomentPoly {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    {N j q : ℕ} (hjq : j + q ≤ N) :
    eval ![a, b] (clearedMomentPoly N j q) =
      (ascPochhammer ℝ N).eval (a + 1) * (ascPochhammer ℝ N).eval (b + 1) *
        ∫ r, ∫ φ, (r ^ 2) ^ j * (r * Real.cos φ) ^ q
          ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b) := by
  rw [clearedMomentPoly, integral_parabolicRadial_polar1_RW hb hba j q]; split_ifs with hodd
  · simp
  · have ha_ne : (ascPochhammer ℝ (j + q / 2)).eval (a + 1) ≠ 0 :=
      (eval_ascPochhammer_pos (by linarith) _).ne'
    have hb_ne : (ascPochhammer ℝ (q / 2)).eval (b + 1) ≠ 0 :=
      (eval_ascPochhammer_pos (by linarith) _).ne'
    have hae (n : ℕ) : eval ![a, b] (Polynomial.aeval (X 1 + 1) (ascPochhammer ℝ n)) =
        (ascPochhammer ℝ n).eval (b + 1) := by
      induction (ascPochhammer ℝ n) using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
      | monomial k c => simp
    simp only [map_mul, map_prod, map_add, eval_X, eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, hae]
    rw [show ∏ i ∈ Ico (j + q / 2) N, (a + ((i : ℝ) + 1)) =
          ∏ i ∈ Ico (j + q / 2) N, (a + 1 + (i : ℝ)) from prod_congr rfl fun _ _ ↦ by ring,
      show ∏ i ∈ Ico (q / 2) N, (b + ((i : ℝ) + 1)) =
          ∏ i ∈ Ico (q / 2) N, (b + 1 + (i : ℝ)) from prod_congr rfl fun _ _ ↦ by ring,
      ascPochhammer_eval_split (a + 1) (show j + q / 2 ≤ N by omega),
      ascPochhammer_eval_split (b + 1) (show q / 2 ≤ N by omega)]
    field_simp [ha_ne, hb_ne]

/-- The Jacobi normalization factor `P_m^{(b + k, a)}(-1)` is nonzero for `a ≥ 0`. -/
theorem eval_neg_one_jacobiPoly_ne_zero {a b : ℝ} (ha : 0 ≤ a) (k m : ℕ) :
    (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (-1) ≠ 0 := by
  rw [Polynomial.eval_neg_one_jacobiPoly]
  refine mul_ne_zero (pow_ne_zero m (by norm_num)) ?_
  rw [← eval_choosePoly, choosePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]
  refine mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) ?_
  rw [prod_ne_zero_iff]; intro i hi; rw [mem_range] at hi
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have : (i : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hi; linarith

/-- Polynomial identity principle reducing the radial–polar product formula for all
`0 ≤ b ≤ a` and `x₂, y₂ ∈ (0, 1)` to half-integer parameters `b = p / 2 - 1`,
`a = r / 2 - 1` with integers `4 ≤ p < r`. -/
theorem reduction_to_half_int (k m : ℕ)
    (hhalf : ∀ (p r : ℕ), 4 ≤ p → p < r →
      ∀ {x₂ y₂ : ℝ}, x₂ ∈ Set.Ioo (0 : ℝ) 1 → y₂ ∈ Set.Ioo (0 : ℝ) 1 →
        ∫ u, ∫ φ,
          (Polynomial.jacobiPoly ℝ (((p : ℝ) / 2 - 1) + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
            (1 - 2 * (x₂ * y₂ + u ^ 2 * (1 - x₂) * (1 - y₂) +
              2 * u * Real.sqrt (x₂ * y₂) * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)) *
          parabolicHarmonicPoly ((p : ℝ) / 2 - 1) k
            (Real.sqrt (x₂ * y₂) + u * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)
            (u * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.sin φ)
        ∂(parabolicPolarMeasure1 ((p : ℝ) / 2 - 1))
        ∂(parabolicRadialMeasure ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1)) =
          (x₂ * y₂) ^ ((k : ℝ) / 2) *
            (Polynomial.jacobiPoly ℝ (((p : ℝ) / 2 - 1) + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
              (1 - 2 * x₂) *
            (Polynomial.jacobiPoly ℝ (((p : ℝ) / 2 - 1) + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
              (1 - 2 * y₂) *
            ((Polynomial.jacobiPoly ℝ (((p : ℝ) / 2 - 1) - 1 / 2)
                (((p : ℝ) / 2 - 1) - 1 / 2) k).eval 1 /
              (Polynomial.jacobiPoly ℝ (((p : ℝ) / 2 - 1) + (k : ℝ)) ((r : ℝ) / 2 - 1) m).eval
                (-1))) :
    ∀ {a b : ℝ}, 0 ≤ b → b ≤ a →
      ∀ {x₂ y₂ : ℝ}, x₂ ∈ Set.Ioo (0 : ℝ) 1 → y₂ ∈ Set.Ioo (0 : ℝ) 1 →
        ∫ r, ∫ φ,
          (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval
            (1 - 2 * (x₂ * y₂ + r ^ 2 * (1 - x₂) * (1 - y₂) +
              2 * r * Real.sqrt (x₂ * y₂) * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)) *
          parabolicHarmonicPoly b k
            (Real.sqrt (x₂ * y₂) + r * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.cos φ)
            (r * Real.sqrt ((1 - x₂) * (1 - y₂)) * Real.sin φ)
        ∂(parabolicPolarMeasure1 b) ∂(parabolicRadialMeasure a b) =
          (x₂ * y₂) ^ ((k : ℝ) / 2) *
            (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * x₂) *
            (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (1 - 2 * y₂) *
            ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) k).eval 1 /
              (Polynomial.jacobiPoly ℝ (b + (k : ℝ)) a m).eval (-1)) := by
  intro a b hb hba x₂ y₂ hx₂ hy₂
  set s := Real.sqrt (x₂ * y₂); set t₀ := Real.sqrt ((1 - x₂) * (1 - y₂)); set N := m + k
  set Φ := integrandPoly k m s t₀
  set Dp : PolyAB := Polynomial.aeval (X 0 + 1) (ascPochhammer ℝ N) *
    Polynomial.aeval (X 1 + 1) (ascPochhammer ℝ N)
  set P_LHS : PolyAB := ∑ d ∈ Φ.support, Φ.coeff d * clearedMomentPoly N (d 0) (d 1)
  set Pm := jacobiPolyMv (X 1 + C (k : ℝ)) (X 0) m
  set Pk := jacobiPolyMv (X 1 - C (1 / 2)) (X 1 - C (1 / 2)) k
  set Pdiff : PolyAB := Pm.eval (-1) * P_LHS -
    Dp * C ((x₂ * y₂) ^ ((k : ℝ) / 2)) * Pm.eval (C (1 - 2 * x₂)) *
      Pm.eval (C (1 - 2 * y₂)) * Pk.eval 1
  have hev_ae (a' b' : ℝ) (v : PolyAB) (q : ℝ[X]) :
      eval ![a', b'] (Polynomial.aeval v q) = q.eval (eval ![a', b'] v) := by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | monomial j c => simp
  have hev_diff (a' b' : ℝ) (hb' : 0 ≤ b') (hba' : b' ≤ a') :
      eval ![a', b'] Pdiff =
        (ascPochhammer ℝ N).eval (a' + 1) * (ascPochhammer ℝ N).eval (b' + 1) *
        (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval (-1) *
        ((∫ r, ∫ φ, (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval
            (1 - 2 * (x₂ * y₂ + r ^ 2 * (1 - x₂) * (1 - y₂) + 2 * r * s * t₀ * Real.cos φ)) *
          parabolicHarmonicPoly b' k (s + r * t₀ * Real.cos φ) (r * t₀ * Real.sin φ)
        ∂(parabolicPolarMeasure1 b') ∂(parabolicRadialMeasure a' b')) -
          (x₂ * y₂) ^ ((k : ℝ) / 2) *
            (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval (1 - 2 * x₂) *
            (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval (1 - 2 * y₂) *
            ((Polynomial.jacobiPoly ℝ (b' - 1 / 2) (b' - 1 / 2) k).eval 1 /
              (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval (-1))) := by
    have hPm (z : ℝ) : eval ![a', b'] (Pm.eval (C z)) =
        (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval z := by
      rw [← Polynomial.eval_map_apply, map_eval_jacobiPolyMv]; simp
    have hPm1 : eval ![a', b'] (Pm.eval (-1)) =
        (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval (-1) := by
      simpa using hPm (-1)
    have hPk1 : eval ![a', b'] (Pk.eval 1) =
        (Polynomial.jacobiPoly ℝ (b' - 1 / 2) (b' - 1 / 2) k).eval 1 := by
      rw [show (1 : PolyAB) = C (1 : ℝ) by simp, ← Polynomial.eval_map_apply,
        map_eval_jacobiPolyMv]; simp
    have hLHS : eval ![a', b'] P_LHS =
        (ascPochhammer ℝ N).eval (a' + 1) * (ascPochhammer ℝ N).eval (b' + 1) *
        ∫ r, ∫ φ, (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval
            (1 - 2 * (x₂ * y₂ + r ^ 2 * (1 - x₂) * (1 - y₂) + 2 * r * s * t₀ * Real.cos φ)) *
          parabolicHarmonicPoly b' k (s + r * t₀ * Real.cos φ) (r * t₀ * Real.sin φ)
        ∂(parabolicPolarMeasure1 b') ∂(parabolicRadialMeasure a' b') := by
      have hcg : (∫ r, ∫ φ, (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval
            (1 - 2 * (x₂ * y₂ + r ^ 2 * (1 - x₂) * (1 - y₂) + 2 * r * s * t₀ * Real.cos φ)) *
          parabolicHarmonicPoly b' k (s + r * t₀ * Real.cos φ) (r * t₀ * Real.sin φ)
          ∂(parabolicPolarMeasure1 b') ∂(parabolicRadialMeasure a' b')) =
          ∫ r, ∫ φ, eval ![r ^ 2, r * Real.cos φ] (integrandPolyReal a' b' k m s t₀)
            ∂(parabolicPolarMeasure1 b') ∂(parabolicRadialMeasure a' b') :=
        integral_congr_ae (ae_of_all _ fun r ↦ integral_congr_ae (ae_of_all _ fun φ ↦
          (eval_integrandPolyReal_polar a' b' k m ⟨hx₂.1.le, hx₂.2.le⟩ ⟨hy₂.1.le,
            hy₂.2.le⟩ r φ).symm))
      rw [hcg, integral_parabolicRadial_polar1_eval_mvPoly hb' hba', mul_sum]
      have hsub : (integrandPolyReal a' b' k m s t₀).support ⊆ Φ.support := fun d hd ↦ by
        rw [mem_support_iff, integrandPolyReal, coeff_map] at hd
        rw [mem_support_iff]; intro h0; exact hd (by rw [h0, map_zero])
      rw [sum_subset hsub]
      · simp only [P_LHS, map_sum, map_mul]
        refine sum_congr rfl fun d hd ↦ ?_
        have hdg : d 0 + d 1 ≤ N := by
          have h1 := le_totalDegree hd
          have h2 : Φ.totalDegree ≤ m + k := totalDegree_integrandPoly_le k m s t₀
          have hsum : (d.sum fun _ e ↦ e) = d 0 + d 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          omega
        rw [eval_clearedMomentPoly hb' hba' hdg, integrandPolyReal, coeff_map]; ring
      · intro d _ hnot; rw [notMem_support_iff] at hnot; simp [hnot]
    have hne := eval_neg_one_jacobiPoly_ne_zero (a := a') (b := b') (by linarith) k m
    rw [show eval ![a', b'] Pdiff =
        eval ![a', b'] (Pm.eval (-1)) * eval ![a', b'] P_LHS -
        eval ![a', b'] Dp * eval ![a', b'] (C ((x₂ * y₂) ^ ((k : ℝ) / 2))) *
        eval ![a', b'] (Pm.eval (C (1 - 2 * x₂))) * eval ![a', b'] (Pm.eval (C (1 - 2 * y₂))) *
        eval ![a', b'] (Pk.eval 1) by simp only [Pdiff, map_sub, map_mul]]
    rw [hPm1, hLHS, hPm, hPm, hPk1]
    simp only [Dp, map_mul, hev_ae, map_add, eval_X, map_one, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    set I := ∫ r, ∫ φ, (Polynomial.jacobiPoly ℝ (b' + (k : ℝ)) a' m).eval
        (1 - 2 * (x₂ * y₂ + r ^ 2 * (1 - x₂) * (1 - y₂) + 2 * r * s * t₀ * Real.cos φ)) *
      parabolicHarmonicPoly b' k (s + r * t₀ * Real.cos φ) (r * t₀ * Real.sin φ)
      ∂(parabolicPolarMeasure1 b') ∂(parabolicRadialMeasure a' b')
    field_simp [hne]
  have hP0 : Pdiff = 0 := mvPolynomial_fin2_eq_zero_of_eval_half_int fun p r hp hpr ↦ by
    have hb' : (0 : ℝ) ≤ (p : ℝ) / 2 - 1 := by
      have : (4 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
    have hba' : (p : ℝ) / 2 - 1 ≤ (r : ℝ) / 2 - 1 := by
      have : (p : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hpr; linarith
    rw [hev_diff _ _ hb' hba', hhalf p r hp hpr hx₂ hy₂, sub_self, mul_zero]
  have h0 := congrArg (eval ![a, b]) hP0; rw [map_zero, hev_diff a b hb hba] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left <|
    mul_ne_zero (mul_ne_zero (eval_ascPochhammer_pos (by linarith) N).ne'
      (eval_ascPochhammer_pos (by linarith) N).ne')
      (eval_neg_one_jacobiPoly_ne_zero (by linarith) k m))


/-- Moment-matching identity equating the `S^{r - 1}` spherical average of
`(∑_{i < p} η_i^2)^j * η_0^q` with the radial–polar moment of `(u^2)^j * (u cos φ)^q`. -/
theorem sphereAvg_RW_moment {p r : ℕ} (hp : 4 ≤ p) (hpr : p < r) (j q : ℕ) :
    sphereAvg ((∑ i : Fin p, X (Fin.castLE hpr.le i) ^ 2) ^ j * X (⟨0, by omega⟩ : Fin r) ^ q) =
      ∫ u, ∫ φ, (u ^ 2) ^ j * (u * Real.cos φ) ^ q
        ∂(parabolicPolarMeasure1 ((p : ℝ) / 2 - 1))
        ∂(parabolicRadialMeasure ((r : ℝ) / 2 - 1) ((p : ℝ) / 2 - 1)) := by
  have hb : (0 : ℝ) ≤ (p : ℝ) / 2 - 1 := by
    have : (4 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
  have hba : (p : ℝ) / 2 - 1 ≤ (r : ℝ) / 2 - 1 := by
    have : (p : ℝ) < (r : ℝ) := Nat.cast_lt.mpr hpr; linarith
  rw [integral_parabolicRadial_polar1_RW hb hba j q,
    show (∑ i : Fin p, X (Fin.castLE hpr.le i) ^ 2) ^ j * X (⟨0, by omega⟩ : Fin r) ^ q =
      rename (Fin.castLE hpr.le) (normSq (Fin p) ℝ ^ j * X (⟨0, by omega⟩ : Fin p) ^ q) by
      simp [normSq_def, map_mul, map_pow, map_sum]]
  split_ifs with hodd
  · refine sphereAvg_eq_zero_of_odd (n := 2 * j + q)
      (by obtain ⟨k, hk⟩ := hodd; exact ⟨j + k, by omega⟩) ?_
    have h1 : (normSq (Fin p) ℝ ^ j).IsHomogeneous (2 * j) := by
      simpa [mul_comm] using IsHomogeneous.pow (isHomogeneous_normSq (Fin p) ℝ) j
    exact isHomogeneous_rename _
      (by simpa only [one_mul] using h1.mul ((isHomogeneous_X ℝ _).pow q))
  · have heven : Even q := Nat.not_odd_iff_even.mp hodd
    set l := q / 2
    have hq2 : q = 2 * l := by obtain ⟨m, hm⟩ := heven; omega
    have hhom : (normSq (Fin p) ℝ ^ j * X (⟨0, by omega⟩ : Fin p) ^ q).IsHomogeneous (2 * (j +
      l)) := by
      have h1 : (normSq (Fin p) ℝ ^ j).IsHomogeneous (2 * j) := by
        simpa [mul_comm] using IsHomogeneous.pow (isHomogeneous_normSq (Fin p) ℝ) j
      rw [show 2 * (j + l) = 2 * j + q by omega]
      simpa only [one_mul] using h1.mul ((isHomogeneous_X ℝ _).pow q)
    rw [sphereAvg_rename_embed (by omega : 1 ≤ p) hpr.le hhom, sphereAvg_normSq_pow_mul,
      X_pow_eq_monomial, sphereAvg_monomial (by omega : 1 ≤ p)]
    have hall : ∀ i : Fin p, Even ((Finsupp.single (⟨0, by omega⟩ : Fin p) q) i) := fun i ↦ by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simpa using heven
      · rw [Finsupp.single_eq_of_ne hi]; exact ⟨0, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    have hprod : ∏ i : Fin p, (ascPochhammer ℝ ((Finsupp.single (⟨0,
      by omega⟩ : Fin p) q) i / 2)).eval (1 / 2) =
        (ascPochhammer ℝ l).eval (1 / 2) := by
      rw [← mul_prod_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin p)),
        prod_eq_one fun i hi ↦ by
          rw [Finsupp.single_eq_of_ne (ne_of_mem_erase hi)]; simp,
        mul_one, Finsupp.single_eq_same]
    rw [show ∑ i : Fin p, (Finsupp.single (⟨0, by omega⟩ : Fin p) q) i = q by simp, hprod,
      show (p : ℝ) / 2 - 1 + 1 = (p : ℝ) / 2 by ring,
      show (r : ℝ) / 2 - 1 + 1 = (r : ℝ) / 2 by ring]


private lemma vec_sum_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v.ofLp i ^ 2 = ‖v‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq v).symm

private def splitU {p r : ℕ} (α : Fin (p + r) →₀ ℕ) : Fin p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin p ↦ α (Fin.castAdd r i))

private def splitV {p r : ℕ} (α : Fin (p + r) →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Fin r ↦ α (Fin.natAdd p j))

private lemma splitU_apply {p r : ℕ} (α : Fin (p + r) →₀ ℕ) (i : Fin p) :
    splitU α i = α (Fin.castAdd r i) := rfl

private lemma splitV_apply {p r : ℕ} (α : Fin (p + r) →₀ ℕ) (j : Fin r) :
    splitV α j = α (Fin.natAdd p j) := rfl

private lemma mapDomain_castAdd_natAdd_split {p r : ℕ} (α : Fin p →₀ ℕ) (β : Fin r →₀ ℕ) :
    splitU (Finsupp.mapDomain (Fin.castAdd r) α + Finsupp.mapDomain (Fin.natAdd p) β) = α ∧
    splitV (Finsupp.mapDomain (Fin.castAdd r) α + Finsupp.mapDomain (Fin.natAdd p) β) = β := by
  have hL (i : Fin p) : (Finsupp.mapDomain (Fin.castAdd r) α) (Fin.castAdd r i) = α i := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), sum_eq_single i]
    · simp
    · intro i' _ hi'; exact Finsupp.single_eq_of_ne fun h ↦ hi' (Fin.castAdd_injective _ _ h.symm)
    · intro h; exact absurd (mem_univ _) h
  have hR (j : Fin r) : (Finsupp.mapDomain (Fin.natAdd p) β) (Fin.natAdd p j) = β j := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), sum_eq_single j]
    · simp
    · intro j' _ hj'; exact Finsupp.single_eq_of_ne fun h ↦ hj' (Fin.natAdd_injective _ _ h.symm)
    · intro h; exact absurd (mem_univ _) h
  have hLR (i : Fin p) : (Finsupp.mapDomain (Fin.natAdd p) β) (Fin.castAdd r i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ ↦ by
      have := congrArg Fin.val hj; simp at this; omega
  have hRL (j : Fin r) : (Finsupp.mapDomain (Fin.castAdd r) α) (Fin.natAdd p j) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ ↦ by
      have := congrArg Fin.val hi; simp at this; omega
  exact ⟨by ext i; exact (congrArg₂ (· + ·) (hL i) (hLR i)).trans (add_zero _),
    by ext j; exact (congrArg₂ (· + ·) (hRL j) (hR j)).trans (zero_add _)⟩

private lemma monomial_eq_rename_mul_rename {p r : ℕ} (α : Fin (p + r) →₀ ℕ) :
    (monomial α (1 : ℝ)) =
      rename (Fin.castAdd r) (monomial (splitU α) 1) *
        rename (Fin.natAdd p) (monomial (splitV α) 1) := by
  rw [rename_monomial, rename_monomial, monomial_mul_monomial, mul_one]
  refine congrArg (fun d ↦ monomial d (1 : ℝ)) ?_
  have hs := mapDomain_castAdd_natAdd_split (splitU α) (splitV α)
  ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · exact (congrArg (fun f : Fin p →₀ ℕ ↦ f i) hs.1).symm
  · exact (congrArg (fun f : Fin r →₀ ℕ ↦ f j) hs.2).symm

/-- Spherical averaging operator in the last `r` coordinates of `ℝ^{p + r}`, replacing each
monomial `u^α v^β` by `sphereAvg (v^β) * u^α * ‖v‖^|β|`. -/
def avgV (p r : ℕ) (Q : MvPolynomial (Fin (p + r)) ℝ) : MvPolynomial (Fin (p + r)) ℝ :=
  ∑ α ∈ Q.support,
    C (Q.coeff α * sphereAvg (monomial (splitV α) 1)) *
      rename (Fin.castAdd r) (monomial (splitU α) 1) *
      vSq p r ^ ((∑ j : Fin r, α (Fin.natAdd p j)) / 2)

/-- `avgV` maps the zero polynomial to zero. -/
@[simp]
theorem avgV_zero (p r : ℕ) : avgV p r 0 = 0 := by
  simp [avgV]

private lemma avgV_eq_sum_of_subset {p r : ℕ} {Q : MvPolynomial (Fin (p + r)) ℝ}
    {s : Finset (Fin (p + r) →₀ ℕ)} (hs : Q.support ⊆ s) :
    avgV p r Q = ∑ α ∈ s, C (Q.coeff α * sphereAvg (monomial (splitV α) 1)) *
      rename (Fin.castAdd r) (monomial (splitU α) 1) *
      vSq p r ^ ((∑ j : Fin r, α (Fin.natAdd p j)) / 2) :=
  sum_subset hs fun α _ hnot ↦ by
    rw [notMem_support_iff.mp hnot, zero_mul, map_zero, zero_mul, zero_mul]

private lemma avgV_add (p r : ℕ) (P Q : MvPolynomial (Fin (p + r)) ℝ) :
    avgV p r (P + Q) = avgV p r P + avgV p r Q := by
  classical
  set s := P.support ∪ Q.support
  rw [avgV_eq_sum_of_subset (subset_trans support_add subset_rfl : (P + Q).support ⊆ s),
    avgV_eq_sum_of_subset subset_union_left, avgV_eq_sum_of_subset subset_union_right,
    ← sum_add_distrib]
  refine sum_congr rfl fun α _ ↦ ?_
  have hc : (P + Q).coeff α = P.coeff α + Q.coeff α := by simp
  rw [hc, add_mul, map_add]; ring

private lemma avgV_smul (p r : ℕ) (c : ℝ) (Q : MvPolynomial (Fin (p + r)) ℝ) :
    avgV p r (c • Q) = C c * avgV p r Q := by
  rw [avgV_eq_sum_of_subset (support_smul : (c • Q).support ⊆ Q.support), avgV, mul_sum]
  refine sum_congr rfl fun α _ ↦ by
    simp only [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, map_mul]; ring

private lemma avgV_sum {ι : Type*} (p r : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin (p + r)) ℝ) :
    avgV p r (∑ i ∈ s, f i) = ∑ i ∈ s, avgV p r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avgV]
  | insert a s ha ih => rw [sum_insert ha, avgV_add, ih, sum_insert ha]

private lemma avgV_monomial (p r : ℕ) (α : Fin (p + r) →₀ ℕ) (c : ℝ) :
    avgV p r (monomial α c) = C (c * sphereAvg (monomial (splitV α) 1)) *
      rename (Fin.castAdd r) (monomial (splitU α) 1) *
      vSq p r ^ ((∑ j : Fin r, α (Fin.natAdd p j)) / 2) := by
  rw [avgV_eq_sum_of_subset (support_monomial_subset : (monomial α c).support ⊆ {α}),
    sum_singleton, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma avgV_rename_mul_rename {p r n : ℕ} (P : MvPolynomial (Fin p) ℝ)
    {R : MvPolynomial (Fin r) ℝ} (hR : R.IsHomogeneous n) :
    avgV p r (rename (Fin.castAdd r) P * rename (Fin.natAdd p) R) =
      C (sphereAvg R) * rename (Fin.castAdd r) P * vSq p r ^ (n / 2) := by
  have hP_eq : P = ∑ α ∈ P.support, P.coeff α • monomial α (1 : ℝ) := by
    conv_lhs => rw [P.as_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
  have hR_eq : R = ∑ β ∈ R.support, R.coeff β • monomial β (1 : ℝ) := by
    conv_lhs => rw [R.as_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hP_eq, hR_eq]
  conv_rhs => rw [hP_eq, hR_eq]
  simp only [map_sum, map_smul, sum_mul, mul_sum, avgV_sum, sphereAvg_sum, sphereAvg_smul,
    smul_mul_assoc, mul_smul_comm, avgV_smul, rename_monomial, monomial_mul_monomial, mul_one,
    avgV_monomial]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [smul_eq_C_mul, mul_sum]
  refine sum_congr rfl fun β hβ ↦ ?_
  obtain ⟨hU, hV⟩ := mapDomain_castAdd_natAdd_split α β
  have hdeg : ∑ j : Fin r,
      (Finsupp.mapDomain (Fin.castAdd r) α + Finsupp.mapDomain (Fin.natAdd p) β)
        (Fin.natAdd p j) = n := by
    have h1 := hR (mem_support_iff.mp hβ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h1
    have h2 : ∀ j : Fin r, (Finsupp.mapDomain (Fin.castAdd r) α +
        Finsupp.mapDomain (Fin.natAdd p) β) (Fin.natAdd p j) = β j := fun j ↦
      congrArg (fun f : Fin r →₀ ℕ ↦ f j) hV
    simpa [h2] using h1
  rw [hU, hV, hdeg, one_mul, map_mul]; ring

/-- The spherical averaging operator `avgV` commutes with the Laplacian on `ℝ^{p + r}`. -/
theorem laplacian_avgV {p r : ℕ} (_hr : 1 ≤ r) (Q : MvPolynomial (Fin (p + r)) ℝ) :
    laplacian (avgV p r Q) = avgV p r (laplacian Q) := by
  have hQ : Q = ∑ α ∈ Q.support, Q.coeff α •
      (rename (Fin.castAdd r) (monomial (splitU α) 1) *
        rename (Fin.natAdd p) (monomial (splitV α) 1)) := by
    conv_lhs => rw [Q.as_sum]
    refine sum_congr rfl fun α _ ↦ by
      rw [← monomial_eq_rename_mul_rename, smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  conv_rhs => rw [hQ]
  simp only [map_sum, map_smul, avgV_sum, avgV_smul]
  refine sum_congr rfl fun α _ ↦ ?_
  set P := monomial (splitU α) (1 : ℝ); set R := monomial (splitV α) (1 : ℝ)
  set n := ∑ j : Fin r, α (Fin.natAdd p j)
  have hR_hom : R.IsHomogeneous n := isHomogeneous_monomial (1 : ℝ) (by
    change (splitV α).sum (fun _ e ↦ e) = n
    exact Finsupp.sum_fintype (splitV α) (fun _ e ↦ e) (fun _ ↦ rfl))
  rw [avgV_rename_mul_rename P hR_hom, laplacian_rename_mul_rename, avgV_add,
    avgV_rename_mul_rename (laplacian P) hR_hom, avgV_rename_mul_rename P hR_hom.laplacian,
    show C (Q.coeff α) * (C (sphereAvg R) * rename (Fin.castAdd r) P * vSq p r ^ (n / 2)) =
      (Q.coeff α * sphereAvg R) • (rename (Fin.castAdd r) P *
        rename (Fin.natAdd p) (normSq (Fin r) ℝ ^ (n / 2))) by
      simp only [vSq_def, map_pow, smul_eq_C_mul, map_mul]; ring,
    map_smul, laplacian_rename_mul_rename]
  have hlap1 : laplacian (1 : MvPolynomial (Fin r) ℝ) = 0 := by
    simpa only [map_one] using laplacian_C (σ := Fin r) (1 : ℝ)
  have hterm2 : (Q.coeff α * sphereAvg R) •
      (rename (Fin.castAdd r) P * rename (Fin.natAdd p) (laplacian (normSq (Fin r) ℝ ^ (n / 2)))) =
      C (Q.coeff α) * (C (sphereAvg (laplacian R)) * rename (Fin.castAdd r) P *
        vSq p r ^ ((n - 2) / 2)) := by
    by_cases hn2 : n < 2
    · rw [show n / 2 = 0 by omega, pow_zero, hlap1, map_zero, mul_zero, smul_zero,
        hR_hom.laplacian_eq_zero_of_le_one (by omega), sphereAvg_zero]
      simp
    · rcases Nat.even_or_odd n with hev | hodd
      · set q := n / 2 - 1
        have hq1 : n / 2 = q + 1 := by omega
        have hq2 : (n - 2) / 2 = q := by omega
        have hn_eq : n = 2 * (q + 1) := by obtain ⟨t, ht⟩ := hev; omega
        rw [hq1, hq2, sphereAvg_laplacian hR_hom]
        have h1 := laplacian_normSq_pow_mul (σ := Fin r) (R := ℝ) (h := 1) (l := 0)
          (isHomogeneous_one _ _) hlap1 q
        simp only [mul_one, Fintype.card_fin] at h1
        rw [h1, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_C_mul]
        simp only [smul_eq_C_mul, vSq_def, hn_eq, map_mul, rename_C, map_pow, map_add, map_sub,
          map_ofNat, map_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
          mul_zero, zero_add]; ring
      · rw [sphereAvg_eq_zero_of_odd hodd hR_hom,
          sphereAvg_eq_zero_of_odd (by obtain ⟨t, ht⟩ := hodd; exact ⟨t - 1, by omega⟩)
            hR_hom.laplacian]
        simp
  rw [smul_add, hterm2]
  simp only [vSq_def, map_pow, smul_eq_C_mul, map_mul]; ring

private lemma integral_uniformSphereMeasure_sphereEval {r : ℕ} (Q : MvPolynomial (Fin r) ℝ) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, sphereEval Q η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r)) =
      sphereAvg Q := by
  rw [sphereAvg_def, MeasureTheory.average_eq', TauCeti.Probability.uniformSphereMeasure_def]

/-- Evaluating `avgV p r Q` at `(u, v)` equals the uniform spherical average of
`η ↦ Q(u, ‖v‖ η)` over `S^{r - 1}`. -/
theorem eval_avgV {p r : ℕ} (_hr : 1 ≤ r) (Q : MvPolynomial (Fin (p + r)) ℝ)
    (u : Fin p → ℝ) (v : Fin r → ℝ) :
    eval (Fin.append u v) (avgV p r Q) =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
        eval (Fin.append u (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin r))‖ •
          (η : EuclideanSpace ℝ (Fin r)).ofLp)) Q
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r)) := by
  set s := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin r))‖
  have hs2 : s ^ 2 = ∑ j : Fin r, v j ^ 2 := (vec_sum_sq (WithLp.toLp 2 v)).symm
  have hQ : Q = ∑ α ∈ Q.support, Q.coeff α • monomial α (1 : ℝ) := by
    conv_lhs => rw [Q.as_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ, avgV_sum, map_sum]
  conv_rhs => rw [hQ]
  have hint_m (α : Fin (p + r) →₀ ℕ) :
      Integrable (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦
        eval (Fin.append u (s • (η : EuclideanSpace ℝ (Fin r)).ofLp)) (Q.coeff α • monomial α 1))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin r))) := by
    have hcont : Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦
        eval (Fin.append u (s • (η : EuclideanSpace ℝ (Fin r)).ofLp))
          (Q.coeff α • monomial α 1)) := by
      have heq : (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦
          eval (Fin.append u (s • (η : EuclideanSpace ℝ (Fin r)).ofLp))
            (Q.coeff α • monomial α 1)) =
          fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 ↦
            Q.coeff α * ∏ idx : Fin (p + r),
              (Fin.append u (s • (η : EuclideanSpace ℝ (Fin r)).ofLp) idx) ^ (α idx) := by
        ext η; rw [smul_eq_C_mul, map_mul, eval_C, eval_monomial, one_mul,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rw [heq]; fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [map_sum]; rw [integral_finsetSum _ fun α _ ↦ hint_m α]
  refine sum_congr rfl fun α _ ↦ ?_
  rw [avgV_smul, avgV_monomial, one_mul]
  have hhomV : (monomial (splitV α) (1 : ℝ)).IsHomogeneous (∑ j : Fin r, α (Fin.natAdd p j)) :=
    isHomogeneous_monomial (1 : ℝ) (by
      change (splitV α).sum (fun _ e ↦ e) = _
      exact Finsupp.sum_fintype (splitV α) (fun _ e ↦ e) (fun _ ↦ rfl))
  have hterm (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :
      eval (Fin.append u (s • (η : EuclideanSpace ℝ (Fin r)).ofLp)) (Q.coeff α • monomial α 1) =
        (Q.coeff α * eval u (monomial (splitU α) 1) * s ^ (∑ j : Fin r, α (Fin.natAdd p j))) *
          sphereEval (monomial (splitV α) 1) η := by
    rw [monomial_eq_rename_mul_rename, smul_eq_C_mul, map_mul, eval_C, map_mul, eval_rename,
      eval_rename,
      show Fin.append u (s • (η : EuclideanSpace ℝ (Fin r)).ofLp) ∘ Fin.castAdd r = u from
        funext fun i ↦ Fin.append_left _ _ i,
      show Fin.append u (s • (η : EuclideanSpace ℝ (Fin r)).ofLp) ∘ Fin.natAdd p =
        s • (η : EuclideanSpace ℝ (Fin r)).ofLp from funext fun j ↦ Fin.append_right _ _ j,
      hhomV.eval_smul, sphereEval_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
  simp_rw [hterm, integral_const_mul, integral_uniformSphereMeasure_sphereEval]
  have hV_ev : eval (Fin.append u v) (vSq p r) = s ^ 2 := by
    simp [vSq_def, eval_rename, eval_normSq, Function.comp_def, Fin.append_right, hs2]
  simp only [map_mul, map_pow, eval_C, eval_rename,
    show Fin.append u v ∘ Fin.castAdd r = u from funext fun i ↦ Fin.append_left _ _ i, hV_ev]
  rcases Nat.even_or_odd (∑ j : Fin r, α (Fin.natAdd p j)) with ⟨t, ht⟩ | hodd
  · rw [show (∑ j : Fin r, α (Fin.natAdd p j)) / 2 = t by omega, ← pow_mul,
      show 2 * t = ∑ j : Fin r, α (Fin.natAdd p j) by omega]; ring
  · rw [sphereAvg_eq_zero_of_odd hodd hhomV]; ring

/-- Homogeneous decomposition of `avgV p r Q` in powers of `vSq p r`. -/
theorem avgV_homog_decomp {p r k m : ℕ} (_hr : 1 ≤ r) {Q : MvPolynomial (Fin (p + r)) ℝ}
    (hQ : Q.IsHomogeneous (2 * m + k)) :
    ∃ F : ℕ → MvPolynomial (Fin p) ℝ,
      (∀ j ≤ m + k / 2, (F j).IsHomogeneous (2 * m + k - 2 * j)) ∧
      avgV p r Q = ∑ j ∈ range (m + k / 2 + 1), rename (Fin.castAdd r) (F j) * vSq p r ^ j := by
  classical
  let F : ℕ → MvPolynomial (Fin p) ℝ := fun j ↦
    ∑ α ∈ Q.support.filter (fun α ↦ ∑ l : Fin r, α (Fin.natAdd p l) = 2 * j),
      C (Q.coeff α * sphereAvg (monomial (splitV α) 1)) * monomial (splitU α) 1
  refine ⟨F, fun j hj ↦ ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
    rw [mem_filter] at hα
    have htot : ∑ i : Fin p, α (Fin.castAdd r i) + ∑ l : Fin r, α (Fin.natAdd p l) = 2 * m + k := by
      have h1 := hQ (mem_support_iff.mp hα.1)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_add] at h1
      simpa using h1
    have hU_hom : (monomial (splitU α) (1 : ℝ)).IsHomogeneous (2 * m + k - 2 * j) :=
      isHomogeneous_monomial (1 : ℝ) (by
        change (splitU α).sum (fun _ e ↦ e) = 2 * m + k - 2 * j
        rw [Finsupp.sum_fintype (splitU α) (fun _ e ↦ e) (fun _ ↦ rfl)]
        simp only [splitU_apply]; omega)
    simpa only [zero_add] using (isHomogeneous_C _ _).mul hU_hom
  · rw [avgV]
    have hfilt : (∑ α ∈ Q.support,
          C (Q.coeff α * sphereAvg (monomial (splitV α) 1)) *
            rename (Fin.castAdd r) (monomial (splitU α) 1) *
            vSq p r ^ ((∑ l : Fin r, α (Fin.natAdd p l)) / 2)) =
        ∑ α ∈ Q.support.filter (fun α ↦ Even (∑ l : Fin r, α (Fin.natAdd p l))),
          C (Q.coeff α * sphereAvg (monomial (splitV α) 1)) *
            rename (Fin.castAdd r) (monomial (splitU α) 1) *
            vSq p r ^ ((∑ l : Fin r, α (Fin.natAdd p l)) / 2) := by
      rw [sum_filter]; refine sum_congr rfl fun α _ ↦ ?_
      split_ifs with hev
      · rfl
      · have hhomV : (monomial (splitV α) (1 : ℝ)).IsHomogeneous
            (∑ l : Fin r, α (Fin.natAdd p l)) :=
          isHomogeneous_monomial (1 : ℝ) (by
            change (splitV α).sum (fun _ e ↦ e) = _
            exact Finsupp.sum_fintype (splitV α) (fun _ e ↦ e) (fun _ ↦ rfl))
        rw [sphereAvg_eq_zero_of_odd (Nat.not_even_iff_odd.mp hev) hhomV, mul_zero, map_zero,
          zero_mul, zero_mul]
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (t := range (m + k / 2 + 1))
      (g := fun α ↦ (∑ l : Fin r, α (Fin.natAdd p l)) / 2)]
    · refine sum_congr rfl fun j _ ↦ ?_
      simp only [F, map_sum, sum_mul, map_mul, rename_C]
      refine sum_congr ?_ fun α hα ↦ ?_
      · ext α; simp only [mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by obtain ⟨t, ht⟩ := h2; omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ⟨j, by omega⟩⟩, by omega⟩⟩
      · rw [mem_filter] at hα; rw [hα.2, Nat.mul_div_cancel_left _ two_pos]
    · intro α hα; rw [mem_filter] at hα; rw [mem_range]
      have htot := hQ (mem_support_iff.mp hα.1)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_add] at htot
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at htot; omega


end MomentsAndPolynomialReduction

end PaperLib.ParabolicBiangle
