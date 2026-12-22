module

public import PaperLib.NumberTheory.LFunctions.DirichletSecondMoment
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.Even

/-!
# Mellin Double-Pole Asymptotic and Character-Parity Orthogonality

This module evaluates the Mellin double-pole sum of `DirichletCharacter.secondMomentWeight` under
standard Lean axioms and establishes character-parity orthogonality and hyperbola/residue-class
bounds needed for the twisted second moment asymptotic in
`PaperLib.NumberTheory.LFunctions.DirichletTwistedAsymp`.

## Main declarations

* `DirichletCharacter.exists_tsum_secondMomentWeight_div_eq`: Mellin double-pole asymptotic
  `∑' d ≥ 1, secondMomentWeight even (A * d ^ 2) / d`
  `= (1 / 2) * (-log A + (deriv (secondMomentKernel even) 0 + 2 * γ)) + O(A ^ (1/4))`.
* `AnalyticNumberTheory.sum_Icc_inv_le`, `AnalyticNumberTheory.summable_prod_nat_rpow`,
  `AnalyticNumberTheory.sum_prod_rpow_Igt_le`: harmonic comparison and two-dimensional hyperbola
  tail bounds.
* `DirichletCharacter.sum_filter_even_mul_inv`, `DirichletCharacter.norm_offdiag_half_le`:
  fixed-parity character orthogonality and off-diagonal residue-class sum bound.

## References

* Peng Gao, *Lower bounds for negative moments of Dirichlet $L$-functions to a fixed modulus*,
  arXiv:2412.02080 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped ComplexConjugate Topology

namespace DirichletCharacter

/-! ### Section 1: Double-pole residue evaluation of `∑ secondMomentWeight(A d^2) / d` -/

private lemma integral_boundary_rect_inv_sq_eq_zero {z w : ℂ}
    (h0 : (0 : ℂ) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    (∫ x : ℝ in z.re..w.re, (((x : ℂ) + (z.im : ℂ) * I) ^ 2)⁻¹) -
      (∫ x : ℝ in z.re..w.re, (((x : ℂ) + (w.im : ℂ) * I) ^ 2)⁻¹) +
      I * (∫ y : ℝ in z.im..w.im, (((w.re : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) -
      I * (∫ y : ℝ in z.im..w.im, (((z.re : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) = 0 := by
  have hz_re : z.re < 0 := h0.1.1
  have hw_re : 0 < w.re := h0.1.2
  have hz_im : z.im < 0 := h0.2.1
  have hw_im : 0 < w.im := h0.2.2
  have hne_h : ∀ (y₀ : ℝ), y₀ = z.im ∨ y₀ = w.im → ∀ x ∈ Set.uIcc z.re w.re,
      (x : ℂ) + (y₀ : ℂ) * I ≠ 0 := fun y₀ hy x _ h ↦ by
    have him := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, zero_im] at him
    rcases hy with rfl | rfl <;> linarith
  have hne_v : ∀ (x₀ : ℝ), x₀ = z.re ∨ x₀ = w.re → ∀ y ∈ Set.uIcc z.im w.im,
      (x₀ : ℂ) + (y : ℂ) * I ≠ 0 := fun x₀ hx y _ h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re] at hre
    rcases hx with rfl | rfl <;> linarith
  have hh : ∀ (y₀ : ℝ) (hy : y₀ = z.im ∨ y₀ = w.im),
      (∫ x : ℝ in z.re..w.re, (((x : ℂ) + (y₀ : ℂ) * I) ^ 2)⁻¹) =
        -((w.re : ℂ) + (y₀ : ℂ) * I)⁻¹ - (-((z.re : ℂ) + (y₀ : ℂ) * I)⁻¹) := fun y₀ hy ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -((x : ℂ) + (y₀ : ℂ) * I)⁻¹) (fun x hx ↦ ?_) ?_
    · have hne := hne_h y₀ hy x hx
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * I) (1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₀ : ℂ) * I)
      convert (h1.inv hne).neg using 1; ring
    · have hc : ContinuousOn (fun x : ℝ ↦ ((x : ℂ) + (y₀ : ℂ) * I) ^ 2) (Set.uIcc z.re w.re) :=
        ((Complex.continuous_ofReal.add continuous_const).pow 2).continuousOn
      exact (hc.inv₀ fun x hx h0' ↦ hne_h y₀ hy x hx (sq_eq_zero_iff.mp h0')).intervalIntegrable
  have hv : ∀ (x₀ : ℝ) (hx : x₀ = z.re ∨ x₀ = w.re),
      I * (∫ y : ℝ in z.im..w.im, (((x₀ : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) =
        -((x₀ : ℂ) + (w.im : ℂ) * I)⁻¹ - (-((x₀ : ℂ) + (z.im : ℂ) * I)⁻¹) := fun x₀ hx ↦ by
    have hI : (∫ y : ℝ in z.im..w.im, (((x₀ : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) =
        I * ((x₀ : ℂ) + (w.im : ℂ) * I)⁻¹ - I * ((x₀ : ℂ) + (z.im : ℂ) * I)⁻¹ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ ↦ I * ((x₀ : ℂ) + (y : ℂ) * I)⁻¹) (fun y hy ↦ ?_) ?_
      · have hne := hne_v x₀ hx y hy
        have h1 : HasDerivAt (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * I) I y := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x₀ : ℂ)
        have hd := (h1.inv hne).const_mul I
        convert hd using 1
        rw [← mul_div_assoc, mul_neg, Complex.I_mul_I, neg_neg,
          one_div]
      · have hc : ContinuousOn (fun y : ℝ ↦ ((x₀ : ℂ) + (y : ℂ) * I) ^ 2) (Set.uIcc z.im w.im) :=
          ((continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const)).pow 2).continuousOn
        exact (hc.inv₀ fun y hy h0' ↦ hne_v x₀ hx y hy (sq_eq_zero_iff.mp h0')).intervalIntegrable
    rw [hI]
    linear_combination
      (((x₀ : ℂ) + (w.im : ℂ) * I)⁻¹ - ((x₀ : ℂ) + (z.im : ℂ) * I)⁻¹) * Complex.I_mul_I
  rw [hh z.im (Or.inl rfl), hh w.im (Or.inr rfl), hv w.re (Or.inr rfl), hv z.re (Or.inl rfl)]
  ring

private lemma integral_boundary_rect_div_sq {g : ℂ → ℂ} {z w : ℂ}
    (h0 : (0 : ℂ) ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hg : DifferentiableOn ℂ g (Complex.Rectangle z w)) :
    (∫ x : ℝ in z.re..w.re, g ((x : ℂ) + (z.im : ℂ) * I) / ((x : ℂ) + (z.im : ℂ) * I) ^ 2) -
      (∫ x : ℝ in z.re..w.re, g ((x : ℂ) + (w.im : ℂ) * I) / ((x : ℂ) + (w.im : ℂ) * I) ^ 2) +
      I * (∫ y : ℝ in z.im..w.im, g ((w.re : ℂ) + (y : ℂ) * I) / ((w.re : ℂ) + (y : ℂ) * I) ^ 2) -
      I * (∫ y : ℝ in z.im..w.im, g ((z.re : ℂ) + (y : ℂ) * I) / ((z.re : ℂ) + (y : ℂ) * I) ^ 2) =
      2 * (π : ℂ) * I * deriv g 0 := by
  have hz_re : z.re < 0 := h0.1.1
  have hw_re : 0 < w.re := h0.1.2
  have hz_im : z.im < 0 := h0.2.1
  have hw_im : 0 < w.im := h0.2.2
  have hre_le : z.re ≤ w.re := (hz_re.trans hw_re).le
  have him_le : z.im ≤ w.im := (hz_im.trans hw_im).le
  have hrect_open : Complex.Rectangle z w ∈ 𝓝 (0 : ℂ) := by
    have h0' := h0
    rw [← Complex.interior_rectangle hre_le him_le] at h0'
    exact mem_of_superset (isOpen_interior.mem_nhds h0') interior_subset
  let q₁ : ℂ → ℂ := dslope g 0
  have hq₁_diff : DifferentiableOn ℂ q₁ (Complex.Rectangle z w) :=
    (Complex.differentiableOn_dslope hrect_open).mpr hg
  have hq₁_0 : q₁ 0 = deriv g 0 := by simp [q₁, dslope_same]
  let q₂ : ℂ → ℂ := dslope q₁ 0
  have hq₂_diff : DifferentiableOn ℂ q₂ (Complex.Rectangle z w) :=
    (Complex.differentiableOn_dslope hrect_open).mpr hq₁_diff
  have hq₂_zero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn q₂ z w hq₂_diff
  have hdecomp : ∀ u : ℂ, u ≠ 0 →
      g u / u ^ 2 = g 0 * (u ^ 2)⁻¹ + deriv g 0 * (u - 0)⁻¹ + q₂ u := fun u hu ↦ by
    have h1 := sub_smul_dslope g 0 u
    have h2 := sub_smul_dslope q₁ 0 u
    simp only [sub_zero, smul_eq_mul] at h1 h2
    rw [hq₁_0] at h2
    have hgu : g u = g 0 + deriv g 0 * u + u ^ 2 * q₂ u := by
      linear_combination -h1 - u * h2
    rw [hgu, sub_zero]
    field_simp [hu]
  have hfr : (0 : ℂ) ∉ frontier (Complex.Rectangle z w) := by
    have h0' := h0
    rw [← Complex.interior_rectangle hre_le him_le] at h0'
    exact disjoint_left.1 disjoint_interior_frontier h0'
  have hmem_h : ∀ (y₀ : ℝ), y₀ = z.im ∨ y₀ = w.im → ∀ x ∈ Set.uIcc z.re w.re,
      (x : ℂ) + (y₀ : ℂ) * I ≠ 0 := fun y₀ hy x _ h ↦ by
    have him := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, zero_im] at him
    rcases hy with rfl | rfl <;> linarith
  have hmem_v : ∀ (x₀ : ℝ), x₀ = z.re ∨ x₀ = w.re → ∀ y ∈ Set.uIcc z.im w.im,
      (x₀ : ℂ) + (y : ℂ) * I ≠ 0 := fun x₀ hx y _ h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re] at hre
    rcases hx with rfl | rfl <;> linarith
  have hcont_inv2 : ContinuousOn (fun u : ℂ ↦ (u ^ 2)⁻¹) (frontier (Complex.Rectangle z w)) :=
    (continuousOn_id.pow 2).inv₀ fun u hu h0' ↦ by
      have hu0 : u = 0 := sq_eq_zero_iff.mp h0'
      subst hu0; exact hfr hu
  have hcont_inv1 : ContinuousOn (fun u : ℂ ↦ (u - 0)⁻¹) (frontier (Complex.Rectangle z w)) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0' ↦ by
      have hu0 : u = 0 := sub_eq_zero.mp h0'
      subst hu0; exact hfr hu
  have hcont_q₂ : ContinuousOn q₂ (frontier (Complex.Rectangle z w)) :=
    hq₂_diff.continuousOn.mono
      (frontier_subset_closure.trans (Complex.isClosed_rectangle z w).closure_eq.subset)
  have hmap_h : ∀ (y₀ : ℝ), y₀ = z.im ∨ y₀ = w.im →
      MapsTo (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * I) (Set.uIcc z.re w.re)
        (frontier (Complex.Rectangle z w)) := fun y₀ hy x hx ↦ by
    rw [Complex.frontier_rectangle]
    rcases hy with rfl | rfl
    · left; exact ⟨by simpa using hx, Or.inl (by simp)⟩
    · left; exact ⟨by simpa using hx, Or.inr (by simp)⟩
  have hmap_v : ∀ (x₀ : ℝ), x₀ = z.re ∨ x₀ = w.re →
      MapsTo (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * I) (Set.uIcc z.im w.im)
        (frontier (Complex.Rectangle z w)) := fun x₀ hx y hy ↦ by
    rw [Complex.frontier_rectangle]
    rcases hx with rfl | rfl
    · right; exact ⟨Or.inl (by simp), by simpa using hy⟩
    · right; exact ⟨Or.inr (by simp), by simpa using hy⟩
  have hsplit_seg : ∀ (a b : ℝ) (γ : ℝ → ℂ), Continuous γ →
      MapsTo γ (Set.uIcc a b) (frontier (Complex.Rectangle z w)) →
      (∀ t ∈ Set.uIcc a b, γ t ≠ 0) →
      (∫ t : ℝ in a..b, g (γ t) / (γ t) ^ 2) =
        g 0 * (∫ t : ℝ in a..b, (γ t ^ 2)⁻¹) +
        deriv g 0 * (∫ t : ℝ in a..b, (γ t - 0)⁻¹) +
        ∫ t : ℝ in a..b, q₂ (γ t) := fun a b γ hγ hmap hne ↦ by
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ g 0 * (γ t ^ 2)⁻¹) volume a b :=
      ((continuousOn_const.mul hcont_inv2).comp hγ.continuousOn hmap).intervalIntegrable
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ deriv g 0 * (γ t - 0)⁻¹) volume a b :=
      ((continuousOn_const.mul hcont_inv1).comp hγ.continuousOn hmap).intervalIntegrable
    have hiq : IntervalIntegrable (fun t : ℝ ↦ q₂ (γ t)) volume a b :=
      (hcont_q₂.comp hγ.continuousOn hmap).intervalIntegrable
    rw [intervalIntegral.integral_congr (fun t ht ↦ hdecomp _ (hne t ht)),
      intervalIntegral.integral_add (hi2.add hi1) hiq, intervalIntegral.integral_add hi2 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcont_h : ∀ y₀ : ℝ, Continuous (fun x : ℝ ↦ (x : ℂ) + (y₀ : ℂ) * I) := fun _ ↦
    Complex.continuous_ofReal.add continuous_const
  have hcont_v : ∀ x₀ : ℝ, Continuous (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * I) := fun _ ↦
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  rw [hsplit_seg z.re w.re _ (hcont_h z.im) (hmap_h z.im (Or.inl rfl)) (hmem_h z.im (Or.inl rfl)),
    hsplit_seg z.re w.re _ (hcont_h w.im) (hmap_h w.im (Or.inr rfl)) (hmem_h w.im (Or.inr rfl)),
    hsplit_seg z.im w.im _ (hcont_v w.re) (hmap_v w.re (Or.inr rfl)) (hmem_v w.re (Or.inr rfl)),
    hsplit_seg z.im w.im _ (hcont_v z.re) (hmap_v z.re (Or.inl rfl)) (hmem_v z.re (Or.inl rfl))]
  have hinv2 := integral_boundary_rect_inv_sq_eq_zero h0
  have hinv1 := ExplicitPrimeAbundancy.integral_boundary_rect_inv_sub h0
  simp only [smul_eq_mul] at hq₂_zero
  linear_combination g 0 * hinv2 + deriv g 0 * hinv1 + hq₂_zero

private lemma exists_rpow_mul_exp_neg_mul_sq_le {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      (1 + |v|) ^ M * Real.exp (-c * v ^ 2) ≤ C * Real.exp (-(c / 2) * v ^ 2) := by
  refine ⟨(2 : ℝ) ^ M * Real.exp (M ^ 2 / (2 * c)), by positivity, fun v ↦ ?_⟩
  have h1 : 1 + |v| ≤ 2 * Real.exp |v| := by
    have h := Real.add_one_le_exp |v|
    linarith [Real.exp_pos |v|]
  have h2 : (1 + |v|) ^ M ≤ (2 : ℝ) ^ M * Real.exp (M * |v|) := by
    calc (1 + |v|) ^ M ≤ (2 * Real.exp |v|) ^ M := Real.rpow_le_rpow (by positivity) h1 hM
      _ = (2 : ℝ) ^ M * (Real.exp |v|) ^ M := Real.mul_rpow (by norm_num) (Real.exp_pos _).le
      _ = (2 : ℝ) ^ M * Real.exp (M * |v|) := by rw [← Real.exp_mul, mul_comm |v| M]
  have hsq : M * |v| - c * v ^ 2 ≤ -(c / 2) * v ^ 2 + M ^ 2 / (2 * c) := by
    have h : 0 ≤ (c / 2) * (|v| - M / c) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    rw [sub_sq, sq_abs] at h
    have hc_ne : c ≠ 0 := hc.ne'
    have hid : (c / 2) * (v ^ 2 - 2 * |v| * (M / c) + (M / c) ^ 2) =
        (c / 2) * v ^ 2 - M * |v| + M ^ 2 / (2 * c) := by
      field_simp
    rw [hid] at h
    linarith
  calc (1 + |v|) ^ M * Real.exp (-c * v ^ 2)
      ≤ ((2 : ℝ) ^ M * Real.exp (M * |v|)) * Real.exp (-c * v ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ M * Real.exp (M * |v| - c * v ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (2 : ℝ) ^ M * Real.exp (-(c / 2) * v ^ 2 + M ^ 2 / (2 * c)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)
    _ = ((2 : ℝ) ^ M * Real.exp (M ^ 2 / (2 * c))) * Real.exp (-(c / 2) * v ^ 2) := by
        rw [Real.exp_add]; ring

/-- Mellin double-pole asymptotic for `∑' d ≥ 1, secondMomentWeight even (A * d ^ 2) / d` with
explicit secondary constant `deriv (secondMomentKernel even) 0 + 2 * γ`. -/
theorem exists_tsum_secondMomentWeight_div_eq (even : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ}, 0 < A → A ≤ 1 →
      ‖(∑' d : ℕ, if 1 ≤ d then secondMomentWeight even (A * (d : ℝ) ^ 2) / (d : ℂ) else 0) -
          ((1 / 2 : ℂ) * (-((Real.log A : ℝ) : ℂ) +
            (deriv (secondMomentKernel even) 0 + 2 * (Real.eulerMascheroniConstant : ℂ))))‖ ≤
        C * A ^ (1 / 4 : ℝ) := by
  obtain ⟨Ck, hCk, hK_bd⟩ := exists_norm_secondMomentKernel_le (B := 1) zero_le_one
  obtain ⟨Cζ₀, Bζ, hCζ₀, hBζ, hζ₀_bd⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 2) 3
  -- Extend the vertical zeta bound from `1 ≤ |s.im|` to all `v : ℝ` on `Re w ∈ {-1/4, 1}`.
  have hζ_compact : ∀ x₀ : ℝ, x₀ = -1 / 4 ∨ x₀ = 1 →
      ∃ M : ℝ, 0 < M ∧ ∀ v : ℝ, |2 * v| ≤ 1 →
        ‖riemannZeta (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I))‖ ≤ M := fun x₀ hx₀ ↦ by
    have hcont : Continuous (fun v : ℝ ↦ riemannZeta (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I))) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hne1 : 1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [add_re, one_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, I_im,
          mul_one, I_re, mul_zero, add_zero, sub_zero] at this
        rcases hx₀ with rfl | rfl <;> norm_num at this
      exact (ContinuousAt.comp
        (f := fun v : ℝ ↦ (1 : ℂ) + 2 * ((x₀ : ℂ) + (v : ℂ) * I))
        (g := riemannZeta) (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))
    refine ⟨max M 1, by positivity, fun v hv ↦ ?_⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hv
    have hv_mem : v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have h := abs_le.mp (by linarith : |v| ≤ 1 / 2)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact (hM v hv_mem).trans (le_max_left _ _)
  obtain ⟨M_l, hM_l, hζ_l⟩ := hζ_compact (-1 / 4) (Or.inl rfl)
  obtain ⟨M_r, hM_r, hζ_r⟩ := hζ_compact 1 (Or.inr rfl)
  set Cζ : ℝ := max Cζ₀ (max M_l M_r)
  have hCζ : 0 < Cζ := lt_of_lt_of_le hCζ₀ (le_max_left _ _)
  have hζ_bd : ∀ (x₀ : ℝ), x₀ = -1 / 4 ∨ x₀ = 1 → ∀ v : ℝ,
      ‖riemannZeta (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I))‖ ≤
        (Cζ * (4 : ℝ) ^ Bζ) * (1 + |v|) ^ Bζ := fun x₀ hx₀ v ↦ by
    have h4 : |((1 : ℂ) + 2 * ((x₀ : ℂ) + (v : ℂ) * I)).im| + 1 ≤ 4 * (1 + |v|) := by
      simp only [add_im, one_im, mul_im, re_ofNat, ofReal_im, im_ofNat, ofReal_re, I_im,
        mul_one, I_re, mul_zero, add_zero, zero_add, zero_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg v]
    rcases le_or_gt 1 |2 * v| with hv1 | hv1
    · have him : 1 ≤ |((1 : ℂ) + 2 * ((x₀ : ℂ) + (v : ℂ) * I)).im| := by
        simpa [Complex.add_im, Complex.mul_im] using hv1
      have hre_lo : 1 / 2 ≤ (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I)).re := by
        rcases hx₀ with rfl | rfl <;> simp <;> norm_num
      have hre_hi : (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I)).re ≤ 3 := by
        rcases hx₀ with rfl | rfl <;> simp <;> norm_num
      have h0 := hζ₀_bd (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I)) hre_lo hre_hi him
      have h1 : 1 + |((1 : ℂ) + 2 * ((x₀ : ℂ) + (v : ℂ) * I)).im| ≤ 4 * (1 + |v|) := by linarith
      have hp := Real.rpow_le_rpow (by positivity) h1 hBζ
      rw [Real.mul_rpow (by positivity) (by positivity)] at hp
      calc ‖riemannZeta (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I))‖
          ≤ Cζ₀ * (1 + |((1 : ℂ) + 2 * ((x₀ : ℂ) + (v : ℂ) * I)).im|) ^ Bζ := h0
        _ ≤ Cζ * ((4 : ℝ) ^ Bζ * (1 + |v|) ^ Bζ) :=
            mul_le_mul (le_max_left _ _) hp (by positivity) (by positivity)
        _ = (Cζ * (4 : ℝ) ^ Bζ) * (1 + |v|) ^ Bζ := by ring
    · have hM : ‖riemannZeta (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I))‖ ≤ max M_l M_r := by
        rcases hx₀ with rfl | rfl
        · exact (hζ_l v hv1.le).trans (le_max_left _ _)
        · exact (hζ_r v hv1.le).trans (le_max_right _ _)
      have h1 : 1 ≤ (4 : ℝ) ^ Bζ := Real.one_le_rpow (by norm_num) hBζ
      have h2 : 1 ≤ (1 + |v|) ^ Bζ := Real.one_le_rpow (by linarith [abs_nonneg v]) hBζ
      calc ‖riemannZeta (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I))‖
          ≤ max M_l M_r := hM
        _ ≤ Cζ := le_max_right _ _
        _ = Cζ * 1 * 1 := by ring
        _ ≤ Cζ * (4 : ℝ) ^ Bζ * (1 + |v|) ^ Bζ :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hCζ.le) h2 (by positivity) (by positivity)
        _ = (Cζ * (4 : ℝ) ^ Bζ) * (1 + |v|) ^ Bζ := by ring
  obtain ⟨Ce, hCe, he_bd⟩ :=
    exists_rpow_mul_exp_neg_mul_sq_le (c := 1 / 2) (by norm_num) hBζ
  set I_left : ℝ := 4 * Ck * (Cζ * (4 : ℝ) ^ Bζ) * Ce *
    ∫ v : ℝ, Real.exp (-(1 / 4 : ℝ) * v ^ 2)
  have hI_left_pos : 0 ≤ I_left := by
    refine mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  refine ⟨(2 * π)⁻¹ * I_left + 1, by positivity, fun {A} hA_pos hA_le ↦ ?_⟩
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
  let g : ℂ → ℂ := fun w ↦
    secondMomentKernel even w * (A : ℂ) ^ (-w) * riemannZeta₁ (1 + 2 * w)
  let F : ℂ → ℂ := fun w ↦
    secondMomentKernel even w * (A : ℂ) ^ (-w) * riemannZeta (1 + 2 * w) / w
  have hg_diff : ∀ V : ℝ, DifferentiableOn ℂ g (Complex.Rectangle ((-1 / 4 : ℂ) + (-V : ℂ) * I)
      ((1 : ℂ) + (V : ℂ) * I)) := fun V u hu ↦ by
    have hre : -1 / 4 ≤ u.re ∧ u.re ≤ 1 := by
      have hu1 := hu.1
      rw [Set.mem_preimage, show ((-1 / 4 : ℂ) + (-V : ℂ) * I).re = -1 / 4 by simp,
        show ((1 : ℂ) + (V : ℂ) * I).re = 1 by simp, Set.uIcc_of_le (by norm_num)] at hu1
      exact hu1
    have hK : DifferentiableWithinAt ℂ (secondMomentKernel even)
        (Complex.Rectangle ((-1 / 4 : ℂ) + (-V : ℂ) * I) ((1 : ℂ) + (V : ℂ) * I)) u :=
      (differentiableOn_secondMomentKernel even u (by change -1 / 2 < u.re; linarith)).mono
        fun q hq ↦ by
          have hq1 := hq.1
          rw [Set.mem_preimage, show ((-1 / 4 : ℂ) + (-V : ℂ) * I).re = -1 / 4 by simp,
            show ((1 : ℂ) + (V : ℂ) * I).re = 1 by simp, Set.uIcc_of_le (by norm_num)] at hq1
          change -1 / 2 < q.re; linarith [hq1.1]
    have hP : DifferentiableAt ℂ (fun q : ℂ ↦ (A : ℂ) ^ (-q)) u :=
      differentiableAt_id.neg.const_cpow (Or.inl hA_ne)
    have hZ : DifferentiableAt ℂ (fun q : ℂ ↦ riemannZeta₁ (1 + 2 * q)) u :=
      differentiable_riemannZeta₁.differentiableAt.comp u
        ((differentiableAt_const (1 : ℂ)).add
          ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id))
    exact ((hK.mul hP.differentiableWithinAt).mul hZ.differentiableWithinAt)
  have hderiv_g : deriv g 0 =
      -((Real.log A : ℝ) : ℂ) +
        (deriv (secondMomentKernel even) 0 + 2 * (Real.eulerMascheroniConstant : ℂ)) := by
    have hK0 : DifferentiableAt ℂ (secondMomentKernel even) 0 :=
      (differentiableOn_secondMomentKernel even).differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp; norm_num))
    have hP0 : HasDerivAt (fun q : ℂ ↦ (A : ℂ) ^ (-q)) (-((Real.log A : ℝ) : ℂ)) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℂ)).neg).const_cpow (Or.inl hA_ne)
      simpa [Complex.ofReal_log hA_pos.le] using h1
    have hZ0 : HasDerivAt (fun q : ℂ ↦ riemannZeta₁ (1 + 2 * q))
        (2 * (Real.eulerMascheroniConstant : ℂ)) 0 := by
      have hz1 : HasDerivAt riemannZeta₁ (deriv riemannZeta₁ 1) 1 :=
        differentiable_riemannZeta₁.differentiableAt.hasDerivAt
      rw [deriv_riemannZeta₁_one] at hz1
      have hc : HasDerivAt (fun q : ℂ ↦ (1 : ℂ) + 2 * q) 2 0 := by
        have h := ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)).const_add (1 : ℂ)
        rwa [mul_one] at h
      have hz1' : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) (1 + 2 * 0) := by
        simpa using hz1
      exact (HasDerivAt.comp (h := fun q : ℂ ↦ (1 : ℂ) + 2 * q) (h₂ := riemannZeta₁)
        0 hz1' hc).congr_deriv (mul_comm _ _)
    have hKP : HasDerivAt (fun q : ℂ ↦ secondMomentKernel even q * (A : ℂ) ^ (-q))
        (deriv (secondMomentKernel even) 0 * 1 + 1 * (-((Real.log A : ℝ) : ℂ))) 0 := by
      convert hK0.hasDerivAt.mul hP0 using 1
      simp
    have hKPZ : HasDerivAt g
        ((deriv (secondMomentKernel even) 0 * 1 + 1 * (-((Real.log A : ℝ) : ℂ))) * 1 +
          (1 * 1) * (2 * (Real.eulerMascheroniConstant : ℂ))) 0 := by
      convert hKP.mul hZ0 using 1
      simp [riemannZeta₁_one]
    rw [hKPZ.deriv]
    ring
  have hF_eq : ∀ w : ℂ, w ≠ 0 → F w = (1 / 2 : ℂ) * (g w / w ^ 2) := fun w hw ↦ by
    have h12 : 1 + 2 * w ≠ 1 := by simp [hw]
    dsimp [F, g]
    rw [riemannZeta_eq_inv_sub_mul h12, show (1 + 2 * w) - 1 = 2 * w by ring]
    field_simp [hw]
  have hrect : ∀ V : ℝ, 0 < V →
      (∫ x : ℝ in (-1 / 4 : ℝ)..1, F ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in (-1 / 4 : ℝ)..1, F ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, F ((1 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, F ((-1 / 4 : ℂ) + (v : ℂ) * I)) =
        2 * (π : ℂ) * I * ((1 / 2 : ℂ) * (-((Real.log A : ℝ) : ℂ) +
          (deriv (secondMomentKernel even) 0 + 2 * (Real.eulerMascheroniConstant : ℂ)))) :=
    fun V hV ↦ by
      have h0 : (0 : ℂ) ∈ Ioo ((-1 / 4 : ℂ) + (-V : ℂ) * I).re ((1 : ℂ) + (V : ℂ) * I).re ×ℂ
          Ioo ((-1 / 4 : ℂ) + (-V : ℂ) * I).im ((1 : ℂ) + (V : ℂ) * I).im :=
        ⟨⟨by simp; norm_num, by simp⟩, ⟨by simp [hV], by simp [hV]⟩⟩
      have hsq := integral_boundary_rect_div_sq h0 (hg_diff V)
      have hc_h : ∀ (y₀ : ℝ), y₀ = -V ∨ y₀ = V →
          (∫ x : ℝ in (-1 / 4 : ℝ)..1, F ((x : ℂ) + (y₀ : ℂ) * I)) =
            (1 / 2 : ℂ) * ∫ x : ℝ in (-1 / 4 : ℝ)..1,
              g ((x : ℂ) + (y₀ : ℂ) * I) / ((x : ℂ) + (y₀ : ℂ) * I) ^ 2 := fun y₀ hy ↦ by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hne : (x : ℂ) + (y₀ : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add, zero_im] at this
          rcases hy with rfl | rfl <;> linarith
        exact hF_eq _ hne
      have hc_v : ∀ (x₀ : ℝ), x₀ = -1 / 4 ∨ x₀ = 1 →
          (∫ v : ℝ in (-V)..V, F ((x₀ : ℂ) + (v : ℂ) * I)) =
            (1 / 2 : ℂ) * ∫ v : ℝ in (-V)..V,
              g ((x₀ : ℂ) + (v : ℂ) * I) / ((x₀ : ℂ) + (v : ℂ) * I) ^ 2 := fun x₀ hx ↦ by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        have hne : (x₀ : ℂ) + (v : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, zero_re] at this
          rcases hx with rfl | rfl <;> norm_num at this
        exact hF_eq _ hne
      have hc_v_neg := hc_v (-1 / 4) (Or.inl rfl)
      have hc_v_pos := hc_v 1 (Or.inr rfl)
      have hc_h_neg := hc_h (-V) (Or.inl rfl)
      have hc_h_pos := hc_h V (Or.inr rfl)
      simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] at hc_v_neg hc_v_pos hc_h_neg
      rw [hc_h_neg, hc_h_pos, hc_v_pos, hc_v_neg]
      simp only [show ((-1 / 4 : ℂ) + (-V : ℂ) * I).re = -1 / 4 by simp,
        show ((1 : ℂ) + (V : ℂ) * I).re = 1 by simp,
        show ((-1 / 4 : ℂ) + (-V : ℂ) * I).im = -V by simp,
        show ((1 : ℂ) + (V : ℂ) * I).im = V by simp, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hsq
      have hcomb : ((1 / 2 : ℂ) * (∫ x : ℝ in (-1 / 4 : ℝ)..1,
              g ((x : ℂ) + (-V : ℂ) * I) / ((x : ℂ) + (-V : ℂ) * I) ^ 2) -
            (1 / 2 : ℂ) * (∫ x : ℝ in (-1 / 4 : ℝ)..1,
              g ((x : ℂ) + (V : ℂ) * I) / ((x : ℂ) + (V : ℂ) * I) ^ 2) +
            I * ((1 / 2 : ℂ) * ∫ v : ℝ in (-V)..V,
              g ((1 : ℂ) + (v : ℂ) * I) / ((1 : ℂ) + (v : ℂ) * I) ^ 2) -
            I * ((1 / 2 : ℂ) * ∫ v : ℝ in (-V)..V,
              g ((-1 / 4 : ℂ) + (v : ℂ) * I) / ((-1 / 4 : ℂ) + (v : ℂ) * I) ^ 2)) =
          (1 / 2 : ℂ) * (2 * (π : ℂ) * I * deriv g 0) := by
        linear_combination (1 / 2 : ℂ) * hsq
      rw [hcomb, hderiv_g]
      ring
  have hline_bd : ∀ (x₀ : ℝ), x₀ = -1 / 4 ∨ x₀ = 1 → ∀ (v : ℝ),
      ‖F ((x₀ : ℂ) + (v : ℂ) * I)‖ ≤
        ((|x₀|⁻¹ * Ck * A ^ (-x₀) * (Cζ * (4 : ℝ) ^ Bζ) * Ce) *
          Real.exp (-(1 / 4 : ℝ) * v ^ 2)) := fun x₀ hx₀ v ↦ by
    have hx_lo : -1 / 4 ≤ x₀ := by rcases hx₀ with rfl | rfl <;> norm_num
    have hx_hi : x₀ ≤ 1 := by rcases hx₀ with rfl | rfl <;> norm_num
    have hx_ne : x₀ ≠ 0 := by rcases hx₀ with rfl | rfl <;> norm_num
    have hK := hK_bd even ((x₀ : ℂ) + (v : ℂ) * I) (by simp; linarith) (by simp; linarith)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hK
    have hpow : ‖(A : ℂ) ^ (-((x₀ : ℂ) + (v : ℂ) * I))‖ = A ^ (-x₀) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hA_pos]; congr 1; simp
    have hζ' := hζ_bd x₀ hx₀ v
    have hden : |x₀| ≤ ‖(x₀ : ℂ) + (v : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((x₀ : ℂ) + (v : ℂ) * I); simpa using this
    dsimp only [F]
    rw [norm_div, norm_mul, norm_mul, hpow]
    have he' := he_bd v
    rw [show -(1 / 2 : ℝ) * v ^ 2 = -(v ^ 2) / 2 by ring,
      show -(1 / 2 / 2 : ℝ) * v ^ 2 = -(1 / 4 : ℝ) * v ^ 2 by ring] at he'
    have h1 : ‖secondMomentKernel even ((x₀ : ℂ) + (v : ℂ) * I)‖ * A ^ (-x₀) *
          ‖riemannZeta (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I))‖ / ‖(x₀ : ℂ) + (v : ℂ) * I‖ ≤
        (Ck * Real.exp (-(v ^ 2) / 2)) * A ^ (-x₀) *
          ((Cζ * (4 : ℝ) ^ Bζ) * (1 + |v|) ^ Bζ) / |x₀| :=
      div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity)) hζ'
          (norm_nonneg _) (by positivity))
        (abs_pos.mpr hx_ne) hden
    refine h1.trans ?_
    calc (Ck * Real.exp (-(v ^ 2) / 2)) * A ^ (-x₀) *
            ((Cζ * (4 : ℝ) ^ Bζ) * (1 + |v|) ^ Bζ) / |x₀|
        = |x₀|⁻¹ * Ck * A ^ (-x₀) * (Cζ * (4 : ℝ) ^ Bζ) *
            ((1 + |v|) ^ Bζ * Real.exp (-(v ^ 2) / 2)) := by ring
      _ ≤ |x₀|⁻¹ * Ck * A ^ (-x₀) * (Cζ * (4 : ℝ) ^ Bζ) *
            (Ce * Real.exp (-(1 / 4 : ℝ) * v ^ 2)) := by gcongr
      _ = _ := by ring
  have hline_int : ∀ (x₀ : ℝ), x₀ = -1 / 4 ∨ x₀ = 1 →
      Integrable (fun v : ℝ ↦ F ((x₀ : ℂ) + (v : ℂ) * I)) volume := fun x₀ hx₀ ↦ by
    have hx_ne : x₀ ≠ 0 := by rcases hx₀ with rfl | rfl <;> norm_num
    have hmap : Continuous (fun v : ℝ ↦ (x₀ : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hne : ∀ v : ℝ, (x₀ : ℂ) + (v : ℂ) * I ≠ 0 := fun v h ↦ by
      have := congrArg Complex.re h
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, zero_re] at this
      exact hx_ne this
    have hK_cont : Continuous (fun v : ℝ ↦ secondMomentKernel even ((x₀ : ℂ) + (v : ℂ) * I)) :=
      continuousOn_univ.mp ((differentiableOn_secondMomentKernel even).continuousOn.comp
        hmap.continuousOn fun v _ ↦ by
          change -1 / 2 < ((x₀ : ℂ) + (v : ℂ) * I).re
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]
          rcases hx₀ with rfl | rfl <;> norm_num)
    have hP_cont : Continuous (fun v : ℝ ↦ (A : ℂ) ^ (-((x₀ : ℂ) + (v : ℂ) * I))) :=
      Continuous.const_cpow hmap.neg (Or.inl hA_ne)
    have hZ_cont : Continuous (fun v : ℝ ↦ riemannZeta (1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I))) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hne1 : 1 + 2 * ((x₀ : ℂ) + (v : ℂ) * I) ≠ 1 := fun h ↦
        hne v (by linear_combination (1 / 2 : ℂ) * h)
      exact (ContinuousAt.comp
        (f := fun v : ℝ ↦ (1 : ℂ) + 2 * ((x₀ : ℂ) + (v : ℂ) * I))
        (g := riemannZeta) (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop))
    have hcont : Continuous (fun v : ℝ ↦ F ((x₀ : ℂ) + (v : ℂ) * I)) :=
      ((hK_cont.mul hP_cont).mul hZ_cont).div hmap hne
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
      hcont.aestronglyMeasurable (Eventually.of_forall (hline_bd x₀ hx₀))
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun V : ℝ ↦ ∫ x : ℝ in (-1 / 4 : ℝ)..1, F ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    obtain ⟨Ce', hCe', he_bd'⟩ :=
      exists_rpow_mul_exp_neg_mul_sq_le (c := 1 / 2) (by norm_num) hBζ
    -- On horizontal edges, `1 + 2 * (x + sgn * V * I)` has height `2 * V ≥ 2`, avoiding `s = 1`.
    set K₁ : ℝ := (5 / 4 : ℝ) * (2 * Ck * max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) *
      (Cζ₀ * (4 : ℝ) ^ Bζ) * Ce')
    have hlim0 : Tendsto (fun V : ℝ ↦ K₁ * Real.exp (-(1 / 4 : ℝ) * V ^ 2)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun V : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * V ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))).congr
              fun V ↦ by simp [mul_comm])
      simpa using hexp.const_mul K₁
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV
    have hbd_x : ∀ x ∈ Set.uIoc (-1 / 4 : ℝ) 1,
        ‖F ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤
          2 * Ck * max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) * (Cζ₀ * (4 : ℝ) ^ Bζ) * Ce' *
            Real.exp (-(1 / 4 : ℝ) * V ^ 2) := fun x hx ↦ by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      rcases hx with ⟨hx1, hx2⟩
      have hK := hK_bd even ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)
        (by simp; linarith)
        (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]; exact hx2)
      have him2 : (((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I).im) ^ 2 = V ^ 2 := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        rw [mul_pow, ← sq_abs sgn, hsgn]; ring
      rw [him2] at hK
      have hpow : ‖(A : ℂ) ^ (-((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))‖ ≤
          max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hA_pos,
          show (-((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)).re = -x by simp]
        exact (Real.rpow_le_rpow_of_exponent_ge hA_pos hA_le (by linarith)).trans (le_max_right _ _)
      have him_ge : 1 ≤ |((1 : ℂ) + 2 * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)).im| := by
        simp only [add_im, one_im, mul_im, re_ofNat, ofReal_im, im_ofNat, ofReal_re, I_im,
          mul_one, I_re, mul_zero, add_zero, zero_add, zero_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hsgn, one_mul, abs_of_pos (by linarith)]; linarith
      have hζ := hζ₀_bd (1 + 2 * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))
        (by simp; linarith) (by simp; linarith) him_ge
      have h4 : 1 + |((1 : ℂ) + 2 * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)).im| ≤ 4 * (1 + |V|) := by
        simp only [add_im, one_im, mul_im, re_ofNat, ofReal_im, im_ofNat, ofReal_re, I_im,
          mul_one, I_re, mul_zero, add_zero, zero_add, zero_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hsgn, one_mul, abs_of_pos (by linarith)]; linarith
      have hζ' : ‖riemannZeta (1 + 2 * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))‖ ≤
          (Cζ₀ * (4 : ℝ) ^ Bζ) * (1 + |V|) ^ Bζ := by
        refine hζ.trans ?_
        have hp := Real.rpow_le_rpow (by positivity) h4 hBζ
        rw [Real.mul_rpow (by positivity) (by positivity)] at hp
        calc Cζ₀ * (1 + |((1 : ℂ) + 2 * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)).im|) ^ Bζ
            ≤ Cζ₀ * ((4 : ℝ) ^ Bζ * (1 + |V|) ^ Bζ) := by gcongr
          _ = (Cζ₀ * (4 : ℝ) ^ Bζ) * (1 + |V|) ^ Bζ := by ring
      have hden : 1 ≤ ‖(x : ℂ) + ((sgn * V : ℝ) : ℂ) * I‖ := by
        have h := Complex.abs_im_le_norm ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add] at h
        rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith)] at h; linarith
      dsimp only [F]
      rw [norm_div, norm_mul, norm_mul]
      have he' := he_bd' V
      rw [show -(1 / 2 : ℝ) * V ^ 2 = -(V ^ 2) / 2 by ring,
        show -(1 / 2 / 2 : ℝ) * V ^ 2 = -(1 / 4 : ℝ) * V ^ 2 by ring] at he'
      have h1 : ‖secondMomentKernel even ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ *
            ‖(A : ℂ) ^ (-((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))‖ *
            ‖riemannZeta (1 + 2 * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))‖ /
            ‖(x : ℂ) + ((sgn * V : ℝ) : ℂ) * I‖ ≤
          (Ck * Real.exp (-(V ^ 2) / 2)) * max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) *
            ((Cζ₀ * (4 : ℝ) ^ Bζ) * (1 + |V|) ^ Bζ) / 1 :=
        div_le_div₀ (by positivity)
          (mul_le_mul (mul_le_mul hK hpow (norm_nonneg _) (by positivity)) hζ'
            (norm_nonneg _) (by positivity)) one_pos hden
      refine h1.trans ?_
      calc (Ck * Real.exp (-(V ^ 2) / 2)) * max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) *
              ((Cζ₀ * (4 : ℝ) ^ Bζ) * (1 + |V|) ^ Bζ) / 1
          = Ck * max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) * (Cζ₀ * (4 : ℝ) ^ Bζ) *
              ((1 + |V|) ^ Bζ * Real.exp (-(V ^ 2) / 2)) := by ring
        _ ≤ Ck * max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) * (Cζ₀ * (4 : ℝ) ^ Bζ) *
              (Ce' * Real.exp (-(1 / 4 : ℝ) * V ^ 2)) := by gcongr
        _ ≤ _ := by
            have hnn : 0 ≤ Ck * max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) *
                (Cζ₀ * (4 : ℝ) ^ Bζ) * Ce' * Real.exp (-(1 / 4 : ℝ) * V ^ 2) := by positivity
            linarith
    calc ‖∫ x : ℝ in (-1 / 4 : ℝ)..1, F ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖
        ≤ (2 * Ck * max (A ^ (1 / 4 : ℝ)) (A ^ (-1 : ℝ)) * (Cζ₀ * (4 : ℝ) ^ Bζ) * Ce' *
            Real.exp (-(1 / 4 : ℝ) * V ^ 2)) * |(1 : ℝ) - (-1 / 4 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
      _ = K₁ * Real.exp (-(1 / 4 : ℝ) * V ^ 2) := by
          rw [show (1 : ℝ) - (-1 / 4 : ℝ) = 5 / 4 by norm_num,
            abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
          dsimp [K₁]; ring
  have h1_int : Integrable (fun v : ℝ ↦ F ((1 : ℂ) + (v : ℂ) * I)) volume := by
    simpa only [Complex.ofReal_one] using hline_int 1 (Or.inr rfl)
  have hm_int : Integrable (fun v : ℝ ↦ F ((-1 / 4 : ℂ) + (v : ℂ) * I)) volume := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using hline_int (-1 / 4) (Or.inl rfl)
  have hlim_V : Tendsto (fun V : ℝ ↦
      (∫ x : ℝ in (-1 / 4 : ℝ)..1, F ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in (-1 / 4 : ℝ)..1, F ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, F ((1 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, F ((-1 / 4 : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 (I * (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I)))) := by
    have hlim1 := intervalIntegral_tendsto_integral h1_int tendsto_neg_atTop_atBot tendsto_id
    have hlim2 := intervalIntegral_tendsto_integral hm_int tendsto_neg_atTop_atBot tendsto_id
    have htop := hhoriz 1 (by norm_num)
    have hbot := hhoriz (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at htop hbot
    have h0 : (0 : ℂ) - 0 + I * (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I)) =
        I * (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I)) := by ring
    rw [← h0]
    exact (((hbot.congr fun V ↦ by simp [Complex.ofReal_neg]).sub htop).add
      (tendsto_const_nhds.mul hlim1)).sub (tendsto_const_nhds.mul hlim2)
  have hint_eq : I * (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)) -
      I * (∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I)) =
      2 * (π : ℂ) * I * ((1 / 2 : ℂ) * (-((Real.log A : ℝ) : ℂ) +
        (deriv (secondMomentKernel even) 0 + 2 * (Real.eulerMascheroniConstant : ℂ)))) :=
    tendsto_nhds_unique hlim_V (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV; exact (hrect V hV).symm))
  -- Identify the `Re w = 1` line integral with `∑' d ≥ 1, secondMomentWeight even (A * d^2) / d`.
  let H : ℕ → ℝ → ℂ := fun d v ↦
    if 1 ≤ d then
      (d : ℂ)⁻¹ * (secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I) *
        ((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I)) / ((1 : ℂ) + (v : ℂ) * I))
    else 0
  have hF_series : ∀ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I) = ∑' d : ℕ, H d v := fun v ↦ by
    set w : ℂ := (1 : ℂ) + (v : ℂ) * I
    have hz_re : 1 < (1 + 2 * w).re := by simp [w]
    have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hz_re
    have hhas : (∑' d : ℕ, if 1 ≤ d then ((d : ℂ) ^ (-(1 + 2 * w))) else 0) =
        riemannZeta (1 + 2 * w) := by
      have hsum : Summable (fun d : ℕ ↦ if 1 ≤ d then (d : ℂ) ^ (-(1 + 2 * w)) else 0) := by
        have hnorm : Summable (fun d : ℕ ↦ ‖(d : ℂ) ^ (-(1 + 2 * w))‖) := by
          have hs : Summable (fun d : ℕ ↦ (d : ℝ) ^ (-3 : ℝ)) :=
            Real.summable_nat_rpow.mpr (by norm_num)
          refine hs.congr fun d ↦ ?_
          rcases eq_or_ne d 0 with rfl | hd
          · have hne0 : -(2 * w) + (-1 : ℂ) ≠ 0 := by
              intro h; have := congrArg Complex.re h; simp [w] at this; norm_num at this
            simp [Complex.zero_cpow hne0]
          · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
            congr 1; simp [w]; norm_num
        exact (hnorm.of_norm_bounded_eventually (g := fun d ↦ ‖(d : ℂ) ^ (-(1 + 2 * w))‖)
          (Eventually.of_forall fun d ↦ by split_ifs <;> simp))
      rw [hzeta, hsum.tsum_eq_zero_add]
      simp only [show ¬ (1 ≤ (0 : ℕ)) from by decide, ↓reduceIte, zero_add]
      refine tsum_congr fun k ↦ ?_
      simp only [show 1 ≤ k + 1 from Nat.succ_pos k, ↓reduceIte, Nat.cast_add, Nat.cast_one,
        Complex.cpow_neg, one_div]
    rw [show F w = (secondMomentKernel even w * (A : ℂ) ^ (-w) / w) * riemannZeta (1 + 2 * w) by
      dsimp [F]; ring, ← hhas, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    by_cases hd : 1 ≤ d
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      have hAd_pos : 0 < A * (d : ℝ) ^ 2 := by positivity
      have hpow_split : (A : ℂ) ^ (-w) * (d : ℂ) ^ (-(1 + 2 * w)) =
          (d : ℂ)⁻¹ * ((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) := by
        have hAd_ne : ((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hAd_pos.ne'
        have h1 : (d : ℂ) ^ (-(1 + 2 * w)) = (d : ℂ)⁻¹ * (d : ℂ) ^ (2 * (-w)) := by
          rw [← Complex.cpow_neg_one (d : ℂ), ← Complex.cpow_add _ _ hd_ne]
          congr 1; ring
        have h2 : (A : ℂ) ^ (-w) * (d : ℂ) ^ (2 * (-w)) =
            ((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) := by
          rw [Complex.cpow_def_of_ne_zero hA_ne, Complex.cpow_def_of_ne_zero hd_ne,
            Complex.cpow_def_of_ne_zero hAd_ne, ← Complex.exp_add,
            ← Complex.ofReal_log hA_pos.le, ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hd_pos.le, ← Complex.ofReal_log hAd_pos.le,
            Real.log_mul hA_pos.ne' (pow_ne_zero 2 hd_pos.ne'), Real.log_pow]
          congr 1; push_cast; ring
        rw [h1, mul_left_comm, h2]
      simp only [H, hd, ↓reduceIte]
      calc (secondMomentKernel even w * (A : ℂ) ^ (-w) / w) * (d : ℂ) ^ (-(1 + 2 * w))
          = (d : ℂ)⁻¹ * (secondMomentKernel even w *
              ((d : ℂ)⁻¹ * ((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) * (d : ℂ)) / w) := by
            rw [← hpow_split]; field_simp [hd_ne]
        _ = (d : ℂ)⁻¹ * (secondMomentKernel even w *
              ((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) / w) := by
            congr 2; field_simp [hd_ne]
    · simp [H, hd]
  set I_exp1 : ℝ := ∫ v : ℝ, Real.exp (-(1 / 2 : ℝ) * v ^ 2)
  have hI_exp1_nn : 0 ≤ I_exp1 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hH_bd : ∀ (d : ℕ), 1 ≤ d → ∀ v : ℝ,
      ‖H d v‖ ≤ (Ck / A * (d : ℝ) ^ (-3 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := fun d hd v ↦ by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hAd_pos : 0 < A * (d : ℝ) ^ 2 := by positivity
    simp only [H, hd, ↓reduceIte, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
    have hK := hK_bd even ((1 : ℂ) + (v : ℂ) * I) (by simp; norm_num) (by simp)
    simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add] at hK
    have hden : 1 ≤ ‖(1 : ℂ) + (v : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((1 : ℂ) + (v : ℂ) * I); simpa using this
    have hpow : ‖((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I))‖ =
        (A * (d : ℝ) ^ 2) ^ (-1 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hAd_pos]
      congr 1; simp
    rw [hpow, Real.rpow_neg_one]
    have hker : ‖secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I)‖ *
          (A * (d : ℝ) ^ 2)⁻¹ / ‖(1 : ℂ) + (v : ℂ) * I‖ ≤
        (Ck * Real.exp (-(v ^ 2) / 2)) * (A * (d : ℝ) ^ 2)⁻¹ / 1 :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hK (by positivity)) one_pos hden
    calc (d : ℝ)⁻¹ * (‖secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I)‖ *
            (A * (d : ℝ) ^ 2)⁻¹ / ‖(1 : ℂ) + (v : ℂ) * I‖)
        ≤ (d : ℝ)⁻¹ * ((Ck * Real.exp (-(v ^ 2) / 2)) * (A * (d : ℝ) ^ 2)⁻¹ / 1) :=
          mul_le_mul_of_nonneg_left hker (by positivity)
      _ = (Ck / A * ((d : ℝ) ^ (-3 : ℝ))) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
          rw [show (d : ℝ) ^ (-3 : ℝ) = ((d : ℝ) ^ 3)⁻¹ by
            rw [Real.rpow_neg hd_pos.le, ← Real.rpow_natCast]; norm_num]
          field_simp [hA_pos.ne', hd_pos.ne']
  have hH_int : ∀ d : ℕ, Integrable (H d) volume := fun d ↦ by
    by_cases hd : 1 ≤ d
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hAd_pos : 0 < A * (d : ℝ) ^ 2 := by positivity
      have hmap : Continuous (fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hne : ∀ v : ℝ, (1 : ℂ) + (v : ℂ) * I ≠ 0 := fun v h ↦ by
        have := congrArg Complex.re h
        simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero, zero_re] at this
        norm_num at this
      have hK_cont : Continuous (fun v : ℝ ↦ secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I)) :=
        continuousOn_univ.mp ((differentiableOn_secondMomentKernel even).continuousOn.comp
          hmap.continuousOn fun v _ ↦ by
            change -1 / 2 < ((1 : ℂ) + (v : ℂ) * I).re; simp; norm_num)
      have hP_cont : Continuous
          (fun v : ℝ ↦ ((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I))) :=
        Continuous.const_cpow hmap.neg
          (Or.inl (Complex.ofReal_ne_zero.mpr hAd_pos.ne'))
      have hcont : Continuous (H d) := by
        rw [show H d = fun v : ℝ ↦ (d : ℂ)⁻¹ * (secondMomentKernel even ((1 : ℂ) + (v : ℂ) * I) *
            ((A * (d : ℝ) ^ 2 : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * I)) / ((1 : ℂ) + (v : ℂ) * I))
          by ext v; simp [H, hd]]
        exact continuous_const.mul ((hK_cont.mul hP_cont).div hmap hne)
      exact Integrable.mono'
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (Ck / A * (d : ℝ) ^ (-3 : ℝ)))
        hcont.aestronglyMeasurable (Eventually.of_forall (hH_bd d hd))
    · simp only [H, hd, ↓reduceIte]; exact integrable_zero _ _ _
  have hH_sum : Summable (fun d : ℕ ↦ ∫ v : ℝ, ‖H d v‖) := by
    have hbase : Summable (fun d : ℕ ↦ (Ck / A * I_exp1) * ((d : ℝ) ^ (-3 : ℝ))) :=
      (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun d ↦ ?_) hbase
    by_cases hd : 1 ≤ d
    · calc ∫ v : ℝ, ‖H d v‖
          ≤ ∫ v : ℝ, (Ck / A * (d : ℝ) ^ (-3 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) :=
            integral_mono (hH_int d).norm
              ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
              (hH_bd d hd)
        _ = (Ck / A * I_exp1) * ((d : ℝ) ^ (-3 : ℝ)) := by
            rw [integral_const_mul]; dsimp [I_exp1]; ring
    · have h0 : ∫ v : ℝ, ‖H d v‖ = 0 := by simp [H, hd]
      rw [h0]; positivity
  have htsum_eq : (∑' d : ℕ, if 1 ≤ d then secondMomentWeight even (A * (d : ℝ) ^ 2) / (d : ℂ)
        else 0) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I) := by
    simp_rw [hF_series]
    have hts := MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_sum
    rw [← hts, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    by_cases hd : 1 ≤ d
    · simp only [H, hd, ↓reduceIte, MeasureTheory.integral_const_mul, secondMomentWeight_def]
      ring
    · simp [H, hd]
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hdiff_eq : (∑' d : ℕ, if 1 ≤ d then secondMomentWeight even (A * (d : ℝ) ^ 2) / (d : ℂ)
        else 0) -
      ((1 / 2 : ℂ) * (-((Real.log A : ℝ) : ℂ) +
        (deriv (secondMomentKernel even) 0 + 2 * (Real.eulerMascheroniConstant : ℂ)))) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I) := by
    rw [htsum_eq]
    have hI2 : (2 * (π : ℂ) * I)⁻¹ * (I * (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I))) =
        (1 / 2 : ℂ) * (-((Real.log A : ℝ) : ℂ) +
          (deriv (secondMomentKernel even) 0 + 2 * (Real.eulerMascheroniConstant : ℂ))) := by
      rw [hint_eq]
      field_simp [hpi_ne, Complex.I_ne_zero]
    have h2pi_cancel : ∀ z : ℂ, ((2 * π : ℝ) : ℂ)⁻¹ * z = (2 * (π : ℂ) * I)⁻¹ * (I * z) :=
      fun z ↦ by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hpi_ne, Complex.I_ne_zero]
    rw [h2pi_cancel (∫ v : ℝ, F ((1 : ℂ) + (v : ℂ) * I)),
      h2pi_cancel (∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I)), ← hI2]
    ring
  rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * π)]
  have hleft_norm : ‖∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I)‖ ≤ I_left * A ^ (1 / 4 : ℝ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ v : ℝ, ‖F ((-1 / 4 : ℂ) + (v : ℂ) * I)‖ ≤
        (4 * Ck * (Cζ * (4 : ℝ) ^ Bζ) * Ce * A ^ (1 / 4 : ℝ)) *
          Real.exp (-(1 / 4 : ℝ) * v ^ 2) := fun v ↦ by
      have h := hline_bd (-1 / 4) (Or.inl rfl) v
      have h14 : |(-1 / 4 : ℝ)|⁻¹ = 4 := by norm_num
      have hn14 : -(-1 / 4 : ℝ) = 1 / 4 := by norm_num
      rw [h14, hn14] at h
      simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] using h.trans_eq (by ring)
    refine (integral_mono hm_int.norm
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _) hpt).trans ?_
    rw [integral_const_mul]
    dsimp [I_left]
    exact le_of_eq (by ring)
  calc (2 * π)⁻¹ * ‖∫ v : ℝ, F ((-1 / 4 : ℂ) + (v : ℂ) * I)‖
      ≤ (2 * π)⁻¹ * (I_left * A ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hleft_norm (by positivity)
    _ = ((2 * π)⁻¹ * I_left) * A ^ (1 / 4 : ℝ) := by ring
    _ ≤ ((2 * π)⁻¹ * I_left + 1) * A ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end DirichletCharacter

/-! ### Section 2: Character orthogonality, tail/off-diagonal bounds, and main asymptotic -/

namespace AnalyticNumberTheory

/-- Harmonic sum bound `∑_{n=1}^N 1/n ≤ 1 + log (max N 1)`. -/
theorem sum_Icc_inv_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) ≤ 1 + Real.log (max (N : ℝ) 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hmaxk : max (k : ℝ) 1 = (k : ℝ) := max_eq_left (by exact_mod_cast hk1)
      have hmaxk1 : max ((k + 1 : ℕ) : ℝ) 1 = ((k + 1 : ℕ) : ℝ) :=
        max_eq_left (by exact_mod_cast (by omega : 1 ≤ k + 1))
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), hmaxk1]
      rw [hmaxk] at ih
      have hlog : ((k + 1 : ℕ) : ℝ)⁻¹ ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      linarith

/-- Tail estimate for `∑_{n > M} n^(-p)` when `1 < p` and `1 ≤ M`. -/
private theorem tsum_Ioi_rpow_le {p : ℝ} (hp : 1 < p) {M : ℝ} (hM : 1 ≤ M) :
    ∑' n : ℕ, (if M < (n : ℝ) then (n : ℝ) ^ (-p) else 0) ≤
      (2 ^ p / (p - 1)) * M ^ (1 - p) := by
  set N : ℕ := Nat.floor M
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hMN : M < (N : ℝ) + 1 := Nat.lt_floor_add_one M
  have hmvt : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-p) ≤ (((n - 1 : ℕ) : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p)) / (p - 1) := by
    intro n hn
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_lt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
    have hcont : ContinuousOn (fun x : ℝ ↦ -(x ^ (1 - p)))
        (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      refine ContinuousOn.neg (ContinuousOn.rpow_const continuousOn_id ?_)
      intro x hx; left; linarith [hx.1]
    have hderiv : ∀ x ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(t ^ (1 - p))) ((p - 1) * x ^ (-p)) x := fun x hx ↦ by
      have hx_pos : 0 < x := lt_trans hn1 hx.1
      have hd := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx_pos.ne')).neg
      convert hd using 1
      rw [show (1 - p) - 1 = -p by ring]
      ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ -(t ^ (1 - p)))
      ((p - 1) * · ^ (-p)) hn_lt hcont (fun x hx ↦ hderiv x hx)
    have hc_pos : 0 < c := lt_trans hn1 hc.1
    have hc_le : (n : ℝ) ^ (-p) ≤ c ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have hdiff : ((n - 1 : ℕ) : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p) =
        ((p - 1) * c ^ (-p)) * ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
      have h1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) ≠ 0 := sub_ne_zero.mpr hn_lt.ne'
      rw [hslope, div_mul_cancel₀ _ h1]; ring
    have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : n = (n - 1) + 1 := by omega
      nth_rw 1 [this]
      push_cast; ring
    rw [hsub1, mul_one] at hdiff
    rw [le_div_iff₀ (show (0 : ℝ) < p - 1 by linarith), hdiff, mul_comm _ (p - 1)]
    exact mul_le_mul_of_nonneg_left hc_le (by linarith)
  have hsum_K : ∀ K : ℕ,
      ∑ n ∈ Finset.range K, (if M < (n : ℝ) then (n : ℝ) ^ (-p) else 0) ≤
        (N : ℝ) ^ (1 - p) / (p - 1) := fun K ↦ by
    have hsub : Finset.filter (fun n : ℕ ↦ M < (n : ℝ)) (Finset.range K) ⊆
        Finset.Icc (N + 1) K := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_Icc]
      have hfloor : N + 1 ≤ n := by
        by_contra hlt
        have hn_le : n ≤ N := by omega
        have : (n : ℝ) ≤ M :=
          (by exact_mod_cast hn_le : (n : ℝ) ≤ N).trans (Nat.floor_le (by linarith))
        linarith [hn.2]
      exact ⟨hfloor, hn.1.le⟩
    calc ∑ n ∈ Finset.range K, (if M < (n : ℝ) then (n : ℝ) ^ (-p) else 0)
        = ∑ n ∈ Finset.filter (fun n : ℕ ↦ M < (n : ℝ)) (Finset.range K), (n : ℝ) ^ (-p) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ Finset.Icc (N + 1) K, (n : ℝ) ^ (-p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ ∑ n ∈ Finset.Icc (N + 1) K,
            (((n - 1 : ℕ) : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p)) / (p - 1) := by
          refine Finset.sum_le_sum fun n hn ↦ hmvt n ?_
          rw [Finset.mem_Icc] at hn; omega
      _ = (∑ n ∈ Finset.Icc (N + 1) K,
            (((n - 1 : ℕ) : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p))) / (p - 1) := by
          rw [← Finset.sum_div]
      _ ≤ (N : ℝ) ^ (1 - p) / (p - 1) := by
          gcongr
          rcases le_or_gt (N + 1) K with hNK | hNK
          · have htel : ∑ n ∈ Finset.Icc (N + 1) K,
                (((n - 1 : ℕ) : ℝ) ^ (1 - p) - (n : ℝ) ^ (1 - p)) =
                (N : ℝ) ^ (1 - p) - (K : ℝ) ^ (1 - p) := by
              clear hmvt hsub
              induction K, hNK using Nat.le_induction with
              | base => simp
              | succ k hk ih =>
                rw [Finset.sum_Icc_succ_top (by omega), ih]
                simp only [Nat.add_sub_cancel]
                ring
            rw [htel]
            have : 0 ≤ (K : ℝ) ^ (1 - p) := by positivity
            linarith
          · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
            positivity
  have hsummable : Summable (fun n : ℕ ↦ if M < (n : ℝ) then (n : ℝ) ^ (-p) else 0) :=
    ((Real.summable_nat_rpow (p := -p)).mpr (by linarith)).of_nonneg_of_le
      (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs; exacts [le_rfl, Real.rpow_nonneg (Nat.cast_nonneg n) _])
  have htsum_le_N : ∑' n : ℕ, (if M < (n : ℝ) then (n : ℝ) ^ (-p) else 0) ≤
      (N : ℝ) ^ (1 - p) / (p - 1) :=
    le_of_tendsto hsummable.hasSum.tendsto_sum_nat (Eventually.of_forall hsum_K)
  have hM_le_2N : M ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hN_pow : (N : ℝ) ^ (1 - p) ≤ 2 ^ p * M ^ (1 - p) := by
    have h1 : (N : ℝ) ^ (1 - p) ≤ (M / 2) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < M / 2 by linarith) (by linarith) (by linarith)
    have h2 : (M / 2) ^ (1 - p) = (2 : ℝ) ^ (p - 1) * M ^ (1 - p) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    have h3 : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc (N : ℝ) ^ (1 - p) ≤ (2 : ℝ) ^ (p - 1) * M ^ (1 - p) := h1.trans_eq h2
      _ ≤ (2 : ℝ) ^ p * M ^ (1 - p) := mul_le_mul_of_nonneg_right h3 (by positivity)
  refine htsum_le_N.trans ?_
  calc (N : ℝ) ^ (1 - p) / (p - 1) ≤ (2 ^ p * M ^ (1 - p)) / (p - 1) := by gcongr
    _ = (2 ^ p / (p - 1)) * M ^ (1 - p) := by ring

end AnalyticNumberTheory

namespace DirichletCharacter

/-- Square-root reciprocal sum bound `∑_{n=1}^N n^(-1/2) ≤ 2 √N`. -/
private theorem sum_Icc_rpow_neg_half_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hk1_pos.le,
        Real.sqrt_eq_rpow]
    have hstep : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) := by
      have hsq : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k) = 1 := by
        nlinarith [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt (Nat.cast_nonneg k),
          show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring]
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have hle : Real.sqrt k ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        linarith
      have hpos_sum : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k := by
        have : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        linarith [Real.sqrt_nonneg k]
      have hsub : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt k =
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k)⁻¹ :=
        eq_inv_of_mul_eq_one_left hsq
      rw [hsub]
      calc (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹
          = 2 * (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr hk1_pos).ne']
        _ ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt k)⁻¹ := by
            gcongr
    rw [hpow]
    linarith

/-- Residue-class counting bound in `[1, X]`. -/
private theorem card_Icc_mod_eq_le {q : ℕ} (hq : 0 < q) (X : ℝ) (r : ZMod q) :
    (((Finset.Icc 1 (Nat.floor X)).filter (fun n : ℕ ↦ (n : ZMod q) = r)).card : ℝ) ≤
      max X 0 / (q : ℝ) + 1 := by
  let S := (Finset.Icc 1 (Nat.floor X)).filter (fun n : ℕ ↦ (n : ZMod q) = r)
  have hinj : Set.InjOn (fun n : ℕ ↦ n / q) (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    simp only [Finset.mem_coe, S, Finset.mem_filter] at hn₁ hn₂
    have hmod : n₁ % q = n₂ % q := by
      have : NeZero q := ⟨hq.ne'⟩
      have h1 : n₁ % q = (n₁ : ZMod q).val := by simp [ZMod.val_natCast]
      have h2 : n₂ % q = (n₂ : ZMod q).val := by simp [ZMod.val_natCast]
      rw [h1, h2, hn₁.2, hn₂.2]
    have h1q := Nat.div_add_mod n₁ q
    have h2q := Nat.div_add_mod n₂ q
    dsimp only at hdiv
    rw [← h1q, ← h2q, hdiv, hmod]
  have hmaps : Finset.image (fun n : ℕ ↦ n / q) S ⊆ Finset.range (Nat.floor X / q + 1) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨n, hn, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right hn.1.2
  have hcard : S.card ≤ Nat.floor X / q + 1 := by
    have h1 := Finset.card_le_card hmaps
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
    exact h1
  have hdiv_le : ((Nat.floor X / q : ℕ) : ℝ) ≤ max X 0 / (q : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hq)]
    calc ((Nat.floor X / q : ℕ) : ℝ) * (q : ℝ)
        = (((Nat.floor X / q) * q : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Nat.floor X : ℝ) := by exact_mod_cast Nat.div_mul_le_self (Nat.floor X) q
      _ ≤ max X 0 := by
          rcases le_or_gt 0 X with hX | hX
          · exact (Nat.floor_le hX).trans (le_max_left X 0)
          · rw [Nat.floor_of_nonpos hX.le, Nat.cast_zero]; exact le_max_right X 0
  calc (S.card : ℝ) ≤ ((Nat.floor X / q + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((Nat.floor X / q : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ max X 0 / (q : ℝ) + 1 := by linarith

/-- Character orthogonality identity for fixed-parity nonprincipal characters modulo prime `q`. -/
theorem sum_filter_even_mul_inv {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q) (even : Bool)
    {P : DirichletCharacter ℂ q → Prop} [DecidablePred P]
    (hP : ∀ χ : DirichletCharacter ℂ q, P χ ↔ χ ≠ 1 ∧ (even = true ↔ χ.Even))
    {a b : ℕ} (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) :
    (∑ χ ∈ Finset.univ.filter P, χ a * χ⁻¹ b) =
      ((q.totient : ℝ) / 2 : ℂ) *
        ((if (a : ZMod q) = b then (1 : ℂ) else 0) +
          (if even then (1 : ℂ) else -1) * (if (a : ZMod q) = -b then (1 : ℂ) else 0)) -
        (if even then (1 : ℂ) else 0) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hprime : q.Prime := Fact.out
  have ha_u : IsUnit (a : ZMod q) :=
    (ZMod.isUnit_iff_coprime a q).mpr (hprime.coprime_iff_not_dvd.mpr ha).symm
  have hb_u : IsUnit (b : ZMod q) :=
    (ZMod.isUnit_iff_coprime b q).mpr (hprime.coprime_iff_not_dvd.mpr hb).symm
  let ε : ℂ := if even then 1 else -1
  have hind : ∀ χ : DirichletCharacter ℂ q,
      (if (even = true ↔ χ.Even) then (1 : ℂ) else 0) = (1 + ε * χ (-1)) / 2 := fun χ ↦ by
    rcases χ.even_or_odd with h | h
    · have hE : χ.Even := h
      rw [h]
      cases even <;> simp [ε, hE]
    · have hne : ¬ χ.Even := by rw [DirichletCharacter.Even, h]; norm_num
      rw [h]
      cases even <;> simp [ε, hne]
  have hsplit : (∑ χ ∈ Finset.univ.filter P, χ a * χ⁻¹ b) =
      (∑ χ : DirichletCharacter ℂ q, ((1 + ε * χ (-1)) / 2) * (χ a * χ⁻¹ b)) -
        (if even then (1 : ℂ) else 0) := by
    have h1 : (∑ χ ∈ Finset.univ.filter P, χ a * χ⁻¹ b) =
        ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then 0 else if (even = true ↔ χ.Even) then χ a * χ⁻¹ b else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      simp only [hP χ]
      by_cases h1 : χ = 1 <;> by_cases h2 : (even = true ↔ χ.Even) <;> simp [h1, h2]
    have h1_val : (1 : DirichletCharacter ℂ q) a * (1 : DirichletCharacter ℂ q)⁻¹ b = 1 := by
      simp [MulChar.one_apply ha_u, MulChar.one_apply hb_u]
    have h1_even : (1 : DirichletCharacter ℂ q).Even := by
      rw [DirichletCharacter.Even, MulChar.one_apply isUnit_one.neg]
    have h2 : (∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then (0 : ℂ) else if (even = true ↔ χ.Even) then χ a * χ⁻¹ b else 0)) =
        (∑ χ : DirichletCharacter ℂ q,
          (if (even = true ↔ χ.Even) then (1 : ℂ) else 0) * (χ a * χ⁻¹ b)) -
          (if even then (1 : ℂ) else 0) := by
      have hsub : (∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then (0 : ℂ) else if (even = true ↔ χ.Even) then χ a * χ⁻¹ b else 0)) =
          (∑ χ : DirichletCharacter ℂ q,
            (if (even = true ↔ χ.Even) then (1 : ℂ) else 0) * (χ a * χ⁻¹ b)) -
            (if (even = true ↔ (1 : DirichletCharacter ℂ q).Even) then
              (1 : DirichletCharacter ℂ q) a * (1 : DirichletCharacter ℂ q)⁻¹ b else 0) := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add (s := Finset.univ)
          (f := fun χ : DirichletCharacter ℂ q ↦
            if χ = 1 then (0 : ℂ) else if (even = true ↔ χ.Even) then χ a * χ⁻¹ b else 0)
          (a := 1) (Finset.mem_univ 1)]
        simp only [↓reduceIte, add_zero]
        have hc : ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            (if χ = 1 then (0 : ℂ) else if (even = true ↔ χ.Even) then χ a * χ⁻¹ b else 0) =
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              (if (even = true ↔ χ.Even) then (1 : ℂ) else 0) * (χ a * χ⁻¹ b) := by
          refine Finset.sum_congr rfl fun χ hχ ↦ ?_
          rw [Finset.mem_erase] at hχ
          simp [hχ.1]
        rw [hc, add_comm]
        simp
      rw [hsub, h1_val]
      cases even <;> simp [h1_even]
    rw [h1, h2]
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [hind χ]
  rw [hsplit]
  congr 1
  have hχ_inv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (b : ZMod q) = χ ((b : ZMod q)⁻¹) := fun χ ↦ by
    rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    rw [← map_mul, mul_comm, (ZMod.inv_mul_eq_one_of_isUnit hb_u (b : ZMod q)).mpr rfl, map_one]
  have h_orth1 : (∑ χ : DirichletCharacter ℂ q, χ a * χ⁻¹ b) =
      if (a : ZMod q) = b then (q.totient : ℂ) else 0 := by
    have heq : (∑ χ : DirichletCharacter ℂ q, χ a * χ⁻¹ b) =
        ∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q)⁻¹ * χ (a : ZMod q) := by
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [hχ_inv χ, mul_comm]
    rw [heq, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb_u (a : ZMod q)]
    simp [eq_comm]
  have h_orth2 : (∑ χ : DirichletCharacter ℂ q, χ (-1) * (χ a * χ⁻¹ b)) =
      if (a : ZMod q) = -b then (q.totient : ℂ) else 0 := by
    have heq : (∑ χ : DirichletCharacter ℂ q, χ (-1) * (χ a * χ⁻¹ b)) =
        ∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q)⁻¹ * χ (-((a : ZMod q))) := by
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [hχ_inv χ]
      calc χ (-1) * (χ ↑a * χ (↑b)⁻¹) = χ (↑b)⁻¹ * (χ (-1) * χ ↑a) := by ring
        _ = χ (↑b)⁻¹ * χ (-((a : ZMod q))) := by rw [← map_mul, neg_one_mul]
    rw [heq, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb_u (-((a : ZMod q)))]
    congr 1
    exact propext (by rw [eq_comm, neg_eq_iff_eq_neg, eq_comm])
  have hexp : (∑ χ : DirichletCharacter ℂ q, ((1 + ε * χ (-1)) / 2) * (χ a * χ⁻¹ b)) =
      (1 / 2 : ℂ) * ((∑ χ : DirichletCharacter ℂ q, χ a * χ⁻¹ b) +
        ε * (∑ χ : DirichletCharacter ℂ q, χ (-1) * (χ a * χ⁻¹ b))) := by
    calc (∑ χ : DirichletCharacter ℂ q, ((1 + ε * χ (-1)) / 2) * (χ a * χ⁻¹ b))
        = ∑ χ : DirichletCharacter ℂ q,
            ((1 / 2 : ℂ) * (χ a * χ⁻¹ b) + (1 / 2 : ℂ) * (ε * (χ (-1) * (χ a * χ⁻¹ b)))) := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_; ring
      _ = (1 / 2 : ℂ) * ((∑ χ : DirichletCharacter ℂ q, χ a * χ⁻¹ b) +
            ε * (∑ χ : DirichletCharacter ℂ q, χ (-1) * (χ a * χ⁻¹ b))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← mul_add]
  rw [hexp, h_orth1, h_orth2]
  push_cast
  cases even <;> simp only [ε, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> ring

end DirichletCharacter

namespace AnalyticNumberTheory

/-- Summability of `(k₁ * k₂)^(-p)` over `ℕ × ℕ` for `1 < p`. -/
theorem summable_prod_nat_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ × ℕ ↦ ((k.1 : ℝ) ^ (-p)) * ((k.2 : ℝ) ^ (-p))) := by
  have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-p)) :=
    (Real.summable_nat_rpow (p := -p)).mpr (by linarith)
  exact hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- Hyperbola tail bound for `∑'_{k₁ k₂ > X} (k₁ k₂)^(-p)` when `1 < p` and `1 ≤ X`. -/
theorem sum_prod_rpow_Igt_le {p : ℝ} (hp : 1 < p) {X : ℝ} (hX : 1 ≤ X) :
    (∑' k : ℕ × ℕ,
      if 1 ≤ k.1 ∧ 1 ≤ k.2 ∧ X < (k.1 : ℝ) * (k.2 : ℝ) then
        ((k.1 : ℝ) * (k.2 : ℝ)) ^ (-p)
      else 0) ≤
      (2 ^ p / (p - 1)) * (1 + Real.log X + ∑' n : ℕ, (n : ℝ) ^ (-p)) * X ^ (1 - p) := by
  have hS : Summable (fun k : ℕ × ℕ ↦
      if 1 ≤ k.1 ∧ 1 ≤ k.2 ∧ X < (k.1 : ℝ) * (k.2 : ℝ) then
        ((k.1 : ℝ) * (k.2 : ℝ)) ^ (-p)
      else 0) := by
    refine (summable_prod_nat_rpow hp).of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      fun k ↦ by
        split_ifs
        · exact (Real.mul_rpow (Nat.cast_nonneg k.1) (Nat.cast_nonneg k.2)).le
        · positivity
  rw [hS.tsum_prod' (fun k₁ ↦ hS.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
  have hrow : ∀ k₁ : ℕ,
      (∑' k₂ : ℕ, if 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ X < (k₁ : ℝ) * (k₂ : ℝ) then
          ((k₁ : ℝ) * (k₂ : ℝ)) ^ (-p) else 0) ≤
        (if 1 ≤ k₁ ∧ (k₁ : ℝ) ≤ X then
            (2 ^ p / (p - 1)) * X ^ (1 - p) * ((k₁ : ℝ)⁻¹) else 0) +
          (if X < (k₁ : ℝ) then (k₁ : ℝ) ^ (-p) * ∑' k₂ : ℕ, (k₂ : ℝ) ^ (-p) else 0) :=
    fun k₁ ↦ by
      by_cases hk1 : 1 ≤ k₁
      · have hk1_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk1
        by_cases hle : (k₁ : ℝ) ≤ X
        · have hX_div : 1 ≤ X / (k₁ : ℝ) := (one_le_div hk1_pos).mpr hle
          have hrew : (∑' k₂ : ℕ, if 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ X < (k₁ : ℝ) * (k₂ : ℝ) then
                ((k₁ : ℝ) * (k₂ : ℝ)) ^ (-p) else 0) =
              (k₁ : ℝ) ^ (-p) *
                ∑' k₂ : ℕ, if X / (k₁ : ℝ) < (k₂ : ℝ) then (k₂ : ℝ) ^ (-p) else 0 := by
            rw [← tsum_mul_left]
            refine tsum_congr fun k₂ ↦ ?_
            have hcond : (1 ≤ k₁ ∧ 1 ≤ k₂ ∧ X < (k₁ : ℝ) * (k₂ : ℝ)) ↔
                X / (k₁ : ℝ) < (k₂ : ℝ) := by
              constructor
              · rintro ⟨_, _, h⟩; rwa [div_lt_iff₀' hk1_pos]
              · intro h
                exact ⟨hk1, Nat.one_le_cast.mp (lt_of_le_of_lt hX_div h).le,
                  (div_lt_iff₀' hk1_pos).mp h⟩
            by_cases h1 : 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ X < (k₁ : ℝ) * (k₂ : ℝ)
            · have h2 := hcond.mp h1
              simp only [h1.1, h1.2.1, h1.2.2, h2, and_self, ↓reduceIte,
                Real.mul_rpow hk1_pos.le (Nat.cast_nonneg k₂)]
            · have h2 : ¬ (X / (k₁ : ℝ) < (k₂ : ℝ)) := fun hm ↦ h1 (hcond.mpr hm)
              simp only [h1, h2, ↓reduceIte, mul_zero]
          rw [hrew]
          simp only [hk1, hle, and_self, ↓reduceIte, show ¬ X < (k₁ : ℝ) by linarith, add_zero]
          have hpow_eq : (k₁ : ℝ) ^ (-p) * ((2 ^ p / (p - 1)) * (X / (k₁ : ℝ)) ^ (1 - p)) =
              (2 ^ p / (p - 1)) * X ^ (1 - p) * ((k₁ : ℝ)⁻¹) := by
            rw [Real.div_rpow (by linarith) hk1_pos.le]
            calc (k₁ : ℝ) ^ (-p) * ((2 ^ p / (p - 1)) * (X ^ (1 - p) / (k₁ : ℝ) ^ (1 - p)))
                = (2 ^ p / (p - 1)) * X ^ (1 - p) * ((k₁ : ℝ) ^ (-p) / (k₁ : ℝ) ^ (1 - p)) := by
                  ring
              _ = (2 ^ p / (p - 1)) * X ^ (1 - p) * ((k₁ : ℝ) ^ (-p - (1 - p))) := by
                  rw [← Real.rpow_sub hk1_pos]
              _ = (2 ^ p / (p - 1)) * X ^ (1 - p) * ((k₁ : ℝ)⁻¹) := by
                  rw [show -p - (1 - p) = (-1 : ℝ) by ring, Real.rpow_neg_one]
          exact (mul_le_mul_of_nonneg_left (tsum_Ioi_rpow_le hp hX_div) (by positivity)).trans_eq
            hpow_eq
        · have hgt : X < (k₁ : ℝ) := lt_of_not_ge hle
          simp only [show ¬ (1 ≤ k₁ ∧ (k₁ : ℝ) ≤ X) from fun h ↦ hle h.2, ↓reduceIte, hgt,
            zero_add]
          rw [← tsum_mul_left]
          have hs2 : Summable (fun k₂ : ℕ ↦ (k₁ : ℝ) ^ (-p) * (k₂ : ℝ) ^ (-p)) :=
            ((Real.summable_nat_rpow (p := -p)).mpr (by linarith)).mul_left _
          refine Summable.tsum_le_tsum (fun k₂ ↦ ?_) ?_ hs2
          · split_ifs
            · exact (Real.mul_rpow hk1_pos.le (Nat.cast_nonneg k₂)).le
            · positivity
          · exact hs2.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k₂ ↦ by
              split_ifs
              · exact (Real.mul_rpow hk1_pos.le (Nat.cast_nonneg k₂)).le
              · positivity
      · have hk0 : k₁ = 0 := by omega
        subst hk0
        simp [show ¬ X < 0 by linarith]
  have hcol1_sum : Summable (fun k₁ : ℕ ↦
      if 1 ≤ k₁ ∧ (k₁ : ℝ) ≤ X then (2 ^ p / (p - 1)) * X ^ (1 - p) * ((k₁ : ℝ)⁻¹) else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 (Nat.floor X)) fun k₁ hk₁ ↦ by
      rw [Finset.mem_Icc, not_and_or] at hk₁
      rcases hk₁ with h | h
      · simp [show ¬ 1 ≤ k₁ by omega]
      · simp [show ¬ (k₁ : ℝ) ≤ X by intro hle; exact h (Nat.le_floor hle)]
  have hcol2_sum : Summable (fun k₁ : ℕ ↦
      if X < (k₁ : ℝ) then (k₁ : ℝ) ^ (-p) * ∑' k₂ : ℕ, (k₂ : ℝ) ^ (-p) else 0) :=
    (((Real.summable_nat_rpow (p := -p)).mpr (by linarith)).mul_right
      (∑' k₂ : ℕ, (k₂ : ℝ) ^ (-p))).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) fun k₁ ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  have hs_row : Summable (fun k₁ : ℕ ↦ ∑' k₂ : ℕ, if 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ X < (k₁ : ℝ) * (k₂ : ℝ)
      then ((k₁ : ℝ) * (k₂ : ℝ)) ^ (-p) else 0) :=
    (hcol1_sum.add hcol2_sum).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity) hrow
  have hts_le := (Summable.tsum_le_tsum hrow hs_row (hcol1_sum.add hcol2_sum)).trans_eq
    (hcol1_sum.tsum_add hcol2_sum)
  have hpart1 : (∑' k₁ : ℕ, if 1 ≤ k₁ ∧ (k₁ : ℝ) ≤ X then
        (2 ^ p / (p - 1)) * X ^ (1 - p) * ((k₁ : ℝ)⁻¹) else 0) ≤
      (2 ^ p / (p - 1)) * (1 + Real.log X) * X ^ (1 - p) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor X)) (fun k₁ hk₁ ↦ by
      rw [Finset.mem_Icc, not_and_or] at hk₁
      rcases hk₁ with h | h
      · simp [show ¬ 1 ≤ k₁ by omega]
      · simp [show ¬ (k₁ : ℝ) ≤ X by intro hle; exact h (Nat.le_floor hle)])]
    have hcongr : (∑ k₁ ∈ Finset.Icc 1 (Nat.floor X),
        if 1 ≤ k₁ ∧ (k₁ : ℝ) ≤ X then (2 ^ p / (p - 1)) * X ^ (1 - p) * ((k₁ : ℝ)⁻¹) else 0) =
        ((2 ^ p / (p - 1)) * X ^ (1 - p)) * ∑ k₁ ∈ Finset.Icc 1 (Nat.floor X), ((k₁ : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
      rw [Finset.mem_Icc] at hk₁
      have hk1_le : (k₁ : ℝ) ≤ X :=
        (by exact_mod_cast hk₁.2 : (k₁ : ℝ) ≤ Nat.floor X).trans (Nat.floor_le (by linarith))
      simp [hk₁.1, hk1_le]
    rw [hcongr]
    have hlog_max : Real.log (max (Nat.floor X : ℝ) 1) ≤ Real.log X :=
      Real.log_le_log (by positivity) (max_le (Nat.floor_le (by linarith)) hX)
    have hinv := (sum_Icc_inv_le (Nat.floor X)).trans (add_le_add_right hlog_max 1)
    calc ((2 ^ p / (p - 1)) * X ^ (1 - p)) * ∑ k₁ ∈ Finset.Icc 1 (Nat.floor X), ((k₁ : ℝ)⁻¹)
        ≤ ((2 ^ p / (p - 1)) * X ^ (1 - p)) * (1 + Real.log X) := by gcongr
      _ = (2 ^ p / (p - 1)) * (1 + Real.log X) * X ^ (1 - p) := by ring
  have hpart2 : (∑' k₁ : ℕ, if X < (k₁ : ℝ) then
        (k₁ : ℝ) ^ (-p) * ∑' k₂ : ℕ, (k₂ : ℝ) ^ (-p) else 0) ≤
      (2 ^ p / (p - 1)) * (∑' n : ℕ, (n : ℝ) ^ (-p)) * X ^ (1 - p) := by
    have hrew : (fun k₁ : ℕ ↦ if X < (k₁ : ℝ) then
        (k₁ : ℝ) ^ (-p) * ∑' k₂ : ℕ, (k₂ : ℝ) ^ (-p) else 0) =
        fun k₁ : ℕ ↦ (if X < (k₁ : ℝ) then (k₁ : ℝ) ^ (-p) else 0) *
          (∑' k₂ : ℕ, (k₂ : ℝ) ^ (-p)) := by ext k₁; split_ifs <;> ring
    rw [hrew, tsum_mul_right]
    calc (∑' k₁ : ℕ, if X < (k₁ : ℝ) then (k₁ : ℝ) ^ (-p) else 0) * ∑' k₂ : ℕ, (k₂ : ℝ) ^ (-p)
        ≤ ((2 ^ p / (p - 1)) * X ^ (1 - p)) * ∑' k₂ : ℕ, (k₂ : ℝ) ^ (-p) :=
          mul_le_mul_of_nonneg_right (tsum_Ioi_rpow_le hp hX) (tsum_nonneg fun _ ↦ by positivity)
      _ = (2 ^ p / (p - 1)) * (∑' n : ℕ, (n : ℝ) ^ (-p)) * X ^ (1 - p) := by ring
  linarith

end AnalyticNumberTheory

namespace DirichletCharacter

/-- Off-diagonal residue-class sum bound on `(n₁, n₂)` with `m₁ n₁ ≥ q / 2`. -/
theorem norm_offdiag_half_le {q L : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q)
    (hL : (L : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ)) {sgn : ℤ}
    {m₁ m₂ : ℕ} (hm₁ : m₁ ∈ Finset.Icc 1 L) (hm₁_ndvd : ¬ q ∣ m₁) :
    (∑ n₂ ∈ Finset.Icc 1 (Nat.floor (2 * (q : ℝ) ^ (3 / 20 : ℝ))),
      ∑ n₁ ∈ (Finset.Icc 1 (Nat.floor ((q : ℝ) ^ (21 / 20 : ℝ)))).filter
          (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
            (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ)),
        ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ)) ≤
      20 * (q : ℝ) ^ (-13 / 40 : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hprime : q.Prime := Fact.out
  have hm₁_u : IsUnit (m₁ : ZMod q) :=
    (ZMod.isUnit_iff_coprime m₁ q).mpr (hprime.coprime_iff_not_dvd.mpr hm₁_ndvd).symm
  rw [Finset.mem_Icc] at hm₁
  have hm₁_le : (m₁ : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
    (by exact_mod_cast hm₁.2 : (m₁ : ℝ) ≤ L).trans hL
  have hinner : ∀ n₂ : ℕ, 1 ≤ n₂ →
      (∑ n₁ ∈ (Finset.Icc 1 (Nat.floor ((q : ℝ) ^ (21 / 20 : ℝ)))).filter
          (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
            (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ)),
        ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ)) ≤
      (4 * (q : ℝ) ^ (-2 / 5 : ℝ)) * (n₂ : ℝ) ^ (-1 / 2 : ℝ) := fun n₂ hn₂ ↦ by
    have hn2_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
    let S₁ := (Finset.Icc 1 (Nat.floor ((q : ℝ) ^ (21 / 20 : ℝ)))).filter
      (fun n₁ : ℕ ↦ ((m₁ : ℤ) * (n₁ : ℤ) ≡ sgn * ((m₂ : ℤ) * (n₂ : ℤ)) [ZMOD q]) ∧
        (q : ℝ) / 2 ≤ (m₁ : ℝ) * (n₁ : ℝ))
    let r : ZMod q := (hm₁_u.unit⁻¹ : (ZMod q)ˣ) * ((sgn * ((m₂ : ℤ) * (n₂ : ℤ)) : ℤ) : ZMod q)
    have hS₁_sub : S₁ ⊆ (Finset.Icc 1 (Nat.floor ((q : ℝ) ^ (21 / 20 : ℝ)))).filter
        (fun n₁ : ℕ ↦ (n₁ : ZMod q) = r) := fun n₁ hn₁ ↦ by
      rw [Finset.mem_filter] at hn₁ ⊢
      refine ⟨hn₁.1, ?_⟩
      have hcong : ((m₁ : ZMod q) * (n₁ : ZMod q)) =
          ((sgn * ((m₂ : ℤ) * (n₂ : ℤ)) : ℤ) : ZMod q) := by
        simpa using (ZMod.intCast_eq_intCast_iff _ _ q).mpr hn₁.2.1
      have hunit : (hm₁_u.unit⁻¹ : (ZMod q)ˣ) * (m₁ : ZMod q) = 1 := by
        change ((hm₁_u.unit⁻¹ * hm₁_u.unit : (ZMod q)ˣ) : ZMod q) = 1
        rw [inv_mul_cancel, Units.val_one]
      calc (n₁ : ZMod q) = 1 * (n₁ : ZMod q) := (one_mul _).symm
        _ = ((hm₁_u.unit⁻¹ : (ZMod q)ˣ) * (m₁ : ZMod q)) * (n₁ : ZMod q) := by rw [hunit]
        _ = (hm₁_u.unit⁻¹ : (ZMod q)ˣ) * ((m₁ : ZMod q) * (n₁ : ZMod q)) := by rw [mul_assoc]
        _ = r := by rw [hcong]
    have hcard : (S₁.card : ℝ) ≤ 2 * (q : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 : (S₁.card : ℝ) ≤
          (((Finset.Icc 1 (Nat.floor ((q : ℝ) ^ (21 / 20 : ℝ)))).filter
            (fun n₁ : ℕ ↦ (n₁ : ZMod q) = r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hS₁_sub
      have h2 := card_Icc_mod_eq_le (q := q) (by omega) ((q : ℝ) ^ (21 / 20 : ℝ)) r
      have hmax : max ((q : ℝ) ^ (21 / 20 : ℝ)) 0 / (q : ℝ) = (q : ℝ) ^ (1 / 20 : ℝ) := by
        rw [max_eq_left (by positivity), ← Real.rpow_sub_one hq_pos.ne']; norm_num
      have hq120 : 1 ≤ (q : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
      linarith
    have hterm : ∀ n₁ ∈ S₁, ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ) ≤
        (2 * (q : ℝ) ^ (-9 / 20 : ℝ)) * (n₂ : ℝ) ^ (-1 / 2 : ℝ) := fun n₁ hn₁ ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn₁
      have hn1_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁.1.1
      have hn1_lb : (1 / 2 : ℝ) * (q : ℝ) ^ (9 / 10 : ℝ) ≤ (n₁ : ℝ) := by
        have hq9 : (q : ℝ) / 2 ≤ (n₁ : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) :=
          hn₁.2.2.trans (by
            rw [mul_comm (n₁ : ℝ)]
            exact mul_le_mul_of_nonneg_right hm₁_le hn1_pos.le)
        have hpow : (q : ℝ) / 2 =
            ((1 / 2 : ℝ) * (q : ℝ) ^ (9 / 10 : ℝ)) * (q : ℝ) ^ (1 / 10 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hq_pos, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num,
            Real.rpow_one]
          ring
        rw [hpow] at hq9
        exact le_of_mul_le_mul_right hq9 (by positivity)
      have hpow_n1 : (n₁ : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 * (q : ℝ) ^ (-9 / 20 : ℝ) := by
        have h1 : (n₁ : ℝ) ^ (-1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) * (q : ℝ) ^ (9 / 10 : ℝ)) ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn1_lb (by norm_num)
        have h2 : ((1 / 2 : ℝ) * (q : ℝ) ^ (9 / 10 : ℝ)) ^ (-1 / 2 : ℝ) =
            (2 : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-9 / 20 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            show (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num,
            ← Real.rpow_mul hq_pos.le]; norm_num
        have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
        calc (n₁ : ℝ) ^ (-1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-9 / 20 : ℝ) :=
              h1.trans_eq h2
          _ ≤ 2 * (q : ℝ) ^ (-9 / 20 : ℝ) := mul_le_mul_of_nonneg_right h2le (by positivity)
      rw [Real.mul_rpow hn1_pos.le hn2_pos.le]
      exact mul_le_mul_of_nonneg_right hpow_n1 (by positivity)
    calc (∑ n₁ ∈ S₁, ((n₁ : ℝ) * (n₂ : ℝ)) ^ (-1 / 2 : ℝ))
        ≤ (S₁.card : ℝ) * ((2 * (q : ℝ) ^ (-9 / 20 : ℝ)) * (n₂ : ℝ) ^ (-1 / 2 : ℝ)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      _ ≤ (2 * (q : ℝ) ^ (1 / 20 : ℝ)) *
            ((2 * (q : ℝ) ^ (-9 / 20 : ℝ)) * (n₂ : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
      _ = (4 * (q : ℝ) ^ (-2 / 5 : ℝ)) * (n₂ : ℝ) ^ (-1 / 2 : ℝ) := by
          rw [show (2 * (q : ℝ) ^ (1 / 20 : ℝ)) * ((2 * (q : ℝ) ^ (-9 / 20 : ℝ)) *
              (n₂ : ℝ) ^ (-1 / 2 : ℝ)) =
            (4 * ((q : ℝ) ^ (1 / 20 : ℝ) * (q : ℝ) ^ (-9 / 20 : ℝ))) * (n₂ : ℝ) ^ (-1 / 2 : ℝ) by
              ring, ← Real.rpow_add hq_pos]; norm_num
  have hsum2 : (∑ n₂ ∈ Finset.Icc 1 (Nat.floor (2 * (q : ℝ) ^ (3 / 20 : ℝ))),
        (4 * (q : ℝ) ^ (-2 / 5 : ℝ)) * (n₂ : ℝ) ^ (-1 / 2 : ℝ)) ≤
      20 * (q : ℝ) ^ (-13 / 40 : ℝ) := by
    rw [← Finset.mul_sum]
    have hsqrt : Real.sqrt (Nat.floor (2 * (q : ℝ) ^ (3 / 20 : ℝ))) ≤
        2 * (q : ℝ) ^ (3 / 40 : ℝ) := by
      calc Real.sqrt (Nat.floor (2 * (q : ℝ) ^ (3 / 20 : ℝ)))
          ≤ Real.sqrt (2 * (q : ℝ) ^ (3 / 20 : ℝ)) :=
            Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
        _ = Real.sqrt 2 * ((q : ℝ) ^ (3 / 20 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((q : ℝ) ^ (3 / 20 : ℝ))]
        _ ≤ 2 * (q : ℝ) ^ (3 / 40 : ℝ) := by
            rw [← Real.rpow_mul hq_pos.le, show (3 / 20 : ℝ) * (1 / 2 : ℝ) = 3 / 40 by norm_num]
            have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            gcongr
    calc (4 * (q : ℝ) ^ (-2 / 5 : ℝ)) *
            ∑ n₂ ∈ Finset.Icc 1 (Nat.floor (2 * (q : ℝ) ^ (3 / 20 : ℝ))),
              (n₂ : ℝ) ^ (-1 / 2 : ℝ)
        ≤ (4 * (q : ℝ) ^ (-2 / 5 : ℝ)) *
            (2 * Real.sqrt (Nat.floor (2 * (q : ℝ) ^ (3 / 20 : ℝ)))) := by
          gcongr; exact sum_Icc_rpow_neg_half_le _
      _ ≤ (4 * (q : ℝ) ^ (-2 / 5 : ℝ)) * (2 * (2 * (q : ℝ) ^ (3 / 40 : ℝ))) := by gcongr
      _ = 16 * ((q : ℝ) ^ (-2 / 5 : ℝ) * (q : ℝ) ^ (3 / 40 : ℝ)) := by ring
      _ = 16 * (q : ℝ) ^ (-13 / 40 : ℝ) := by rw [← Real.rpow_add hq_pos]; norm_num
      _ ≤ 20 * (q : ℝ) ^ (-13 / 40 : ℝ) := by gcongr; norm_num
  refine (Finset.sum_le_sum fun n₂ hn₂ ↦ ?_).trans hsum2
  rw [Finset.mem_Icc] at hn₂
  exact hinner n₂ hn₂.1

end DirichletCharacter
