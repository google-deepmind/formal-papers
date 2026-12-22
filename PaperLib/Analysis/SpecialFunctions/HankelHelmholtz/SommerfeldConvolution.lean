module

public import PaperLib.Analysis.PlanarElasticScattering.RellichLemma.Scalar
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.Asymptotics
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Sommerfeld Derivative Asymptotics and 2D Outgoing Helmholtz Convolution

This module proves the `O(x ^ (-3 / 2))` Sommerfeld radial-derivative remainder estimates for
`Complex.hankelH1Int 0` and `Complex.hankelH2Int 0`, and defines the 2D outgoing Helmholtz
convolution potential `TemperedDistribution.helmholtzConv2D` for Schwartz sources, proving
`C^2` regularity, the inhomogeneous Helmholtz equation `(Δ + 1) V = -h`, and the outgoing
Sommerfeld radiation condition `√‖x‖ * ‖∂_r V(x) - i V(x)‖ → 0` as `‖x‖ → ∞`.

## Main declarations

* `Complex.exists_norm_deriv_hankelH1Int_zero_sub_I_mul_le`,
  `Complex.exists_norm_deriv_hankelH2Int_zero_add_I_mul_le`.
* `TemperedDistribution.helmholtzConv2D`, `TemperedDistribution.helmholtzConv2D_def`,
  `TemperedDistribution.contDiff_helmholtzConv2D`,
  `TemperedDistribution.planarScalarLaplacian_helmholtzConv2D_add`,
  `TemperedDistribution.tendsto_sommerfeld_helmholtzConv2D`.

## References

* Clemens Kirisits, Noemi Naujoks, Otmar Scherzer, *Diffraction Tomography for a Generalized
  Incident Field*, arXiv:2403.16835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace LineDeriv Real RealInnerProductSpace SchwartzMap

/-! ### Section 1: Sommerfeld Radial-Derivative Estimate for `hankelH1Int 0` and `hankelH2Int 0` -/

namespace Complex

private def hankelLeadZero (x : ℝ) : ℂ :=
  (Real.sqrt (2 / (Real.pi * x)) : ℂ) * exp (I * ((x - Real.pi / 4 : ℝ) : ℂ))

private lemma hankelLeadZero_eq (x : ℝ) : hankelLeadZero x =
    ((Real.sqrt (2 / Real.pi) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ))) *
      (((Real.sqrt x : ℂ)⁻¹) * exp (I * (x : ℂ))) := by
  dsimp only [hankelLeadZero]
  rw [show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, ofReal_mul, ofReal_inv, show exp (I * ((x - Real.pi / 4 : ℝ) : ℂ)) =
      exp (-I * ((Real.pi / 4 : ℝ) : ℂ)) * exp (I * (x : ℂ)) by
      rw [← exp_add]; congr 1; push_cast; ring]
  ring

private lemma norm_hankelLeadZero_of_pos {x : ℝ} (hx : 0 < x) :
    ‖hankelLeadZero x‖ = Real.sqrt (2 / Real.pi) * x ^ (-(1 / 2 : ℝ)) := by
  dsimp only [hankelLeadZero]
  rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), show 2 / (Real.pi * x) = (2 / Real.pi) * x⁻¹ by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow x, ← Real.rpow_neg hx.le]

private lemma deriv_hankelLeadZero {x : ℝ} (hx : 0 < x) :
    HasDerivAt hankelLeadZero ((I - (2 * (x : ℂ))⁻¹) * hankelLeadZero x) x := by
  let c₀ : ℂ := (Real.sqrt (2 / Real.pi) : ℂ) * exp (-I * ((Real.pi / 4 : ℝ) : ℂ))
  have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hinv_c : HasDerivAt (fun u : ℝ ↦ (Real.sqrt u : ℂ)⁻¹)
      (-(2 * (x : ℂ))⁻¹ * (Real.sqrt x : ℂ)⁻¹) x := by
    refine ((Real.hasDerivAt_sqrt hx.ne').ofReal_comp.inv (ofReal_ne_zero.mpr hs)).congr_deriv ?_
    have hsq : (Real.sqrt x : ℂ) ^ 2 = x := by exact_mod_cast Real.sq_sqrt hx.le
    have hsc : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
    rw [neg_div, neg_mul, ← mul_inv, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat, ← hsq]
    field_simp [hsc, ofReal_ne_zero.mpr hx.ne']
  have hexp : HasDerivAt (fun u : ℝ ↦ exp (I * (u : ℂ))) (I * exp (I * (x : ℂ))) x := by
    simpa [mul_comm] using (((hasDerivAt_id' x).ofReal_comp).const_mul I).cexp
  refine (((hinv_c.mul hexp).const_mul c₀).congr_of_eventuallyEq
    (.of_forall fun z ↦ hankelLeadZero_eq z)).congr_deriv ?_
  dsimp [c₀]
  rw [hankelLeadZero_eq x]
  ring

private lemma deriv_deriv_hankelLeadZero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv hankelLeadZero) (-hankelLeadZero x -
      (x : ℂ)⁻¹ * deriv hankelLeadZero x + (4 * (x : ℂ) ^ 2)⁻¹ * hankelLeadZero x) x := by
  have hd1 := deriv_hankelLeadZero hx
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hd_coef : HasDerivAt (fun y : ℝ ↦ I - (2 * (y : ℂ))⁻¹) ((2 * (x : ℂ) ^ 2)⁻¹) x :=
    ((((hasDerivAt_id' x).ofReal_comp.const_mul (2 : ℂ)).inv
      (mul_ne_zero two_ne_zero hxc)).const_sub I).congr_deriv (by field_simp [hxc]; norm_num)
  refine ((hd_coef.mul hd1).congr_of_eventuallyEq
    ((eventually_gt_nhds hx).mono fun _ hy ↦ (deriv_hankelLeadZero hy).deriv)).congr_deriv ?_
  rw [hd1.deriv]
  field_simp [hxc]
  ring_nf
  rw [I_sq]
  ring

/-- **Sommerfeld large-argument radial-derivative remainder for `Complex.hankelH1Int 0`**:
there exists `C ≥ 0` such that for all `x ≥ 2`,
`‖deriv (hankelH1Int 0) x - I * hankelH1Int 0 x‖ ≤ C * x ^ (-(3 / 2 : ℝ))`. -/
theorem exists_norm_deriv_hankelH1Int_zero_sub_I_mul_le :
    ∃ C ≥ 0, ∀ x : ℝ, 2 ≤ x →
      ‖deriv (hankelH1Int 0) x - I * hankelH1Int 0 x‖ ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hE_bd⟩ := exists_norm_hankelH1Int_zero_sub_le
  let E : ℝ → ℂ := fun x ↦ hankelH1Int 0 x - hankelLeadZero x
  let C₁ : ℝ := Real.sqrt (2 / Real.pi) / 4
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨(18 * C₀ + 2 * C₁) / 3 + C₀ + Real.sqrt (2 / Real.pi) / 2, by positivity, fun R hR ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hE_R : ∀ {t : ℝ}, R ≤ t → ‖E t‖ ≤ C₀ * R ^ (-(3 / 2 : ℝ)) := fun {t} ht ↦
    (hE_bd t (hR1.trans ht)).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR0 ht (by norm_num)) hC₀
  have hE_d1 : ∀ {t : ℝ}, 0 < t → HasDerivAt E (deriv E t) t := fun {t} ht ↦
    (((contDiffAt_hankelH1Int 0 ht).differentiableAt (by simp)).sub
      (deriv_hankelLeadZero ht).differentiableAt).hasDerivAt
  have hE_d2 : ∀ {t : ℝ}, 0 < t → HasDerivAt (deriv E) (deriv (deriv E) t) t ∧
      deriv (deriv E) t = -E t - (t : ℂ)⁻¹ * deriv E t -
        (4 * (t : ℂ) ^ 2)⁻¹ * hankelLeadZero t := fun {t} ht ↦ by
    have hH2 : HasDerivAt (deriv (hankelH1Int 0)) (deriv (deriv (hankelH1Int 0)) t) t :=
      (((contDiffAt_hankelH1Int 0 ht).derivWithin (m := 1) (by simp)).differentiableAt
        one_ne_zero).hasDerivAt
    have hev : deriv E =ᶠ[𝓝 t] fun u ↦ deriv (hankelH1Int 0) u - deriv hankelLeadZero u :=
      (eventually_gt_nhds ht).mono fun u hu ↦ deriv_fun_sub
        ((contDiffAt_hankelH1Int 0 hu).differentiableAt (by simp))
        (deriv_hankelLeadZero hu).differentiableAt
    have hd2 := (hH2.sub (deriv_deriv_hankelLeadZero ht)).congr_of_eventuallyEq hev
    have hode := sq_mul_deriv_deriv_hankelH1Int_add 0 ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hH_eq : deriv (deriv (hankelH1Int 0)) t =
        -hankelH1Int 0 t - (t : ℂ)⁻¹ * deriv (hankelH1Int 0) t := by
      apply mul_left_cancel₀ (pow_ne_zero 2 htc)
      simp only [Int.cast_zero] at hode
      rw [mul_sub, mul_neg, show (t : ℂ) ^ 2 * ((t : ℂ)⁻¹ * deriv (hankelH1Int 0) t) =
        (t : ℂ) * deriv (hankelH1Int 0) t by field_simp [htc]]
      linear_combination hode
    exact ⟨hd2.congr_deriv hd2.deriv.symm,
      by rw [hd2.deriv, hH_eq, hev.self_of_nhds]; dsimp [E]; ring⟩
  obtain ⟨tₘ, htₘ_mem, htₘ_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨R, left_mem_Icc.mpr (by linarith)⟩ : (Icc R (R + 1)).Nonempty)
    (fun t ht ↦ (hE_d2 (hR0.trans_le ht.1)).1.continuousAt.norm.continuousWithinAt)
  let s : ℝ := if tₘ ≤ R + 1 / 2 then tₘ + 1 / 2 else tₘ - 1 / 2
  have hs_mem : s ∈ Icc R (R + 1) := by
    dsimp [s]
    split_ifs <;> constructor <;> linarith [htₘ_mem.1, htₘ_mem.2]
  have hst_abs : |s - tₘ| = 1 / 2 := by
    dsimp [s]
    split_ifs <;> [ring_nf; ring_nf] <;> norm_num
  have huIcc_sub := uIcc_subset_Icc htₘ_mem hs_mem
  let M : ℝ := ‖deriv E tₘ‖
  have hd2_bd : ∀ u ∈ Icc R (R + 1),
      ‖deriv (deriv E) u‖ ≤ (C₀ + C₁) * R ^ (-(3 / 2 : ℝ)) + (1 / 2) * M := fun u hu ↦ by
    have hu0 : 0 < u := hR0.trans_le hu.1
    rw [(hE_d2 hu0).2]
    have htri : ‖-E u - (u : ℂ)⁻¹ * deriv E u - (4 * (u : ℂ) ^ 2)⁻¹ * hankelLeadZero u‖ ≤
        ‖E u‖ + u⁻¹ * ‖deriv E u‖ + (4 * u ^ 2)⁻¹ * ‖hankelLeadZero u‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_) <;>
        simp [norm_inv, norm_real, Real.norm_of_nonneg hu0.le]
    have h2 : u⁻¹ * ‖deriv E u‖ ≤ (1 / 2) * M := mul_le_mul
      (by rw [one_div]; exact inv_anti₀ zero_lt_two (hR.trans hu.1)) (htₘ_max hu)
      (norm_nonneg _) (by norm_num)
    have h3 : (4 * u ^ 2)⁻¹ * ‖hankelLeadZero u‖ ≤ C₁ * R ^ (-(3 / 2 : ℝ)) := by
      rw [norm_hankelLeadZero_of_pos hu0, show (4 * u ^ 2)⁻¹ * (Real.sqrt (2 / Real.pi) *
          u ^ (-(1 / 2 : ℝ))) = C₁ * u ^ (-(5 / 2 : ℝ)) by
        rw [show (-(5 / 2 : ℝ)) = (-2 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hu0,
          show u ^ (-2 : ℝ) = (u ^ 2)⁻¹ by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le,
              Real.rpow_natCast]]
        dsimp [C₁]
        ring]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hR1.trans hu.1)
        (by norm_num)) hC₁).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hR0 hu.1 (by norm_num)) hC₁)
    linarith [hE_R hu.1]
  have hftc : E s - E tₘ - ((s - tₘ : ℝ) : ℂ) * deriv E tₘ =
      ∫ u in tₘ..s, ((s - u : ℝ) : ℂ) * deriv (deriv E) u := by
    have hΦ_d : ∀ u ∈ uIcc tₘ s, HasDerivAt (fun v ↦ E v + ((s - v : ℝ) : ℂ) * deriv E v)
        (((s - u : ℝ) : ℂ) * deriv (deriv E) u) u := fun u hu ↦ by
      have hu0 : 0 < u := hR0.trans_le (huIcc_sub hu).1
      exact ((hE_d1 hu0).add ((by simpa using ((hasDerivAt_id' u).const_sub s).ofReal_comp :
        HasDerivAt (fun v : ℝ ↦ ((s - v : ℝ) : ℂ)) (-1 : ℂ) u).mul
        (hE_d2 hu0).1)).congr_deriv (by ring)
    have hΦ_i : ContinuousOn (fun u ↦ ((s - u : ℝ) : ℂ) * deriv (deriv E) u) (uIcc tₘ s) :=
      ContinuousOn.mul (by fun_prop) fun u hu ↦ by
        have hu0 : 0 < u := hR0.trans_le (huIcc_sub hu).1
        have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu0.ne'
        refine ((continuousAt_congr ((eventually_gt_nhds hu0).mono fun _ hv ↦
          ((hE_d2 hv).2).symm)).mp (((hE_d1 hu0).continuousAt.neg.sub
          ((continuous_ofReal.continuousAt.inv₀ huc).mul (hE_d2 hu0).1.continuousAt)).sub
          (((continuousAt_const.mul (continuous_ofReal.continuousAt.pow 2)).inv₀
            (mul_ne_zero (by norm_num) (pow_ne_zero 2 huc))).mul
              (deriv_hankelLeadZero hu0).continuousAt))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_d hΦ_i.intervalIntegrable]
    simp
    ring
  have hint_bd : ‖∫ u in tₘ..s, ((s - u : ℝ) : ℂ) * deriv (deriv E) u‖ ≤
      (1 / 4) * ((C₀ + C₁) * R ^ (-(3 / 2 : ℝ)) + (1 / 2) * M) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := tₘ) (b := s)
      (f := fun u ↦ ((s - u : ℝ) : ℂ) * deriv (deriv E) u)
      (C := (1 / 2) * ((C₀ + C₁) * R ^ (-(3 / 2 : ℝ)) + (1 / 2) * M)) fun u hu ↦ by
        have hsu : |s - u| ≤ 1 / 2 := by
          rcases le_total tₘ s with h | h
          · rw [uIoc_of_le h, mem_Ioc] at hu
            rw [abs_of_nonneg (by linarith)]
            linarith [le_abs_self (s - tₘ)]
          · rw [uIoc_comm, uIoc_of_le h, mem_Ioc] at hu
            rw [abs_of_nonpos (by linarith)]
            linarith [neg_le_abs (s - tₘ)]
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul hsu (hd2_bd u (huIcc_sub (uIoc_subset_uIcc hu)))
          (norm_nonneg _) (by norm_num)
    rw [hst_abs] at hle
    linarith
  have hM_half : (1 / 2) * M ≤ 2 * C₀ * R ^ (-(3 / 2 : ℝ)) +
      (1 / 4) * ((C₀ + C₁) * R ^ (-(3 / 2 : ℝ)) + (1 / 2) * M) := by
    have htri : ‖((s - tₘ : ℝ) : ℂ) * deriv E tₘ‖ ≤
        ‖E s‖ + ‖E tₘ‖ + ‖E s - E tₘ - ((s - tₘ : ℝ) : ℂ) * deriv E tₘ‖ :=
      (by ring_nf : ‖((s - tₘ : ℝ) : ℂ) * deriv E tₘ‖ =
        ‖(E s - E tₘ) - (E s - E tₘ - ((s - tₘ : ℝ) : ℂ) * deriv E tₘ)‖) ▸
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [norm_mul, norm_real, Real.norm_eq_abs, hst_abs, hftc] at htri
    linarith [hE_R hs_mem.1, hE_R htₘ_mem.1]
  have hdE_R : ‖deriv E R‖ ≤ ((18 * C₀ + 2 * C₁) / 3) * R ^ (-(3 / 2 : ℝ)) :=
    (htₘ_max (left_mem_Icc.mpr (by linarith))).trans (by linarith)
  have hdecomp : deriv (hankelH1Int 0) R - I * hankelH1Int 0 R =
      deriv E R - I * E R - (2 * (R : ℂ))⁻¹ * hankelLeadZero R := by
    change _ = deriv (fun x ↦ hankelH1Int 0 x - hankelLeadZero x) R - I * E R - _
    rw [deriv_fun_sub ((contDiffAt_hankelH1Int 0 hR0).differentiableAt (by simp))
      (deriv_hankelLeadZero hR0).differentiableAt, (deriv_hankelLeadZero hR0).deriv]
    dsimp [E]
    ring
  have hlead_R : ‖(2 * (R : ℂ))⁻¹ * hankelLeadZero R‖ =
      (Real.sqrt (2 / Real.pi) / 2) * R ^ (-(3 / 2 : ℝ)) := by
    rw [norm_mul, norm_inv, norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg hR0.le,
      norm_hankelLeadZero_of_pos hR0, show (Real.sqrt (2 / Real.pi) / 2) * R ^ (-(3 / 2 : ℝ)) =
        (Real.sqrt (2 / Real.pi) / 2) * (R ^ (-1 : ℝ) * R ^ (-(1 / 2 : ℝ))) by
        rw [← Real.rpow_add hR0]; norm_num, Real.rpow_neg_one]
    ring
  rw [hdecomp]
  have htri1 := norm_sub_le (deriv E R - I * E R) ((2 * (R : ℂ))⁻¹ * hankelLeadZero R)
  have htri2 := norm_sub_le (deriv E R) (I * E R)
  rw [norm_mul, norm_I, one_mul] at htri2
  linarith [hE_R le_rfl]

/-- **Incoming Sommerfeld radial-derivative remainder for `Complex.hankelH2Int 0`**:
there exists `C ≥ 0` such that for all `x ≥ 2`,
`‖deriv (hankelH2Int 0) x + I * hankelH2Int 0 x‖ ≤ C * x ^ (-(3 / 2 : ℝ))`. -/
theorem exists_norm_deriv_hankelH2Int_zero_add_I_mul_le :
    ∃ C ≥ 0, ∀ x : ℝ, 2 ≤ x →
      ‖deriv (hankelH2Int 0) x + I * hankelH2Int 0 x‖ ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_deriv_hankelH1Int_zero_sub_I_mul_le
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hd_conj : deriv (hankelH2Int 0) x = star (deriv (hankelH1Int 0) x) :=
    (((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      ((contDiffAt_hankelH1Int 0 hx0).differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq
      (.of_forall fun y ↦ (star_hankelH1Int 0 y).symm)).deriv
  rw [hd_conj, ← star_hankelH1Int, show star (deriv (hankelH1Int 0) x) + I * star (hankelH1Int 0 x)
    = star (deriv (hankelH1Int 0) x - I * hankelH1Int 0 x) by simp, norm_star]
  exact hbd x hx

end Complex

/-! ### Section 2: 2D Outgoing Helmholtz Convolution Potential -/

namespace TemperedDistribution

private def hankelWeight (r : ℝ) : ℝ :=
  1 + ‖Complex.hankelH1Int 0 r‖ + ‖deriv (Complex.hankelH1Int 0) r‖

private lemma hankelWeight_one_le (r : ℝ) : 1 ≤ hankelWeight r := by
  dsimp [hankelWeight]
  linarith [norm_nonneg (Complex.hankelH1Int 0 r), norm_nonneg (deriv (Complex.hankelH1Int 0) r)]

private lemma integrable_inv_one_add_cube_mul_hankelWeight :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖z‖) ^ (-3 : ℝ) * hankelWeight ‖z‖) := by
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    Complex.tendsto_mul_hankelH1Int_zero_nhdsGT_zero 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, hbd₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    Complex.tendsto_mul_deriv_hankelH1Int_zero_nhdsGT_zero 1 zero_lt_one
  let δ₀ : ℝ := min (min δ₁ δ₂) 1
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) zero_lt_one
  obtain ⟨rm, _, hrm⟩ := isCompact_Icc.exists_isMaxOn
    (⟨δ₀, left_mem_Icc.mpr (min_le_right _ _)⟩ : (Icc δ₀ 1).Nonempty) (continuousOn_id.mul <|
      ContinuousOn.add (fun r hr ↦ (Complex.contDiffAt_hankelH1Int 0
        (hδ₀.trans_le hr.1)).continuousAt.norm.continuousWithinAt)
        (fun r hr ↦ (((Complex.contDiffAt_hankelH1Int 0 (hδ₀.trans_le hr.1)).derivWithin (m := 1)
          (by simp)).differentiableAt one_ne_zero).continuousAt.norm.continuousWithinAt))
  obtain ⟨CH0, hCH0, hH0⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 0
  obtain ⟨CH1, hCH1, hH1⟩ := Complex.exists_norm_hankelH1Int_le_rpow_neg_half 1
  let M : ℝ := max (max (2 + 2 / Real.pi)
    (rm * (‖Complex.hankelH1Int 0 rm‖ + ‖deriv (Complex.hankelH1Int 0) rm‖))) (CH0 + CH1)
  have hM : 0 < M := lt_max_of_lt_left (lt_max_of_lt_left (by positivity))
  have hbd : ∀ r : ℝ, 0 < r →
      r * (‖Complex.hankelH1Int 0 r‖ + ‖deriv (Complex.hankelH1Int 0) r‖) ≤ M * (1 + r) := by
    intro r hr
    by_cases hr1 : r ≤ 1
    · suffices r * (‖Complex.hankelH1Int 0 r‖ + ‖deriv (Complex.hankelH1Int 0) r‖) ≤ M from
        this.trans (le_mul_of_one_le_right hM.le (by linarith))
      by_cases hrδ : r < δ₀
      · have hd1 : r * ‖Complex.hankelH1Int 0 r‖ < 1 := by
          simpa [dist_zero_right, Real.dist_eq, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr.le] using hbd₁ hr (by
              simpa [Real.dist_eq, abs_of_pos hr] using
                hrδ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hd2 : ‖(r : ℂ) * deriv (Complex.hankelH1Int 0) r - 2 * Complex.I / (Real.pi : ℂ)‖ <
            1 := by
          simpa [dist_eq_norm] using hbd₂ hr (by
            simpa [Real.dist_eq, abs_of_pos hr] using
              hrδ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        have htri := (norm_sub_norm_le ((r : ℂ) * deriv (Complex.hankelH1Int 0) r)
          (2 * Complex.I / (Real.pi : ℂ))).trans hd2.le
        simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat, Complex.norm_I, mul_one] at htri
        linarith [le_max_left (2 + 2 / Real.pi)
          (rm * (‖Complex.hankelH1Int 0 rm‖ + ‖deriv (Complex.hankelH1Int 0) rm‖)),
          le_max_left (max (2 + 2 / Real.pi)
          (rm * (‖Complex.hankelH1Int 0 rm‖ + ‖deriv (Complex.hankelH1Int 0) rm‖))) (CH0 + CH1)]
      · exact (hrm ⟨not_lt.mp hrδ, hr1⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    · push Not at hr1
      have h0_le : ‖Complex.hankelH1Int 0 r‖ ≤ CH0 := (hH0 r hr1.le).trans
        (mul_le_of_le_one_right hCH0.le (Real.rpow_le_one_of_one_le_of_nonpos hr1.le (by norm_num)))
      have h1_le : ‖deriv (Complex.hankelH1Int 0) r‖ ≤ CH1 := by
        rw [show deriv (Complex.hankelH1Int 0) r = -Complex.hankelH1Int 1 r by
          simpa using Complex.deriv_hankelH1Int 0 hr, norm_neg]
        exact (hH1 r hr1.le).trans
          (mul_le_of_le_one_right hCH1.le
            (Real.rpow_le_one_of_one_le_of_nonpos hr1.le (by norm_num)))
      exact (mul_le_mul_of_nonneg_left ((add_le_add h0_le h1_le).trans (le_max_right _ _))
        hr.le).trans (by rw [mul_comm r M]; exact mul_le_mul_of_nonneg_left (by linarith) hM.le)
  have hint_r : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg
      (((continuousAt_id.const_add (1 : ℝ)).inv₀ (by norm_num)).neg.continuousWithinAt)
      (fun r (hr : 0 < r) ↦ by
        have h1 : 0 < 1 + r := by linarith
        refine (((hasDerivAt_id' r).const_add 1).inv h1.ne').neg.congr_deriv ?_
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast]
        ring) (fun r hr ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp hr]) _)
      (by simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop tendsto_id)).neg :
        Tendsto (fun r : ℝ ↦ -(1 + r)⁻¹) atTop (𝓝 0))
  have hpol : IntegrableOn (fun p : ℝ × ℝ ↦ (1 + p.1) ^ (-2 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    change Integrable _ _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hint_r.mul_prod (integrableOn_const (μ := volume)
      (s := Ioo (-Real.pi) Real.pi) (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
  rw [integrable_polar_euclideanFinTwo_iff]
  have hm_rad : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖z‖) ^ (-3 : ℝ) * hankelWeight ‖z‖) :=
    measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) fun z hz ↦ by
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      exact (((continuous_const.add continuous_norm).continuousAt.rpow continuousAt_const
        (Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z)).ne')).mul
        ((continuousAt_const.add ((Complex.contDiffAt_hankelH1Int 0 hzn).continuousAt.norm.comp
          continuous_norm.continuousAt)).add
          ((((Complex.contDiffAt_hankelH1Int 0 hzn).derivWithin (m := 1) (by simp)).differentiableAt
            one_ne_zero).continuousAt.norm.comp continuous_norm.continuousAt))).continuousWithinAt
  refine (hpol.const_mul (1 + M)).mono'
    (measurable_fst.smul (hm_rad.comp measurable_polarVec2D)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hp1 : 0 < p.1 := hp.1
  have h1r : 0 < 1 + p.1 := by linarith
  have hw : p.1 * hankelWeight p.1 ≤ (1 + M) * (1 + p.1) := by
    dsimp [hankelWeight]
    nlinarith [hbd p.1 hp1]
  rw [norm_smul, Real.norm_of_nonneg hp1.le, norm_polarVec2D_of_nonneg hp1.le,
    Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith [hankelWeight_one_le p.1]))]
  calc p.1 * ((1 + p.1) ^ (-3 : ℝ) * hankelWeight p.1)
      = (p.1 * hankelWeight p.1) * (1 + p.1) ^ (-3 : ℝ) := by ring
    _ ≤ ((1 + M) * (1 + p.1) ^ (1 : ℝ)) * (1 + p.1) ^ (-3 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hw (by positivity)
    _ = (1 + M) * (1 + p.1) ^ (-2 : ℝ) := by rw [mul_assoc, ← Real.rpow_add h1r]; norm_num

private def schwartzReflTranslate (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv h).compSubConstCLM ℂ x

private lemma schwartzReflTranslate_apply (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x z : EuclideanSpace ℝ (Fin 2)) : schwartzReflTranslate h x z = h (x - z) := by
  simp [schwartzReflTranslate, neg_sub]

/-- Convolution of a planar Schwartz function `h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)` with the 2D
outgoing Helmholtz fundamental solution `helmholtzFundSol2D`. -/
def helmholtzConv2D (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ z : EuclideanSpace ℝ (Fin 2), h (x - z) * helmholtzFundSol2D z

/-- Definitional unfolding of `helmholtzConv2D`. -/
lemma helmholtzConv2D_def (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzConv2D h x =
      ∫ z : EuclideanSpace ℝ (Fin 2), h (x - z) * helmholtzFundSol2D z := by rfl

private lemma schwartz_seminorm0_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 𝓢(E, ℂ)) (w : E) : ‖h w‖ ≤ SchwartzMap.seminorm ℂ 0 0 h := by
  simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 h w

private lemma schwartz_five_decay (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (w : EuclideanSpace ℝ (Fin 2)) :
    let S₅ : ℝ := 32 * (SchwartzMap.seminorm ℂ 0 0 h + SchwartzMap.seminorm ℂ 5 0 h)
    ‖h w‖ ≤ S₅ * (1 + ‖w‖) ^ (-3 : ℝ) ∧ (1 + ‖w‖) ^ 2 * ‖h w‖ ≤ S₅ * (1 + ‖w‖) ^ (-3 : ℝ) ∧
      (1 + ‖w‖) ^ 5 * ‖h w‖ ≤ S₅ := by
  intro S₅
  have h5 : ‖w‖ ^ 5 * ‖h w‖ ≤ SchwartzMap.seminorm ℂ 5 0 h := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 5 0 h w
  have h1w : 0 < 1 + ‖w‖ := by positivity
  have hpoly : (1 + ‖w‖) ^ 5 ≤ 32 * (1 + ‖w‖ ^ 5) := by
    by_cases hw1 : ‖w‖ ≤ 1
    · calc (1 + ‖w‖) ^ 5 ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ h1w.le (by linarith) 5
        _ ≤ 32 * (1 + ‖w‖ ^ 5) := by nlinarith [pow_nonneg (norm_nonneg w) 5]
    · have h2 : 1 + ‖w‖ ≤ 2 * ‖w‖ := by linarith
      exact (pow_le_pow_left₀ h1w.le h2 5).trans (by rw [mul_pow]; nlinarith [pow_pos h1w 5])
  have h5_tot : (1 + ‖w‖) ^ 5 * ‖h w‖ ≤ S₅ :=
    (mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)).trans
      (by dsimp [S₅]; linarith [schwartz_seminorm0_le h w])
  have h2_tot : (1 + ‖w‖) ^ 2 * ‖h w‖ ≤ S₅ * (1 + ‖w‖) ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1w.le, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1w 3)]
    linarith [show (1 + ‖w‖) ^ 2 * ‖h w‖ * (1 + ‖w‖) ^ 3 = (1 + ‖w‖) ^ 5 * ‖h w‖ by ring]
  exact ⟨(le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [norm_nonneg w])).trans h2_tot,
    h2_tot, h5_tot⟩

private lemma inner_planarBasis (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪Elasticity.planarBasis i, v⟫_ℝ = v i := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma norm_helmholtzFundSol2D_le_hankelWeight (z : EuclideanSpace ℝ (Fin 2)) :
    ‖helmholtzFundSol2D z‖ ≤ hankelWeight ‖z‖ := by
  rw [helmholtzFundSol2D_def, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
  dsimp [hankelWeight]
  linarith [norm_nonneg (Complex.hankelH1Int 0 ‖z‖),
    norm_nonneg (deriv (Complex.hankelH1Int 0) ‖z‖)]

private lemma hasFDerivAt_helmholtzConv2D (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (helmholtzConv2D h)
      ((innerSL ℝ (Elasticity.planarBasis 0)).smulRight
          (helmholtzConv2D (∂_{Elasticity.planarBasis 0} h) x₀) +
        (innerSL ℝ (Elasticity.planarBasis 1)).smulRight
          (helmholtzConv2D (∂_{Elasticity.planarBasis 1} h) x₀)) x₀ := by
  let L₀ := innerSL ℝ (Elasticity.planarBasis 0)
  let L₁ := innerSL ℝ (Elasticity.planarBasis 1)
  let h₀ := ∂_{Elasticity.planarBasis 0} h
  let h₁ := ∂_{Elasticity.planarBasis 1} h
  let S : ℝ := 32 * (SchwartzMap.seminorm ℂ 0 0 h₀ + SchwartzMap.seminorm ℂ 5 0 h₀) +
    32 * (SchwartzMap.seminorm ℂ 0 0 h₁ + SchwartzMap.seminorm ℂ 5 0 h₁)
  let K : ℝ := (2 + ‖x₀‖) ^ 3 * S
  let F' := fun x z ↦ L₀.smulRight (h₀ (x - z) * helmholtzFundSol2D z) +
    L₁.smulRight (h₁ (x - z) * helmholtzFundSol2D z)
  have hint_fn : ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)),
      Integrable (fun z ↦ φ (x - z) * helmholtzFundSol2D z) volume := fun φ x ↦ by
    simpa [schwartzReflTranslate_apply] using
      integrable_schwartz_mul_helmholtzFundSol2D (schwartzReflTranslate φ x)
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    ((StrongDual.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ
      L₀).continuous.comp_aestronglyMeasurable (hint_fn h₀ x₀).aestronglyMeasurable).add
      ((StrongDual.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) ℂ
        L₁).continuous.comp_aestronglyMeasurable (hint_fn h₁ x₀).aestronglyMeasurable)
  have hbound : ∀ᵐ z ∂volume, ∀ x ∈ ball x₀ 1,
      ‖F' x z‖ ≤ K * ((1 + ‖z‖) ^ (-3 : ℝ) * hankelWeight ‖z‖) := .of_forall fun z x hx ↦ by
    have hxz_norm : 1 + ‖z‖ ≤ (2 + ‖x₀‖) * (1 + ‖x - z‖) := by
      have h1 : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using hx
      have h2 : ‖z‖ ≤ ‖x₀ + (x - x₀)‖ + ‖x - z‖ := by
        simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (x₀ + (x - x₀)) (x - z)
      nlinarith [norm_add_le x₀ (x - x₀), norm_nonneg x₀, norm_nonneg (x - z)]
    have hrpow : (1 + ‖x - z‖) ^ (-3 : ℝ) ≤ (2 + ‖x₀‖) ^ 3 * (1 + ‖z‖) ^ (-3 : ℝ) := by
      have h1 : 0 < 1 + ‖z‖ := by positivity
      have h2 : 0 < 1 + ‖x - z‖ := by positivity
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_neg h2.le,
        Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv,
        inv_le_iff_one_le_mul₀ (pow_pos h2 3), div_mul_eq_mul_div, one_le_div (pow_pos h1 3),
        ← mul_pow]
      exact pow_le_pow_left₀ h1.le hxz_norm 3
    have hop : ‖F' x z‖ ≤ (‖h₀ (x - z)‖ + ‖h₁ (x - z)‖) * ‖helmholtzFundSol2D z‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        simp only [F', add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          inner_planarBasis, L₀, L₁]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul, Real.norm_eq_abs]
        have t1 := mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 0)
          (norm_nonneg (h₀ (x - z) * helmholtzFundSol2D z))
        have t2 := mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 1)
          (norm_nonneg (h₁ (x - z) * helmholtzFundSol2D z))
        simp only [norm_mul, Real.norm_eq_abs] at t1 t2 ⊢
        linarith
    have hS_bd : ‖h₀ (x - z)‖ + ‖h₁ (x - z)‖ ≤ S * (1 + ‖x - z‖) ^ (-3 : ℝ) := by
      dsimp [S]
      linarith [(schwartz_five_decay h₀ (x - z)).1, (schwartz_five_decay h₁ (x - z)).1]
    exact (hop.trans (mul_le_mul hS_bd (norm_helmholtzFundSol2D_le_hankelWeight z)
      (norm_nonneg _) (by positivity))).trans <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
        (by linarith [hankelWeight_one_le ‖z‖])).trans_eq (by dsimp [K]; ring)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    (.of_forall fun x ↦ (hint_fn h x).aestronglyMeasurable) (hint_fn h x₀) hF'_meas hbound
    (integrable_inv_one_add_cube_mul_hankelWeight.const_mul K) (.of_forall fun z x _ ↦
      ((((h.smooth ⊤).differentiable (by simp) (x - z)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const z)).mul_const (helmholtzFundSol2D z)).congr_fderiv <| by
          ext v
          have hv : v = v 0 • Elasticity.planarBasis 0 + v 1 • Elasticity.planarBasis 1 :=
            Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)
          simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.smulRight_apply, add_apply,
            innerSL_apply_apply, inner_planarBasis, Complex.real_smul, h₀, h₁, F', L₀, L₁]
          conv_lhs => rw [hv]
          simp only [map_add, map_smul, smul_apply, smul_eq_mul, Complex.real_smul,
            SchwartzMap.lineDerivOp_apply_eq_fderiv]
          ring)
  refine hmain.congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.integral_apply]
  · simp only [F', add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_planarBasis, Complex.real_smul, L₀, L₁]
    rw [integral_add ((hint_fn h₀ x₀).const_mul _) ((hint_fn h₁ x₀).const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  · exact (integrable_inv_one_add_cube_mul_hankelWeight.const_mul K).mono' hF'_meas
      (hbound.mono fun _ hz ↦ hz x₀ (mem_ball_self zero_lt_one))

private lemma planarPartial_helmholtzConv2D (j : Fin 2) (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j (helmholtzConv2D h) x =
      helmholtzConv2D (∂_{Elasticity.planarBasis j} h) x := by
  rw [(hasFDerivAt_helmholtzConv2D h x).planarPartial j]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_planarBasis]
  fin_cases j <;> simp

private lemma contDiff2_of_fderiv_split {I : Type*} (F : I → EuclideanSpace ℝ (Fin 2) → ℂ)
    (D₀ D₁ : I → I)
    (hf : ∀ i x, HasFDerivAt (F i) ((innerSL ℝ (Elasticity.planarBasis 0)).smulRight (F (D₀ i) x) +
      (innerSL ℝ (Elasticity.planarBasis 1)).smulRight (F (D₁ i) x)) x) (i : I) :
    ContDiff ℝ 2 (F i) := by
  have hd : ∀ j, Differentiable ℝ (F j) := fun j x ↦ (hf j x).differentiableAt
  have hfe : ∀ j v x, fderiv ℝ (F j) x v = v 0 • F (D₀ j) x + v 1 • F (D₁ j) x := fun j v x ↦ by
    rw [(hf j x).fderiv]
    simp [inner_planarBasis]
  have hc1 : ∀ j, ContDiff ℝ 1 (F j) := fun j ↦
    (contDiff_succ_iff_fderiv_apply (n := (0 : ℕ∞ω))).mpr ⟨hd j, by simp, fun v ↦ by
      rw [funext (hfe j v), contDiff_zero]
      exact ((hd _).continuous.const_smul (v 0)).add ((hd _).continuous.const_smul (v 1))⟩
  exact (contDiff_succ_iff_fderiv_apply (n := (1 : ℕ∞ω))).mpr ⟨hd i, by simp, fun v ↦ by
    rw [funext (hfe i v)]
    exact ((hc1 _).const_smul (v 0)).add ((hc1 _).const_smul (v 1))⟩

/-- `helmholtzConv2D h` is `C^2` everywhere on `ℝ²`. -/
theorem contDiff_helmholtzConv2D (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ContDiff ℝ 2 (helmholtzConv2D h) :=
  contDiff2_of_fderiv_split helmholtzConv2D (∂_{Elasticity.planarBasis 0} ·)
    (∂_{Elasticity.planarBasis 1} ·) hasFDerivAt_helmholtzConv2D h

private lemma lineDerivOp_schwartzReflTranslate (x v : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∂_{v} (schwartzReflTranslate φ x) = -schwartzReflTranslate (∂_{v} φ) x := by
  ext z
  simp only [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, schwartzReflTranslate_apply,
    show (schwartzReflTranslate φ x : EuclideanSpace ℝ (Fin 2) → ℂ) =
      (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ fun y ↦ x - y from
      funext (schwartzReflTranslate_apply φ x)]
  rw [(((φ.smooth ⊤).differentiable (by simp) (x - z)).hasFDerivAt.comp z
    ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))).fderiv]
  simp

/-- Inhomogeneous Helmholtz PDE `Δ(helmholtzConv2D h) + helmholtzConv2D h = -h` everywhere on
`ℝ²`. -/
theorem planarScalarLaplacian_helmholtzConv2D_add (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (helmholtzConv2D h) x + helmholtzConv2D h x = -h x := by
  have hint_fn : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      Integrable (fun z ↦ φ (x - z) * helmholtzFundSol2D z) volume := fun φ ↦ by
    simpa [schwartzReflTranslate_apply] using
      integrable_schwartz_mul_helmholtzFundSol2D (schwartzReflTranslate φ x)
  have hb : ∀ i : Fin 2, EuclideanSpace.basisFun (Fin 2) ℝ i = Elasticity.planarBasis i :=
    fun i ↦ by simp [EuclideanSpace.basisFun_apply, Elasticity.planarBasis_def]
  have hline_neg : ∀ (v : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)),
      ∂_{v} (-φ) = -∂_{v} φ := fun v φ ↦ by ext w; simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hlap_conv :
      Elasticity.planarScalarLaplacian (helmholtzConv2D h) x = helmholtzConv2D (Δ h) x := by
    rw [Elasticity.planarScalarLaplacian_def, funext (planarPartial_helmholtzConv2D 0 h),
      planarPartial_helmholtzConv2D, funext (planarPartial_helmholtzConv2D 1 h),
      planarPartial_helmholtzConv2D,
      SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ) h, Fin.sum_univ_two]
    simp only [hb, helmholtzConv2D_def, add_apply, add_mul]
    exact (integral_add (hint_fn _) (hint_fn _)).symm
  let φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := schwartzReflTranslate h x
  have hlap_φ : ∀ z, Δ φ z = (Δ h) (x - z) := fun z ↦ by
    rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ) φ,
      SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ) h, Fin.sum_univ_two,
      Fin.sum_univ_two]
    dsimp [φ]
    simp only [hb, add_apply, lineDerivOp_schwartzReflTranslate, hline_neg,
      schwartzReflTranslate_apply, neg_neg]
  have hpde := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) ↦ T φ)
    neg_laplacian_sub_helmholtzFundSol2DTempered
  simp only [sub_apply, neg_apply, laplacian_apply_apply, helmholtzFundSol2DTempered_apply,
    TemperedDistribution.delta_apply] at hpde
  rw [hlap_conv, show helmholtzConv2D (Δ h) x = ∫ z, Δ φ z * helmholtzFundSol2D z from
      (helmholtzConv2D_def (Δ h) x).trans
        (integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [hlap_φ z])),
    show helmholtzConv2D h x = ∫ z, φ z * helmholtzFundSol2D z from
      (helmholtzConv2D_def h x).trans
        (integral_congr_ae (.of_forall fun z ↦ by dsimp [φ]; rw [schwartzReflTranslate_apply])),
    ← (by simp [φ, schwartzReflTranslate_apply] : φ 0 = h x)]
  linear_combination -hpde

private lemma hasFDerivAt_helmholtzFundSol2D {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    HasFDerivAt helmholtzFundSol2D ((‖z‖⁻¹ • innerSL ℝ z).smulRight
      ((Complex.I / 4) * deriv (Complex.hankelH1Int 0) ‖z‖)) z := by
  change HasFDerivAt ((fun r : ℝ ↦ (Complex.I / 4) * Complex.hankelH1Int 0 r) ∘ norm) _ z
  exact (((((Complex.contDiffAt_hankelH1Int 0 (norm_pos_iff.mpr hz)).differentiableAt
    (by simp)).hasDerivAt).const_mul _).hasFDerivAt.comp z
    (TauCeti.hasFDerivAt_norm_of_ne hz)).congr_fderiv (by ext v; simp [mul_assoc])

private lemma planarPartial_helmholtzFundSol2D_of_ne_zero (j : Fin 2)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    Elasticity.planarPartial j helmholtzFundSol2D z =
      ((‖z‖⁻¹ * z j : ℝ) : ℂ) * ((Complex.I / 4) * deriv (Complex.hankelH1Int 0) ‖z‖) := by
  rw [(hasFDerivAt_helmholtzFundSol2D hz).planarPartial j]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    Complex.real_smul, smul_eq_mul]
  rw [real_inner_comm, inner_planarBasis]

private lemma integrable_schwartz_mul_planarPartial_helmholtzFundSol2D (j : Fin 2)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      φ z * Elasticity.planarPartial j helmholtzFundSol2D z) := by
  let S : ℝ := 32 * (SchwartzMap.seminorm ℂ 0 0 φ + SchwartzMap.seminorm ℂ 5 0 φ)
  have hm : Measurable (Elasticity.planarPartial j helmholtzFundSol2D) :=
    measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin 2)) fun z hz ↦ by
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hev := (eventually_ne_nhds hz).mono fun _ hw ↦
        planarPartial_helmholtzFundSol2D_of_ne_zero j hw
      let pr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) j
      have hd1 : ContinuousAt (fun r : ℝ ↦ deriv (Complex.hankelH1Int 0) r) ‖z‖ :=
        (((Complex.contDiffAt_hankelH1Int 0 hzn).derivWithin (m := 1) (by simp)).differentiableAt
          one_ne_zero).continuousAt
      exact ContinuousAt.continuousWithinAt <| (continuousAt_congr hev).mpr <|
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuous_norm.continuousAt.inv₀ hzn.ne').mul pr.continuous.continuousAt)).mul
          (continuousAt_const.mul (hd1.comp continuous_norm.continuousAt))
  refine (integrable_inv_one_add_cube_mul_hankelWeight.const_mul S).mono'
    (φ.continuous.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_iff.mpr (by simp : volume {z : EuclideanSpace ℝ (Fin 2) | ¬ z ≠ 0} = 0)]
    with z hz
  rw [norm_mul, planarPartial_helmholtzFundSol2D_of_ne_zero j hz, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_inv, abs_norm]
  have hdir : ‖z‖⁻¹ * |z j| ≤ 1 := by
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hz), mul_one]
    exact PiLp.norm_apply_le z j
  have hder : ‖(Complex.I / 4) * deriv (Complex.hankelH1Int 0) ‖z‖‖ ≤ hankelWeight ‖z‖ := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    dsimp [hankelWeight]
    linarith [norm_nonneg (Complex.hankelH1Int 0 ‖z‖),
      norm_nonneg (deriv (Complex.hankelH1Int 0) ‖z‖)]
  exact (mul_le_mul (schwartz_five_decay φ z).1
    (mul_le_mul hdir hder (norm_nonneg _) zero_le_one) (by positivity) (by positivity)).trans_eq
    (by ring)

private def prodMeasurableEquivFinTwo : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma measurePreserving_prodMeasurableEquivFinTwo :
    MeasurePreserving prodMeasurableEquivFinTwo volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans
    (PiLp.volume_preserving_toLp (Fin 2))

private lemma planarPartial_helmholtzConv2D_eq_integral_planarPartial (j : Fin 2)
    (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarPartial j (helmholtzConv2D h) x =
      ∫ z : EuclideanSpace ℝ (Fin 2),
        h (x - z) * Elasticity.planarPartial j helmholtzFundSol2D z := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := schwartzReflTranslate h x
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦
    (∂_{Elasticity.planarBasis j} φ) z * helmholtzFundSol2D z +
      φ z * Elasticity.planarPartial j helmholtzFundSol2D z
  have hΨ_int : Integrable Ψ volume := (integrable_schwartz_mul_helmholtzFundSol2D _).add
    (integrable_schwartz_mul_planarPartial_helmholtzFundSol2D j φ)
  have hmp := measurePreserving_prodMeasurableEquivFinTwo
  have hpe : ∀ p : ℝ × ℝ, prodMeasurableEquivFinTwo p = Elasticity.planarRealVecMk p.1 p.2 :=
    fun p ↦ by ext i; fin_cases i <;> rfl
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ Ψ (Elasticity.planarRealVecMk p.1 p.2)) volume := by
    simpa [Function.comp_def, hpe] using
      (hmp.integrable_comp_emb prodMeasurableEquivFinTwo.measurableEmbedding).mpr hΨ_int
  obtain ⟨CH, hCH, hH_bd⟩ := exists_norm_helmholtzFundSol2D_le_rpow_neg_half
  have hslice : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
      (∀ s : ℝ, γ s ≠ 0) → (∀ s : ℝ, HasDerivAt γ v s) → (∀ s : ℝ, |s| ≤ ‖γ s‖) →
      Integrable (fun s : ℝ ↦ Ψ (γ s)) volume → (∀ s : ℝ, Ψ (γ s) =
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (γ s) v * helmholtzFundSol2D (γ s) +
        φ (γ s) * fderiv ℝ helmholtzFundSol2D (γ s) v) → ∫ s : ℝ, Ψ (γ s) = 0 :=
    fun γ v hne hγ_d hγ_n hint hΨ_eq ↦ by
      let S₁ : ℝ := SchwartzMap.seminorm ℂ 1 0 φ
      have hbd : ∀ {s : ℝ}, 1 ≤ |s| → ‖φ (γ s) * helmholtzFundSol2D (γ s)‖ ≤ (S₁ * CH) * |s|⁻¹ :=
        fun {s} hs ↦ by
          have hφ1 : ‖γ s‖ * ‖φ (γ s)‖ ≤ S₁ := by
            simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 1 0 φ (γ s)
          have hφ_le : ‖φ (γ s)‖ ≤ S₁ * |s|⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ (zero_lt_one.trans_le hs)]
            exact (mul_le_mul_of_nonneg_left (hγ_n s) (norm_nonneg _)).trans
              (by rwa [mul_comm] at hφ1)
          have hΦ_le : ‖helmholtzFundSol2D (γ s)‖ ≤ CH := (hH_bd (γ s) (hs.trans (hγ_n s))).trans
            (mul_le_of_le_one_right hCH.le
              (Real.rpow_le_one_of_one_le_of_nonpos (hs.trans (hγ_n s)) (by norm_num)))
          rw [norm_mul]
          exact (mul_le_mul hφ_le hΦ_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hbot : Tendsto (fun s : ℝ ↦ φ (γ s) * helmholtzFundSol2D (γ s)) atBot (𝓝 0) :=
        squeeze_zero_norm' (a := fun s : ℝ ↦ (S₁ * CH) * (-s)⁻¹)
          ((eventually_le_atBot (-1 : ℝ)).mono fun s hs ↦ by
            have h1 := hbd (by linarith [neg_le_abs s]); rwa [abs_of_nonpos (by linarith)] at h1)
          (by simpa using (tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop).const_mul (S₁ * CH))
      have htop : Tendsto (fun s : ℝ ↦ φ (γ s) * helmholtzFundSol2D (γ s)) atTop (𝓝 0) :=
        squeeze_zero_norm' (a := fun s : ℝ ↦ (S₁ * CH) * s⁻¹)
          ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦ by
            have h1 := hbd (by linarith [le_abs_self s]); rwa [abs_of_nonneg (by linarith)] at h1)
          (by simpa using tendsto_inv_atTop_zero.const_mul (S₁ * CH))
      have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ φ (γ u) * helmholtzFundSol2D (γ u)) (Ψ (γ s)) s :=
        fun s ↦ ((((φ.smooth ⊤).differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s
          (hγ_d s)).mul ((hasFDerivAt_helmholtzFundSol2D (hne s)).comp_hasDerivAt s
            (hγ_d s))).congr_deriv
              (by rw [hΨ_eq s]; simp [(hasFDerivAt_helmholtzFundSol2D (hne s)).fderiv])
      rw [integral_of_hasDerivAt_of_tendsto hd hint hbot htop, sub_self]
  have hibp : ∫ z : EuclideanSpace ℝ (Fin 2), Ψ z = 0 := by
    rw [← hmp.integral_comp prodMeasurableEquivFinTwo.measurableEmbedding Ψ]
    simp only [hpe]
    rw [Measure.volume_eq_prod]
    fin_cases j
    · rw [MeasureTheory.integral_prod_symm _ hprod_int]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hprod_int.prod_left_ae,
        ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ 0} = 0)] with t ht_int ht0
      refine hslice (fun s ↦ Elasticity.planarRealVecMk s t) (Elasticity.planarBasis 0)
        (fun s h0 ↦ ht0 (by simpa using congr_arg (fun v ↦ v 1) h0)) (fun s ↦ ?_)
        (fun s ↦ by simpa using PiLp.norm_apply_le (Elasticity.planarRealVecMk s t) 0) ht_int
        (fun s ↦ by simp [Ψ, SchwartzMap.lineDerivOp_apply_eq_fderiv, Elasticity.planarPartial_def])
      rw [show (fun s ↦ Elasticity.planarRealVecMk s t) =
        fun u ↦ u • Elasticity.planarBasis 0 + t • Elasticity.planarBasis 1 from
        funext fun u ↦ Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)]
      simpa [one_smul] using ((hasDerivAt_id' s).smul_const (Elasticity.planarBasis 0)).add_const
        (t • Elasticity.planarBasis 1)
    · rw [MeasureTheory.integral_prod _ hprod_int]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hprod_int.prod_right_ae,
        ae_iff.mpr (by simp : volume {s : ℝ | ¬ s ≠ 0} = 0)] with s hs_int hs0
      refine hslice (fun t ↦ Elasticity.planarRealVecMk s t) (Elasticity.planarBasis 1)
        (fun t h0 ↦ hs0 (by simpa using congr_arg (fun v ↦ v 0) h0)) (fun t ↦ ?_)
        (fun t ↦ by simpa using PiLp.norm_apply_le (Elasticity.planarRealVecMk s t) 1) hs_int
        (fun t ↦ by simp [Ψ, SchwartzMap.lineDerivOp_apply_eq_fderiv, Elasticity.planarPartial_def])
      rw [show (fun t ↦ Elasticity.planarRealVecMk s t) =
        fun u ↦ s • Elasticity.planarBasis 0 + u • Elasticity.planarBasis 1 from
        funext fun u ↦ Elasticity.euclideanRealFinTwo_ext (by simp) (by simp)]
      simpa [one_smul] using ((hasDerivAt_id' t).smul_const (Elasticity.planarBasis 1)).const_add
        (s • Elasticity.planarBasis 0)
  dsimp [Ψ] at hibp
  rw [integral_add (integrable_schwartz_mul_helmholtzFundSol2D _)
    (integrable_schwartz_mul_planarPartial_helmholtzFundSol2D j φ)] at hibp
  have heq1 : (∫ z, (∂_{Elasticity.planarBasis j} φ) z * helmholtzFundSol2D z) =
      -helmholtzConv2D (∂_{Elasticity.planarBasis j} h) x := by
    rw [helmholtzConv2D_def, ← integral_neg]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only [φ]
      rw [lineDerivOp_schwartzReflTranslate, neg_apply, schwartzReflTranslate_apply, neg_mul])
  have heq2 : (∫ z, φ z * Elasticity.planarPartial j helmholtzFundSol2D z) =
      ∫ z, h (x - z) * Elasticity.planarPartial j helmholtzFundSol2D z :=
    integral_congr_ae (.of_forall fun z ↦ by dsimp [φ]; rw [schwartzReflTranslate_apply])
  rw [heq1, heq2] at hibp
  rw [planarPartial_helmholtzConv2D]
  linear_combination -hibp

private lemma radialDerivScalar_eq_planarPartial_sum {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Elasticity.radialDerivScalar f x =
      ((‖x‖⁻¹ * x 0 : ℝ) : ℂ) * Elasticity.planarPartial 0 f x +
        ((‖x‖⁻¹ * x 1 : ℝ) : ℂ) * Elasticity.planarPartial 1 f x := by
  rw [Elasticity.radialDerivScalar_of_ne_zero f hx,
    show ‖x‖⁻¹ • x = (‖x‖⁻¹ * x 0) • Elasticity.planarBasis 0 +
      (‖x‖⁻¹ * x 1) • Elasticity.planarBasis 1 from
      Elasticity.euclideanRealFinTwo_ext (by simp) (by simp),
    map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
    ← Elasticity.planarPartial_def, ← Elasticity.planarPartial_def]

private def sommerfeldKernel2D (x z : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((‖x‖⁻¹ * x 0 : ℝ) : ℂ) * Elasticity.planarPartial 0 helmholtzFundSol2D z +
    ((‖x‖⁻¹ * x 1 : ℝ) : ℂ) * Elasticity.planarPartial 1 helmholtzFundSol2D z -
      Complex.I * helmholtzFundSol2D z

/-- Outgoing Sommerfeld radiation condition for the 2D Helmholtz convolution potential
`helmholtzConv2D h`: `Real.sqrt ‖x‖ *`
`‖Elasticity.radialDerivScalar (helmholtzConv2D h) x - Complex.I * helmholtzConv2D h x‖ → 0`
as `x` leaves compact subsets of `ℝ²`. -/
theorem tendsto_sommerfeld_helmholtzConv2D (h : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.sqrt ‖x‖ * ‖Elasticity.radialDerivScalar (helmholtzConv2D h) x -
          Complex.I * helmholtzConv2D h x‖) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := by
  obtain ⟨Csom, hCsom, hH_som⟩ := Complex.exists_norm_deriv_hankelH1Int_zero_sub_I_mul_le
  obtain ⟨CH, hCH, hH_bd⟩ := exists_norm_helmholtzFundSol2D_le_rpow_neg_half
  let S₅ : ℝ := 32 * (SchwartzMap.seminorm ℂ 0 0 h + SchwartzMap.seminorm ℂ 5 0 h)
  let B₁ : ℝ := (2 * Real.sqrt 2 * Csom + 32 * Real.sqrt 2 * CH) * S₅
  let B₂ : ℝ := 108 * S₅
  let Ctot : ℝ := (B₁ + B₂) *
    ∫ z : EuclideanSpace ℝ (Fin 2), (1 + ‖z‖) ^ (-3 : ℝ) * hankelWeight ‖z‖
  have hnear_bd : ∀ {x z : EuclideanSpace ℝ (Fin 2)}, 4 ≤ ‖x‖ → z ≠ 0 → ‖x - z‖ ≤ ‖x‖ / 2 →
      ‖sommerfeldKernel2D x z‖ ≤ (2 * Real.sqrt 2 * Csom + 32 * Real.sqrt 2 * CH) *
        (1 + ‖x - z‖) ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) := fun {x z} hx4 hz0 hnear ↦ by
    have hxn : 0 < ‖x‖ := by linarith
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzn_ge : ‖x‖ / 2 ≤ ‖z‖ := by linarith [norm_sub_norm_le x z]
    let c : ℝ := ‖x‖⁻¹ * ‖z‖⁻¹ * ⟪x, z⟫_ℝ
    have hK_alg : sommerfeldKernel2D x z = (Complex.I / 4) *
        ((deriv (Complex.hankelH1Int 0) ‖z‖ - Complex.I * Complex.hankelH1Int 0 ‖z‖) * (c : ℂ) +
          Complex.I * Complex.hankelH1Int 0 ‖z‖ * ((c - 1 : ℝ) : ℂ)) := by
      dsimp [sommerfeldKernel2D, c]
      rw [planarPartial_helmholtzFundSol2D_of_ne_zero 0 hz0,
        planarPartial_helmholtzFundSol2D_of_ne_zero 1 hz0, helmholtzFundSol2D_def,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    have hc_abs : |c| ≤ 1 := by
      dsimp [c]
      rw [abs_mul, abs_mul, abs_inv, abs_inv, abs_norm, abs_norm, mul_assoc (‖x‖⁻¹),
        inv_mul_le_iff₀ hxn, inv_mul_le_iff₀ hzn]
      nlinarith [abs_real_inner_le_norm x z]
    have hc1_abs : |c - 1| ≤ 8 * ‖x - z‖ ^ 2 / ‖x‖ ^ 2 := by
      have hnum_nn : 0 ≤ ‖x‖ * ‖z‖ - ⟪x, z⟫_ℝ := by
        linarith [(abs_le.mp (abs_real_inner_le_norm x z)).2]
      have hnum_le : ‖x‖ * ‖z‖ - ⟪x, z⟫_ℝ ≤ ‖x - z‖ ^ 2 := by
        have h2 := norm_sub_sq_real x z
        have h4 := sq_nonneg (‖x‖ - ‖z‖)
        linarith
      have hc_eq : 1 - c = (‖x‖ * ‖z‖ - ⟪x, z⟫_ℝ) / (‖x‖ * ‖z‖) := by
        dsimp [c]
        field_simp [hxn.ne', hzn.ne']
      rw [abs_sub_comm, abs_of_nonneg (by rw [hc_eq]; exact div_nonneg hnum_nn (by positivity)),
        hc_eq]
      exact (div_le_div₀ (sq_nonneg _) hnum_le (by positivity)
        (by nlinarith : ‖x‖ ^ 2 / 2 ≤ ‖x‖ * ‖z‖)).trans
        (by rw [div_div_eq_mul_div, mul_comm (‖x - z‖ ^ 2) 2]; gcongr; norm_num)
    have hz_rpow : ‖z‖ ^ (-(3 / 2 : ℝ)) ≤ (2 * Real.sqrt 2) * ‖x‖ ^ (-(3 / 2 : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) hzn_ge (by norm_num)).trans_eq <| by
        rw [div_eq_mul_inv, Real.mul_rpow hxn.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num),
          show (2 : ℝ) ^ (-(-(3 / 2 : ℝ))) = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) by norm_num,
          Real.rpow_add zero_lt_two, Real.rpow_one, Real.sqrt_eq_rpow]
        ring
    have hz_half : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) hzn_ge (by norm_num)).trans_eq <| by
        rw [div_eq_mul_inv, Real.mul_rpow hxn.le (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
        ring_nf
    have hH_norm : ‖Complex.hankelH1Int 0 ‖z‖‖ ≤ 4 * CH * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      have hb := hH_bd z (by linarith)
      rw [helmholtzFundSol2D_def, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat] at hb
      linarith
    have hsq1 : 1 ≤ (1 + ‖x - z‖) ^ 2 := by nlinarith [norm_nonneg (x - z)]
    have ht1 : ‖(deriv (Complex.hankelH1Int 0) ‖z‖ -
          Complex.I * Complex.hankelH1Int 0 ‖z‖) * (c : ℂ)‖ ≤
        (2 * Real.sqrt 2 * Csom) * (1 + ‖x - z‖) ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul (hH_som ‖z‖ (by linarith)) hc_abs (abs_nonneg _) (by positivity)
      have hpow_le : Csom * ‖z‖ ^ (-(3 / 2 : ℝ)) ≤
          2 * Real.sqrt 2 * Csom * ‖x‖ ^ (-(3 / 2 : ℝ)) :=
        by nlinarith [mul_le_mul_of_nonneg_left hz_rpow hCsom]
      have hcoeff1 : 0 ≤ 2 * Real.sqrt 2 * Csom := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq1
        (mul_nonneg hcoeff1 (Real.rpow_nonneg hxn.le (-(3 / 2 : ℝ))))]
    have ht2 : ‖Complex.I * Complex.hankelH1Int 0 ‖z‖ * ((c - 1 : ℝ) : ℂ)‖ ≤
        (32 * Real.sqrt 2 * CH) * (1 + ‖x - z‖) ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hx_pow : ‖x‖ ^ (-(1 / 2 : ℝ)) / ‖x‖ ^ 2 ≤ ‖x‖ ^ (-(3 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_neg hxn.le, ← Real.rpow_add hxn]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hc1_sq : |c - 1| ≤ 8 * (1 + ‖x - z‖) ^ 2 / ‖x‖ ^ 2 := hc1_abs.trans
        (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (x - z)]) (sq_nonneg _))
      have hstep := mul_le_mul (hH_norm.trans (mul_le_mul_of_nonneg_left hz_half (by positivity)))
        hc1_sq (abs_nonneg _) (by positivity)
      rw [show 4 * CH * (Real.sqrt 2 * ‖x‖ ^ (-(1 / 2 : ℝ))) * (8 * (1 + ‖x - z‖) ^ 2 / ‖x‖ ^ 2) =
        (32 * Real.sqrt 2 * CH) * (1 + ‖x - z‖) ^ 2 * (‖x‖ ^ (-(1 / 2 : ℝ)) / ‖x‖ ^ 2)
          by ring] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left hx_pow (by positivity))
    rw [hK_alg, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    have hsum := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hpow_nn : 0 ≤ (1 + ‖x - z‖) ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) := by positivity
    have hcoeff : 0 ≤ 2 * Real.sqrt 2 * Csom + 32 * Real.sqrt 2 * CH := by positivity
    nlinarith [div_one (1 : ℝ)]
  have hcrude : ∀ {x z : EuclideanSpace ℝ (Fin 2)}, x ≠ 0 → z ≠ 0 →
      ‖sommerfeldKernel2D x z‖ ≤ hankelWeight ‖z‖ := fun {x z} hx0 hz0 ↦ by
    have hxn := norm_pos_iff.mpr hx0
    have hzn := norm_pos_iff.mpr hz0
    have hcoord : ∀ (w : EuclideanSpace ℝ (Fin 2)) (hw : 0 < ‖w‖) (i : Fin 2),
        |‖w‖⁻¹ * w i| ≤ 1 := fun w hw i ↦ by
      rw [abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ hw, mul_one]
      exact PiLp.norm_apply_le w i
    dsimp [sommerfeldKernel2D, hankelWeight]
    rw [planarPartial_helmholtzFundSol2D_of_ne_zero 0 hz0,
      planarPartial_helmholtzFundSol2D_of_ne_zero 1 hz0, helmholtzFundSol2D_def]
    have htri : ‖((‖x‖⁻¹ * x 0 : ℝ) : ℂ) * (((‖z‖⁻¹ * z 0 : ℝ) : ℂ) *
            ((Complex.I / 4) * deriv (Complex.hankelH1Int 0) ‖z‖)) +
          ((‖x‖⁻¹ * x 1 : ℝ) : ℂ) * (((‖z‖⁻¹ * z 1 : ℝ) : ℂ) *
            ((Complex.I / 4) * deriv (Complex.hankelH1Int 0) ‖z‖)) -
          Complex.I * ((Complex.I / 4) * Complex.hankelH1Int 0 ‖z‖)‖ ≤
        1 * (1 * ((1 / 4 : ℝ) * ‖deriv (Complex.hankelH1Int 0) ‖z‖‖)) +
          1 * (1 * ((1 / 4 : ℝ) * ‖deriv (Complex.hankelH1Int 0) ‖z‖‖)) +
          1 * ((1 / 4 : ℝ) * ‖Complex.hankelH1Int 0 ‖z‖‖) := by
      refine (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, ← abs_mul] <;>
        gcongr <;> exact hcoord _ (by assumption) _
    linarith [norm_nonneg (Complex.hankelH1Int 0 ‖z‖),
      norm_nonneg (deriv (Complex.hankelH1Int 0) ‖z‖)]
  have hmain_bd : ∀ {x : EuclideanSpace ℝ (Fin 2)}, 4 ≤ ‖x‖ →
      ‖Elasticity.radialDerivScalar (helmholtzConv2D h) x - Complex.I * helmholtzConv2D h x‖ ≤
        Ctot * ‖x‖ ^ (-(3 / 2 : ℝ)) := fun {x} hx4 ↦ by
    have hxn : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hxn.ne'
    have hrad_eq : Elasticity.radialDerivScalar (helmholtzConv2D h) x -
        Complex.I * helmholtzConv2D h x = ∫ z, h (x - z) * sommerfeldKernel2D x z := by
      rw [radialDerivScalar_eq_planarPartial_sum hx0,
        planarPartial_helmholtzConv2D_eq_integral_planarPartial 0 h x,
        planarPartial_helmholtzConv2D_eq_integral_planarPartial 1 h x,
        helmholtzConv2D_def, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      have hi0 := (integrable_schwartz_mul_planarPartial_helmholtzFundSol2D 0
        (schwartzReflTranslate h x)).const_mul ((‖x‖⁻¹ * x 0 : ℝ) : ℂ)
      have hi1 := (integrable_schwartz_mul_planarPartial_helmholtzFundSol2D 1
        (schwartzReflTranslate h x)).const_mul ((‖x‖⁻¹ * x 1 : ℝ) : ℂ)
      have hi2 := (integrable_schwartz_mul_helmholtzFundSol2D
        (schwartzReflTranslate h x)).const_mul Complex.I
      simp_rw [schwartzReflTranslate_apply] at hi0 hi1 hi2
      rw [← integral_add hi0 hi1]
      exact (integral_sub (hi0.add hi1) hi2).symm.trans
        (integral_congr_ae (.of_forall fun z ↦ by simp [sommerfeldKernel2D]; ring))
    let dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
      ‖x‖ ^ (-(3 / 2 : ℝ)) * (B₁ * ((1 + ‖x - z‖) ^ (-3 : ℝ) * hankelWeight ‖x - z‖) +
        B₂ * ((1 + ‖z‖) ^ (-3 : ℝ) * hankelWeight ‖z‖))
    have hdom_int : Integrable dom volume :=
      ((integrable_inv_one_add_cube_mul_hankelWeight.comp_sub_left x).const_mul B₁ |>.add
        (integrable_inv_one_add_cube_mul_hankelWeight.const_mul B₂)).const_mul
        (‖x‖ ^ (-(3 / 2 : ℝ)))
    rw [hrad_eq]
    refine (norm_integral_le_of_norm_le hdom_int ?_).trans ?_
    · filter_upwards [ae_iff.mpr (by simp : volume {z : EuclideanSpace ℝ (Fin 2) | ¬ z ≠ 0} = 0)]
        with z hz0
      have hw1 := hankelWeight_one_le ‖x - z‖
      rw [norm_mul]
      by_cases hnear : ‖x - z‖ ≤ ‖x‖ / 2
      · have hnb := hnear_bd hx4 hz0 hnear
        have h1 := mul_le_mul_of_nonneg_left hnb (norm_nonneg (h (x - z)))
        have h2 := mul_le_mul_of_nonneg_left (schwartz_five_decay h (x - z)).2.1
          (by positivity : 0 ≤ 2 * Real.sqrt 2 * Csom + 32 * Real.sqrt 2 * CH)
        have hstep : ‖h (x - z)‖ * ‖sommerfeldKernel2D x z‖ ≤
            ‖x‖ ^ (-(3 / 2 : ℝ)) * (B₁ * ((1 + ‖x - z‖) ^ (-3 : ℝ) * 1)) := by
          dsimp [B₁]
          nlinarith [Real.rpow_pos_of_pos hxn (-(3 / 2 : ℝ))]
        refine hstep.trans <| (by gcongr : _ ≤ ‖x‖ ^ (-(3 / 2 : ℝ)) *
          (B₁ * ((1 + ‖x - z‖) ^ (-3 : ℝ) * hankelWeight ‖x - z‖))).trans ?_
        have hwt_z : 0 ≤ hankelWeight ‖z‖ := by linarith [hankelWeight_one_le ‖z‖]
        dsimp [dom]
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      · push Not at hnear
        have hz_le : 1 + ‖z‖ ≤ 3 * (1 + ‖x - z‖) := by
          have hzx : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
            have h' := norm_sub_le x (x - z)
            rwa [sub_sub_cancel] at h'
          linarith [norm_nonneg (x - z)]
        have hx_le : ‖x‖ ^ (3 / 2 : ℝ) ≤ 4 * (1 + ‖x - z‖) ^ 2 := by
          have h1 : ‖x‖ ^ (3 / 2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rw [Real.rpow_two] at h1
          nlinarith [norm_nonneg (x - z)]
        have h1z : 0 < 1 + ‖z‖ := by positivity
        have hh_far : ‖h (x - z)‖ ≤ B₂ * ‖x‖ ^ (-(3 / 2 : ℝ)) * (1 + ‖z‖) ^ (-3 : ℝ) := by
          have hprod : ‖x‖ ^ (3 / 2 : ℝ) * (1 + ‖z‖) ^ 3 * ‖h (x - z)‖ ≤ B₂ :=
            ((by gcongr : ‖x‖ ^ (3 / 2 : ℝ) * (1 + ‖z‖) ^ 3 * ‖h (x - z)‖ ≤
              (4 * (1 + ‖x - z‖) ^ 2) * (3 * (1 + ‖x - z‖)) ^ 3 * ‖h (x - z)‖).trans_eq (by ring :
                _ = 108 * ((1 + ‖x - z‖) ^ 5 * ‖h (x - z)‖))).trans
              (by dsimp [B₂]; gcongr; exact (schwartz_five_decay h (x - z)).2.2)
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1z.le, Real.rpow_natCast,
            Real.rpow_neg hxn.le, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div,
            le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hxn _) (pow_pos h1z 3))]
          linarith
        refine (mul_le_mul hh_far (hcrude hx0 hz0) (norm_nonneg _) (by positivity)).trans ?_
        rw [show (B₂ * ‖x‖ ^ (-(3 / 2 : ℝ)) * (1 + ‖z‖) ^ (-3 : ℝ)) * hankelWeight ‖z‖ =
          ‖x‖ ^ (-(3 / 2 : ℝ)) * (B₂ * ((1 + ‖z‖) ^ (-3 : ℝ) * hankelWeight ‖z‖)) by ring]
        dsimp [dom]
        gcongr
        exact le_add_of_nonneg_left (by positivity)
    · dsimp [dom]
      rw [integral_const_mul,
        integral_add ((integrable_inv_one_add_cube_mul_hankelWeight.comp_sub_left x).const_mul B₁)
          (integrable_inv_one_add_cube_mul_hankelWeight.const_mul B₂),
        integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self (fun w ↦ (1 + ‖w‖) ^ (-3 : ℝ) * hankelWeight ‖w‖) volume x]
      dsimp [Ctot]
      ring_nf
      exact le_rfl
  refine squeeze_zero_norm' (a := fun x : EuclideanSpace ℝ (Fin 2) ↦ Ctot * ‖x‖⁻¹) ?_ ?_
  · filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))).eventually
      (eventually_ge_atTop (4 : ℝ))] with x hx4
    have hxn : 0 < ‖x‖ := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left (hmain_bd hx4) (by positivity)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add hxn]; norm_num [Real.rpow_neg_one])
  · simpa using tendsto_inv_atTop_zero.comp
      (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))) |>.const_mul Ctot

end TemperedDistribution

end
