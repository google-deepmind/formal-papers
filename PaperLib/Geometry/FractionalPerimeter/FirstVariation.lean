module

public import PaperLib.Geometry.FractionalPerimeter.BallCurvature
public import PaperLib.Geometry.FractionalPerimeter.FirstVariationRegularized
public import PaperLib.Geometry.FractionalPerimeter.MeanCurvature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import PaperLib.Geometry.SmoothBoundary.Stationarity
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# First Variation of Fractional Perimeter and Nonlocal Euler–Lagrange Equation

This module proves (under standard Lean axioms) the first variation of the global fractional
`s`-perimeter `nonlocalInteraction s Ω Ωᶜ` along smooth ambient deformations, the fractional
dilation identity, and the nonlocal Euler–Lagrange equation `H_s^Ω = 0` for fractional
perimeter-stationary smooth domains in `TauCeti.PDE`.

## Main declarations

* `TauCeti.PDE.hasDerivAt_nonlocalInteraction_compl_toReal_deformation`: first variation of
  `t ↦ (nonlocalInteraction s ((fun x ↦ x + t • X x) '' Ω) ((fun x ↦ x + t • X x) '' Ω)ᶜ).toReal`
  along `Φ_t(x) = x + t • X x` (`X ∈ C¹(ℝⁿ, ℝⁿ)`) on a compact smooth-boundary domain `Ω ⊆ ℝⁿ`
  (`2 ≤ n`, `0 < s < 1`), yielding
  `∫ x, fractionalMeanCurvature s Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω`.
* `TauCeti.PDE.integral_fractionalMeanCurvature_mul_inner_self`: fractional dilation identity
  `∫ x, fractionalMeanCurvature s Ω x * ⟪x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω =`
  `((n : ℝ) - s) * (nonlocalInteraction s Ω Ωᶜ).toReal`.
* `TauCeti.PDE.IsFractionalStationaryDomain`,
  `TauCeti.PDE.isFractionalStationaryDomain_iff_fractionalMeanCurvature_eq_zero`,
  `TauCeti.PDE.not_isFractionalStationaryDomain_closedBall`,
  `TauCeti.PDE.isFractionalStationaryDomain_empty`: critical-point predicate for compact
  smooth-boundary domains with vanishing first variation along all `X ∈ C^∞(ℝⁿ, ℝⁿ)`, the
  Euler–Lagrange characterization `fractionalMeanCurvature s Ω = 0` on `frontier Ω`, and
  empty / closed-ball stationarity witnesses.

## References

* Vesa Julin, Giampiero Palatucci, *A counterexample to the fractional Michael-Simon
  inequality*, arXiv:2610.27973 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold Matrix NNReal Pointwise Real

namespace TauCeti.PDE

section FirstVariation

variable {n : ℕ}

private lemma lintegral_setLIntegral_image_eq_abs_det_fderiv {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf' : ∀ x, HasFDerivAt f (fderiv ℝ f x) x) (hinj : Function.Injective f)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ y in f '' S, g y = ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) :=
  lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun x _ ↦ (hf' x).hasFDerivWithinAt) hinj.injOn g

private lemma nonlocalInteraction_compl_diffeo_change_of_vars (_hn : 2 ≤ n) {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ_cd : ContDiff ℝ 1 Ψ) (hΨ_bij : Function.Bijective Ψ)
    (hdet_pos : ∀ x, 0 < (fderiv ℝ Ψ x).det) :
    nonlocalInteraction s (Ψ '' Ω) (Ψ '' Ω)ᶜ =
      ∫⁻ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) in Ω ×ˢ Ωᶜ,
        ENNReal.ofReal ((fderiv ℝ Ψ p.1).det * (fderiv ℝ Ψ p.2).det) *
          (ENNReal.ofReal ‖Ψ p.1 - Ψ p.2‖)⁻¹ ^ ((n : ℝ) + s) := by
  have hΩ_meas : MeasurableSet Ω := hΩ.isClosed.measurableSet
  have hΩc_meas : MeasurableSet Ωᶜ := hΩ_meas.compl
  have hΨ_fd : ∀ x, HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
    fun x ↦ (hΨ_cd.differentiable one_ne_zero x).hasFDerivAt
  have hcompl : (Ψ '' Ω)ᶜ = Ψ '' Ωᶜ := (Set.image_compl_eq hΨ_bij).symm
  rw [nonlocalInteraction_def, finrank_euclideanSpace_fin, hcompl,
    lintegral_setLIntegral_image_eq_abs_det_fderiv hΩc_meas hΨ_fd hΨ_bij.1]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal |(fderiv ℝ Ψ y).det| *
        (∫⁻ z in Ψ '' Ω, (ENNReal.ofReal ‖z - Ψ y‖)⁻¹ ^ ((n : ℝ) + s)) =
      ∫⁻ x in Ω, ENNReal.ofReal ((fderiv ℝ Ψ x).det * (fderiv ℝ Ψ y).det) *
        (ENNReal.ofReal ‖Ψ x - Ψ y‖)⁻¹ ^ ((n : ℝ) + s) := fun y ↦ by
    rw [lintegral_setLIntegral_image_eq_abs_det_fderiv hΩ_meas hΨ_fd hΨ_bij.1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [abs_of_pos (hdet_pos x), abs_of_pos (hdet_pos y),
      ← mul_assoc, mul_comm (ENNReal.ofReal (fderiv ℝ Ψ y).det),
      ← ENNReal.ofReal_mul (hdet_pos x).le]
  simp_rw [hinner]
  have hmeas_int : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((fderiv ℝ Ψ p.1).det * (fderiv ℝ Ψ p.2).det) *
        (ENNReal.ofReal ‖Ψ p.1 - Ψ p.2‖)⁻¹ ^ ((n : ℝ) + s) := by
    have hdet_cont : Continuous (fun x ↦ (fderiv ℝ Ψ x).det) :=
      ContinuousLinearMap.continuous_det.comp (hΨ_cd.continuous_fderiv one_ne_zero)
    refine (((hdet_cont.comp continuous_fst).mul (hdet_cont.comp continuous_snd)).measurable
      |>.ennreal_ofReal).mul ?_
    exact (((((hΨ_cd.continuous.comp continuous_fst).sub
      (hΨ_cd.continuous.comp continuous_snd)).norm.measurable).ennreal_ofReal).inv).pow_const _
  have hprod_eq : (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict
      (Ω ×ˢ Ωᶜ) = (volume.restrict Ω).prod (volume.restrict Ωᶜ) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hprod_eq, lintegral_prod_symm _ hmeas_int.aemeasurable]

private lemma hasDerivAt_singular_integrand (_hn : 2 ≤ n)
    {s : ℝ} {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hY_cd : ContDiff ℝ 1 Y)
    {δ : ℝ}
    (hD : ∀ t : ℝ, |t| < δ →
      (∃ D : EuclideanSpace ℝ (Fin n) ≃ₘ^1⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n), ∀ x, D x = x + t • Y x) ∧
      (∀ x, 0 < (fderiv ℝ (fun y ↦ y + t • Y y) x).det) ∧
      (∀ x y, (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖(x + t • Y x) - (y + t • Y y)‖))
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hne : p.1 ≠ p.2)
    {t : ℝ} (ht : |t| < δ) :
    let Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun τ x ↦ x + τ • Y x
    let J : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ (fderiv ℝ (Φ τ) x).det
    let J' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦
      ((1 + τ • jacTranspose Y x).adjugate * jacTranspose Y x).trace
    HasDerivAt
      (fun τ : ℝ ↦ J τ p.1 * J τ p.2 * ‖Φ τ p.1 - Φ τ p.2‖ ^ (-((n : ℝ) + s)))
      ((J' t p.1 * J t p.2 + J t p.1 * J' t p.2) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s)) -
        ((n : ℝ) + s) * (J t p.1 * J t p.2) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) *
          ⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ)
      t := by
  intro Φ J J'
  have hΦ_pos : 0 < ‖Φ t p.1 - Φ t p.2‖ := lt_of_lt_of_le (by
    have : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne); positivity)
    ((hD t ht).2.2 p.1 p.2)
  have hJ1 : HasDerivAt (fun τ ↦ J τ p.1) (J' t p.1) t := by
    have heq : (fun τ ↦ J τ p.1) = fun τ ↦ (1 + τ • jacTranspose Y p.1).det := funext fun τ ↦ by
      dsimp only [J, Φ]
      rw [det_fderiv_eq_det_jacTranspose,
        jacTranspose_id_add_smul (hY_cd.differentiable one_ne_zero p.1)]
    rw [heq]; exact hasDerivAt_det_one_add_smul_at (jacTranspose Y p.1) t
  have hJ2 : HasDerivAt (fun τ ↦ J τ p.2) (J' t p.2) t := by
    have heq : (fun τ ↦ J τ p.2) = fun τ ↦ (1 + τ • jacTranspose Y p.2).det := funext fun τ ↦ by
      dsimp only [J, Φ]
      rw [det_fderiv_eq_det_jacTranspose,
        jacTranspose_id_add_smul (hY_cd.differentiable one_ne_zero p.2)]
    rw [heq]; exact hasDerivAt_det_one_add_smul_at (jacTranspose Y p.2) t
  have hdiff_Φ : HasDerivAt (fun τ ↦ Φ τ p.1 - Φ τ p.2) (Y p.1 - Y p.2) t := by
    have hd1 : HasDerivAt (fun τ ↦ p.1 + τ • Y p.1) (Y p.1) t := by
      simpa using ((hasDerivAt_id' t).smul_const (Y p.1)).const_add p.1
    have hd2 : HasDerivAt (fun τ ↦ p.2 + τ • Y p.2) (Y p.2) t := by
      simpa using ((hasDerivAt_id' t).smul_const (Y p.2)).const_add p.2
    exact hd1.sub hd2
  have hnorm_sq : HasDerivAt (fun τ ↦ ‖Φ τ p.1 - Φ τ p.2‖ ^ 2)
      (2 * ⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ) t := by
    have hi := hdiff_Φ.inner ℝ hdiff_Φ
    simp_rw [real_inner_self_eq_norm_sq] at hi
    refine hi.congr_deriv ?_
    rw [real_inner_comm (Y p.1 - Y p.2)]; ring
  have hrpow : HasDerivAt
      (fun τ ↦ ‖Φ τ p.1 - Φ τ p.2‖ ^ (-((n : ℝ) + s)))
      (-((n : ℝ) + s) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) *
        ⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ) t := by
    have houter : HasDerivAt (fun u : ℝ ↦ u ^ (-((n : ℝ) + s) / 2))
        (1 * (-((n : ℝ) + s) / 2) * (‖Φ t p.1 - Φ t p.2‖ ^ 2) ^ (-((n : ℝ) + s) / 2 - 1))
        (‖Φ t p.1 - Φ t p.2‖ ^ 2) :=
      (hasDerivAt_id' _).rpow_const (Or.inl (sq_pos_of_pos hΦ_pos).ne')
    have hcomp := (houter.comp t hnorm_sq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by
        change ‖Φ τ p.1 - Φ τ p.2‖ ^ (-((n : ℝ) + s)) =
          (‖Φ τ p.1 - Φ τ p.2‖ ^ 2) ^ (-((n : ℝ) + s) / 2)
        rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring)
    refine hcomp.congr_deriv ?_
    rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hΦ_pos.le,
      show (2 : ℝ) * (-((n : ℝ) + s) / 2 - 1) = -((n : ℝ) + s + 2) by ring]
    ring
  refine ((hJ1.mul hJ2).mul hrpow).congr_deriv ?_
  change (J' t p.1 * J t p.2 + J t p.1 * J' t p.2) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s)) +
      (J t p.1 * J t p.2) * (-((n : ℝ) + s) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) *
        ⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ) = _
  ring

private lemma singular_integrand_deriv_bound (_hn : 2 ≤ n)
    {s : ℝ} (_hs0 : 0 < s) {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ≥0} (hL : LipschitzWith L Y) {B_J B_J' : ℝ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hne : p.1 ≠ p.2)
    {t : ℝ} (ht1 : |t| ≤ 1)
    (hJ1 : |(fderiv ℝ (fun z ↦ z + t • Y z) p.1).det| ≤ B_J)
    (hJ2 : |(fderiv ℝ (fun z ↦ z + t • Y z) p.2).det| ≤ B_J)
    (hJ'1 : |((1 + t • jacTranspose Y p.1).adjugate * jacTranspose Y p.1).trace| ≤ B_J')
    (hJ'2 : |((1 + t • jacTranspose Y p.2).adjugate * jacTranspose Y p.2).trace| ≤ B_J')
    (hbilip : (1 / 2 : ℝ) * ‖p.1 - p.2‖ ≤ ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖) :
    let Φ := fun τ x ↦ x + τ • Y x
    let J := fun τ x ↦ (fderiv ℝ (Φ τ) x).det
    let J' := fun τ x ↦ ((1 + τ • jacTranspose Y x).adjugate * jacTranspose Y x).trace
    ‖(J' t p.1 * J t p.2 + J t p.1 * J' t p.2) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s)) -
      ((n : ℝ) + s) * (J t p.1 * J t p.2) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) *
        ⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ‖ ≤
      (2 * B_J' * B_J * 2 ^ ((n : ℝ) + s) +
        ((n : ℝ) + s) * (B_J ^ 2) * (2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ))))) *
        ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
  intro Φ J J'
  have hxy_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hK_le : ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s)) ≤
      2 ^ ((n : ℝ) + s) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 2 : ℝ) * ‖p.1 - p.2‖)
      hbilip (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + s) ≤ 0)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hxy_pos.le]
    congr 1; rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  have hK2_le : ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) ≤
      2 ^ ((n : ℝ) + s + 2) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) := by
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 2 : ℝ) * ‖p.1 - p.2‖)
      hbilip (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + s + 2) ≤ 0)
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hxy_pos.le]
    congr 1; rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  have hΦ_ub : ‖Φ t p.1 - Φ t p.2‖ ≤ (1 + (L : ℝ)) * ‖p.1 - p.2‖ := by
    have hY_lip : ‖Y p.1 - Y p.2‖ ≤ (L : ℝ) * ‖p.1 - p.2‖ := by
      simpa [dist_eq_norm] using hL.dist_le_mul p.1 p.2
    rw [show Φ t p.1 - Φ t p.2 = (p.1 - p.2) + t • (Y p.1 - Y p.2) by
      dsimp only [Φ]; rw [smul_sub]; abel]
    calc ‖(p.1 - p.2) + t • (Y p.1 - Y p.2)‖
        ≤ ‖p.1 - p.2‖ + ‖t • (Y p.1 - Y p.2)‖ := norm_add_le _ _
      _ = ‖p.1 - p.2‖ + |t| * ‖Y p.1 - Y p.2‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖p.1 - p.2‖ + 1 * ((L : ℝ) * ‖p.1 - p.2‖) :=
          add_le_add_right (mul_le_mul ht1 hY_lip (norm_nonneg _) zero_le_one) _
      _ = (1 + (L : ℝ)) * ‖p.1 - p.2‖ := by ring
  have hinner_le : |⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ| ≤
      (L : ℝ) * (1 + (L : ℝ)) * ‖p.1 - p.2‖ ^ 2 := by
    have hY_lip : ‖Y p.1 - Y p.2‖ ≤ (L : ℝ) * ‖p.1 - p.2‖ := by
      simpa [dist_eq_norm] using hL.dist_le_mul p.1 p.2
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hΦ_ub hY_lip (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hK_nn : 0 ≤ ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s)) := Real.rpow_nonneg (norm_nonneg _) _
  have hK2_nn : 0 ≤ ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) := Real.rpow_nonneg (norm_nonneg _) _
  have hBJ_nn : 0 ≤ B_J := (abs_nonneg _).trans hJ2
  have hBJ'_nn : 0 ≤ B_J' := (abs_nonneg _).trans hJ'1
  have hterm1 : |(J' t p.1 * J t p.2 + J t p.1 * J' t p.2) *
      ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s))| ≤
      2 * B_J' * B_J * 2 ^ ((n : ℝ) + s) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
    rw [abs_mul, abs_of_nonneg hK_nn]
    have hcoeff : |J' t p.1 * J t p.2 + J t p.1 * J' t p.2| ≤ 2 * B_J' * B_J := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |J' t p.1| * |J t p.2| ≤ B_J' * B_J := mul_le_mul hJ'1 hJ2 (abs_nonneg _) hBJ'_nn
      have h2 : |J t p.1| * |J' t p.2| ≤ B_J * B_J' := mul_le_mul hJ1 hJ'2 (abs_nonneg _) hBJ_nn
      linarith
    exact (mul_le_mul hcoeff hK_le hK_nn (by positivity)).trans_eq (by ring)
  have hterm2 : |((n : ℝ) + s) * (J t p.1 * J t p.2) *
      ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) *
      ⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ| ≤
      ((n : ℝ) + s) * (B_J ^ 2) * (2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ)))) *
        ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
    have hK2_mul : ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) *
        |⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ| ≤
        2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ))) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
      have hpow_rel : ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) * ‖p.1 - p.2‖ ^ 2 =
          ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
        rw [← Real.rpow_natCast ‖p.1 - p.2‖ 2, Nat.cast_ofNat, ← Real.rpow_add hxy_pos,
          show -((n : ℝ) + s + 2) + 2 = -((n : ℝ) + s) by ring]
      calc ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) * |⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ|
          ≤ (2 ^ ((n : ℝ) + s + 2) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2))) *
              ((L : ℝ) * (1 + (L : ℝ)) * ‖p.1 - p.2‖ ^ 2) :=
            mul_le_mul hK2_le hinner_le (abs_nonneg _) (by positivity)
        _ = 2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ))) *
              (‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) * ‖p.1 - p.2‖ ^ 2) := by ring
        _ = 2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ))) *
              ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by rw [hpow_rel]
    have hJ12 : |J t p.1 * J t p.2| ≤ B_J ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hJ1 hJ2 (abs_nonneg _) hBJ_nn
    have hns_pos : 0 ≤ (n : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_mul, abs_mul, abs_mul ((n : ℝ) + s) _, abs_of_nonneg hns_pos,
      abs_of_nonneg hK2_nn, mul_assoc]
    calc ((n : ℝ) + s) * |J t p.1 * J t p.2| *
          (‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) * |⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ|)
        ≤ ((n : ℝ) + s) * (B_J ^ 2) *
            (2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ))) *
              ‖p.1 - p.2‖ ^ (-((n : ℝ) + s))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ12 hns_pos)
            hK2_mul (by positivity) (by positivity)
      _ = ((n : ℝ) + s) * (B_J ^ 2) *
            (2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ)))) *
            ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by ring
  rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma hasDerivAt_singular_deformation (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY_cd : ContDiff ℝ 1 Y) (hY_supp : HasCompactSupport Y) {L : ℝ≥0} (hL : LipschitzWith L Y)
    {δ : ℝ} (hδ : 0 < δ)
    (hD : ∀ t : ℝ, |t| < δ →
      (∃ D : EuclideanSpace ℝ (Fin n) ≃ₘ^1⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
          𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯ EuclideanSpace ℝ (Fin n), ∀ x, D x = x + t • Y x) ∧
      (∀ x, 0 < (fderiv ℝ (fun y ↦ y + t • Y y) x).det) ∧
      (∀ x y, (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖(x + t • Y x) - (y + t • Y y)‖)) :
    HasDerivAt
      (fun t : ℝ ↦
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          (fderiv ℝ (fun z ↦ z + t • Y z) p.1).det *
          (fderiv ℝ (fun z ↦ z + t • Y z) p.2).det *
          ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s))
          ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)))
      (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ((divVec Y p.1 + divVec Y p.2) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) -
          ((n : ℝ) + s) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) *
            ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ)
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)))
      0 := by
  let δ₁ : ℝ := min δ 1
  have hδ₁ : 0 < δ₁ := lt_min hδ zero_lt_one
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun t x ↦ x + t • Y x
  let J : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ (fderiv ℝ (Φ t) x).det
  let J' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    ((1 + t • jacTranspose Y x).adjugate * jacTranspose Y x).trace
  let F : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun t p ↦
    J t p.1 * J t p.2 * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s))
  let F' : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun t p ↦
    (J' t p.1 * J t p.2 + J t p.1 * J' t p.2) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s)) -
    ((n : ℝ) + s) * (J t p.1 * J t p.2) * ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s + 2)) *
      ⟪Φ t p.1 - Φ t p.2, Y p.1 - Y p.2⟫_ℝ
  have hJX_cont : ∀ k l : Fin n, Continuous (fun x ↦ jacTranspose Y x k l) := fun k l ↦
    (EuclideanSpace.proj l).continuous.comp
      ((hY_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hJ_joint : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ J q.1 q.2) := by
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ J q.1 q.2) =
        fun q ↦ (1 + q.1 • jacTranspose Y q.2).det := by
      ext ⟨t, x⟩; dsimp only [J, Φ]
      rw [det_fderiv_eq_det_jacTranspose,
        jacTranspose_id_add_smul (hY_cd.differentiable one_ne_zero x)]
    rw [heq]
    exact continuous_det_entrywise fun k l ↦
      continuous_const.add (continuous_fst.mul ((hJX_cont k l).comp continuous_snd))
  have hJ'_joint : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ J' q.1 q.2) :=
    continuous_trace_adjugate_mul
      (fun k l ↦ continuous_const.add (continuous_fst.mul ((hJX_cont k l).comp continuous_snd)))
      (fun k l ↦ (hJX_cont k l).comp continuous_snd)
  have hJ_supp : ∀ t x, x ∉ tsupport Y → J t x = 1 := fun t x hx ↦ by
    have h0 : Y =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hx] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hΦ : Φ t =ᶠ[𝓝 x] (fun w ↦ w) := h0.mono fun w hw ↦ by simp [Φ, hw]
    dsimp only [J]; rw [hΦ.fderiv_eq, fderiv_fun_id]; exact LinearMap.det_id
  have hJ'_supp : ∀ t x, x ∉ tsupport Y → J' t x = 0 := fun t x hx ↦ by
    have h0 : Y =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
      filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hx] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hj0 : jacTranspose Y x = 0 := by
      have hfd : fderiv ℝ Y x = 0 := by rw [h0.fderiv_eq]; simp [Pi.zero_def]
      exact jacTranspose_eq_zero_of_fderiv_eq_zero hfd
    simp [J', hj0]
  have hcpt_prod : IsCompact (closedBall (0 : ℝ) 1 ×ˢ tsupport Y) :=
    (isCompact_closedBall (0 : ℝ) 1).prod hY_supp
  obtain ⟨M_J, hM_J_bdd⟩ := hcpt_prod.exists_bound_of_continuousOn hJ_joint.continuousOn
  obtain ⟨M_J', hM_J'_bdd⟩ := hcpt_prod.exists_bound_of_continuousOn hJ'_joint.continuousOn
  let B_J : ℝ := max M_J 1
  let B_J' : ℝ := max M_J' 0
  have hJ_le : ∀ t ∈ ball (0 : ℝ) δ₁, ∀ x, |J t x| ≤ B_J := fun t ht x ↦ by
    have ht1 : t ∈ closedBall (0 : ℝ) 1 :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) ht)
    by_cases hx : x ∈ tsupport Y
    · exact (hM_J_bdd (t, x) ⟨ht1, hx⟩).trans (le_max_left _ _)
    · rw [hJ_supp t x hx, abs_one]; exact le_max_right _ _
  have hJ'_le : ∀ t ∈ ball (0 : ℝ) δ₁, ∀ x, |J' t x| ≤ B_J' := fun t ht x ↦ by
    have ht1 : t ∈ closedBall (0 : ℝ) 1 :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) ht)
    by_cases hx : x ∈ tsupport Y
    · exact (hM_J'_bdd (t, x) ⟨ht1, hx⟩).trans (le_max_left _ _)
    · rw [hJ'_supp t x hx, abs_zero]; exact le_max_right _ _
  have hae_disj : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)), p.1 ∈ Ω ∧ p.2 ∈ Ωᶜ :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hΩ.isClosed.measurableSet)).and
      (Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem hΩ.isClosed.measurableSet.compl))
  have hF_deriv : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)),
      ∀ t ∈ ball (0 : ℝ) δ₁, HasDerivAt (fun τ ↦ F τ p) (F' t p) t := by
    filter_upwards [hae_disj] with p ⟨hp1, hp2⟩ t ht
    exact hasDerivAt_singular_integrand hn hY_cd hD (fun h ↦ hp2 (h ▸ hp1))
      (by simpa [mem_ball, Real.dist_eq] using ball_subset_ball (min_le_left _ _) ht)
  have hF'_bound : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)),
      ∀ t ∈ ball (0 : ℝ) δ₁, ‖F' t p‖ ≤
        (2 * B_J' * B_J * 2 ^ ((n : ℝ) + s) +
          ((n : ℝ) + s) * (B_J ^ 2) * (2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ))))) *
          ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
    filter_upwards [hae_disj] with p ⟨hp1, hp2⟩ t ht
    have ht1 : |t| ≤ 1 :=
      (by simpa [mem_ball, Real.dist_eq] using ht : |t| < δ₁).le.trans (min_le_right _ _)
    have htδ : |t| < δ := by
      simpa [mem_ball, Real.dist_eq] using ball_subset_ball (min_le_left _ _) ht
    exact singular_integrand_deriv_bound hn hs0 hL (fun h ↦ hp2 (h ▸ hp1)) ht1
      (hJ_le t ht p.1) (hJ_le t ht p.2) (hJ'_le t ht p.1) (hJ'_le t ht p.2) ((hD t htδ).2.2 p.1 p.2)
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (F t) ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
    filter_upwards with t
    have hJt : Continuous (J t) := hJ_joint.comp (continuous_const.prodMk continuous_id)
    have hΦt : Continuous (Φ t) := continuous_id.add (hY_cd.continuous.const_smul t)
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        J t p.1 * J t p.2) := (hJt.comp continuous_fst).mul (hJt.comp continuous_snd)
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖Φ t p.1 - Φ t p.2‖ ^ (-((n : ℝ) + s))) :=
      (((hΦt.comp continuous_fst).sub (hΦt.comp continuous_snd)).norm.measurable).pow_const _
    exact (h1.measurable.mul h2).aestronglyMeasurable
  have hF0_int : Integrable (F 0) ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
    have hJ0 : ∀ x, J 0 x = 1 := fun x ↦ by
      dsimp only [J, Φ]; simp only [zero_smul, add_zero, fderiv_fun_id]; exact LinearMap.det_id
    refine (integrable_compl_norm_rpow_of_isCompactSmoothDomain hn hs0 hs1 hΩ).congr
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [F, Φ]; rw [hJ0 p.1, hJ0 p.2]; simp
  have hF'0_eq : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      F' 0 p = (divVec Y p.1 + divVec Y p.2) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) -
        ((n : ℝ) + s) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) *
          ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ := fun p ↦ by
    have hJ0 : ∀ x, J 0 x = 1 := fun x ↦ by
      dsimp only [J, Φ]; simp only [zero_smul, add_zero, fderiv_fun_id]; exact LinearMap.det_id
    have hJ'0 : ∀ x, J' 0 x = divVec Y x := fun x ↦ by
      simp [J', Matrix.adjugate_one, trace_jacTranspose_eq_divVec]
    dsimp only [F']
    rw [hJ0 p.1, hJ0 p.2, hJ'0 p.1, hJ'0 p.2]
    simp only [Φ, zero_smul, add_zero, mul_one, one_mul]
  have hF'0_meas : AEStronglyMeasurable (F' 0) ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
    have hdivY_cont : Continuous (divVec Y) := continuous_divVec hY_cd
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        divVec Y p.1 + divVec Y p.2) :=
      (hdivY_cont.comp continuous_fst).add (hdivY_cont.comp continuous_snd)
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ ^ (-((n : ℝ) + s))) :=
      ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
    have h3 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2))) :=
      ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
    have h4 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ) :=
      (continuous_fst.sub continuous_snd).inner
        ((hY_cd.continuous.comp continuous_fst).sub (hY_cd.continuous.comp continuous_snd))
    have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (divVec Y p.1 + divVec Y p.2) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) -
          ((n : ℝ) + s) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) *
            ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ) ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) :=
      (((h1.measurable.mul h2).sub
        ((measurable_const.mul h3).mul h4.measurable))).aestronglyMeasurable
    exact hm.congr (ae_of_all _ fun p ↦ (hF'0_eq p).symm)
  have hbound_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (2 * B_J' * B_J * 2 ^ ((n : ℝ) + s) +
        ((n : ℝ) + s) * (B_J ^ 2) * (2 ^ ((n : ℝ) + s + 2) * ((L : ℝ) * (1 + (L : ℝ))))) *
        ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)))
      ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) :=
    (integrable_compl_norm_rpow_of_isCompactSmoothDomain hn hs0 hs1 hΩ).const_mul _
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume.restrict Ω).prod (volume.restrict Ωᶜ)) (F := F) (F' := F')
    (s := ball (0 : ℝ) δ₁) (ball_mem_nhds 0 hδ₁) hF_meas hF0_int hF'0_meas hF'_bound hbound_int
    hF_deriv).2
  simp_rw [hF'0_eq] at hd
  exact hd

private lemma nonlocalInteraction_compl_diffeo_toReal_eq (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω)
    {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY_cd : ContDiff ℝ 1 Y) (hY_supp : HasCompactSupport Y) {t : ℝ}
    (hD_bij : Function.Bijective (fun x ↦ x + t • Y x))
    (hdet_pos : ∀ x, 0 < (fderiv ℝ (fun z ↦ z + t • Y z) x).det)
    (hbilip : ∀ x y, (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖(x + t • Y x) - (y + t • Y y)‖) :
    (nonlocalInteraction s ((fun x ↦ x + t • Y x) '' Ω)
      ((fun x ↦ x + t • Y x) '' Ω)ᶜ).toReal =
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (fderiv ℝ (fun z ↦ z + t • Y z) p.1).det *
        (fderiv ℝ (fun z ↦ z + t • Y z) p.2).det *
        ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s))
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
  have hΨ_cd : ContDiff ℝ 1 (fun x ↦ x + t • Y x) := contDiff_id.add (hY_cd.const_smul t)
  rw [nonlocalInteraction_compl_diffeo_change_of_vars hn hΩ hΨ_cd hD_bij hdet_pos]
  have hae_disj : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)), p.1 ∈ Ω ∧ p.2 ∈ Ωᶜ :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hΩ.isClosed.measurableSet)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hΩ.isClosed.measurableSet.compl))
  have hprod_meas : (volume.restrict Ω).prod (volume.restrict Ωᶜ) =
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict
        (Ω ×ˢ Ωᶜ) := by rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let J_t : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (fderiv ℝ (fun w ↦ w + t • Y w) z).det
  have hJ_cont : Continuous J_t :=
    ContinuousLinearMap.continuous_det.comp (hΨ_cd.continuous_fderiv one_ne_zero)
  have hJ_supp : ∀ z, z ∉ tsupport Y → J_t z = 1 := fun z hz ↦ by
    have h0 : Y =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isClosed_tsupport Y).isOpen_compl.mem_nhds hz] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hΦ : (fun w ↦ w + t • Y w) =ᶠ[𝓝 z] (fun w ↦ w) := h0.mono fun w hw ↦ by simp [hw]
    dsimp only [J_t]; rw [hΦ.fderiv_eq, fderiv_fun_id]; exact LinearMap.det_id
  obtain ⟨M_Jt, hM_Jt⟩ := IsCompact.exists_bound_of_continuousOn hY_supp hJ_cont.continuousOn
  let B_Jt : ℝ := max M_Jt 1
  have hJ_le : ∀ z, |J_t z| ≤ B_Jt := fun z ↦ by
    by_cases hz : z ∈ tsupport Y
    · have h1 : ‖J_t z‖ ≤ M_Jt := hM_Jt z hz
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · rw [hJ_supp z hz, abs_one]; exact le_max_right _ _
  have h_int_fin : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      J_t p.1 * J_t p.2 * ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s)))
      ((volume.restrict Ω).prod (volume.restrict Ωᶜ)) := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        J_t p.1 * J_t p.2) := (hJ_cont.comp continuous_fst).mul (hJ_cont.comp continuous_snd)
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s))) :=
      (((hΨ_cd.continuous.comp continuous_fst).sub
        (hΨ_cd.continuous.comp continuous_snd)).norm.measurable).pow_const _
    refine ((integrable_compl_norm_rpow_of_isCompactSmoothDomain hn hs0 hs1 hΩ).const_mul
      (B_Jt ^ 2 * 2 ^ ((n : ℝ) + s))).mono' (h1.measurable.mul h2).aestronglyMeasurable ?_
    filter_upwards [hae_disj] with p ⟨hp1, hp2⟩
    have hxy_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp2 (h ▸ hp1))
    have hK_le : ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s)) ≤
        2 ^ ((n : ℝ) + s) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 2 : ℝ) * ‖p.1 - p.2‖)
        (hbilip p.1 p.2) (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + s) ≤ 0)
      refine hpow.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) hxy_pos.le]
      congr 1; rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
    have hBJ_nn : 0 ≤ B_Jt := (abs_nonneg _).trans (hJ_le p.1)
    have hJ12 : |J_t p.1 * J_t p.2| ≤ B_Jt ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hJ_le p.1) (hJ_le p.2) (abs_nonneg _) hBJ_nn
    have hK_nn : 0 ≤ ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s)) :=
      Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
    exact (mul_le_mul hJ12 hK_le hK_nn (sq_nonneg _)).trans_eq (by ring)
  have hlint_eq : (∫⁻ p in Ω ×ˢ Ωᶜ,
      ENNReal.ofReal ((fderiv ℝ (fun z ↦ z + t • Y z) p.1).det *
        (fderiv ℝ (fun z ↦ z + t • Y z) p.2).det) *
        (ENNReal.ofReal ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖)⁻¹ ^ ((n : ℝ) + s)) =
      ∫⁻ p in Ω ×ˢ Ωᶜ, ENNReal.ofReal (J_t p.1 * J_t p.2 *
        ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s))) := by
    rw [← hprod_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_disj] with p ⟨hp1, hp2⟩
    have hxy_pos : 0 < ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ := by
      have h1 : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp2 (h ▸ hp1))
      exact lt_of_lt_of_le (by positivity) (hbilip p.1 p.2)
    rw [← ENNReal.ofReal_inv_of_pos hxy_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hxy_pos),
      Real.inv_rpow hxy_pos.le, Real.rpow_neg hxy_pos.le]
    exact (ENNReal.ofReal_mul (mul_pos (hdet_pos p.1) (hdet_pos p.2)).le).symm
  have h_nonneg : 0 ≤ᵐ[(volume.restrict Ω).prod (volume.restrict Ωᶜ)]
      fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        J_t p.1 * J_t p.2 * ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s)) := by
    filter_upwards [hae_disj] with p ⟨hp1, hp2⟩
    exact mul_nonneg (mul_pos (hdet_pos p.1) (hdet_pos p.2)).le
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [hlint_eq, ← hprod_meas, ← ofReal_integral_eq_lintegral_ofReal h_int_fin h_nonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nonneg)]

/-- **First Variation of Fractional Perimeter**: for `n ≥ 2`, `0 < s < 1`, any compact
smooth-boundary domain `Ω ⊆ ℝⁿ`, and any `C¹` vector field `X : ℝⁿ → ℝⁿ`,
`t ↦ (nonlocalInteraction s ((fun x ↦ x + t • X x) '' Ω) ((fun x ↦ x + t • X x) '' Ω)ᶜ).toReal`
is differentiable at `t = 0` with derivative equal to
`∫ x, fractionalMeanCurvature s Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω`. -/
theorem hasDerivAt_nonlocalInteraction_compl_toReal_deformation (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω)
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ 1 X) :
    HasDerivAt
      (fun t : ℝ ↦
        (nonlocalInteraction s ((fun x ↦ x + t • X x) '' Ω)
          ((fun x ↦ x + t • X x) '' Ω)ᶜ).toReal)
      (∫ x, fractionalMeanCurvature s Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂surfaceMeasure Ω)
      0 := by
  have := nontrivial_euclid_pos (by omega : 1 ≤ n)
  obtain ⟨Y, R, δ, L, _, hδ, hcl_sub, hY_cd, hY_supp, hL, hY_eq, hD⟩ :=
    exists_cutoff_c1_diffeomorph_family hΩ.isBounded hX
  have hd0 := hasDerivAt_singular_deformation hn hs0 hs1 hΩ hY_cd hY_supp hL hδ hD
  have hY_cont : Continuous Y := hY_cd.continuous
  obtain ⟨M_Y, hM_Y⟩ := hY_supp.exists_bound_of_continuous hY_cont
  have hdivY_cont : Continuous (divVec Y) := continuous_divVec hY_cd
  obtain ⟨M_dY, hM_dY⟩ := (hasCompactSupport_divVec hY_supp).exists_bound_of_continuous hdivY_cont
  let G_eps : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun ε p ↦
    (divVec Y p.1 + divVec Y p.2) * (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) -
      ((n : ℝ) + s) * (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2) *
        ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ
  let G_0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    (divVec Y p.1 + divVec Y p.2) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) -
      ((n : ℝ) + s) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) * ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ
  have hae_disj : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)), p.1 ∈ Ω ∧ p.2 ∈ Ωᶜ :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hΩ.isClosed.measurableSet)).and
      (Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem hΩ.isClosed.measurableSet.compl))
  have htend_G : Tendsto (fun ε : ℝ ↦
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), G_eps ε p
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) (𝓝[>] 0)
      (𝓝 (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), G_0 p
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun p ↦ (2 * M_dY + ((n : ℝ) + s) * (L : ℝ)) *
        ‖p.1 - p.2‖ ^ (-((n : ℝ) + s))) ?_ ?_
      ((integrable_compl_norm_rpow_of_isCompactSmoothDomain hn hs0 hs1 hΩ).const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := mem_Ioi.mp hε
      have hK1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) :=
        continuous_regularizedKernel_prod hε_pos
      have hK2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2)) :=
        ((((continuous_fst.sub continuous_snd).norm.pow 2).add continuous_const).rpow
          continuous_const fun _ ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_pos hε_pos)).ne')
      exact ((((hdivY_cont.comp continuous_fst).add (hdivY_cont.comp continuous_snd)).mul hK1).sub
        ((continuous_const.mul hK2).mul ((continuous_fst.sub continuous_snd).inner
          ((hY_cont.comp continuous_fst).sub (hY_cont.comp continuous_snd)))))
        |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      filter_upwards [hae_disj] with p ⟨hp1, hp2⟩
      have hxy_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp2 (h ▸ hp1))
      have hK_le : (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) ≤
          ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
        have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxy_pos)
          (le_add_of_nonneg_right (sq_nonneg ε))
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + s) / 2 ≤ 0)
        refine hpow.trans_eq ?_
        rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hxy_pos.le]; congr 1; ring
      have hK2_le : (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2) ≤
          ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) := by
        have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxy_pos)
          (le_add_of_nonneg_right (sq_nonneg ε))
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + s + 2) / 2 ≤ 0)
        refine hpow.trans_eq ?_
        rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat, ← Real.rpow_mul hxy_pos.le]; congr 1; ring
      have hK_nn : 0 ≤ (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) :=
        Real.rpow_nonneg (by positivity) _
      have hK2_nn : 0 ≤ (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2) :=
        Real.rpow_nonneg (by positivity) _
      have hMdY_nn : 0 ≤ M_dY := (norm_nonneg _).trans (hM_dY 0)
      have hterm1 : |(divVec Y p.1 + divVec Y p.2) *
          (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)| ≤
          2 * M_dY * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
        rw [abs_mul, abs_of_nonneg hK_nn]
        have h1 : |divVec Y p.1 + divVec Y p.2| ≤ 2 * M_dY := (abs_add_le _ _).trans (by
          have a1 := hM_dY p.1; have a2 := hM_dY p.2; rw [Real.norm_eq_abs] at a1 a2; linarith)
        exact mul_le_mul h1 hK_le hK_nn (by positivity)
      have hterm2 : |((n : ℝ) + s) * (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2) *
          ⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ| ≤
          ((n : ℝ) + s) * (L : ℝ) * ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
        have hY_lip : ‖Y p.1 - Y p.2‖ ≤ (L : ℝ) * ‖p.1 - p.2‖ := by
          simpa [dist_eq_norm] using hL.dist_le_mul p.1 p.2
        have hinner : |⟪p.1 - p.2, Y p.1 - Y p.2⟫_ℝ| ≤ (L : ℝ) * ‖p.1 - p.2‖ ^ 2 :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left hY_lip (norm_nonneg _)).trans_eq (by ring))
        have hpow_rel : ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) * ‖p.1 - p.2‖ ^ 2 =
            ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
          rw [← Real.rpow_natCast ‖p.1 - p.2‖ 2, Nat.cast_ofNat, ← Real.rpow_add hxy_pos,
            show -((n : ℝ) + s + 2) + 2 = -((n : ℝ) + s) by ring]
        have hns_pos : 0 ≤ (n : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [abs_mul, abs_mul, abs_of_nonneg hns_pos, abs_of_nonneg hK2_nn, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hK2_le hinner (abs_nonneg _)
          (by positivity)) hns_pos).trans_eq (by rw [← hpow_rel]; ring)
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
    · filter_upwards [hae_disj] with p ⟨hp1, hp2⟩
      have hxy_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp2 (h ▸ hp1))
      have h1 : Tendsto (fun ε : ℝ ↦ (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2))
          (𝓝[>] 0) (𝓝 (‖p.1 - p.2‖ ^ (-((n : ℝ) + s)))) := by
        have hsq_eq : (‖p.1 - p.2‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-((n : ℝ) + s) / 2) =
            ‖p.1 - p.2‖ ^ (-((n : ℝ) + s)) := by
          rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
            ← Real.rpow_mul hxy_pos.le]; congr 1; ring
        rw [← hsq_eq]
        exact (((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const
          (Or.inl (by simp [hxy_pos.ne'])))).continuousWithinAt
      have h2 : Tendsto (fun ε : ℝ ↦ (‖p.1 - p.2‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s + 2) / 2))
          (𝓝[>] 0) (𝓝 (‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)))) := by
        have hsq_eq : (‖p.1 - p.2‖ ^ 2 + (0 : ℝ) ^ 2) ^ (-((n : ℝ) + s + 2) / 2) =
            ‖p.1 - p.2‖ ^ (-((n : ℝ) + s + 2)) := by
          rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
            ← Real.rpow_mul hxy_pos.le]; congr 1; ring
        rw [← hsq_eq]
        exact (((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const
          (Or.inl (by simp [hxy_pos.ne'])))).continuousWithinAt
      exact (tendsto_const_nhds.mul h1).sub ((tendsto_const_nhds.mul h2).mul tendsto_const_nhds)
  have hReg_eq : ∀ ε : ℝ, 0 < ε →
      (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), G_eps ε p
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) =
      ∫ x, (∫ y, (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) *
          (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) *
          ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω := fun ε hε ↦
    integral_regularized_divergence_split hn hs0 hε hΩ hY_cd hY_supp
  have hΩ_ae : (interior Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] Ω := by
    have hlt : μHE[n - 1] (frontier (interior Ω)) < ⊤ := by
      simpa [surfaceMeasure_def] using surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior
    have hnull : volume (frontier Ω) = 0 := by
      rw [← hΩ.frontier_interior, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
      exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 1 < n)
        (frontier (interior Ω))).resolve_right hlt.ne
    have hdiff : Ω \ interior Ω ⊆ frontier Ω := by rw [hΩ.frontier_eq_diff]
    rw [ae_eq_set]
    exact ⟨by rw [sdiff_eq_empty.mpr interior_subset, measure_empty], measure_mono_null hdiff hnull⟩
  have htend_H : Tendsto (fun ε : ℝ ↦
      ∫ x, (∫ y, (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) *
          (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) *
          ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω) (𝓝[>] 0)
      (𝓝 (∫ x, fractionalMeanCurvature s Ω x * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂surfaceMeasure Ω)) := by
    let Reg : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun ε x ↦
      ∫ y, (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) *
        (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
    have htu := tendstoUniformlyOn_integral_regularizedKernel_fractionalMeanCurvature
      hn hs0 hs1 hΩ.isSmoothBoundedDomain_interior
    have htu' : TendstoUniformlyOn Reg (fractionalMeanCurvature s Ω) (𝓝[>] 0) (frontier Ω) := by
      rw [← hΩ.frontier_interior]
      have htu1 : TendstoUniformlyOn Reg (fractionalMeanCurvature s (interior Ω)) (𝓝[>] 0)
          (frontier (interior Ω)) := by
        refine htu.congr ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε x _
        refine integral_congr_ae ?_
        filter_upwards [indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ (1 : ℝ)) hΩ_ae,
          indicator_ae_eq_of_ae_eq_set (f := fun _ ↦ (1 : ℝ)) hΩ_ae.compl] with y hy1 hy2
        change ((interior Ω)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y -
            (interior Ω).indicator (fun _ ↦ (1 : ℝ)) y) *
            (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) =
          (Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y - Ω.indicator (fun _ ↦ (1 : ℝ)) y) *
            (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)
        rw [hy1, hy2]
      exact htu1.congr_right fun x _ ↦ fractionalMeanCurvature_congr_ae s hΩ_ae x
    have htu_met := Metric.tendstoUniformlyOn_iff.mp htu'
    have hfin_surf : IsFiniteMeasure (surfaceMeasure Ω) := by
      rw [← hΩ.surfaceMeasure_interior]
      exact isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
    obtain ⟨haesm_f, hf_bdd⟩ := ae_normal_inner_measurable_and_bdd hn hΩ hY_cont hM_Y
    obtain ⟨C_H, hCH⟩ : ∃ C_H : ℝ, ∀ x ∈ frontier Ω, |fractionalMeanCurvature s Ω x| ≤ C_H := by
      have hcont : ContinuousOn (fractionalMeanCurvature s Ω) (frontier Ω) := by
        rw [← hΩ.frontier_interior]
        exact (continuousOn_fractionalMeanCurvature hn hs0 hs1
          hΩ.isSmoothBoundedDomain_interior).congr fun x _ ↦
            (fractionalMeanCurvature_congr_ae s hΩ_ae x).symm
      have hcpt_fr : IsCompact (frontier Ω) :=
        Metric.isCompact_of_isClosed_isBounded isClosed_frontier
          (hΩ.isBounded.closure.subset frontier_subset_closure)
      obtain ⟨C_H, hCH⟩ := hcpt_fr.exists_bound_of_continuousOn hcont
      exact ⟨C_H, fun x hx ↦ by simpa [Real.norm_eq_abs] using hCH x hx⟩
    have hfr_ae : ∀ᵐ x ∂surfaceMeasure Ω, x ∈ frontier Ω := by
      rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
      exact ae_surfaceMeasure_frontier (interior Ω)
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ (C_H + 1) * M_Y) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := mem_Ioi.mp hε
      have hReg_eq_sub : Reg ε = fun x ↦
          (∫ y in Ωᶜ, (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) -
          (∫ y in Ω, (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) := by
        ext x
        have hK_x : Integrable (fun y ↦ (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) volume :=
          integrable_regularizedNonlocalKernel (by omega) hs0 hε_pos x
        have hi1 : Integrable (fun y ↦ Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
            (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) volume :=
          (hK_x.indicator hΩ.isClosed.measurableSet.compl).congr
            (ae_of_all _ fun y ↦ by by_cases hy : y ∈ Ωᶜ <;> simp [hy])
        have hi2 : Integrable (fun y ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) y *
            (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) volume :=
          (hK_x.indicator hΩ.isClosed.measurableSet).congr
            (ae_of_all _ fun y ↦ by by_cases hy : y ∈ Ω <;> simp [hy])
        have heq1 : (∫ y in Ωᶜ, (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) =
            ∫ y, Ωᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
              (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by
          rw [← integral_indicator hΩ.isClosed.measurableSet.compl]
          congr 1; ext y; by_cases hy : y ∈ Ωᶜ <;> simp [hy]
        have heq2 : (∫ y in Ω, (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2)) =
            ∫ y, Ω.indicator (fun _ ↦ (1 : ℝ)) y *
              (‖x - y‖ ^ 2 + ε ^ 2) ^ (-((n : ℝ) + s) / 2) := by
          rw [← integral_indicator hΩ.isClosed.measurableSet]
          congr 1; ext y; by_cases hy : y ∈ Ω <;> simp [hy]
        rw [heq1, heq2, ← integral_sub hi1 hi2]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      have hReg_cont : Continuous (Reg ε) := by
        rw [hReg_eq_sub]
        exact (continuous_setIntegral_regularizedNonlocalKernel (by omega) hs0 hε_pos
          hΩ.isClosed.measurableSet.compl).sub
          (continuous_setIntegral_regularizedNonlocalKernel (by omega) hs0 hε_pos
            hΩ.isClosed.measurableSet)
      exact hReg_cont.aestronglyMeasurable.mul haesm_f
    · filter_upwards [htu_met 1 zero_lt_one] with ε hε_unif
      filter_upwards [hfr_ae, hf_bdd] with x hx_fr hx_bd
      have hdist : |Reg ε x - fractionalMeanCurvature s Ω x| < 1 := by
        simpa [Real.dist_eq, abs_sub_comm] using hε_unif x hx_fr
      have hReg_le : |Reg ε x| ≤ C_H + 1 := by
        have htri : |Reg ε x| ≤ |fractionalMeanCurvature s Ω x| +
            |Reg ε x - fractionalMeanCurvature s Ω x| := by
          simpa using abs_add_le (fractionalMeanCurvature s Ω x)
            (Reg ε x - fractionalMeanCurvature s Ω x)
        linarith [hCH x hx_fr]
      rw [norm_mul, Real.norm_eq_abs]
      have hCH_nn : 0 ≤ C_H := (abs_nonneg _).trans (hCH x hx_fr)
      exact mul_le_mul hReg_le hx_bd (norm_nonneg _) (by positivity)
    · filter_upwards [hfr_ae] with x hx_fr
      have htend_x : Tendsto (fun ε ↦ Reg ε x) (𝓝[>] 0) (𝓝 (fractionalMeanCurvature s Ω x)) := by
        rw [Metric.tendsto_nhds]; intro η hη
        filter_upwards [htu_met η hη] with ε hε_unif; simpa [dist_comm] using hε_unif x hx_fr
      exact htend_x.mul tendsto_const_nhds
  have hderiv_val : (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), G_0 p
      ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) =
      ∫ x, fractionalMeanCurvature s Ω x * ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂surfaceMeasure Ω := by
    have htend_eq : Tendsto (fun ε : ℝ ↦
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), G_eps ε p
          ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) (𝓝[>] 0)
        (𝓝 (∫ x, fractionalMeanCurvature s Ω x * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ
          ∂surfaceMeasure Ω)) :=
      htend_H.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hReg_eq ε (mem_Ioi.mp hε)).symm)
    have heq_Y : (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), G_0 p
        ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) =
        ∫ x, fractionalMeanCurvature s Ω x * ⟪Y x, boundaryOutwardUnitNormal Ω x⟫_ℝ
          ∂surfaceMeasure Ω :=
      tendsto_nhds_unique htend_G htend_eq
    refine heq_Y.trans (integral_congr_ae ?_)
    have hfr_ae : ∀ᵐ x ∂surfaceMeasure Ω, x ∈ frontier Ω := by
      rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
      exact ae_surfaceMeasure_frontier (interior Ω)
    filter_upwards [hfr_ae] with x hx
    rw [hY_eq x (hcl_sub (frontier_subset_closure hx))]
  have hfun_eq : (fun t : ℝ ↦
        (nonlocalInteraction s ((fun x ↦ x + t • X x) '' Ω)
          ((fun x ↦ x + t • X x) '' Ω)ᶜ).toReal) =ᶠ[𝓝 0]
      (fun t : ℝ ↦
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          (fderiv ℝ (fun z ↦ z + t • Y z) p.1).det *
          (fderiv ℝ (fun z ↦ z + t • Y z) p.2).det *
          ‖(p.1 + t • Y p.1) - (p.2 + t • Y p.2)‖ ^ (-((n : ℝ) + s))
          ∂((volume.restrict Ω).prod (volume.restrict Ωᶜ))) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
    have htδ : |t| < δ := by simpa [mem_ball, Real.dist_eq] using ht
    obtain ⟨⟨D, hD_eq⟩, hdet_pos, hbilip⟩ := hD t htδ
    have himg : (fun x ↦ x + t • X x) '' Ω = (fun x ↦ x + t • Y x) '' Ω :=
      image_congr fun x hx ↦ by rw [hY_eq x (hcl_sub (subset_closure hx))]
    have hΨ_bij : Function.Bijective (fun x ↦ x + t • Y x) := by
      rw [show (fun x ↦ x + t • Y x) = (D : _ → _) from (funext hD_eq).symm]; exact D.bijective
    rw [himg, nonlocalInteraction_compl_diffeo_toReal_eq hn hs0 hs1 hΩ hY_cd hY_supp hΨ_bij
      hdet_pos hbilip]
  exact (hd0.congr_of_eventuallyEq hfun_eq).congr_deriv hderiv_val

/-- **Fractional Dilation Identity**: for `n ≥ 2`, `0 < s < 1`, and any compact smooth-boundary
domain `Ω ⊆ ℝⁿ`,
`∫ x, fractionalMeanCurvature s Ω x * ⟪x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω =`
`((n : ℝ) - s) * (nonlocalInteraction s Ω Ωᶜ).toReal`. -/
theorem integral_fractionalMeanCurvature_mul_inner_self (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) :
    (∫ x, fractionalMeanCurvature s Ω x * ⟪x, boundaryOutwardUnitNormal Ω x⟫_ℝ
        ∂surfaceMeasure Ω) =
      ((n : ℝ) - s) * (nonlocalInteraction s Ω Ωᶜ).toReal := by
  have hd1 := hasDerivAt_nonlocalInteraction_compl_toReal_deformation hn hs0 hs1 hΩ
    (contDiff_id : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x))
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ (1 + t) ^ ((n : ℝ) - s) * (nonlocalInteraction s Ω Ωᶜ).toReal)
      (((n : ℝ) - s) * (nonlocalInteraction s Ω Ωᶜ).toReal) 0 := by
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id' 0).const_add 1
    have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ ((n : ℝ) - s)) ((n : ℝ) - s) 0 := by
      simpa using hbase.rpow_const (Or.inl (by norm_num : (1 + (0 : ℝ)) ≠ 0))
    simpa using hrpow.mul_const (nonlocalInteraction s Ω Ωᶜ).toReal
  have heq : (fun t : ℝ ↦
        (nonlocalInteraction s ((fun x ↦ x + t • x) '' Ω)
          ((fun x ↦ x + t • x) '' Ω)ᶜ).toReal) =ᶠ[𝓝 0]
      fun t : ℝ ↦ (1 + t) ^ ((n : ℝ) - s) * (nonlocalInteraction s Ω Ωᶜ).toReal := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_half_pos] with t ht
    have ht_pos : 0 < 1 + t := by
      have : |t| < 1 / 2 := by simpa [mem_ball, Real.dist_eq] using ht
      linarith [abs_lt.mp this]
    have himg : (fun x : EuclideanSpace ℝ (Fin n) ↦ x + t • x) '' Ω =
        (fun x ↦ (1 + t) • x) '' Ω := by
      refine image_congr fun x _ ↦ ?_
      rw [add_smul, one_smul]
    have hbij : Function.Bijective (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + t) • x) :=
      (DistribMulAction.toLinearEquiv ℝ (EuclideanSpace ℝ (Fin n))
        (Units.mk0 (1 + t) ht_pos.ne')).bijective
    have hcompl : ((fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + t) • x) '' Ω)ᶜ =
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + t) • x) '' Ωᶜ :=
      (Set.image_compl_eq hbij).symm
    rw [himg, hcompl, nonlocalInteraction_smul (s := s) ht_pos Ω Ωᶜ,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact hd1.unique (hd2.congr_of_eventuallyEq heq)

/-- A compact smooth-boundary domain `Ω ⊆ ℝⁿ` (`n ≥ 2`) is *fractional `s`-perimeter stationary*
(`IsFractionalStationaryDomain s Ω`) if the first variation of the global fractional `s`-perimeter
`nonlocalInteraction s Ω Ωᶜ` vanishes along every smooth ambient vector field `X ∈ C^∞(ℝⁿ, ℝⁿ)`. -/
def IsFractionalStationaryDomain (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompactSmoothDomain Ω ∧
    ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ X →
      HasDerivAt
        (fun t : ℝ ↦
          (nonlocalInteraction s ((fun x ↦ x + t • X x) '' Ω)
            ((fun x ↦ x + t • X x) '' Ω)ᶜ).toReal)
        0 0

/-- Unfolding lemma for `IsFractionalStationaryDomain`. -/
theorem isFractionalStationaryDomain_def (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsFractionalStationaryDomain s Ω ↔
      IsCompactSmoothDomain Ω ∧
        ∀ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContDiff ℝ ∞ X →
          HasDerivAt
            (fun t : ℝ ↦
              (nonlocalInteraction s ((fun x ↦ x + t • X x) '' Ω)
                ((fun x ↦ x + t • X x) '' Ω)ᶜ).toReal)
            0 0 := Iff.rfl

/-- **Nonlocal Euler–Lagrange Equation**: for `n ≥ 2` and `0 < s < 1`, a compact smooth-boundary
domain `Ω ⊆ ℝⁿ` is fractional `s`-perimeter stationary if and only if its fractional mean curvature
`fractionalMeanCurvature s Ω` vanishes identically on `frontier Ω`. -/
theorem isFractionalStationaryDomain_iff_fractionalMeanCurvature_eq_zero (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsCompactSmoothDomain Ω) :
    IsFractionalStationaryDomain s Ω ↔ ∀ x ∈ frontier Ω, fractionalMeanCurvature s Ω x = 0 := by
  have := nontrivial_euclid_pos (by omega : 1 ≤ n)
  have hΩ_ae : (interior Ω : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] Ω := by
    have hlt : μHE[n - 1] (frontier (interior Ω)) < ⊤ := by
      simpa [surfaceMeasure_def] using surfaceMeasure_lt_top hn hΩ.isSmoothBoundedDomain_interior
    have hnull : volume (frontier Ω) = 0 := by
      rw [← hΩ.frontier_interior, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
      exact (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : n - 1 < n)
        (frontier (interior Ω))).resolve_right hlt.ne
    have hdiff : Ω \ interior Ω ⊆ frontier Ω := by rw [hΩ.frontier_eq_diff]
    rw [ae_eq_set]
    exact ⟨by rw [sdiff_eq_empty.mpr interior_subset, measure_empty], measure_mono_null hdiff hnull⟩
  constructor
  · intro ⟨_, hstat⟩ x hx
    have hcont : ContinuousOn (fractionalMeanCurvature s Ω) (frontier Ω) := by
      rw [← hΩ.frontier_interior]
      exact (continuousOn_fractionalMeanCurvature hn hs0 hs1
        hΩ.isSmoothBoundedDomain_interior).congr fun y _ ↦
          (fractionalMeanCurvature_congr_ae s hΩ_ae y).symm
    have hint : Integrable (fractionalMeanCurvature s Ω) (surfaceMeasure (interior Ω)) := by
      have hfin : IsFiniteMeasure (surfaceMeasure (interior Ω)) :=
        isFiniteMeasure_surfaceMeasure hn hΩ.isSmoothBoundedDomain_interior
      exact (integrable_fractionalMeanCurvature hn hs0 hs1
        hΩ.isSmoothBoundedDomain_interior).congr
        (ae_of_all _ fun y ↦ fractionalMeanCurvature_congr_ae s hΩ_ae y)
    obtain ⟨N, hN_cd, _, _, hN_eq⟩ :=
      exists_smoothOutwardNormalExtension hn hΩ.isSmoothBoundedDomain_interior
    refine eq_zero_on_frontier_of_integral_mul_eq_zero hn hΩ hcont hint (fun φ hφ _ ↦ ?_) x hx
    have hd := hasDerivAt_nonlocalInteraction_compl_toReal_deformation hn hs0 hs1 hΩ
      ((hφ.smul hN_cd).of_le (by simp))
    have h0 := hd.unique (hstat (fun y ↦ φ y • N y) (hφ.smul hN_cd))
    rw [← hΩ.surfaceMeasure_interior] at h0
    refine Eq.trans (integral_congr_ae ?_) h0
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω)] with y hy
    change fractionalMeanCurvature s Ω y * φ y =
      fractionalMeanCurvature s Ω y * ⟪φ y • N y, boundaryOutwardUnitNormal Ω y⟫_ℝ
    rw [hN_eq y hy, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_boundaryOutwardUnitNormal hn hΩ.isSmoothBoundedDomain_interior hy, one_pow, mul_one]
  · intro hzero
    refine ⟨hΩ, fun X hX ↦ ?_⟩
    have hd := hasDerivAt_nonlocalInteraction_compl_toReal_deformation hn hs0 hs1 hΩ
      (hX.of_le (by simp))
    have hfr_ae : ∀ᵐ x ∂surfaceMeasure Ω, x ∈ frontier Ω := by
      rw [← hΩ.surfaceMeasure_interior, ← hΩ.frontier_interior]
      exact ae_surfaceMeasure_frontier (interior Ω)
    have hzero_int : (∫ x, fractionalMeanCurvature s Ω x *
        ⟪X x, boundaryOutwardUnitNormal Ω x⟫_ℝ ∂surfaceMeasure Ω) = 0 := by
      rw [integral_congr_ae (hfr_ae.mono fun x hx ↦ by rw [hzero x hx, zero_mul]), integral_zero]
    rwa [hzero_int] at hd

/-- Non-stationary witness: for `n ≥ 2`, `0 < s < 1`, any center `c : ℝⁿ`, and any radius `0 < r`,
the closed ball `closedBall c r` is not fractional `s`-perimeter stationary (`H_s > 0` on
`sphere c r`). -/
theorem not_isFractionalStationaryDomain_closedBall (hn : 2 ≤ n)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ¬ IsFractionalStationaryDomain s (Metric.closedBall c r) := fun hstat ↦ by
  have hΩ : IsCompactSmoothDomain (Metric.closedBall c r) := isCompactSmoothDomain_closedBall c hr
  have hzero := (isFractionalStationaryDomain_iff_fractionalMeanCurvature_eq_zero
    hn hs0 hs1 hΩ).mp hstat
  let x₀ : EuclideanSpace ℝ (Fin n) := c + r • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hx₀_sph : x₀ ∈ Metric.sphere c r := by
    simp [x₀, mem_sphere_iff_norm, norm_smul, Real.norm_of_nonneg hr.le]
  have hx₀_fr : x₀ ∈ frontier (Metric.closedBall c r) := by
    rwa [frontier_closedBall c hr.ne']
  have hpos := fractionalMeanCurvature_closedBall_pos hn hs0 hs1 c hr hx₀_sph
  linarith [hzero x₀ hx₀_fr]

/-- The empty set `∅ ⊆ ℝⁿ` (`n ≥ 2`, `0 < s < 1`) is fractional `s`-perimeter stationary. -/
theorem isFractionalStationaryDomain_empty (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsFractionalStationaryDomain s (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  have hΩ : IsCompactSmoothDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
    isCompactSmoothDomain_empty
  exact (isFractionalStationaryDomain_iff_fractionalMeanCurvature_eq_zero hn hs0 hs1 hΩ).mpr
    fun x hx ↦ by simp at hx

end FirstVariation

end TauCeti.PDE

end
