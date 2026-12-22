module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Rectangle Contour Calculus and Double Contour Formula for the Johansson Kernel

Core definitions (`perturbedGUE`, `gaussianHeatKernel`, `johanssonDualPoly`, `johanssonKernel`,
`rectContourIntegral`), rectangle Cauchy residue calculus, and the exact double contour integral
representation of the finite-`N` Johansson / Brézin--Hikami kernel.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ContDiff ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace ProbabilityTheory

/-! ### Core Definitions -/

/-- The deformed GUE matrix `A + √t GUE(N)` built from the canonical Gaussian array `g`. -/
def perturbedGUE {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (g : Fin N × Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  A + ((Real.sqrt t : ℝ) : ℂ) • gaussianEnsemble 2 N g

/-- Definitional expansion of `ProbabilityTheory.perturbedGUE`. -/
theorem perturbedGUE_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (g : Fin N × Fin N → ℝ) :
    perturbedGUE A t g = A + ((Real.sqrt t : ℝ) : ℂ) • gaussianEnsemble 2 N g := (rfl)

/-- If `A` is Hermitian, then `perturbedGUE A t g` is Hermitian for every `t` and `g`. -/
theorem isHermitian_perturbedGUE {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (t : ℝ) (g : Fin N × Fin N → ℝ) : (perturbedGUE A t g).IsHermitian :=
  hA.add ((isHermitian_gaussianEnsemble 2 N g).smul (Complex.conj_ofReal (Real.sqrt t)))

/-- One-dimensional Gaussian heat kernel `p_{t/N}(u) = (2π t / N)^{-1/2} exp(-N u² / (2t))`. -/
def gaussianHeatKernel (t : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t / N))⁻¹ * Real.exp (-(N : ℝ) * u ^ 2 / (2 * t))

/-- Definitional expansion of `ProbabilityTheory.gaussianHeatKernel`. -/
theorem gaussianHeatKernel_def (t : ℝ) (N : ℕ) (u : ℝ) :
    gaussianHeatKernel t N u =
      (Real.sqrt (2 * Real.pi * t / N))⁻¹ * Real.exp (-(N : ℝ) * u ^ 2 / (2 * t)) := (rfl)

/-- The Gaussian heat kernel is everywhere nonnegative. -/
theorem gaussianHeatKernel_nonneg (t : ℝ) (N : ℕ) (u : ℝ) : 0 ≤ gaussianHeatKernel t N u :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

/-- The Gaussian heat kernel is continuous in `u`. -/
theorem continuous_gaussianHeatKernel (t : ℝ) (N : ℕ) : Continuous (gaussianHeatKernel t N) := by
  unfold gaussianHeatKernel; fun_prop

/-- The Gaussian heat kernel is an even function. -/
@[simp] theorem gaussianHeatKernel_neg (t : ℝ) (N : ℕ) (u : ℝ) :
    gaussianHeatKernel t N (-u) = gaussianHeatKernel t N u := by simp [gaussianHeatKernel_def]

/-- For `t > 0` and `N > 0`, `gaussianHeatKernel t N` equals `gaussianPDFReal 0 (t / N)`. -/
theorem gaussianHeatKernel_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N) (u : ℝ) :
    gaussianHeatKernel t N u =
      gaussianPDFReal 0 (NNReal.mk (t / N) (div_nonneg ht.le (Nat.cast_nonneg N))) u := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gaussianHeatKernel_def, gaussianPDFReal_def]
  congr 1
  · congr 2; simp only [NNReal.coe_mk]; ring
  · congr 1; simp only [NNReal.coe_mk, sub_zero]; field_simp [ht.ne', hN0]

/-- For `t > 0` and `N > 0`, `gaussianHeatKernel t N` integrates to `1` over `ℝ`. -/
theorem integral_gaussianHeatKernel {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N) :
    ∫ u : ℝ, gaussianHeatKernel t N u = 1 := by
  let v : ℝ≥0 := NNReal.mk (t / N) (div_nonneg ht.le (Nat.cast_nonneg N))
  have hv : v ≠ 0 := fun h0 ↦ (div_pos ht (Nat.cast_pos.mpr hN)).ne' (congr_arg NNReal.toReal h0)
  simp_rw [gaussianHeatKernel_eq_gaussianPDFReal ht hN]
  exact integral_gaussianPDFReal_eq_one 0 hv

/-- The `j`-th Lagrange biorthogonal polynomial `q_j(v)` of the Johansson kernel. -/
def johanssonDualPoly (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (j : Fin N) (v : ℝ) : ℝ :=
  ∫ y : ℝ, gaussianHeatKernel t N y *
    (∏ m ∈ Finset.univ.erase j,
      (((v : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ)))).re

/-- Definitional expansion of `ProbabilityTheory.johanssonDualPoly`. -/
theorem johanssonDualPoly_def (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (j : Fin N) (v : ℝ) :
    johanssonDualPoly t a j v =
      ∫ y : ℝ, gaussianHeatKernel t N y *
        (∏ m ∈ Finset.univ.erase j,
          (((v : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ)))).re := (rfl)

/-- The finite-`N` Johansson / Brézin--Hikami correlation kernel for `A + √t GUE(N)`. -/
def johanssonKernel (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (u v : ℝ) : ℝ :=
  ∑ j : Fin N, gaussianHeatKernel t N (u - a j) * johanssonDualPoly t a j v

/-- Definitional expansion of `ProbabilityTheory.johanssonKernel`. -/
theorem johanssonKernel_def (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (u v : ℝ) :
    johanssonKernel t a u v =
      ∑ j : Fin N, gaussianHeatKernel t N (u - a j) *
        (∫ y : ℝ, gaussianHeatKernel t N y *
          (∏ m ∈ Finset.univ.erase j,
            (((v : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ)))).re) :=
  (rfl)

/-- Positively oriented contour integral around `[L_left, L_right] × [-H_ht, H_ht]`. -/
def rectContourIntegral (L_left L_right H_ht : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in L_left..L_right, f ((x : ℂ) + ((-H_ht : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in L_left..L_right, f ((x : ℂ) + (H_ht : ℂ) * Complex.I)) +
    Complex.I * (∫ y : ℝ in (-H_ht)..H_ht, f ((L_right : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I * (∫ y : ℝ in (-H_ht)..H_ht, f ((L_left : ℂ) + (y : ℂ) * Complex.I))

/-- Definitional expansion of `ProbabilityTheory.rectContourIntegral`. -/
theorem rectContourIntegral_def (L_left L_right H_ht : ℝ) (f : ℂ → ℂ) :
    rectContourIntegral L_left L_right H_ht f =
      (∫ x : ℝ in L_left..L_right, f ((x : ℂ) + ((-H_ht : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in L_left..L_right, f ((x : ℂ) + (H_ht : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in (-H_ht)..H_ht, f ((L_right : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (-H_ht)..H_ht, f ((L_left : ℂ) + (y : ℂ) * Complex.I)) := (rfl)

/-! ### Rectangle Contour Calculus and 1D Residue Formula -/

private def rectEdge (L R H : ℝ) : Set ℂ :=
  {z | (z.re ∈ Icc L R ∧ (z.im = -H ∨ z.im = H)) ∨ (z.im ∈ Icc (-H) H ∧ (z.re = L ∨ z.re = R))}

private lemma rectEdge_subset_rect {L R H : ℝ} (hLR : L ≤ R) (hH : 0 ≤ H) :
    rectEdge L R H ⊆ Icc L R ×ℂ Icc (-H) H := by
  rintro z (⟨hre, h | h⟩ | ⟨him, h | h⟩) <;>
    exact ⟨by first | exact hre | exact ⟨by linarith, by linarith⟩,
      by first | exact him | exact ⟨by linarith, by linarith⟩⟩

private lemma ofReal_notMem_rectEdge {L R H a : ℝ} (haL : L < a) (haR : a < R) (hH : 0 < H) :
    (a : ℂ) ∉ rectEdge L R H := by
  rintro (⟨_, h | h⟩ | ⟨_, h | h⟩) <;> simp at h <;> linarith

private lemma rectEdge_mem {L R H : ℝ} :
    (∀ x ∈ Icc L R, (x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I ∈ rectEdge L R H) ∧
    (∀ x ∈ Icc L R, (x : ℂ) + (H : ℂ) * Complex.I ∈ rectEdge L R H) ∧
    (∀ y ∈ Icc (-H) H, (R : ℂ) + (y : ℂ) * Complex.I ∈ rectEdge L R H) ∧
    (∀ y ∈ Icc (-H) H, (L : ℂ) + (y : ℂ) * Complex.I ∈ rectEdge L R H) :=
  ⟨fun _ hx ↦ Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩,
   fun _ hx ↦ Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩,
   fun _ hy ↦ Or.inr ⟨by simpa using hy, Or.inr (by simp)⟩,
   fun _ hy ↦ Or.inr ⟨by simpa using hy, Or.inl (by simp)⟩⟩

private lemma rectContourIntegral_congr {L R H : ℝ} (hLR : L ≤ R) (hH : 0 ≤ H) {f g : ℂ → ℂ}
    (h : EqOn f g (rectEdge L R H)) :
    rectContourIntegral L R H f = rectContourIntegral L R H g := by
  have hH' : -H ≤ H := by linarith
  have hm := rectEdge_mem (L := L) (R := R) (H := H)
  have h1 : ∫ x : ℝ in L..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) =
      ∫ x : ℝ in L..R, g ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun x hx ↦ h (hm.1 x (by rwa [Set.uIcc_of_le hLR] at hx))
  have h2 : ∫ x : ℝ in L..R, f ((x : ℂ) + (H : ℂ) * Complex.I) =
      ∫ x : ℝ in L..R, g ((x : ℂ) + (H : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun x hx ↦ h (hm.2.1 x (by rwa [Set.uIcc_of_le hLR] at hx))
  have h3 : ∫ y : ℝ in (-H)..H, f ((R : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ in (-H)..H, g ((R : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun y hy ↦ h (hm.2.2.1 y (by rwa [Set.uIcc_of_le hH'] at hy))
  have h4 : ∫ y : ℝ in (-H)..H, f ((L : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ in (-H)..H, g ((L : ℂ) + (y : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun y hy ↦ h (hm.2.2.2 y (by rwa [Set.uIcc_of_le hH'] at hy))
  simp only [rectContourIntegral_def, h1, h2, h3, h4]

private lemma rectEdge_integrable {L R H : ℝ} (hLR : L ≤ R) (hH : 0 ≤ H) {f : ℂ → ℂ}
    (hf : ContinuousOn f (rectEdge L R H)) :
    IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) volume L R ∧
    IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (H : ℂ) * Complex.I)) volume L R ∧
    IntervalIntegrable (fun y : ℝ ↦ f ((R : ℂ) + (y : ℂ) * Complex.I)) volume (-H) H ∧
    IntervalIntegrable (fun y : ℝ ↦ f ((L : ℂ) + (y : ℂ) * Complex.I)) volume (-H) H := by
  have hH' : -H ≤ H := by linarith
  have hm := rectEdge_mem (L := L) (R := R) (H := H)
  exact ⟨(hf.comp (f := fun x : ℝ ↦ (x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) (by fun_prop) hm.1)
      |>.intervalIntegrable_of_Icc hLR,
    (hf.comp (f := fun x : ℝ ↦ (x : ℂ) + (H : ℂ) * Complex.I) (by fun_prop) hm.2.1)
      |>.intervalIntegrable_of_Icc hLR,
    (hf.comp (f := fun y : ℝ ↦ (R : ℂ) + (y : ℂ) * Complex.I) (by fun_prop) hm.2.2.1)
      |>.intervalIntegrable_of_Icc hH',
    (hf.comp (f := fun y : ℝ ↦ (L : ℂ) + (y : ℂ) * Complex.I) (by fun_prop) hm.2.2.2)
      |>.intervalIntegrable_of_Icc hH'⟩

private lemma rectContourIntegral_eq_zero_of_differentiableOn_off_countable {L R H : ℝ}
    (hLR : L ≤ R) (hH : 0 ≤ H) {f : ℂ → ℂ} {s : Set ℂ} (hs : s.Countable)
    (hc : ContinuousOn f (Icc L R ×ℂ Icc (-H) H))
    (hd : ∀ z ∈ (Ioo L R ×ℂ Ioo (-H) H) \ s, DifferentiableAt ℂ f z) :
    rectContourIntegral L R H f = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
    ⟨L, -H⟩ ⟨R, H⟩ s hs
    (by simpa [Set.uIcc_of_le hLR, Set.uIcc_of_le (by linarith : -H ≤ H)] using hc)
    (by simpa [min_eq_left hLR, max_eq_right hLR,
      min_eq_left (by linarith : -H ≤ H), max_eq_right (by linarith : -H ≤ H)] using hd)
  simpa [rectContourIntegral_def, smul_eq_mul] using h

/-- Cauchy's theorem on the rectangle `[L, R] × [-H, H]`. -/
theorem rectContourIntegral_eq_zero_of_differentiableOn {L R H : ℝ} (hLR : L ≤ R)
    (hH : 0 ≤ H) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Icc L R ×ℂ Icc (-H) H)) :
    rectContourIntegral L R H f = 0 :=
  rectContourIntegral_eq_zero_of_differentiableOn_off_countable hLR hH countable_empty
    hf.continuousOn fun _ hz ↦ hf.differentiableAt (Filter.mem_of_superset
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz.1)
      fun _ hw ↦ ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)

private lemma rectContourIntegral_const_mul (L R H : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    rectContourIntegral L R H (fun z ↦ c * f z) = c * rectContourIntegral L R H f := by
  simp only [rectContourIntegral_def, intervalIntegral.integral_const_mul]; ring

private lemma rectContourIntegral_add {L R H : ℝ} (hLR : L ≤ R) (hH : 0 ≤ H) {f g : ℂ → ℂ}
    (hf : ContinuousOn f (rectEdge L R H)) (hg : ContinuousOn g (rectEdge L R H)) :
    rectContourIntegral L R H (fun z ↦ f z + g z) =
      rectContourIntegral L R H f + rectContourIntegral L R H g := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := rectEdge_integrable hLR hH hf
  obtain ⟨hg₁, hg₂, hg₃, hg₄⟩ := rectEdge_integrable hLR hH hg
  simp only [rectContourIntegral_def, intervalIntegral.integral_add hf₁ hg₁,
    intervalIntegral.integral_add hf₂ hg₂, intervalIntegral.integral_add hf₃ hg₃,
    intervalIntegral.integral_add hf₄ hg₄]; ring

private lemma rectContourIntegral_sum {ι : Type*} (s : Finset ι) {L R H : ℝ} (hLR : L ≤ R)
    (hH : 0 ≤ H) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, ContinuousOn (f i) (rectEdge L R H)) :
    rectContourIntegral L R H (fun z ↦ ∑ i ∈ s, f i z) =
      ∑ i ∈ s, rectContourIntegral L R H (f i) := by
  simp only [rectContourIntegral_def]
  rw [intervalIntegral.integral_finsetSum (fun i hi ↦ (rectEdge_integrable hLR hH (hf i hi)).1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (rectEdge_integrable hLR hH (hf i hi)).2.1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (rectEdge_integrable hLR hH (hf i hi)).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi ↦ (rectEdge_integrable hLR hH (hf i hi)).2.2.2)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

private lemma intervalIntegral_div_sq_add_sq (a b c : ℝ) (hc : c ≠ 0) :
    ∫ x : ℝ in a..b, c / (x ^ 2 + c ^ 2) = Real.arctan (b / c) - Real.arctan (a / c) := by
  have hcont : Continuous fun x : ℝ ↦ c / (x ^ 2 + c ^ 2) :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const) fun x ↦ by positivity
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Real.arctan (x / c))
    (fun x _ ↦ ?_) (hcont.intervalIntegrable a b)
  refine ((Real.hasDerivAt_arctan (x / c)).comp x ((hasDerivAt_id x).div_const c)).congr_deriv ?_
  have hpos : x ^ 2 + c ^ 2 ≠ 0 := by positivity
  field_simp [hc, hpos]; ring

private lemma rectContourIntegral_inv_sub_ofReal {L R H a : ℝ}
    (haL : L < a) (haR : a < R) (hH : 0 < H) :
    rectContourIntegral L R H (fun z ↦ (z - (a : ℂ))⁻¹) = 2 * (Real.pi : ℂ) * Complex.I := by
  have hhoriz : (∫ x : ℝ in L..R, ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I - (a : ℂ))⁻¹) -
      (∫ x : ℝ in L..R, ((x : ℂ) + (H : ℂ) * Complex.I - (a : ℂ))⁻¹) =
      2 * Complex.I * ((Real.arctan ((R - a) / H) - Real.arctan ((L - a) / H) : ℝ) : ℂ) := by
    have hne (s : ℝ) (hs : s ≠ 0) (x : ℝ) :
        (x : ℂ) + (s : ℂ) * Complex.I - (a : ℂ) ≠ 0 := fun h ↦ by
      have := congr_arg Complex.im h; simp [hs] at this
    rw [← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable
        (by fun_prop (disch := exact hne (-H) (neg_ne_zero.mpr hH.ne'))) _ _)
      (Continuous.intervalIntegrable (by fun_prop (disch := exact hne H hH.ne')) _ _)]
    have hpt (x : ℝ) : ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I - (a : ℂ))⁻¹ -
        ((x : ℂ) + (H : ℂ) * Complex.I - (a : ℂ))⁻¹ =
        (2 * Complex.I) * (((H / ((x - a) ^ 2 + H ^ 2) : ℝ) : ℂ)) := by
      have h1 := hne (-H) (neg_ne_zero.mpr hH.ne') x; have h2 := hne H hH.ne' x
      have hprod : ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I - (a : ℂ)) *
          ((x : ℂ) + (H : ℂ) * Complex.I - (a : ℂ)) = (((x - a) ^ 2 + H ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -((H : ℂ) ^ 2) * Complex.I_sq
      rw [inv_sub_inv h1 h2, hprod]; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ H / (u ^ 2 + H ^ 2)) a,
      intervalIntegral_div_sq_add_sq _ _ H hH.ne']
  have hvert (d : ℝ) (hd : d ≠ 0) :
      Complex.I * (∫ y : ℝ in (-H)..H, ((d : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        2 * Complex.I * ((Real.arctan (H / d) : ℝ) : ℂ) := by
    have hpt (y : ℝ) : Complex.I * ((d : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        ((y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) + Complex.I * ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) := by
      have h1 : (d : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
        have := congr_arg Complex.re h; simp [hd] at this
      have hdenC : ((y ^ 2 + d ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [← div_eq_mul_inv, div_eq_iff h1]; push_cast
      have hnum : ((y : ℂ) / ((y : ℂ) ^ 2 + (d : ℂ) ^ 2) +
            Complex.I * ((d : ℂ) / ((y : ℂ) ^ 2 + (d : ℂ) ^ 2))) *
          ((d : ℂ) + (y : ℂ) * Complex.I) =
          (((y : ℂ) + Complex.I * (d : ℂ)) * ((d : ℂ) + (y : ℂ) * Complex.I)) /
            ((y : ℂ) ^ 2 + (d : ℂ) ^ 2) := by ring
      rw [hnum, eq_div_iff (by exact_mod_cast hdenC)]
      linear_combination -(y : ℂ) * (d : ℂ) * Complex.I_sq
    have hcd1 : Continuous fun y : ℝ ↦ ((y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_id.div ((continuous_id.pow 2).add continuous_const) fun _ ↦ by positivity)
    have hcd2 : Continuous fun y : ℝ ↦ Complex.I * ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.div ((continuous_id.pow 2).add continuous_const) fun _ ↦ by positivity))
    rw [← intervalIntegral.integral_const_mul]; simp_rw [hpt]
    rw [intervalIntegral.integral_add (hcd1.intervalIntegrable _ _) (hcd2.intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    have hodd : ∫ y : ℝ in (-H)..H, y / (y ^ 2 + d ^ 2) = 0 := by
      have hc := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ y / (y ^ 2 + d ^ 2)) (a := -H) (b := H)
      simp only [neg_neg, neg_sq, neg_div, intervalIntegral.integral_neg] at hc; linarith
    rw [hodd, Complex.ofReal_zero, zero_add, intervalIntegral_div_sq_add_sq _ _ d hd,
      neg_div, Real.arctan_neg, sub_neg_eq_add, ← two_mul]; push_cast; ring
  have h1 : Real.arctan ((R - a) / H) + Real.arctan (H / (R - a)) = Real.pi / 2 := by
    rw [show H / (R - a) = ((R - a) / H)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos (sub_pos.mpr haR) hH)]; ring
  have h2 : -Real.arctan ((L - a) / H) - Real.arctan (H / (L - a)) = Real.pi / 2 := by
    rw [show H / (L - a) = ((L - a) / H)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr haL) hH)]; ring
  have hR : Complex.I * (∫ y : ℝ in (-H)..H, ((R : ℂ) + (y : ℂ) * Complex.I - (a : ℂ))⁻¹) =
      2 * Complex.I * ((Real.arctan (H / (R - a)) : ℝ) : ℂ) := by
    convert hvert (R - a) (sub_pos.mpr haR).ne' using 2
    exact intervalIntegral.integral_congr fun y _ ↦ by push_cast; ring_nf
  have hL : Complex.I * (∫ y : ℝ in (-H)..H, ((L : ℂ) + (y : ℂ) * Complex.I - (a : ℂ))⁻¹) =
      2 * Complex.I * ((Real.arctan (H / (L - a)) : ℝ) : ℂ) := by
    convert hvert (L - a) (sub_neg.mpr haL).ne using 2
    exact intervalIntegral.integral_congr fun y _ ↦ by push_cast; ring_nf
  rw [rectContourIntegral_def, hhoriz, hR, hL]
  calc 2 * Complex.I * ((Real.arctan ((R - a) / H) - Real.arctan ((L - a) / H) : ℝ) : ℂ) +
        2 * Complex.I * ((Real.arctan (H / (R - a)) : ℝ) : ℂ) -
        2 * Complex.I * ((Real.arctan (H / (L - a)) : ℝ) : ℂ)
      = 2 * Complex.I * (((Real.arctan ((R - a) / H) + Real.arctan (H / (R - a))) +
          (-Real.arctan ((L - a) / H) - Real.arctan (H / (L - a))) : ℝ) : ℂ) := by push_cast; ring
    _ = 2 * (Real.pi : ℂ) * Complex.I := by rw [h1, h2]; push_cast; ring

private lemma rectContourIntegral_div_sub_ofReal {L R H a : ℝ}
    (haL : L < a) (haR : a < R) (hH : 0 < H) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Icc L R ×ℂ Icc (-H) H)) :
    rectContourIntegral L R H (fun z ↦ g z / (z - (a : ℂ))) =
      2 * (Real.pi : ℂ) * Complex.I * g (a : ℂ) := by
  have hLR : L ≤ R := (haL.trans haR).le
  have hsub : Ioo L R ×ℂ Ioo (-H) H ⊆ Icc L R ×ℂ Icc (-H) H :=
    fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hnhds : Icc L R ×ℂ Icc (-H) H ∈ 𝓝 (a : ℂ) := Filter.mem_of_superset
    ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨⟨haL, haR⟩, ⟨by simp [hH], by simp [hH]⟩⟩) hsub
  have hh_cont : ContinuousOn (dslope g (a : ℂ)) (Icc L R ×ℂ Icc (-H) H) :=
    (continuousOn_dslope hnhds).mpr ⟨hg.continuousOn, hg.differentiableAt hnhds⟩
  have hh_zero : rectContourIntegral L R H (dslope g (a : ℂ)) = 0 :=
    rectContourIntegral_eq_zero_of_differentiableOn_off_countable hLR hH.le
      (countable_singleton (a : ℂ)) hh_cont fun z hz ↦ by
      have hgz := hg.differentiableAt (Filter.mem_of_superset
        ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz.1) hsub)
      exact ((hgz.sub (differentiableAt_const (g (a : ℂ)))).div
        (differentiableAt_id.sub (differentiableAt_const (a : ℂ)))
        (sub_ne_zero.mpr hz.2)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_ne.mem_nhds hz.2] with w hw
          simp [dslope_of_ne, hw, slope_def_field])
  have hne_edge : ∀ z ∈ rectEdge L R H, z ≠ (a : ℂ) := fun z hz h ↦
    ofReal_notMem_rectEdge haL haR hH (by rwa [← h])
  have hsplit : rectContourIntegral L R H (fun z ↦ g z / (z - (a : ℂ))) =
      rectContourIntegral L R H (fun z ↦ dslope g (a : ℂ) z + g (a : ℂ) * (z - (a : ℂ))⁻¹) :=
    rectContourIntegral_congr hLR hH.le fun z hz ↦ by
      have hne := hne_edge z hz
      simp only [dslope_of_ne _ hne, slope_def_field]
      have hsub0 : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub0]; ring
  have hinv_cont : ContinuousOn (fun z : ℂ ↦ g (a : ℂ) * (z - (a : ℂ))⁻¹) (rectEdge L R H) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz ↦ sub_ne_zero.mpr (hne_edge z hz))
  rw [hsplit, rectContourIntegral_add hLR hH.le (hh_cont.mono (rectEdge_subset_rect hLR hH.le))
    hinv_cont, hh_zero, zero_add, rectContourIntegral_const_mul,
    rectContourIntegral_inv_sub_ofReal haL haR hH]; ring

private lemma dividedDiff_inv_sub {K : Type*} [Field K] :
    ∀ {N : ℕ}, 0 < N → ∀ {a : Fin N → K}, Function.Injective a → ∀ {z : K},
      (∀ j, z ≠ a j) →
      Lagrange.dividedDiff a (fun x ↦ (z - x)⁻¹) = (∏ j : Fin N, (z - a j))⁻¹ := by
  intro N hN; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction m with
  | zero => intro a _ z _; simp [Lagrange.dividedDiff_apply]
  | succ m ih =>
    intro a ha z hz
    have hstep := Lagrange.sub_mul_dividedDiff_tail_init ha (fun x ↦ (z - x)⁻¹)
    have ht := ih (Nat.succ_pos m) (a := Fin.tail a) (ha.comp (Fin.succ_injective _))
      (fun j ↦ hz j.succ)
    have hi := ih (Nat.succ_pos m) (a := Fin.init a) (ha.comp (Fin.castSucc_injective _))
      (fun j ↦ hz j.castSucc)
    rw [ht, hi] at hstep
    have h1 : (∏ j : Fin (m + 1), (z - Fin.tail a j))⁻¹ =
        (z - a 0) * (∏ j : Fin (m + 2), (z - a j))⁻¹ := by
      simp only [Fin.tail]
      rw [eq_comm, Fin.prod_univ_succ, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr (hz 0)), one_mul]
    have h2 : (∏ j : Fin (m + 1), (z - Fin.init a j))⁻¹ =
        (z - a (Fin.last (m + 1))) * (∏ j : Fin (m + 2), (z - a j))⁻¹ := by
      simp only [Fin.init]
      rw [eq_comm, Fin.prod_univ_castSucc (n := m + 1), mul_inv,
        mul_comm _ (z - a (Fin.last (m + 1)))⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr (hz (Fin.last (m + 1)))), one_mul]
    refine mul_left_cancel₀ (sub_ne_zero.mpr (ha.ne Fin.last_pos.ne')) (hstep.trans ?_)
    rw [h1, h2]; ring

/-- Residue formula for `rectContourIntegral` of `g(z) / ∏ (z - a_j)` with distinct real poles. -/
theorem rectContourIntegral_div_prod_sub_ofReal {N : ℕ} (hN : 0 < N) {L R H : ℝ}
    (hH : 0 < H) {a : Fin N → ℝ} (ha : Function.Injective a) (haL : ∀ j, L < a j)
    (haR : ∀ j, a j < R) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Icc L R ×ℂ Icc (-H) H)) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        rectContourIntegral L R H (fun z ↦ g z / ∏ j : Fin N, (z - (a j : ℂ))) =
      ∑ j : Fin N, g (a j : ℂ) / ∏ m ∈ Finset.univ.erase j, ((a j : ℂ) - (a m : ℂ)) := by
  have hLR : L ≤ R := ((haL ⟨0, hN⟩).trans (haR ⟨0, hN⟩)).le
  have hne (z : ℂ) (hz : z ∈ rectEdge L R H) (j : Fin N) : z ≠ (a j : ℂ) := fun h ↦
    ofReal_notMem_rectEdge (haL j) (haR j) hH (by rwa [← h])
  have hrew := rectContourIntegral_congr hLR hH.le (f := fun z ↦ g z / ∏ j : Fin N, (z - (a j : ℂ)))
    (g := fun z ↦ ∑ j : Fin N,
      (∏ m ∈ Finset.univ.erase j, ((a j : ℂ) - (a m : ℂ)))⁻¹ * (g z / (z - (a j : ℂ))))
    fun z hz ↦ by
      dsimp only
      rw [div_eq_mul_inv,
        ← dividedDiff_inv_sub hN (a := fun j : Fin N ↦ (a j : ℂ))
          (Complex.ofReal_injective.comp ha) (hne z hz), Lagrange.dividedDiff_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_inv_distrib, div_eq_mul_inv]; ring
  rw [hrew, rectContourIntegral_sum Finset.univ hLR hH.le
    (f := fun j z ↦
      (∏ m ∈ Finset.univ.erase j, ((a j : ℂ) - (a m : ℂ)))⁻¹ * (g z / (z - (a j : ℂ))))
    fun j _ ↦ continuousOn_const.mul ((hg.continuousOn.mono (rectEdge_subset_rect hLR hH.le)).div
      (continuousOn_id.sub continuousOn_const) fun z hz ↦ sub_ne_zero.mpr (hne z hz j))]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rectContourIntegral_const_mul, rectContourIntegral_div_sub_ofReal (haL j) (haR j) hH hg,
    div_eq_mul_inv]; field_simp [h2pi]

/-! ### Gaussian Decay, Vertical Line Shift, and Exact Double Contour Identity -/

/-- Polynomial-times-Gaussian integrability `(1 + |y|)^m * exp(-b * y^2)` for `b > 0`. -/
theorem integrable_one_add_abs_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ m * Real.exp (-b * y ^ 2)) volume := by
  have hpoly (y : ℝ) : (1 + |y|) ^ m * Real.exp (-b * y ^ 2) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (|y| ^ k * Real.exp (-b * y ^ 2)) := by
    rw [add_comm 1 |y|, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp; ring
  simp_rw [hpoly]
  refine integrable_finsetSum _ fun k _ ↦ ?_
  have hk : Integrable (fun y : ℝ ↦ |y| ^ k * Real.exp (-b * y ^ 2)) volume := by
    have h0 := (integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])).norm
    refine h0.congr (ae_of_all _ fun y ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow,
      abs_of_pos (Real.exp_pos _), neg_mul]
  exact hk.const_mul _

private lemma re_mul_add_I_sub_sq (α x y v : ℝ) :
    ((α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2).re =
      α * (x - v) ^ 2 - α * y ^ 2 := by
  have h : (α : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2 =
      ((α * (x - v) ^ 2 - α * y ^ 2 : ℝ) : ℂ) +
        ((2 * α * (x - v) * y : ℝ) : ℂ) * Complex.I := by
    push_cast; have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination ((α : ℂ) * (y : ℂ) ^ 2) * hI
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]

private lemma norm_poly_eval_add_I_le (S : Polynomial ℂ) {R : ℝ} (hR : 0 ≤ R) {x : ℝ}
    (hx : x ∈ Icc (-R) R) (y : ℝ) :
    ‖S.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖) * (1 + R) ^ S.natDegree *
        (1 + |y|) ^ S.natDegree := by
  have hw : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ (1 + R) * (1 + |y|) := by
    calc ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp [Complex.norm_real]
      _ ≤ (1 + R) * (1 + |y|) := by nlinarith [abs_le.mpr hx, abs_nonneg y]
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (S.natDegree + 1), S.coeff k * ((x : ℂ) + (y : ℂ) * Complex.I) ^ k‖
      ≤ ∑ k ∈ Finset.range (S.natDegree + 1),
          ‖S.coeff k‖ * ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ k :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul, norm_pow])
    _ ≤ ∑ k ∈ Finset.range (S.natDegree + 1),
          ‖S.coeff k‖ * ((1 + R) * (1 + |y|)) ^ S.natDegree :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) hw k).trans
            (pow_le_pow_right₀ (by nlinarith [abs_nonneg y])
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_pow, mul_assoc]

private lemma integral_vertical_shift_of_poly_gaussian {b : ℝ} (hb : 0 < b) (v : ℝ)
    (P : Polynomial ℂ) (c : ℝ) :
    ∫ y : ℝ, Complex.exp ((b : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
        P.eval ((c : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ, Complex.exp (-(b : ℂ) * (y : ℂ) ^ 2) * P.eval ((v : ℂ) + (y : ℂ) * Complex.I) := by
  let f : ℂ → ℂ := fun w ↦ Complex.exp ((b : ℂ) * (w - (v : ℂ)) ^ 2) * P.eval w
  let Q : Polynomial ℂ :=
    Polynomial.C (2 * (b : ℂ)) * (Polynomial.X - Polynomial.C (v : ℂ)) * P + P.derivative
  have hf_deriv (w : ℂ) :
      HasDerivAt f (Complex.exp ((b : ℂ) * (w - (v : ℂ)) ^ 2) * Q.eval w) w := by
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((b : ℂ) * (w - (v : ℂ)) ^ 2))
        (Complex.exp ((b : ℂ) * (w - (v : ℂ)) ^ 2) * (2 * (b : ℂ) * (w - (v : ℂ)))) w := by
      have hsq : HasDerivAt (fun w : ℂ ↦ (b : ℂ) * (w - (v : ℂ)) ^ 2)
          (2 * (b : ℂ) * (w - (v : ℂ))) w := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          (((hasDerivAt_id w).sub_const (v : ℂ)).pow 2).const_mul (b : ℂ)
      exact hsq.cexp
    refine (h1.mul (Polynomial.hasDerivAt P w)).congr_deriv ?_
    simp [Q]; ring
  have hpoly_bound (R : ℝ) (hR : 0 ≤ R) (S : Polynomial ℂ) :
      ∃ C : ℝ, ∀ x ∈ Icc (-R) R, ∀ y : ℝ,
        ‖Complex.exp ((b : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
            S.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C * ((1 + |y|) ^ S.natDegree * Real.exp (-b * y ^ 2)) := by
    refine ⟨Real.exp (b * (R + |v|) ^ 2) *
        (∑ k ∈ Finset.range (S.natDegree + 1), ‖S.coeff k‖) * (1 + R) ^ S.natDegree,
      fun x hx y ↦ ?_⟩
    rw [norm_mul, Complex.norm_exp, re_mul_add_I_sub_sq, sub_eq_add_neg, Real.exp_add]
    have hxv : (x - v) ^ 2 ≤ (R + |v|) ^ 2 := by
      have : |x - v| ≤ R + |v| := (abs_sub x v).trans (by linarith [abs_le.mpr hx])
      nlinarith [sq_abs (x - v), abs_nonneg (x - v)]
    have hexp_le : Real.exp (b * (x - v) ^ 2) * Real.exp (-(b * y ^ 2)) ≤
        Real.exp (b * (R + |v|) ^ 2) * Real.exp (-b * y ^ 2) := by
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_nonneg _)
    calc Real.exp (b * (x - v) ^ 2) * Real.exp (-(b * y ^ 2)) *
            ‖S.eval ((x : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (Real.exp (b * (R + |v|) ^ 2) * Real.exp (-b * y ^ 2)) * _ :=
          mul_le_mul hexp_le (norm_poly_eval_add_I_le S hR hx y) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hint_poly (S : Polynomial ℂ) (x : ℝ) :
      Integrable (fun y : ℝ ↦
        Complex.exp ((b : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
          S.eval ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
    obtain ⟨C, hC⟩ := hpoly_bound |x| (abs_nonneg x) S
    exact ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq hb S.natDegree).const_mul C).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ hC x ⟨neg_abs_le x, le_abs_self x⟩ y)
  have hderiv_zero (x₀ : ℝ) :
      HasDerivAt (fun x : ℝ ↦ ∫ y : ℝ, f ((x : ℂ) + (y : ℂ) * Complex.I)) 0 x₀ := by
    obtain ⟨C, hC⟩ := hpoly_bound (|x₀| + 1) (by positivity) Q
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I))
      (F' := fun x y : ℝ ↦
        Complex.exp ((b : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
          Q.eval ((x : ℂ) + (y : ℂ) * Complex.I))
      (bound := fun y : ℝ ↦ C * ((1 + |y|) ^ Q.natDegree * Real.exp (-b * y ^ 2)))
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (hint_poly P x).aestronglyMeasurable)
      (hint_poly P x₀) (hint_poly Q x₀).aestronglyMeasurable
      (ae_of_all _ fun y x hx ↦ hC x (by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        exact ⟨by linarith [neg_abs_le x₀, (abs_lt.mp hx).1],
          by linarith [le_abs_self x₀, (abs_lt.mp hx).2]⟩) y)
      ((integrable_one_add_abs_pow_mul_exp_neg_mul_sq hb Q.natDegree).const_mul C)
      (ae_of_all _ fun y x _ ↦ by
        have h1 := ((hf_deriv ((x : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp x
          (((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)).hasFDerivAt)
        simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
          using h1.hasDerivAt)
    have hint_eq_zero : ∫ y : ℝ, Complex.exp ((b : ℂ) *
        ((x₀ : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
        Q.eval ((x₀ : ℂ) + (y : ℂ) * Complex.I) = 0 := by
      have hI : ∫ y : ℝ, Complex.I * (Complex.exp ((b : ℂ) *
          ((x₀ : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
          Q.eval ((x₀ : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
        integral_eq_zero_of_hasDerivAt_of_integrable
          (f := fun y : ℝ ↦ f ((x₀ : ℂ) + (y : ℂ) * Complex.I))
          (fun y ↦ by
            have h1 := ((hf_deriv ((x₀ : ℂ) + (y : ℂ) * Complex.I)).hasFDerivAt.restrictScalars
              ℝ).comp y ((((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
                (x₀ : ℂ)).hasFDerivAt)
            simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
              mul_comm Complex.I] using h1.hasDerivAt)
          ((hint_poly Q x₀).const_mul Complex.I) (hint_poly P x₀)
      rw [integral_const_mul] at hI
      exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
    simpa [hint_eq_zero] using hdom.2
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hderiv_zero x).differentiableAt)
    (fun x ↦ (hderiv_zero x).deriv) c v
  exact hconst.trans (integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only [f]; congr 2; have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (b : ℂ) * (y : ℂ) ^ 2 * hI))

/-- The complex-valued Lagrange Gaussian integral defining `johanssonDualPoly` is purely real. -/
theorem johanssonDualPoly_eq_complex {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℝ) (j : Fin N) (v : ℝ) :
    ((johanssonDualPoly t a j v : ℝ) : ℂ) =
      ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
        ∏ m ∈ Finset.univ.erase j,
          (((v : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) := by
  let P : Polynomial ℂ := ∏ m ∈ Finset.univ.erase j,
    Polynomial.C (((a j : ℂ) - (a m : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (a m : ℂ))
  have hP (w : ℂ) : P.eval w =
      ∏ m ∈ Finset.univ.erase j, ((w - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) := by
    simp [P, Polynomial.eval_prod, div_eq_inv_mul]
  have hb : 0 < (N : ℝ) / (2 * t) := div_pos (Nat.cast_pos.mpr hN) (by positivity)
  have hint : Integrable (fun y : ℝ ↦ (gaussianHeatKernel t N y : ℂ) *
      P.eval ((v : ℂ) + (y : ℂ) * Complex.I)) volume := by
    refine (((integrable_one_add_abs_pow_mul_exp_neg_mul_sq hb P.natDegree).const_mul
      ((∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖) * (1 + |v|) ^ P.natDegree)).const_mul
      (Real.sqrt (2 * Real.pi * t / N))⁻¹).mono'
      (Continuous.aestronglyMeasurable ((Complex.continuous_ofReal.comp
        (by unfold gaussianHeatKernel; fun_prop)).mul (by fun_prop))) (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianHeatKernel_nonneg t N y)]
    calc gaussianHeatKernel t N y * ‖P.eval ((v : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ gaussianHeatKernel t N y * _ := mul_le_mul_of_nonneg_left
          (norm_poly_eval_add_I_le P (abs_nonneg v) ⟨neg_abs_le v, le_abs_self v⟩ y)
          (gaussianHeatKernel_nonneg t N y)
      _ = _ := by rw [gaussianHeatKernel_def]; ring_nf
  have hre : johanssonDualPoly t a j v =
      (∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) * P.eval ((v : ℂ) + (y : ℂ) * Complex.I)).re := by
    rw [johanssonDualPoly_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ hint]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [hP, Complex.reCLM_apply, Complex.mul_re])
  have him : (∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
      P.eval ((v : ℂ) + (y : ℂ) * Complex.I)).im = 0 := by
    have hconj : (starRingEnd ℂ) (∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) *
        P.eval ((v : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ, (gaussianHeatKernel t N y : ℂ) * P.eval ((v : ℂ) + (y : ℂ) * Complex.I) := by
      rw [← integral_conj]
      calc ∫ y : ℝ, (starRingEnd ℂ) ((gaussianHeatKernel t N y : ℂ) *
              P.eval ((v : ℂ) + (y : ℂ) * Complex.I))
          = ∫ y : ℝ, (gaussianHeatKernel t N (-y) : ℂ) *
              P.eval ((v : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) :=
            integral_congr_ae (ae_of_all _ fun y ↦ by
              simp only [hP, map_mul, map_prod, map_div₀, map_sub, map_add, Complex.conj_ofReal,
                Complex.conj_I, Complex.ofReal_neg, gaussianHeatKernel_neg]
              congr 1; refine Finset.prod_congr rfl fun m _ ↦ ?_; ring_nf)
        _ = _ := integral_neg_eq_self (fun y : ℝ ↦ (gaussianHeatKernel t N y : ℂ) *
              P.eval ((v : ℂ) + (y : ℂ) * Complex.I)) volume
    have := congr_arg Complex.im hconj; simp only [Complex.conj_im] at this; linarith
  simp_rw [← hP]
  exact Complex.ext (by rw [Complex.ofReal_re, hre]) (by rw [Complex.ofReal_im, him])

/-- **Exact double contour integral identity** for `johanssonKernel t a u v` around any rectangle
`[L_left, L_right] × [-H_ht, H_ht]` strictly enclosing `{a j}` to the left of `Re w = c`. -/
theorem johanssonKernel_eq_double_contour {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t)
    {a : Fin N → ℝ} (ha : Function.Injective a) {L_left L_right H_ht c : ℝ}
    (haL : ∀ j, L_left < a j) (haR : ∀ j, a j < L_right) (hLc : L_right < c) (hH : 0 < H_ht)
    (u v : ℝ) :
    johanssonKernel t a u v =
      ((N : ℝ) / (2 * Real.pi * t)) *
        (∫ y : ℝ, (2 * Real.pi * Complex.I)⁻¹ *
          rectContourIntegral L_left L_right H_ht
            (fun z ↦ Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
                (((c : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2 - (z - (u : ℂ)) ^ 2)) /
                ((c : ℂ) + (y : ℂ) * Complex.I - z) *
              ∏ m : Fin N,
                (((c : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) / (z - (a m : ℂ))))).re := by
  have hb : 0 < (N : ℝ) / (2 * t) := div_pos (Nat.cast_pos.mpr hN) (by positivity)
  have hα : ((N : ℂ) / (2 * (t : ℂ))) = (((N : ℝ) / (2 * t) : ℝ) : ℂ) := by push_cast; ring
  let P (j : Fin N) : Polynomial ℂ := ∏ m ∈ Finset.univ.erase j,
    Polynomial.C (((a j : ℂ) - (a m : ℂ))⁻¹) * (Polynomial.X - Polynomial.C (a m : ℂ))
  have hP (j : Fin N) (w : ℂ) : (P j).eval w =
      ∏ m ∈ Finset.univ.erase j, ((w - (a m : ℂ)) / ((a j : ℂ) - (a m : ℂ))) := by
    simp [P, Polynomial.eval_prod, div_eq_inv_mul]
  have hinner (y : ℝ) :
      (2 * Real.pi * Complex.I)⁻¹ *
        rectContourIntegral L_left L_right H_ht
          (fun z ↦ Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
              (((c : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2 - (z - (u : ℂ)) ^ 2)) /
              ((c : ℂ) + (y : ℂ) * Complex.I - z) *
            ∏ m : Fin N, (((c : ℂ) + (y : ℂ) * Complex.I - (a m : ℂ)) / (z - (a m : ℂ)))) =
      ∑ j : Fin N,
        Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
          (Complex.exp ((((N : ℝ) / (2 * t) : ℝ) : ℂ) *
              ((c : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
            (P j).eval ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    set w : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
    let g : ℂ → ℂ := fun z ↦
      Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * ((w - (v : ℂ)) ^ 2 - (z - (u : ℂ)) ^ 2)) /
        (w - z) * ∏ m : Fin N, (w - (a m : ℂ))
    have hg_diff : DifferentiableOn ℂ g (Icc L_left L_right ×ℂ Icc (-H_ht) H_ht) :=
      ((Differentiable.differentiableOn (by fun_prop)).div
        (differentiableOn_const w |>.sub differentiableOn_id) fun z hz h0 ↦ by
          dsimp only [Pi.sub_apply, id_eq] at h0
          have := congr_arg Complex.re (sub_eq_zero.mp h0)
          simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
          linarith [hz.1.2]).mul (differentiableOn_const _)
    have hrew : (fun z ↦ Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
          ((w - (v : ℂ)) ^ 2 - (z - (u : ℂ)) ^ 2)) / (w - z) *
          ∏ m : Fin N, ((w - (a m : ℂ)) / (z - (a m : ℂ)))) =
        fun z ↦ g z / ∏ m : Fin N, (z - (a m : ℂ)) := by
      ext z; simp only [g, Finset.prod_div_distrib]; ring
    rw [hrew, rectContourIntegral_div_prod_sub_ofReal hN hH ha haL haR hg_diff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hwaj : w - (a j : ℂ) ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.re (sub_eq_zero.mp h0)
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
      linarith [haR j]
    dsimp only [g]; rw [hP j w, ← hα,
      ← Finset.mul_prod_erase Finset.univ (fun m ↦ w - (a m : ℂ)) (Finset.mem_univ j),
      Finset.prod_div_distrib]
    have hexp : Complex.exp (((N : ℂ) / (2 * (t : ℂ))) *
        ((w - (v : ℂ)) ^ 2 - ((a j : ℂ) - (u : ℂ)) ^ 2)) =
        Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
          Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * (w - (v : ℂ)) ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; field_simp [hwaj]
  have hterm_int (j : Fin N) : Integrable (fun y : ℝ ↦
      Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
        (Complex.exp ((((N : ℝ) / (2 * t) : ℝ) : ℂ) *
            ((c : ℂ) + (y : ℂ) * Complex.I - (v : ℂ)) ^ 2) *
          (P j).eval ((c : ℂ) + (y : ℂ) * Complex.I))) volume := by
    let Q := P j
    refine ((((integrable_one_add_abs_pow_mul_exp_neg_mul_sq hb Q.natDegree).const_mul
      ((∑ k ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff k‖) * (1 + |c|) ^ Q.natDegree)).const_mul
      (Real.exp (((N : ℝ) / (2 * t)) * (c - v) ^ 2))).mono' (by fun_prop)
      (ae_of_all _ fun y ↦ by
        rw [norm_mul, Complex.norm_exp, re_mul_add_I_sub_sq, sub_eq_add_neg, Real.exp_add]
        have hle := norm_poly_eval_add_I_le Q (abs_nonneg c) ⟨neg_abs_le c, le_abs_self c⟩ y
        have hpos : 0 ≤ Real.exp (((N : ℝ) / (2 * t)) * (c - v) ^ 2) *
            Real.exp (-(((N : ℝ) / (2 * t)) * y ^ 2)) := by positivity
        exact (mul_le_mul_of_nonneg_left hle hpos).trans_eq (by rw [← neg_mul]; ring))).const_mul _
  simp_rw [hinner]
  rw [integral_finsetSum _ fun j _ ↦ hterm_int j]
  simp_rw [integral_const_mul, integral_vertical_shift_of_poly_gaussian hb v]
  have hconstC : (((N : ℝ) / (2 * Real.pi * t) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) := by
    have hconst : (N : ℝ) / (2 * Real.pi * t) =
        (Real.sqrt (2 * Real.pi * t / N))⁻¹ * (Real.sqrt (2 * Real.pi * t / N))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), inv_div]
    exact_mod_cast hconst
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgauss (z : ℝ) : ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
      Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (z : ℂ) ^ 2) =
        (gaussianHeatKernel t N z : ℂ) := by
    rw [gaussianHeatKernel_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
    congr 1; exact congr_arg Complex.exp (by push_cast; ring)
  have hprod_eq : (((N : ℝ) / (2 * Real.pi * t) : ℝ) : ℂ) *
      (Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
        ∫ y : ℝ, Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (y : ℂ) ^ 2) *
          (P j).eval ((v : ℂ) + (y : ℂ) * Complex.I)) =
      (gaussianHeatKernel t N (u - a j) : ℂ) * ((johanssonDualPoly t a j v : ℝ) : ℂ) := by
    rw [johanssonDualPoly_eq_complex ht hN a j v, hconstC]
    have hrew : (((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
          ((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ)) *
        (Complex.exp (-((N : ℂ) / (2 * (t : ℂ))) * ((u : ℂ) - (a j : ℂ)) ^ 2) *
          ∫ y : ℝ, Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (y : ℂ) ^ 2) *
            (P j).eval ((v : ℂ) + (y : ℂ) * Complex.I)) =
        (((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
          Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (((u - a j : ℝ) : ℂ)) ^ 2)) *
        (((Real.sqrt (2 * Real.pi * t / N))⁻¹ : ℂ) *
          ∫ y : ℝ, Complex.exp (-(((N : ℝ) / (2 * t) : ℝ) : ℂ) * (y : ℂ) ^ 2) *
            (P j).eval ((v : ℂ) + (y : ℂ) * Complex.I)) := by push_cast; ring
    rw [hrew, hgauss (u - a j), ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [← mul_assoc, hgauss y, hP j])
  have hre := congr_arg Complex.re hprod_eq
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  exact hre.symm


end ProbabilityTheory
