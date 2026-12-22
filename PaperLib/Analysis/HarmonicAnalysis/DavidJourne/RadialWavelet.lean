module

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.Analysis.Fourier.ChangeOfVariables

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Smooth Radial Wavelet Family, Radial Pushforward, and Exact Calderón Square Function

Constructs the smooth radial compactly supported mean-zero analyzing wavelet family on any
nontrivial finite-dimensional real inner product space `V` and proves the radial pushforward
formula and the exact $L^2$ Calderón square function identity:

* `MeasureTheory.calderonPhi`, `MeasureTheory.calderonPsi`: smooth radial bump `φ` with
  `∫ φ = 1`, `tsupport φ ⊆ closedBall 0 (1 / 2)` and mean-zero radial `ψ(x) = 2^n φ(2x) - φ(x)`
  with `ψ 0 > 0`.
* `MeasureTheory.calderonDilate`, `MeasureTheory.calderonPhiT`, `MeasureTheory.calderonPsiT`,
  `MeasureTheory.calderonPsiTest`, `MeasureTheory.calderonQ`, `MeasureTheory.calderonP`:
  `L¹`-normalized dilations, translated test functions, and `L²` Fourier-multiplier convolutions.
* `MeasureTheory.lintegral_comp_norm`, `MeasureTheory.integral_comp_norm`: radial pushforward of
  Lebesgue measure on `V` (`volume.map norm`).
* `MeasureTheory.calderonConst`, `MeasureTheory.integrableOn_norm_calderonQ_sq_and_eq`,
  `MeasureTheory.integrableOn_inner_calderonQ_and_eq`: strict positivity of `c_ψ` and exact $L^2$
  square function and polarization identities.
-/

public section

open Filter FourierTransform MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform NNReal RealInnerProductSpace
  SchwartzMap Topology

namespace MeasureTheory

section RadialBump

private noncomputable def radialBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def radialRawBump {V : Type*} [NormedAddCommGroup V] (x : V) : ℝ :=
  radialBump1D (‖x‖ ^ 2)

private lemma contDiff_radialRawBump {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ContDiff ℝ (⊤ : ℕ∞) (radialRawBump (V := V)) :=
  (radialBump1D.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_norm_sq ℝ)

private lemma radialRawBump_nonneg {V : Type*} [NormedAddCommGroup V] (x : V) :
    0 ≤ radialRawBump x :=
  radialBump1D.nonneg

private lemma radialRawBump_zero {V : Type*} [NormedAddCommGroup V] :
    radialRawBump (0 : V) = 1 := by
  unfold radialRawBump
  rw [norm_zero, zero_pow two_ne_zero]
  exact radialBump1D.one_of_mem_closedBall (mem_closedBall_self radialBump1D.rIn_pos.le)

private lemma radialRawBump_eq_of_norm_eq {V : Type*} [NormedAddCommGroup V] {x y : V}
    (h : ‖x‖ = ‖y‖) : radialRawBump x = radialRawBump y := by
  simp only [radialRawBump, h]

private lemma tsupport_radialRawBump_subset {V : Type*} [NormedAddCommGroup V] :
    tsupport (radialRawBump (V := V)) ⊆ closedBall (0 : V) (1 / 2) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  have hsq : (1 / 4 : ℝ) < ‖x‖ ^ 2 := by nlinarith
  have hle : radialBump1D.rOut ≤ dist (‖x‖ ^ 2) (0 : ℝ) := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq.le
  exact hx (radialBump1D.zero_of_le_dist hle)

private lemma hasCompactSupport_radialRawBump {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    HasCompactSupport (radialRawBump (V := V)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (1 / 2))
    ((subset_tsupport _).trans tsupport_radialRawBump_subset)

section RadialBumpMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma integrable_radialRawBump : Integrable (radialRawBump (V := V)) volume :=
  contDiff_radialRawBump.continuous.integrable_of_hasCompactSupport hasCompactSupport_radialRawBump

private lemma integral_radialRawBump_pos : 0 < ∫ x : V, radialRawBump x :=
  MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := (0 : V))
    contDiff_radialRawBump.continuous integrable_radialRawBump radialRawBump_nonneg
    (by rw [radialRawBump_zero]; exact one_ne_zero)

/-- Normalized smooth, radial, nonnegative bump `φ` on `V` with `∫ φ = 1` and
`tsupport φ ⊆ closedBall 0 (1 / 2)`. -/
noncomputable def calderonPhi (x : V) : ℝ :=
  (∫ y : V, radialRawBump y)⁻¹ * radialRawBump x

/-- Smooth, radial, compactly supported mean-zero wavelet `ψ(x) = 2^n φ(2x) - φ(x)` on `V`. -/
noncomputable def calderonPsi (x : V) : ℝ :=
  (2 : ℝ) ^ finrank ℝ V * calderonPhi ((2 : ℝ) • x) - calderonPhi x

theorem contDiff_calderonPhi : ContDiff ℝ (⊤ : ℕ∞) (calderonPhi (V := V)) :=
  contDiff_const.mul contDiff_radialRawBump

theorem calderonPhi_nonneg (x : V) : 0 ≤ calderonPhi x :=
  mul_nonneg (inv_nonneg.mpr integral_radialRawBump_pos.le) (radialRawBump_nonneg x)

theorem calderonPhi_zero_pos : 0 < calderonPhi (0 : V) := by
  rw [calderonPhi, radialRawBump_zero, mul_one]
  exact inv_pos.mpr integral_radialRawBump_pos

theorem calderonPhi_eq_of_norm_eq {x y : V} (h : ‖x‖ = ‖y‖) :
    calderonPhi x = calderonPhi y := by
  simp only [calderonPhi, radialRawBump_eq_of_norm_eq h]

@[simp]
theorem calderonPhi_neg (x : V) : calderonPhi (-x) = calderonPhi x :=
  calderonPhi_eq_of_norm_eq (norm_neg x)

theorem tsupport_calderonPhi_subset :
    tsupport (calderonPhi (V := V)) ⊆ closedBall (0 : V) (1 / 2) :=
  (tsupport_mul_subset_right (f := fun _ : V ↦ (∫ y : V, radialRawBump y)⁻¹)
    (g := radialRawBump)).trans tsupport_radialRawBump_subset

theorem hasCompactSupport_calderonPhi : HasCompactSupport (calderonPhi (V := V)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (1 / 2))
    ((subset_tsupport _).trans tsupport_calderonPhi_subset)

theorem integrable_calderonPhi : Integrable (calderonPhi (V := V)) volume :=
  contDiff_calderonPhi.continuous.integrable_of_hasCompactSupport hasCompactSupport_calderonPhi

@[simp]
theorem integral_calderonPhi : ∫ x : V, calderonPhi x = 1 := by
  simp only [calderonPhi, integral_const_mul]
  exact inv_mul_cancel₀ integral_radialRawBump_pos.ne'

theorem contDiff_calderonPsi : ContDiff ℝ (⊤ : ℕ∞) (calderonPsi (V := V)) :=
  (contDiff_const.mul (contDiff_calderonPhi.comp (contDiff_const_smul (2 : ℝ)))).sub
    contDiff_calderonPhi

theorem calderonPsi_eq_of_norm_eq {x y : V} (h : ‖x‖ = ‖y‖) :
    calderonPsi x = calderonPsi y := by
  simp only [calderonPsi]
  rw [calderonPhi_eq_of_norm_eq h,
    calderonPhi_eq_of_norm_eq (y := (2 : ℝ) • y) (by simp only [norm_smul, h])]

@[simp]
theorem calderonPsi_neg (x : V) : calderonPsi (-x) = calderonPsi x :=
  calderonPsi_eq_of_norm_eq (norm_neg x)

theorem tsupport_calderonPsi_subset :
    tsupport (calderonPsi (V := V)) ⊆ closedBall (0 : V) (1 / 2) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support, calderonPsi] at hx
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  push Not at hlt
  have h1 : calderonPhi x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (tsupport_calderonPhi_subset hm); linarith
  have h2 : calderonPhi ((2 : ℝ) • x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := mem_closedBall_zero_iff.mp (tsupport_calderonPhi_subset hm)
      rw [norm_smul, Real.norm_ofNat] at this; linarith
  exact hx (by simp [h1, h2])

theorem hasCompactSupport_calderonPsi : HasCompactSupport (calderonPsi (V := V)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : V) (1 / 2))
    ((subset_tsupport _).trans tsupport_calderonPsi_subset)

theorem integrable_calderonPsi : Integrable (calderonPsi (V := V)) volume :=
  contDiff_calderonPsi.continuous.integrable_of_hasCompactSupport hasCompactSupport_calderonPsi

@[simp]
theorem integral_calderonPsi : ∫ x : V, calderonPsi x = 0 := by
  have h1 : Integrable (fun x : V ↦ (2 : ℝ) ^ finrank ℝ V * calderonPhi ((2 : ℝ) • x)) volume :=
    (integrable_calderonPhi.comp_smul (by norm_num : (2 : ℝ) ≠ 0)).const_mul _
  simp only [calderonPsi]
  rw [integral_sub h1 integrable_calderonPhi, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (calderonPhi (V := V)) (2 : ℝ) (hR := by norm_num),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, integral_calderonPhi,
    sub_self]

theorem calderonPsi_zero_pos [Nontrivial V] : 0 < calderonPsi (0 : V) := by
  have hn : 1 ≤ finrank ℝ V := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ finrank ℝ V := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ finrank ℝ V := pow_le_pow_right₀ one_le_two hn
  rw [calderonPsi, smul_zero]
  nlinarith [calderonPhi_zero_pos (V := V)]

end RadialBumpMeasure

end RadialBump

section DilationsAndOperators

section DilationsBasic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `L¹`-normalized dilation `f_t(x) = t^(-n) f(t⁻¹ • x)` on `V` (`0` when `t = 0`). -/
noncomputable def calderonDilate (f : V → ℝ) (t : ℝ) (x : V) : ℝ :=
  (t ^ finrank ℝ V)⁻¹ * f (t⁻¹ • x)

@[simp]
theorem calderonDilate_apply (f : V → ℝ) (t : ℝ) (x : V) :
    calderonDilate f t x = (t ^ finrank ℝ V)⁻¹ * f (t⁻¹ • x) := by
  rfl

@[simp]
theorem calderonDilate_one (f : V → ℝ) : calderonDilate f 1 = f := by
  ext x; simp [calderonDilate]

theorem calderonDilate_zero [FiniteDimensional ℝ V] [Nontrivial V] (f : V → ℝ) :
    calderonDilate f 0 = 0 := by
  ext x
  have hn : finrank ℝ V ≠ 0 := (finrank_pos (R := ℝ) (M := V)).ne'
  simp [calderonDilate, zero_pow hn]

theorem contDiff_calderonDilate {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (calderonDilate f t) :=
  contDiff_const.mul (hf.comp (contDiff_const_smul t⁻¹))

theorem tsupport_calderonDilate_subset {f : V → ℝ} {R : ℝ}
    (hf : tsupport f ⊆ closedBall (0 : V) R) {t : ℝ} (ht : 0 < t) :
    tsupport (calderonDilate f t) ⊆ closedBall (0 : V) (t * R) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support, calderonDilate_apply] at hx
  have hfx : f (t⁻¹ • x) ≠ 0 := right_ne_zero_of_mul hx
  have hmem := mem_closedBall_zero_iff.mp (hf (subset_tsupport _ hfx))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hmem
  rw [mem_closedBall_zero_iff]
  calc ‖x‖ = t * (t⁻¹ * ‖x‖) := by field_simp [ht.ne']
    _ ≤ t * R := mul_le_mul_of_nonneg_left hmem ht.le

theorem hasCompactSupport_calderonDilate [FiniteDimensional ℝ V] [Nontrivial V] {f : V → ℝ}
    (hf : HasCompactSupport f) (t : ℝ) : HasCompactSupport (calderonDilate f t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [calderonDilate_zero]; exact HasCompactSupport.zero
  · have hcomp : HasCompactSupport (fun x : V ↦ f (t⁻¹ • x)) :=
      hf.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht))
    exact hcomp.mul_left

theorem norm_iteratedFDeriv_calderonDilate_le {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {t : ℝ}
    (ht : 0 < t) (k : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ k (calderonDilate f t) x‖ ≤
      (t ^ finrank ℝ V)⁻¹ * t ^ (-(k : ℝ)) * ‖iteratedFDeriv ℝ k f (t⁻¹ • x)‖ := by
  set g : V →L[ℝ] V := t⁻¹ • ContinuousLinearMap.id ℝ V
  set L : ℝ →L[ℝ] ℝ := (t ^ finrank ℝ V)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hcomp : calderonDilate f t = L ∘ (f ∘ g) := by
    ext y; simp [calderonDilate, L, g]
  rw [hcomp]
  have h1 := L.norm_iteratedFDeriv_comp_left
    (x := x) (n := k) ((hf.comp g.contDiff).contDiffAt (n := (⊤ : ℕ∞))) (by simp)
  have h2 := g.norm_iteratedFDeriv_comp_right_le hf x (i := k) (by simp)
  have hL : ‖L‖ ≤ (t ^ finrank ℝ V)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r ↦ ?_
    simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht _))]
    rfl
  have hg : ‖g‖ ≤ t⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    simp only [g, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    rfl
  have hgk : ‖g‖ ^ k ≤ t ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hg k
  calc ‖iteratedFDeriv ℝ k (L ∘ (f ∘ g)) x‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (f ∘ g) x‖ := h1
    _ ≤ (t ^ finrank ℝ V)⁻¹ * (‖iteratedFDeriv ℝ k f (g x)‖ * ‖g‖ ^ k) :=
        mul_le_mul hL h2 (norm_nonneg _) (by positivity)
    _ ≤ (t ^ finrank ℝ V)⁻¹ * (‖iteratedFDeriv ℝ k f (g x)‖ * t ^ (-(k : ℝ))) := by gcongr
    _ = (t ^ finrank ℝ V)⁻¹ * t ^ (-(k : ℝ)) * ‖iteratedFDeriv ℝ k f (t⁻¹ • x)‖ := by
        simp only [g, smul_apply, ContinuousLinearMap.id_apply]; ring

end DilationsBasic

section DilationsMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem integral_calderonDilate {f : V → ℝ} {t : ℝ} (ht : 0 < t) :
    ∫ x : V, calderonDilate f t x = ∫ x : V, f x := by
  simp only [calderonDilate_apply, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume f t⁻¹ (hR := (inv_pos.mpr ht).le),
    smul_eq_mul, inv_pow, inv_inv, inv_mul_cancel_left₀ (pow_pos ht _).ne']

/-- Dilated smooth bump `φ_t(x) = t^(-n) φ(t⁻¹ x)`. -/
noncomputable def calderonPhiT (t : ℝ) (x : V) : ℝ := calderonDilate calderonPhi t x

/-- Dilated mean-zero wavelet `ψ_t(x) = t^(-n) ψ(t⁻¹ x)`. -/
noncomputable def calderonPsiT (t : ℝ) (x : V) : ℝ := calderonDilate calderonPsi t x

@[simp]
theorem calderonPhiT_apply (t : ℝ) (x : V) :
    calderonPhiT t x = (t ^ finrank ℝ V)⁻¹ * calderonPhi (t⁻¹ • x) := by
  rfl

@[simp]
theorem calderonPsiT_apply (t : ℝ) (x : V) :
    calderonPsiT t x = (t ^ finrank ℝ V)⁻¹ * calderonPsi (t⁻¹ • x) := by
  rfl

theorem calderonPhiT_neg (t : ℝ) (x : V) : calderonPhiT t (-x) = calderonPhiT t x := by
  simp only [calderonPhiT_apply, smul_neg, calderonPhi_neg]

theorem calderonPsiT_neg (t : ℝ) (x : V) : calderonPsiT t (-x) = calderonPsiT t x := by
  simp only [calderonPsiT_apply, smul_neg, calderonPsi_neg]

theorem calderonPhiT_nonneg {t : ℝ} (ht : 0 < t) (x : V) : 0 ≤ calderonPhiT t x :=
  mul_nonneg (inv_nonneg.mpr (pow_pos ht _).le) (calderonPhi_nonneg _)

theorem tsupport_calderonPhiT_subset {t : ℝ} (ht : 0 < t) :
    tsupport (calderonPhiT (V := V) t) ⊆ closedBall (0 : V) (t / 2) := by
  rw [show calderonPhiT (V := V) t = calderonDilate calderonPhi t from rfl]
  simpa only [mul_one_div] using
    tsupport_calderonDilate_subset (tsupport_calderonPhi_subset (V := V)) ht

theorem tsupport_calderonPsiT_subset {t : ℝ} (ht : 0 < t) :
    tsupport (calderonPsiT (V := V) t) ⊆ closedBall (0 : V) (t / 2) := by
  rw [show calderonPsiT (V := V) t = calderonDilate calderonPsi t from rfl]
  simpa only [mul_one_div] using
    tsupport_calderonDilate_subset (tsupport_calderonPsi_subset (V := V)) ht

theorem integral_calderonPhiT {t : ℝ} (ht : 0 < t) : ∫ x : V, calderonPhiT t x = 1 :=
  (integral_calderonDilate ht).trans integral_calderonPhi

theorem integral_calderonPsiT {t : ℝ} (ht : 0 < t) : ∫ x : V, calderonPsiT t x = 0 :=
  (integral_calderonDilate ht).trans integral_calderonPsi

/-- Pointwise convolution `(P_t f)(x) = ∫ φ_t(x - y) f(y) dy`. -/
noncomputable def calderonPFun (t : ℝ) (f : V → ℂ) (x : V) : ℂ :=
  ∫ y : V, (calderonPhiT t (x - y) : ℂ) * f y

/-- Pointwise convolution `(Q_t f)(x) = ∫ ψ_t(x - y) f(y) dy`. -/
noncomputable def calderonQFun (t : ℝ) (f : V → ℂ) (x : V) : ℂ :=
  ∫ y : V, (calderonPsiT t (x - y) : ℂ) * f y

@[simp]
theorem calderonPFun_apply (t : ℝ) (f : V → ℂ) (x : V) :
    calderonPFun t f x = ∫ y : V, (calderonPhiT t (x - y) : ℂ) * f y := by
  rfl

@[simp]
theorem calderonQFun_apply (t : ℝ) (f : V → ℂ) (x : V) :
    calderonQFun t f x = ∫ y : V, (calderonPsiT t (x - y) : ℂ) * f y := by
  rfl

end DilationsMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-- Translated wavelet test function `u ↦ ψ_t(x - u)` in `𝓓(⊤, ℝ)`. -/
noncomputable def calderonPsiTest (t : ℝ) (x : V) : 𝓓((⊤ : Opens V), ℝ) where
  toFun u := calderonPsiT t (x - u)
  contDiff' :=
    (contDiff_calderonDilate contDiff_calderonPsi t).comp (contDiff_const.sub contDiff_id)
  hasCompactSupport' :=
    (hasCompactSupport_calderonDilate hasCompactSupport_calderonPsi t).comp_homeomorph
      (Homeomorph.subLeft x)
  tsupport_subset' := subset_univ _

@[simp]
theorem calderonPsiTest_apply (t : ℝ) (x u : V) :
    calderonPsiTest t x u = calderonPsiT t (x - u) := by
  rfl

theorem tsupport_calderonPsiTest_subset {t : ℝ} (ht : 0 < t) (x : V) :
    tsupport (calderonPsiTest t x : V → ℝ) ⊆ closedBall x (t / 2) := by
  refine closure_minimal (fun u hu ↦ ?_) isClosed_closedBall
  rw [Function.mem_support, calderonPsiTest_apply] at hu
  have hmem := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht (subset_tsupport _ hu))
  rwa [mem_closedBall, dist_comm, dist_eq_norm]

theorem integral_calderonPsiTest {t : ℝ} (ht : 0 < t) (x : V) :
    ∫ u : V, calderonPsiTest t x u = 0 := by
  simp only [calderonPsiTest_apply]
  rw [integral_sub_left_eq_self (calderonPsiT t) volume x]
  exact integral_calderonPsiT ht

/-- Complex Schwartz version of `φ_t`. -/
noncomputable def calderonPhiSchwartz (t : ℝ) : 𝓢(V, ℂ) :=
  ((hasCompactSupport_calderonDilate hasCompactSupport_calderonPhi t).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_calderonDilate contDiff_calderonPhi t))

/-- Complex Schwartz version of `ψ_t`. -/
noncomputable def calderonPsiSchwartz (t : ℝ) : 𝓢(V, ℂ) :=
  ((hasCompactSupport_calderonDilate hasCompactSupport_calderonPsi t).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_calderonDilate contDiff_calderonPsi t))

@[simp]
theorem calderonPhiSchwartz_apply (t : ℝ) (x : V) :
    calderonPhiSchwartz t x = (calderonPhiT t x : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

@[simp]
theorem calderonPsiSchwartz_apply (t : ℝ) (x : V) :
    calderonPsiSchwartz t x = (calderonPsiT t x : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

theorem fourier_calderonPsiSchwartz_apply {t : ℝ} (ht : 0 < t) (ξ : V) :
    (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ =
      (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (t • ξ) := by
  have hfun : (calderonPsiSchwartz (V := V) t : V → ℂ) =
      fun x ↦ ((t ^ finrank ℝ V)⁻¹ : ℝ) •
        (calderonPsiSchwartz (V := V) 1 : V → ℂ) (t⁻¹ • x) := by
    ext x; simp [calderonPsiT_apply, Complex.real_smul]
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hfun]
  have hsmul : 𝓕 (fun x : V ↦ ((t ^ finrank ℝ V)⁻¹ : ℝ) •
      (calderonPsiSchwartz (V := V) 1 : V → ℂ) (t⁻¹ • x)) ξ =
      ((t ^ finrank ℝ V)⁻¹ : ℝ) •
        𝓕 (fun x : V ↦ (calderonPsiSchwartz (V := V) 1 : V → ℂ) (t⁻¹ • x)) ξ := by
    simp only [Real.fourier_eq]
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact smul_comm _ _ _
  rw [hsmul, TauCeti.fourier_comp_smul, inv_inv, inv_pow, abs_inv, inv_inv,
    abs_of_pos (pow_pos ht _), smul_smul, inv_mul_cancel₀ (pow_pos ht _).ne', one_smul]

theorem fourier_calderonPsiSchwartz_conj (t : ℝ) (ξ : V) :
    starRingEnd ℂ ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) =
      (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hconj : starRingEnd ℂ
      (∫ x : V, 𝐞 (-⟪x, ξ⟫) • (calderonPsiSchwartz (V := V) t : V → ℂ) x) =
      ∫ x : V, 𝐞 (⟪x, ξ⟫) • (calderonPsiSchwartz (V := V) t : V → ℂ) x := by
    change (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) _ = _
    rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm]
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, calderonPsiSchwartz_apply,
        Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal]
      congr 1
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
    · exact ((calderonPsiSchwartz (V := V) t).integrable (μ := volume)).norm.mono'
        (by fun_prop) (.of_forall fun x ↦ by simp [Circle.norm_smul])
  rw [hconj,
    ← integral_neg_eq_self (fun x : V ↦ 𝐞 (⟪x, ξ⟫) • (calderonPsiSchwartz (V := V) t : V → ℂ) x)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [inner_neg_left, calderonPsiSchwartz_apply, calderonPsiT_neg]

theorem fourier_calderonPsiSchwartz_zero :
    (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) 0 = 0 := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    calderonPsiSchwartz_apply, calderonPsiT, calderonDilate_one]
  rw [show (fun v : V ↦ (calderonPsi v : ℂ)) = fun v ↦ Complex.ofRealCLM (calderonPsi v) from rfl,
    Complex.ofRealCLM.integral_comp_comm integrable_calderonPsi, integral_calderonPsi, map_zero]

/-- Bounded `L²` averaging operator `P_t f = φ_t * f` as a Fourier multiplier. -/
noncomputable def calderonP (t : ℝ) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  Lp.fourierMultiplierCLM ℂ ((𝓕 (calderonPhiSchwartz (V := V) t) : 𝓢(V, ℂ)).toLp ∞)

/-- Bounded `L²` Littlewood–Paley operator `Q_t f = ψ_t * f` as a Fourier multiplier. -/
noncomputable def calderonQ (t : ℝ) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  Lp.fourierMultiplierCLM ℂ ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)).toLp ∞)

theorem coeFn_calderonP (t : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    (calderonP t f : V → ℂ) =ᵐ[volume] calderonPFun t f := by
  have h := SchwartzMap.coeFn_fourierMultiplierCLM_toLp
    (𝓕 (calderonPhiSchwartz (V := V) t) : 𝓢(V, ℂ)) f
  filter_upwards [h] with x hx
  rw [calderonP, hx, calderonPFun_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [fourierInv_fourier_eq, calderonPhiSchwartz_apply, smul_eq_mul]

theorem coeFn_calderonQ (t : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    (calderonQ t f : V → ℂ) =ᵐ[volume] calderonQFun t f := by
  have h := SchwartzMap.coeFn_fourierMultiplierCLM_toLp
    (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) f
  filter_upwards [h] with x hx
  rw [calderonQ, hx, calderonQFun_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [fourierInv_fourier_eq, calderonPsiSchwartz_apply, smul_eq_mul]

theorem fourier_calderonQ (t : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    (𝓕 (calderonQ t f) : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume]
      fun ξ ↦ (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ *
        (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ := by
  rw [calderonQ, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)).toLp ∞ volume) (𝓕 f),
    SchwartzMap.coeFn_toLp (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) (p := ∞)
      ENNReal.top_ne_zero volume] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

theorem inner_calderonQ (t : ℝ) (g f : Lp ℂ 2 (volume : Measure V)) :
    inner ℂ (calderonQ t g) (calderonQ t f) =
      ∫ ξ : V, (‖(𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ‖ ^ 2 : ℂ) *
        inner ℂ ((𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ)
          ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ) := by
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_calderonQ t g, fourier_calderonQ t f] with ξ hg hf
  rw [hg, hf, RCLike.inner_apply, RCLike.inner_apply, map_mul]
  have hnorm : starRingEnd ℂ ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) *
      (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ =
      (‖(𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ‖ ^ 2 : ℂ) := by
    rw [Complex.conj_mul']
  calc (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ *
        (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ *
        (starRingEnd ℂ ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) *
          starRingEnd ℂ ((𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ))
      = (starRingEnd ℂ ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) *
          (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) *
          ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ *
            starRingEnd ℂ ((𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ)) := by ring
    _ = (‖(𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ‖ ^ 2 : ℂ) *
          ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ *
            starRingEnd ℂ ((𝓕 g : Lp ℂ 2 (volume : Measure V)) ξ)) := by rw [hnorm]

theorem norm_calderonQ_sq (t : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    ‖calderonQ t f‖ ^ 2 =
      ∫ ξ : V, ‖(𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ‖ ^ 2 *
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 := by
  have h := congrArg Complex.re (inner_calderonQ t f f)
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [h]
  have hint : Integrable (fun ξ : V ↦
      (‖(𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ‖ ^ 2 : ℂ) *
      inner ℂ ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ)
        ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ)) volume := by
    have h1 := L2.integrable_inner (𝕜 := ℂ) (𝓕 (calderonQ t f)) (𝓕 (calderonQ t f))
    refine h1.congr ?_
    filter_upwards [fourier_calderonQ t f] with ξ hf
    rw [hf, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    have hnorm : starRingEnd ℂ ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) *
        (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ =
        (‖(𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ‖ ^ 2 : ℂ) := by
      rw [Complex.conj_mul']
    calc (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ *
          (𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ *
          (starRingEnd ℂ ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) *
            starRingEnd ℂ ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ))
        = (starRingEnd ℂ ((𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) *
            (𝓕 (calderonPsiSchwartz (V := V) t) : 𝓢(V, ℂ)) ξ) *
            ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ *
              starRingEnd ℂ ((𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ)) := by ring
      _ = _ := by rw [hnorm]
  change (Complex.reCLM : ℂ →L[ℝ] ℝ) _ = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

end DilationsAndOperators

section RadialPushforward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-- Radial `lintegral` pushforward formula on `V`. -/
theorem lintegral_comp_norm {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : V, h ‖x‖ =
      ENNReal.ofReal (finrank ℝ V : ℝ) * volume (ball (0 : V) 1) *
        ∫⁻ r in Ioi (0 : ℝ), h r * ENNReal.ofReal (r ^ (finrank ℝ V - 1)) := by
  rw [TauCeti.lintegral_fun_norm_addHaar hh, ENNReal.ofReal_natCast]
  congr 1
  exact setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ mul_comm _ _

/-- Radial Bochner integral formula on `V` for real-valued functions. -/
theorem integral_comp_norm {h : ℝ → ℝ} (_hh : Measurable h)
    (_hint : Integrable (fun x : V ↦ h ‖x‖) volume) :
    ∫ x : V, h ‖x‖ =
      (finrank ℝ V : ℝ) * (volume (ball (0 : V) 1)).toReal *
        ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ V - 1) * h r := by
  simpa only [nsmul_eq_mul, smul_eq_mul, measureReal_def, mul_assoc] using
    MeasureTheory.integral_fun_norm_addHaar (volume : Measure V) h

/-- For a radial integrable function `g : V → ℝ` with `∫ g = 0`, its radial moment
`∫_{r > 0} r^(n-1) g(r • e) dr` vanishes for any unit vector `e`. -/
theorem integral_rpow_mul_radial_eq_zero {g : V → ℝ} (_hg_cont : Continuous g)
    (_hg_int : Integrable g volume) (hg_rad : ∀ x y : V, ‖x‖ = ‖y‖ → g x = g y)
    (hg_zero : ∫ x : V, g x = 0) {e : V} (he : ‖e‖ = 1) :
    ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ V - 1) * g (r • e) = 0 := by
  have heq := TauCeti.integral_eq_mul_integral_Ioi_of_radial (volume : Measure V) hg_rad he
  rw [hg_zero, ← mul_assoc] at heq
  have hn : (0 : ℝ) < (finrank ℝ V : ℝ) := Nat.cast_pos.mpr (finrank_pos (R := ℝ) (M := V))
  have hvol : 0 < (volume : Measure V).real (ball (0 : V) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne'
      measure_ball_lt_top.ne
  exact (mul_eq_zero.mp heq.symm).resolve_left (mul_pos hn hvol).ne'

end RadialPushforward

section SquareFunction

/-- A chosen unit vector in `V`. -/
noncomputable def calderonUnitVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] : V :=
  (exists_norm_eq V zero_le_one).choose

@[simp]
theorem norm_calderonUnitVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Nontrivial V] : ‖(calderonUnitVec (V := V))‖ = 1 :=
  (exists_norm_eq V zero_le_one).choose_spec

/-- Calderón admissibility constant `c_ψ = ∫_0^∞ |𝓕 ψ(u e₁)|² du / u`. -/
noncomputable def calderonConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V] : ℝ :=
  ∫ u in Ioi (0 : ℝ),
    ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (u • calderonUnitVec)‖ ^ 2 / u

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

omit [Nontrivial V] in
/-- The Fourier transform of a radial function on `V` is radial. -/
theorem fourier_eq_of_norm_eq {f : V → ℂ} (hf : ∀ x y : V, ‖x‖ = ‖y‖ → f x = f y)
    {ξ₁ ξ₂ : V} (hξ : ‖ξ₁‖ = ‖ξ₂‖) : 𝓕 f ξ₁ = 𝓕 f ξ₂ := by
  set U : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (ξ₁ - ξ₂))ᗮ.reflection
  have hUξ : U ξ₁ = ξ₂ := Submodule.reflection_sub_of_inner_comm hξ (real_inner_comm _ _)
  have hUf : f ∘ U = f := funext fun x ↦ hf (U x) x (U.norm_map x)
  have hdet : |LinearMap.det (U.toContinuousLinearEquiv : V →ₗ[ℝ] V)| = 1 := by
    have h1 := LinearMap.det_comp (U.toContinuousLinearEquiv : V →ₗ[ℝ] V)
      (U.toContinuousLinearEquiv : V →ₗ[ℝ] V)
    have hself : (U.toContinuousLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
        (U.toContinuousLinearEquiv : V →ₗ[ℝ] V) = LinearMap.id := by
      ext x; simp [U]
    rw [hself, LinearMap.det_id] at h1
    have hsq : |LinearMap.det (U.toContinuousLinearEquiv : V →ₗ[ℝ] V)| ^ 2 = 1 := by
      rw [sq_abs]
      linarith [sq (LinearMap.det (U.toContinuousLinearEquiv : V →ₗ[ℝ] V))]
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exact hpos
    · linarith [abs_nonneg (LinearMap.det (U.toContinuousLinearEquiv : V →ₗ[ℝ] V))]
  have hadj : ContinuousLinearMap.adjoint (U.toContinuousLinearEquiv.symm : V →L[ℝ] V) ξ₁ = ξ₂ := by
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪U.symm y, ξ₁⟫ = ⟪y, ξ₂⟫
    rw [← U.inner_map_map (U.symm y) ξ₁, U.apply_symm_apply, hUξ]
  have hcomp := U.toContinuousLinearEquiv.fourier_comp f ξ₁
  rw [show (U.toContinuousLinearEquiv : V → V) = U from rfl, hUf, hdet, inv_one, one_smul,
    hadj] at hcomp
  exact hcomp

theorem calderonConst_eq :
    calderonConst V = ∫ u in Ioi (0 : ℝ),
      ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (u • calderonUnitVec)‖ ^ 2 / u := by
  rfl

theorem integrableOn_calderonConst :
    IntegrableOn (fun u : ℝ ↦
      ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (u • calderonUnitVec)‖ ^ 2 / u)
      (Ioi 0) volume := by
  set F : 𝓢(V, ℂ) := 𝓕 (calderonPsiSchwartz (V := V) 1)
  have hcont : Continuous fun u : ℝ ↦ F (u • calderonUnitVec) :=
    F.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, ∀ u ∈ Ioc (0 : ℝ) 1, ‖F (u • calderonUnitVec)‖ ≤ M₁ * u := by
    have hd : ContDiff ℝ 1 (fun u : ℝ ↦ F (u • calderonUnitVec)) :=
      (F.smooth 1).comp (contDiff_id.smul contDiff_const)
    have hbd : Bornology.IsBounded
        (deriv (fun u : ℝ ↦ F (u • calderonUnitVec)) '' Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image (hd.continuous_deriv le_rfl)).isBounded
    obtain ⟨M₁, hM₁⟩ := hbd.subset_closedBall 0
    refine ⟨max M₁ 0, fun u hu ↦ ?_⟩
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (C := max M₁ 0)
      (fun x _ ↦ hd.differentiable one_ne_zero x)
      (fun x hx ↦ (mem_closedBall_zero_iff.mp (hM₁ ⟨x, hx, rfl⟩)).trans (le_max_left M₁ (0 : ℝ)))
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ⟨hu.1.le, hu.2⟩
    have h0 : F ((0 : ℝ) • calderonUnitVec) = 0 := by
      rw [zero_smul]; exact fourier_calderonPsiSchwartz_zero
    rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg hu.1.le] at hlip
    exact hlip
  obtain ⟨M₂, hM₂0, hM₂⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ u ∈ Ioi (1 : ℝ),
      ‖F (u • calderonUnitVec)‖ ≤ M₂ / u := by
    obtain ⟨C, hC⟩ := F.decay' 1 0
    refine ⟨max C 0, le_max_right _ _, fun u hu ↦ ?_⟩
    have hu0 : 0 < u := zero_lt_one.trans hu
    have h := hC (u • calderonUnitVec)
    rw [pow_one, norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg hu0.le,
      norm_calderonUnitVec, mul_one] at h
    exact (le_div_iff₀' hu0).mpr (h.trans (le_max_left _ _))
  have hcont_div_Ioc : ContinuousOn (fun u : ℝ ↦ ‖F (u • calderonUnitVec)‖ ^ 2 / u) (Ioc 0 1) :=
    (hcont.norm.pow 2).continuousOn.div continuousOn_id fun u hu ↦ hu.1.ne'
  have hcont_div_Ioi : ContinuousOn (fun u : ℝ ↦ ‖F (u • calderonUnitVec)‖ ^ 2 / u) (Ioi 1) :=
    (hcont.norm.pow 2).continuousOn.div continuousOn_id fun u hu ↦ (zero_lt_one.trans hu).ne'
  have hIoc : IntegrableOn (fun u : ℝ ↦ ‖F (u • calderonUnitVec)‖ ^ 2 / u) (Ioc 0 1) volume := by
    refine Integrable.mono' (integrableOn_const (C := M₁ ^ 2) measure_Ioc_lt_top.ne)
      (hcont_div_Ioc.aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
    have hle := hM₁ u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hu0.le)]
    calc ‖F (u • calderonUnitVec)‖ ^ 2 / u ≤ (M₁ * u) ^ 2 / u := by gcongr
      _ = M₁ ^ 2 * u := by field_simp [hu0.ne']
      _ ≤ M₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg _)
      _ = M₁ ^ 2 := mul_one _
  have hIoi : IntegrableOn (fun u : ℝ ↦ ‖F (u • calderonUnitVec)‖ ^ 2 / u) (Ioi 1) volume := by
    have hpow : IntegrableOn (fun u : ℝ ↦ M₂ ^ 2 * u ^ (-3 : ℝ)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
    refine Integrable.mono' hpow (hcont_div_Ioi.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hle := hM₂ u hu
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hu0.le)]
    calc ‖F (u • calderonUnitVec)‖ ^ 2 / u ≤ (M₂ / u) ^ 2 / u := by gcongr
      _ = M₂ ^ 2 * u ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le,
            Real.rpow_natCast]
          field_simp [hu0.ne']
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hIoc.union hIoi

theorem calderonConst_pos : 0 < calderonConst V := by
  set F : 𝓢(V, ℂ) := 𝓕 (calderonPsiSchwartz (V := V) 1)
  have hF_ne : ∃ ξ₀ : V, F ξ₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : F = 0 := by ext ξ; exact h ξ
    have hψ : calderonPsiSchwartz (V := V) 1 = 0 := by
      rw [← fourierInv_fourier_eq (F := 𝓢(V, ℂ)) (calderonPsiSchwartz (V := V) 1),
        show (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) = 0 from h0]
      ext ξ
      simp
    have hval := congrArg (fun f : 𝓢(V, ℂ) ↦ f 0) hψ
    simp only [calderonPsiSchwartz_apply, calderonPsiT, calderonDilate_one,
      zero_apply, Complex.ofReal_eq_zero] at hval
    exact (calderonPsi_zero_pos (V := V)).ne' hval
  obtain ⟨ξ₀, hξ₀⟩ := hF_ne
  have hξ₀_ne : ξ₀ ≠ 0 := fun h ↦ by subst h; exact hξ₀ fourier_calderonPsiSchwartz_zero
  have hr : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀_ne
  have hrad : F (‖ξ₀‖ • calderonUnitVec) = F ξ₀ := by
    rw [SchwartzMap.fourier_coe]
    refine fourier_eq_of_norm_eq (fun x y hxy ↦ ?_) ?_
    · simp only [calderonPsiSchwartz_apply, calderonPsiT, calderonDilate_one,
        calderonPsi_eq_of_norm_eq hxy]
    · rw [norm_smul, Real.norm_of_nonneg hr.le, norm_calderonUnitVec, mul_one]
  set g : ℝ → ℝ := fun u ↦ ‖F (u • calderonUnitVec)‖ ^ 2 / u
  have hg_cont : ContinuousOn g (Ioi 0) :=
    ((F.continuous.comp (continuous_id.smul continuous_const)).norm.pow 2).continuousOn.div
      continuousOn_id fun u hu ↦ (mem_Ioi.mp hu).ne'
  have hg_pos : 0 < g ‖ξ₀‖ := div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hrad ▸ hξ₀))) hr
  exact setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ div_nonneg (sq_nonneg _) hu.le)
    integrableOn_calderonConst |>.mpr <| by
    have hopen : IsOpen (Ioi (0 : ℝ) ∩ {u | 0 < g u}) :=
      hg_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    have hne : (Ioi (0 : ℝ) ∩ {u | 0 < g u}).Nonempty := ⟨‖ξ₀‖, hr, hg_pos⟩
    refine lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono fun u hu ↦ ?_)
    exact ⟨ne_of_gt hu.2, hu.1⟩

private lemma integral_fourier_calderonPsi_sq_div {ξ : V} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ),
      ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (t • ξ)‖ ^ 2 / t = calderonConst V := by
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hrad : ∀ t : ℝ, 0 < t →
      ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (t • ξ)‖ ^ 2 / t =
        ‖ξ‖ * (‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ))
          ((t * ‖ξ‖) • calderonUnitVec)‖ ^ 2 / (t * ‖ξ‖)) :=
    fun t ht ↦ by
      have heq : (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (t • ξ) =
          (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) ((t * ‖ξ‖) • calderonUnitVec) := by
        rw [SchwartzMap.fourier_coe]
        refine fourier_eq_of_norm_eq (fun x y hxy ↦ ?_) ?_
        · simp only [calderonPsiSchwartz_apply, calderonPsiT, calderonDilate_one,
            calderonPsi_eq_of_norm_eq hxy]
        · rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
            Real.norm_of_nonneg (mul_pos ht hnorm).le, norm_calderonUnitVec, mul_one]
      rw [heq]; field_simp [hnorm.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hrad, integral_const_mul,
    integral_comp_mul_right_Ioi
      (fun u ↦ ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (u • calderonUnitVec)‖ ^ 2 / u)
      0 hnorm, smul_eq_mul, zero_mul, ← mul_assoc, mul_inv_cancel₀ hnorm.ne', one_mul]
  rfl

private lemma lintegral_fourier_calderonPsi_sq_div {ξ : V} (hξ : ξ ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (t • ξ)‖ ^ 2 / t) =
      ENNReal.ofReal (calderonConst V) := by
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hint : IntegrableOn
      (fun t : ℝ ↦ ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (t • ξ)‖ ^ 2 / t)
      (Ioi 0) volume := by
    have hcomp := (integrableOn_Ioi_comp_mul_right_iff
      (fun u : ℝ ↦
        ‖(𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (u • calderonUnitVec)‖ ^ 2 / u)
      0 hnorm).mpr (by simpa only [zero_mul] using integrableOn_calderonConst (V := V))
    refine IntegrableOn.congr_fun (hcomp.const_mul ‖ξ‖) (fun t ht ↦ ?_) measurableSet_Ioi
    have heq : (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) (t • ξ) =
        (𝓕 (calderonPsiSchwartz (V := V) 1) : 𝓢(V, ℂ)) ((t * ‖ξ‖) • calderonUnitVec) := by
      rw [SchwartzMap.fourier_coe]
      refine fourier_eq_of_norm_eq (fun x y hxy ↦ ?_) ?_
      · simp only [calderonPsiSchwartz_apply, calderonPsiT, calderonDilate_one,
          calderonPsi_eq_of_norm_eq hxy]
      · rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
          Real.norm_of_nonneg (mul_pos ht hnorm).le, norm_calderonUnitVec, mul_one]
    rw [heq]; field_simp [hnorm.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ div_nonneg (sq_nonneg _) ht.le),
    integral_fourier_calderonPsi_sq_div hξ]

/-- **Exact $L^2$ Calderón square function identity**:
`∫_{t > 0} ‖Q_t f‖₂² dt / t = c_ψ ‖f‖₂²`. -/
theorem integrableOn_norm_calderonQ_sq_and_eq (f : Lp ℂ 2 (volume : Measure V)) :
    IntegrableOn (fun t : ℝ ↦ ‖calderonQ t f‖ ^ 2 / t) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), ‖calderonQ t f‖ ^ 2 / t = calderonConst V * ‖f‖ ^ 2 := by
  set F : 𝓢(V, ℂ) := 𝓕 (calderonPsiSchwartz (V := V) 1)
  have hmeas_F : Measurable fun p : ℝ × V ↦ ‖F (p.1 • p.2)‖ ^ 2 / p.1 :=
    ((F.continuous.comp (continuous_fst.smul continuous_snd)).norm.pow 2).measurable.div
      measurable_fst
  have hmeas_f : Measurable fun ξ : V ↦ ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 :=
    ((Lp.stronglyMeasurable (𝓕 f)).norm.pow 2).measurable
  have hmeas_prod : Measurable fun p : ℝ × V ↦
      ENNReal.ofReal (‖F (p.1 • p.2)‖ ^ 2 / p.1) *
        ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) p.2‖ ^ 2) :=
    hmeas_F.ennreal_ofReal.mul (hmeas_f.comp measurable_snd).ennreal_ofReal
  have hf2 : Integrable (fun ξ : V ↦ ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) volume :=
    (Lp.memLp (𝓕 f)).norm.integrable_sq
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (‖calderonQ t f‖ ^ 2 / t) =
        ∫⁻ ξ : V, ENNReal.ofReal (‖F (t • ξ)‖ ^ 2 / t) *
          ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) := fun t ht ↦ by
    have ht0 : 0 < t := ht
    have hnorm := norm_calderonQ_sq t f
    have heq : ‖calderonQ t f‖ ^ 2 / t =
        ∫ ξ : V, (‖F (t • ξ)‖ ^ 2 / t) *
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 := by
      rw [hnorm, ← integral_div]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [fourier_calderonPsiSchwartz_apply ht0 ξ, mul_div_right_comm]
    obtain ⟨C, hC⟩ := F.decay' 0 0
    have hint : Integrable (fun ξ : V ↦ (‖F (t • ξ)‖ ^ 2 / t) *
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) volume := by
      refine (hf2.const_mul ((max C 0) ^ 2 / t)).mono'
        (((hmeas_F.comp (measurable_const.prodMk measurable_id)).mul hmeas_f).aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      have hFξ : ‖F (t • ξ)‖ ≤ max C 0 := by
        have h0 := hC (t • ξ)
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
        exact h0.trans (le_max_left _ _)
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) ht0.le) (sq_nonneg _))]
      gcongr
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ξ ↦
      mul_nonneg (div_nonneg (sq_nonneg _) ht0.le) (sq_nonneg _))]
    refine lintegral_congr fun ξ ↦ ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) ht0.le)
  have hnorm_ff : ∫⁻ ξ : V, ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) =
      ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf2 (.of_forall fun _ ↦ sq_nonneg _)]
    have hsq : ∫ ξ : V, ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2 = ‖𝓕 f‖ ^ 2 := by
      have h1 := L2.inner_def (𝕜 := ℂ) (𝓕 f) (𝓕 f)
      have hre := congrArg Complex.re h1
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      rw [hre]
      change _ = (Complex.reCLM : ℂ →L[ℝ] ℝ) _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) (𝓕 f) (𝓕 f))]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsq, Lp.norm_fourier_eq]
  have htonelli : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖calderonQ t f‖ ^ 2 / t) =
      ENNReal.ofReal (calderonConst V * ‖f‖ ^ 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hslice,
      lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hae_ne : ∀ᵐ ξ : V, ξ ≠ 0 := by
      rw [ae_iff]; simp
    have hinner : ∫⁻ ξ : V, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (‖F (t • ξ)‖ ^ 2 / t) *
          ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) =
        ∫⁻ ξ : V, ENNReal.ofReal (calderonConst V) *
          ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2) := by
      refine lintegral_congr_ae (hae_ne.mono fun ξ hξ ↦ ?_)
      dsimp only
      have hmt : Measurable fun t : ℝ ↦ ENNReal.ofReal (‖F (t • ξ)‖ ^ 2 / t) :=
        (((F.continuous.comp (continuous_id.smul continuous_const)).norm.pow 2).measurable.div
          measurable_id).ennreal_ofReal
      rw [lintegral_mul_const _ hmt, lintegral_fourier_calderonPsi_sq_div hξ]
    rw [hinner, lintegral_const_mul _ hmeas_f.ennreal_ofReal, hnorm_ff,
      ENNReal.ofReal_mul calderonConst_pos.le]
  have hmeas_lhs : AEStronglyMeasurable (fun t : ℝ ↦ ‖calderonQ t f‖ ^ 2 / t)
      (volume.restrict (Ioi 0)) := by
    have hfn : (fun t : ℝ ↦ ‖calderonQ t f‖ ^ 2 / t) =ᵐ[volume.restrict (Ioi 0)]
        fun t : ℝ ↦ (∫⁻ ξ : V, ENNReal.ofReal (‖F (t • ξ)‖ ^ 2 / t) *
          ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) ξ‖ ^ 2)).toReal := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
      dsimp only
      rw [← hslice t ht, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) ht.le)]
    exact (hmeas_prod.lintegral_prod_right'.ennreal_toReal.aestronglyMeasurable).congr hfn.symm
  have hint : IntegrableOn (fun t : ℝ ↦ ‖calderonQ t f‖ ^ 2 / t) (Ioi 0) volume := by
    refine ⟨hmeas_lhs, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ t in Ioi (0 : ℝ), ‖‖calderonQ t f‖ ^ 2 / t‖ₑ =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖calderonQ t f‖ ^ 2 / t) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        Real.eNorm_eq_ofReal (div_nonneg (sq_nonneg _) ht.le)
    rw [hcongr, htonelli]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ div_nonneg (sq_nonneg _) ht.le)
    hmeas_lhs, htonelli, ENNReal.toReal_ofReal (mul_nonneg calderonConst_pos.le (sq_nonneg _))]

/-- Polarized exact $L^2$ Calderón reproducing identity:
`∫_{t > 0} ⟪Q_t g, Q_t f⟫ dt / t = c_ψ ⟪g, f⟫`. -/
theorem integrableOn_inner_calderonQ_and_eq (g f : Lp ℂ 2 (volume : Measure V)) :
    IntegrableOn (fun t : ℝ ↦ inner ℂ (calderonQ t g) (calderonQ t f) / (t : ℂ)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), inner ℂ (calderonQ t g) (calderonQ t f) / (t : ℂ) =
        (calderonConst V : ℂ) * inner ℂ g f := by
  have hpol : ∀ x y : Lp ℂ 2 (volume : Measure V),
      inner ℂ x y = ((‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 : ℝ) : ℂ) / 4 -
        Complex.I * ((‖x + Complex.I • y‖ ^ 2 - ‖x - Complex.I • y‖ ^ 2 : ℝ) : ℂ) / 4 := by
    intro x y
    have hre : ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (inner ℂ x y).re := by
      rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]; ring
    have him : ‖x + Complex.I • y‖ ^ 2 - ‖x - Complex.I • y‖ ^ 2 = -4 * (inner ℂ x y).im := by
      rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right,
        Complex.mul_re, Complex.I_re, Complex.I_im]; ring
    rw [hre, him]
    apply Complex.ext
    · simp
    · simp; ring
  set a₁ : ℝ → ℂ := fun t ↦ ((‖calderonQ t (g + f)‖ ^ 2 / t : ℝ) : ℂ)
  set a₂ : ℝ → ℂ := fun t ↦ ((‖calderonQ t (g - f)‖ ^ 2 / t : ℝ) : ℂ)
  set a₃ : ℝ → ℂ := fun t ↦ ((‖calderonQ t (g + Complex.I • f)‖ ^ 2 / t : ℝ) : ℂ)
  set a₄ : ℝ → ℂ := fun t ↦ ((‖calderonQ t (g - Complex.I • f)‖ ^ 2 / t : ℝ) : ℂ)
  have hfun : (fun t : ℝ ↦ inner ℂ (calderonQ t g) (calderonQ t f) / (t : ℂ)) =
      fun t : ℝ ↦ (a₁ t - a₂ t) / 4 - Complex.I * (a₃ t - a₄ t) / 4 := by
    ext t
    rw [hpol (calderonQ t g) (calderonQ t f), ← map_add, ← map_sub, ← map_smul,
      ← map_add, ← map_sub]
    simp only [a₁, a₂, a₃, a₄]
    push_cast; ring
  have h1 := integrableOn_norm_calderonQ_sq_and_eq (g + f)
  have h2 := integrableOn_norm_calderonQ_sq_and_eq (g - f)
  have h3 := integrableOn_norm_calderonQ_sq_and_eq (g + Complex.I • f)
  have h4 := integrableOn_norm_calderonQ_sq_and_eq (g - Complex.I • f)
  have h1c : IntegrableOn a₁ (Ioi 0) volume := h1.1.ofReal
  have h2c : IntegrableOn a₂ (Ioi 0) volume := h2.1.ofReal
  have h3c : IntegrableOn a₃ (Ioi 0) volume := h3.1.ofReal
  have h4c : IntegrableOn a₄ (Ioi 0) volume := h4.1.ofReal
  have hL : IntegrableOn (fun t ↦ (a₁ t - a₂ t) / 4) (Ioi 0) volume := (h1c.sub h2c).div_const 4
  have hR : IntegrableOn (fun t ↦ Complex.I * (a₃ t - a₄ t) / 4) (Ioi 0) volume :=
    ((h3c.sub h4c).const_mul Complex.I).div_const 4
  have hint_a : ∀ (x : Lp ℂ 2 (volume : Measure V)),
      ∫ t in Ioi (0 : ℝ), ((‖calderonQ t x‖ ^ 2 / t : ℝ) : ℂ) =
        ((calderonConst V * ‖x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    have h := integrableOn_norm_calderonQ_sq_and_eq x
    rw [show (fun t : ℝ ↦ ((‖calderonQ t x‖ ^ 2 / t : ℝ) : ℂ)) =
        fun t ↦ Complex.ofRealCLM (‖calderonQ t x‖ ^ 2 / t) from rfl,
      Complex.ofRealCLM.integral_comp_comm h.1, h.2]
    rfl
  rw [hfun]
  refine ⟨hL.sub hR, ?_⟩
  rw [integral_sub hL hR, integral_div, integral_div, integral_const_mul,
    integral_sub h1c h2c, integral_sub h3c h4c,
    hint_a (g + f), hint_a (g - f), hint_a (g + Complex.I • f), hint_a (g - Complex.I • f),
    hpol g f]
  push_cast; ring

end SquareFunction

end MeasureTheory

end
