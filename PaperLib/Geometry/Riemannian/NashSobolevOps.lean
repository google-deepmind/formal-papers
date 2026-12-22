/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
public import TauCeti.Analysis.Sobolev.BesselPotential.SmoothMultiplier
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Sobolev Operators, Pythagorean Identity, and Multipliers on `H^s(E, ℂ)`

This file builds the linear and bilinear operator toolkit on Mathlib's Hilbert Bessel-potential
spaces `H^{s}(E, ℂ)` needed for Günther's elliptic-perturbation proof of the Nash smooth isometric
embedding theorem.

## Main declarations

* Bounded Fourier multipliers `fourierMultH`, Bessel shift `besselNegTwoH`, derivatives
  `lineDerivH`, `laplacianH`, `iterLineDerivH`, second-order Riesz operators `rieszSecondH` and
  their summed `L²` bound `sum_norm_sq_rieszSecondH_le`, plus the exact Pythagorean identity
  `norm_sq_add_one_eq` and compact-support `H^k` bound
  `exists_norm_H_le_of_tsupport_subset_closedBall`.
* `L²` extraction `toLpZeroH`, Sobolev algebra multiplication `mulH`, `L^∞ · L²` multiplication
  `mulLinfL2H`, smooth bounded-derivative multipliers `smulSmoothH`, and distributional Leibniz
  rules `lineDeriv_mulLinfL2H` / `lineDeriv_mulH`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Filter Module Topology ContinuousLinearMap TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace FourierTransform LineDeriv Laplacian Real
open scoped ContDiff

section BasicOps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Helper: in `H^0(E, ℂ)`, `u.toLp` represents `u.toDistr`. -/
private theorem toLp_toTemperedDistribution_zero (u : H^{0}(E, ℂ)) :
    ((u.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.toDistr := by
  simp

/-- Helper: `L²` norm squared of `f : Lp ℂ 2 volume` equals `∫ ξ, ‖f ξ‖ ^ 2`. -/
theorem norm_sq_Lp_two_eq_integral (f : Lp ℂ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  have h : @inner ℂ (Lp ℂ 2 (volume : Measure E)) _ f f = ∫ ξ, inner ℂ (f ξ) (f ξ) :=
    L2.inner_def f f
  have hre := congrArg (RCLike.re (K := ℂ)) h
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at hre
  rw [hre]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f ξ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The complexified Bessel weight `ξ ↦ (1 + ‖ξ‖ ^ 2) ^ r` has temperate growth for every `r`. -/
private theorem hasTemperateGrowth_besselWeight (r : ℝ) :
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ r : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

/-- Auxiliary Fourier-side representation of a bounded multiplier on `H^s(E, ℂ)`. -/
theorem exists_smulLeftCLM_fourier_mul_eq {s : ℝ} {g : E → ℂ}
    (hg : g.HasTemperateGrowth) {C : ℝ} (hC : 0 ≤ C) (hgb : ∀ ξ, ‖g ξ‖ ≤ C)
    (u : H^{s}(E, ℂ)) :
    ∃ G : Lp ℂ 2 (volume : Measure E),
      smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
        (𝓕 (fourierMultiplierCLM ℂ g u.toDistr)) = G ∧
      (G : E → ℂ) =ᵐ[volume] (fun ξ ↦ g ξ * (𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) ξ) ∧
      ‖G‖ ≤ C * ‖u‖ := by
  set G₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  have hG₀ : smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕 u.toDistr) =
      G₀ := by
    rw [← fourier_besselPotential_eq_smulLeftCLM_fourier_apply, u.bessel_toDistr_eq_toLp,
      Lp.fourier_toTemperedDistribution_eq]
  have hmem : MemLp (fun ξ ↦ g ξ * G₀ ξ) 2 (volume : Measure E) := by
    have hsm : AEStronglyMeasurable (fun ξ ↦ g ξ * G₀ ξ) (volume : Measure E) :=
      hg.1.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable G₀)
    have hCG : MemLp (fun ξ ↦ (C : ℂ) * G₀ ξ) 2 (volume : Measure E) :=
      (Lp.memLp G₀).const_mul (C : ℂ)
    refine hCG.of_le hsm (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hgb ξ) (norm_nonneg _)
  refine ⟨hmem.toLp _, ?_, hmem.coeFn_toLp, ?_⟩
  · have hws := hasTemperateGrowth_besselWeight (E := E) (s / 2)
    rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
      smulLeftCLM_smulLeftCLM_apply hg hws]
    have hmul : g * (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) =
        (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) * g := mul_comm _ _
    rw [hmul, ← smulLeftCLM_smulLeftCLM_apply hws hg, hG₀]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply hg, Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by
      dsimp only
      simp only [hξ, smul_eq_mul])
  · have hnorm : ‖hmem.toLp _‖ ≤ ‖(C : ℂ) • G₀‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_smul (C : ℂ) G₀] with ξ hξ hsm
      rw [hξ, hsm, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hgb ξ) (norm_nonneg _)
    calc ‖hmem.toLp _‖ ≤ ‖(C : ℂ) • G₀‖ := hnorm
      _ = C * ‖G₀‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
      _ = C * ‖u‖ := by rw [BesselPotentialSpace.norm_fourier_toLp_eq]

/-- A bounded temperate-growth Fourier multiplier acts boundedly on `H^s(E, ℂ)`. -/
def fourierMultH (s : ℝ) {g : E → ℂ} (hg : g.HasTemperateGrowth) {C : ℝ} (hC : 0 ≤ C)
    (hgb : ∀ ξ, ‖g ξ‖ ≤ C) : H^{s}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) :=
  LinearMap.mkContinuous
    { toFun u := (u.memSobolev_toDistr.fourierMultiplierCLM_of_bounded hg ⟨C, hgb⟩
        ).toBesselPotentialSpace
      map_add' u v := BesselPotentialSpace.ext (by simp)
      map_smul' c u := BesselPotentialSpace.ext (by simp) }
    C fun u ↦ by
      obtain ⟨G, hG, -, hle⟩ := exists_smulLeftCLM_fourier_mul_eq hg hC hgb u
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq ?_).trans_le hle
      rwa [MemSobolev.toBesselPotentialSpace_toDistr]

@[simp]
theorem toDistr_fourierMultH (s : ℝ) {g : E → ℂ} (hg : g.HasTemperateGrowth) {C : ℝ} (hC : 0 ≤ C)
    (hgb : ∀ ξ, ‖g ξ‖ ≤ C) (u : H^{s}(E, ℂ)) :
    (fourierMultH s hg hC hgb u).toDistr = fourierMultiplierCLM ℂ g u.toDistr :=
  MemSobolev.toBesselPotentialSpace_toDistr _

theorem norm_fourierMultH_le (s : ℝ) {g : E → ℂ} (hg : g.HasTemperateGrowth) {C : ℝ} (hC : 0 ≤ C)
    (hgb : ∀ ξ, ‖g ξ‖ ≤ C) (u : H^{s}(E, ℂ)) :
    ‖fourierMultH s hg hC hgb u‖ ≤ C * ‖u‖ :=
  (fourierMultH s hg hC hgb).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ hC _) u

/-- The Bessel potential `J^{-2}` is an exact linear isometry `H^s(E, ℂ) →ₗᵢ[ℂ] H^{s + 2}(E, ℂ)`. -/
def besselNegTwoH (s : ℝ) : H^{s}(E, ℂ) →ₗᵢ[ℂ] H^{s + 2}(E, ℂ) where
  toFun u :=
    { toDistr := besselPotential E ℂ (-2) u.toDistr
      toLp := u.toLp
      bessel_toDistr_eq_toLp := by
        rw [besselPotential_besselPotential_apply, show (-2 : ℝ) + (s + 2) = s by ring,
          u.bessel_toDistr_eq_toLp] }
  map_add' u v := BesselPotentialSpace.ext (by simp)
  map_smul' c u := BesselPotentialSpace.ext (by simp)
  norm_map' u := by
    rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq]
    rfl

@[simp]
theorem toDistr_besselNegTwoH (s : ℝ) (u : H^{s}(E, ℂ)) :
    (besselNegTwoH s u).toDistr = besselPotential E ℂ (-2) u.toDistr := by
  unfold besselNegTwoH
  rfl

theorem norm_besselNegTwoH (s : ℝ) (u : H^{s}(E, ℂ)) :
    ‖besselNegTwoH s u‖ = ‖u‖ :=
  (besselNegTwoH s).norm_map u

/-- Directional derivative `∂_m : H^s(E, ℂ) →L[ℂ] H^{s - 1}(E, ℂ)`. -/
def lineDerivH (s : ℝ) (m : E) : H^{s}(E, ℂ) →L[ℂ] H^{s - 1}(E, ℂ) :=
  LinearMap.mkContinuous
    { toFun u := (u.memSobolev_toDistr.lineDerivOp (m := m)).toBesselPotentialSpace
      map_add' u v := BesselPotentialSpace.ext (by
        simp only [MemSobolev.toBesselPotentialSpace_toDistr, BesselPotentialSpace.toDistr_add]
        exact LineDeriv.lineDerivOp_add m u.toDistr v.toDistr)
      map_smul' c u := BesselPotentialSpace.ext (by
        simp only [MemSobolev.toBesselPotentialSpace_toDistr, BesselPotentialSpace.toDistr_smul,
          RingHom.id_apply]
        exact LineDeriv.lineDerivOp_smul m c u.toDistr) }
    (2 * π * ‖m‖) fun u ↦ by
      have hg : (fun ξ : E ↦ (2 * π * Complex.I) *
          (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * inner ℝ ξ m : ℝ) : ℂ)).HasTemperateGrowth := by
        fun_prop
      have hgb : ∀ ξ : E, ‖(2 * π * Complex.I) *
          (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * inner ℝ ξ m : ℝ) : ℂ)‖ ≤ 2 * π * ‖m‖ := fun ξ ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have h1 : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * |inner ℝ ξ m| ≤ ‖m‖ := by
          have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
          have hsq : ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * |inner ℝ ξ m|) ^ 2 ≤ ‖m‖ ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) 2,
              ← Real.rpow_mul hpos.le]
            norm_num
            rw [Real.rpow_neg_one]
            calc (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ m) ^ 2
                = (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ m| ^ 2 := by rw [sq_abs]
              _ ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * (‖ξ‖ * ‖m‖) ^ 2 := by
                  gcongr
                  exact abs_real_inner_le_norm ξ m
              _ = (‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) * ‖m‖ ^ 2 := by ring
              _ ≤ 1 * ‖m‖ ^ 2 := by
                  gcongr
                  exact (div_le_one hpos).2 (by linarith)
              _ = ‖m‖ ^ 2 := one_mul _
          exact le_of_sq_le_sq hsq (norm_nonneg m)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      obtain ⟨G, hG, -, hle⟩ := exists_smulLeftCLM_fourier_mul_eq hg (by positivity) hgb u
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq (G := G) ?_).trans_le hle
      have hws := hasTemperateGrowth_besselWeight (E := E) (s / 2)
      have hws1 := hasTemperateGrowth_besselWeight (E := E) ((s - 1) / 2)
      have him : (fun x : E ↦ ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
      rw [MemSobolev.toBesselPotentialSpace_toDistr, fourier_lineDerivOp_eq, map_smul,
        smulLeftCLM_smulLeftCLM_apply him hws1]
      rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        smulLeftCLM_smulLeftCLM_apply hg hws] at hG
      rw [← hG]
      have hsym : (fun ξ : E ↦ (2 * π * Complex.I) *
            (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * inner ℝ ξ m : ℝ) : ℂ)) *
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) =
          (2 * π * Complex.I) • ((fun ξ : E ↦ ((inner ℝ ξ m : ℝ) : ℂ)) *
            (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ))) := by
        ext ξ
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        have hr : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) =
            (1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1
          ring
        calc (2 * π * Complex.I) *
              ((((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((inner ℝ ξ m : ℝ) : ℂ)) *
              (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
            = (2 * π * Complex.I) * (((inner ℝ ξ m : ℝ) : ℂ) *
                (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by
              rw [Complex.ofReal_mul]; ring
          _ = (2 * π * Complex.I) * (((inner ℝ ξ m : ℝ) : ℂ) *
                (((1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ)) := by rw [hr]
      rw [hsym, smulLeftCLM_smul (him.mul hws1), smul_apply]

@[simp]
theorem toDistr_lineDerivH (s : ℝ) (m : E) (u : H^{s}(E, ℂ)) :
    (lineDerivH s m u).toDistr = ∂_{m} u.toDistr :=
  MemSobolev.toBesselPotentialSpace_toDistr _

theorem norm_lineDerivH_le (s : ℝ) (m : E) (u : H^{s}(E, ℂ)) :
    ‖lineDerivH s m u‖ ≤ 2 * π * ‖m‖ * ‖u‖ :=
  (lineDerivH s m).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by positivity) _) u

/-- Laplacian `Δ : H^s(E, ℂ) →L[ℂ] H^{s - 2}(E, ℂ)`. -/
def laplacianH (s : ℝ) : H^{s}(E, ℂ) →L[ℂ] H^{s - 2}(E, ℂ) :=
  LinearMap.mkContinuous
    { toFun u := (u.memSobolev_toDistr.laplacian).toBesselPotentialSpace
      map_add' u v := BesselPotentialSpace.ext (by
        simp only [MemSobolev.toBesselPotentialSpace_toDistr, BesselPotentialSpace.toDistr_add,
          ← laplacianCLM_apply, map_add])
      map_smul' c u := BesselPotentialSpace.ext (by
        simp only [MemSobolev.toBesselPotentialSpace_toDistr, BesselPotentialSpace.toDistr_smul,
          RingHom.id_apply, ← laplacianCLM_apply, map_smul]) }
    ((2 * π) ^ 2) fun u ↦ by
      have hg : (fun ξ : E ↦ ((-(2 * π) ^ 2 *
          ((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) * ‖ξ‖ ^ 2) : ℝ) : ℂ)).HasTemperateGrowth := by
        fun_prop
      have hgb : ∀ ξ : E, ‖((-(2 * π) ^ 2 *
          ((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ ≤ (2 * π) ^ 2 := fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Real.rpow_neg_one]
        have hle : (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith
        nlinarith [sq_nonneg (2 * π)]
      obtain ⟨G, hG, -, hle⟩ := exists_smulLeftCLM_fourier_mul_eq hg (by positivity) hgb u
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq (G := G) ?_).trans_le hle
      have hws := hasTemperateGrowth_besselWeight (E := E) (s / 2)
      have hws2 := hasTemperateGrowth_besselWeight (E := E) ((s - 2) / 2)
      have hn2 : (fun x : E ↦ ((‖x‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
      rw [MemSobolev.toBesselPotentialSpace_toDistr, laplacian_eq_fourierMultiplierCLM,
        ← Complex.coe_smul (-(2 * π) ^ 2), fourierMultiplierCLM_apply,
        FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq, map_smul,
        smulLeftCLM_smulLeftCLM_apply hn2 hws2]
      rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        smulLeftCLM_smulLeftCLM_apply hg hws] at hG
      rw [← hG]
      have hsym : (fun ξ : E ↦ ((-(2 * π) ^ 2 *
            ((1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) * ‖ξ‖ ^ 2) : ℝ) : ℂ)) *
          (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) =
          ((-(2 * π) ^ 2 : ℝ) : ℂ) • ((fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - 2) / 2) : ℝ) : ℂ))) := by
        ext ξ
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        have hr : (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) =
            (1 + ‖ξ‖ ^ 2) ^ ((s - 2) / 2) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1
          ring
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        rw [← hr]
        ring
      rw [hsym, smulLeftCLM_smul (hn2.mul hws2), smul_apply]

@[simp]
theorem toDistr_laplacianH (s : ℝ) (u : H^{s}(E, ℂ)) :
    (laplacianH s u).toDistr = Δ u.toDistr :=
  MemSobolev.toBesselPotentialSpace_toDistr _

theorem norm_laplacianH_le (s : ℝ) (u : H^{s}(E, ℂ)) :
    ‖laplacianH s u‖ ≤ (2 * π) ^ 2 * ‖u‖ :=
  (laplacianH s).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by positivity) _) u

/-- Second-order Riesz operator `∂_{m₁} ∂_{m₂} J^{-2} : H^s(E, ℂ) →L[ℂ] H^s(E, ℂ)`. -/
def rieszSecondH (s : ℝ) (m₁ m₂ : E) : H^{s}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) :=
  (BesselPotentialSpace.inclusion (by linarith : s ≤ s + 2 - 1 - 1)) ∘L
    lineDerivH (s + 2 - 1) m₁ ∘L lineDerivH (s + 2) m₂ ∘L
      (besselNegTwoH s).toContinuousLinearMap

@[simp]
theorem toDistr_rieszSecondH (s : ℝ) (m₁ m₂ : E) (u : H^{s}(E, ℂ)) :
    (rieszSecondH s m₁ m₂ u).toDistr =
      ∂_{m₁} (∂_{m₂} (besselPotential E ℂ (-2) u.toDistr)) := by
  simp [rieszSecondH]

theorem norm_rieszSecondH_le (s : ℝ) (m₁ m₂ : E) (u : H^{s}(E, ℂ)) :
    ‖rieszSecondH s m₁ m₂ u‖ ≤ (2 * π) ^ 2 * ‖m₁‖ * ‖m₂‖ * ‖u‖ := by
  have h1 := BesselPotentialSpace.norm_inclusion_apply_le (by linarith : s ≤ s + 2 - 1 - 1)
    (lineDerivH (s + 2 - 1) m₁ (lineDerivH (s + 2) m₂ (besselNegTwoH s u)))
  have h2 := norm_lineDerivH_le (s + 2 - 1) m₁ (lineDerivH (s + 2) m₂ (besselNegTwoH s u))
  have h3 := norm_lineDerivH_le (s + 2) m₂ (besselNegTwoH s u)
  rw [norm_besselNegTwoH] at h3
  calc ‖rieszSecondH s m₁ m₂ u‖
      ≤ ‖lineDerivH (s + 2 - 1) m₁ (lineDerivH (s + 2) m₂ (besselNegTwoH s u))‖ := h1
    _ ≤ 2 * π * ‖m₁‖ * ‖lineDerivH (s + 2) m₂ (besselNegTwoH s u)‖ := h2
    _ ≤ 2 * π * ‖m₁‖ * (2 * π * ‖m₂‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * π) ^ 2 * ‖m₁‖ * ‖m₂‖ * ‖u‖ := by ring

/-- Exact Fourier symbol of `∂_{m₁} ∂_{m₂} J^{-2}`. -/
private theorem rieszSecondH_eq_fourierMultH (s : ℝ) (m₁ m₂ : E) (u : H^{s}(E, ℂ)) :
    (rieszSecondH s m₁ m₂ u).toDistr =
      fourierMultiplierCLM ℂ
        (fun ξ : E ↦ ((-(2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) *
          inner ℝ ξ m₁ * inner ℝ ξ m₂ : ℝ) : ℂ)) u.toDistr := by
  rw [toDistr_rieszSecondH]
  suffices hF : 𝓕 (∂_{m₁} (∂_{m₂} (besselPotential E ℂ (-2) u.toDistr))) =
      𝓕 (fourierMultiplierCLM ℂ
        (fun ξ : E ↦ ((-(2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) *
          inner ℝ ξ m₁ * inner ℝ ξ m₂ : ℝ) : ℂ)) u.toDistr) by
    simpa [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ hF
  have hw2 := hasTemperateGrowth_besselWeight (E := E) ((-2 : ℝ) / 2)
  have hm1 : (fun x : E ↦ ((inner ℝ x m₁ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hm2 : (fun x : E ↦ ((inner ℝ x m₂ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [fourier_lineDerivOp_eq, fourier_lineDerivOp_eq,
    fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
    fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    map_smul, smul_smul,
    smulLeftCLM_smulLeftCLM_apply hw2 hm2,
    smulLeftCLM_smulLeftCLM_apply (hw2.mul hm2) hm1,
    ← smul_apply, ← smulLeftCLM_smul ((hw2.mul hm2).mul hm1)]
  congr 2
  ext ξ
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hI : (2 * π * Complex.I) * (2 * π * Complex.I) = -((2 * π : ℂ) ^ 2) := by
    calc (2 * π * Complex.I) * (2 * π * Complex.I)
        = (2 * π : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = -((2 * π : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
  rw [hI]
  norm_num
  ring

/-- **Summed second-order Riesz bound**: over any orthonormal basis `b`,
`∑ i, ∑ j, ‖∂_{b i} ∂_{b j} J^{-2} u‖_{H^s}^2 ≤ (2π)^4 ‖u‖_{H^s}^2`. -/
theorem sum_norm_sq_rieszSecondH_le {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (s : ℝ)
    (u : H^{s}(E, ℂ)) :
    ∑ i : Fin n, ∑ j : Fin n, ‖rieszSecondH s (b i) (b j) u‖ ^ 2 ≤
      (2 * π) ^ 4 * ‖u‖ ^ 2 := by
  set G₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  have hG₀_norm : ‖u‖ ^ 2 = ∫ ξ, ‖G₀ ξ‖ ^ 2 := by
    rw [← BesselPotentialSpace.norm_fourier_toLp_eq, norm_sq_Lp_two_eq_integral]
  have hterm : ∀ i j : Fin n, ‖rieszSecondH s (b i) (b j) u‖ ^ 2 =
      ∫ ξ, ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2 *
        ‖G₀ ξ‖ ^ 2 := by
    intro i j
    set g : E → ℂ := fun ξ ↦ ((-(2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-1 : ℝ) *
      inner ℝ ξ (b i) * inner ℝ ξ (b j) : ℝ) : ℂ)
    have hg : g.HasTemperateGrowth := by fun_prop
    have hgb : ∀ ξ, ‖g ξ‖ ≤ (2 * π) ^ 2 := fun ξ ↦ by
      simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π) ^ 2), Real.rpow_neg_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2)⁻¹)]
      have hbi : |inner ℝ ξ (b i)| ≤ ‖ξ‖ := by
        simpa [b.orthonormal.1 i] using abs_real_inner_le_norm ξ (b i)
      have hbj : |inner ℝ ξ (b j)| ≤ ‖ξ‖ := by
        simpa [b.orthonormal.1 j] using abs_real_inner_le_norm ξ (b j)
      have hsq : (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)| ≤ 1 := by
        calc (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|
            ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ * ‖ξ‖ := by gcongr
          _ = (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by ring
          _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
      nlinarith [sq_nonneg (2 * π)]
    obtain ⟨G, hG, hae, -⟩ := exists_smulLeftCLM_fourier_mul_eq hg (by positivity) hgb u
    have hnorm : ‖rieszSecondH s (b i) (b j) u‖ = ‖G‖ :=
      BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq
        (by rw [rieszSecondH_eq_fourierMultH]; exact hG)
    rw [hnorm, norm_sq_Lp_two_eq_integral]
    refine integral_congr_ae (hae.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, norm_mul, mul_pow]
    congr 1
    simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π) ^ 2), Real.rpow_neg_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2)⁻¹)]
  have hint_G₀ : Integrable (fun ξ ↦ ‖G₀ ξ‖ ^ 2) := (Lp.memLp G₀).norm.integrable_sq
  have hint_term : ∀ i j : Fin n,
      Integrable (fun ξ ↦ ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ *
        |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2 * ‖G₀ ξ‖ ^ 2) := by
    intro i j
    have hcont_inv : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2)⁻¹ :=
      (continuous_const.add (continuous_norm.pow 2)).inv₀
        fun ξ ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)
    have hcont_w : Continuous fun ξ : E ↦ ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ *
        |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2 :=
      (((continuous_const.mul hcont_inv).mul (continuous_id.inner continuous_const).abs).mul
        (continuous_id.inner continuous_const).abs).pow 2
    refine (hint_G₀.const_mul ((2 * π) ^ 4)).mono'
      (hcont_w.aestronglyMeasurable.mul hint_G₀.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hbi : |inner ℝ ξ (b i)| ≤ ‖ξ‖ := by
      simpa [b.orthonormal.1 i] using abs_real_inner_le_norm ξ (b i)
    have hbj : |inner ℝ ξ (b j)| ≤ ‖ξ‖ := by
      simpa [b.orthonormal.1 j] using abs_real_inner_le_norm ξ (b j)
    have h1 : (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)| ≤ 1 := by
      calc (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|
          ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ * ‖ξ‖ := by gcongr
        _ = (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by ring
        _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
    have h2 : ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2 ≤
        (2 * π) ^ 4 := by
      calc ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2
          = ((2 * π) ^ 2 * ((1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|)) ^ 2 := by
            ring
        _ ≤ ((2 * π) ^ 2 * 1) ^ 2 := by gcongr
        _ = (2 * π) ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  simp_rw [hterm]
  simp_rw [← integral_finsetSum _ fun j _ ↦ hint_term _ j]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term i j]
  rw [hG₀_norm, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun ξ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
    (hint_G₀.const_mul _) (ae_of_all _ fun ξ ↦ ?_)
  have hsum : ∑ i : Fin n, ∑ j : Fin n,
      ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2 * ‖G₀ ξ‖ ^ 2 =
      (2 * π) ^ 4 * ((1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2) ^ 2 * ‖G₀ ξ‖ ^ 2 := by
    have hinner : ∑ i : Fin n, (inner ℝ ξ (b i)) ^ 2 = ‖ξ‖ ^ 2 := by
      simpa only [real_inner_comm] using b.sum_sq_inner_right ξ
    calc ∑ i : Fin n, ∑ j : Fin n,
          ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2 * ‖G₀ ξ‖ ^ 2
        = (2 * π) ^ 4 * ((1 + ‖ξ‖ ^ 2)⁻¹) ^ 2 *
            (∑ i : Fin n, (inner ℝ ξ (b i)) ^ 2) * (∑ j : Fin n, (inner ℝ ξ (b j)) ^ 2) *
            ‖G₀ ξ‖ ^ 2 := by
          have h1 : ∀ i : Fin n, ∑ j : Fin n,
              ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2 *
                ‖G₀ ξ‖ ^ 2 =
              (2 * π) ^ 4 * ((1 + ‖ξ‖ ^ 2)⁻¹) ^ 2 * (inner ℝ ξ (b i)) ^ 2 *
                (∑ j : Fin n, (inner ℝ ξ (b j)) ^ 2) * ‖G₀ ξ‖ ^ 2 := fun i ↦ by
            have hterm' : ∀ j : Fin n,
                ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| * |inner ℝ ξ (b j)|) ^ 2 *
                  ‖G₀ ξ‖ ^ 2 =
                ((2 * π) ^ 4 * ((1 + ‖ξ‖ ^ 2)⁻¹) ^ 2 * (inner ℝ ξ (b i)) ^ 2 * ‖G₀ ξ‖ ^ 2) *
                  (inner ℝ ξ (b j)) ^ 2 := fun j ↦ by
              rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
            simp_rw [hterm', ← Finset.mul_sum]; ring
          simp_rw [h1]
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (2 * π) ^ 4 * ((1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2) ^ 2 * ‖G₀ ξ‖ ^ 2 := by
          rw [hinner]; ring
  dsimp only
  rw [hsum]
  have hle : ((1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2) ^ 2 ≤ 1 := by
    have h0 : (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    nlinarith [show 0 ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 by positivity]
  have hmul : (2 * π) ^ 4 * ((1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2) ^ 2 ≤ (2 * π) ^ 4 := by
    nlinarith [show (0 : ℝ) ≤ (2 * π) ^ 4 by positivity]
  exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)

/-- **Exact Pythagorean identity on `H^{s + 1}(E, ℂ)`**: for any orthonormal basis `b`,
`‖u‖_{H^{s+1}}^2 = ‖u‖_{H^s}^2 + (2π)^{-2} ∑ i, ‖∂_{b i} u‖_{H^s}^2`. -/
theorem norm_sq_add_one_eq {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (s : ℝ)
    (u : H^{s + 1}(E, ℂ)) :
    ‖u‖ ^ 2 = ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) u‖ ^ 2 +
      ((2 * π) ^ 2)⁻¹ *
        ∑ i : Fin n, ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)
          (lineDerivH (s + 1) (b i) u)‖ ^ 2 := by
  set G₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 u.toLp
  have hG₀_norm : ‖u‖ ^ 2 = ∫ ξ, ‖G₀ ξ‖ ^ 2 := by
    rw [← BesselPotentialSpace.norm_fourier_toLp_eq, norm_sq_Lp_two_eq_integral]
  have hint_G₀ : Integrable (fun ξ ↦ ‖G₀ ξ‖ ^ 2) := (Lp.memLp G₀).norm.integrable_sq
  have hws := hasTemperateGrowth_besselWeight (E := E) (s / 2)
  have hws1 := hasTemperateGrowth_besselWeight (E := E) ((s + 1) / 2)
  have hw0 := hasTemperateGrowth_besselWeight (E := E) (-1 / 2 : ℝ)
  have hw0b : ∀ ξ : E, ‖(((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := fun ξ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by norm_num)
  obtain ⟨G₁, hG₁, hae₁, -⟩ := exists_smulLeftCLM_fourier_mul_eq hw0 zero_le_one hw0b u
  have hnorm₁ : ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) u‖ ^ 2 =
      ∫ ξ, (1 + ‖ξ‖ ^ 2)⁻¹ * ‖G₀ ξ‖ ^ 2 := by
    have hEq : ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1) u‖ = ‖G₁‖ := by
      refine BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq ?_
      rw [BesselPotentialSpace.toDistr_inclusion]
      rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        smulLeftCLM_smulLeftCLM_apply hw0 hws1] at hG₁
      rw [← hG₁]
      congr 2
      ext ξ
      simp only [Pi.mul_apply, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity :
        (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
      congr 2
      ring
    rw [hEq, norm_sq_Lp_two_eq_integral]
    refine integral_congr_ae (hae₁.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.rpow_neg_one]
  have hnorm_d : ∀ i : Fin n,
      ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)
        (lineDerivH (s + 1) (b i) u)‖ ^ 2 =
      ∫ ξ, (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2 * ‖G₀ ξ‖ ^ 2 := by
    intro i
    set g : E → ℂ := fun ξ ↦ (2 * π * Complex.I) *
      (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * inner ℝ ξ (b i) : ℝ) : ℂ)
    have hbi_tg : (fun x : E ↦ ((inner ℝ x (b i) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    have hg : g.HasTemperateGrowth := by
      have heq : g = (fun _ : E ↦ (2 * π * Complex.I : ℂ)) *
          ((fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
            (fun ξ : E ↦ ((inner ℝ ξ (b i) : ℝ) : ℂ))) := by
        ext ξ
        simp [g, Complex.ofReal_mul]
      rw [heq]
      exact (Function.HasTemperateGrowth.const _).mul (hw0.mul hbi_tg)
    have hgb : ∀ ξ : E, ‖g ξ‖ ≤ 2 * π := fun ξ ↦ by
      simp only [g, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ))]
      have hbi : |inner ℝ ξ (b i)| ≤ ‖ξ‖ := by
        simpa [b.orthonormal.1 i] using abs_real_inner_le_norm ξ (b i)
      have h1 : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * |inner ℝ ξ (b i)| ≤ 1 := by
        refine le_of_sq_le_sq ?_ zero_le_one
        rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one]
        calc (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2
            = (1 + ‖ξ‖ ^ 2)⁻¹ * |inner ℝ ξ (b i)| ^ 2 := by rw [sq_abs]
          _ ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by gcongr
          _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
      nlinarith [Real.pi_pos]
    obtain ⟨Gi, hGi, haei, -⟩ := exists_smulLeftCLM_fourier_mul_eq hg (by positivity) hgb u
    have hEq : ‖BesselPotentialSpace.inclusion (by linarith : s ≤ s + 1 - 1)
        (lineDerivH (s + 1) (b i) u)‖ = ‖Gi‖ := by
      refine BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq ?_
      rw [BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH, fourier_lineDerivOp_eq,
        map_smul, smulLeftCLM_smulLeftCLM_apply hbi_tg hws]
      rw [fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        smulLeftCLM_smulLeftCLM_apply hg hws1] at hGi
      rw [← hGi]
      have hsym : g * (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ)) =
          (2 * π * Complex.I) • ((fun ξ : E ↦ ((inner ℝ ξ (b i) : ℝ) : ℂ)) *
            (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))) := by
        ext ξ
        simp only [g, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        have hr : (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) =
            (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1
          ring
        calc (2 * π * Complex.I) *
              ((((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * ((inner ℝ ξ (b i) : ℝ) : ℂ)) *
              (((1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ)
            = (2 * π * Complex.I) * (((inner ℝ ξ (b i) : ℝ) : ℂ) *
                (((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ)) := by
              rw [Complex.ofReal_mul]; ring
          _ = (2 * π * Complex.I) * (((inner ℝ ξ (b i) : ℝ) : ℂ) *
                (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by rw [hr]
      rw [hsym, smulLeftCLM_smul (hbi_tg.mul hws), smul_apply]
    rw [hEq, norm_sq_Lp_two_eq_integral]
    refine integral_congr_ae (haei.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, norm_mul, mul_pow]
    congr 1
    simp only [g, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)), mul_pow, sq_abs]
    have hpow : ((1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 = (1 + ‖ξ‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one]
    rw [hpow]
    ring
  have hcont_inv : Continuous fun ξ : E ↦ (1 + ‖ξ‖ ^ 2)⁻¹ :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀
      fun ξ ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)
  have hint_1 : Integrable (fun ξ ↦ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖G₀ ξ‖ ^ 2) := by
    refine hint_G₀.mono'
      (hcont_inv.aestronglyMeasurable.mul hint_G₀.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖ξ‖]))
  have hint_d : ∀ i : Fin n,
      Integrable (fun ξ ↦ (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2 * ‖G₀ ξ‖ ^ 2) := by
    intro i
    have hcont_di : Continuous fun ξ : E ↦
        (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2 :=
      (continuous_const.mul hcont_inv).mul ((continuous_id.inner continuous_const).pow 2)
    refine (hint_G₀.const_mul ((2 * π) ^ 2)).mono'
      (hcont_di.aestronglyMeasurable.mul hint_G₀.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hbi : (inner ℝ ξ (b i)) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [b.orthonormal.1 i] using abs_real_inner_le_norm ξ (b i)) 2
    have h1 : (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2 ≤ 1 := by
      calc (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2
          ≤ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by gcongr
        _ ≤ 1 := by rw [inv_mul_le_iff₀ (by positivity)]; linarith
    have h2 : (2 * π) ^ 2 * ((1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2) ≤ (2 * π) ^ 2 := by
      nlinarith [sq_nonneg (2 * π)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rw [hG₀_norm, hnorm₁]
  simp_rw [hnorm_d]
  rw [← integral_finsetSum _ fun i _ ↦ hint_d i, ← integral_const_mul,
    ← integral_add hint_1 ((integrable_finsetSum _ fun i _ ↦ hint_d i).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hinner : ∑ i : Fin n, (inner ℝ ξ (b i)) ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [real_inner_comm] using b.sum_sq_inner_right ξ
  have hpos : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hpi : ((2 * π) ^ 2 : ℝ) ≠ 0 := by positivity
  have hsum : ∑ i : Fin n, (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * (inner ℝ ξ (b i)) ^ 2 * ‖G₀ ξ‖ ^ 2 =
      (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2)⁻¹ * ‖ξ‖ ^ 2 * ‖G₀ ξ‖ ^ 2 := by
    rw [← hinner]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum]
  field_simp

/-- Iterated directional derivative `∂^{m} : H^s(E, ℂ) →L[ℂ] H^{s - k}(E, ℂ)`. -/
def iterLineDerivH : ∀ (k : ℕ) (s : ℝ), (Fin k → E) → H^{s}(E, ℂ) →L[ℂ] H^{s - (k : ℝ)}(E, ℂ)
  | 0, s, _ => BesselPotentialSpace.inclusion (by simp)
  | k + 1, s, m =>
      (BesselPotentialSpace.inclusion (by push_cast; linarith :
        s - (k + 1 : ℕ) ≤ s - (k : ℝ) - 1)) ∘L
        lineDerivH (s - (k : ℝ)) (m 0) ∘L iterLineDerivH k s (fun i ↦ m i.succ)

@[simp]
theorem toDistr_iterLineDerivH (k : ℕ) (s : ℝ) (m : Fin k → E) (u : H^{s}(E, ℂ)) :
    (iterLineDerivH k s m u).toDistr = ∂^{m} u.toDistr := by
  induction k generalizing s with
  | zero =>
    simp [iterLineDerivH, LineDeriv.iteratedLineDerivOp_fin_zero]
  | succ k ih =>
    simp only [iterLineDerivH, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH, ih]
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    rfl

theorem norm_iterLineDerivH_le (k : ℕ) (s : ℝ) (m : Fin k → E) (u : H^{s}(E, ℂ)) :
    ‖iterLineDerivH k s m u‖ ≤ (∏ i : Fin k, (2 * π * ‖m i‖)) * ‖u‖ := by
  induction k generalizing s with
  | zero =>
    simpa [iterLineDerivH] using BesselPotentialSpace.norm_inclusion_apply_le (le_of_eq (by simp)) u
  | succ k ih =>
    simp only [iterLineDerivH, ContinuousLinearMap.comp_apply, Fin.prod_univ_succ]
    refine (BesselPotentialSpace.norm_inclusion_apply_le _ _).trans ?_
    refine (norm_lineDerivH_le _ _ _).trans ?_
    have h := ih s (fun i ↦ m i.succ) u
    calc 2 * π * ‖m 0‖ * ‖iterLineDerivH k s (fun i ↦ m i.succ) u‖
        ≤ 2 * π * ‖m 0‖ * ((∏ i : Fin k, 2 * π * ‖m i.succ‖) * ‖u‖) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * π * ‖m 0‖ * (∏ i : Fin k, 2 * π * ‖m i.succ‖) * ‖u‖ := by ring

/-- **Compactly supported smooth functions have quantitative `H^k` bounds**:
if `h : E → ℂ` is smooth with `tsupport h ⊆ closedBall 0 1` and all iterated derivatives up to
order `k` bounded by `M`, then `(h : 𝓢'(E, ℂ))` lies in `H^k(E, ℂ)` with `‖u‖_{H^k} ≤ C_k * M`. -/
theorem exists_norm_H_le_of_tsupport_subset_closedBall (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : E → ℂ) (_hh : ContDiff ℝ ∞ h)
      (_hsupp : tsupport h ⊆ Metric.closedBall 0 1) (M : ℝ) (_hM : 0 ≤ M)
      (_hbd : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j h x‖ ≤ M),
      ∃ u : H^{(k : ℝ)}(E, ℂ),
        (BesselPotentialSpace.inclusion (Nat.cast_nonneg k) u).toLp =ᵐ[volume] h ∧
        ‖u‖ ≤ C * M := by
  let b := stdOrthonormalBasis ℝ E
  induction k with
  | zero =>
    set V : ℝ := ((volume : Measure E) (Metric.closedBall (0 : E) 1)).toReal
    have hVfin : (volume : Measure E) (Metric.closedBall (0 : E) 1) ≠ ⊤ :=
      (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
    refine ⟨Real.sqrt V, Real.sqrt_nonneg _, fun h hh hsupp M hM hbd ↦ ?_⟩
    have hmem : MemLp h 2 (volume : Measure E) := by
      have hcs : HasCompactSupport h :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
          ((subset_tsupport h).trans hsupp)
      exact hh.continuous.memLp_of_hasCompactSupport hcs
    let u0 : H^{0}(E, ℂ) := (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (hmem.toLp h)
    let u : H^{((0 : ℕ) : ℝ)}(E, ℂ) := u0.copy ((0 : ℕ) : ℝ) (by simp)
    have htoLp : u.toLp = hmem.toLp h := by
      rw [BesselPotentialSpace.toLp_copy u0 (by simp), ← BesselPotentialSpace.toLpₗᵢ_apply]
      exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).apply_symm_apply (hmem.toLp h)
    refine ⟨u, ?_, ?_⟩
    · have hinc : (BesselPotentialSpace.inclusion (Nat.cast_nonneg 0) u).toLp = u.toLp := by
        have hEq : BesselPotentialSpace.inclusion (Nat.cast_nonneg 0) u = u0 :=
          BesselPotentialSpace.ext (by simp [u])
        rw [hEq]
        exact (BesselPotentialSpace.toLp_copy u0 (by simp)).symm
      rw [hinc, htoLp]
      exact hmem.coeFn_toLp
    · have hnorm : ‖u‖ ^ 2 ≤ V * M ^ 2 := by
        rw [← BesselPotentialSpace.norm_toLp_eq, htoLp, norm_sq_Lp_two_eq_integral]
        calc ∫ ξ, ‖(hmem.toLp h) ξ‖ ^ 2
            = ∫ ξ, ‖h ξ‖ ^ 2 := integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by
                dsimp only; rw [hξ])
          _ = ∫ ξ in Metric.closedBall (0 : E) 1, ‖h ξ‖ ^ 2 := by
              rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
              intro ξ hξ
              have h0 : h ξ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hξ (hsupp hm)
              simp [h0]
          _ ≤ ∫ _ in Metric.closedBall (0 : E) 1, M ^ 2 := by
              refine setIntegral_mono_on (hmem.norm.integrable_sq.integrableOn)
                (integrableOn_const hVfin) measurableSet_closedBall fun ξ _ ↦ ?_
              have h0 : ‖h ξ‖ ≤ M := by simpa using hbd 0 le_rfl ξ
              exact pow_le_pow_left₀ (norm_nonneg _) h0 2
          _ = V * M ^ 2 := by simp [V, Measure.real_def]
      have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt V * M) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
        exact hnorm
      exact le_of_sq_le_sq hsq (by positivity)
  | succ k ih =>
    obtain ⟨Ck, hCk, hk⟩ := ih
    let d := Module.finrank ℝ E
    refine ⟨Ck * Real.sqrt (1 + (d : ℝ) * ((2 * π) ^ 2)⁻¹), by positivity,
      fun h hh hsupp M hM hbd ↦ ?_⟩
    obtain ⟨u0, hu0_ae, hu0_le⟩ := hk h hh hsupp M hM (fun j hj ↦ hbd j (Nat.le_succ_of_le hj))
    have hderiv_supp : ∀ i : Fin d, tsupport (fun x ↦ fderiv ℝ h x (b i)) ⊆
        Metric.closedBall 0 1 := fun i ↦ by
      have hsub : tsupport ((ContinuousLinearMap.apply ℝ ℂ (b i)) ∘ fderiv ℝ h) ⊆
          tsupport (fderiv ℝ h) :=
        tsupport_comp_subset (map_zero (ContinuousLinearMap.apply ℝ ℂ (b i))) (fderiv ℝ h)
      exact hsub.trans ((tsupport_fderiv_subset ℝ).trans hsupp)
    have hderiv_bd : ∀ i : Fin d, ∀ j ≤ k, ∀ x,
        ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ h y (b i)) x‖ ≤ M := fun i j hj x ↦ by
      have h1 := hh.norm_iteratedFDeriv_fderiv_apply_le (i := j) (by simp) (b i) x
      rw [b.orthonormal.1 i, mul_one] at h1
      exact h1.trans (hbd (j + 1) (Nat.succ_le_succ hj) x)
    have hderiv_smooth : ∀ i : Fin d, ContDiff ℝ ∞ (fun y ↦ fderiv ℝ h y (b i)) := fun i ↦
      (ContinuousLinearMap.apply ℝ ℂ (b i)).contDiff.comp (hh.fderiv_right le_rfl)
    have hex_d : ∀ i : Fin d, ∃ ui : H^{(k : ℝ)}(E, ℂ),
        (BesselPotentialSpace.inclusion (Nat.cast_nonneg k) ui).toLp =ᵐ[volume]
          (fun y ↦ fderiv ℝ h y (b i)) ∧ ‖ui‖ ≤ Ck * M := fun i ↦
      hk _ (hderiv_smooth i) (hderiv_supp i) M hM (hderiv_bd i)
    choose ud hud_ae hud_le using hex_d
    have hcs : HasCompactSupport h :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
        ((subset_tsupport h).trans hsupp)
    let hS : 𝓢(E, ℂ) := hcs.toSchwartzMap hh
    have hu0_eq : u0.toDistr = (hS : 𝓢'(E, ℂ)) := by
      have htoLp : (BesselPotentialSpace.inclusion (Nat.cast_nonneg k) u0).toDistr =
          u0.toDistr := BesselPotentialSpace.toDistr_inclusion _ _
      rw [← htoLp, ← toLp_toTemperedDistribution_zero]
      ext φ
      rw [Lp.toTemperedDistribution_apply,
        SchwartzMap.toTemperedDistributionCLM_apply_apply volume hS φ]
      refine integral_congr_ae (hu0_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
      rfl
    have hud_eq : ∀ i : Fin d, (ud i).toDistr = ∂_{b i} u0.toDistr := fun i ↦ by
      have htoLp : (BesselPotentialSpace.inclusion (Nat.cast_nonneg k) (ud i)).toDistr =
          (ud i).toDistr := BesselPotentialSpace.toDistr_inclusion _ _
      rw [← htoLp, ← toLp_toTemperedDistribution_zero,
        hu0_eq, lineDerivOp_toTemperedDistributionCLM_eq]
      ext φ
      rw [Lp.toTemperedDistribution_apply,
        SchwartzMap.toTemperedDistributionCLM_apply_apply volume (∂_{b i} hS) φ]
      refine integral_congr_ae ((hud_ae i).mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rfl
    have hmem_succ : MemSobolev ((k + 1 : ℕ) : ℝ) 2 u0.toDistr := by
      rw [Nat.cast_succ]
      refine TemperedDistribution.memSobolev_add_one_of_lineDerivOp ENNReal.one_lt_two
        (by norm_num) b u0.memSobolev_toDistr fun i ↦ ?_
      rw [← hud_eq i]
      exact (ud i).memSobolev_toDistr
    let u : H^{((k + 1 : ℕ) : ℝ)}(E, ℂ) := hmem_succ.toBesselPotentialSpace
    have hu_distr : u.toDistr = u0.toDistr := MemSobolev.toBesselPotentialSpace_toDistr _
    refine ⟨u, ?_, ?_⟩
    · have hinc : BesselPotentialSpace.inclusion (Nat.cast_nonneg (k + 1)) u =
          BesselPotentialSpace.inclusion (Nat.cast_nonneg k) u0 :=
        BesselPotentialSpace.ext (by simp [hu_distr])
      rw [hinc]
      exact hu0_ae
    · let u' : H^{((k : ℝ) + 1)}(E, ℂ) := u.copy ((k : ℝ) + 1) (by push_cast; ring)
      have hpyth := norm_sq_add_one_eq b (k : ℝ) u'
      have hu'_norm : ‖u'‖ = ‖u‖ := by
        rw [← BesselPotentialSpace.norm_toLp_eq,
          BesselPotentialSpace.toLp_copy u (by push_cast; ring),
          BesselPotentialSpace.norm_toLp_eq]
      have hinc_u' : BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1) u' =
          u0 := BesselPotentialSpace.ext (by simp [u', hu_distr])
      have hd_u' : ∀ i : Fin d,
          BesselPotentialSpace.inclusion (by linarith : (k : ℝ) ≤ (k : ℝ) + 1 - 1)
            (lineDerivH ((k : ℝ) + 1) (b i) u') = ud i := fun i ↦
        BesselPotentialSpace.ext (by simp [u', hu_distr, hud_eq i])
      rw [hu'_norm, hinc_u'] at hpyth
      simp_rw [hd_u'] at hpyth
      have hsq : ‖u‖ ^ 2 ≤ (Ck * Real.sqrt (1 + (d : ℝ) * ((2 * π) ^ 2)⁻¹) * M) ^ 2 := by
        rw [hpyth]
        have hsum_le : ∑ i : Fin d, ‖ud i‖ ^ 2 ≤ (d : ℝ) * (Ck * M) ^ 2 := by
          calc ∑ i : Fin d, ‖ud i‖ ^ 2
              ≤ ∑ _i : Fin d, (Ck * M) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hud_le i) 2
            _ = (d : ℝ) * (Ck * M) ^ 2 := by simp
        have hsq_r : (Ck * Real.sqrt (1 + (d : ℝ) * ((2 * π) ^ 2)⁻¹) * M) ^ 2 =
            (1 + (d : ℝ) * ((2 * π) ^ 2)⁻¹) * (Ck * M) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [hsq_r]
        calc ‖u0‖ ^ 2 + ((2 * π) ^ 2)⁻¹ * ∑ i : Fin d, ‖ud i‖ ^ 2
            ≤ (Ck * M) ^ 2 + ((2 * π) ^ 2)⁻¹ * ((d : ℝ) * (Ck * M) ^ 2) := by
              gcongr
          _ = (1 + (d : ℝ) * ((2 * π) ^ 2)⁻¹) * (Ck * M) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (by positivity)

end BasicOps

section ProductsAndMultipliers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extract the underlying `L²` function of `u ∈ H^s(E, ℂ)` for `s ≥ 0`. -/
def toLpZeroH {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) : Lp ℂ 2 (volume : Measure E) :=
  (BesselPotentialSpace.inclusion hs u).toLp

@[simp]
theorem toDistr_toLpZeroH {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    ((toLpZeroH hs u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = u.toDistr := by
  rw [toLpZeroH, toLp_toTemperedDistribution_zero, BesselPotentialSpace.toDistr_inclusion]

theorem norm_toLpZeroH_le {s : ℝ} (hs : 0 ≤ s) (u : H^{s}(E, ℂ)) :
    ‖toLpZeroH hs u‖ ≤ ‖u‖ := by
  rw [toLpZeroH, BesselPotentialSpace.norm_toLp_eq]
  exact BesselPotentialSpace.norm_inclusion_apply_le hs u

theorem toLpZeroH_add {s : ℝ} (hs : 0 ≤ s) (u v : H^{s}(E, ℂ)) :
    toLpZeroH hs (u + v) = toLpZeroH hs u + toLpZeroH hs v := by
  simp [toLpZeroH]

theorem toLpZeroH_smul {s : ℝ} (hs : 0 ≤ s) (c : ℂ) (u : H^{s}(E, ℂ)) :
    toLpZeroH hs (c • u) = c • toLpZeroH hs u := by
  simp [toLpZeroH]

theorem toLpZeroH_inclusion {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (u : H^{s}(E, ℂ)) :
    toLpZeroH hr (BesselPotentialSpace.inclusion hrs u) = toLpZeroH (hr.trans hrs) u := by
  simp [toLpZeroH]

theorem toLpZeroH_eq_of_toDistr_eq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {u : H^{r}(E, ℂ)} {v : H^{s}(E, ℂ)} (h : u.toDistr = v.toDistr) :
    toLpZeroH hr u = toLpZeroH hs v := by
  have hinc : BesselPotentialSpace.inclusion hr u = BesselPotentialSpace.inclusion hs v :=
    BesselPotentialSpace.ext (by simp [h])
  simp [toLpZeroH, hinc]

/-- Quantitative Sobolev `L^∞` embedding on `H^s(E, ℂ)` for `2s > finrank ℝ E`. -/
theorem exists_ae_norm_toLpZeroH_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(E, ℂ),
      ∀ᵐ x ∂(volume : Measure E),
        ‖toLpZeroH (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) u x‖ ≤
          C * ‖u‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_forall_ae_norm_le_mul_norm_toBesselPotentialSpace
    (E := E) (F := ℂ) hs
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hmem : MemSobolev s 2 ((toLpZeroH hs0 u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]
    exact u.memSobolev_toDistr
  have hnorm : ‖hmem.toBesselPotentialSpace‖ = ‖u‖ := by
    congr 1
    exact BesselPotentialSpace.ext (by simp [toDistr_toLpZeroH])
  simpa only [hnorm] using hbd hmem

/-- Pointwise multiplication in the Sobolev algebra `H^s(E, ℂ)` for `2s > finrank ℝ E`. -/
def mulH {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v : H^{s}(E, ℂ)) : H^{s}(E, ℂ) :=
  let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hu : MemSobolev s 2 ((toLpZeroH hs0 u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]; exact u.memSobolev_toDistr
  have hv : MemSobolev s 2 ((toLpZeroH hs0 v : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]; exact v.memSobolev_toDistr
  (hu.mul hs hv).toBesselPotentialSpace

theorem toLpZeroH_mulH_ae {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v : H^{s}(E, ℂ)) :
    let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
    (toLpZeroH hs0 (mulH hs u v) : E → ℂ) =ᵐ[volume]
      fun x ↦ toLpZeroH hs0 u x * toLpZeroH hs0 v x := by
  intro hs0
  have hu : MemSobolev s 2 ((toLpZeroH hs0 u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]; exact u.memSobolev_toDistr
  have hv : MemSobolev s 2 ((toLpZeroH hs0 v : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]; exact v.memSobolev_toDistr
  have hEq : toLpZeroH hs0 (mulH hs u v) = (hu.memLp_mul hs (toLpZeroH hs0 v)).toLp _ := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toDistr_toLpZeroH]
    exact MemSobolev.toBesselPotentialSpace_toDistr _
  rw [hEq]
  exact (hu.memLp_mul hs (toLpZeroH hs0 v)).coeFn_toLp

theorem mulH_comm {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v : H^{s}(E, ℂ)) :
    mulH hs u v = mulH hs v u := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine BesselPotentialSpace.ext ?_
  rw [← toDistr_toLpZeroH hs0, ← toDistr_toLpZeroH hs0]
  congr 1
  refine Lp.ext ?_
  filter_upwards [toLpZeroH_mulH_ae hs u v, toLpZeroH_mulH_ae hs v u] with x hx hy
  rw [hx, hy, mul_comm]

theorem mulH_add_left {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u₁ u₂ v : H^{s}(E, ℂ)) :
    mulH hs (u₁ + u₂) v = mulH hs u₁ v + mulH hs u₂ v := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine BesselPotentialSpace.ext ?_
  rw [← toDistr_toLpZeroH hs0, ← toDistr_toLpZeroH hs0]
  congr 1
  refine Lp.ext ?_
  filter_upwards [toLpZeroH_mulH_ae hs (u₁ + u₂) v, toLpZeroH_mulH_ae hs u₁ v,
    toLpZeroH_mulH_ae hs u₂ v, Lp.coeFn_add (toLpZeroH hs0 u₁) (toLpZeroH hs0 u₂),
    Lp.coeFn_add (toLpZeroH hs0 (mulH hs u₁ v)) (toLpZeroH hs0 (mulH hs u₂ v))] with x
    h12 h1 h2 ha hb
  rw [toLpZeroH_add] at h12 ⊢
  rw [h12, hb, Pi.add_apply, h1, h2, ha, Pi.add_apply, add_mul]

theorem mulH_add_right {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v₁ v₂ : H^{s}(E, ℂ)) :
    mulH hs u (v₁ + v₂) = mulH hs u v₁ + mulH hs u v₂ := by
  rw [mulH_comm, mulH_add_left, mulH_comm, mulH_comm hs v₂ u]

theorem mulH_smul_left {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (c : ℂ) (u v : H^{s}(E, ℂ)) :
    mulH hs (c • u) v = c • mulH hs u v := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine BesselPotentialSpace.ext ?_
  rw [← toDistr_toLpZeroH hs0, ← toDistr_toLpZeroH hs0]
  congr 1
  refine Lp.ext ?_
  filter_upwards [toLpZeroH_mulH_ae hs (c • u) v, toLpZeroH_mulH_ae hs u v,
    Lp.coeFn_smul c (toLpZeroH hs0 u),
    Lp.coeFn_smul c (toLpZeroH hs0 (mulH hs u v))] with x hc h1 hsa hsb
  rw [toLpZeroH_smul] at hc ⊢
  rw [hc, hsb, Pi.smul_apply, smul_eq_mul, h1, hsa, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem mulH_sub_left {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u₁ u₂ v : H^{s}(E, ℂ)) :
    mulH hs (u₁ - u₂) v = mulH hs u₁ v - mulH hs u₂ v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ u₂, mulH_add_left, mulH_smul_left, neg_one_smul,
    ← sub_eq_add_neg]

theorem mulH_sub_right {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) (u v₁ v₂ : H^{s}(E, ℂ)) :
    mulH hs u (v₁ - v₂) = mulH hs u v₁ - mulH hs u v₂ := by
  rw [mulH_comm, mulH_sub_left, mulH_comm, mulH_comm hs v₂ u]

theorem exists_norm_mulH_le {s : ℝ} (hs : Module.finrank ℝ E < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H^{s}(E, ℂ), ‖mulH hs u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_toBesselPotentialSpace_mul_le (E := E) hs
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  refine ⟨C, hC, fun u v ↦ ?_⟩
  have hu : MemSobolev s 2 ((toLpZeroH hs0 u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]; exact u.memSobolev_toDistr
  have hv : MemSobolev s 2 ((toLpZeroH hs0 v : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]; exact v.memSobolev_toDistr
  have hnu : ‖hu.toBesselPotentialSpace‖ = ‖u‖ :=
    congrArg norm (BesselPotentialSpace.ext (by simp [toDistr_toLpZeroH]))
  have hnv : ‖hv.toBesselPotentialSpace‖ = ‖v‖ :=
    congrArg norm (BesselPotentialSpace.ext (by simp [toDistr_toLpZeroH]))
  simpa only [mulH, hnu, hnv] using hbd hu hv

/-- Pointwise multiplication of an `H^r` function (`2r > n`, hence `L^∞`) with an `H^0 = L²`
function, landing in `H^0(E, ℂ)`. -/
def mulLinfL2H {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) (v : H^{0}(E, ℂ)) :
    H^{0}(E, ℂ) :=
  let hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hu : MemSobolev r 2 ((toLpZeroH hr0 u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]; exact u.memSobolev_toDistr
  (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm ((hu.memLp_mul hr v.toLp).toLp _)

theorem toLp_mulLinfL2H_ae {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (u : H^{r}(E, ℂ)) (v : H^{0}(E, ℂ)) :
    let hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
    ((mulLinfL2H hr u v).toLp : E → ℂ) =ᵐ[volume] fun x ↦ toLpZeroH hr0 u x * v.toLp x := by
  intro hr0
  have hu : MemSobolev r 2 ((toLpZeroH hr0 u : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    rw [toDistr_toLpZeroH]; exact u.memSobolev_toDistr
  have hEq : (mulLinfL2H hr u v).toLp = (hu.memLp_mul hr v.toLp).toLp _ := by
    rw [← BesselPotentialSpace.toLpₗᵢ_apply]
    exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).apply_symm_apply _
  rw [hEq]
  exact (hu.memLp_mul hr v.toLp).coeFn_toLp

theorem norm_mulLinfL2H_le_of_ae_le {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    {u : H^{r}(E, ℂ)} {M : ℝ} (hM : 0 ≤ M)
    (huM : ∀ᵐ x ∂(volume : Measure E),
      ‖toLpZeroH (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]) u x‖ ≤ M)
    (v : H^{0}(E, ℂ)) :
    ‖mulLinfL2H hr u v‖ ≤ M * ‖v‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, ← BesselPotentialSpace.norm_toLp_eq v]
  have hle : ‖(mulLinfL2H hr u v).toLp‖ ≤ ‖(M : ℂ) • v.toLp‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [toLp_mulLinfL2H_ae hr u v, huM, Lp.coeFn_smul (M : ℂ) v.toLp]
      with x hx hMx hsm
    rw [hx, hsm, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right hMx (norm_nonneg _)
  exact hle.trans_eq (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM])

theorem mulLinfL2H_inclusion_eq_mulH {s : ℝ} (hs : Module.finrank ℝ E < 2 * s)
    (u v : H^{s}(E, ℂ)) :
    let hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
    mulLinfL2H hs u (BesselPotentialSpace.inclusion hs0 v) =
      BesselPotentialSpace.inclusion hs0 (mulH hs u v) := by
  intro hs0
  refine (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext ?_)
  filter_upwards [toLp_mulLinfL2H_ae hs u (BesselPotentialSpace.inclusion hs0 v),
    toLpZeroH_mulH_ae hs u v] with x hx hy
  simp only [BesselPotentialSpace.toLpₗᵢ_apply, toLpZeroH] at hx hy ⊢
  rw [hx, hy]

/-- `mulLinfL2H` as a continuous linear map in its second (`H^0`) argument. -/
def mulLinfL2HRightCLM {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (u : H^{r}(E, ℂ)) :
    H^{0}(E, ℂ) →L[ℂ] H^{0}(E, ℂ) :=
  let hC := exists_ae_norm_toLpZeroH_le (E := E) hr
  LinearMap.mkContinuous
    { toFun v := mulLinfL2H hr u v
      map_add' v₁ v₂ := (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext (by
        filter_upwards [toLp_mulLinfL2H_ae hr u (v₁ + v₂), toLp_mulLinfL2H_ae hr u v₁,
          toLp_mulLinfL2H_ae hr u v₂, Lp.coeFn_add v₁.toLp v₂.toLp,
          Lp.coeFn_add (mulLinfL2H hr u v₁).toLp (mulLinfL2H hr u v₂).toLp]
          with x h12 h1 h2 ha hb
        simp only [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLp_add] at h12 ⊢
        rw [h12, hb, Pi.add_apply, h1, h2, ha, Pi.add_apply, mul_add]))
      map_smul' c v := (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext (by
        filter_upwards [toLp_mulLinfL2H_ae hr u (c • v), toLp_mulLinfL2H_ae hr u v,
          Lp.coeFn_smul c v.toLp, Lp.coeFn_smul c (mulLinfL2H hr u v).toLp]
          with x hc h1 hsa hsb
        simp only [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLp_smul,
          RingHom.id_apply] at hc ⊢
        rw [hc, hsb, Pi.smul_apply, smul_eq_mul, h1, hsa, Pi.smul_apply, smul_eq_mul]
        ring)) }
    (hC.choose * ‖u‖) fun v ↦
      norm_mulLinfL2H_le_of_ae_le hr (mul_nonneg hC.choose_spec.1 (norm_nonneg u))
        (hC.choose_spec.2 u) v

/-- `mulLinfL2H` as a continuous linear map in its first (`H^r`) argument. -/
def mulLinfL2HLeftCLM {r : ℝ} (hr : Module.finrank ℝ E < 2 * r) (v : H^{0}(E, ℂ)) :
    H^{r}(E, ℂ) →L[ℂ] H^{0}(E, ℂ) :=
  let hC := exists_ae_norm_toLpZeroH_le (E := E) hr
  LinearMap.mkContinuous
    { toFun u := mulLinfL2H hr u v
      map_add' u₁ u₂ := (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext (by
        have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
        filter_upwards [toLp_mulLinfL2H_ae hr (u₁ + u₂) v, toLp_mulLinfL2H_ae hr u₁ v,
          toLp_mulLinfL2H_ae hr u₂ v, Lp.coeFn_add (toLpZeroH hr0 u₁) (toLpZeroH hr0 u₂),
          Lp.coeFn_add (mulLinfL2H hr u₁ v).toLp (mulLinfL2H hr u₂ v).toLp]
          with x h12 h1 h2 ha hb
        simp only [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLp_add]
        rw [toLpZeroH_add] at h12
        rw [h12, hb, Pi.add_apply, h1, h2, ha, Pi.add_apply, add_mul]))
      map_smul' c u := (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext (by
        have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
        filter_upwards [toLp_mulLinfL2H_ae hr (c • u) v, toLp_mulLinfL2H_ae hr u v,
          Lp.coeFn_smul c (toLpZeroH hr0 u), Lp.coeFn_smul c (mulLinfL2H hr u v).toLp]
          with x hc h1 hsa hsb
        simp only [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLp_smul,
          RingHom.id_apply]
        rw [toLpZeroH_smul] at hc
        rw [hc, hsb, Pi.smul_apply, smul_eq_mul, h1, hsa, Pi.smul_apply, smul_eq_mul, mul_assoc])) }
    (hC.choose * ‖v‖) fun u ↦ by
      have h := norm_mulLinfL2H_le_of_ae_le hr (mul_nonneg hC.choose_spec.1 (norm_nonneg u))
        (hC.choose_spec.2 u) v
      calc ‖mulLinfL2H hr u v‖ ≤ hC.choose * ‖u‖ * ‖v‖ := h
        _ = hC.choose * ‖v‖ * ‖u‖ := by ring

/-- On Schwartz functions, `mulLinfL2H` agrees with distributional multiplication `smulLeftCLM`. -/
private theorem toDistr_mulLinfL2H_schwartz {r : ℝ} (hr : Module.finrank ℝ E < 2 * r)
    (φ : 𝓢(E, ℂ)) (v : H^{0}(E, ℂ)) :
    (mulLinfL2H hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) v).toDistr =
      smulLeftCLM ℂ (φ : E → ℂ) v.toDistr := by
  have hr0 : 0 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hφ_ae : (toLpZeroH hr0 (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) : E → ℂ) =ᵐ[volume]
      (φ : E → ℂ) := by
    rw [toLpZeroH, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    exact SchwartzMap.coeFn_toLp φ (by norm_num) volume
  rw [← toLp_toTemperedDistribution_zero, ← toLp_toTemperedDistribution_zero v]
  ext ψ
  rw [Lp.toTemperedDistribution_apply, Lp.smulLeftCLM_toTemperedDistribution_apply
    φ.hasTemperateGrowth]
  refine integral_congr_ae ?_
  filter_upwards [toLp_mulLinfL2H_ae hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) v, hφ_ae]
    with x hx hφ
  rw [hx, hφ]
  simp only [smul_eq_mul]

/-- **Distributional Leibniz rule for `L^∞ · L²` products**:
for `2r > n + 2`, `u ∈ H^r(E, ℂ)`, `v ∈ H^1(E, ℂ)`,
`∂_m (u * v) = (∂_m u) * v + u * (∂_m v)`. -/
theorem lineDeriv_mulLinfL2H {r : ℝ} (hr : Module.finrank ℝ E + 2 < 2 * r) (m : E)
    (u : H^{r}(E, ℂ)) (v : H^{1}(E, ℂ)) :
    ∂_{m} (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * r) u
      (BesselPotentialSpace.inclusion zero_le_one v)).toDistr =
      (mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * (r - 1)) (lineDerivH r m u)
        (BesselPotentialSpace.inclusion zero_le_one v) +
       mulLinfL2H (by linarith : Module.finrank ℝ E < 2 * r) u
        (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
          (lineDerivH 1 m v))).toDistr := by
  have hr0 : Module.finrank ℝ E < 2 * r := by linarith
  have hr1 : Module.finrank ℝ E < 2 * (r - 1) := by linarith
  let v0 : H^{0}(E, ℂ) := BesselPotentialSpace.inclusion zero_le_one v
  let dv0 : H^{0}(E, ℂ) :=
    BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1) (lineDerivH 1 m v)
  let T₁ : H^{r}(E, ℂ) →L[ℂ] H^{-1}(E, ℂ) :=
    (BesselPotentialSpace.inclusion (by norm_num : (-1 : ℝ) ≤ 0 - 1)) ∘L
      lineDerivH 0 m ∘L mulLinfL2HLeftCLM hr0 v0
  let T₂ : H^{r}(E, ℂ) →L[ℂ] H^{-1}(E, ℂ) :=
    (BesselPotentialSpace.inclusion (by norm_num : (-1 : ℝ) ≤ 0)) ∘L
      (mulLinfL2HLeftCLM hr1 v0 ∘L lineDerivH r m + mulLinfL2HLeftCLM hr0 dv0)
  have hT : T₁ = T₂ := by
    refine BesselPotentialSpace.continuousLinearMap_ext (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun φ ↦ ?_
    refine BesselPotentialSpace.ext ?_
    have hdφ : lineDerivH r m (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) =
        SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 (∂_{m} φ) :=
      BesselPotentialSpace.ext
        (by simp [TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq])
    simp only [T₁, T₂, ContinuousLinearMap.comp_apply, add_apply,
      BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH, BesselPotentialSpace.toDistr_add]
    change ∂_{m} (mulLinfL2H hr0 (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) v0).toDistr =
      (mulLinfL2H hr1 (lineDerivH r m (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ)) v0).toDistr +
      (mulLinfL2H hr0 (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) dv0).toDistr
    rw [hdφ, toDistr_mulLinfL2H_schwartz, toDistr_mulLinfL2H_schwartz,
      toDistr_mulLinfL2H_schwartz, lineDerivOp_smulLeftCLM φ.hasTemperateGrowth]
    have hdv0 : dv0.toDistr = ∂_{m} v0.toDistr := by simp [dv0, v0]
    have hf : (fun x ↦ fderiv ℝ (φ : E → ℂ) x m) = ⇑(∂_{m} φ : 𝓢(E, ℂ)) :=
      funext fun x ↦ (SchwartzMap.lineDerivOp_apply_eq_fderiv m φ x).symm
    rw [hdv0, hf]
  have hEq := congrArg (fun f : H^{r}(E, ℂ) →L[ℂ] H^{-1}(E, ℂ) ↦ (f u).toDistr) hT
  simpa only [T₁, T₂, ContinuousLinearMap.comp_apply, add_apply,
    BesselPotentialSpace.toDistr_inclusion, toDistr_lineDerivH, BesselPotentialSpace.toDistr_add,
    mulLinfL2HLeftCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] using hEq

/-- **Leibniz rule in the Sobolev algebra `H^s(E, ℂ)`** for `2s > n + 2`. -/
theorem lineDeriv_mulH {s : ℝ} (hs : Module.finrank ℝ E + 2 < 2 * s) (m : E)
    (u v : H^{s}(E, ℂ)) :
    ∂_{m} (mulH (by linarith : Module.finrank ℝ E < 2 * s) u v).toDistr =
      (mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1))
        (lineDerivH s m u) (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) v) +
       mulH (by linarith : Module.finrank ℝ E < 2 * (s - 1))
        (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) u)
        (lineDerivH s m v)).toDistr := by
  have hs1 : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hs0 : 0 ≤ s := by linarith
  have hs10 : 0 ≤ s - 1 := by linarith
  have hL := lineDeriv_mulLinfL2H hs m u (BesselPotentialSpace.inclusion hs1 v)
  have h1 : mulLinfL2H (by linarith) u
      (BesselPotentialSpace.inclusion zero_le_one (BesselPotentialSpace.inclusion hs1 v)) =
      BesselPotentialSpace.inclusion hs0 (mulH (by linarith) u v) := by
    rw [BesselPotentialSpace.inclusion_inclusion]
    exact mulLinfL2H_inclusion_eq_mulH (by linarith) u v
  have h2 : mulLinfL2H (by linarith) (lineDerivH s m u)
      (BesselPotentialSpace.inclusion zero_le_one (BesselPotentialSpace.inclusion hs1 v)) =
      BesselPotentialSpace.inclusion hs10 (mulH (by linarith) (lineDerivH s m u)
        (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) v)) := by
    rw [← mulLinfL2H_inclusion_eq_mulH (by linarith)]
    simp
  have h3 : mulLinfL2H (by linarith) u
      (BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (lineDerivH 1 m (BesselPotentialSpace.inclusion hs1 v))) =
      BesselPotentialSpace.inclusion hs10 (mulH (by linarith)
        (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) u) (lineDerivH s m v)) := by
    rw [← mulLinfL2H_inclusion_eq_mulH (by linarith)]
    refine (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).injective (Lp.ext ?_)
    have hdv : BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (lineDerivH 1 m (BesselPotentialSpace.inclusion hs1 v)) =
        BesselPotentialSpace.inclusion hs10 (lineDerivH s m v) :=
      BesselPotentialSpace.ext (by simp)
    rw [hdv]
    filter_upwards [toLp_mulLinfL2H_ae (by linarith) u
        (BesselPotentialSpace.inclusion hs10 (lineDerivH s m v)),
      toLp_mulLinfL2H_ae (by linarith)
        (BesselPotentialSpace.inclusion (by linarith : s - 1 ≤ s) u)
        (BesselPotentialSpace.inclusion hs10 (lineDerivH s m v))] with x hx hy
    simp only [BesselPotentialSpace.toLpₗᵢ_apply]
    rw [hx, hy, toLpZeroH_inclusion]
  rw [h1, h2, h3] at hL
  simpa only [BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_add] using hL

/-- Smooth bounded-derivative multiplier on `H^k(E, ℂ)` (`k : ℕ`). -/
def smulSmoothH (k : ℕ) {g : E → ℂ} (_hg : g.HasTemperateGrowth)
    (hbd : ∀ j ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C) :
    H^{(k : ℝ)}(E, ℂ) →L[ℂ] H^{(k : ℝ)}(E, ℂ) :=
  BesselPotentialSpace.smulLeftCLMOfNormIteratedFDerivLe ENNReal.one_lt_two (by norm_num) hbd

@[simp]
theorem toDistr_smulSmoothH (k : ℕ) {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (hbd : ∀ j ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C) (u : H^{(k : ℝ)}(E, ℂ)) :
    (smulSmoothH k hg hbd u).toDistr = smulLeftCLM ℂ g u.toDistr :=
  BesselPotentialSpace.toDistr_smulLeftCLMOfNormIteratedFDerivLe ENNReal.one_lt_two (by norm_num)
    hbd u

/-- Sharp `H^0 = L²` norm bound for multiplication by a bounded smooth function `g`. -/
theorem norm_smulSmoothH_zero_le {g : E → ℂ} (hg : g.HasTemperateGrowth)
    {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) (u : H^{0}(E, ℂ)) :
    ‖smulSmoothH 0 hg (fun j hj ↦ ⟨M, fun x ↦ by
        obtain rfl : j = 0 := Nat.le_zero.1 hj
        simpa using hgM x⟩) (u.copy ((0 : ℕ) : ℝ) (by simp))‖ ≤ M * ‖u‖ := by
  have hg' : MemLp g ⊤ (volume : Measure E) :=
    memLp_top_of_bound hg.1.continuous.aestronglyMeasurable M (ae_of_all _ hgM)
  have hEq : smulSmoothH 0 hg (fun j hj ↦ ⟨M, fun x ↦ by
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      simpa using hgM x⟩) (u.copy ((0 : ℕ) : ℝ) (by simp)) =
      ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (hg'.toLp g • u.toLp)).copy
        ((0 : ℕ) : ℝ) (by simp) := by
    refine BesselPotentialSpace.ext ?_
    rw [toDistr_smulSmoothH, BesselPotentialSpace.toDistr_copy _ (by simp),
      BesselPotentialSpace.toDistr_copy _ (by simp),
      BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply,
      Lp.toTemperedDistribution_smul_eq hg hg', toLp_toTemperedDistribution_zero]
  rw [hEq, ← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_copy _ (by simp)]
  have htoLp : ((BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).symm (hg'.toLp g • u.toLp)).toLp =
      hg'.toLp g • u.toLp := by
    rw [← BesselPotentialSpace.toLpₗᵢ_apply]
    exact (BesselPotentialSpace.toLpₗᵢ E ℂ 0 2).apply_symm_apply _
  rw [htoLp, ← BesselPotentialSpace.norm_toLp_eq u]
  have hle : ‖hg'.toLp g • u.toLp‖ ≤ ‖(M : ℂ) • u.toLp‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hg'.toLp g) u.toLp, hg'.coeFn_toLp,
      Lp.coeFn_smul (M : ℂ) u.toLp] with x h1 h2 h3
    rw [h1, h3, Pi.smul_apply', Pi.smul_apply, smul_eq_mul, smul_eq_mul, h2, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _)
  exact hle.trans_eq (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hM])

/-- On `H^0`, `smulSmoothH` multiplies the `L²` function pointwise a.e. -/
theorem toLp_smulSmoothH_zero_ae {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (hbd : ∀ j ≤ 0, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C) (u : H^{0}(E, ℂ)) :
    (((smulSmoothH 0 hg hbd (u.copy ((0 : ℕ) : ℝ) (by simp))).copy 0 (by simp)).toLp : E → ℂ)
      =ᵐ[volume] fun x ↦ g x * u.toLp x := by
  obtain ⟨C, hC⟩ := hbd 0 le_rfl
  have hg' : MemLp g ⊤ (volume : Measure E) :=
    memLp_top_of_bound hg.1.continuous.aestronglyMeasurable (max C 0)
      (ae_of_all _ fun x ↦ (by simpa using hC x : ‖g x‖ ≤ C).trans (le_max_left _ _))
  have hEq : ((smulSmoothH 0 hg hbd (u.copy ((0 : ℕ) : ℝ) (by simp))).copy 0 (by simp)).toLp =
      hg'.toLp g • u.toLp := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure E)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [toLp_toTemperedDistribution_zero,
      BesselPotentialSpace.toDistr_copy _ (by simp), toDistr_smulSmoothH,
      BesselPotentialSpace.toDistr_copy _ (by simp),
      Lp.toTemperedDistribution_smul_eq hg hg', toLp_toTemperedDistribution_zero]
  rw [hEq]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hg'.toLp g) u.toLp, hg'.coeFn_toLp] with x h1 h2
  rw [h1, Pi.smul_apply', smul_eq_mul, h2]

end ProductsAndMultipliers

end TauCeti
