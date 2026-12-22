module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SpatialMultiplier

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bessel-Potential Commutator Estimates for Smooth Spatial Multipliers

This module establishes the uniform Bessel-potential commutator estimate on `H^r(ℝ^d, ℂ)` for
arbitrary real orders `r ≥ 0`: for every smooth function `a : ℝ^d → ℂ` of temperate growth with
uniformly bounded derivatives through order `⌊r⌋₊ + 3`,
`‖(M_a u).toLp - M_a^{L²} (u.toLp)‖_{L²} ≤ C(d, r) * M * ‖inclusion (r - 1 ≤ r) u‖_{H^{r - 1}}`.

For fractional exponents `0 < γ < 1/2`, we combine the Balakrishnan resolvent representation of
`P^γ` (`P = I - (2π)⁻² Δ`) with the divergence form of `[P, M_a]` and AM–GM on the `t`-integrals
of the resolvent squares `‖Λ¹ R_t w‖²_{L²}` and `t^{2γ} ‖Λ^σ R_t u‖²_{L²}`. For general `r ≥ 0`,
we decompose `r = 2m + 4γ` (`m = ⌊r / 2⌋₊`, `0 ≤ γ < 1/2`), expand `[P^m P^γ P^γ, M_a]` via the
derivation rule, and extend from Schwartz space to `H^r(ℝ^d, ℂ)` by density.

## Main declarations

* `TauCeti.exists_besselCommutator_bound`: uniform `H^r → H^{r - 1}` commutator bound for
  `Λ^r` against `M_a` for all real `r ≥ 0`.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Set
open BesselPotentialSpace (inclusion)
open EuclideanSpace (single)
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  LineDeriv Topology

namespace TauCeti

/-! ### Section 1: Scalar improper integrals for the Balakrishnan resolvent -/

section ScalarIntegrals

private def balakrishnanConst (γ : ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ γ t 1)⁻¹

private lemma balakrishnanConst_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < balakrishnanConst γ := by
  have hle := Real.le_integral_rpowIntegrand₀₁_one ⟨hγ0, hγ1⟩
  have hpos : 0 < -1 / (2 * (γ - 1)) := by
    rw [div_pos_iff]
    exact Or.inr ⟨by norm_num, by linarith⟩
  exact inv_pos.mpr (hpos.trans_le hle)

private lemma rpowIntegrand₀₁_eq_sub_resolvent {γ t lam : ℝ} (hγ1 : γ < 1) (ht : 0 < t) :
    Real.rpowIntegrand₀₁ γ t lam = t ^ (γ - 1) * (1 - t * (t + lam)⁻¹) := by
  rw [Real.rpowIntegrand₀₁_eq_sub hγ1.ne ht, mul_sub, mul_one, ← mul_assoc,
    Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']

private lemma balakrishnan_rpow_eq {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 < lam) :
    balakrishnanConst γ * ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ γ t lam = lam ^ γ := by
  have hc : 0 < ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ γ t 1 := by
    have hle := Real.le_integral_rpowIntegrand₀₁_one ⟨hγ0, hγ1⟩
    have hpos : 0 < -1 / (2 * (γ - 1)) := by
      rw [div_pos_iff]
      exact Or.inr ⟨by norm_num, by linarith⟩
    exact hpos.trans_le hle
  rw [Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const ⟨hγ0, hγ1⟩ hlam.le, balakrishnanConst,
    mul_left_comm, inv_mul_cancel₀ hc.ne', mul_one]

private lemma integrableOn_inv_add_sq {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ ((t + lam) ^ 2)⁻¹) (Ioi 0) := by
  have h := integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := 0) (m := lam)
    (by norm_num) (by linarith)
  refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have hpos : 0 < t + lam := by linarith [mem_Ioi.mp ht]
  dsimp only
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]

private lemma integral_Ioi_inv_add_sq {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), ((t + lam) ^ 2)⁻¹ = lam⁻¹ := by
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(u + lam)⁻¹) (((t + lam) ^ 2)⁻¹) t := fun t ht ↦ by
    have hne : t + lam ≠ 0 := by linarith [mem_Ici.mp ht]
    have h1 : HasDerivAt (fun u : ℝ ↦ u + lam) 1 t := (hasDerivAt_id t).add_const lam
    convert (h1.inv hne).neg using 1
    ring
  have htend : Tendsto (fun u : ℝ ↦ -(u + lam)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ lam tendsto_id)).neg
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_inv_add_sq hlam) htend
  simpa using hval

private def resolventWeightConst (γ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (2 * γ) * ((t + 1) ^ 2)⁻¹

private lemma resolventWeightConst_nonneg {γ : ℝ} : 0 ≤ resolventWeightConst γ :=
  setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    positivity

private lemma integrableOn_rpow_mul_inv_add_sq {γ lam : ℝ} (hγ0 : 0 < γ) (hγh : γ < 1 / 2)
    (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * γ) * ((t + lam) ^ 2)⁻¹) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (2 * γ) * ((t + lam) ^ 2)⁻¹) (Ioi 0) := by
    refine (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul ?_
    exact ((continuousOn_id.add continuousOn_const).pow 2).inv₀ fun t ht ↦ by
      have hpos : 0 < t + lam := by linarith [mem_Ioi.mp ht]
      exact pow_ne_zero 2 hpos.ne'
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (g := fun _ : ℝ ↦ (lam ^ 2)⁻¹)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow : t ^ (2 * γ) ≤ 1 := Real.rpow_le_one ht0.le ht.2 (by linarith)
    have hinv : ((t + lam) ^ 2)⁻¹ ≤ (lam ^ 2)⁻¹ := by
      gcongr
      linarith
    calc t ^ (2 * γ) * ((t + lam) ^ 2)⁻¹ ≤ 1 * (lam ^ 2)⁻¹ :=
          mul_le_mul hpow hinv (by positivity) zero_le_one
      _ = (lam ^ 2)⁻¹ := one_mul _
  · refine Integrable.mono' (g := fun t : ℝ ↦ t ^ (2 * γ - 2))
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv : ((t + lam) ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := by
      gcongr
      linarith
    calc t ^ (2 * γ) * ((t + lam) ^ 2)⁻¹ ≤ t ^ (2 * γ) * (t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = t ^ (2 * γ - 2) := by
          rw [Real.rpow_sub ht0, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            div_eq_mul_inv]

private lemma integral_Ioi_rpow_mul_inv_add_sq {γ lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), t ^ (2 * γ) * ((t + lam) ^ 2)⁻¹ =
      lam ^ (2 * γ - 1) * resolventWeightConst γ := by
  have hcomp := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (2 * γ) * ((u + lam) ^ 2)⁻¹) 0 hlam
  rw [mul_zero, smul_eq_mul] at hcomp
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      (lam * t) ^ (2 * γ) * ((lam * t + lam) ^ 2)⁻¹ =
        lam ^ (2 * γ - 2) * (t ^ (2 * γ) * ((t + 1) ^ 2)⁻¹) := fun t ht ↦ by
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    rw [Real.mul_rpow hlam.le ht0, show lam * t + lam = lam * (t + 1) by ring, mul_pow,
      mul_inv, Real.rpow_sub hlam, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_eq_mul_inv]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul] at hcomp
  have hmul := congrArg (fun x ↦ lam * x) hcomp
  rw [← mul_assoc lam lam⁻¹, mul_inv_cancel₀ hlam.ne', one_mul] at hmul
  rw [← hmul, ← mul_assoc, resolventWeightConst]
  congr 1
  rw [show 2 * γ - 1 = 1 + (2 * γ - 2) by ring, Real.rpow_add hlam, Real.rpow_one]

end ScalarIntegrals

/-! ### Section 2: Schwartz Bessel/resolvent operators and Balakrishnan identity -/

section SchwartzOperators

variable {d : ℕ}

private def besselSym (r : ℝ) (ξ : CoordinateSpace d) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)

private lemma hasTemperateGrowth_besselSym (r : ℝ) :
    (besselSym (d := d) r).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow (CoordinateSpace d) (r / 2))

private def besselOp (r : ℝ) : 𝓢(CoordinateSpace d, ℂ) →L[ℂ] 𝓢(CoordinateSpace d, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (besselSym r)

private lemma toLp_zero_eq : (0 : 𝓢(CoordinateSpace d, ℂ)).toLp 2 volume = 0 :=
  map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 volume)

private lemma toLp_add_eq (f g : 𝓢(CoordinateSpace d, ℂ)) :
    (f + g).toLp 2 volume = f.toLp 2 volume + g.toLp 2 volume :=
  map_add (SchwartzMap.toLpCLM ℂ ℂ 2 volume) f g

private lemma toLp_sub_eq (f g : 𝓢(CoordinateSpace d, ℂ)) :
    (f - g).toLp 2 volume = f.toLp 2 volume - g.toLp 2 volume :=
  map_sub (SchwartzMap.toLpCLM ℂ ℂ 2 volume) f g

private lemma toLp_smul_eq (c : ℂ) (f : 𝓢(CoordinateSpace d, ℂ)) :
    (c • f).toLp 2 volume = c • f.toLp 2 volume :=
  map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 volume) c f

private lemma toLp_rsmul_eq (c : ℝ) (f : 𝓢(CoordinateSpace d, ℂ)) :
    (c • f).toLp 2 volume = c • f.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul_of_tower c f

private lemma fourier_sub_eq (f g : 𝓢(CoordinateSpace d, ℂ)) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g :=
  map_sub (SchwartzMap.fourierTransformCLM ℂ) f g

private lemma eq_of_fourier_eq {f g : 𝓢(CoordinateSpace d, ℂ)}
    (h : ∀ ξ, 𝓕 f ξ = 𝓕 g ξ) : f = g := by
  rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(CoordinateSpace d, ℂ)) f,
    ← FourierPair.fourierInv_fourier_eq (F := 𝓢(CoordinateSpace d, ℂ)) g]
  congr 1
  exact SchwartzMap.ext h

private lemma fourier_besselOp_apply (r : ℝ) (u : 𝓢(CoordinateSpace d, ℂ))
    (ξ : CoordinateSpace d) :
    𝓕 (besselOp r u) ξ = besselSym r ξ * 𝓕 u ξ := by
  rw [besselOp, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_besselSym r), smul_eq_mul]

private lemma besselOp_besselOp (r₁ r₂ : ℝ) (u : 𝓢(CoordinateSpace d, ℂ)) :
    besselOp r₁ (besselOp r₂ u) = besselOp (r₁ + r₂) u := by
  refine eq_of_fourier_eq fun ξ ↦ ?_
  rw [fourier_besselOp_apply, fourier_besselOp_apply, fourier_besselOp_apply, ← mul_assoc]
  congr 1
  simp only [besselSym, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
  congr 2
  ring

private lemma besselOp_zero (u : 𝓢(CoordinateSpace d, ℂ)) : besselOp 0 u = u := by
  refine eq_of_fourier_eq fun ξ ↦ ?_
  rw [fourier_besselOp_apply]
  simp [besselSym]

private lemma norm_toLp_besselOp_eq (r : ℝ) (u : 𝓢(CoordinateSpace d, ℂ)) :
    ‖(besselOp r u).toLp 2‖ = ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM]
  rfl

private lemma besselOp_two_eq (u : 𝓢(CoordinateSpace d, ℂ)) :
    besselOp 2 u =
      u - (((2 * π) ^ 2)⁻¹ : ℝ) •
        ∑ j : Fin d, ∂_{single j (1 : ℝ)} (∂_{single j (1 : ℝ)} u) := by
  refine eq_of_fourier_eq fun ξ ↦ ?_
  rw [fourier_besselOp_apply, fourier_sub_eq, FourierTransform.fourier_smul,
    FourierTransform.fourier_sum]
  simp only [sub_apply, smul_apply, sum_apply,
    SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]
  have hsum :
      ∑ j : Fin d, (2 * π * Complex.I * (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ)) *
          ((2 * π * Complex.I * (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ)) * 𝓕 u ξ) =
        (-((2 * π) ^ 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 u ξ := by
    have hsq : ∑ j : Fin d, (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ) ^ 2 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hr : ∑ j : Fin d, ⟪ξ, single j (1 : ℝ)⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial, Real.norm_eq_abs, sq_abs]
      rw [← hr, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_pow]
    calc ∑ j : Fin d, (2 * π * Complex.I * (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ)) *
            ((2 * π * Complex.I * (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ)) * 𝓕 u ξ)
        = ∑ j : Fin d, (-((2 * π) ^ 2 : ℂ) * (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ) ^ 2) * 𝓕 u ξ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hI : Complex.I ^ 2 = -1 := Complex.I_sq
            ring_nf
            rw [hI]
            ring
      _ = (-((2 * π) ^ 2 : ℂ) * ∑ j : Fin d, (⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ) ^ 2) * 𝓕 u ξ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (-((2 * π) ^ 2 : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 u ξ := by rw [hsq]
  rw [hsum, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hpi' : (2 * (π : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
  simp only [besselSym, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Complex.ofReal_add,
    Complex.ofReal_one]
  field_simp [hpi']
  ring

private def resSym (t : ℝ) (ξ : CoordinateSpace d) : ℂ :=
  (((1 * ‖ξ‖ ^ 2 + (t + 1))⁻¹ : ℝ) : ℂ)

private lemma hasTemperateGrowth_resSym {t : ℝ} (ht : 0 ≤ t) :
    (resSym (d := d) t).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    (TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add zero_le_one (by linarith))

private def resOp (t : ℝ) : 𝓢(CoordinateSpace d, ℂ) →L[ℂ] 𝓢(CoordinateSpace d, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (resSym t)

private lemma fourier_resOp_apply {t : ℝ} (ht : 0 ≤ t) (u : 𝓢(CoordinateSpace d, ℂ))
    (ξ : CoordinateSpace d) :
    𝓕 (resOp t u) ξ = (((t + (1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * 𝓕 u ξ := by
  rw [resOp, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_resSym ht), smul_eq_mul]
  congr 2
  simp only [resSym]
  congr 2
  ring

private def qOp (t : ℝ) : 𝓢(CoordinateSpace d, ℂ) →L[ℂ] 𝓢(CoordinateSpace d, ℂ) :=
  ContinuousLinearMap.id ℂ _ - t • resOp t

private lemma fourier_qOp_apply {t : ℝ} (ht : 0 ≤ t) (u : 𝓢(CoordinateSpace d, ℂ))
    (ξ : CoordinateSpace d) :
    𝓕 (qOp t u) ξ = (((1 - t * (t + (1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ)) * 𝓕 u ξ := by
  change 𝓕 (u - t • resOp t u) ξ = _
  rw [fourier_sub_eq, FourierTransform.fourier_smul, sub_apply,
    smul_apply, fourier_resOp_apply ht, Complex.real_smul]
  push_cast
  ring

private lemma resOp_left_inv {t : ℝ} (ht : 0 ≤ t) (u : 𝓢(CoordinateSpace d, ℂ)) :
    resOp t (t • u + besselOp 2 u) = u := by
  refine eq_of_fourier_eq fun ξ ↦ ?_
  rw [fourier_resOp_apply ht, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    add_apply, smul_apply, fourier_besselOp_apply, Complex.real_smul]
  have hpos : (0 : ℝ) < t + (1 + ‖ξ‖ ^ 2) := by positivity
  simp only [besselSym, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  calc (((t + (1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * ((t : ℂ) * 𝓕 u ξ + ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 u ξ)
      = (((t + (1 + ‖ξ‖ ^ 2))⁻¹ * (t + (1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ) * 𝓕 u ξ := by
          push_cast; ring
    _ = 𝓕 u ξ := by rw [inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

private lemma resOp_right_inv {t : ℝ} (ht : 0 ≤ t) (u : 𝓢(CoordinateSpace d, ℂ)) :
    t • resOp t u + besselOp 2 (resOp t u) = u := by
  refine eq_of_fourier_eq fun ξ ↦ ?_
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply,
    smul_apply, fourier_besselOp_apply, fourier_resOp_apply ht, Complex.real_smul]
  have hpos : (0 : ℝ) < t + (1 + ‖ξ‖ ^ 2) := by positivity
  simp only [besselSym, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  calc (t : ℂ) * ((((t + (1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * 𝓕 u ξ) +
          ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * ((((t + (1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * 𝓕 u ξ)
      = (((t + (1 + ‖ξ‖ ^ 2)) * (t + (1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ) * 𝓕 u ξ := by
          push_cast; ring
    _ = 𝓕 u ξ := by rw [mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

private def commP (a : CoordinateSpace d → ℂ) (u : 𝓢(CoordinateSpace d, ℂ)) :
    𝓢(CoordinateSpace d, ℂ) :=
  besselOp 2 (SchwartzMap.smulLeftCLM ℂ a u) - SchwartzMap.smulLeftCLM ℂ a (besselOp 2 u)

private lemma resOp_comm_smulLeft {t : ℝ} (ht : 0 ≤ t) (a : CoordinateSpace d → ℂ)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    resOp t (SchwartzMap.smulLeftCLM ℂ a u) - SchwartzMap.smulLeftCLM ℂ a (resOp t u) =
      -resOp t (commP a (resOp t u)) := by
  set v : 𝓢(CoordinateSpace d, ℂ) := SchwartzMap.smulLeftCLM ℂ a (resOp t u)
  have h1 : SchwartzMap.smulLeftCLM ℂ a u =
      t • v + besselOp 2 v - commP a (resOp t u) := by
    have hinv := congrArg (SchwartzMap.smulLeftCLM ℂ a) (resOp_right_inv ht u)
    rw [map_add, ContinuousLinearMap.map_smul_of_tower] at hinv
    dsimp only [commP, v]
    abel_nf at hinv ⊢
    rw [← hinv]
  calc resOp t (SchwartzMap.smulLeftCLM ℂ a u) - v
      = resOp t (t • v + besselOp 2 v - commP a (resOp t u)) - v := by rw [h1]
    _ = (resOp t (t • v + besselOp 2 v) - resOp t (commP a (resOp t u))) - v := by rw [map_sub]
    _ = (v - resOp t (commP a (resOp t u))) - v := by rw [resOp_left_inv ht v]
    _ = -resOp t (commP a (resOp t u)) := by abel

private lemma qOp_comm_smulLeft {t : ℝ} (ht : 0 ≤ t) (a : CoordinateSpace d → ℂ)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    qOp t (SchwartzMap.smulLeftCLM ℂ a u) - SchwartzMap.smulLeftCLM ℂ a (qOp t u) =
      t • resOp t (commP a (resOp t u)) := by
  change (SchwartzMap.smulLeftCLM ℂ a u - t • resOp t (SchwartzMap.smulLeftCLM ℂ a u)) -
      SchwartzMap.smulLeftCLM ℂ a (u - t • resOp t u) = _
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower]
  have hsub : (SchwartzMap.smulLeftCLM ℂ a u - t • resOp t (SchwartzMap.smulLeftCLM ℂ a u)) -
      (SchwartzMap.smulLeftCLM ℂ a u - t • SchwartzMap.smulLeftCLM ℂ a (resOp t u)) =
      -(t • (resOp t (SchwartzMap.smulLeftCLM ℂ a u) -
        SchwartzMap.smulLeftCLM ℂ a (resOp t u))) := by
    rw [smul_sub]
    abel
  rw [hsub, resOp_comm_smulLeft ht a u, smul_neg, neg_neg]

private lemma lineDerivOp_sq_comm_smulLeft {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    (v : CoordinateSpace d) (u : 𝓢(CoordinateSpace d, ℂ)) :
    ∂_{v} (∂_{v} (SchwartzMap.smulLeftCLM ℂ a u)) - SchwartzMap.smulLeftCLM ℂ a (∂_{v} (∂_{v} u)) =
      (2 : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ a x v) (∂_{v} u) +
        SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y v) x v) u := by
  have ha1 : (fun x ↦ fderiv ℝ a x v).HasTemperateGrowth := ha.fderiv_apply v
  rw [SchwartzMap.lineDerivOp_smulLeftCLM u ha v, LineDeriv.lineDerivOp_add,
    SchwartzMap.lineDerivOp_smulLeftCLM u ha1 v,
    SchwartzMap.lineDerivOp_smulLeftCLM (∂_{v} u) ha v]
  rw [two_smul]
  abel

private lemma commP_eq_std {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    commP a u =
      -(((2 * π) ^ 2)⁻¹ : ℝ) •
        ∑ j : Fin d,
          ((2 : ℂ) • SchwartzMap.smulLeftCLM ℂ
              (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (∂_{single j (1 : ℝ)} u) +
            SchwartzMap.smulLeftCLM ℂ
              (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
              u) := by
  rw [commP, besselOp_two_eq, besselOp_two_eq, map_sub, ContinuousLinearMap.map_smul_of_tower,
    map_sum]
  have h1 : (SchwartzMap.smulLeftCLM ℂ a u -
        (((2 * π) ^ 2)⁻¹ : ℝ) •
          ∑ j : Fin d,
            ∂_{single j (1 : ℝ)} (∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ a u))) -
      (SchwartzMap.smulLeftCLM ℂ a u -
        (((2 * π) ^ 2)⁻¹ : ℝ) •
          ∑ j : Fin d,
            SchwartzMap.smulLeftCLM ℂ a (∂_{single j (1 : ℝ)} (∂_{single j (1 : ℝ)} u))) =
      -(((2 * π) ^ 2)⁻¹ : ℝ) •
        ∑ j : Fin d,
          (∂_{single j (1 : ℝ)} (∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ a u)) -
            SchwartzMap.smulLeftCLM ℂ a (∂_{single j (1 : ℝ)} (∂_{single j (1 : ℝ)} u))) := by
    rw [sub_sub_sub_cancel_left, ← smul_sub, ← neg_sub, smul_neg, ← neg_smul,
      Finset.sum_sub_distrib]
  rw [h1]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ lineDerivOp_sq_comm_smulLeft ha (single j (1 : ℝ)) u

private lemma commP_eq_div {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    commP a u =
      -(((2 * π) ^ 2)⁻¹ : ℝ) •
        ∑ j : Fin d,
          ((2 : ℂ) • ∂_{single j (1 : ℝ)}
              (SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) u) -
            SchwartzMap.smulLeftCLM ℂ
              (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
              u) := by
  rw [commP_eq_std ha u]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha1 : (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))).HasTemperateGrowth :=
    ha.fderiv_apply (single j (1 : ℝ))
  rw [SchwartzMap.lineDerivOp_smulLeftCLM u ha1 (single j (1 : ℝ)), smul_add, two_smul, two_smul]
  abel

private lemma inner_toLp_eq_integral_fourier (f g : 𝓢(CoordinateSpace d, ℂ)) :
    ⟪f.toLp 2, g.toLp 2⟫_ℂ = ∫ ξ : CoordinateSpace d, star (𝓕 f ξ) * 𝓕 g ξ := by
  have hiso : ⟪(Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) (f.toLp 2),
      (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) (g.toLp 2)⟫_ℂ =
      ⟪f.toLp 2, g.toLp 2⟫_ℂ :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).inner_map_map (f.toLp 2) (g.toLp 2)
  have hf : (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) (f.toLp 2) = (𝓕 f).toLp 2 :=
    SchwartzMap.toLp_fourier_eq f
  have hg : (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ) (g.toLp 2) = (𝓕 g).toLp 2 :=
    SchwartzMap.toLp_fourier_eq g
  rw [← hiso, hf, hg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 f).coeFn_toLp (p := 2) (by norm_num) volume,
    (𝓕 g).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hf' hg'
  rw [hf', hg', RCLike.inner_apply, mul_comm, starRingEnd_apply]

private lemma inner_rsmul_right (r : ℝ)
    (x y : Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    ⟪x, r • y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ := by
  rw [← algebraMap_smul ℂ r y, inner_smul_right]
  rfl

private lemma norm_toLp_sq_eq_integral_fourier (f : 𝓢(CoordinateSpace d, ℂ)) :
    ‖f.toLp 2‖ ^ 2 = ∫ ξ : CoordinateSpace d, ‖𝓕 f ξ‖ ^ 2 := by
  have h := inner_toLp_eq_integral_fourier f f
  have hre : (⟪f.toLp 2 volume, f.toLp 2 volume⟫_ℂ).re = ‖f.toLp 2 volume‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖f.toLp 2 volume‖ : ℝ) : ℂ) ^ 2).re = ‖f.toLp 2 volume‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hint_norm : Integrable (fun ξ : CoordinateSpace d ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    (((𝓕 f).memLp 2 (by norm_num) volume).norm.integrable_mul
      ((𝓕 f).memLp 2 (by norm_num) volume).norm).congr
      (.of_forall fun ξ ↦ (sq _).symm)
  have hint : (∫ ξ : CoordinateSpace d, star (𝓕 f ξ) * 𝓕 f ξ) =
      ((∫ ξ : CoordinateSpace d, ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_norm]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Complex.ofRealCLM_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [h, hint, Complex.ofReal_re] at hre
  exact hre.symm

private lemma prod_restrict_Ioi_eq :
    (volume : Measure (CoordinateSpace d)).prod (volume.restrict (Ioi (0 : ℝ))) =
      ((volume : Measure (CoordinateSpace d)).prod volume).restrict (univ ×ˢ Ioi 0) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure (CoordinateSpace d))),
    Measure.prod_restrict, Measure.restrict_univ]

private lemma aestronglyMeasurable_uncurry_Ioi {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] {K : CoordinateSpace d → ℝ → F}
    (hK : ContinuousOn (Function.uncurry K) (univ ×ˢ Ioi (0 : ℝ))) :
    AEStronglyMeasurable (Function.uncurry K)
      ((volume : Measure (CoordinateSpace d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [prod_restrict_Ioi_eq]
  exact hK.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)

private lemma inner_besselOp_two_mul_gamma_eq_integral {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (v₁ v₂ : 𝓢(CoordinateSpace d, ℂ)) :
    IntegrableOn
        (fun t : ℝ ↦ ((t ^ (γ - 1) : ℝ) : ℂ) * ⟪v₁.toLp 2, (qOp t v₂).toLp 2⟫_ℂ) (Ioi 0) ∧
      ⟪v₁.toLp 2, (besselOp (2 * γ) v₂).toLp 2⟫_ℂ =
        (balakrishnanConst γ : ℂ) *
          ∫ t in Ioi (0 : ℝ), ((t ^ (γ - 1) : ℝ) : ℂ) * ⟪v₁.toLp 2, (qOp t v₂).toLp 2⟫_ℂ := by
  let K : CoordinateSpace d → ℝ → ℂ := fun ξ t ↦
    ((Real.rpowIntegrand₀₁ γ t (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) * (star (𝓕 v₁ ξ) * 𝓕 v₂ ξ)
  have hK_cont : ContinuousOn (Function.uncurry K) (univ ×ˢ Ioi (0 : ℝ)) := by
    refine ContinuousOn.mul ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      have h1 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦ p.2 ^ γ) (univ ×ˢ Ioi 0) :=
        ContinuousOn.rpow_const continuousOn_snd fun p hp ↦ Or.inl (mem_Ioi.mp hp.2).ne'
      have h2 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦
          p.2⁻¹ - (p.2 + (1 + ‖p.1‖ ^ 2))⁻¹) (univ ×ˢ Ioi 0) :=
        (continuousOn_snd.inv₀ fun p (hp : p ∈ univ ×ˢ Ioi (0 : ℝ)) ↦ (mem_Ioi.mp hp.2).ne').sub
          ((continuousOn_snd.add (continuousOn_const.add
            (continuousOn_fst.norm.pow 2))).inv₀ fun p (hp : p ∈ univ ×ˢ Ioi (0 : ℝ)) ↦ by
              have hp2 : 0 < p.2 := mem_Ioi.mp hp.2
              have hsum : 0 < p.2 + (1 + ‖p.1‖ ^ 2) := by positivity
              exact hsum.ne')
      exact h1.mul h2
    · exact ((continuous_star.comp (𝓕 v₁).continuous).comp continuous_fst |>.mul
        ((𝓕 v₂).continuous.comp continuous_fst)).continuousOn
  have hK_aestr := aestronglyMeasurable_uncurry_Ioi hK_cont
  have hK_int_t : ∀ ξ : CoordinateSpace d, Integrable (K ξ) (volume.restrict (Ioi (0 : ℝ))) :=
    fun ξ ↦ ((Complex.ofRealCLM.integrable_comp
      (Real.integrableOn_rpowIntegrand₀₁_Ioi ⟨hγ0, hγ1⟩ (by positivity))).mul_const _)
  have hK_norm_int :
      Integrable (fun ξ : CoordinateSpace d ↦ ∫ t in Ioi (0 : ℝ), ‖K ξ t‖) volume := by
    have hnorm_eq : (fun ξ : CoordinateSpace d ↦ ∫ t in Ioi (0 : ℝ), ‖K ξ t‖) =
        fun ξ ↦ (balakrishnanConst γ)⁻¹ *
          (‖𝓕 (besselOp (2 * γ) v₁) ξ‖ * ‖𝓕 v₂ ξ‖) := by
      ext ξ
      have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖K ξ t‖ =
          Real.rpowIntegrand₀₁ γ t (1 + ‖ξ‖ ^ 2) * (‖𝓕 v₁ ξ‖ * ‖𝓕 v₂ ξ‖) := fun t ht ↦ by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpowIntegrand₀₁_nonneg hγ0 (mem_Ioi.mp ht).le (by positivity)),
          norm_mul, norm_star]
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_mul_const]
      have hbal := balakrishnan_rpow_eq hγ0 hγ1 (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)
      have hcpos := balakrishnanConst_pos hγ0 hγ1
      have hint_val : ∫ t in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ γ t (1 + ‖ξ‖ ^ 2) =
          (balakrishnanConst γ)⁻¹ * (1 + ‖ξ‖ ^ 2) ^ γ := by
        rw [← hbal, ← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
      rw [hint_val, fourier_besselOp_apply, norm_mul, besselSym,
        show 2 * γ / 2 = γ by ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      ring
    rw [hnorm_eq]
    exact (((𝓕 (besselOp (2 * γ) v₁)).memLp 2 (by norm_num) volume).norm.integrable_mul
      ((𝓕 v₂).memLp 2 (by norm_num) volume).norm).const_mul _
  have hK_prod : Integrable (Function.uncurry K)
      ((volume : Measure (CoordinateSpace d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrable_prod_iff hK_aestr).mpr ⟨.of_forall hK_int_t, hK_norm_int⟩
  have hslice_t : ∀ t ∈ Ioi (0 : ℝ),
      (∫ ξ : CoordinateSpace d, K ξ t) =
        ((t ^ (γ - 1) : ℝ) : ℂ) * ⟪v₁.toLp 2, (qOp t v₂).toLp 2⟫_ℂ := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [inner_toLp_eq_integral_fourier, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [K]
    rw [fourier_qOp_apply ht0.le, rpowIntegrand₀₁_eq_sub_resolvent hγ1 ht0, Complex.ofReal_mul]
    ring
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ ((t ^ (γ - 1) : ℝ) : ℂ) * ⟪v₁.toLp 2, (qOp t v₂).toLp 2⟫_ℂ) (Ioi 0) :=
    IntegrableOn.congr_fun hK_prod.integral_prod_right hslice_t measurableSet_Ioi
  refine ⟨hint_rhs, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hslice_t,
    ← MeasureTheory.integral_integral_swap hK_prod, inner_toLp_eq_integral_fourier,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [K]
  have hbal := balakrishnan_rpow_eq hγ0 hγ1 (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)
  have hofR : (∫ a in Ioi (0 : ℝ), ((Real.rpowIntegrand₀₁ γ a (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ)) =
      ((∫ a in Ioi (0 : ℝ), Real.rpowIntegrand₀₁ γ a (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm
      (Real.integrableOn_rpowIntegrand₀₁_Ioi ⟨hγ0, hγ1⟩ (by positivity))
  rw [integral_mul_const, hofR, ← mul_assoc, ← Complex.ofReal_mul, hbal,
    fourier_besselOp_apply]
  simp only [besselSym, show 2 * γ / 2 = γ by ring]
  ring

private lemma inner_besselOp_comm_frac_eq_integral {σ γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    (w u : 𝓢(CoordinateSpace d, ℂ)) :
    IntegrableOn
        (fun t : ℝ ↦ ((t ^ γ : ℝ) : ℂ) *
          ⟪w.toLp 2, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2⟫_ℂ) (Ioi 0) ∧
      ⟪w.toLp 2, (besselOp σ (besselOp (2 * γ) (SchwartzMap.smulLeftCLM ℂ a u) -
          SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * γ) u))).toLp 2⟫_ℂ =
        (balakrishnanConst γ : ℂ) *
          ∫ t in Ioi (0 : ℝ), ((t ^ γ : ℝ) : ℂ) *
            ⟪w.toLp 2, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2⟫_ℂ := by
  have hstar_a : (fun x : CoordinateSpace d ↦ star (a x)).HasTemperateGrowth :=
    Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp ha
  have hself : ∀ (f g : 𝓢(CoordinateSpace d, ℂ)),
      ⟪f.toLp 2, (besselOp σ g).toLp 2⟫_ℂ = ⟪(besselOp σ f).toLp 2, g.toLp 2⟫_ℂ := fun f g ↦ by
    rw [inner_toLp_eq_integral_fourier, inner_toLp_eq_integral_fourier]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [fourier_besselOp_apply, fourier_besselOp_apply, star_mul', besselSym, Complex.star_def,
      Complex.conj_ofReal]
    ring
  have hadj_a : ∀ (f g : 𝓢(CoordinateSpace d, ℂ)),
      ⟪f.toLp 2, (SchwartzMap.smulLeftCLM ℂ a g).toLp 2⟫_ℂ =
        ⟪(SchwartzMap.smulLeftCLM ℂ (fun x ↦ star (a x)) f).toLp 2, g.toLp 2⟫_ℂ := fun f g ↦ by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [f.coeFn_toLp (p := 2) (by norm_num) volume,
      (SchwartzMap.smulLeftCLM ℂ a g).coeFn_toLp (p := 2) (by norm_num) volume,
      (SchwartzMap.smulLeftCLM ℂ (fun x ↦ star (a x)) f).coeFn_toLp (p := 2) (by norm_num) volume,
      g.coeFn_toLp (p := 2) (by norm_num) volume] with x hf hag hsf hg
    rw [hf, hag, hsf, hg, SchwartzMap.smulLeftCLM_apply_apply ha,
      SchwartzMap.smulLeftCLM_apply_apply hstar_a, RCLike.inner_apply, RCLike.inner_apply]
    simp only [smul_eq_mul, map_mul, starRingEnd_apply, star_star]
    ring
  obtain ⟨hint1, heq1⟩ := inner_besselOp_two_mul_gamma_eq_integral hγ0 hγ1
    (besselOp σ w) (SchwartzMap.smulLeftCLM ℂ a u)
  obtain ⟨hint2, heq2⟩ := inner_besselOp_two_mul_gamma_eq_integral hγ0 hγ1
    (SchwartzMap.smulLeftCLM ℂ (fun x ↦ star (a x)) (besselOp σ w)) u
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      ((t ^ (γ - 1) : ℝ) : ℂ) *
          ⟪(besselOp σ w).toLp 2, (qOp t (SchwartzMap.smulLeftCLM ℂ a u)).toLp 2⟫_ℂ -
        ((t ^ (γ - 1) : ℝ) : ℂ) *
          ⟪(SchwartzMap.smulLeftCLM ℂ (fun x ↦ star (a x)) (besselOp σ w)).toLp 2,
            (qOp t u).toLp 2⟫_ℂ =
      ((t ^ γ : ℝ) : ℂ) *
        ⟪w.toLp 2, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2⟫_ℂ := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [← hadj_a, ← mul_sub, ← inner_sub_right, ← toLp_sub_eq,
      qOp_comm_smulLeft ht0.le a u, ← hself w, ContinuousLinearMap.map_smul_of_tower,
      toLp_rsmul_eq, inner_rsmul_right, ← mul_assoc, ← Complex.ofReal_mul,
      Real.rpow_sub_one ht0.ne', div_mul_cancel₀ _ ht0.ne']
  refine ⟨(hint1.sub hint2).congr_fun hpoint measurableSet_Ioi, ?_⟩
  rw [map_sub, toLp_sub_eq, inner_sub_right, hself w, hself w, hadj_a, heq1, heq2,
    ← mul_sub, ← integral_sub hint1 hint2]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi hpoint

private lemma integral_norm_besselOp_one_resOp_sq (w : 𝓢(CoordinateSpace d, ℂ)) :
    IntegrableOn (fun t : ℝ ↦ ‖(besselOp 1 (resOp t w)).toLp 2‖ ^ 2) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ‖(besselOp 1 (resOp t w)).toLp 2‖ ^ 2 = ‖w.toLp 2‖ ^ 2 := by
  let K : CoordinateSpace d → ℝ → ℝ := fun ξ t ↦
    (1 + ‖ξ‖ ^ 2) * ((t + (1 + ‖ξ‖ ^ 2)) ^ 2)⁻¹ * ‖𝓕 w ξ‖ ^ 2
  have hK_cont : ContinuousOn (Function.uncurry K) (univ ×ˢ Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦ 1 + ‖p.1‖ ^ 2) (univ ×ˢ Ioi 0) :=
      continuousOn_const.add (continuousOn_fst.norm.pow 2)
    have h2 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦
        ((p.2 + (1 + ‖p.1‖ ^ 2)) ^ 2)⁻¹) (univ ×ˢ Ioi 0) :=
      ((continuousOn_snd.add h1).pow 2).inv₀ fun p hp ↦ by
        have hp2 : 0 < p.2 := mem_Ioi.mp hp.2
        have hsum : 0 < p.2 + (1 + ‖p.1‖ ^ 2) := by positivity
        exact pow_ne_zero 2 hsum.ne'
    have h3 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦ ‖𝓕 w p.1‖ ^ 2) (univ ×ˢ Ioi 0) :=
      ((𝓕 w).continuous.comp continuous_fst).norm.pow 2 |>.continuousOn
    exact (h1.mul h2).mul h3
  have hK_aestr := aestronglyMeasurable_uncurry_Ioi hK_cont
  have hK_int_t : ∀ ξ : CoordinateSpace d, Integrable (K ξ) (volume.restrict (Ioi (0 : ℝ))) :=
    fun ξ ↦ by
      have h : K ξ = fun t ↦ ((t + (1 + ‖ξ‖ ^ 2)) ^ 2)⁻¹ * ((1 + ‖ξ‖ ^ 2) * ‖𝓕 w ξ‖ ^ 2) := by
        ext t; dsimp only [K]; ring
      rw [h]
      exact (integrableOn_inv_add_sq (by positivity)).mul_const _
  have hK_norm_int :
      Integrable (fun ξ : CoordinateSpace d ↦ ∫ t in Ioi (0 : ℝ), ‖K ξ t‖) volume := by
    have heq : (fun ξ : CoordinateSpace d ↦ ∫ t in Ioi (0 : ℝ), ‖K ξ t‖) =
        fun ξ ↦ ‖𝓕 w ξ‖ ^ 2 := by
      ext ξ
      have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖K ξ t‖ =
          ((t + (1 + ‖ξ‖ ^ 2)) ^ 2)⁻¹ * ((1 + ‖ξ‖ ^ 2) * ‖𝓕 w ξ‖ ^ 2) := fun t ht ↦ by
        rw [Real.norm_of_nonneg (by dsimp only [K]; positivity)]
        dsimp only [K]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_mul_const,
        integral_Ioi_inv_add_sq (by positivity), ← mul_assoc,
        inv_mul_cancel₀ (by positivity : (1 + ‖ξ‖ ^ 2) ≠ 0), one_mul]
    rw [heq]
    exact ((𝓕 w).memLp 2 (by norm_num) volume).integrable_norm_pow two_ne_zero
  have hK_prod : Integrable (Function.uncurry K)
      ((volume : Measure (CoordinateSpace d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrable_prod_iff hK_aestr).mpr ⟨.of_forall hK_int_t, hK_norm_int⟩
  have hslice_t : ∀ t ∈ Ioi (0 : ℝ),
      (∫ ξ : CoordinateSpace d, K ξ t) = ‖(besselOp 1 (resOp t w)).toLp 2‖ ^ 2 := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [norm_toLp_sq_eq_integral_fourier]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [K]
    rw [fourier_besselOp_apply, fourier_resOp_apply ht0.le, norm_mul, norm_mul, mul_pow, mul_pow]
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have h1 : ‖besselSym 1 ξ‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
      rw [besselSym, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _) 2, ← Real.rpow_mul hpos.le]
      norm_num
    have h2 : ‖(((t + (1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((t + (1 + ‖ξ‖ ^ 2)) ^ 2)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow]
    rw [h1, h2]
    ring
  refine ⟨IntegrableOn.congr_fun hK_prod.integral_prod_right hslice_t measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hslice_t,
    ← MeasureTheory.integral_integral_swap hK_prod, norm_toLp_sq_eq_integral_fourier]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hpt : ∀ t ∈ Ioi (0 : ℝ), K ξ t =
      ((t + (1 + ‖ξ‖ ^ 2)) ^ 2)⁻¹ * ((1 + ‖ξ‖ ^ 2) * ‖𝓕 w ξ‖ ^ 2) := fun t _ ↦ by
    dsimp only [K]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_mul_const,
    integral_Ioi_inv_add_sq (by positivity), ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (1 + ‖ξ‖ ^ 2) ≠ 0), one_mul]

private lemma integral_rpow_norm_besselOp_resOp_sq {σ γ : ℝ} (hγ0 : 0 < γ) (hγh : γ < 1 / 2)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2‖ ^ 2) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2‖ ^ 2 =
        resolventWeightConst γ * ‖(besselOp (σ + 2 * γ - 1) u).toLp 2‖ ^ 2 := by
  let K : CoordinateSpace d → ℝ → ℝ := fun ξ t ↦
    (t ^ (2 * γ) * ((t + (1 + ‖ξ‖ ^ 2)) ^ 2)⁻¹) * ((1 + ‖ξ‖ ^ 2) ^ σ * ‖𝓕 u ξ‖ ^ 2)
  have hK_cont : ContinuousOn (Function.uncurry K) (univ ×ˢ Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦ p.2 ^ (2 * γ)) (univ ×ˢ Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_snd fun p hp ↦ Or.inl (mem_Ioi.mp hp.2).ne'
    have h2 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦
        ((p.2 + (1 + ‖p.1‖ ^ 2)) ^ 2)⁻¹) (univ ×ˢ Ioi 0) :=
      ((continuousOn_snd.add (continuousOn_const.add
        (continuousOn_fst.norm.pow 2))).pow 2).inv₀ fun p hp ↦ by
          have hp2 : 0 < p.2 := mem_Ioi.mp hp.2
          have hsum : 0 < p.2 + (1 + ‖p.1‖ ^ 2) := by positivity
          exact pow_ne_zero 2 hsum.ne'
    have h3 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦ (1 + ‖p.1‖ ^ 2) ^ σ)
        (univ ×ˢ Ioi 0) :=
      ContinuousOn.rpow_const (continuousOn_const.add (continuousOn_fst.norm.pow 2))
        fun p _ ↦ Or.inl (by positivity)
    have h4 : ContinuousOn (fun p : CoordinateSpace d × ℝ ↦ ‖𝓕 u p.1‖ ^ 2) (univ ×ˢ Ioi 0) :=
      ((𝓕 u).continuous.comp continuous_fst).norm.pow 2 |>.continuousOn
    exact (h1.mul h2).mul (h3.mul h4)
  have hK_aestr := aestronglyMeasurable_uncurry_Ioi hK_cont
  have hK_int_t : ∀ ξ : CoordinateSpace d, Integrable (K ξ) (volume.restrict (Ioi (0 : ℝ))) :=
    fun ξ ↦ (integrableOn_rpow_mul_inv_add_sq hγ0 hγh (by positivity)).mul_const _
  have hK_norm_int :
      Integrable (fun ξ : CoordinateSpace d ↦ ∫ t in Ioi (0 : ℝ), ‖K ξ t‖) volume := by
    have heq : (fun ξ : CoordinateSpace d ↦ ∫ t in Ioi (0 : ℝ), ‖K ξ t‖) =
        fun ξ ↦ resolventWeightConst γ * ‖𝓕 (besselOp (σ + 2 * γ - 1) u) ξ‖ ^ 2 := by
      ext ξ
      have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖K ξ t‖ = K ξ t := fun t ht ↦
        Real.norm_of_nonneg (by
          have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le; dsimp only [K]; positivity)
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_mul_const,
        integral_Ioi_rpow_mul_inv_add_sq hpos]
      rw [fourier_besselOp_apply, norm_mul, mul_pow, besselSym, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _) 2,
        ← Real.rpow_mul hpos.le, show (σ + 2 * γ - 1) / 2 * ((2 : ℕ) : ℝ) =
          (2 * γ - 1) + σ by push_cast; ring, Real.rpow_add hpos]
      ring
    rw [heq]
    exact (((𝓕 (besselOp (σ + 2 * γ - 1) u)).memLp 2 (by norm_num) volume).integrable_norm_pow
      two_ne_zero).const_mul _
  have hK_prod : Integrable (Function.uncurry K)
      ((volume : Measure (CoordinateSpace d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrable_prod_iff hK_aestr).mpr ⟨.of_forall hK_int_t, hK_norm_int⟩
  have hslice_t : ∀ t ∈ Ioi (0 : ℝ),
      (∫ ξ : CoordinateSpace d, K ξ t) =
        t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2‖ ^ 2 := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [norm_toLp_sq_eq_integral_fourier, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [K]
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    rw [fourier_besselOp_apply, fourier_resOp_apply ht0.le, norm_mul, norm_mul, mul_pow, mul_pow]
    have h1 : ‖besselSym σ ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ σ := by
      rw [besselSym, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _) 2, ← Real.rpow_mul hpos.le]
      congr 1; push_cast; ring
    have h2 : ‖(((t + (1 + ‖ξ‖ ^ 2))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((t + (1 + ‖ξ‖ ^ 2)) ^ 2)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow]
    rw [h1, h2]
    ring
  refine ⟨IntegrableOn.congr_fun hK_prod.integral_prod_right hslice_t measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hslice_t,
    ← MeasureTheory.integral_integral_swap hK_prod, norm_toLp_sq_eq_integral_fourier,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only [K]
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [integral_mul_const, integral_Ioi_rpow_mul_inv_add_sq hpos,
    fourier_besselOp_apply, norm_mul, mul_pow, besselSym, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _) 2,
    ← Real.rpow_mul hpos.le,
    show (σ + 2 * γ - 1) / 2 * ((2 : ℕ) : ℝ) = (2 * γ - 1) + σ by push_cast; ring,
    Real.rpow_add hpos]
  ring

end SchwartzOperators

/-! ### Section 3: Fractional, even-integer, and general real commutator bounds -/

section CommutatorBounds

variable {d : ℕ}

private lemma norm_toLp_lineDerivOp_le_besselOp_one (j : Fin d) (f : 𝓢(CoordinateSpace d, ℂ)) :
    ‖(∂_{single j (1 : ℝ)} f).toLp 2‖ ≤ 2 * π * ‖(besselOp 1 f).toLp 2‖ := by
  have hsq : ‖(∂_{single j (1 : ℝ)} f).toLp 2‖ ^ 2 ≤
      (2 * π * ‖(besselOp 1 f).toLp 2‖) ^ 2 := by
    rw [mul_pow, norm_toLp_sq_eq_integral_fourier, norm_toLp_sq_eq_integral_fourier,
      ← integral_const_mul]
    refine integral_mono
        (((𝓕 (∂_{single j (1 : ℝ)} f)).memLp 2 (by norm_num) volume).integrable_norm_pow
          two_ne_zero)
      ((((𝓕 (besselOp 1 f)).memLp 2 (by norm_num) volume).integrable_norm_pow
        two_ne_zero).const_mul _)
      fun ξ ↦ ?_
    rw [SchwartzMap.fourier_lineDerivOp_apply, fourier_besselOp_apply, smul_eq_mul, norm_mul,
      norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, mul_pow, norm_mul, mul_pow]
    have h2 : ‖(2 : ℂ)‖ ^ 2 = 2 ^ 2 := by simp
    have hpi : ‖(π : ℂ)‖ ^ 2 = π ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
    have hI : ‖Complex.I‖ ^ 2 = 1 := by simp
    have hns : ‖single j (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 j
    have hinner : ‖(⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ)‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
      rw [Complex.norm_real]
      have hcs := norm_inner_le_norm (𝕜 := ℝ) ξ (single j (1 : ℝ))
      rw [hns, mul_one] at hcs
      have hsq1 : ‖⟪ξ, single j (1 : ℝ)⟫_ℝ‖ ^ 2 ≤ ‖ξ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      linarith
    have hbs : ‖besselSym 1 ξ‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
      have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
      rw [besselSym, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _) 2, ← Real.rpow_mul hpos.le]
      norm_num
    rw [h2, hpi, hI, mul_one, norm_mul, mul_pow, hbs]
    have hmul1 : ‖(⟪ξ, single j (1 : ℝ)⟫_ℝ : ℂ)‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 ≤
        (1 + ‖ξ‖ ^ 2) * ‖𝓕 f ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hinner (sq_nonneg _)
    nlinarith [sq_nonneg (2 * π)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_toLp_le_besselOp_one (f : 𝓢(CoordinateSpace d, ℂ)) :
    ‖f.toLp 2‖ ≤ ‖(besselOp 1 f).toLp 2‖ := by
  have hsq : ‖f.toLp 2‖ ^ 2 ≤ ‖(besselOp 1 f).toLp 2‖ ^ 2 := by
    rw [norm_toLp_sq_eq_integral_fourier, norm_toLp_sq_eq_integral_fourier]
    refine integral_mono (((𝓕 f).memLp 2 (by norm_num) volume).integrable_norm_pow two_ne_zero)
      (((𝓕 (besselOp 1 f)).memLp 2 (by norm_num) volume).integrable_norm_pow two_ne_zero)
      fun ξ ↦ ?_
    rw [fourier_besselOp_apply, norm_mul, mul_pow]
    have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
    have hbs : ‖besselSym 1 ξ‖ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
      rw [besselSym, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ _) 2, ← Real.rpow_mul hpos.le]
      norm_num
    rw [hbs]
    nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖𝓕 f ξ‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_iteratedFDeriv_deriv1_le {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    {M : ℝ} {n : ℕ} (hbd : ∀ j ≤ n + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) (k : Fin d) :
    ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ a y (single k (1 : ℝ))) x‖ ≤ M := by
  intro j hj x
  refine (ha.1.norm_iteratedFDeriv_fderiv_apply_le (by simp) (single k (1 : ℝ)) x).trans ?_
  have hns : ‖single k (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 k
  rw [hns, mul_one]
  exact hbd (j + 1) (Nat.succ_le_succ hj) x

private lemma norm_iteratedFDeriv_deriv2_le {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth)
    {M : ℝ} {n : ℕ} (hbd : ∀ j ≤ n + 2, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M) (k : Fin d) :
    ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j
      (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ a z (single k (1 : ℝ))) y (single k (1 : ℝ))) x‖ ≤ M :=
  norm_iteratedFDeriv_deriv1_le (ha.fderiv_apply (single k (1 : ℝ)))
    (norm_iteratedFDeriv_deriv1_le ha hbd k) k

private lemma inner_besselOp_resOp_lineDeriv {σ t : ℝ} (ht : 0 ≤ t) (j : Fin d)
    (w g : 𝓢(CoordinateSpace d, ℂ)) :
    ⟪w.toLp 2 volume, (besselOp σ (resOp t (∂_{single j (1 : ℝ)} g))).toLp 2 volume⟫_ℂ =
      -⟪(∂_{single j (1 : ℝ)} (resOp t w)).toLp 2 volume, (besselOp σ g).toLp 2 volume⟫_ℂ := by
  rw [inner_toLp_eq_integral_fourier, inner_toLp_eq_integral_fourier, ← integral_neg]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourier_besselOp_apply, fourier_resOp_apply ht, SchwartzMap.fourier_lineDerivOp_apply,
    SchwartzMap.fourier_lineDerivOp_apply, fourier_resOp_apply ht, fourier_besselOp_apply,
    smul_eq_mul, smul_eq_mul, star_mul', star_mul', star_mul', star_mul']
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private lemma inner_besselOp_resOp_symm {σ t : ℝ} (ht : 0 ≤ t)
    (w g : 𝓢(CoordinateSpace d, ℂ)) :
    ⟪w.toLp 2 volume, (besselOp σ (resOp t g)).toLp 2 volume⟫_ℂ =
      ⟪(resOp t w).toLp 2 volume, (besselOp σ g).toLp 2 volume⟫_ℂ := by
  rw [inner_toLp_eq_integral_fourier, inner_toLp_eq_integral_fourier]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [fourier_besselOp_apply, fourier_resOp_apply ht, fourier_resOp_apply ht,
    fourier_besselOp_apply, star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

private lemma inner_besselOp_resOp_commP_term_bound {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ ⌊σ⌋₊ + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (w u : 𝓢(CoordinateSpace d, ℂ)) (j : Fin d) :
    ‖⟪w.toLp 2 volume, (besselOp σ (resOp t
        ((2 : ℂ) • ∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ
            (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (resOp t u)) -
          SchwartzMap.smulLeftCLM ℂ
            (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
            (resOp t u)))).toLp 2 volume⟫_ℂ‖ ≤
      (4 * π + 1) * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M *
        ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ := by
  have ha1 : (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))).HasTemperateGrowth :=
    ha.fderiv_apply (single j (1 : ℝ))
  have ha2 : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x
      (single j (1 : ℝ))).HasTemperateGrowth :=
    ha1.fderiv_apply (single j (1 : ℝ))
  have hbd1 : ∀ i ≤ ⌊σ⌋₊ + 1, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x‖ ≤ M :=
    norm_iteratedFDeriv_deriv1_le ha (fun i hi x ↦ hbd i (by omega) x) j
  have hbd2 : ∀ i ≤ ⌊σ⌋₊ + 1, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ a z (single j (1 : ℝ))) y
        (single j (1 : ℝ))) x‖ ≤ M :=
    norm_iteratedFDeriv_deriv2_le ha (fun i hi x ↦ hbd i (by omega) x) j
  rw [map_sub, map_sub, map_smul, map_smul, toLp_sub_eq, toLp_smul_eq,
    inner_sub_right, inner_smul_right, inner_besselOp_resOp_lineDeriv ht j,
    inner_besselOp_resOp_symm ht]
  have h1 : ‖(2 : ℂ) * (-⟪(∂_{single j (1 : ℝ)} (resOp t w)).toLp 2 volume,
        (besselOp σ (SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (resOp t u))).toLp 2 volume⟫_ℂ)‖ ≤
      4 * π * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M *
        ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((∂_{single j (1 : ℝ)} (resOp t w)).toLp 2 volume)
      ((besselOp σ (SchwartzMap.smulLeftCLM ℂ
        (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (resOp t u))).toLp 2 volume)
    have hdw := norm_toLp_lineDerivOp_le_besselOp_one j (resOp t w)
    have hsm := norm_toBesselPotentialSpaceCLM_smulLeft_le hσ ha1 hM hbd1 (resOp t u)
    rw [← norm_toLp_besselOp_eq, ← norm_toLp_besselOp_eq] at hsm
    exact (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul hdw hsm (norm_nonneg _) (by positivity))) zero_le_two).trans_eq
      (by ring)
  have h2 : ‖⟪(resOp t w).toLp 2 volume, (besselOp σ (SchwartzMap.smulLeftCLM ℂ
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
        (resOp t u))).toLp 2 volume⟫_ℂ‖ ≤
      (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M *
        ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((resOp t w).toLp 2 volume)
      ((besselOp σ (SchwartzMap.smulLeftCLM ℂ
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
        (resOp t u))).toLp 2 volume)
    have hw1 := norm_toLp_le_besselOp_one (resOp t w)
    have hsm := norm_toBesselPotentialSpaceCLM_smulLeft_le hσ ha2 hM hbd2 (resOp t u)
    rw [← norm_toLp_besselOp_eq, ← norm_toLp_besselOp_eq] at hsm
    exact (hcs.trans (mul_le_mul hw1 hsm (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma inner_besselOp_resOp_commP_bound {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ ⌊σ⌋₊ + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (w u : 𝓢(CoordinateSpace d, ℂ)) :
    ‖⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ‖ ≤
      (((2 * π) ^ 2)⁻¹ * (d : ℝ) * (4 * π + 1) * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M) *
        ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ := by
  rw [commP_eq_div ha (resOp t u), ContinuousLinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower, map_sum, map_sum,
    toLp_rsmul_eq, inner_rsmul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * π) ^ 2)⁻¹)]
  have hsum_lp : (∑ j : Fin d, besselOp σ (resOp t
      ((2 : ℂ) • ∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (resOp t u)) -
        SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
          (resOp t u)))).toLp 2 volume =
      ∑ j : Fin d, (besselOp σ (resOp t
      ((2 : ℂ) • ∂_{single j (1 : ℝ)} (SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (resOp t u)) -
        SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
          (resOp t u)))).toLp 2 volume := by
    change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (∑ j : Fin d, _) = _
    rw [map_sum]
    rfl
  rw [hsum_lp, inner_sum]
  have hsum_le := ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      inner_besselOp_resOp_commP_term_bound hσ ht ha hM hbd w u j)).trans_eq
    (by simp : (∑ _j : Fin d, (4 * π + 1) * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M *
      ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖) =
      (d : ℝ) * ((4 * π + 1) * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M *
        ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖))
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

private lemma amgm_weighted_sq {α A B : ℝ} (hα : 0 < α) :
    A * B ≤ (α / 2) * A ^ 2 + (1 / (2 * α)) * B ^ 2 := by
  have hsq : 0 ≤ (√α * A - (√α)⁻¹ * B) ^ 2 := sq_nonneg _
  have hne : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hinv : (√α)⁻¹ ^ 2 = α⁻¹ := by rw [inv_pow, Real.sq_sqrt hα.le]
  have hexp : (√α * A - (√α)⁻¹ * B) ^ 2 = α * A ^ 2 - 2 * (A * B) + α⁻¹ * B ^ 2 := by
    calc (√α * A - (√α)⁻¹ * B) ^ 2
        = (√α) ^ 2 * A ^ 2 - 2 * (√α * (√α)⁻¹) * (A * B) + (√α)⁻¹ ^ 2 * B ^ 2 := by ring
      _ = α * A ^ 2 - 2 * (A * B) + α⁻¹ * B ^ 2 := by
          rw [Real.sq_sqrt hα.le, mul_inv_cancel₀ hne, mul_one, hinv]
  rw [hexp] at hsq
  have hdiv : 1 / (2 * α) = α⁻¹ / 2 := by field_simp [hα.ne']
  rw [hdiv]
  linarith

private lemma le_mul_of_forall_amgm {X Y c : ℝ} (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hc0 : 0 ≤ c)
    (h : ∀ α : ℝ, 0 < α → X ^ 2 ≤ c * ((α / 2) * X ^ 2 + (1 / (2 * α)) * Y ^ 2)) :
    X ≤ c * Y := by
  rcases eq_or_lt_of_le hX0 with hXeq | hXpos
  · rw [← hXeq]; positivity
  · rcases eq_or_lt_of_le hY0 with hYeq | hYpos
    · have hα : 0 < (c + 1)⁻¹ := by positivity
      have hstep := h _ hα
      rw [← hYeq, zero_pow two_ne_zero, mul_zero, add_zero] at hstep
      have h1 : c * (c + 1)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by positivity)]
        linarith
      have hmul : c * ((c + 1)⁻¹ / 2 * X ^ 2) ≤ (1 / 2) * X ^ 2 := by
        calc c * ((c + 1)⁻¹ / 2 * X ^ 2)
            = (c * (c + 1)⁻¹) * (X ^ 2 / 2) := by ring
          _ ≤ 1 * (X ^ 2 / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (1 / 2) * X ^ 2 := by ring
      nlinarith [sq_pos_of_pos hXpos]
    · have hstep := h (Y / X) (div_pos hYpos hXpos)
      have hsimp : (Y / X / 2) * X ^ 2 + (1 / (2 * (Y / X))) * Y ^ 2 = X * Y := by
        field_simp [hXpos.ne', hYpos.ne']
        ring
      rw [hsimp] at hstep
      nlinarith

private lemma norm_besselOp_comm_frac_amgm {σ γ K X Y α : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hα : 0 < α)
    {w u : 𝓢(CoordinateSpace d, ℂ)} {a : CoordinateSpace d → ℂ}
    (hX : X = ‖w.toLp 2 volume‖)
    (hYsq : Y ^ 2 = resolventWeightConst γ * ‖(besselOp (σ + 2 * γ - 1) u).toLp 2 volume‖ ^ 2)
    (hint_lhs : IntegrableOn (fun t : ℝ ↦ ((t ^ γ : ℝ) : ℂ) *
      ⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ) (Ioi 0))
    (hww : ⟪w.toLp 2 volume, w.toLp 2 volume⟫_ℂ = (balakrishnanConst γ : ℂ) *
      ∫ t in Ioi (0 : ℝ), ((t ^ γ : ℝ) : ℂ) *
        ⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ)
    (hint_w : IntegrableOn (fun t : ℝ ↦ ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ ^ 2) (Ioi 0))
    (heq_w : ∫ t in Ioi (0 : ℝ), ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ ^ 2 =
      ‖w.toLp 2 volume‖ ^ 2)
    (hint_u : IntegrableOn
      (fun t : ℝ ↦ t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ ^ 2) (Ioi 0))
    (heq_u : ∫ t in Ioi (0 : ℝ), t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ ^ 2 =
      resolventWeightConst γ * ‖(besselOp (σ + 2 * γ - 1) u).toLp 2 volume‖ ^ 2)
    (hb : ∀ t ∈ Ioi (0 : ℝ),
      ‖⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ‖ ≤
        K * ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ *
          ‖(besselOp σ (resOp t u)).toLp 2 volume‖) :
    X ^ 2 ≤ (balakrishnanConst γ * K) * ((α / 2) * X ^ 2 + (1 / (2 * α)) * Y ^ 2) := by
  have hc0 : 0 < balakrishnanConst γ := balakrishnanConst_pos hγ0 hγ1
  have hnorm_in : ‖⟪w.toLp 2 volume, w.toLp 2 volume⟫_ℂ‖ = X ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), hX]
  have hXsq_eq : X ^ 2 = balakrishnanConst γ *
      ‖∫ t in Ioi (0 : ℝ), ((t ^ γ : ℝ) : ℂ) *
        ⟪w.toLp 2 volume,
          (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ‖ := by
    rw [← hnorm_in, hww, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hdom_int : IntegrableOn (fun t : ℝ ↦
      K * ((α / 2) * ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ ^ 2 +
        (1 / (2 * α)) * (t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ ^ 2))) (Ioi 0) :=
    ((hint_w.const_mul _).add (hint_u.const_mul _)).const_mul K
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖((t ^ γ : ℝ) : ℂ) *
          ⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ‖ ≤
        K * ((α / 2) * ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ ^ 2 +
          (1 / (2 * α)) * (t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ ^ 2)) :=
    fun t ht ↦ by
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hbt := hb t ht
      have hBsq : (t ^ γ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖) ^ 2 =
          t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ γ) 2, ← Real.rpow_mul ht0.le]
        congr 2; push_cast; ring
      have hAB := amgm_weighted_sq (A := ‖(besselOp 1 (resOp t w)).toLp 2 volume‖)
        (B := t ^ γ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖) hα
      have h1 : t ^ γ * ‖⟪w.toLp 2 volume,
            (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ‖ ≤
          K * (‖(besselOp 1 (resOp t w)).toLp 2 volume‖ *
            (t ^ γ * ‖(besselOp σ (resOp t u)).toLp 2 volume‖)) := by
        have hm := mul_le_mul_of_nonneg_left hbt (by positivity : (0 : ℝ) ≤ t ^ γ)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hAB hK0
      rw [hBsq] at h2
      exact h1.trans h2
  have hnorm_int := norm_integral_le_integral_norm
    (f := fun t : ℝ ↦ ((t ^ γ : ℝ) : ℂ) *
      ⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ)
    (μ := volume.restrict (Ioi 0))
  have hmono := setIntegral_mono_on hint_lhs.norm hdom_int measurableSet_Ioi hpt
  have heval : ∫ t in Ioi (0 : ℝ),
      K * ((α / 2) * ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ ^ 2 +
        (1 / (2 * α)) * (t ^ (2 * γ) * ‖(besselOp σ (resOp t u)).toLp 2 volume‖ ^ 2)) =
      K * ((α / 2) * X ^ 2 + (1 / (2 * α)) * Y ^ 2) := by
    rw [integral_const_mul, integral_add (hint_w.const_mul _) (hint_u.const_mul _),
      integral_const_mul, integral_const_mul, heq_w, heq_u, hX, hYsq]
  have hint_le : ‖∫ t in Ioi (0 : ℝ), ((t ^ γ : ℝ) : ℂ) *
        ⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ‖ ≤
      K * ((α / 2) * X ^ 2 + (1 / (2 * α)) * Y ^ 2) :=
    hnorm_int.trans (hmono.trans_eq heval)
  have hmul := mul_le_mul_of_nonneg_left hint_le hc0.le
  rw [← hXsq_eq] at hmul
  exact hmul.trans_eq (by ring)

/-- Fractional Bessel commutator bound for `σ ≥ 0` and `0 < γ < 1/2`:
`‖Λ^σ [P^γ, M_a] u‖_{L²} ≤ C(d, σ, γ) * M * ‖u‖_{H^{σ + 2γ - 1}}`. -/
private lemma norm_besselOp_comm_frac_le {σ γ : ℝ} (hσ : 0 ≤ σ) (hγ0 : 0 < γ) (hγh : γ < 1 / 2)
    {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ ⌊σ⌋₊ + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    ‖(besselOp σ (besselOp (2 * γ) (SchwartzMap.smulLeftCLM ℂ a u) -
        SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * γ) u))).toLp 2‖ ≤
      (balakrishnanConst γ * ((2 * π) ^ 2)⁻¹ * (d : ℝ) * (4 * π + 1) *
          (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * √(resolventWeightConst γ)) * M *
        ‖(besselOp (σ + 2 * γ - 1) u).toLp 2‖ := by
  have hγ1 : γ < 1 := by linarith
  obtain ⟨w, hw⟩ : ∃ w : 𝓢(CoordinateSpace d, ℂ),
      w = besselOp σ (besselOp (2 * γ) (SchwartzMap.smulLeftCLM ℂ a u) -
        SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * γ) u)) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = ((2 * π) ^ 2)⁻¹ * (d : ℝ) * (4 * π + 1) * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hc0 : 0 < balakrishnanConst γ := balakrishnanConst_pos hγ0 hγ1
  obtain ⟨hint_lhs, heq_lhs⟩ := inner_besselOp_comm_frac_eq_integral (σ := σ) hγ0 hγ1 ha w u
  obtain ⟨hint_w, heq_w⟩ := integral_norm_besselOp_one_resOp_sq w
  obtain ⟨hint_u, heq_u⟩ := integral_rpow_norm_besselOp_resOp_sq (σ := σ) hγ0 hγh u
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ‖w.toLp 2 volume‖ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ,
      Y = √(resolventWeightConst γ) * ‖(besselOp (σ + 2 * γ - 1) u).toLp 2 volume‖ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact norm_nonneg _
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYsq : Y ^ 2 =
      resolventWeightConst γ * ‖(besselOp (σ + 2 * γ - 1) u).toLp 2 volume‖ ^ 2 := by
    rw [hY, mul_pow, Real.sq_sqrt resolventWeightConst_nonneg]
  have hww : ⟪w.toLp 2 volume, w.toLp 2 volume⟫_ℂ = (balakrishnanConst γ : ℂ) *
      ∫ t in Ioi (0 : ℝ), ((t ^ γ : ℝ) : ℂ) *
        ⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ :=
    (congrArg (fun f : 𝓢(CoordinateSpace d, ℂ) ↦ ⟪w.toLp 2 volume, f.toLp 2 volume⟫_ℂ) hw).trans
      heq_lhs
  have hb : ∀ t ∈ Ioi (0 : ℝ),
      ‖⟪w.toLp 2 volume, (besselOp σ (resOp t (commP a (resOp t u)))).toLp 2 volume⟫_ℂ‖ ≤
        K * ‖(besselOp 1 (resOp t w)).toLp 2 volume‖ *
          ‖(besselOp σ (resOp t u)).toLp 2 volume‖ := fun t ht ↦ by
    have hstep := inner_besselOp_resOp_commP_bound hσ (mem_Ioi.mp ht).le ha hM hbd w u
    rwa [← hK] at hstep
  have hXY := le_mul_of_forall_amgm hX0 hY0 (mul_nonneg hc0.le hK0) fun α hα ↦
    norm_besselOp_comm_frac_amgm hγ0 hγ1 hK0 hα hX hYsq hint_lhs hww hint_w heq_w hint_u heq_u hb
  rw [← hw, ← hX]
  refine hXY.trans_eq ?_
  rw [hK, hY]
  ring

/-- Order-2 commutator bound `‖Λ^σ [P, M_a] u‖_{L²} ≤ C(d, σ) * M * ‖Λ^{σ + 1} u‖_{L²}` for
all `σ ≥ 0`. -/
private lemma norm_besselOp_commP_le {σ : ℝ} (hσ : 0 ≤ σ) {a : CoordinateSpace d → ℂ}
    (ha : a.HasTemperateGrowth) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ ⌊σ⌋₊ + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (u : 𝓢(CoordinateSpace d, ℂ)) :
    ‖(besselOp σ (commP a u)).toLp 2‖ ≤
      (((2 * π) ^ 2)⁻¹ * (d : ℝ) * (4 * π + 1) * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1)) * M *
        ‖(besselOp (σ + 1) u).toLp 2‖ := by
  rw [commP_eq_std ha u, ContinuousLinearMap.map_smul_of_tower, map_sum, toLp_rsmul_eq,
    norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * π) ^ 2)⁻¹)]
  have hsum_lp : (∑ j : Fin d, besselOp σ
      ((2 : ℂ) • SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (∂_{single j (1 : ℝ)} u) +
        SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
          u)).toLp 2 volume =
      ∑ j : Fin d, (besselOp σ
      ((2 : ℂ) • SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (∂_{single j (1 : ℝ)} u) +
        SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
          u)).toLp 2 volume := by
    change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (∑ j : Fin d, _) = _
    rw [map_sum]
    rfl
  rw [hsum_lp]
  have hterm : ∀ j : Fin d,
      ‖(besselOp σ
        ((2 : ℂ) • SchwartzMap.smulLeftCLM ℂ
            (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (∂_{single j (1 : ℝ)} u) +
          SchwartzMap.smulLeftCLM ℂ
            (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
            u)).toLp 2 volume‖ ≤
        (4 * π + 1) * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M * ‖(besselOp (σ + 1) u).toLp 2 volume‖ := by
    intro j
    have ha1 : (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))).HasTemperateGrowth :=
      ha.fderiv_apply (single j (1 : ℝ))
    have ha2 : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x
        (single j (1 : ℝ))).HasTemperateGrowth := ha1.fderiv_apply (single j (1 : ℝ))
    have hbd1 : ∀ i ≤ ⌊σ⌋₊ + 1, ∀ x,
        ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x‖ ≤ M :=
      norm_iteratedFDeriv_deriv1_le ha (fun i hi x ↦ hbd i (by omega) x) j
    have hbd2 : ∀ i ≤ ⌊σ⌋₊ + 1, ∀ x,
        ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ a z (single j (1 : ℝ))) y
          (single j (1 : ℝ))) x‖ ≤ M :=
      norm_iteratedFDeriv_deriv2_le ha (fun i hi x ↦ hbd i (by omega) x) j
    obtain ⟨g₁, hg₁⟩ : ∃ g₁ : 𝓢(CoordinateSpace d, ℂ),
        g₁ = SchwartzMap.smulLeftCLM ℂ (fun x ↦ fderiv ℝ a x (single j (1 : ℝ)))
          (∂_{single j (1 : ℝ)} u) := ⟨_, rfl⟩
    obtain ⟨g₂, hg₂⟩ : ∃ g₂ : 𝓢(CoordinateSpace d, ℂ),
        g₂ = SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
          u := ⟨_, rfl⟩
    rw [← hg₁, ← hg₂, map_add, map_smul, toLp_add_eq, toLp_smul_eq]
    have hcomm_d : besselOp σ (∂_{single j (1 : ℝ)} u) = ∂_{single j (1 : ℝ)} (besselOp σ u) := by
      refine eq_of_fourier_eq fun ξ ↦ ?_
      rw [fourier_besselOp_apply, SchwartzMap.fourier_lineDerivOp_apply,
        SchwartzMap.fourier_lineDerivOp_apply, fourier_besselOp_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h1 : ‖(2 : ℂ) • (besselOp σ g₁).toLp 2 volume‖ ≤
        4 * π * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M * ‖(besselOp (σ + 1) u).toLp 2 volume‖ := by
      rw [norm_smul, Complex.norm_ofNat]
      have hsm := norm_toBesselPotentialSpaceCLM_smulLeft_le hσ ha1 hM hbd1 (∂_{single j (1 : ℝ)} u)
      rw [← hg₁, ← norm_toLp_besselOp_eq, ← norm_toLp_besselOp_eq, hcomm_d] at hsm
      have hdw := norm_toLp_lineDerivOp_le_besselOp_one j (besselOp σ u)
      rw [besselOp_besselOp, add_comm 1 σ] at hdw
      have hmul1 := mul_le_mul_of_nonneg_left hsm zero_le_two
      have hmul2 : 2 * ((2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M *
            ‖(∂_{single j (1 : ℝ)} (besselOp σ u)).toLp 2 volume‖) ≤
          2 * ((2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M *
            (2 * π * ‖(besselOp (σ + 1) u).toLp 2 volume‖)) := by gcongr
      exact (hmul1.trans hmul2).trans_eq (by ring)
    have h2 : ‖(besselOp σ g₂).toLp 2 volume‖ ≤
        (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M * ‖(besselOp (σ + 1) u).toLp 2 volume‖ := by
      have hsm := norm_toBesselPotentialSpaceCLM_smulLeft_le hσ ha2 hM hbd2 u
      rw [← hg₂, ← norm_toLp_besselOp_eq, ← norm_toLp_besselOp_eq] at hsm
      have hle := norm_toLp_le_besselOp_one (besselOp σ u)
      rw [besselOp_besselOp, add_comm 1 σ] at hle
      exact hsm.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  have hsum_le : ‖∑ j : Fin d, (besselOp σ
      ((2 : ℂ) • SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ a x (single j (1 : ℝ))) (∂_{single j (1 : ℝ)} u) +
        SchwartzMap.smulLeftCLM ℂ
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ a y (single j (1 : ℝ))) x (single j (1 : ℝ)))
          u)).toLp 2 volume‖ ≤
      (d : ℝ) * ((4 * π + 1) * (2 + (d : ℝ)) ^ (⌊σ⌋₊ + 1) * M *
        ‖(besselOp (σ + 1) u).toLp 2 volume‖) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    simp
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

/-- Even-integer Bessel commutator bound for `m : ℕ`:
`‖[Λ^{2m}, M_a] u‖_{L²} ≤ C(d, m) * M * ‖Λ^{2m - 1} u‖_{L²}`. -/
private lemma exists_besselOp_comm_even_bound (d m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : CoordinateSpace d → ℂ} (_ha : a.HasTemperateGrowth) {M : ℝ} (_hM : 0 ≤ M)
        (_hbd : ∀ j ≤ 2 * m + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
        (u : 𝓢(CoordinateSpace d, ℂ)),
        ‖(besselOp (2 * (m : ℝ)) (SchwartzMap.smulLeftCLM ℂ a u) -
            SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * (m : ℝ)) u)).toLp 2‖ ≤
          C * M * ‖(besselOp (2 * (m : ℝ) - 1) u).toLp 2‖ := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun {_a} _ha {_M} _hM _hbd u ↦ ?_⟩
    simp [besselOp_zero, toLp_zero_eq]
  | succ k ih =>
    obtain ⟨Ck, hCk0, hCk⟩ := ih
    let Cstep : ℝ :=
      ((2 * π) ^ 2)⁻¹ * (d : ℝ) * (4 * π + 1) * (2 + (d : ℝ)) ^ (⌊2 * (k : ℝ)⌋₊ + 1)
    refine ⟨Ck + Cstep, by positivity, fun {a} ha {M} hM hbd u ↦ ?_⟩
    have hsplit : besselOp (2 * ((k + 1 : ℕ) : ℝ)) (SchwartzMap.smulLeftCLM ℂ a u) -
        SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * ((k + 1 : ℕ) : ℝ)) u) =
      besselOp (2 * (k : ℝ)) (commP a u) +
        (besselOp (2 * (k : ℝ)) (SchwartzMap.smulLeftCLM ℂ a (besselOp 2 u)) -
          SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * (k : ℝ)) (besselOp 2 u))) := by
      have hr : 2 * ((k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
      rw [hr, ← besselOp_besselOp, ← besselOp_besselOp, commP, map_sub]
      abel
    rw [hsplit, toLp_add_eq]
    have h1 := norm_besselOp_commP_le (σ := 2 * (k : ℝ)) (by positivity) ha hM
      (fun j hj x ↦ hbd j (by
        have hfl : ⌊2 * (k : ℝ)⌋₊ = 2 * k := by
          rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
        omega) x) u
    have h2 := hCk ha hM (fun j hj x ↦ hbd j (by omega) x) (besselOp 2 u)
    rw [besselOp_besselOp (2 * (k : ℝ) - 1) 2 u,
      show 2 * (k : ℝ) - 1 + 2 = 2 * ((k + 1 : ℕ) : ℝ) - 1 by push_cast; ring] at h2
    rw [show 2 * (k : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) - 1 by push_cast; ring] at h1
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- General real-order commutator bound on Schwartz space for all `r ≥ 0`:
`‖[Λ^r, M_a] u‖_{L²} ≤ C(d, r) * M * ‖Λ^{r - 1} u‖_{L²}`. -/
private lemma exists_besselOp_comm_bound (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : CoordinateSpace d → ℂ} (_ha : a.HasTemperateGrowth) {M : ℝ} (_hM : 0 ≤ M)
        (_hbd : ∀ j ≤ ⌊r⌋₊ + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
        (u : 𝓢(CoordinateSpace d, ℂ)),
        ‖(besselOp r (SchwartzMap.smulLeftCLM ℂ a u) -
            SchwartzMap.smulLeftCLM ℂ a (besselOp r u)).toLp 2‖ ≤
          C * M * ‖(besselOp (r - 1) u).toLp 2‖ := by
  let m : ℕ := ⌊r / 2⌋₊
  let γ : ℝ := (r - 2 * (m : ℝ)) / 4
  have hm_le : (m : ℝ) ≤ r / 2 := Nat.floor_le (by linarith)
  have hm_lt : r / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (r / 2)
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith
  have hγ_lt : γ < 1 / 2 := by dsimp only [γ]; linarith
  have h2m_le : 2 * m ≤ ⌊r⌋₊ := by
    rw [Nat.le_floor_iff hr]
    push_cast
    linarith
  obtain ⟨Cm, hCm0, hCm⟩ := exists_besselOp_comm_even_bound d m
  rcases eq_or_lt_of_le hγ_nn with hγ0 | hγpos
  · have hr_eq : r = 2 * (m : ℝ) := by dsimp only [γ] at hγ0; linarith
    refine ⟨Cm, hCm0, fun {a} ha {M} hM hbd u ↦ ?_⟩
    rw [hr_eq]
    exact hCm ha hM (fun j hj x ↦ hbd j (by omega) x) u
  · let σ₁ : ℝ := 2 * (m : ℝ) + 2 * γ
    let σ₂ : ℝ := 2 * (m : ℝ)
    have hσ₁_nn : 0 ≤ σ₁ := by positivity
    have hσ₂_nn : 0 ≤ σ₂ := by positivity
    have hσ₁_le : ⌊σ₁⌋₊ ≤ ⌊r⌋₊ := Nat.floor_mono (by dsimp only [σ₁, γ]; linarith)
    have hσ₂_le : ⌊σ₂⌋₊ ≤ ⌊r⌋₊ := Nat.floor_mono (by dsimp only [σ₂]; linarith)
    let C₁ : ℝ := balakrishnanConst γ * ((2 * π) ^ 2)⁻¹ * (d : ℝ) * (4 * π + 1) *
      (2 + (d : ℝ)) ^ (⌊σ₁⌋₊ + 1) * √(resolventWeightConst γ)
    let C₂ : ℝ := balakrishnanConst γ * ((2 * π) ^ 2)⁻¹ * (d : ℝ) * (4 * π + 1) *
      (2 + (d : ℝ)) ^ (⌊σ₂⌋₊ + 1) * √(resolventWeightConst γ)
    have hcpos : 0 < balakrishnanConst γ := balakrishnanConst_pos hγpos (by linarith)
    refine ⟨C₁ + C₂ + Cm, by positivity, fun {a} ha {M} hM hbd u ↦ ?_⟩
    have hsplit : besselOp r (SchwartzMap.smulLeftCLM ℂ a u) -
        SchwartzMap.smulLeftCLM ℂ a (besselOp r u) =
      besselOp σ₁ (besselOp (2 * γ) (SchwartzMap.smulLeftCLM ℂ a u) -
          SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * γ) u)) +
        besselOp σ₂ (besselOp (2 * γ) (SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * γ) u)) -
          SchwartzMap.smulLeftCLM ℂ a (besselOp (2 * γ) (besselOp (2 * γ) u))) +
        (besselOp σ₂ (SchwartzMap.smulLeftCLM ℂ a (besselOp (4 * γ) u)) -
          SchwartzMap.smulLeftCLM ℂ a (besselOp σ₂ (besselOp (4 * γ) u))) := by
      have hr1 : σ₁ + 2 * γ = r := by dsimp only [σ₁, γ]; ring
      have hr2 : σ₂ + 2 * γ = σ₁ := rfl
      have hr3 : 2 * γ + 2 * γ = 4 * γ := by ring
      have hr4 : σ₂ + 4 * γ = r := by dsimp only [σ₂, γ]; ring
      rw [map_sub, map_sub, besselOp_besselOp, hr1, besselOp_besselOp, hr2, besselOp_besselOp,
        hr3, besselOp_besselOp, hr4]
      abel
    rw [hsplit, toLp_add_eq, toLp_add_eq]
    have h1 := norm_besselOp_comm_frac_le hσ₁_nn hγpos hγ_lt ha hM
      (fun j hj x ↦ hbd j (by omega) x) u
    have h2 := norm_besselOp_comm_frac_le hσ₂_nn hγpos hγ_lt ha hM
      (fun j hj x ↦ hbd j (by omega) x) (besselOp (2 * γ) u)
    have h3 := hCm ha hM (fun j hj x ↦ hbd j (by omega) x) (besselOp (4 * γ) u)
    rw [show σ₁ + 2 * γ - 1 = r - 1 by dsimp only [σ₁, γ]; ring] at h1
    rw [besselOp_besselOp (σ₂ + 2 * γ - 1) (2 * γ) u,
      show σ₂ + 2 * γ - 1 + 2 * γ = r - 1 by dsimp only [σ₂, γ]; ring] at h2
    rw [besselOp_besselOp (2 * (m : ℝ) - 1) (4 * γ) u,
      show 2 * (m : ℝ) - 1 + 4 * γ = r - 1 by dsimp only [γ]; ring] at h3
    have h123 : ∀ x y z : Lp ℂ 2 (volume : Measure (CoordinateSpace d)),
        ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := fun x y z ↦
      (norm_add_le (x + y) z).trans (add_le_add (norm_add_le x y) le_rfl)
    exact ((h123 _ _ _).trans (add_le_add (add_le_add h1 h2) h3)).trans_eq
      (by dsimp only [C₁, C₂]; ring)

/-- **Bessel-potential commutator estimate for all real orders `r ≥ 0`**: there exists a constant
`C ≥ 0` depending only on `(d, r)` such that for every smooth `a : ℝ^d → ℂ` of temperate growth
with `‖D^j a‖_∞ ≤ M` for all `j ≤ ⌊r⌋₊ + 3`, and every `u ∈ H^r(ℝ^d, ℂ)`,
`‖(M_a u).toLp - M_a^{L²} (u.toLp)‖_{L²} ≤ C * M * ‖inclusion (r - 1 ≤ r) u‖_{H^{r - 1}}`. -/
theorem exists_besselCommutator_bound (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : CoordinateSpace d → ℂ} (ha : a.HasTemperateGrowth) {M : ℝ} (_hM : 0 ≤ M)
        (_hbd : ∀ j ≤ ⌊r⌋₊ + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
        (hbd_mul : ∃ M', 0 ≤ M' ∧ ∀ j ≤ ⌊r⌋₊ + 1, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M')
        (hbd_l2 : ∃ C', ∀ x, ‖a x‖ ≤ C')
        (u : H^{r}(CoordinateSpace d, ℂ)),
        ‖(spatialMulCLM hr ha hbd_mul u).toLp - scalarMulL2 a ha.1.continuous hbd_l2 u.toLp‖ ≤
          C * M * ‖BesselPotentialSpace.inclusion (sub_le_self r zero_le_one) u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_besselOp_comm_bound d hr
  refine ⟨C, hC0, fun {a} ha {M} hM hbd hbd_mul hbd_l2 u ↦ ?_⟩
  let T : H^{r}(CoordinateSpace d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ r 2).toLinearIsometry.toContinuousLinearMap
      ∘L spatialMulCLM hr ha hbd_mul -
    scalarMulL2 a ha.1.continuous hbd_l2 ∘L
      (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ r 2).toLinearIsometry.toContinuousLinearMap
  have hT_schwartz : ∀ φ : 𝓢(CoordinateSpace d, ℂ),
      ‖T (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ)‖ ≤
        C * M * ‖BesselPotentialSpace.inclusion (sub_le_self r zero_le_one)
          (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ)‖ := fun φ ↦ by
    have hval : T (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) =
        (besselOp r (SchwartzMap.smulLeftCLM ℂ a φ) -
          SchwartzMap.smulLeftCLM ℂ a (besselOp r φ)).toLp 2 volume := by
      simp only [T, sub_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        BesselPotentialSpace.toLpₗᵢ_apply, spatialMulCLM_toBesselPotentialSpaceCLM,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM]
      change (besselOp r (SchwartzMap.smulLeftCLM ℂ a φ)).toLp 2 volume -
          scalarMulL2 a ha.1.continuous hbd_l2 ((besselOp r φ).toLp 2 volume) = _
      rw [scalarMulL2_toLp_schwartz ha hbd_l2 (besselOp r φ), toLp_sub_eq]
    rw [hval, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, ← norm_toLp_besselOp_eq]
    exact hC ha hM hbd φ
  have hclosed : IsClosed {v : H^{r}(CoordinateSpace d, ℂ) |
      ‖T v‖ ≤ C * M * ‖BesselPotentialSpace.inclusion (sub_le_self r zero_le_one) v‖} :=
    isClosed_le T.continuous.norm
      (continuous_const.mul
        (BesselPotentialSpace.inclusion (sub_le_self r zero_le_one)).continuous.norm)
  have hmem : u ∈ {v : H^{r}(CoordinateSpace d, ℂ) |
      ‖T v‖ ≤ C * M * ‖BesselPotentialSpace.inclusion (sub_le_self r zero_le_one) v‖} := by
    have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
      (E := CoordinateSpace d) (F := ℂ) (p := 2) r ENNReal.ofNat_ne_top
    exact hdense.induction_on u hclosed fun φ ↦ hT_schwartz φ
  simpa [T, BesselPotentialSpace.toLpₗᵢ_apply] using hmem

end CommutatorBounds

end TauCeti
