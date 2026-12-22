/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.MagneticDirichletSpectrum
public import PaperLib.Analysis.Spectral.MagneticLandauModes
public import PaperLib.Analysis.Spectral.NeumannSpectrum.Asymptotics

import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Magnetic Riesz Means, Berezin–Li–Yau / ELV Bounds, and Aizenman–Lieb Relations

This module develops semiclassical spectral Riesz-mean upper bounds and monotonicity relations for
the two-dimensional magnetic Dirichlet Laplacian on finite-measure open sets `Ω ⊆ ℝ²` under an
arbitrary constant perpendicular magnetic field `B ∈ ℝ`:

1. **Semiclassical Constants, Excess Factors, and Frank Constant**: `semiclassicalConst2D γ`,
   `excessFactor γ`, and `frankConst α β` together with Young/AM-GM minimization bounds.
2. **Berezin–Li–Yau / Erdős–Loss–Vougalter (`γ = 1`) Upper Bound**: `rieszMean_berezin_one`
   for all `B ∈ ℝ`, proved via 2D Bochner–Plancherel and polar integration for `B = 0`, Landau
   modes, 1D Bochner–Plancherel, and Hermite oscillator modes for `B > 0`, and field-reversal
   symmetry for `B < 0`, yielding the eigenvalue sum lower bound
   `sum_eigenvalue_ge_erdosLossVougalter` and the `1/2`-Pólya bound `eigenvalue_ge_polya_half`.
3. **Aizenman–Lieb Identity, Excess-Factor Bounds (`γ ≥ 0`), and Frank Minimization**:
   `rieszMean_aizenmanLieb`, `rieszMean_le_excess_weyl`, `countingLt_le_mul_rieszMean`, and
   `rieszMean_le_of_upper_order`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `MagneticDirichlet.semiclassicalConst2D`, `MagneticDirichlet.excessFactor`,
  `MagneticDirichlet.frankConst`, `MagneticDirichlet.le_frankConst_inv_mul_rpow`,
  `MagneticDirichlet.frankConst_self_add_one`.
* `MagneticDirichlet.rieszMean_berezin_one`,
  `MagneticDirichlet.sum_eigenvalue_ge_erdosLossVougalter`,
  `MagneticDirichlet.eigenvalue_ge_polya_half`.
* `MagneticDirichlet.rieszMean_aizenmanLieb`, `MagneticDirichlet.rieszMean_le_excess_weyl`,
  `MagneticDirichlet.countingLt_le_mul_rieszMean`, `MagneticDirichlet.rieszMean_le_of_upper_order`.

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MagneticDirichlet

/-! ### Section 1: Semiclassical Constants, Excess Factors, and Frank Constant -/

section Constants

/-- Two-dimensional semiclassical Weyl / Lieb–Thirring Riesz-mean constant
`L_{γ, 2} = 1 / (4 π (1 + γ))`. -/
def semiclassicalConst2D (γ : ℝ) : ℝ := 1 / (4 * Real.pi * (1 + γ))

theorem semiclassicalConst2D_def (γ : ℝ) :
    semiclassicalConst2D γ = 1 / (4 * Real.pi * (1 + γ)) := by
  unfold semiclassicalConst2D; rfl

theorem semiclassicalConst2D_pos {γ : ℝ} (hγ : 0 ≤ γ) : 0 < semiclassicalConst2D γ := by
  rw [semiclassicalConst2D_def]; have := Real.pi_pos; positivity

theorem semiclassicalConst2D_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ semiclassicalConst2D γ :=
  (semiclassicalConst2D_pos hγ).le

@[simp, grind =]
theorem semiclassicalConst2D_zero : semiclassicalConst2D 0 = 1 / (4 * Real.pi) := by
  rw [semiclassicalConst2D_def, add_zero, mul_one]

@[simp, grind =]
theorem semiclassicalConst2D_one : semiclassicalConst2D 1 = 1 / (8 * Real.pi) := by
  rw [semiclassicalConst2D_def]; ring

/-- Identification `semiclassicalConst2D γ = TauCeti.PDE.semiclassicalConst γ 2` for `γ ≥ 0`. -/
theorem semiclassicalConst2D_eq_semiclassicalConst {γ : ℝ} (hγ : 0 ≤ γ) :
    semiclassicalConst2D γ = TauCeti.PDE.semiclassicalConst γ 2 := by
  rw [semiclassicalConst2D_def, TauCeti.PDE.semiclassicalConst_def]
  have h1 : 0 < γ + 1 := by linarith
  have hG1 : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [show (4 * Real.pi) ^ ((2 : ℕ) / 2 : ℝ) = 4 * Real.pi by norm_num,
    show Real.Gamma (γ + 1 + ((2 : ℕ) : ℝ) / 2) = (γ + 1) * Real.Gamma (γ + 1) from by
      rw [Nat.cast_ofNat, div_self two_ne_zero]; exact Real.Gamma_add_one h1.ne']
  field_simp; ring

/-- Excess factor `E(γ)` in the Berezin–Li–Yau / Erdős–Loss–Vougalter upper bound:
`2` at `γ = 0`, `2 (γ / (γ + 1))^γ` for `0 < γ < 1`, and `1` for `γ ≥ 1`. -/
def excessFactor (γ : ℝ) : ℝ :=
  if γ = 0 then 2 else if γ < 1 then 2 * (γ / (γ + 1)) ^ γ else 1

theorem excessFactor_def (γ : ℝ) :
    excessFactor γ = if γ = 0 then 2 else if γ < 1 then 2 * (γ / (γ + 1)) ^ γ else 1 := by
  unfold excessFactor; rfl

@[simp, grind =]
theorem excessFactor_zero : excessFactor 0 = 2 := by
  rw [excessFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem excessFactor_of_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    excessFactor γ = 2 * (γ / (γ + 1)) ^ γ := by
  rw [excessFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hγ0.ne',
    ite_eq_left_iff.mpr fun h ↦ absurd hγ1 h]

theorem excessFactor_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) : excessFactor γ = 1 := by
  rw [excessFactor_def, ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith),
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hγ h)]

theorem excessFactor_pos {γ : ℝ} (hγ : 0 ≤ γ) : 0 < excessFactor γ := by
  rcases eq_or_lt_of_le hγ with rfl | hγ0
  · rw [excessFactor_zero]; norm_num
  · rcases lt_or_ge γ 1 with hγ1 | hγ1
    · rw [excessFactor_of_lt_one hγ0 hγ1]; positivity
    · rw [excessFactor_of_one_le hγ1]; exact one_pos

/-- Frank minimization constant `C_{α, β} = α^α β^{-β} (β - α)^{β - α}` for `0 < α < β`. -/
def frankConst (α β : ℝ) : ℝ := α ^ α * β ^ (-β) * (β - α) ^ (β - α)

theorem frankConst_def (α β : ℝ) :
    frankConst α β = α ^ α * β ^ (-β) * (β - α) ^ (β - α) := by
  unfold frankConst; rfl

theorem frankConst_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : 0 < frankConst α β := by
  rw [frankConst_def]; have := hα.trans hαβ; have := sub_pos.mpr hαβ; positivity

/-- Minimization inequality behind Frank's counting bound: for `0 < α < β` and `0 < lam < μ`,
`(frankConst α β)⁻¹ * lam ^ (β - α) ≤ (μ - lam) ^ (-α) * μ ^ β`. -/
theorem le_frankConst_inv_mul_rpow {α β lam μ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hlam : 0 < lam) (hlamμ : lam < μ) :
    (frankConst α β)⁻¹ * lam ^ (β - α) ≤ (μ - lam) ^ (-α) * μ ^ β := by
  have hβ := hα.trans hαβ; have hsub := sub_pos.mpr hαβ
  have hml := sub_pos.mpr hlamμ; have hμ := hlam.trans hlamμ
  have ham := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ α / β)
    (by positivity : 0 ≤ (β - α) / β) (by positivity : 0 ≤ (μ - lam) / α)
    (by positivity : 0 ≤ lam / (β - α)) (by field_simp [hβ.ne']; ring)
  rw [show α / β * ((μ - lam) / α) + (β - α) / β * (lam / (β - α)) = μ / β by
    field_simp [hα.ne', hβ.ne', hsub.ne']; ring] at ham
  have hpow := Real.rpow_le_rpow (by positivity) ham hβ.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ α hβ.ne',
    div_mul_cancel₀ (β - α) hβ.ne', Real.div_rpow hml.le hα.le,
    Real.div_rpow hlam.le hsub.le, Real.div_rpow hμ.le hβ.le, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hα α) (Real.rpow_pos_of_pos hsub (β - α)))
      (Real.rpow_pos_of_pos hβ β)] at hpow
  rw [frankConst_def, Real.rpow_neg hβ.le, Real.rpow_neg hml.le, inv_mul_eq_div, inv_mul_eq_div,
    div_le_div_iff₀ (by positivity : 0 < α ^ α * (β ^ β)⁻¹ * (β - α) ^ (β - α))
      (Real.rpow_pos_of_pos hml α),
    show lam ^ (β - α) * (μ - lam) ^ α = (μ - lam) ^ α * lam ^ (β - α) by ring,
    show μ ^ β * (α ^ α * (β ^ β)⁻¹ * (β - α) ^ (β - α)) =
      (μ ^ β * (α ^ α * (β - α) ^ (β - α))) * (β ^ β)⁻¹ by ring]
  exact (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hβ β)).mpr hpow

/-- Exact cancellation relating `excessFactor γ`, `frankConst γ (1 + γ)`, and
`semiclassicalConst2D γ` for `0 < γ < 1`. -/
theorem frankConst_self_add_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    excessFactor γ * (frankConst γ (1 + γ))⁻¹ * (semiclassicalConst2D γ / semiclassicalConst2D 0) =
      excessFactor 0 := by
  have h1γ : 0 < 1 + γ := by linarith
  have hγ1_pos : 0 < γ + 1 := by linarith
  have hg1 : γ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hγ0 γ).ne'
  have hg2 : (1 + γ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos h1γ γ).ne'
  have h1γ_ne : 1 + γ ≠ 0 := h1γ.ne'; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [excessFactor_of_lt_one hγ0 hγ1, excessFactor_zero, frankConst_def, semiclassicalConst2D_def,
    semiclassicalConst2D_zero, show 1 + γ - γ = 1 by ring, Real.one_rpow, mul_one,
    Real.rpow_neg h1γ.le, Real.div_rpow hγ0.le hγ1_pos.le, Real.rpow_add h1γ, Real.rpow_one,
    add_comm γ 1]
  field_simp

end Constants

/-! ### Section 2: Berezin–Li–Yau and Erdős–Loss–Vougalter `γ = 1` Upper Bound -/

section BerezinELV

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private def e2 : R2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma e2_mp : MeasurePreserving e2 volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma integrable_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma lintegral_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (hnn : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal hf (.of_forall hnn)).symm

private lemma norm_sq_lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : Lp ℂ 2 μ) : ‖w‖ ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner w w)]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [inner_self_eq_norm_sq])

private lemma sum_Icc_one_eq_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f (k - 1) = ∑ m ∈ Finset.range n, f m :=
  Finset.sum_bij (fun k _ ↦ k - 1)
    (fun _ hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩, by simp⟩)
    (fun _ _ ↦ rfl)

private lemma tendsto_lam_norm_sq_sub_energy {Ω : Opens R2} (B lam : ℝ) {u : FormDomain Ω B}
    {φ : ℕ → R2 → ℂ} {hφ : ∀ m, IsTestFunOn Ω (φ m)}
    (hlim : Tendsto (fun m ↦ ofTestFun B (φ m) (hφ m)) atTop (𝓝 u)) :
    Tendsto (fun m ↦ lam * ‖valueCLM Ω B (ofTestFun B (φ m) (hφ m))‖ ^ 2 -
        energy Ω B (ofTestFun B (φ m) (hφ m)))
      atTop (𝓝 (lam * ‖valueCLM Ω B u‖ ^ 2 - energy Ω B u)) := by
  simp_rw [energy_def]
  exact (tendsto_const_nhds.mul ((((valueCLM Ω B).continuous.norm.pow 2).tendsto u).comp
    hlim)).sub ((((magGradCLM Ω B).continuous.norm.pow 2).tendsto u).comp hlim)

private def extendAllL2 (Ω : Opens R2) :
    Lp ℂ 2 (volume.restrict (Ω : Set R2)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure R2) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) (Measure.restrict_univ :
      volume.restrict (Set.univ : Set R2) = volume)).toLinearIsometry.comp
    (TauCeti.extendByZeroLpₗᵢ ℂ volume Ω.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _))

private lemma coeFn_extendAllL2 {Ω : Opens R2} (f : Lp ℂ 2 (volume.restrict (Ω : Set R2))) :
    (extendAllL2 Ω f : R2 → ℂ) =ᵐ[volume] (Ω : Set R2).indicator f := by
  have h1 : (extendAllL2 Ω f : R2 → ℂ) =ᵐ[volume]
      ((TauCeti.extendByZeroLpₗᵢ ℂ volume Ω.isOpen.measurableSet.nullMeasurableSet
        (Set.subset_univ _) f :
        Lp ℂ 2 (volume.restrict (Set.univ : Set R2))) : R2 → ℂ) :=
    Eventually.of_forall (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ _)
  refine h1.trans ?_
  change ∀ᵐ x ∂volume, _; rw [ae_iff]
  exact (congrArg (fun m : Measure _ ↦ m _) Measure.restrict_univ.symm).trans
    (ae_iff.mp (TauCeti.coeFn_extendByZeroLpₗᵢ ℂ Ω.isOpen.measurableSet.nullMeasurableSet
      (Set.subset_univ _) f))

private lemma extendAllL2_toLp_of_isTestFunOn {Ω : Opens R2} {φ : R2 → ℂ} (hφ : IsTestFunOn Ω φ)
    (hmem : MemLp φ 2 volume) : extendAllL2 Ω ((hφ.memLp 2).toLp φ) = hmem.toLp φ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_extendAllL2 ((hφ.memLp 2).toLp φ), hmem.coeFn_toLp,
    (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).mp
      (hφ.memLp 2).coeFn_toLp] with x hx1 hx2 hx3
  rw [hx1, hx2]; by_cases hxΩ : x ∈ (Ω : Set R2)
  · simpa only [indicator_of_mem hxΩ] using hx3
  · rw [indicator_of_notMem hxΩ, hφ.eq_zero_of_notMem hxΩ]

private lemma contDiff_partialDeriv_self (j : Fin 2) {φ : R2 → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (partialDeriv j φ) :=
  (funext (partialDeriv_def j φ) : partialDeriv j φ = _).symm ▸
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma hasCompactSupport_partialDeriv_self (j : Fin 2) {φ : R2 → ℂ}
    (hc : HasCompactSupport φ) : HasCompactSupport (partialDeriv j φ) :=
  HasCompactSupport.of_support_subset_isCompact hc ((subset_tsupport _).trans (closure_minimal
    (fun _ hx ↦ by_contra fun hn ↦ mem_support.mp hx
      (by simp [partialDeriv_def, (notMem_tsupport_iff_eventuallyEq.mp hn).fderiv_eq]))
    (isClosed_tsupport φ)))

private lemma bochnerFourier_partialDeriv_eq (j : Fin 2) {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (ξ : R2) :
    bochnerFourier (partialDeriv j φ) ξ = Complex.I * (ξ j : ℂ) * bochnerFourier φ ξ := by
  rw [bochnerFourier_def, bochnerFourier_def, finrank_euclideanSpace_fin]
  let e : R2 → ℂ := fun x ↦ Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)
  have he_cd : ContDiff ℝ ∞ e :=
    (funext fun x ↦ by simp [e, real_inner_comm] : e = fun x ↦
      Complex.exp (-(Complex.ofRealCLM ((innerSL ℝ ξ) x)) * Complex.I)).symm ▸
      (Complex.contDiff_exp (n := ∞)).comp (((Complex.ofRealCLM.contDiff (n := ∞)).comp
        ((innerSL ℝ ξ).contDiff (n := ∞))).neg.mul (contDiff_const (c := Complex.I)))
  have he_fd (x) : fderiv ℝ e x (EuclideanSpace.single j 1) = -Complex.I * (ξ j : ℂ) * e x := by
    have h0 : (fun y : R2 ↦ -(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) =
        fun y ↦ (-Complex.I) * (Complex.ofRealCLM ((innerSL ℝ ξ) y)) := by
      ext y; simp [real_inner_comm]; ring
    have hd : HasFDerivAt (fun y : R2 ↦ -(⟪y, ξ⟫_ℝ : ℂ) * Complex.I)
        ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ))) x := by
      rw [h0]
      exact ((Complex.ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt (x := x)).const_mul (-Complex.I)
    have hinn : ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ξ j := by
      fin_cases j <;> simp [PiLp.inner_apply]
    change fderiv ℝ (Complex.exp ∘ fun y ↦ -(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) x _ = _
    rw [((Complex.hasDerivAt_exp _).comp_hasFDerivAt x hd).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Complex.ofRealCLM_apply, hinn, smul_eq_mul]
    dsimp only [e]; ring
  have heφ : Integrable (fun x ↦ e x * φ x) volume :=
    (he_cd.continuous.mul hφ_cd.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left
  have hedφ : Integrable (fun x ↦ e x * fderiv ℝ φ x (EuclideanSpace.single j 1)) volume := by
    simp_rw [← partialDeriv_def]
    exact (he_cd.continuous.mul (contDiff_partialDeriv_self j hφ_cd).continuous
      ).integrable_of_hasCompactSupport (hasCompactSupport_partialDeriv_self j hφ_cs).mul_left
  have hdeφ : Integrable (fun x ↦ fderiv ℝ e x (EuclideanSpace.single j 1) * φ x) volume := by
    simp_rw [he_fd]; exact (heφ.const_mul (-Complex.I * (ξ j : ℂ))).congr
      (.of_forall fun x ↦ by ring)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hdeφ hedφ heφ
    (fun x _ ↦ he_cd.differentiable (by simp) x) (fun x _ ↦ hφ_cd.differentiable (by simp) x)
  simp_rw [he_fd, ← partialDeriv_def] at hibp
  have hpull : (∫ x, (-Complex.I * (ξ j : ℂ) * e x) * φ x) =
      (-Complex.I * (ξ j : ℂ)) * ∫ x, e x * φ x := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  change (2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) • (∫ x, e x * partialDeriv j φ x) =
    Complex.I * (ξ j : ℂ) * (((2 * Real.pi) ^ (-((2 : ℕ) : ℝ) / 2) : ℝ) • ∫ x, e x * φ x)
  rw [hibp, hpull, Complex.real_smul, Complex.real_smul]; ring

private lemma norm_sq_toLp_of_isTestFunOn {Ω : Opens R2} {φ : R2 → ℂ} (hφ : IsTestFunOn Ω φ) :
    ‖(hφ.memLp 2).toLp φ‖ ^ 2 = ∫ x : R2, ‖φ x‖ ^ 2 := by
  rw [norm_sq_lp_eq_integral, setIntegral_congr_ae Ω.isOpen.measurableSet
    (((ae_restrict_iff' Ω.isOpen.measurableSet).mp (hφ.memLp 2).coeFn_toLp).mono
      fun x hx hxΩ ↦ by rw [hx hxΩ])]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hφ.eq_zero_of_notMem hx]

private lemma integrable_bochnerFourier_sq_partialDeriv {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (j : Fin 2) :
    Integrable (fun ξ : R2 ↦ ‖ξ j‖ ^ 2 * ‖bochnerFourier φ ξ‖ ^ 2) volume := by
  have hc := (contDiff_partialDeriv_self j hφ_cd).continuous
  have hcs := hasCompactSupport_partialDeriv_self j hφ_cs
  refine (integrable_norm_sq ((hc.integrable_of_hasCompactSupport (μ := volume) hcs
    ).memLp_bochnerFourier_two (hc.memLp_of_hasCompactSupport hcs))).congr (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [bochnerFourier_partialDeriv_eq j hφ_cd hφ_cs ξ, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, mul_pow]

private lemma energy_zero_ofTestFun_bochnerFourier {Ω : Opens R2} {φ : R2 → ℂ}
    (hφ : IsTestFunOn Ω φ) :
    energy Ω 0 (ofTestFun 0 φ hφ) = ∫ ξ : R2, ‖ξ‖ ^ 2 * ‖bochnerFourier φ ξ‖ ^ 2 ∧
    ‖valueCLM Ω 0 (ofTestFun 0 φ hφ)‖ ^ 2 = ∫ ξ : R2, ‖bochnerFourier φ ξ‖ ^ 2 := by
  obtain ⟨hφ_cd, hφ_cs, hφ_ts⟩ := isTestFunOn_iff.mp hφ
  refine ⟨?_, by rw [valueCLM_ofTestFun, norm_sq_toLp_of_isTestFunOn hφ,
    ← (hφ_cd.continuous.integrable_of_hasCompactSupport hφ_cs).integral_norm_sq_bochnerFourier_eq
      (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs)]⟩
  rw [energy_ofTestFun]
  simp_rw [show ∀ x, ‖magGrad 0 φ x‖ ^ 2 = ∑ j : Fin 2, ‖partialDeriv j φ x‖ ^ 2 from fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [magGrad_apply]]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [partialDeriv_def, (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hφ_ts h)).fderiv_eq],
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ integrable_norm_sq
      ((contDiff_partialDeriv_self j hφ_cd).continuous.memLp_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_partialDeriv_self j hφ_cs))]
  simp_rw [show ∀ j : Fin 2, ∫ x : R2, ‖partialDeriv j φ x‖ ^ 2 =
      ∫ ξ : R2, ‖ξ j‖ ^ 2 * ‖bochnerFourier φ ξ‖ ^ 2 from fun j ↦ by
    have hc := (contDiff_partialDeriv_self j hφ_cd).continuous
    have hcs := hasCompactSupport_partialDeriv_self j hφ_cs
    rw [← (hc.integrable_of_hasCompactSupport (μ := volume) hcs
      ).integral_norm_sq_bochnerFourier_eq (hc.memLp_of_hasCompactSupport hcs)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by
      dsimp only; rw [bochnerFourier_partialDeriv_eq j hφ_cd hφ_cs ξ, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, mul_pow])]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
    integrable_bochnerFourier_sq_partialDeriv hφ_cd hφ_cs j]
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    dsimp only; rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2])

private lemma integrable_ball_sub_mul_norm_sq {lam : ℝ} (hlam : 0 < lam)
    (w : Lp ℂ 2 (volume : Measure R2)) :
    IntegrableOn (fun ξ : R2 ↦ (lam - ‖ξ‖ ^ 2) * ‖w ξ‖ ^ 2) (ball 0 (Real.sqrt lam)) volume := by
  refine (integrable_norm_sq (Lp.memLp w)).restrict.bdd_mul (c := lam)
    (continuous_const.sub (continuous_norm.pow 2)).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_ball fun ξ hξ ↦ ?_)
  rw [mem_ball, dist_zero_right] at hξ
  have hsq : ‖ξ‖ ^ 2 ≤ lam := (Real.sq_sqrt hlam.le).symm ▸ by gcongr
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsq)]; linarith [sq_nonneg ‖ξ‖]

private lemma weighted_ball_tendsto_le {w : ℕ → Lp ℂ 2 (volume : Measure R2)}
    {w₀ : Lp ℂ 2 (volume : Measure R2)} (hw : Tendsto w atTop (𝓝 w₀)) {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) {lam : ℝ} (hlam : 0 < lam)
    (hle : ∀ k, a k ≤ ∫ ξ in ball (0 : R2) (Real.sqrt lam), (lam - ‖ξ‖ ^ 2) * ‖w k ξ‖ ^ 2) :
    a₀ ≤ ∫ ξ in ball (0 : R2) (Real.sqrt lam), (lam - ‖ξ‖ ^ 2) * ‖w₀ ξ‖ ^ 2 := by
  let S := ball (0 : R2) (Real.sqrt lam); let Iu := ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ‖w₀ ξ‖ ^ 2
  have hTlim : Tendsto (fun k ↦ ‖w k - w₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, sq, mul_zero] using (hw.sub_const w₀).norm.pow 2
  have hδ (δ : ℝ) (hδ0 : 0 < δ) : a₀ ≤ (1 + δ) * Iu := by
    have hpt (k : ℕ) : δ * a k ≤ δ * (1 + δ) * Iu + (1 + δ) * lam * ‖w k - w₀‖ ^ 2 := by
      let d := w k - w₀
      have hw_le : ∫ ξ in S, δ * ((lam - ‖ξ‖ ^ 2) * ‖w k ξ‖ ^ 2) ≤
          ∫ ξ in S, (δ * (1 + δ) * ((lam - ‖ξ‖ ^ 2) * ‖w₀ ξ‖ ^ 2) +
            (1 + δ) * lam * ‖d ξ‖ ^ 2) := by
        refine setIntegral_mono_ae_restrict ((integrable_ball_sub_mul_norm_sq hlam (w k)).const_mul
          δ) (((integrable_ball_sub_mul_norm_sq hlam w₀).const_mul _).add
            ((integrable_norm_sq (Lp.memLp d)).restrict.const_mul _)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae (Lp.coeFn_sub (w k) w₀)] with ξ hξ hdξ
        have hball : ‖ξ‖ < Real.sqrt lam := by simpa [S, mem_ball, dist_zero_right] using hξ
        have hsq : ‖ξ‖ ^ 2 ≤ lam := (Real.sq_sqrt hlam.le).symm ▸ by gcongr
        have htri : ‖w k ξ‖ ≤ ‖w₀ ξ‖ + ‖d ξ‖ := by
          have hd : d ξ = w k ξ - w₀ ξ := by simpa [d] using hdξ
          rw [hd]; simpa only [add_sub_cancel] using norm_add_le (w₀ ξ) (w k ξ - w₀ ξ)
        have hquad : δ * ‖w k ξ‖ ^ 2 ≤ δ * (1 + δ) * ‖w₀ ξ‖ ^ 2 + (1 + δ) * ‖d ξ‖ ^ 2 := by
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
            sq_nonneg (δ * ‖w₀ ξ‖ - ‖d ξ‖), hδ0.le]
        nlinarith [mul_le_mul_of_nonneg_left hquad (sub_nonneg.mpr hsq),
          mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖ξ‖] : lam - ‖ξ‖ ^ 2 ≤ lam)
            (mul_nonneg (by linarith : 0 ≤ 1 + δ) (sq_nonneg ‖d ξ‖))]
      rw [integral_const_mul, integral_add ((integrable_ball_sub_mul_norm_sq hlam w₀).const_mul _)
        ((integrable_norm_sq (Lp.memLp d)).restrict.const_mul _),
        integral_const_mul, integral_const_mul] at hw_le
      have hd_le : ∫ ξ in S, ‖d ξ‖ ^ 2 ≤ ‖d‖ ^ 2 := by
        rw [norm_sq_lp_eq_integral d]
        exact setIntegral_le_integral (integrable_norm_sq (Lp.memLp d))
          (.of_forall fun _ ↦ sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hle k) hδ0.le).trans (hw_le.trans (by gcongr))
    have hδa := le_of_tendsto_of_tendsto (ha.const_mul δ) (by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := δ * (1 + δ) * Iu)).add
        ((tendsto_const_nhds (x := (1 + δ) * lam)).mul hTlim)) (Eventually.of_forall hpt)
    have := mul_le_mul_of_nonneg_left hδa (inv_nonneg.mpr hδ0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hδ0.ne', one_mul,
      show δ⁻¹ * (δ * (1 + δ) * Iu) = (δ⁻¹ * δ) * ((1 + δ) * Iu) by ring,
      inv_mul_cancel₀ hδ0.ne', one_mul] at this
  have hlim : Tendsto (fun k : ℕ ↦ (1 + ((k : ℝ) + 1)⁻¹) * Iu) atTop (𝓝 Iu) := by
    simpa only [Function.comp_apply, add_zero, one_mul, Nat.cast_add, Nat.cast_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))).mul_const Iu
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ by simpa using hδ _ (by positivity))

private lemma lam_norm_sq_sub_energy_zero_le {Ω : Opens R2} {lam : ℝ} (hlam : 0 < lam)
    (u : FormDomain Ω 0) :
    lam * ‖valueCLM Ω 0 u‖ ^ 2 - energy Ω 0 u ≤ ∫ ξ in ball (0 : R2) (Real.sqrt lam),
      (lam - ‖ξ‖ ^ 2) *
        ‖Lp.bochnerPlancherelEquivEuclideanSpace ℂ 2 (extendAllL2 Ω (valueCLM Ω 0 u)) ξ‖ ^ 2 := by
  let S := ball (0 : R2) (Real.sqrt lam)
  let Fop : FormDomain Ω 0 →L[ℂ] Lp ℂ 2 (volume : Measure R2) :=
    (Lp.bochnerPlancherelEquivEuclideanSpace ℂ 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((extendAllL2 Ω).toContinuousLinearMap.comp (valueCLM Ω 0))
  have htest (φ : R2 → ℂ) (hφ : IsTestFunOn Ω φ) :
      lam * ‖valueCLM Ω 0 (ofTestFun 0 φ hφ)‖ ^ 2 - energy Ω 0 (ofTestFun 0 φ hφ) ≤
        ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ‖Fop (ofTestFun 0 φ hφ) ξ‖ ^ 2 := by
    obtain ⟨hφ_cd, hφ_cs, _⟩ := isTestFunOn_iff.mp hφ
    obtain ⟨hEn, hVal⟩ := energy_zero_ofTestFun_bochnerFourier hφ
    have hφ_int := hφ_cd.continuous.integrable_of_hasCompactSupport (μ := volume) hφ_cs
    have hφ_mem : MemLp φ 2 volume :=
      hφ_cd.continuous.memLp_of_hasCompactSupport (μ := volume) hφ_cs
    have h1 := integrable_norm_sq (hφ_int.memLp_bochnerFourier_two hφ_mem)
    have h2 : Integrable (fun ξ : R2 ↦ ‖ξ‖ ^ 2 * ‖bochnerFourier φ ξ‖ ^ 2) volume :=
      ((integrable_bochnerFourier_sq_partialDeriv hφ_cd hφ_cs 0).add
        (integrable_bochnerFourier_sq_partialDeriv hφ_cd hφ_cs 1)).congr (.of_forall fun ξ ↦ by
        dsimp only [Pi.add_apply]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; ring)
    have hdiff : Integrable (fun ξ : R2 ↦ (lam - ‖ξ‖ ^ 2) * ‖bochnerFourier φ ξ‖ ^ 2) volume :=
      ((h1.const_mul lam).sub h2).congr (.of_forall fun ξ ↦ by simp only [Pi.sub_apply]; ring)
    rw [hVal, hEn, ← integral_const_mul, ← integral_sub (h1.const_mul lam) h2,
      show ∫ ξ, (lam * ‖bochnerFourier φ ξ‖ ^ 2 - ‖ξ‖ ^ 2 * ‖bochnerFourier φ ξ‖ ^ 2) =
        ∫ ξ, (lam - ‖ξ‖ ^ 2) * ‖bochnerFourier φ ξ‖ ^ 2 from
        integral_congr_ae (.of_forall fun ξ ↦ by ring),
      ← integral_add_compl (s := S) measurableSet_ball hdiff]
    have hcompl : ∫ ξ in Sᶜ, (lam - ‖ξ‖ ^ 2) * ‖bochnerFourier φ ξ‖ ^ 2 ≤ 0 :=
      setIntegral_nonpos measurableSet_ball.compl fun ξ hξ ↦ mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((Real.sq_sqrt hlam.le).symm ▸ by
          gcongr; exact by simpa [S, mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hξ))
        (sq_nonneg _)
    have hball : ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ‖bochnerFourier φ ξ‖ ^ 2 =
        ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ‖Fop (ofTestFun 0 φ hφ) ξ‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      have hae : (Fop (ofTestFun 0 φ hφ) : R2 → ℂ) =ᵐ[volume] bochnerFourier φ := by
        dsimp only [Fop, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
        rw [valueCLM_ofTestFun, extendAllL2_toLp_of_isTestFunOn hφ hφ_mem]
        exact hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ_mem
      filter_upwards [hae] with ξ hξ _; rw [hξ]
    linarith
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto u
  exact weighted_ball_tendsto_le ((Fop.continuous.tendsto u).comp hlim)
    (tendsto_lam_norm_sq_sub_energy 0 lam hlim) hlam fun k ↦ htest (φ k) (hφ k)

private lemma integral_ball_sub_norm_sq {lam : ℝ} (hlam : 0 < lam) :
    ∫ ξ in ball (0 : R2) (Real.sqrt lam), (lam - ‖ξ‖ ^ 2) = Real.pi / 2 * lam ^ 2 := by
  have hnsq (ξ : R2) : ‖ξ‖ ^ 2 = (e2 ξ).1 ^ 2 + (e2 ξ).2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    rfl
  let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 ^ 2 + p.2 ^ 2 < lam then lam - (p.1 ^ 2 + p.2 ^ 2) else 0
  have heq : ∫ ξ in ball (0 : R2) (Real.sqrt lam), (lam - ‖ξ‖ ^ 2) = ∫ p : ℝ × ℝ, f p := by
    rw [← integral_indicator measurableSet_ball, ← e2_mp.integral_comp']
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have hiff : ξ ∈ ball (0 : R2) (Real.sqrt lam) ↔ (e2 ξ).1 ^ 2 + (e2 ξ).2 ^ 2 < lam := by
      rw [mem_ball, dist_zero_right, ← hnsq ξ]
      exact ⟨fun h ↦ (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero).trans_eq
        (Real.sq_sqrt hlam.le), fun h ↦ by
        rw [← Real.sqrt_sq (norm_nonneg ξ)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h⟩
    by_cases h : ξ ∈ ball (0 : R2) (Real.sqrt lam)
    · rw [indicator_of_mem h]; dsimp only [f]; rw [ite_eq_left (hiff.mp h), hnsq]
    · rw [indicator_of_notMem h]; dsimp only [f]; rw [ite_eq_right (mt hiff.mpr h)]
  have hpol : ∀ p ∈ polarCoord.target,
      p.1 • f (polarCoord.symm p) = if p.1 < Real.sqrt lam then p.1 * (lam - p.1 ^ 2) else 0 :=
    fun p hp ↦ by
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc _ = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hiff : p.1 ^ 2 < lam ↔ p.1 < Real.sqrt lam :=
        ⟨fun h ↦ by rw [← Real.sqrt_sq hp.1.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h,
         fun h ↦ (pow_lt_pow_left₀ h hp.1.le two_ne_zero).trans_eq (Real.sq_sqrt hlam.le)⟩
      simp only [f, polarCoord_symm_apply, smul_eq_mul, hsq, hiff]; split_ifs <;> ring
  rw [heq, ← integral_comp_polarCoord_symm f,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hpol,
    show (fun p : ℝ × ℝ ↦ if p.1 < Real.sqrt lam then p.1 * (lam - p.1 ^ 2) else 0) =
      fun p ↦ (if p.1 < Real.sqrt lam then p.1 * (lam - p.1 ^ 2) else 0) * (1 : ℝ) from
      funext fun p ↦ (mul_one _).symm, polarCoord_target, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
    setIntegral_prod_mul (fun r : ℝ ↦ if r < Real.sqrt lam then r * (lam - r ^ 2) else 0)
      (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) (Ioo (-Real.pi) Real.pi),
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 (Real.sqrt lam) ∪ Ici (Real.sqrt lam) := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun h0 ↦ (lt_or_ge r (Real.sqrt lam)).elim (fun h ↦ Or.inl ⟨h0, h⟩) Or.inr,
      fun h ↦ h.elim And.left ((Real.sqrt_pos.mpr hlam).trans_le)⟩
  have h1 : IntegrableOn (fun r : ℝ ↦ if r < Real.sqrt lam then r * (lam - r ^ 2) else 0)
      (Ioo 0 (Real.sqrt lam)) volume :=
    ((by fun_prop : ContinuousOn (fun r : ℝ ↦ r * (lam - r ^ 2))
      (Icc 0 (Real.sqrt lam))).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr ↦ (ite_eq_left hr.2).symm) measurableSet_Ioo
  have h2 : IntegrableOn (fun r : ℝ ↦ if r < Real.sqrt lam then r * (lam - r ^ 2) else 0)
      (Ici (Real.sqrt lam)) volume :=
    integrableOn_zero.congr_fun (fun r hr ↦ (ite_eq_right (not_lt.mpr hr)).symm) measurableSet_Ici
  have hr : ∫ r in Ioi (0 : ℝ), (if r < Real.sqrt lam then r * (lam - r ^ 2) else 0) =
      lam ^ 2 / 4 := by
    have hzero : ∫ r in Ici (Real.sqrt lam),
        (if r < Real.sqrt lam then r * (lam - r ^ 2) else 0) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ite_eq_right (not_lt.mpr hr)
    rw [hsplit, setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ absurd h1.2 (not_lt.mpr h2)
        : Disjoint (Ioo 0 (Real.sqrt lam)) (Ici (Real.sqrt lam))) measurableSet_Ici h1 h2,
      hzero, add_zero,
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ite_eq_left hr.2,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (Real.sqrt_nonneg lam),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ((((hasDerivAt_pow 2 x).const_mul
        lam).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun r ↦ r * (lam - r ^ 2)).intervalIntegrable 0 _)]
    have hsq := Real.sq_sqrt hlam.le
    have h4 : Real.sqrt lam ^ 4 = lam ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq]
    simp only [Pi.sub_apply]; rw [hsq, h4]; ring
  rw [hr]; ring

private lemma lam_sub_eigenvalue_eq {Ω : Opens R2} (B lam : ℝ)
    {basis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ω : Set R2)))}
    {eigvec : ℕ → FormDomain Ω B} (hval : ∀ m, valueCLM Ω B (eigvec m) = basis m)
    (heig : ∀ m v, energyForm Ω B (eigvec m) v =
      (eigenvalue Ω B (m + 1) : ℂ) * ⟪valueCLM Ω B (eigvec m), valueCLM Ω B v⟫_ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    lam - eigenvalue Ω B k =
      lam * ‖valueCLM Ω B (eigvec (k - 1))‖ ^ 2 - energy Ω B (eigvec (k - 1)) := by
  have hin : ⟪basis (k - 1), basis (k - 1)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, basis.orthonormal.1 (k - 1)]; norm_num
  have h1 := congrArg Complex.re (heig (k - 1) (eigvec (k - 1)))
  rw [energyForm_self_eq_energy, Complex.ofReal_re, hval (k - 1), hin, mul_one,
    Nat.sub_add_cancel hk, Complex.ofReal_re] at h1
  rw [hval (k - 1), basis.orthonormal.1 (k - 1), one_pow, mul_one, h1]

private lemma rieszMean_berezin_one_zero {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hfin : volume (Ω : Set R2) ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) :
    rieszMean Ω 0 1 lam ≤ semiclassicalConst2D 1 * volume.real (Ω : Set R2) * lam ^ 2 := by
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := exists_magnetic_hilbertBasis hne hfin 0
  set n : ℕ := countingLt Ω 0 lam; let S := ball (0 : R2) (Real.sqrt lam)
  let bhat : ℕ → Lp ℂ 2 (volume : Measure R2) := fun m ↦
    Lp.bochnerPlancherelEquivEuclideanSpace ℂ 2 (extendAllL2 Ω (basis m))
  rw [rieszMean_eq_finsetSum Ω 0 one_pos (finite_setOf_eigenvalue_lt hne hfin 0 lam)]
  simp_rw [Real.rpow_one]
  rw [Finset.sum_congr rfl fun k hk ↦
    lam_sub_eigenvalue_eq 0 lam hval heig (Finset.mem_Icc.mp hk).1]
  have hle_sum : ∑ k ∈ Finset.Icc 1 n,
      (lam * ‖valueCLM Ω 0 (eigvec (k - 1))‖ ^ 2 - energy Ω 0 (eigvec (k - 1))) ≤
      ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ∑ k ∈ Finset.Icc 1 n, ‖bhat (k - 1) ξ‖ ^ 2 := by
    have hle_k (k : ℕ) :
        lam * ‖valueCLM Ω 0 (eigvec (k - 1))‖ ^ 2 - energy Ω 0 (eigvec (k - 1)) ≤
          ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ‖bhat (k - 1) ξ‖ ^ 2 :=
      (lam_norm_sq_sub_energy_zero_le hlam (eigvec (k - 1))).trans_eq <|
        setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ by dsimp only [bhat]; rw [hval (k - 1)]
    have h1 : ∑ k ∈ Finset.Icc 1 n,
        (lam * ‖valueCLM Ω 0 (eigvec (k - 1))‖ ^ 2 - energy Ω 0 (eigvec (k - 1))) ≤
        ∑ k ∈ Finset.Icc 1 n, ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ‖bhat (k - 1) ξ‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ hle_k k
    rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦
      integrable_ball_sub_mul_norm_sq hlam (bhat (k - 1))] at h1
    exact h1.trans_eq (setIntegral_congr_fun measurableSet_ball fun ξ _ ↦
      (Finset.mul_sum (Finset.Icc 1 n) (fun k ↦ ‖bhat (k - 1) ξ‖ ^ 2) (lam - ‖ξ‖ ^ 2)).symm)
  have hbessel : ∀ᵐ ξ ∂volume, ∑ k ∈ Finset.Icc 1 n, ‖bhat (k - 1) ξ‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ ^ 2 * volume.real (Ω : Set R2) := by
    have : IsFiniteMeasure (volume.restrict (Ω : Set R2)) := ⟨by simp [hfin.lt_top]⟩
    have hae_m (m : ℕ) (_ : m ∈ Finset.Icc 1 n) : (bhat (m - 1) : R2 → ℂ) =ᵐ[volume]
        bochnerFourier ((Ω : Set R2).indicator (basis (m - 1))) := by
      have hm := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
        (Lp.memLp (basis (m - 1)))
      have hi := (integrable_indicator_iff Ω.isOpen.measurableSet).mpr
        ((Lp.memLp (basis (m - 1))).integrable one_le_two)
      have hlp : extendAllL2 Ω (basis (m - 1)) = hm.toLp _ :=
        Lp.ext <| (coeFn_extendAllL2 _).trans hm.coeFn_toLp.symm
      simpa only [bhat, hlp] using hi.coeFn_bochnerPlancherelEquiv_toLp hm
    filter_upwards [(ae_ball_iff (Finset.Icc 1 n).countable_toSet).mpr hae_m] with ξ hξ
    have he_mem : MemLp (fun x : R2 ↦ Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) 2
        (volume.restrict (Ω : Set R2)) := MemLp.of_bound (Continuous.aestronglyMeasurable
      (by fun_prop)) 1 (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x _ ↦
        (Complex.norm_exp_ofReal_mul_I _).le)
    let eξ := he_mem.toLp _
    have hcoeff (m : ℕ) : bochnerFourier ((Ω : Set R2).indicator (basis m)) ξ =
        ((2 * Real.pi)⁻¹ : ℂ) * ⟪eξ, basis m⟫_ℂ := by
      rw [bochnerFourier_def, finrank_euclideanSpace_fin,
        show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num,
        Real.rpow_neg_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat]; congr 1
      rw [L2.inner_def, ← integral_indicator Ω.isOpen.measurableSet]; refine integral_congr_ae ?_
      filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq
        Ω.isOpen.measurableSet).mp he_mem.coeFn_toLp] with x hx
      by_cases hxΩ : x ∈ (Ω : Set R2)
      · have hx' : eξ x = Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) := by
          simpa [indicator_of_mem hxΩ] using hx
        rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ, hx', RCLike.inner_apply,
          ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, smul_eq_mul, mul_comm]
        congr 2; ring
      · simp [indicator_of_notMem hxΩ]
    have hnorm_e : ‖eξ‖ ^ 2 = volume.real (Ω : Set R2) := by
      rw [norm_sq_lp_eq_integral eξ, show ∫ x in (Ω : Set R2), ‖eξ x‖ ^ 2 =
          ∫ x in (Ω : Set R2), (1 : ℝ) from setIntegral_congr_ae Ω.isOpen.measurableSet
          (((ae_restrict_iff' Ω.isOpen.measurableSet).mp he_mem.coeFn_toLp).mono fun x hx hxΩ ↦ by
            rw [hx hxΩ, Complex.norm_exp_ofReal_mul_I, one_pow]),
        setIntegral_const, smul_eq_mul, mul_one]
    have hb1 : ∑ k ∈ Finset.Icc 1 n, ‖bhat (k - 1) ξ‖ ^ 2 =
        (2 * Real.pi)⁻¹ ^ 2 * ∑ m ∈ Finset.range n, ‖⟪basis m, eξ⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hξ k hk, hcoeff (k - 1)],
        sum_Icc_one_eq_range (fun m ↦ ‖((2 * Real.pi)⁻¹ : ℂ) * ⟪eξ, basis m⟫_ℂ‖ ^ 2) n,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, mul_pow, norm_inner_symm]
    rw [hb1, ← hnorm_e]
    exact mul_le_mul_of_nonneg_left (basis.orthonormal.sum_inner_products_le eξ) (sq_nonneg _)
  have hmono_int : ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ∑ k ∈ Finset.Icc 1 n, ‖bhat (k - 1) ξ‖ ^ 2 ≤
      ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ((2 * Real.pi)⁻¹ ^ 2 * volume.real (Ω : Set R2)) := by
    refine setIntegral_mono_ae_restrict ((MeasureTheory.integrable_finsetSum (Finset.Icc 1 n)
        fun k _ ↦ integrable_ball_sub_mul_norm_sq hlam _).congr (.of_forall fun ξ ↦
        (Finset.mul_sum _ _ _).symm))
      (((by fun_prop : Continuous fun ξ : R2 ↦ (lam - ‖ξ‖ ^ 2) *
        ((2 * Real.pi)⁻¹ ^ 2 * volume.real (Ω : Set R2))).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : R2) (Real.sqrt lam))).mono_set ball_subset_closedBall) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hbessel] with ξ hξ hle
    have hball : ‖ξ‖ < Real.sqrt lam := by simpa [S, mem_ball, dist_zero_right] using hξ
    exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ((Real.sq_sqrt hlam.le).symm ▸ by gcongr))
  calc _ ≤ ∫ ξ in S, (lam - ‖ξ‖ ^ 2) * ∑ k ∈ Finset.Icc 1 n, ‖bhat (k - 1) ξ‖ ^ 2 := hle_sum
    _ ≤ (Real.pi / 2 * lam ^ 2) * ((2 * Real.pi)⁻¹ ^ 2 * volume.real (Ω : Set R2)) :=
        hmono_int.trans_eq (by rw [integral_mul_const, integral_ball_sub_norm_sq hlam])
    _ = semiclassicalConst2D 1 * volume.real (Ω : Set R2) * lam ^ 2 := by
        rw [semiclassicalConst2D_one]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp; ring


/-- **Berezin–Li–Yau / Erdős–Loss–Vougalter `γ = 1` upper bound** for every finite-measure open
set `Ω ⊆ ℝ²`, every constant magnetic field `B ∈ ℝ`, and every threshold `lam ≥ 0`. -/
theorem rieszMean_berezin_one {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (B : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    rieszMean Ω B 1 lam ≤
      semiclassicalConst2D 1 * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ 2 := by
  have := semiclassicalConst2D_nonneg zero_le_one
  rcases (Ω : Set R2).eq_empty_or_nonempty with hemp | hne
  · have hbot : Ω = ⊥ := Opens.ext hemp; subst hbot; rw [rieszMean_bot]; positivity
  · rcases hlam.eq_or_lt with rfl | hlam_pos
    · rw [rieszMean_eq_zero_of_nonpos _ _ _ le_rfl]; positivity
    · rcases lt_trichotomy B 0 with hB | rfl | hB
      · rw [semiclassicalConst2D_one]
        exact rieszMean_berezin_one_of_neg hfin hB hlam
      · exact rieszMean_berezin_one_zero hne hfin hlam_pos
      · rw [semiclassicalConst2D_one]
        exact rieszMean_berezin_one_of_pos hfin hB hlam

/-- **Erdős–Loss–Vougalter eigenvalue sum lower bound** obtained by Legendre transform of
`rieszMean_berezin_one`: `∑_{k = 1}^n λ_k(Ω, B) ≥ 2 π n² / |Ω|`. -/
theorem sum_eigenvalue_ge_erdosLossVougalter {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) (n : ℕ) :
    2 * Real.pi * (n : ℝ) ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤
      ∑ k ∈ Finset.Icc 1 n, eigenvalue Ω B k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hV : 0 < volume.real (Ω : Set R2) :=
      ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
    let lam : ℝ := 4 * Real.pi * (n : ℝ) / volume.real (Ω : Set R2)
    have hR := rieszMean_berezin_one hfin B (by positivity : 0 ≤ lam)
    rw [rieszMean_eq_finsetSum Ω B one_pos (finite_setOf_eigenvalue_lt hne hfin B lam)] at hR
    simp_rw [Real.rpow_one] at hR; set N := countingLt Ω B lam
    have hsum_le : ∑ k ∈ Finset.Icc 1 n, (lam - eigenvalue Ω B k) ≤
        ∑ k ∈ Finset.Icc 1 N, (lam - eigenvalue Ω B k) := by
      rcases le_or_gt n N with hnN | hNn
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN)
          fun k hk _ ↦ sub_nonneg.mpr ((eigenvalue_lt_iff_le_countingLt hne hfin B lam
            (Finset.mem_Icc.mp hk).1).mpr (Finset.mem_Icc.mp hk).2).le
      · rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl,
          ← Finset.sum_Ico_consecutive (fun k ↦ lam - eigenvalue Ω B k)
            (by omega : 1 ≤ N + 1) (by omega : N + 1 ≤ n + 1),
          show Finset.Ico 1 (N + 1) = Finset.Icc 1 N from rfl]
        have htail : ∑ k ∈ Finset.Ico (N + 1) (n + 1), (lam - eigenvalue Ω B k) ≤ 0 :=
          Finset.sum_nonpos fun k hk ↦ sub_nonpos.mpr ((le_eigenvalue_iff_countingLt_lt hne hfin B
            lam (by have := Finset.mem_Ico.mp hk; omega)).mpr (by
              have := Finset.mem_Ico.mp hk; omega))
        linarith
    have hlow : (n : ℝ) * lam - ∑ k ∈ Finset.Icc 1 n, eigenvalue Ω B k =
        ∑ k ∈ Finset.Icc 1 n, (lam - eigenvalue Ω B k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hcomb := hlow.symm ▸ hsum_le.trans hR; rw [semiclassicalConst2D_one] at hcomb
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; have hV_ne : volume.real (Ω : Set R2) ≠ 0 := hV.ne'
    linarith [show (n : ℝ) * lam - 1 / (8 * Real.pi) * volume.real (Ω : Set R2) * lam ^ 2 =
      2 * Real.pi * (n : ℝ) ^ 2 / volume.real (Ω : Set R2) by dsimp only [lam]; field_simp; ring]

/-- **1/2-Pólya magnetic eigenvalue lower bound**: `λ_n(Ω, B) ≥ (1/2) · 4 π n / |Ω|` for `n ≥ 1`. -/
theorem eigenvalue_ge_polya_half {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      eigenvalue Ω B n := by
  have hub : ∑ k ∈ Finset.Icc 1 n, eigenvalue Ω B k ≤ (n : ℝ) * eigenvalue Ω B n :=
    (Finset.sum_le_sum fun k hk ↦ eigenvalue_mono hne B (Finset.mem_Icc.mp hk).2).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
  have hle := (sum_eigenvalue_ge_erdosLossVougalter hfin hne B n).trans hub
  rw [show (1 / 2 : ℝ) * (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set R2)) =
      (2 * Real.pi * (n : ℝ) ^ 2 / volume.real (Ω : Set R2)) / (n : ℝ) by field_simp; ring]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mpr (by linarith)

end BerezinELV

/-! ### Section 3: Aizenman–Lieb Identity, Excess-Factor Bounds, and Frank Lemma -/

section AizenmanLiebFrank

/-- **Aizenman–Lieb monotonicity identity** relating Riesz means of orders `α < β` for `α ≥ 0`. -/
theorem rieszMean_aizenmanLieb {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) {lam : ℝ} (hlam : 0 ≤ lam) :
    rieszMean Ω B β lam =
      (Real.Gamma (β + 1) / (Real.Gamma (α + 1) * Real.Gamma (β - α))) *
        ∫ t in (0 : ℝ)..lam, (lam - t) ^ (β - α - 1) * rieszMean Ω B α t := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [rieszMean_eq_zero_of_nonpos _ _ _ le_rfl, intervalIntegral.integral_same, mul_zero]
  · have hβ : 0 < β := hα.trans_lt hαβ; have hβα : 0 < β - α := sub_pos.mpr hαβ
    have hfin_lam := finite_setOf_eigenvalue_lt hne hfin B lam
    set S := Finset.Icc 1 (countingLt Ω B lam)
    have hRα (t : ℝ) (ht : t ≤ lam) : rieszMean Ω B α t =
        ∑ k ∈ S, if eigenvalue Ω B k < t then (t - eigenvalue Ω B k) ^ α else 0 := by
      rcases hα.eq_or_lt with rfl | hα_pos
      · rw [rieszMean_zero_order]
        have hset : {k : ℕ | 1 ≤ k ∧ eigenvalue Ω B k < t} =
            (S.filter fun k ↦ eigenvalue Ω B k < t : Set ℕ) := by
          ext k; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, S, Finset.mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (eigenvalue_lt_iff_le_countingLt hne hfin B lam h1).mp
            (h2.trans_le ht)⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [countingLt_def, hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
      · rw [rieszMean_eq_finsetSum Ω B hα_pos (hfin_lam.subset fun _ hk ↦ ⟨hk.1, hk.2.trans_le ht⟩),
          ← Finset.sum_subset (Finset.Icc_subset_Icc_right (countingLt_mono hne hfin B ht))
            fun k hkS hknot ↦ by
              have hk1 := (Finset.mem_Icc.mp hkS).1; rw [Finset.mem_Icc] at hknot
              exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (hknot ⟨hk1,
                (eigenvalue_lt_iff_le_countingLt hne hfin B t hk1).mp hlt⟩)]
        exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot
          ((eigenvalue_lt_iff_le_countingLt hne hfin B t
            (Finset.mem_Icc.mp hk).1).mpr (Finset.mem_Icc.mp hk).2))).symm
    have hterm (k : ℕ) (hk : k ∈ S) :
        IntervalIntegrable (fun t : ℝ ↦ (lam - t) ^ (β - α - 1) *
          (if eigenvalue Ω B k < t then (t - eigenvalue Ω B k) ^ α else 0)) volume 0 lam ∧
        ∫ t in (0 : ℝ)..lam, (lam - t) ^ (β - α - 1) *
          (if eigenvalue Ω B k < t then (t - eigenvalue Ω B k) ^ α else 0) =
          (Real.Gamma (β - α) * Real.Gamma (α + 1) / Real.Gamma (β + 1)) *
            (lam - eigenvalue Ω B k) ^ β := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hμ0 : 0 < eigenvalue Ω B k := eigenvalue_pos hne hfin B hk1
      have hμlam : eigenvalue Ω B k < lam :=
        (eigenvalue_lt_iff_le_countingLt hne hfin B lam hk1).mpr (Finset.mem_Icc.mp hk).2
      set μ := eigenvalue Ω B k; set a := lam - μ; have ha : 0 < a := sub_pos.mpr hμlam
      have h0μ_int : IntervalIntegrable (fun t : ℝ ↦ (lam - t) ^ (β - α - 1) *
          (if μ < t then (t - μ) ^ α else 0)) volume 0 μ :=
        (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ by
          rw [uIoc_of_le hμ0.le] at ht
          rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr ht.2), mul_zero]
      have h0μ_eq : ∫ t in (0 : ℝ)..μ, (lam - t) ^ (β - α - 1) *
          (if μ < t then (t - μ) ^ α else 0) = 0 := by
        rw [intervalIntegral.integral_of_le hμ0.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
          rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr ht.2), mul_zero]
      have hint_beta : IntervalIntegrable (fun v : ℝ ↦ (a - v) ^ α * v ^ (β - α - 1)) volume 0 a :=
        let hr := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
          (by linarith : -1 < β - α - 1)
        hα.eq_or_lt.elim (fun h ↦ by subst h; simpa using hr) fun hα_pos ↦
          hr.continuousOn_mul ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr hα_pos.le)
      have hint_u : IntervalIntegrable (fun u : ℝ ↦ (a - u) ^ (β - α - 1) * u ^ α) volume 0 a := by
        simpa only [sub_self, sub_zero, sub_sub_cancel] using (hint_beta.comp_sub_left a).symm.congr
          fun u _ ↦ mul_comm _ _
      have hint_μlam : IntervalIntegrable (fun t : ℝ ↦ (lam - t) ^ (β - α - 1) *
          (if μ < t then (t - μ) ^ α else 0)) volume μ lam := by
        have hcomp := hint_u.comp_sub_right μ; rw [zero_add, sub_add_cancel] at hcomp
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hμlam.le).mpr
          (((intervalIntegrable_iff_integrableOn_Ioc_of_le hμlam.le).mp hcomp).congr_fun
            (fun t ht ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h]; dsimp only [a]; ring_nf)
            measurableSet_Ioc)
      have heq_μlam : ∫ t in μ..lam, (lam - t) ^ (β - α - 1) *
            (if μ < t then (t - μ) ^ α else 0) =
          (Real.Gamma (β - α) * Real.Gamma (α + 1) / Real.Gamma (β + 1)) * a ^ β := by
        rw [intervalIntegral.integral_of_le hμlam.le,
          setIntegral_congr_fun measurableSet_Ioc
            fun t ht ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h],
          ← intervalIntegral.integral_of_le hμlam.le,
          show (fun t : ℝ ↦ (lam - t) ^ (β - α - 1) * (t - μ) ^ α) =
            fun t ↦ (a - (t - μ)) ^ (β - α - 1) * (t - μ) ^ α from funext fun t ↦ by
            dsimp only [a]; ring_nf,
          intervalIntegral.integral_comp_sub_right (fun u ↦ (a - u) ^ (β - α - 1) * u ^ α) μ,
          sub_self, show lam - μ = a from rfl,
          show (fun u : ℝ ↦ (a - u) ^ (β - α - 1) * u ^ α) =
            fun u ↦ (a - (a - u)) ^ α * (a - u) ^ (β - α - 1) from funext fun u ↦ by
            rw [sub_sub_cancel, mul_comm],
          intervalIntegral.integral_comp_sub_left (fun v ↦ (a - v) ^ α * v ^ (β - α - 1)) a,
          sub_self, sub_zero]
        rcases hα.eq_or_lt with rfl | hα_pos
        · simp_rw [Real.rpow_zero, one_mul, sub_zero, zero_add]
          rw [integral_rpow (Or.inl (by linarith : -1 < β - 1)), show β - 1 + 1 = β by ring,
            Real.zero_rpow hβ.ne', sub_zero, Real.Gamma_one, mul_one, Real.Gamma_add_one hβ.ne']
          have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'; field_simp
        · have hg := TauCeti.PDE.integral_rpow_sub_mul_rpow_eq_gamma (a := a) ha.le hα_pos hβα
          simp only [show α + (β - α) = β by ring] at hg
          simpa only [mul_comm (Real.Gamma (α + 1)) (Real.Gamma (β - α))] using hg
      exact ⟨h0μ_int.trans hint_μlam, by
        rw [← intervalIntegral.integral_add_adjacent_intervals h0μ_int hint_μlam, h0μ_eq, zero_add,
          heq_μlam]⟩
    have hcongr : ∫ t in (0 : ℝ)..lam, (lam - t) ^ (β - α - 1) * rieszMean Ω B α t =
        ∫ t in (0 : ℝ)..lam, ∑ k ∈ S, (lam - t) ^ (β - α - 1) *
          (if eigenvalue Ω B k < t then (t - eigenvalue Ω B k) ^ α else 0) := by
      rw [intervalIntegral.integral_of_le hlam_pos.le, intervalIntegral.integral_of_le hlam_pos.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hRα t ht.2, Finset.mul_sum]
    have h1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h2 : Real.Gamma (β - α) ≠ 0 := (Real.Gamma_pos_of_pos hβα).ne'
    have h3 : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [hcongr, intervalIntegral.integral_of_le hlam_pos.le, MeasureTheory.integral_finsetSum S
      fun k hk ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hlam_pos.le).mp (hterm k hk).1,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [← intervalIntegral.integral_of_le hlam_pos.le, (hterm k hk).2],
      ← Finset.mul_sum, ← mul_assoc,
      show (Real.Gamma (β + 1) / (Real.Gamma (α + 1) * Real.Gamma (β - α))) *
        (Real.Gamma (β - α) * Real.Gamma (α + 1) / Real.Gamma (β + 1)) = 1 by field_simp,
      one_mul, rieszMean_eq_finsetSum Ω B hβ hfin_lam]

/-- **Excess-factor semiclassical upper bound** on `R_γ(Ω, B, lam)` for all `γ ≥ 0` and `B ∈ ℝ`. -/
theorem rieszMean_le_excess_weyl {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (B : ℝ) {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) :
    rieszMean Ω B γ lam ≤
      excessFactor γ * semiclassicalConst2D γ *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ) := by
  have h_ef := excessFactor_pos hγ
  have h_sc := semiclassicalConst2D_nonneg hγ
  have h_rp := Real.rpow_nonneg hlam (1 + γ)
  rcases (Ω : Set R2).eq_empty_or_nonempty with hemp | hne
  · have hbot : Ω = ⊥ := Opens.ext hemp; subst hbot; rw [rieszMean_bot]; positivity
  · rcases hlam.eq_or_lt with rfl | hlam_pos
    · rw [rieszMean_eq_zero_of_nonpos _ _ _ le_rfl]; positivity
    · rcases eq_or_lt_of_le hγ with rfl | hγ_pos
      · rw [rieszMean_zero_order, excessFactor_zero, semiclassicalConst2D_zero,
          add_zero, Real.rpow_one]
        have hR := rieszMean_berezin_one hfin B (by positivity : 0 ≤ 2 * lam)
        rw [rieszMean_eq_finsetSum Ω B one_pos
          (finite_setOf_eigenvalue_lt hne hfin B (2 * lam))] at hR
        simp_rw [Real.rpow_one] at hR
        have hlow : (countingLt Ω B lam : ℝ) * lam ≤
            ∑ k ∈ Finset.Icc 1 (countingLt Ω B (2 * lam)), (2 * lam - eigenvalue Ω B k) :=
          calc (countingLt Ω B lam : ℝ) * lam
              = ∑ _ ∈ Finset.Icc 1 (countingLt Ω B lam), lam := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            _ ≤ ∑ k ∈ Finset.Icc 1 (countingLt Ω B lam), (2 * lam - eigenvalue Ω B k) :=
                Finset.sum_le_sum fun k hk ↦ by
                  have := (eigenvalue_lt_iff_le_countingLt hne hfin B lam
                    (Finset.mem_Icc.mp hk).1).mpr (Finset.mem_Icc.mp hk).2; linarith
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (countingLt_mono hne hfin B (by linarith)))
                fun k hk _ ↦ sub_nonneg.mpr ((eigenvalue_lt_iff_le_countingLt hne hfin B (2 * lam)
                  (Finset.mem_Icc.mp hk).1).mpr (Finset.mem_Icc.mp hk).2).le
        have hcomb := hlow.trans hR; rw [semiclassicalConst2D_one] at hcomb
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        nlinarith [show 2 * (1 / (4 * Real.pi)) * volume.real (Ω : Set R2) * lam * lam =
          1 / (8 * Real.pi) * volume.real (Ω : Set R2) * (2 * lam) ^ 2 by field_simp; ring]
      · rcases lt_trichotomy γ 1 with hγ1 | rfl | hγ1
        · let μ : ℝ := 2 * lam / (1 + γ)
          have h1γ : 0 < 1 + γ := by linarith
          have h1mγ : 0 < 1 - γ := by linarith
          have hlamμ : lam < μ := by rw [lt_div_iff₀ h1γ]; nlinarith
          have hμ : 0 < μ := hlam_pos.trans hlamμ
          have hml : 0 < μ - lam := sub_pos.mpr hlamμ
          have hpt (k : ℕ) (hk : k ∈ Finset.Icc 1 (countingLt Ω B lam)) :
              (lam - eigenvalue Ω B k) ^ γ ≤
                γ ^ γ * (1 - γ) ^ (1 - γ) * (μ - lam) ^ (γ - 1) * (μ - eigenvalue Ω B k) := by
            set t := lam - eigenvalue Ω B k
            have ht : 0 < t := sub_pos.mpr ((eigenvalue_lt_iff_le_countingLt hne hfin B lam
              (Finset.mem_Icc.mp hk).1).mpr (Finset.mem_Icc.mp hk).2)
            have ham := Real.geom_mean_le_arith_mean2_weighted h1mγ.le hγ_pos.le
              (by positivity : 0 ≤ (μ - lam) / (1 - γ)) (by positivity : 0 ≤ t / γ) (by ring)
            rw [mul_div_cancel₀ _ h1mγ.ne', mul_div_cancel₀ _ hγ_pos.ne',
              Real.div_rpow hml.le h1mγ.le, Real.div_rpow ht.le hγ_pos.le] at ham
            have hdiv : ((μ - lam) ^ (1 - γ) / (1 - γ) ^ (1 - γ)) * (t ^ γ / γ ^ γ) ≤
                μ - eigenvalue Ω B k := by simpa [t, add_sub_cancel] using ham
            rw [div_mul_div_comm, div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos h1mγ _)
              (Real.rpow_pos_of_pos hγ_pos _))] at hdiv
            have hp3 : 0 < (μ - lam) ^ (1 - γ) := Real.rpow_pos_of_pos hml _
            rw [show (μ - lam) ^ (γ - 1) = ((μ - lam) ^ (1 - γ))⁻¹ by
              rw [show γ - 1 = -(1 - γ) by ring, Real.rpow_neg hml.le]]
            calc t ^ γ = ((μ - lam) ^ (1 - γ))⁻¹ * ((μ - lam) ^ (1 - γ) * t ^ γ) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hp3.ne', one_mul]
              _ ≤ ((μ - lam) ^ (1 - γ))⁻¹ *
                    ((μ - eigenvalue Ω B k) * ((1 - γ) ^ (1 - γ) * γ ^ γ)) :=
                  mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hp3.le)
              _ = _ := by ring
          have hsum_le : rieszMean Ω B γ lam ≤
              γ ^ γ * (1 - γ) ^ (1 - γ) * (μ - lam) ^ (γ - 1) * rieszMean Ω B 1 μ := by
            rw [rieszMean_eq_finsetSum Ω B hγ_pos (finite_setOf_eigenvalue_lt hne hfin B lam),
              rieszMean_eq_finsetSum Ω B one_pos (finite_setOf_eigenvalue_lt hne hfin B μ)]
            simp_rw [Real.rpow_one]
            exact (Finset.sum_le_sum hpt).trans <| (Finset.mul_sum _ _ _).symm.le.trans <|
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (countingLt_mono hne hfin B hlamμ.le))
                fun k hk _ ↦ sub_nonneg.mpr ((eigenvalue_lt_iff_le_countingLt hne hfin B μ
                  (Finset.mem_Icc.mp hk).1).mpr (Finset.mem_Icc.mp hk).2).le) (by positivity)
          have hconst : γ ^ γ * (1 - γ) ^ (1 - γ) * (μ - lam) ^ (γ - 1) *
                (semiclassicalConst2D 1 * volume.real (Ω : Set R2) * μ ^ 2) =
              excessFactor γ * semiclassicalConst2D γ * volume.real (Ω : Set R2) *
                lam ^ (1 + γ) := by
            have h1mg : (1 - γ) ^ (1 - γ) * (1 - γ) ^ (γ - 1) = 1 := by
              rw [← Real.rpow_add h1mγ, show (1 - γ) + (γ - 1) = 0 by ring, Real.rpow_zero]
            have hlam_p : lam ^ (γ - 1) * lam ^ 2 = lam ^ (1 + γ) := by
              rw [← Real.rpow_two, ← Real.rpow_add hlam_pos]; congr 1; ring
            have hpow_d : (1 + γ) ^ (γ - 1) * (1 + γ) ^ 2 = (γ + 1) ^ γ * (1 + γ) := by
              rw [← Real.rpow_natCast (1 + γ) 2, ← Real.rpow_add h1γ, show (γ - 1) + (2 : ℕ) =
                γ + 1 by norm_num; ring, Real.rpow_add h1γ, Real.rpow_one, add_comm 1 γ]
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have h1 : (1 + γ) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos h1γ _).ne'
            have h2 : (γ + 1) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
            have h3 : 1 + γ ≠ 0 := h1γ.ne'
            rw [show μ - lam = ((1 - γ) / (1 + γ)) * lam by
                dsimp only [μ]; field_simp [h1γ.ne']; ring,
              Real.mul_rpow (by positivity) hlam_pos.le, Real.div_rpow h1mγ.le h1γ.le,
              excessFactor_of_lt_one hγ_pos hγ1, semiclassicalConst2D_def γ,
              semiclassicalConst2D_one, add_comm γ 1, Real.div_rpow hγ_pos.le h1γ.le]
            calc γ ^ γ * (1 - γ) ^ (1 - γ) *
                    ((1 - γ) ^ (γ - 1) / (1 + γ) ^ (γ - 1) * lam ^ (γ - 1)) *
                    (1 / (8 * Real.pi) * volume.real (Ω : Set R2) * (2 * lam / (1 + γ)) ^ 2)
                = γ ^ γ * ((1 - γ) ^ (1 - γ) * (1 - γ) ^ (γ - 1)) *
                    (4 / (8 * Real.pi * ((1 + γ) ^ (γ - 1) * (1 + γ) ^ 2))) *
                    volume.real (Ω : Set R2) * (lam ^ (γ - 1) * lam ^ 2) := by field_simp; ring
              _ = _ := by rw [h1mg, hpow_d, add_comm γ 1, hlam_p]; field_simp; ring
          exact (hsum_le.trans (mul_le_mul_of_nonneg_left (rieszMean_berezin_one hfin B hμ.le)
            (by positivity))).trans_eq hconst
        · simpa only [excessFactor_of_one_le le_rfl, one_mul,
            show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
            rieszMean_berezin_one hfin B hlam_pos.le
        · rw [excessFactor_of_one_le hγ1.le, one_mul,
            rieszMean_aizenmanLieb hne hfin B zero_le_one hγ1 hlam_pos.le]
          have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hγ1
          have hc : ContinuousOn (fun u : ℝ ↦ (lam - u) ^ 2) (uIcc 0 lam) := by fun_prop
          have hbase : IntervalIntegrable (fun u : ℝ ↦ (lam - u) ^ 2 * u ^ (γ - 1 - 1))
              volume 0 lam := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := lam)
            (by linarith : -1 < γ - 1 - 1)).continuousOn_mul hc
          have hr_int :
              IntervalIntegrable (fun t : ℝ ↦ (lam - t) ^ (γ - 1 - 1) * t ^ 2) volume 0 lam := by
            simpa only [sub_self, sub_zero, sub_sub_cancel, mul_comm] using
              (hbase.comp_sub_left lam).symm
          have hmono : Monotone (rieszMean Ω B 1) := fun _ _ h ↦
            rieszMean_mono_threshold Ω B zero_le_one h (finite_setOf_eigenvalue_lt hne hfin B _)
          have hint_LHS : IntervalIntegrable
              (fun t : ℝ ↦ (lam - t) ^ (γ - 1 - 1) * rieszMean Ω B 1 t) volume 0 lam := by
            refine (hr_int.const_mul (semiclassicalConst2D 1 * volume.real (Ω : Set R2))).mono_fun
              ((((measurable_const.sub measurable_id).pow_const _).mul
                hmono.measurable).aestronglyMeasurable.restrict)
              ((ae_restrict_iff' measurableSet_uIoc).mpr (.of_forall fun t ht ↦ ?_))
            rw [uIoc_of_le hlam_pos.le] at ht
            have := Real.rpow_nonneg (sub_nonneg.mpr ht.2) (γ - 1 - 1)
            have := rieszMean_berezin_one hfin B ht.1.le
            have := semiclassicalConst2D_nonneg zero_le_one
            have : 0 ≤ volume.real (Ω : Set R2) := ENNReal.toReal_nonneg
            dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ‹_›
              (rieszMean_nonneg _ _ _ _)), abs_of_nonneg (by positivity)]; nlinarith
          have hmono_int : ∫ t in (0 : ℝ)..lam, (lam - t) ^ (γ - 1 - 1) * rieszMean Ω B 1 t ≤
              (semiclassicalConst2D 1 * volume.real (Ω : Set R2)) *
                ∫ t in (0 : ℝ)..lam, (lam - t) ^ (γ - 1 - 1) * t ^ 2 := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_mono_on hlam_pos.le hint_LHS (hr_int.const_mul _)
              fun t ht ↦ (mul_le_mul_of_nonneg_left (rieszMean_berezin_one hfin B ht.1)
                (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)).trans_eq (by ring)
          have heval : ∫ t in (0 : ℝ)..lam, (lam - t) ^ (γ - 1 - 1) * t ^ 2 =
              (Real.Gamma (2 + 1) * Real.Gamma (γ - 1) / Real.Gamma (γ + 2)) * lam ^ (1 + γ) := by
            rw [show (fun t : ℝ ↦ (lam - t) ^ (γ - 1 - 1) * t ^ 2) = fun t ↦
                (lam - (lam - t)) ^ (2 : ℝ) * (lam - t) ^ ((γ - 1) - 1) from funext fun t ↦ by
                  rw [sub_sub_cancel, Real.rpow_two]; ring,
              intervalIntegral.integral_comp_sub_left
                (fun u : ℝ ↦ (lam - u) ^ (2 : ℝ) * u ^ ((γ - 1) - 1)) lam, sub_self, sub_zero]
            have hg :=
              TauCeti.PDE.integral_rpow_sub_mul_rpow_eq_gamma (a := lam) hlam_pos.le two_pos hγ1_pos
            rwa [show (2 : ℝ) + (γ - 1) + 1 = γ + 2 by ring,
              show (2 : ℝ) + (γ - 1) = 1 + γ by ring] at hg
          have hgam : (Real.Gamma (γ + 1) / (Real.Gamma (1 + 1) * Real.Gamma (γ - 1))) *
              (semiclassicalConst2D 1 *
                (Real.Gamma (2 + 1) * Real.Gamma (γ - 1) / Real.Gamma (γ + 2))) =
              semiclassicalConst2D γ := by
            have h1 : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
            have h2 : Real.Gamma (γ - 1) ≠ 0 := (Real.Gamma_pos_of_pos hγ1_pos).ne'
            have h3 : 1 + γ ≠ 0 := by linarith
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hG3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
              rw [Real.Gamma_add_one two_ne_zero, show (2 : ℝ) = 1 + 1 by norm_num,
                Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num
            have hG4 : Real.Gamma (γ + 2) = (γ + 1) * Real.Gamma (γ + 1) := by
              rw [show γ + 2 = (γ + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
            rw [show Real.Gamma ((1 : ℝ) + 1) = 1 by norm_num, hG3, hG4, semiclassicalConst2D_one,
              semiclassicalConst2D_def]; field_simp; ring
          have := Real.Gamma_pos_of_pos (by linarith : 0 < γ + 1)
          have := Real.Gamma_pos_of_pos (by linarith : 0 < (1 : ℝ) + 1)
          have := Real.Gamma_pos_of_pos hγ1_pos
          calc _ ≤ (Real.Gamma (γ + 1) / (Real.Gamma (1 + 1) * Real.Gamma (γ - 1))) *
                  ((semiclassicalConst2D 1 * volume.real (Ω : Set R2)) *
                    ((Real.Gamma (2 + 1) * Real.Gamma (γ - 1) / Real.Gamma (γ + 2)) *
                      lam ^ (1 + γ))) :=
                mul_le_mul_of_nonneg_left (hmono_int.trans_eq (by rw [heval])) (by positivity)
            _ = _ := by rw [← hgam]; ring

/-- **Counting-to-Riesz-mean monotonicity bound** (`0 < γ`, `lam < μ`):
`N_<(Ω, B, lam) ≤ (μ - lam)^{-γ} R_γ(Ω, B, μ)`. -/
theorem countingLt_le_mul_rieszMean {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ)
    {γ lam μ : ℝ} (hγ : 0 < γ) (hlam : lam < μ) :
    (countingLt Ω B lam : ℝ) ≤ (μ - lam) ^ (-γ) * rieszMean Ω B γ μ := by
  have hml : 0 < μ - lam := sub_pos.mpr hlam
  have hsum : (countingLt Ω B lam : ℝ) * (μ - lam) ^ γ ≤ rieszMean Ω B γ μ := by
    rw [rieszMean_eq_finsetSum Ω B hγ (finite_setOf_eigenvalue_lt hne hfin B μ)]
    calc (countingLt Ω B lam : ℝ) * (μ - lam) ^ γ
        = ∑ _ ∈ Finset.Icc 1 (countingLt Ω B lam), (μ - lam) ^ γ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 (countingLt Ω B lam), (μ - eigenvalue Ω B k) ^ γ :=
          Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow hml.le (by
            have := (eigenvalue_lt_iff_le_countingLt hne hfin B lam (Finset.mem_Icc.mp hk).1).mpr
              (Finset.mem_Icc.mp hk).2; linarith) hγ.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (countingLt_mono hne hfin B hlam.le)) fun k hk _ ↦
          Real.rpow_nonneg (sub_nonneg.mpr ((eigenvalue_lt_iff_le_countingLt hne hfin B μ
            (Finset.mem_Icc.mp hk).1).mpr (Finset.mem_Icc.mp hk).2).le) _
  rw [Real.rpow_neg hml.le, inv_mul_eq_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hml γ)).mpr hsum

/-- **Frank Lemma 3.31 (order-`γ` Riesz upper bound to order-`0` counting upper bound)**:
if `R_γ(Ω, B, μ) ≤ C μ^{1 + γ}` for all `μ > 0`, then
`N_<(Ω, B, lam) ≤ C · C_{γ, 1 + γ}^{-1} · lam` for all `lam > 0`. -/
theorem rieszMean_le_of_upper_order {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ)
    {γ C : ℝ} (hγ : 0 < γ) (_hC : 0 ≤ C)
    (hub : ∀ μ : ℝ, 0 < μ → rieszMean Ω B γ μ ≤ C * μ ^ (1 + γ))
    {lam : ℝ} (hlam : 0 < lam) :
    (countingLt Ω B lam : ℝ) ≤ C * (frankConst γ (1 + γ))⁻¹ * lam := by
  let μ : ℝ := (1 + γ) * lam
  have h1γ : 0 < 1 + γ := by linarith
  have hlamμ : lam < μ := by dsimp only [μ]; nlinarith
  have h1 := countingLt_le_mul_rieszMean hne hfin B hγ hlamμ
  have h2 := mul_le_mul_of_nonneg_left (hub μ (hlam.trans hlamμ))
    (Real.rpow_nonneg (sub_nonneg.mpr hlamμ.le) (-γ))
  have h4 : (μ - lam) ^ (-γ) * μ ^ (1 + γ) = (frankConst γ (1 + γ))⁻¹ * lam := by
    have hg : γ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hγ γ).ne'
    have hl : lam ^ γ ≠ 0 := (Real.rpow_pos_of_pos hlam γ).ne'
    have h1g : (1 + γ) ^ (1 + γ) ≠ 0 := (Real.rpow_pos_of_pos h1γ _).ne'
    rw [show μ - lam = γ * lam by dsimp only [μ]; ring, Real.mul_rpow hγ.le hlam.le,
      show μ = (1 + γ) * lam from rfl, Real.mul_rpow h1γ.le hlam.le, frankConst_def,
      show 1 + γ - γ = 1 by ring, Real.one_rpow, mul_one, Real.rpow_neg h1γ.le,
      Real.rpow_neg hγ.le, Real.rpow_neg hlam.le,
      show (γ ^ γ)⁻¹ * (lam ^ γ)⁻¹ * ((1 + γ) ^ (1 + γ) * lam ^ (1 + γ)) =
        (γ ^ γ)⁻¹ * (1 + γ) ^ (1 + γ) * ((lam ^ γ)⁻¹ * lam ^ (1 + γ)) by ring,
      ← Real.rpow_neg hlam.le, show lam ^ (-γ) * lam ^ (1 + γ) = lam from by
        rw [← Real.rpow_add hlam, show -γ + (1 + γ) = 1 by ring, Real.rpow_one]]
    field_simp
  exact (h1.trans h2).trans_eq (by rw [mul_left_comm, h4, mul_assoc])

end AizenmanLiebFrank

end MagneticDirichlet


