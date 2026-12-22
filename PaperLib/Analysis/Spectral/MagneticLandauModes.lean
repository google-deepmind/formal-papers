/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.MagneticDirichletSpectrum

import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Complex
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz.Seminorm

/-!
# Landau Modes and Erdős–Loss–Vougalter `γ = 1` Berezin Bound (`B ≠ 0`)

This module constructs the magnetic Landau modes and scaled Hermite harmonic-oscillator frames on
`L²(Ω; ℂ)` and proves the Erdős–Loss–Vougalter (`γ = 1`) Berezin–Li–Yau upper bound on the
magnetic Dirichlet Riesz mean `R₁(Ω, B, lam)` for arbitrary nonzero constant magnetic fields `B ≠ 0`
on finite-measure open sets `Ω ⊆ ℝ²`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `MagneticDirichlet.rieszMean_berezin_one_of_pos`: `R₁(Ω, B, lam) ≤ (1 / (8 π)) |Ω| lam²` for
  every finite-measure open set `Ω ⊆ ℝ²`, `B > 0`, and `lam ≥ 0`.
* `MagneticDirichlet.rieszMean_berezin_one_of_neg`: `R₁(Ω, B, lam) ≤ (1 / (8 π)) |Ω| lam²` for
  every finite-measure open set `Ω ⊆ ℝ²`, `B < 0`, and `lam ≥ 0`.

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


private lemma norm_sq_toLp_of_isTestFunOn {Ω : Opens R2} {φ : R2 → ℂ} (hφ : IsTestFunOn Ω φ) :
    ‖(hφ.memLp 2).toLp φ‖ ^ 2 = ∫ x : R2, ‖φ x‖ ^ 2 := by
  rw [norm_sq_lp_eq_integral, setIntegral_congr_ae Ω.isOpen.measurableSet
    (((ae_restrict_iff' Ω.isOpen.measurableSet).mp (hφ.memLp 2).coeFn_toLp).mono
      fun x hx hxΩ ↦ by rw [hx hxΩ])]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hφ.eq_zero_of_notMem hx]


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


private lemma exists_bound_hermiteFunction (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |TauCeti.hermiteFunction j x| ≤ C := by
  obtain ⟨C, hC⟩ := (TauCeti.hermiteSchwartzMap j).decay' 0 0
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  have h1 := hC x
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  exact ((TauCeti.hermiteSchwartzMap_apply j x ▸ h1 :
    |TauCeti.hermiteFunction j x| ≤ C)).trans (le_max_left _ _)

private def scaledHermite (B : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  B ^ (1 / 4 : ℝ) * TauCeti.hermiteFunction j (Real.sqrt B * y)

private lemma continuous_scaledHermite (B : ℝ) (j : ℕ) : Continuous (scaledHermite B j) :=
  continuous_const.mul ((TauCeti.continuous_hermiteFunction j).comp (by fun_prop))

private lemma memLp_hermiteFunction_comp_mul (j : ℕ) {c : ℝ} (hc : c ≠ 0) :
    MemLp (fun y : ℝ ↦ TauCeti.hermiteFunction j (c * y)) 2 volume := by
  refine (((TauCeti.memLp_two_hermiteFunction j).unitaryDilate hc).const_smul
    ((|c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2))⁻¹)).ae_eq (.of_forall fun y ↦ ?_)
  have hpos : |c| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

private lemma memLp_scaledHermite {B : ℝ} (hB : 0 < B) (j : ℕ) :
    MemLp (scaledHermite B j) 2 volume :=
  (memLp_hermiteFunction_comp_mul j (Real.sqrt_pos.mpr hB).ne').const_mul _

private lemma hasDerivAt_scaledHermite (B : ℝ) (j : ℕ) (y : ℝ) :
    HasDerivAt (scaledHermite B j)
      (B ^ (1 / 4 : ℝ) * Real.sqrt B *
        (Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) (Real.sqrt B * y) -
         Real.sqrt (((j : ℝ) + 1) / 2) *
           TauCeti.hermiteFunction (j + 1) (Real.sqrt B * y))) y :=
  (((TauCeti.hasDerivAt_hermiteFunction j (Real.sqrt B * y)).comp y
    ((hasDerivAt_id y).const_mul (Real.sqrt B))).const_mul (B ^ (1 / 4 : ℝ))).congr_deriv
    (by ring)

private lemma memLp_deriv_scaledHermite {B : ℝ} (hB : 0 < B) (j : ℕ) :
    MemLp (deriv (scaledHermite B j)) 2 volume := by
  have hsq : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  rw [show deriv (scaledHermite B j) = fun y ↦ (B ^ (1 / 4 : ℝ) * Real.sqrt B) *
      (Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) (Real.sqrt B * y) -
       Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) (Real.sqrt B * y)) from
    funext fun y ↦ (hasDerivAt_scaledHermite B j y).deriv]
  exact (((memLp_hermiteFunction_comp_mul (j - 1) hsq).const_mul _).sub
    ((memLp_hermiteFunction_comp_mul (j + 1) hsq).const_mul _)).const_mul _

private lemma memLp_mul_scaledHermite {B : ℝ} (hB : 0 < B) (j : ℕ) :
    MemLp (fun y : ℝ ↦ y * scaledHermite B j y) 2 volume := by
  have hsq : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  rw [show (fun y : ℝ ↦ y * scaledHermite B j y) = fun y ↦ (B ^ (1 / 4 : ℝ) * (Real.sqrt B)⁻¹) *
      (Real.sqrt (((j : ℝ) + 1) / 2) * TauCeti.hermiteFunction (j + 1) (Real.sqrt B * y) +
       Real.sqrt ((j : ℝ) / 2) * TauCeti.hermiteFunction (j - 1) (Real.sqrt B * y)) from
    funext fun y ↦ by
      dsimp only [scaledHermite]
      rw [show y * (B ^ (1 / 4 : ℝ) * TauCeti.hermiteFunction j (Real.sqrt B * y)) =
          (B ^ (1 / 4 : ℝ) * (Real.sqrt B)⁻¹) *
            ((Real.sqrt B * y) * TauCeti.hermiteFunction j (Real.sqrt B * y)) by field_simp,
        TauCeti.mul_hermiteFunction]]
  exact (((memLp_hermiteFunction_comp_mul (j + 1) hsq).const_mul _).add
    ((memLp_hermiteFunction_comp_mul (j - 1) hsq).const_mul _)).const_mul _

private lemma hasDerivAt_deriv_scaledHermite {B : ℝ} (hB : 0 < B) (j : ℕ) (y : ℝ) :
    HasDerivAt (deriv (scaledHermite B j))
      (B ^ 2 * y ^ 2 * scaledHermite B j y -
        B * (2 * (j : ℝ) + 1) * scaledHermite B j y) y := by
  rw [show deriv (scaledHermite B j) = fun z ↦
      (B ^ (1 / 4 : ℝ) * Real.sqrt B) * deriv (TauCeti.hermiteFunction j) (Real.sqrt B * z) from
    funext fun z ↦ by rw [(hasDerivAt_scaledHermite B j z).deriv, TauCeti.deriv_hermiteFunction]]
  refine (((TauCeti.hasDerivAt_deriv_hermiteFunction j (Real.sqrt B * y)).comp y
    ((hasDerivAt_id y).const_mul (Real.sqrt B))).const_mul _).congr_deriv ?_
  dsimp only [scaledHermite]; have hsq2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  calc (B ^ (1 / 4 : ℝ) * Real.sqrt B) * (((Real.sqrt B * y) ^ 2 - (2 * (j : ℝ) + 1)) *
        TauCeti.hermiteFunction j (Real.sqrt B * y) * (Real.sqrt B * 1))
      = B ^ (1 / 4 : ℝ) * Real.sqrt B ^ 2 * ((Real.sqrt B ^ 2 * y ^ 2 - (2 * (j : ℝ) + 1)) *
          TauCeti.hermiteFunction j (Real.sqrt B * y)) := by ring
    _ = _ := by rw [hsq2]; ring

private lemma integrable_scaledHermite_mul_deriv_deriv {B : ℝ} (hB : 0 < B) (m n : ℕ) :
    Integrable (fun y : ℝ ↦ scaledHermite B m y * deriv (deriv (scaledHermite B n)) y)
      volume := by
  rw [show (fun y : ℝ ↦ scaledHermite B m y * deriv (deriv (scaledHermite B n)) y) = fun y ↦
      B ^ 2 * ((y * scaledHermite B m y) * (y * scaledHermite B n y)) -
        B * (2 * (n : ℝ) + 1) * (scaledHermite B m y * scaledHermite B n y) from
    funext fun y ↦ by rw [(hasDerivAt_deriv_scaledHermite hB n y).deriv]; ring]
  exact (((memLp_mul_scaledHermite hB m).integrable_mul
    (memLp_mul_scaledHermite hB n)).const_mul _).sub
    (((memLp_scaledHermite hB m).integrable_mul (memLp_scaledHermite hB n)).const_mul _)

private lemma integral_scaledHermite_mul {B : ℝ} (hB : 0 < B) (j k : ℕ) :
    ∫ y : ℝ, scaledHermite B j y * scaledHermite B k y = if j = k then 1 else 0 := by
  have h14 : B ^ (1 / 4 : ℝ) * B ^ (1 / 4 : ℝ) = Real.sqrt B := by
    rw [← Real.rpow_add hB, Real.sqrt_eq_rpow]; norm_num
  rw [show (fun y : ℝ ↦ scaledHermite B j y * scaledHermite B k y) = fun y ↦ Real.sqrt B *
      (TauCeti.hermiteFunction j (Real.sqrt B * y) *
        TauCeti.hermiteFunction k (Real.sqrt B * y)) from
      funext fun y ↦ by dsimp only [scaledHermite]; rw [← h14]; ring,
    integral_const_mul, Measure.integral_comp_mul_left
      (fun u ↦ TauCeti.hermiteFunction j u * TauCeti.hermiteFunction k u) (Real.sqrt B),
    smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg B)), ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hB).ne', one_mul,
    TauCeti.integral_hermiteFunction_mul_hermiteFunction]

private lemma e2_symm_zero (p : ℝ × ℝ) : e2.symm p 0 = p.1 := rfl

private lemma e2_symm_one (p : ℝ × ℝ) : e2.symm p 1 = p.2 := rfl

private lemma e2_symm_eq (p : ℝ × ℝ) :
    e2.symm p =
      p.1 • EuclideanSpace.single 0 (1 : ℝ) + p.2 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [e2_symm_zero, e2_symm_one]

private lemma continuous_e2_symm : Continuous (e2.symm : ℝ × ℝ → R2) :=
  (funext e2_symm_eq : (e2.symm : ℝ × ℝ → R2) = _).symm ▸
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private def landauMode (B : ℝ) (j : ℕ) (k : ℝ) (x : R2) : ℂ :=
  (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((k + (B / 2) * x 0) * x 1 : ℝ) : ℂ)) *
    (scaledHermite B j (x 0 + k / B) : ℂ)

private lemma continuous_landauMode (B : ℝ) (j : ℕ) (k : ℝ) : Continuous (landauMode B j k) :=
  (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (by fun_prop))))).mul
    (Complex.continuous_ofReal.comp ((continuous_scaledHermite B j).comp (by fun_prop)))

private lemma landauMode_norm_le (B : ℝ) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k x, ‖landauMode B j k x‖ ≤ M := by
  obtain ⟨C, _, hC⟩ := exists_bound_hermiteFunction j
  have hpi : 0 ≤ (2 * Real.pi) ^ (-(1 / 2 : ℝ)) := by positivity
  refine ⟨(2 * Real.pi) ^ (-(1 / 2 : ℝ)) * |B ^ (1 / 4 : ℝ)| * C, by positivity, fun k x ↦ ?_⟩
  dsimp only [landauMode]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hpi,
    Real.norm_eq_abs, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, scaledHermite,
    abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) hpi

private lemma memLp_landauMode (Ω : Opens R2) (hfin : volume (Ω : Set R2) ≠ ⊤) (B : ℝ) (j : ℕ)
    (k : ℝ) : MemLp (landauMode B j k) 2 (volume.restrict (Ω : Set R2)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set R2)) := ⟨by simp [hfin.lt_top]⟩
  obtain ⟨M, _, hM⟩ := landauMode_norm_le B j
  exact MemLp.of_bound (continuous_landauMode B j k).aestronglyMeasurable M (.of_forall (hM k))

private def landauCoeff (Ω : Opens R2) (B : ℝ) (hfin : volume (Ω : Set R2) ≠ ⊤)
    (f : Lp ℂ 2 (volume.restrict (Ω : Set R2))) (j : ℕ) (k : ℝ) : ℂ :=
  ⟪(memLp_landauMode Ω hfin B j k).toLp (landauMode B j k), f⟫_ℂ

private lemma continuous_landauCoeff {Ω : Opens R2} {B : ℝ} (hfin : volume (Ω : Set R2) ≠ ⊤)
    (f : Lp ℂ 2 (volume.restrict (Ω : Set R2))) (j : ℕ) :
    Continuous (landauCoeff Ω B hfin f j) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set R2)) := ⟨by simp [hfin.lt_top]⟩
  obtain ⟨M, _, hM⟩ := landauMode_norm_le B j
  rw [show landauCoeff Ω B hfin f j = fun k ↦
      ∫ x in (Ω : Set R2), starRingEnd ℂ (landauMode B j k x) * f x from funext fun k ↦ by
    rw [landauCoeff, L2.inner_def]
    exact integral_congr_ae ((memLp_landauMode Ω hfin B j k).coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, mul_comm])]
  exact continuous_of_dominated (bound := fun x ↦ M * ‖f x‖)
    (fun k ↦ (Complex.continuous_conj.comp
      (continuous_landauMode B j k)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (fun k ↦ .of_forall fun x ↦ by
      rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul_of_nonneg_right (hM k x) (norm_nonneg _))
    (((Lp.memLp f).integrable one_le_two).norm.const_mul M)
    (.of_forall fun x ↦ (Complex.continuous_conj.comp
      ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (by fun_prop))))).mul
        (Complex.continuous_ofReal.comp ((continuous_scaledHermite B j).comp (by fun_prop))))).mul
      continuous_const)

private lemma sum_norm_sq_landauCoeff_le {Ω : Opens R2} (hfin : volume (Ω : Set R2) ≠ ⊤)
    {B : ℝ} (hB : 0 < B) (j : ℕ) {basis : ℕ → Lp ℂ 2 (volume.restrict (Ω : Set R2))}
    (horth : Orthonormal ℂ basis) (s : Finset ℕ)
    (hmem : ∀ m ∈ s, MemLp (landauCoeff Ω B hfin (basis m) j) 2 volume) :
    ∑ m ∈ s, ∫ k : ℝ, ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2 ≤
      B * volume.real (Ω : Set R2) / (2 * Real.pi) := by
  have hint_m : ∀ m ∈ s, Integrable (fun k : ℝ ↦ ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2)
      volume := fun m hm ↦ integrable_norm_sq (hmem m hm)
  rw [← MeasureTheory.integral_finsetSum s hint_m]
  have hpt (k : ℝ) : ∑ m ∈ s, ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2 ≤
      ∫ x in (Ω : Set R2), (2 * Real.pi)⁻¹ * (scaledHermite B j (x 0 + k / B)) ^ 2 := by
    have hb := horth.sum_inner_products_le
      ((memLp_landauMode Ω hfin B j k).toLp (landauMode B j k)) (s := s)
    rw [show ∑ m ∈ s, ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2 =
        ∑ m ∈ s, ‖⟪basis m, (memLp_landauMode Ω hfin B j k).toLp (landauMode B j k)⟫_ℂ‖ ^ 2 from
      Finset.sum_congr rfl fun m _ ↦ by rw [landauCoeff, norm_inner_symm]]
    refine hb.trans_eq ?_; rw [norm_sq_lp_eq_integral]
    refine setIntegral_congr_ae Ω.isOpen.measurableSet (((ae_restrict_iff'
      Ω.isOpen.measurableSet).mp (memLp_landauMode Ω hfin B j k).coeFn_toLp).mono
      fun x hx hxΩ ↦ ?_)
    rw [hx hxΩ]; dsimp only [landauMode]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_two, ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.pi),
      show (-(1 / 2 : ℝ) * (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, Real.norm_eq_abs, sq_abs]
  have hL : ENNReal.ofReal (∫ k : ℝ, ∑ m ∈ s, ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2) ≤
      ENNReal.ofReal (B * volume.real (Ω : Set R2) / (2 * Real.pi)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (MeasureTheory.integrable_finsetSum s hint_m)
      (.of_forall fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hlin : ∫⁻ k : ℝ, ENNReal.ofReal (∑ m ∈ s, ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2) ≤
        ∫⁻ k : ℝ, ∫⁻ x in (Ω : Set R2),
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * (scaledHermite B j (x 0 + k / B)) ^ 2) := by
      refine lintegral_mono fun k ↦ ?_
      obtain ⟨C, _, hC⟩ := exists_bound_hermiteFunction j
      have hint_x : IntegrableOn (fun x : R2 ↦
          (2 * Real.pi)⁻¹ * (scaledHermite B j (x 0 + k / B)) ^ 2) (Ω : Set R2) volume := by
        refine (integrableOn_const (C := (2 * Real.pi)⁻¹ * (B ^ (1 / 4 : ℝ) * C) ^ 2)
          (hs := hfin)).mono' (continuous_const.mul
            (((continuous_scaledHermite B j).comp (by fun_prop)).pow 2)).aestronglyMeasurable
          (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x _ ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hbd : |scaledHermite B j (x 0 + k / B)| ≤ B ^ (1 / 4 : ℝ) * C := by
          dsimp only [scaledHermite]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hB _)]
          exact mul_le_mul_of_nonneg_left (hC _) (Real.rpow_nonneg hB.le _)
        exact mul_le_mul_of_nonneg_left
          (sq_abs (scaledHermite B j (x 0 + k / B)) ▸ pow_le_pow_left₀ (abs_nonneg _) hbd 2)
          (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun _ _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt k)
    have hswap : ∫⁻ k : ℝ, ∫⁻ x in (Ω : Set R2),
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * (scaledHermite B j (x 0 + k / B)) ^ 2) =
        ∫⁻ x in (Ω : Set R2), ∫⁻ k : ℝ,
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * (scaledHermite B j (x 0 + k / B)) ^ 2) :=
      lintegral_lintegral_swap (ENNReal.continuous_ofReal.comp (continuous_const.mul
        (((continuous_scaledHermite B j).comp (by fun_prop)).pow 2))).aemeasurable
    have hk_x (x : R2) : ∫⁻ k : ℝ, ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        (scaledHermite B j (x 0 + k / B)) ^ 2) = ENNReal.ofReal (B / (2 * Real.pi)) := by
      have hint_k : Integrable (fun k : ℝ ↦
          (2 * Real.pi)⁻¹ * (scaledHermite B j (x 0 + k / B)) ^ 2) volume :=
        ((((memLp_scaledHermite hB j).integrable_sq).comp_mul_left'
          (inv_ne_zero hB.ne')).comp_add_right (B * x 0)).const_mul (2 * Real.pi)⁻¹ |>.congr
          (.of_forall fun k ↦ by dsimp only; rw [show x 0 + k / B = B⁻¹ * (k + B * x 0) by
            field_simp [hB.ne']; ring, sq])
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k (.of_forall fun _ ↦ by positivity)]
      congr 1; rw [integral_const_mul]
      have hsub : ∫ k : ℝ, (scaledHermite B j (x 0 + k / B)) ^ 2 = B := by
        rw [show (fun k : ℝ ↦ (scaledHermite B j (x 0 + k / B)) ^ 2) =
            fun k ↦ (scaledHermite B j (B⁻¹ * (k + B * x 0))) ^ 2 from
          funext fun k ↦ by congr 2; field_simp [hB.ne']; ring,
          integral_add_right_eq_self (fun y ↦ (scaledHermite B j (B⁻¹ * y)) ^ 2) (B * x 0),
          Measure.integral_comp_mul_left (fun u ↦ (scaledHermite B j u) ^ 2) B⁻¹,
          smul_eq_mul, inv_inv, abs_of_pos hB]
        have h1 := integral_scaledHermite_mul hB j j; simp only [ite_true] at h1
        rw [show ∫ y : ℝ, (scaledHermite B j y) ^ 2 = 1 from by simpa [sq] using h1,
          mul_one]
      rw [hsub]; ring
    refine hlin.trans_eq ?_; rw [hswap]
    simp_rw [hk_x, lintegral_const, Measure.restrict_apply_univ]
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity), Measure.real_def]
    congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hL

private lemma exists_radius_tsupport_subset {φ : R2 → ℂ} (hφ_cs : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ closedBall (0 : R2) R :=
  let ⟨R₀, hR₀⟩ := hφ_cs.isBounded.subset_closedBall (0 : R2)
  ⟨max R₀ 1, by positivity, hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))⟩

private lemma lt_abs_of_notMem_Icc {R x : ℝ} (h : x ∉ Icc (-R) R) : R < |x| :=
  lt_of_not_ge fun hle ↦ h (abs_le.mp hle)

private lemma notMem_tsupport_of_radius {φ : R2 → ℂ} {R : ℝ}
    (hsub : tsupport φ ⊆ closedBall (0 : R2) R) {x₀ x₁ : ℝ} (h : R < |x₀| ∨ R < |x₁|) :
    e2.symm (x₀, x₁) ∉ tsupport φ := fun hmem ↦ by
  have hb : ‖e2.symm (x₀, x₁)‖ ≤ R :=
    (dist_zero_right (e2.symm (x₀, x₁))) ▸ mem_closedBall.mp (hsub hmem)
  rcases h with h0 | h1
  · have := PiLp.norm_apply_le (e2.symm (x₀, x₁)) 0
    simp only [e2_symm_zero, Real.norm_eq_abs] at this; linarith
  · have := PiLp.norm_apply_le (e2.symm (x₀, x₁)) 1
    simp only [e2_symm_one, Real.norm_eq_abs] at this; linarith

private lemma partialDeriv_eq_zero_of_notMem_tsupport {φ : R2 → ℂ} (j : Fin 2) {x : R2}
    (hx : x ∉ tsupport φ) : partialDeriv j φ x = 0 := by
  simp [partialDeriv_def, (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq]

private lemma bochnerFourier_real_eq (f : ℝ → ℂ) (k : ℝ) :
    bochnerFourier f k = ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
      ∫ x₁ : ℝ, Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I) * f x₁ := by
  rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one, neg_div]
  congr 1; exact integral_congr_ae (.of_forall fun x₁ ↦ by
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm])

private lemma hasCompactSupport_of_vanish_Icc {α : Type*} [Zero α] {a b : ℝ} {f : ℝ → α}
    (hvan : ∀ x : ℝ, x ∉ Icc a b → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
    fun x hx ↦ by_contra fun hn ↦ hx (hvan x hn)

private lemma hasCompactSupport_prod_Icc {α : Type*} [Zero α] (R : ℝ) {G : ℝ × ℝ → α}
    (hvan : ∀ x₀ x₁ : ℝ, (R < |x₀| ∨ R < |x₁|) → G (x₀, x₁) = 0) :
    HasCompactSupport G :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R)))
    fun p hp ↦ by_contra fun hn ↦ hp <| hvan p.1 p.2 <| (not_and_or.mp hn).elim
      (fun h ↦ Or.inl (lt_abs_of_notMem_Icc h)) (fun h ↦ Or.inr (lt_abs_of_notMem_Icc h))

private lemma bounded_indicator_of_vanish {G : ℝ × ℝ → ℂ} (hG_cont : Continuous G) {R : ℝ}
    (hvan : ∀ y₀ y₁ : ℝ, (y₀ ∉ Icc (-R) R ∨ y₁ ∉ Icc (-R) R) → G (y₀, y₁) = 0) :
    ∃ M : ℝ, Integrable ((Icc (-R) R).indicator (fun _ ↦ M)) volume ∧
      ∀ y₀ y₁ : ℝ, ‖G (y₀, y₁)‖ ≤ (Icc (-R) R).indicator (fun _ ↦ M) y₁ := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hG_cont.continuousOn
  refine ⟨max M 0, (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne)), fun y₀ y₁ ↦ ?_⟩
  by_cases hy₁ : y₁ ∈ Icc (-R) R
  · rw [indicator_of_mem hy₁]; by_cases hy₀ : y₀ ∈ Icc (-R) R
    · exact (hM (y₀, y₁) ⟨hy₀, hy₁⟩).trans (le_max_left M 0)
    · rw [hvan y₀ y₁ (Or.inl hy₀), norm_zero]; exact le_max_right M 0
  · rw [indicator_of_notMem hy₁, hvan y₀ y₁ (Or.inr hy₁), norm_zero]

private lemma integral_bochnerFourier_slice_sq (G : ℝ × ℝ → ℂ) (hG_cont : Continuous G)
    {R : ℝ} (hR : ∀ x₀ x₁ : ℝ, (R < |x₀| ∨ R < |x₁|) → G (x₀, x₁) = 0) :
    Continuous (fun p : ℝ × ℝ ↦ bochnerFourier (fun x₁ ↦ G (p.1, x₁)) p.2) ∧
    Integrable (fun k : ℝ ↦ ∫ x₀ : ℝ, ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) volume ∧
    ∫ k : ℝ, ∫ x₀ : ℝ, ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2 = ∫ p : ℝ × ℝ, ‖G p‖ ^ 2 := by
  have hIcc (x₀ x₁ : ℝ) (h : x₀ ∉ Icc (-R) R ∨ x₁ ∉ Icc (-R) R) : G (x₀, x₁) = 0 :=
    hR x₀ x₁ (h.elim (fun hx ↦ Or.inl (lt_abs_of_notMem_Icc hx))
      (fun hx ↦ Or.inr (lt_abs_of_notMem_Icc hx)))
  obtain ⟨M, hb_int, hb⟩ := bounded_indicator_of_vanish hG_cont hIcc
  have hcont_bf : Continuous (fun p : ℝ × ℝ ↦ bochnerFourier (fun x₁ ↦ G (p.1, x₁)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ bochnerFourier (fun x₁ ↦ G (p.1, x₁)) p.2) = fun p ↦
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
          ∫ x₁ : ℝ, Complex.exp (-((x₁ * p.2 : ℝ) : ℂ) * Complex.I) * G (p.1, x₁) from
      funext fun p ↦ bochnerFourier_real_eq _ p.2]
    refine (continuous_of_dominated
      (F := fun p : ℝ × ℝ ↦ fun x₁ : ℝ ↦
        Complex.exp (-((x₁ * p.2 : ℝ) : ℂ) * Complex.I) * G (p.1, x₁))
      (bound := (Icc (-R) R).indicator (fun _ ↦ M))
      (fun p ↦ (by fun_prop : Continuous fun x₁ ↦
        Complex.exp (-((x₁ * p.2 : ℝ) : ℂ) * Complex.I) * G (p.1, x₁)).aestronglyMeasurable)
      (fun p ↦ .of_forall fun x₁ ↦ by
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hb p.1 x₁)
      hb_int (.of_forall fun x₁ ↦ (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
        ((continuous_const (y := x₁)).mul continuous_snd)).neg).mul continuous_const)).mul
        (hG_cont.comp (continuous_fst.prodMk (continuous_const (y := x₁)))))).const_smul
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ)
  have hslice_cs (x₀ : ℝ) :=
    hasCompactSupport_of_vanish_Icc (a := -R) (b := R) fun x₁ hn ↦ hIcc x₀ x₁ (Or.inr hn)
  have hslice_int (x₀ : ℝ) : Integrable (fun x₁ : ℝ ↦ G (x₀, x₁)) volume :=
    (hG_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (hslice_cs x₀)
  have hslice_mem (x₀ : ℝ) : MemLp (fun x₁ : ℝ ↦ G (x₀, x₁)) 2 volume :=
    (hG_cont.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport (hslice_cs x₀)
  have hk_cs (k : ℝ) : HasCompactSupport (fun x₀ : ℝ ↦
      ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) :=
    hasCompactSupport_of_vanish_Icc (a := -R) (b := R) fun x₀ hn ↦ by
      have hz : (fun x₁ : ℝ ↦ G (x₀, x₁)) = 0 := funext fun x₁ ↦ hIcc x₀ x₁ (Or.inl hn)
      simp only [hz, bochnerFourier_real_eq, Pi.zero_apply, mul_zero, integral_zero, smul_zero,
        norm_zero, sq]
  have hG_sq_int : Integrable (fun p : ℝ × ℝ ↦ ‖G p‖ ^ 2) volume :=
    (continuous_norm.pow 2 |>.comp hG_cont).integrable_of_hasCompactSupport
      ((hasCompactSupport_prod_Icc R hR).comp_left (by simp))
  have hswap : ∫⁻ k : ℝ, ∫⁻ x₀ : ℝ, ENNReal.ofReal (‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) =
      ENNReal.ofReal (∫ p : ℝ × ℝ, ‖G p‖ ^ 2) := by
    rw [lintegral_lintegral_swap (by
      rw [Function.uncurry_def, ← Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
      exact (ENNReal.continuous_ofReal.comp ((hcont_bf.comp
        (continuous_swap : Continuous (Prod.swap : ℝ × ℝ → ℝ × ℝ))).norm.pow 2)).aemeasurable)]
    have hx₀_eq (x₀ : ℝ) : ∫⁻ k : ℝ, ENNReal.ofReal (‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) =
        ENNReal.ofReal (∫ x₁ : ℝ, ‖G (x₀, x₁)‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq
          ((hslice_int x₀).memLp_bochnerFourier_two (hslice_mem x₀)))
        (.of_forall fun _ ↦ sq_nonneg _),
        (hslice_int x₀).integral_norm_sq_bochnerFourier_eq (hslice_mem x₀)]
    simp_rw [hx₀_eq]; rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)] at hG_sq_int ⊢
    rw [← ofReal_integral_eq_lintegral_ofReal hG_sq_int.integral_prod_left
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
      integral_prod (fun p : ℝ × ℝ ↦ ‖G p‖ ^ 2) hG_sq_int]
  have hk_eq (k : ℝ) : ∫⁻ x₀ : ℝ, ENNReal.ofReal (‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) =
      ENNReal.ofReal (∫ x₀ : ℝ, ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (((hcont_bf.comp
      (continuous_id.prodMk continuous_const)).norm.pow 2).integrable_of_hasCompactSupport
        (hk_cs k)) (.of_forall fun _ ↦ sq_nonneg _)).symm
  simp_rw [hk_eq] at hswap
  have hk_meas : StronglyMeasurable
      (fun k : ℝ ↦ ∫ x₀ : ℝ, ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) :=
    (show StronglyMeasurable (uncurry fun x₀ k : ℝ ↦
        ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) from by
      rw [Function.uncurry_def]; exact (hcont_bf.norm.pow 2).stronglyMeasurable).integral_prod_left
  have hk_fin : HasFiniteIntegral
      (fun k : ℝ ↦ ∫ x₀ : ℝ, ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) volume := by
    change ∫⁻ k : ℝ, ‖∫ x₀ : ℝ, ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2‖ₑ < ⊤
    have hnn (k : ℝ) : ‖∫ x₀ : ℝ, ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2‖ₑ =
        ENNReal.ofReal (∫ x₀ : ℝ, ‖bochnerFourier (fun x₁ ↦ G (x₀, x₁)) k‖ ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [hnn, hswap]; exact ENNReal.ofReal_lt_top
  refine ⟨hcont_bf, ⟨hk_meas.aestronglyMeasurable, hk_fin⟩, ?_⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal ⟨hk_meas.aestronglyMeasurable, hk_fin⟩
      (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  exact hswap

private def testGaugePhase (B : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (-Complex.I * (((B / 2) * p.1 * p.2 : ℝ) : ℂ))

private lemma continuous_testGaugePhase (B : ℝ) : Continuous (testGaugePhase B) :=
  Complex.continuous_exp.comp (by fun_prop)

private def testGauge (B : ℝ) (φ : R2 → ℂ) (p : ℝ × ℝ) : ℂ :=
  testGaugePhase B p * φ (e2.symm p)

private def testGaugeDeriv0 (B : ℝ) (φ : R2 → ℂ) (p : ℝ × ℝ) : ℂ :=
  testGaugePhase B p *
    (partialDeriv 0 φ (e2.symm p) - Complex.I * (((B / 2) * p.2 : ℝ) : ℂ) * φ (e2.symm p))

private def testGaugeMag1 (B : ℝ) (φ : R2 → ℂ) (p : ℝ × ℝ) : ℂ :=
  testGaugePhase B p * magGrad B φ (e2.symm p) 1

private lemma continuous_testGauge (B : ℝ) {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) :
    Continuous (testGauge B φ) :=
  (continuous_testGaugePhase B).mul (hφ_cd.continuous.comp continuous_e2_symm)

private lemma continuous_testGaugeDeriv0 (B : ℝ) {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) :
    Continuous (testGaugeDeriv0 B φ) :=
  (continuous_testGaugePhase B).mul
    (((contDiff_partialDeriv_self 0 hφ_cd).continuous.comp continuous_e2_symm).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).mul
        (hφ_cd.continuous.comp continuous_e2_symm)))

private lemma continuous_testGaugeMag1 (B : ℝ) {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) :
    Continuous (testGaugeMag1 B φ) := by
  have hmg : (fun p : ℝ × ℝ ↦ magGrad B φ (e2.symm p) 1) = fun p ↦
      -Complex.I * partialDeriv 1 φ (e2.symm p) +
        (((B / 2 * p.1 : ℝ) : ℂ) * φ (e2.symm p)) :=
    funext fun p ↦ by rw [magGrad_apply, vecPotential_apply_one, e2_symm_zero]
  refine (continuous_testGaugePhase B).mul ?_; rw [hmg]
  exact (continuous_const.mul ((contDiff_partialDeriv_self 1 hφ_cd).continuous.comp
    continuous_e2_symm)).add ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (hφ_cd.continuous.comp continuous_e2_symm))

private lemma hasDerivAt_e2_symm_fst (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ e2.symm (t, x₁)) (EuclideanSpace.single 0 (1 : ℝ)) x₀ :=
  ((funext fun t ↦ (e2_symm_eq (t, x₁)).symm : (fun t : ℝ ↦
      id t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x₁ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = _) ▸
    (((hasDerivAt_id x₀).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (x₁ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).congr_deriv (one_smul _ _))

private lemma hasDerivAt_e2_symm_snd (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ e2.symm (x₀, t)) (EuclideanSpace.single 1 (1 : ℝ)) x₁ :=
  ((funext fun t ↦ (e2_symm_eq (x₀, t)).symm : (fun t : ℝ ↦
      x₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        id t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = _) ▸
    (((hasDerivAt_id x₁).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (x₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).congr_deriv (one_smul _ _))

private lemma hasDerivAt_testGauge_fst (B : ℝ) {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ testGauge B φ (t, x₁)) (testGaugeDeriv0 B φ (x₀, x₁)) x₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (((B / 2) * t * x₁ : ℝ) : ℂ))
      (-Complex.I * (((B / 2) * x₁ : ℝ) : ℂ)) x₀ :=
    (((((hasDerivAt_id x₀).const_mul (B / 2)).mul_const x₁).ofReal_comp).const_mul
      (-Complex.I)).congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (fun t ↦ φ (e2.symm (t, x₁)))
      (partialDeriv 0 φ (e2.symm (x₀, x₁))) x₀ := by
    rw [partialDeriv_def]
    exact (hφ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x₀
      (hasDerivAt_e2_symm_fst x₀ x₁)
  exact (h1.cexp.mul h2).congr_deriv (by dsimp only [testGaugeDeriv0, testGaugePhase]; ring)

private def Fψ (B : ℝ) (φ : R2 → ℂ) (k x₀ : ℝ) : ℂ :=
  bochnerFourier (fun x₁ ↦ testGauge B φ (x₀, x₁)) k

private lemma hasDerivAt_Fψ (B : ℝ) {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (k x₀ : ℝ) :
    HasDerivAt (Fψ B φ k) (bochnerFourier (fun x₁ ↦ testGaugeDeriv0 B φ (x₀, x₁)) k) x₀ := by
  obtain ⟨R, _, hsub⟩ := exists_radius_tsupport_subset hφ_cs
  have hIcc0 (y₀ y₁ : ℝ) (h : y₀ ∉ Icc (-R) R ∨ y₁ ∉ Icc (-R) R) :
      testGaugeDeriv0 B φ (y₀, y₁) = 0 := by
    have hnot := notMem_tsupport_of_radius hsub (h.elim
      (fun hx ↦ Or.inl (lt_abs_of_notMem_Icc hx)) (fun hx ↦ Or.inr (lt_abs_of_notMem_Icc hx)))
    simp [testGaugeDeriv0, image_eq_zero_of_notMem_tsupport hnot,
      partialDeriv_eq_zero_of_notMem_tsupport 0 hnot]
  obtain ⟨M, hb_int, hb⟩ := bounded_indicator_of_vanish (continuous_testGaugeDeriv0 B hφ_cd) hIcc0
  have hF_cs : HasCompactSupport (fun x₁ ↦ testGauge B φ (x₀, x₁)) :=
    hasCompactSupport_of_vanish_Icc (a := -R) (b := R) fun x₁ hn ↦ by
      simp [testGauge, image_eq_zero_of_notMem_tsupport
        (notMem_tsupport_of_radius (x₀ := x₀) hsub (Or.inr (lt_abs_of_notMem_Icc hn)))]
  have he_c : Continuous fun x₁ : ℝ ↦ Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hF_int : Integrable (fun x₁ : ℝ ↦
      Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I) * testGauge B φ (x₀, x₁)) volume :=
    (he_c.mul ((continuous_testGauge B hφ_cd).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport hF_cs.mul_left
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun y₀ x₁ ↦ Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I) * testGauge B φ (y₀, x₁))
    (F' := fun y₀ x₁ ↦
      Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I) * testGaugeDeriv0 B φ (y₀, x₁))
    univ_mem (Eventually.of_forall fun y₀ ↦ (he_c.mul ((continuous_testGauge B hφ_cd).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    hF_int (he_c.mul ((continuous_testGaugeDeriv0 B hφ_cd).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    (.of_forall fun x₁ y₀ _ ↦ by
      rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hb y₀ x₁)
    hb_int (.of_forall fun x₁ y₀ _ ↦ (hasDerivAt_testGauge_fst B hφ_cd y₀ x₁).const_mul _)).2
  rw [show Fψ B φ k = fun y₀ ↦ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
      ∫ x₁ : ℝ, Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I) * testGauge B φ (y₀, x₁) from
    funext fun y₀ ↦ bochnerFourier_real_eq _ k,
    bochnerFourier_real_eq (fun x₁ ↦ testGaugeDeriv0 B φ (x₀, x₁)) k]
  exact hderiv.const_smul ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ)

private lemma hasDerivAt_Fψ_shift (B : ℝ) {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (k y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Fψ B φ k (z - k / B))
      (bochnerFourier (fun x₁ ↦ testGaugeDeriv0 B φ (y - k / B, x₁)) k) y := by
  have hs : HasDerivAt (fun z : ℝ ↦ z - k / B) 1 y := by
    simpa using (hasDerivAt_id y).sub_const (k / B)
  simpa only [Function.comp_def, one_smul] using
    (hasDerivAt_Fψ B hφ_cd hφ_cs k (y - k / B)).scomp y hs

private lemma bochnerFourier_deriv_snd_testGauge (B : ℝ) {φ : R2 → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_cs : HasCompactSupport φ) (x₀ k : ℝ) :
    bochnerFourier (fun x₁ ↦ testGaugeMag1 B φ (x₀, x₁)) k =
      (((k + B * x₀ : ℝ) : ℂ)) * Fψ B φ k x₀ := by
  obtain ⟨R, _, hsub⟩ := exists_radius_tsupport_subset hφ_cs
  let g : ℝ → ℂ := fun x₁ ↦ testGauge B φ (x₀, x₁)
  let dg : ℝ → ℂ := fun x₁ ↦ testGaugePhase B (x₀, x₁) *
    (partialDeriv 1 φ (e2.symm (x₀, x₁)) -
      Complex.I * (((B / 2) * x₀ : ℝ) : ℂ) * φ (e2.symm (x₀, x₁)))
  let e : ℝ → ℂ := fun x₁ ↦ Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I)
  have hvan_r {x₁} (hn : x₁ ∉ Icc (-R) R) : e2.symm (x₀, x₁) ∉ tsupport φ :=
    notMem_tsupport_of_radius (x₀ := x₀) hsub (Or.inr (lt_abs_of_notMem_Icc hn))
  have hg_cs := hasCompactSupport_of_vanish_Icc (f := g) (a := -R) (b := R) fun x₁ hn ↦ by
    simp [g, testGauge, image_eq_zero_of_notMem_tsupport (hvan_r hn)]
  have hdg_cs := hasCompactSupport_of_vanish_Icc (f := dg) (a := -R) (b := R) fun x₁ hn ↦ by
    simp [dg, image_eq_zero_of_notMem_tsupport (hvan_r hn),
      partialDeriv_eq_zero_of_notMem_tsupport 1 (hvan_r hn)]
  have hg_cont : Continuous g :=
    (continuous_testGauge B hφ_cd).comp (continuous_const.prodMk continuous_id)
  have hdg_cont : Continuous dg :=
    ((continuous_testGaugePhase B).comp (continuous_const.prodMk continuous_id)).mul
      (((contDiff_partialDeriv_self 1 hφ_cd).continuous.comp
        (continuous_e2_symm.comp (continuous_const.prodMk continuous_id))).sub
        (continuous_const.mul (hφ_cd.continuous.comp
          (continuous_e2_symm.comp (continuous_const.prodMk continuous_id)))))
  have he_c : Continuous e := by dsimp only [e]; fun_prop
  have he_deriv (x₁ : ℝ) : HasDerivAt e (-Complex.I * (k : ℂ) * e x₁) x₁ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -((t * k : ℝ) : ℂ) * Complex.I)
        (-Complex.I * (k : ℂ)) x₁ :=
      (((((hasDerivAt_id x₁).mul_const k).ofReal_comp).neg.mul_const
        Complex.I).congr_of_eventuallyEq (.of_forall fun y ↦ by simp)).congr_deriv
        (by simp; ring)
    exact hlin.cexp.congr_deriv (by dsimp only [e]; ring)
  have hdg_deriv (x₁ : ℝ) : HasDerivAt g (dg x₁) x₁ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -Complex.I * (((B / 2) * x₀ * t : ℝ) : ℂ))
        (-Complex.I * (((B / 2) * x₀ : ℝ) : ℂ)) x₁ :=
      (((((hasDerivAt_id x₁).const_mul ((B / 2) * x₀)).ofReal_comp).const_mul
        (-Complex.I))).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun t ↦ φ (e2.symm (x₀, t)))
        (partialDeriv 1 φ (e2.symm (x₀, x₁))) x₁ := by
      rw [partialDeriv_def]
      exact (hφ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x₁
        (hasDerivAt_e2_symm_snd x₀ x₁)
    exact (h1.cexp.mul h2).congr_deriv (by dsimp only [dg, testGaugePhase]; ring)
  have hint_eg : Integrable (fun x₁ ↦ e x₁ * g x₁) volume :=
    (he_c.mul hg_cont).integrable_of_hasCompactSupport hg_cs.mul_left
  have hint_edg : Integrable (fun x₁ ↦ e x₁ * dg x₁) volume :=
    (he_c.mul hdg_cont).integrable_of_hasCompactSupport hdg_cs.mul_left
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x₁ _ ↦ he_deriv x₁) (fun x₁ _ ↦ hdg_deriv x₁) hint_edg
    (((continuous_const.mul he_c).mul hg_cont).integrable_of_hasCompactSupport hg_cs.mul_left)
    hint_eg
  have hibp' : ∫ x₁, e x₁ * dg x₁ = Complex.I * (k : ℂ) * ∫ x₁, e x₁ * g x₁ := by
    rw [hibp, show ∫ x₁, (-Complex.I * (k : ℂ) * e x₁) * g x₁ =
        (-Complex.I * (k : ℂ)) * ∫ x₁, e x₁ * g x₁ from by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)]; ring
  have hLHS : ∫ x₁ : ℝ, e x₁ * testGaugeMag1 B φ (x₀, x₁) =
      -(Complex.I * ∫ x₁, e x₁ * dg x₁) + ((B * x₀ : ℝ) : ℂ) * ∫ x₁, e x₁ * g x₁ := by
    rw [show (fun x₁ : ℝ ↦ e x₁ * testGaugeMag1 B φ (x₀, x₁)) =
        fun x₁ ↦ (-Complex.I) * (e x₁ * dg x₁) + ((B * x₀ : ℝ) : ℂ) * (e x₁ * g x₁) from
      funext fun x₁ ↦ by
        dsimp only [testGaugeMag1, dg, g, testGauge]
        rw [magGrad_apply, vecPotential_apply_one, e2_symm_zero]; push_cast
        ring_nf; rw [Complex.I_sq]; ring,
      integral_add (hint_edg.const_mul _) (hint_eg.const_mul _),
      integral_const_mul (-Complex.I) _, integral_const_mul ((B * x₀ : ℝ) : ℂ) _, neg_mul]
  rw [bochnerFourier_real_eq, Fψ, bochnerFourier_real_eq]
  change ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) • ∫ x₁ : ℝ, e x₁ * testGaugeMag1 B φ (x₀, x₁) =
    (((k + B * x₀ : ℝ) : ℂ)) * (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) • ∫ x₁ : ℝ, e x₁ * g x₁)
  rw [hLHS, show -(Complex.I * ∫ x₁, e x₁ * dg x₁) =
      -(Complex.I * (Complex.I * (k : ℂ) * ∫ x₁, e x₁ * g x₁)) from
    congrArg (fun z ↦ -(Complex.I * z)) hibp', Complex.real_smul, Complex.real_smul]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma energy_and_norm_sq_ofTestFun_eq_Fψ {Ω : Opens R2} {B : ℝ} (hB : 0 < B)
    {φ : R2 → ℂ} (hφ : IsTestFunOn Ω φ) :
    (∀ k : ℝ, Continuous (fun y : ℝ ↦ Fψ B φ k (y - k / B)) ∧
      Continuous (fun y : ℝ ↦ deriv (fun z ↦ Fψ B φ k (z - k / B)) y)) ∧
    Integrable (fun k : ℝ ↦ ∫ y : ℝ, ‖Fψ B φ k (y - k / B)‖ ^ 2) volume ∧
    Integrable (fun k : ℝ ↦ ∫ y : ℝ, ‖deriv (fun z ↦ Fψ B φ k (z - k / B)) y‖ ^ 2) volume ∧
    Integrable (fun k : ℝ ↦ ∫ y : ℝ, ‖((B * y : ℝ) : ℂ) * Fψ B φ k (y - k / B)‖ ^ 2) volume ∧
    ‖valueCLM Ω B (ofTestFun B φ hφ)‖ ^ 2 = ∫ k : ℝ, ∫ y : ℝ, ‖Fψ B φ k (y - k / B)‖ ^ 2 ∧
    energy Ω B (ofTestFun B φ hφ) =
      ∫ k : ℝ, ((∫ y : ℝ, ‖deriv (fun z ↦ Fψ B φ k (z - k / B)) y‖ ^ 2) +
        (∫ y : ℝ, ‖((B * y : ℝ) : ℂ) * Fψ B φ k (y - k / B)‖ ^ 2)) := by
  obtain ⟨hφ_cd, hφ_cs, hφ_ts⟩ := isTestFunOn_iff.mp hφ
  obtain ⟨R, _, hsub⟩ := exists_radius_tsupport_subset hφ_cs
  have hvan {x₀ x₁ : ℝ} (h : R < |x₀| ∨ R < |x₁|) : testGauge B φ (x₀, x₁) = 0 ∧
      testGaugeDeriv0 B φ (x₀, x₁) = 0 ∧ testGaugeMag1 B φ (x₀, x₁) = 0 := by
    have hn := notMem_tsupport_of_radius hsub h
    exact ⟨by simp [testGauge, image_eq_zero_of_notMem_tsupport hn],
      by simp [testGaugeDeriv0, image_eq_zero_of_notMem_tsupport hn,
        partialDeriv_eq_zero_of_notMem_tsupport 0 hn],
      by simp [testGaugeMag1, magGrad_apply, image_eq_zero_of_notMem_tsupport hn,
        partialDeriv_eq_zero_of_notMem_tsupport 1 hn]⟩
  obtain ⟨hC0, hI0, hE0⟩ := integral_bochnerFourier_slice_sq (testGauge B φ)
    (continuous_testGauge B hφ_cd) fun _ _ h ↦ (hvan h).1
  obtain ⟨hCd, hId, hEd⟩ := integral_bochnerFourier_slice_sq (testGaugeDeriv0 B φ)
    (continuous_testGaugeDeriv0 B hφ_cd) fun _ _ h ↦ (hvan h).2.1
  obtain ⟨_, hIm, hEm⟩ := integral_bochnerFourier_slice_sq (testGaugeMag1 B φ)
    (continuous_testGaugeMag1 B hφ_cd) fun _ _ h ↦ (hvan h).2.2
  have hd_eq (k y) : deriv (fun z ↦ Fψ B φ k (z - k / B)) y =
      bochnerFourier (fun x₁ ↦ testGaugeDeriv0 B φ (y - k / B, x₁)) k :=
    (hasDerivAt_Fψ_shift B hφ_cd hφ_cs k y).deriv
  have hm_eq (k y) : ((B * y : ℝ) : ℂ) * Fψ B φ k (y - k / B) =
      bochnerFourier (fun x₁ ↦ testGaugeMag1 B φ (y - k / B, x₁)) k := by
    rw [bochnerFourier_deriv_snd_testGauge B hφ_cd hφ_cs (y - k / B) k]; congr 2
    field_simp [hB.ne']; ring
  have hsh_f (k) : ∫ y, ‖Fψ B φ k (y - k / B)‖ ^ 2 =
      ∫ x₀, ‖bochnerFourier (fun x₁ ↦ testGauge B φ (x₀, x₁)) k‖ ^ 2 :=
    integral_sub_right_eq_self (fun x₀ ↦ ‖Fψ B φ k x₀‖ ^ 2) (k / B)
  have hsh_d (k) : ∫ y, ‖deriv (fun z ↦ Fψ B φ k (z - k / B)) y‖ ^ 2 =
      ∫ x₀, ‖bochnerFourier (fun x₁ ↦ testGaugeDeriv0 B φ (x₀, x₁)) k‖ ^ 2 := by
    simp_rw [hd_eq]; exact integral_sub_right_eq_self
      (fun x₀ ↦ ‖bochnerFourier (fun x₁ ↦ testGaugeDeriv0 B φ (x₀, x₁)) k‖ ^ 2) (k / B)
  have hsh_m (k) : ∫ y, ‖((B * y : ℝ) : ℂ) * Fψ B φ k (y - k / B)‖ ^ 2 =
      ∫ x₀, ‖bochnerFourier (fun x₁ ↦ testGaugeMag1 B φ (x₀, x₁)) k‖ ^ 2 := by
    simp_rw [hm_eq]; exact integral_sub_right_eq_self
      (fun x₀ ↦ ‖bochnerFourier (fun x₁ ↦ testGaugeMag1 B φ (x₀, x₁)) k‖ ^ 2) (k / B)
  have hnp (p : ℝ × ℝ) : ‖testGaugePhase B p‖ = 1 := by
    rw [testGaugePhase, show -Complex.I * (((B / 2) * p.1 * p.2 : ℝ) : ℂ) =
      (((-(B / 2 * p.1 * p.2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hval : ‖valueCLM Ω B (ofTestFun B φ hφ)‖ ^ 2 = ∫ p : ℝ × ℝ, ‖testGauge B φ p‖ ^ 2 := by
    rw [valueCLM_ofTestFun, norm_sq_toLp_of_isTestFunOn hφ,
      show ∫ x : R2, ‖φ x‖ ^ 2 = ∫ x : R2, ‖φ (e2.symm (e2 x))‖ ^ 2 from by simp,
      e2_mp.integral_comp' (g := fun p : ℝ × ℝ ↦ ‖φ (e2.symm p)‖ ^ 2)]
    exact integral_congr_ae (.of_forall fun p ↦ by
      dsimp only [testGauge]; rw [norm_mul, hnp, one_mul])
  have hint_g (G : ℝ × ℝ → ℂ) (hGc : Continuous G)
      (hGv : ∀ x₀ x₁, R < |x₀| ∨ R < |x₁| → G (x₀, x₁) = 0) :
      Integrable (fun p : ℝ × ℝ ↦ ‖G p‖ ^ 2) volume :=
    (continuous_norm.pow 2 |>.comp hGc).integrable_of_hasCompactSupport
      ((hasCompactSupport_prod_Icc R hGv).comp_left (by simp))
  have hen : energy Ω B (ofTestFun B φ hφ) =
      (∫ p : ℝ × ℝ, ‖testGaugeDeriv0 B φ p‖ ^ 2) + (∫ p : ℝ × ℝ, ‖testGaugeMag1 B φ p‖ ^ 2) := by
    rw [energy_ofTestFun, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hn : x ∉ tsupport φ := fun h ↦ hx (hφ_ts h)
        have hmg : magGrad B φ x = 0 := by ext j; simp [magGrad_apply,
          image_eq_zero_of_notMem_tsupport hn, partialDeriv_eq_zero_of_notMem_tsupport j hn]
        simp [hmg],
      show ∫ x : R2, ‖magGrad B φ x‖ ^ 2 = ∫ x : R2, ‖magGrad B φ (e2.symm (e2 x))‖ ^ 2 from by
        simp,
      e2_mp.integral_comp' (g := fun p : ℝ × ℝ ↦ ‖magGrad B φ (e2.symm p)‖ ^ 2),
      show (fun p : ℝ × ℝ ↦ ‖magGrad B φ (e2.symm p)‖ ^ 2) = fun p ↦
          ‖testGaugeDeriv0 B φ p‖ ^ 2 + ‖testGaugeMag1 B φ p‖ ^ 2 from funext fun p ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        dsimp only [testGaugeDeriv0, testGaugeMag1]; rw [norm_mul, norm_mul, hnp, one_mul, one_mul]
        congr 2; rw [magGrad_apply, vecPotential_apply_zero, e2_symm_one,
          show -Complex.I * partialDeriv 0 φ (e2.symm p) +
              (((-(B / 2) * p.2 : ℝ) : ℂ)) * φ (e2.symm p) = (-Complex.I) *
            (partialDeriv 0 φ (e2.symm p) - Complex.I * (((B / 2) * p.2 : ℝ) : ℂ) * φ (e2.symm p))
            by push_cast; ring_nf; rw [Complex.I_sq]; ring,
          norm_mul, norm_neg, Complex.norm_I, one_mul],
      integral_add (hint_g _ (continuous_testGaugeDeriv0 B hφ_cd) fun _ _ h ↦ (hvan h).2.1)
        (hint_g _ (continuous_testGaugeMag1 B hφ_cd) fun _ _ h ↦ (hvan h).2.2)]
  refine ⟨fun k ↦ ⟨hC0.comp ((continuous_id.sub continuous_const).prodMk continuous_const), by
      simp_rw [hd_eq]
      exact hCd.comp ((continuous_id.sub continuous_const).prodMk continuous_const)⟩,
    by simpa only [hsh_f] using hI0, by simpa only [hsh_d] using hId,
    by simpa only [hsh_m] using hIm,
    by rw [hval, ← hE0]; exact integral_congr_ae (.of_forall fun k ↦ (hsh_f k).symm), ?_⟩
  rw [hen, ← hEd, ← hEm, ← integral_add hId hIm]
  exact integral_congr_ae (.of_forall fun k ↦ by dsimp only; rw [hsh_d k, hsh_m k])

private lemma landauCoeff_ofTestFun_eq {Ω : Opens R2} (hfin : volume (Ω : Set R2) ≠ ⊤) (B : ℝ)
    {φ : R2 → ℂ} (hφ : IsTestFunOn Ω φ) (j : ℕ) (k : ℝ) :
    landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k =
      ∫ y : ℝ, (scaledHermite B j y : ℂ) * Fψ B φ k (y - k / B) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set R2)) := ⟨by simp [hfin.lt_top]⟩
  obtain ⟨hφ_cd, hφ_cs, _⟩ := isTestFunOn_iff.mp hφ
  obtain ⟨R, _, hsub⟩ := exists_radius_tsupport_subset hφ_cs
  rw [landauCoeff, L2.inner_def,
    setIntegral_congr_ae Ω.isOpen.measurableSet <| ((ae_restrict_iff' Ω.isOpen.measurableSet).mp
      ((memLp_landauMode Ω hfin B j k).coeFn_toLp.and (hφ.memLp 2).coeFn_toLp)).mono
      fun x hx hxΩ ↦ by obtain ⟨h1, h2⟩ := hx hxΩ; rw [h1, h2, RCLike.inner_apply, mul_comm],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hφ.eq_zero_of_notMem hx],
    show ∫ x : R2, starRingEnd ℂ (landauMode B j k x) * φ x =
        ∫ x : R2, starRingEnd ℂ (landauMode B j k (e2.symm (e2 x))) *
          φ (e2.symm (e2 x)) from by simp,
    e2_mp.integral_comp'
      (g := fun p : ℝ × ℝ ↦ starRingEnd ℂ (landauMode B j k (e2.symm p)) * φ (e2.symm p))]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (landauMode B j k (e2.symm p)) * φ (e2.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact ((Complex.continuous_conj.comp
        ((continuous_landauMode B j k).comp continuous_e2_symm)).mul
      (hφ_cd.continuous.comp continuous_e2_symm)).integrable_of_hasCompactSupport
      (hasCompactSupport_prod_Icc R (G := fun p : ℝ × ℝ ↦
        starRingEnd ℂ (landauMode B j k (e2.symm p)) * φ (e2.symm p)) fun x₀ x₁ h ↦ by
        simp [image_eq_zero_of_notMem_tsupport (notMem_tsupport_of_radius hsub h)])
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), integral_prod _ hint_prod]
  have hx₀_eq (x₀ : ℝ) : ∫ x₁ : ℝ, starRingEnd ℂ (landauMode B j k (e2.symm (x₀, x₁))) *
      φ (e2.symm (x₀, x₁)) = (scaledHermite B j (x₀ + k / B) : ℂ) * Fψ B φ k x₀ := by
    have hsplit (x₁ : ℝ) : starRingEnd ℂ (landauMode B j k (e2.symm (x₀, x₁))) *
        φ (e2.symm (x₀, x₁)) =
        (scaledHermite B j (x₀ + k / B) : ℂ) * (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
          (Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I) * testGauge B φ (x₀, x₁))) := by
      dsimp only [landauMode, testGauge, testGaugePhase]
      rw [e2_symm_zero, e2_symm_one]; dsimp only
      rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.real_smul,
        show Complex.exp (-Complex.I * (((k + (B / 2) * x₀) * x₁ : ℝ) : ℂ)) =
          Complex.exp (-((x₁ * k : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-Complex.I * (((B / 2) * x₀ * x₁ : ℝ) : ℂ)) from by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    simp_rw [hsplit, integral_const_mul, Fψ, bochnerFourier_real_eq, Complex.real_smul,
      ← integral_const_mul]
  simp_rw [hx₀_eq]
  rw [← integral_sub_right_eq_self (fun x₀ ↦ (scaledHermite B j (x₀ + k / B) : ℂ) * Fψ B φ k x₀)
    (k / B)]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [sub_add_cancel])

private lemma integral_div_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} (hB : 0 < B) (f : ℝ → E) :
    ∫ u : ℝ, f (u / Real.sqrt B) = Real.sqrt B • ∫ y : ℝ, f y := by
  have h := Measure.integral_comp_mul_left (fun u ↦ f (u / Real.sqrt B)) (Real.sqrt B)
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg B))] at h
  simp_rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hB).ne'] at h
  have h1 := congrArg (Real.sqrt B • ·) h
  rwa [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hB).ne', one_smul, eq_comm] at h1

private lemma tsum_landauCoeff_ofTestFun_eq {Ω : Opens R2} (hfin : volume (Ω : Set R2) ≠ ⊤)
    {B : ℝ} (hB : 0 < B) {φ : R2 → ℂ} (hφ : IsTestFunOn Ω φ) :
    (∀ j : ℕ, MemLp (landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j) 2 volume) ∧
    Summable (fun j : ℕ ↦ ∫ k : ℝ, ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2) ∧
    ∑' j : ℕ, ∫ k : ℝ, ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2 =
      ‖valueCLM Ω B (ofTestFun B φ hφ)‖ ^ 2 := by
  obtain ⟨_, hφ_cs, _⟩ := isTestFunOn_iff.mp hφ
  obtain ⟨R, _, hsub⟩ := exists_radius_tsupport_subset hφ_cs
  obtain ⟨hCg, hIg, _, _, hVal, _⟩ := energy_and_norm_sq_ofTestFun_eq_Fψ hB hφ
  have hvan (k y : ℝ) (hn : y ∉ Icc (k / B - R) (k / B + R)) : Fψ B φ k (y - k / B) = 0 := by
    have hnot : ∀ x₁, e2.symm (y - k / B, x₁) ∉ tsupport φ := fun x₁ ↦
      notMem_tsupport_of_radius hsub (Or.inl (lt_of_not_ge fun hle ↦ hn (by
        have := abs_le.mp hle; constructor <;> linarith)))
    simp [Fψ, show (fun x₁ ↦ testGauge B φ (y - k / B, x₁)) = 0 from funext fun x₁ ↦ by
      simp [testGauge, image_eq_zero_of_notMem_tsupport (hnot x₁)]]
  have hk_sum (k : ℝ) : Summable (fun j : ℕ ↦
      ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2) ∧
      ∑' j : ℕ, ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2 =
        ∫ y : ℝ, ‖Fψ B φ k (y - k / B)‖ ^ 2 := by
    let g : ℝ → ℂ := fun y ↦ Fψ B φ k (y - k / B)
    let hfun : ℝ → ℂ := fun u ↦ ((B ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * g (u / Real.sqrt B)
    have hfun_cs := hasCompactSupport_of_vanish_Icc (f := hfun)
      (a := (k / B - R) * Real.sqrt B) (b := (k / B + R) * Real.sqrt B) fun u hn ↦ by
        have hsq := Real.sqrt_pos.mpr hB
        simp [hfun, g, hvan k (u / Real.sqrt B) fun ⟨h1, h2⟩ ↦ hn
          ⟨(le_div_iff₀ hsq).mp h1, (div_le_iff₀ hsq).mp h2⟩]
    have hfun_mem : MemLp hfun 2 volume :=
      (continuous_const.mul ((hCg k).1.comp (continuous_id.div_const _))).memLp_of_hasCompactSupport
        hfun_cs
    let hLp : Lp ℂ 2 volume := hfun_mem.toLp hfun
    have hinner (j : ℕ) : landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k =
        ⟪TauCeti.hermiteFunctionLp ℂ j, hLp⟫_ℂ := by
      rw [landauCoeff_ofTestFun_eq hfin B hφ j k, L2.inner_def,
        show ∫ u : ℝ, ⟪TauCeti.hermiteFunctionLp ℂ j u, hLp u⟫_ℂ =
            ∫ u : ℝ, (TauCeti.hermiteFunction j u : ℂ) * hfun u from
          integral_congr_ae <| ((TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) j).and
            hfun_mem.coeFn_toLp).mono fun u ⟨h1, h2⟩ ↦ by
              dsimp only [hLp]; rw [RCLike.algebraMap_eq_ofReal] at h1; dsimp only at h1
              rw [h1, h2, RCLike.inner_apply, RCLike.conj_ofReal]; exact mul_comm _ _,
        show (fun y : ℝ ↦ (scaledHermite B j y : ℂ) * g y) = fun y ↦
            ((B ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
              ((TauCeti.hermiteFunction j (Real.sqrt B * y) : ℂ) * g y) from
          funext fun y ↦ by dsimp only [scaledHermite]; push_cast; ring,
        integral_const_mul,
        show (fun u : ℝ ↦ (TauCeti.hermiteFunction j u : ℂ) * hfun u) = fun u ↦
            ((B ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
              ((TauCeti.hermiteFunction j u : ℂ) * g (u / Real.sqrt B)) from funext fun u ↦ by
          dsimp only [hfun]; ring,
        integral_const_mul]
      have hch := integral_div_sqrt hB (fun y ↦ (TauCeti.hermiteFunction j (Real.sqrt B * y) : ℂ) *
        g y)
      simp_rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hB).ne'] at hch
      rw [hch, Complex.real_smul, ← mul_assoc,
        show ((B ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (Real.sqrt B : ℂ) = ((B ^ (1 / 4 : ℝ) : ℝ) : ℂ) by
          rw [← Complex.ofReal_mul]; congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB]; norm_num]
    have hnorm : ‖hLp‖ ^ 2 = ∫ y : ℝ, ‖g y‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral hLp,
        integral_congr_ae (hfun_mem.coeFn_toLp.mono fun u hu ↦ by rw [hu])]
      simp_rw [hfun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hB.le _),
        mul_pow, integral_const_mul, integral_div_sqrt hB (fun y ↦ ‖g y‖ ^ 2), smul_eq_mul,
        ← mul_assoc, show (B ^ (-(1 / 4 : ℝ))) ^ 2 * Real.sqrt B = 1 from by
          rw [← Real.rpow_two, ← Real.rpow_mul hB.le, Real.sqrt_eq_rpow, ← Real.rpow_add hB]
          norm_num,
        one_mul]
    simp_rw [hinner]
    exact ⟨TauCeti.summable_norm_sq_inner_hermiteFunctionLp hLp,
      (TauCeti.tsum_norm_sq_inner_hermiteFunctionLp hLp).trans hnorm⟩
  have hswap : ∫⁻ k : ℝ, ∑' j : ℕ, ENNReal.ofReal
        (‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2) =
      ∑' j : ℕ, ∫⁻ k : ℝ, ENNReal.ofReal
        (‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2) :=
    lintegral_tsum fun j ↦ (ENNReal.continuous_ofReal.comp
      ((continuous_landauCoeff hfin _ j).norm.pow 2)).measurable.aemeasurable
  have hRHS : ∫⁻ k : ℝ, ∑' j : ℕ, ENNReal.ofReal
        (‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2) =
      ENNReal.ofReal (‖valueCLM Ω B (ofTestFun B φ hφ)‖ ^ 2) := by
    simp_rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hk_sum _).1, (hk_sum _).2]
    rw [← ofReal_integral_eq_lintegral_ofReal hIg (.of_forall fun _ ↦ integral_nonneg fun _ ↦
      sq_nonneg _), hVal]
  have hmem (j : ℕ) : MemLp (landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j) 2 volume := by
    have hle : ∫⁻ k : ℝ, ENNReal.ofReal (‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2) ≤
        ENNReal.ofReal (‖valueCLM Ω B (ofTestFun B φ hφ)‖ ^ 2) := by
      rw [← hRHS, hswap]; exact le_tsum (f := fun j ↦ ∫⁻ k : ℝ,
        ENNReal.ofReal (‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2)) j
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_landauCoeff hfin _ j).aestronglyMeasurable).mpr ⟨((continuous_landauCoeff
        hfin _ j).norm.pow 2).aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun k ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)])
        (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  have hsum_int : Summable (fun j : ℕ ↦
      ∫ k : ℝ, ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖valueCLM Ω B (ofTestFun B φ hφ)‖ ^ 2)
      (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      fun N ↦ (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    simp_rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq (hmem _))
      (.of_forall fun _ ↦ sq_nonneg _)]
    rw [← hRHS, hswap]; exact sum_le_tsum (Finset.range N)
  refine ⟨hmem, hsum_int, (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum_int]
  simp_rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq (hmem _))
    (.of_forall fun _ ↦ sq_nonneg _)]
  rw [← hswap, hRHS]

private lemma exists_seq_toLp_tendsto {Ω : Opens R2} (B : ℝ)
    (f : Lp ℂ 2 (volume.restrict (Ω : Set R2))) :
    ∃ (φ : ℕ → R2 → ℂ) (hφ : ∀ m, IsTestFunOn Ω (φ m)),
      Tendsto (fun m ↦ ((hφ m).memLp 2).toLp (φ m)) atTop (𝓝 f) := by
  have hex : ∀ m : ℕ, ∃ (φ : R2 → ℂ) (hφ : IsTestFunOn Ω φ),
      ‖(hφ.memLp 2).toLp φ - f‖ < 1 / ((m : ℝ) + 1) := fun m ↦ by
    obtain ⟨v, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp ((denseRange_valueCLM Ω B).closure_eq ▸
      Set.mem_univ f) (1 / (2 * ((m : ℝ) + 1))) (by positivity)
    obtain ⟨ψ, hψ, hlim⟩ := exists_seq_ofTestFun_tendsto u
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (((valueCLM Ω B).continuous.tendsto u).comp hlim)
      (1 / (2 * ((m : ℝ) + 1))) (by positivity)
    refine ⟨ψ n, hψ n, ?_⟩; rw [← valueCLM_ofTestFun B (ψ n) (hψ n)]
    have htri := norm_sub_le (valueCLM Ω B (ofTestFun B (ψ n) (hψ n)) - valueCLM Ω B u)
      (f - valueCLM Ω B u)
    rw [sub_sub_sub_cancel_right] at htri
    calc ‖valueCLM Ω B (ofTestFun B (ψ n) (hψ n)) - f‖
        ≤ ‖valueCLM Ω B (ofTestFun B (ψ n) (hψ n)) - valueCLM Ω B u‖ +
            ‖f - valueCLM Ω B u‖ := htri
      _ < 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) :=
          add_lt_add (by simpa [dist_eq_norm] using hn n le_rfl) (by simpa [dist_eq_norm] using hu)
      _ = 1 / ((m : ℝ) + 1) := by field_simp; ring
  choose φ hφ hbd using hex
  refine ⟨φ, hφ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  exact ⟨M, fun m hm ↦ (dist_eq_norm _ _).trans_lt ((hbd m).trans (lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) hM))⟩

private lemma memLp_and_norm_sq_landauCoeff_le {Ω : Opens R2} (hfin : volume (Ω : Set R2) ≠ ⊤)
    {B : ℝ} (hB : 0 < B) (f : Lp ℂ 2 (volume.restrict (Ω : Set R2))) (j : ℕ) :
    MemLp (landauCoeff Ω B hfin f j) 2 volume ∧
      ∫ k : ℝ, ‖landauCoeff Ω B hfin f j k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_toLp_tendsto B f
  have hpt (k : ℝ) : Tendsto (fun m ↦ ENNReal.ofReal
      (‖landauCoeff Ω B hfin (((hφ m).memLp 2).toLp (φ m)) j k‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (‖landauCoeff Ω B hfin f j k‖ ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((continuous_const.inner continuous_id).tendsto f).comp hlim).norm.pow 2)
  have hm_le (m : ℕ) : ∫⁻ k : ℝ, ENNReal.ofReal
      (‖landauCoeff Ω B hfin (((hφ m).memLp 2).toLp (φ m)) j k‖ ^ 2) ≤
      ENNReal.ofReal (‖((hφ m).memLp 2).toLp (φ m)‖ ^ 2) := by
    obtain ⟨hmem, hsum, hts⟩ := tsum_landauCoeff_ofTestFun_eq hfin hB (hφ m)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq (hmem j))
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal <| (hsum.le_tsum j fun _ _ ↦ integral_nonneg fun _ ↦
      sq_nonneg _).trans_eq (by rw [hts, valueCLM_ofTestFun])
  have hfatou : ∫⁻ k : ℝ, ENNReal.ofReal (‖landauCoeff Ω B hfin f j k‖ ^ 2) ≤
      ENNReal.ofReal (‖f‖ ^ 2) :=
    calc ∫⁻ k : ℝ, ENNReal.ofReal (‖landauCoeff Ω B hfin f j k‖ ^ 2)
        = ∫⁻ k : ℝ, liminf (fun m ↦ ENNReal.ofReal
            (‖landauCoeff Ω B hfin (((hφ m).memLp 2).toLp (φ m)) j k‖ ^ 2)) atTop := by
          congr 1; ext k; exact (hpt k).liminf_eq.symm
      _ ≤ liminf (fun m ↦ ∫⁻ k : ℝ, ENNReal.ofReal
            (‖landauCoeff Ω B hfin (((hφ m).memLp 2).toLp (φ m)) j k‖ ^ 2)) atTop :=
          lintegral_liminf_le fun m ↦ ENNReal.continuous_ofReal.measurable.comp
            ((continuous_landauCoeff (B := B) hfin _ j).measurable.norm.pow_const 2)
      _ ≤ liminf (fun m ↦ ENNReal.ofReal (‖((hφ m).memLp 2).toLp (φ m)‖ ^ 2)) atTop :=
          liminf_le_liminf (Eventually.of_forall hm_le)
      _ = ENNReal.ofReal (‖f‖ ^ 2) :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.norm.pow 2)).liminf_eq
  have hint : Integrable (fun k : ℝ ↦ ‖landauCoeff Ω B hfin f j k‖ ^ 2) volume :=
    ⟨((continuous_landauCoeff hfin f j).norm.pow 2).aestronglyMeasurable,
      lt_of_le_of_lt (lintegral_mono fun k ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)])
        (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (continuous_landauCoeff hfin f j).aestronglyMeasurable).mpr hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
  exact hfatou

private def landauCoeffCLM (Ω : Opens R2) (hfin : volume (Ω : Set R2) ≠ ⊤) {B : ℝ} (hB : 0 < B)
    (j : ℕ) : Lp ℂ 2 (volume.restrict (Ω : Set R2)) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.toLp (landauCoeff Ω B hfin f j)
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_and_norm_sq_landauCoeff_le hfin hB (f + g) j).1.coeFn_toLp,
          (memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.coeFn_toLp,
          (memLp_and_norm_sq_landauCoeff_le hfin hB g j).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.toLp _)
            ((memLp_and_norm_sq_landauCoeff_le hfin hB g j).1.toLp _)] with k hfg hf hg hsum
        rw [hfg, hsum, Pi.add_apply, hf, hg]; simp [landauCoeff, inner_add_right]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_and_norm_sq_landauCoeff_le hfin hB (c • f) j).1.coeFn_toLp,
          (memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.toLp _)]
          with k hcf hf hsm
        rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hf]
        simp [landauCoeff, inner_smul_right] }
    1 fun f ↦ by
      change ‖(memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.toLp
        (landauCoeff Ω B hfin f j)‖ ≤ 1 * ‖f‖
      have hint_eq : ∫ k : ℝ, ‖(memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.toLp
            (landauCoeff Ω B hfin f j) k‖ ^ 2 = ∫ k : ℝ, ‖landauCoeff Ω B hfin f j k‖ ^ 2 :=
        integral_congr_ae ((memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.coeFn_toLp.mono
          fun k hk ↦ by dsimp only; rw [hk])
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_lp_eq_integral, hint_eq]
      exact (memLp_and_norm_sq_landauCoeff_le hfin hB f j).2

private lemma norm_sq_landauCoeffCLM {Ω : Opens R2} (hfin : volume (Ω : Set R2) ≠ ⊤)
    {B : ℝ} (hB : 0 < B) (j : ℕ) (f : Lp ℂ 2 (volume.restrict (Ω : Set R2))) :
    ‖landauCoeffCLM Ω hfin hB j f‖ ^ 2 = ∫ k : ℝ, ‖landauCoeff Ω B hfin f j k‖ ^ 2 := by
  change ‖(memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.toLp (landauCoeff Ω B hfin f j)‖ ^ 2 = _
  rw [norm_sq_lp_eq_integral]
  exact integral_congr_ae ((memLp_and_norm_sq_landauCoeff_le hfin hB f j).1.coeFn_toLp.mono
    fun k hk ↦ by dsimp only; rw [hk])


private lemma inner_ofRealCLM_lp {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪(Complex.ofRealCLM.comp_memLp' hf).toLp _, (Complex.ofRealCLM.comp_memLp' hg).toLp _⟫_ℂ =
      ((∫ y : ℝ, f y * g y : ℝ) : ℂ) := by
  rw [L2.inner_def, integral_congr_ae (((Complex.ofRealCLM.comp_memLp' hf).coeFn_toLp.and
      (Complex.ofRealCLM.comp_memLp' hg).coeFn_toLp).mono fun y ⟨h1, h2⟩ ↦ by
        dsimp only [Function.comp_apply, Complex.ofRealCLM_apply] at h1 h2 ⊢
        rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
        exact (Complex.ofReal_mul _ _).symm : _ =ᵐ[volume] fun y ↦ Complex.ofRealCLM ((f * g) y)),
    Complex.ofRealCLM.integral_comp_comm (hf.integrable_mul hg)]; rfl

private lemma inner_ofRealCLM_lp_complex {f : ℝ → ℝ} (hf : MemLp f 2 volume) {g : ℝ → ℂ}
    (hg : MemLp g 2 volume) :
    ⟪(Complex.ofRealCLM.comp_memLp' hf).toLp _, hg.toLp g⟫_ℂ = ∫ y : ℝ, (f y : ℂ) * g y := by
  rw [L2.inner_def]
  exact integral_congr_ae (((Complex.ofRealCLM.comp_memLp' hf).coeFn_toLp.and
    hg.coeFn_toLp).mono fun y ⟨h1, h2⟩ ↦ by
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply] at h1 ⊢
      rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm])

private lemma integral_oscillator_scaledHermite {B : ℝ} (hB : 0 < B) (m n : ℕ) :
    ∫ y : ℝ, (deriv (scaledHermite B m) y * deriv (scaledHermite B n) y +
      (B * y * scaledHermite B m y) * (B * y * scaledHermite B n y)) =
      if m = n then B * (2 * (n : ℝ) + 1) else 0 := by
  have hd : Integrable (fun y ↦ deriv (scaledHermite B m) y * deriv (scaledHermite B n) y) volume :=
    (memLp_deriv_scaledHermite hB m).integrable_mul (memLp_deriv_scaledHermite hB n)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ ↦ ⟨_, hasDerivAt_scaledHermite B m y⟩ |> DifferentiableAt.hasDerivAt)
    (fun y _ ↦ (hasDerivAt_deriv_scaledHermite hB n y).congr_deriv
      (hasDerivAt_deriv_scaledHermite hB n y).deriv.symm)
    (integrable_scaledHermite_mul_deriv_deriv hB m n) hd
    ((memLp_scaledHermite hB m).integrable_mul (memLp_deriv_scaledHermite hB n))
  have hm : Integrable (fun y ↦ (B * y * scaledHermite B m y) * (B * y * scaledHermite B n y))
      volume :=
    (((memLp_mul_scaledHermite hB m).integrable_mul (memLp_mul_scaledHermite hB n)).const_mul
      (B ^ 2)).congr (.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  have hjoin : (- ∫ y, scaledHermite B m y * deriv (deriv (scaledHermite B n)) y) +
      ∫ y, (B * y * scaledHermite B m y) * (B * y * scaledHermite B n y) =
      ∫ y, (-(scaledHermite B m y * deriv (deriv (scaledHermite B n)) y) +
        (B * y * scaledHermite B m y) * (B * y * scaledHermite B n y)) := by
    rw [← integral_neg]
    exact (integral_add (integrable_scaledHermite_mul_deriv_deriv hB m n).neg hm).symm
  rw [integral_add hd hm, show ∫ y, deriv (scaledHermite B m) y * deriv (scaledHermite B n) y =
      - ∫ y, scaledHermite B m y * deriv (deriv (scaledHermite B n)) y from by linarith,
    hjoin, show (fun y ↦ -(scaledHermite B m y * deriv (deriv (scaledHermite B n)) y) +
        (B * y * scaledHermite B m y) * (B * y * scaledHermite B n y)) =
      fun y ↦ B * (2 * (n : ℝ) + 1) * (scaledHermite B m y * scaledHermite B n y) from
      funext fun y ↦ by rw [(hasDerivAt_deriv_scaledHermite hB n y).deriv]; ring,
    integral_const_mul, integral_scaledHermite_mul hB m n]
  split_ifs <;> simp

private noncomputable def oscMode {B : ℝ} (hB : 0 < B) (j : ℕ) :
    PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure ℝ)) :=
  let c : ℂ := ((Real.sqrt (B * (2 * (j : ℝ) + 1)))⁻¹ : ℝ)
  WithLp.toLp 2 (Fin.cases
    (c • (Complex.ofRealCLM.comp_memLp' (memLp_deriv_scaledHermite hB j)).toLp _)
    fun _ ↦ c • (Complex.ofRealCLM.comp_memLp' ((memLp_mul_scaledHermite hB j).const_mul B)).toLp _)

private lemma orthonormal_oscMode {B : ℝ} (hB : 0 < B) : Orthonormal ℂ (oscMode hB) := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  have hpos_m : 0 < B * (2 * (m : ℝ) + 1) := by positivity
  let cm : ℝ := (Real.sqrt (B * (2 * (m : ℝ) + 1)))⁻¹
  let cn : ℝ := (Real.sqrt (B * (2 * (n : ℝ) + 1)))⁻¹
  have h0 : ⟪(oscMode hB m) 0, (oscMode hB n) 0⟫_ℂ = ((cm * cn *
      ∫ y : ℝ, deriv (scaledHermite B m) y * deriv (scaledHermite B n) y : ℝ) : ℂ) := by
    rw [show (oscMode hB m) 0 = (cm : ℂ) • _ from rfl,
      show (oscMode hB n) 0 = (cn : ℂ) • _ from rfl,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_ofRealCLM_lp (memLp_deriv_scaledHermite hB m) (memLp_deriv_scaledHermite hB n)]
    push_cast; ring
  have h1 : ⟪(oscMode hB m) 1, (oscMode hB n) 1⟫_ℂ = ((cm * cn *
      ∫ y : ℝ, (B * y * scaledHermite B m y) * (B * y * scaledHermite B n y) : ℝ) : ℂ) := by
    rw [show (oscMode hB m) 1 = (cm : ℂ) • _ from rfl,
      show (oscMode hB n) 1 = (cn : ℂ) • _ from rfl,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_ofRealCLM_lp ((memLp_mul_scaledHermite hB m).const_mul B)
        ((memLp_mul_scaledHermite hB n).const_mul B),
      show ∫ y : ℝ, (B * (y * scaledHermite B m y)) * (B * (y * scaledHermite B n y)) =
        ∫ y : ℝ, (B * y * scaledHermite B m y) * (B * y * scaledHermite B n y) from
        integral_congr_ae (.of_forall fun _ ↦ by ring)]; push_cast; ring
  have hd : Integrable (fun y ↦ deriv (scaledHermite B m) y * deriv (scaledHermite B n) y) volume :=
    (memLp_deriv_scaledHermite hB m).integrable_mul (memLp_deriv_scaledHermite hB n)
  have hm : Integrable (fun y ↦ (B * y * scaledHermite B m y) * (B * y * scaledHermite B n y))
      volume :=
    (((memLp_mul_scaledHermite hB m).integrable_mul (memLp_mul_scaledHermite hB n)).const_mul
      (B ^ 2)).congr (.of_forall fun _ ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [PiLp.inner_apply, Fin.sum_univ_two, h0, h1, ← Complex.ofReal_add, ← mul_add,
    ← integral_add hd hm, integral_oscillator_scaledHermite hB m n]
  by_cases hmn : m = n
  · subst hmn; simp only [ite_true]
    rw [show cm * cm * (B * (2 * (m : ℝ) + 1)) = 1 from by
      dsimp only [cm]; rw [← sq, inv_pow, Real.sq_sqrt hpos_m.le, inv_mul_cancel₀ hpos_m.ne'],
      Complex.ofReal_one]
  · simp [hmn]

private lemma sum_oscillator_scaledHermite_le {Ω : Opens R2} (hfin : volume (Ω : Set R2) ≠ ⊤)
    {B : ℝ} (hB : 0 < B) {φ : R2 → ℂ} (hφ : IsTestFunOn Ω φ) (M : ℕ) :
    ∑ j ∈ Finset.range M, B * (2 * (j : ℝ) + 1) *
        ∫ k : ℝ, ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2 ≤
      energy Ω B (ofTestFun B φ hφ) := by
  obtain ⟨hφ_cd, hφ_cs, _⟩ := isTestFunOn_iff.mp hφ
  obtain ⟨R, _, hsub⟩ := exists_radius_tsupport_subset hφ_cs
  obtain ⟨hCg, _, hId, hIm, _, hEn⟩ := energy_and_norm_sq_ofTestFun_eq_Fψ hB hφ
  obtain ⟨hmem, _, _⟩ := tsum_landauCoeff_ofTestFun_eq hfin hB hφ
  have hk_le (k : ℝ) : ∑ j ∈ Finset.range M, B * (2 * (j : ℝ) + 1) *
        ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2 ≤
      (∫ y : ℝ, ‖deriv (fun z ↦ Fψ B φ k (z - k / B)) y‖ ^ 2) +
        (∫ y : ℝ, ‖((B * y : ℝ) : ℂ) * Fψ B φ k (y - k / B)‖ ^ 2) := by
    let g : ℝ → ℂ := fun y ↦ Fψ B φ k (y - k / B); let g' : ℝ → ℂ := deriv g
    have hdg (y : ℝ) : HasDerivAt g (g' y) y :=
      let h := hasDerivAt_Fψ_shift B hφ_cd hφ_cs k y; h.congr_deriv h.deriv.symm
    have hvan (y : ℝ) (hn : y ∉ Icc (k / B - R) (k / B + R)) : g y = 0 ∧ g' y = 0 := by
      have hnot : ∀ x₁, e2.symm (y - k / B, x₁) ∉ tsupport φ := fun x₁ ↦
        notMem_tsupport_of_radius hsub (Or.inl (lt_of_not_ge fun hle ↦ hn (by
          have := abs_le.mp hle; constructor <;> linarith)))
      have hz0 : (fun x₁ ↦ testGauge B φ (y - k / B, x₁)) = 0 := funext fun x₁ ↦ by
        simp [testGauge, image_eq_zero_of_notMem_tsupport (hnot x₁)]
      have hzd : (fun x₁ ↦ testGaugeDeriv0 B φ (y - k / B, x₁)) = 0 := funext fun x₁ ↦ by
        simp [testGaugeDeriv0, image_eq_zero_of_notMem_tsupport (hnot x₁),
          partialDeriv_eq_zero_of_notMem_tsupport 0 (hnot x₁)]
      exact ⟨by dsimp only [g, Fψ]; rw [hz0]; simp, by
        rw [show g' y = deriv g y from rfl, (hasDerivAt_Fψ_shift B hφ_cd hφ_cs k y).deriv, hzd]
        simp⟩
    have hg_cs := hasCompactSupport_of_vanish_Icc (f := g)
      (a := k / B - R) (b := k / B + R) fun y hn ↦ (hvan y hn).1
    have hg'_cs := hasCompactSupport_of_vanish_Icc (f := g')
      (a := k / B - R) (b := k / B + R) fun y hn ↦ (hvan y hn).2
    have hmg_c : Continuous (fun y : ℝ ↦ ((B * y : ℝ) : ℂ) * g y) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).mul (hCg k).1
    have hg'_mem : MemLp g' 2 volume := (hCg k).2.memLp_of_hasCompactSupport hg'_cs
    have hmg_mem : MemLp (fun y : ℝ ↦ ((B * y : ℝ) : ℂ) * g y) 2 volume :=
      hmg_c.memLp_of_hasCompactSupport (hasCompactSupport_of_vanish_Icc
        (a := k / B - R) (b := k / B + R) fun y hn ↦ by simp [(hvan y hn).1])
    let G : PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure ℝ)) :=
      WithLp.toLp 2 (Fin.cases (hg'_mem.toLp g') fun _ ↦ hmg_mem.toLp _)
    have hG_norm : ‖G‖ ^ 2 = (∫ y : ℝ, ‖g' y‖ ^ 2) + (∫ y : ℝ, ‖((B * y : ℝ) : ℂ) * g y‖ ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, show G 0 = hg'_mem.toLp g' from rfl,
        show G 1 = hmg_mem.toLp _ from rfl, norm_sq_lp_eq_integral, norm_sq_lp_eq_integral]
      congr 1
      · exact integral_congr_ae (hg'_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
      · exact integral_congr_ae (hmg_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
    have hinner_eq (j : ℕ) : ‖⟪oscMode hB j, G⟫_ℂ‖ ^ 2 =
        B * (2 * (j : ℝ) + 1) * ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2 := by
      have hpos : 0 < B * (2 * (j : ℝ) + 1) := by positivity
      let c : ℝ := (Real.sqrt (B * (2 * (j : ℝ) + 1)))⁻¹
      have hdh_c : Continuous (deriv (scaledHermite B j)) :=
        Differentiable.continuous fun y ↦ ⟨_, hasDerivAt_deriv_scaledHermite hB j y⟩
      have hd2h_c : Continuous (deriv (deriv (scaledHermite B j))) := by
        rw [show deriv (deriv (scaledHermite B j)) = fun y ↦
            B ^ 2 * y ^ 2 * scaledHermite B j y - B * (2 * (j : ℝ) + 1) * scaledHermite B j y from
          funext fun y ↦ (hasDerivAt_deriv_scaledHermite hB j y).deriv]
        exact ((continuous_const.mul (continuous_pow 2)).mul (continuous_scaledHermite B j)).sub
          (continuous_const.mul (continuous_scaledHermite B j))
      have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := fun y : ℝ ↦ Complex.ofReal (deriv (scaledHermite B j) y)) (v := g)
        (u' := fun y : ℝ ↦ Complex.ofReal (deriv (deriv (scaledHermite B j)) y)) (v' := g')
        (fun y _ ↦ ((hasDerivAt_deriv_scaledHermite hB j y).congr_deriv
          (hasDerivAt_deriv_scaledHermite hB j y).deriv.symm).ofReal_comp) (fun y _ ↦ hdg y)
        (((Complex.continuous_ofReal.comp hdh_c).mul (hCg k).2).integrable_of_hasCompactSupport
          hg'_cs.mul_left)
        (((Complex.continuous_ofReal.comp hd2h_c).mul (hCg k).1).integrable_of_hasCompactSupport
          hg_cs.mul_left)
        (((Complex.continuous_ofReal.comp hdh_c).mul (hCg k).1).integrable_of_hasCompactSupport
          hg_cs.mul_left)
      have h0 : ⟪(oscMode hB j) 0, G 0⟫_ℂ =
          (c : ℂ) * (- ∫ y : ℝ, Complex.ofReal (deriv (deriv (scaledHermite B j)) y) * g y) := by
        rw [show (oscMode hB j) 0 = (c : ℂ) • _ from rfl, show G 0 = hg'_mem.toLp g' from rfl,
          inner_smul_left, Complex.conj_ofReal,
          inner_ofRealCLM_lp_complex (memLp_deriv_scaledHermite hB j) hg'_mem, hibp]
      have h1 : ⟪(oscMode hB j) 1, G 1⟫_ℂ =
          (c : ℂ) * ∫ y : ℝ, ((B ^ 2 * y ^ 2 * scaledHermite B j y : ℝ) : ℂ) * g y := by
        rw [show (oscMode hB j) 1 = (c : ℂ) • _ from rfl, show G 1 = hmg_mem.toLp _ from rfl,
          inner_smul_left, Complex.conj_ofReal,
          inner_ofRealCLM_lp_complex ((memLp_mul_scaledHermite hB j).const_mul B) hmg_mem]
        congr 1; exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; push_cast; ring)
      have hi1 : Integrable (fun y : ℝ ↦ Complex.ofReal (deriv (deriv (scaledHermite B j)) y) * g y)
          volume := ((Complex.continuous_ofReal.comp hd2h_c).mul
        (hCg k).1).integrable_of_hasCompactSupport hg_cs.mul_left
      have hi2 : Integrable (fun y : ℝ ↦ ((B ^ 2 * y ^ 2 * scaledHermite B j y : ℝ) : ℂ) * g y)
          volume := ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_pow 2)).mul
        (continuous_scaledHermite B j))).mul (hCg k).1).integrable_of_hasCompactSupport
        hg_cs.mul_left
      have hjoin : (- ∫ y, Complex.ofReal (deriv (deriv (scaledHermite B j)) y) * g y) +
          ∫ y, ((B ^ 2 * y ^ 2 * scaledHermite B j y : ℝ) : ℂ) * g y =
          ∫ y, (-(Complex.ofReal (deriv (deriv (scaledHermite B j)) y) * g y) +
            ((B ^ 2 * y ^ 2 * scaledHermite B j y : ℝ) : ℂ) * g y) := by
        rw [← integral_neg]; exact (integral_add hi1.neg hi2).symm
      have hinn : ⟪oscMode hB j, G⟫_ℂ = ((c * (B * (2 * (j : ℝ) + 1)) : ℝ) : ℂ) *
            landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k := by
        rw [PiLp.inner_apply, Fin.sum_univ_two, h0, h1, ← mul_add, hjoin, show (fun y : ℝ ↦
              -(Complex.ofReal (deriv (deriv (scaledHermite B j)) y) * g y) +
                ((B ^ 2 * y ^ 2 * scaledHermite B j y : ℝ) : ℂ) * g y) =
            fun y ↦ Complex.ofReal (B * (2 * (j : ℝ) + 1)) *
              (Complex.ofReal (scaledHermite B j y) * g y) from funext fun y ↦ by
              rw [(hasDerivAt_deriv_scaledHermite hB j y).deriv]; push_cast; ring,
          integral_const_mul, ← landauCoeff_ofTestFun_eq hfin B hφ j k]; push_cast; ring
      rw [hinn, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      congr 1; dsimp only [c]
      rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le, inv_mul_eq_div, div_eq_iff hpos.ne']; ring
    have hb := (orthonormal_oscMode hB).sum_inner_products_le G (s := Finset.range M)
    simp_rw [hinner_eq] at hb; exact hb.trans_eq hG_norm
  have hint : Integrable (fun k : ℝ ↦ ∑ j ∈ Finset.range M, B * (2 * (j : ℝ) + 1) *
      ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2) volume :=
    MeasureTheory.integrable_finsetSum (Finset.range M)
      fun j _ ↦ (integrable_norm_sq (hmem j)).const_mul _
  calc ∑ j ∈ Finset.range M, B * (2 * (j : ℝ) + 1) *
        ∫ k : ℝ, ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2
      = ∫ k : ℝ, ∑ j ∈ Finset.range M, B * (2 * (j : ℝ) + 1) *
          ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2 := by
        rw [MeasureTheory.integral_finsetSum (Finset.range M) fun j _ ↦
          (integrable_norm_sq (hmem j)).const_mul _]
        exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
    _ ≤ _ := (integral_mono hint (hId.add hIm) hk_le).trans_eq hEn.symm

private def landauCutoff (B lam : ℝ) : ℕ :=
  if lam ≤ B then 0 else Nat.floor ((lam / B - 1) / 2) + 1

private lemma le_mul_add_one_of_landauCutoff_le {B lam : ℝ} (hB : 0 < B) {j : ℕ}
    (hj : landauCutoff B lam ≤ j) : lam ≤ B * (2 * (j : ℝ) + 1) := by
  dsimp only [landauCutoff] at hj; split_ifs at hj with hle
  · exact hle.trans (le_mul_of_one_le_right hB.le (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  · have hlt : (lam / B - 1) / 2 < (j : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hj)
    exact mul_comm _ B ▸ ((div_lt_iff₀ hB).mp (by linarith)).le

private lemma landau_sub_nonneg_of_lt_landauCutoff {B lam : ℝ} (hB : 0 < B) {j : ℕ}
    (hj : j < landauCutoff B lam) : 0 ≤ lam - B * (2 * (j : ℝ) + 1) := by
  dsimp only [landauCutoff] at hj; split_ifs at hj with hle
  · omega
  · have hpos : 0 < (lam / B - 1) / 2 := by have := (one_lt_div hB).mpr (lt_of_not_ge hle); linarith
    have hle2 : (j : ℝ) ≤ (lam / B - 1) / 2 :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans (Nat.floor_le hpos.le)
    linarith [(le_div_iff₀ hB).mp (by linarith : 2 * (j : ℝ) + 1 ≤ lam / B)]

private lemma lam_norm_sq_sub_energy_pos_le {Ω : Opens R2} (hfin : volume (Ω : Set R2) ≠ ⊤)
    {B : ℝ} (lam : ℝ) (hB : 0 < B) (u : FormDomain Ω B) :
    lam * ‖valueCLM Ω B u‖ ^ 2 - energy Ω B u ≤
      ∑ j ∈ Finset.range (landauCutoff B lam), (lam - B * (2 * (j : ℝ) + 1)) *
        ‖landauCoeffCLM Ω hfin hB j (valueCLM Ω B u)‖ ^ 2 := by
  let J := landauCutoff B lam
  have htest (φ : R2 → ℂ) (hφ : IsTestFunOn Ω φ) :
      lam * ‖valueCLM Ω B (ofTestFun B φ hφ)‖ ^ 2 - energy Ω B (ofTestFun B φ hφ) ≤
        ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
          ‖landauCoeffCLM Ω hfin hB j (valueCLM Ω B (ofTestFun B φ hφ))‖ ^ 2 := by
    obtain ⟨_, hsum, hts⟩ := tsum_landauCoeff_ofTestFun_eq hfin hB hφ
    let c : ℕ → ℝ := fun j ↦ ∫ k : ℝ, ‖landauCoeff Ω B hfin ((hφ.memLp 2).toLp φ) j k‖ ^ 2
    have hM (M : ℕ) (hJM : J ≤ M) :
        lam * ∑ j ∈ Finset.range M, c j - energy Ω B (ofTestFun B φ hφ) ≤
          ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) * c j := by
      have hosc := sum_oscillator_scaledHermite_le hfin hB hφ M
      have hsplit := (Finset.sum_range_add_sum_Ico (fun j ↦ B * (2 * (j : ℝ) + 1) * c j) hJM).symm
      have hico : ∑ j ∈ Finset.Ico J M, lam * c j ≤
          ∑ j ∈ Finset.Ico J M, B * (2 * (j : ℝ) + 1) * c j :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (le_mul_add_one_of_landauCutoff_le hB (Finset.mem_Ico.mp hj).1)
          (integral_nonneg fun _ ↦ sq_nonneg _)
      have hsplit_lam := (Finset.sum_range_add_sum_Ico (fun j ↦ lam * c j) hJM).symm
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, hsplit_lam]; linarith
    have hlim : Tendsto (fun M ↦ lam * ∑ j ∈ Finset.range M, c j - energy Ω B (ofTestFun B φ hφ))
        atTop (𝓝 (lam * ‖valueCLM Ω B (ofTestFun B φ hφ)‖ ^ 2 -
          energy Ω B (ofTestFun B φ hφ))) :=
      (tendsto_const_nhds.mul (hts ▸ hsum.hasSum.tendsto_sum_nat)).sub_const _
    simp_rw [valueCLM_ofTestFun, norm_sq_landauCoeffCLM] at hlim ⊢
    exact le_of_tendsto hlim ((Filter.eventually_atTop).mpr ⟨J, hM⟩)
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto u
  have hR : Tendsto (fun k ↦ ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
      ‖landauCoeffCLM Ω hfin hB j (valueCLM Ω B (ofTestFun B (φ k) (hφ k)))‖ ^ 2) atTop
      (𝓝 (∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
        ‖landauCoeffCLM Ω hfin hB j (valueCLM Ω B u)‖ ^ 2)) := by
    suffices ∀ s : Finset ℕ, Tendsto (fun k ↦ ∑ j ∈ s, (lam - B * (2 * (j : ℝ) + 1)) *
        ‖landauCoeffCLM Ω hfin hB j (valueCLM Ω B (ofTestFun B (φ k) (hφ k)))‖ ^ 2) atTop
        (𝓝 (∑ j ∈ s, (lam - B * (2 * (j : ℝ) + 1)) *
          ‖landauCoeffCLM Ω hfin hB j (valueCLM Ω B u)‖ ^ 2)) from this _
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (tendsto_const_nhds.mul (((((landauCoeffCLM Ω hfin hB j).comp
        (valueCLM Ω B)).continuous.norm.pow 2).tendsto u).comp hlim)).add ih
  exact le_of_tendsto_of_tendsto (tendsto_lam_norm_sq_sub_energy B lam hlim) hR
    (Eventually.of_forall fun k ↦ htest (φ k) (hφ k))

private lemma landau_sum_identity (B lam : ℝ) (K : ℕ) :
    lam ^ 2 / 4 - B * ∑ j ∈ Finset.range K, (lam - B * (2 * (j : ℝ) + 1)) =
      (lam / 2 - B * (K : ℝ)) ^ 2 := by
  induction K with
  | zero => simp; ring
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, Nat.cast_succ]; ring


private lemma rieszMean_berezin_one_pos_nonempty {Ω : Opens R2} (hne : (Ω : Set R2).Nonempty)
    (hfin : volume (Ω : Set R2) ≠ ⊤) {B : ℝ} (hB : 0 < B) (lam : ℝ) :
    rieszMean Ω B 1 lam ≤ (1 / (8 * Real.pi)) * volume.real (Ω : Set R2) * lam ^ 2 := by
  obtain ⟨basis, eigvec, hval, heig, _, _⟩ := exists_magnetic_hilbertBasis hne hfin B
  set n : ℕ := countingLt Ω B lam; let J := landauCutoff B lam
  rw [rieszMean_eq_finsetSum Ω B one_pos (finite_setOf_eigenvalue_lt hne hfin B lam)]
  simp_rw [Real.rpow_one]
  rw [Finset.sum_congr rfl fun k hk ↦
    lam_sub_eigenvalue_eq B lam hval heig (Finset.mem_Icc.mp hk).1]
  have h1 : ∑ k ∈ Finset.Icc 1 n,
      (lam * ‖valueCLM Ω B (eigvec (k - 1))‖ ^ 2 - energy Ω B (eigvec (k - 1))) ≤
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
        ‖landauCoeffCLM Ω hfin hB j (valueCLM Ω B (eigvec (k - 1)))‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ lam_norm_sq_sub_energy_pos_le hfin lam hB (eigvec (k - 1))
  have h2 : ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
        ‖landauCoeffCLM Ω hfin hB j (valueCLM Ω B (eigvec (k - 1)))‖ ^ 2 =
      ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
        ∑ m ∈ Finset.range n, ∫ k : ℝ, ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hval, norm_sq_landauCoeffCLM]; rw [← Finset.mul_sum]; congr 1
    exact sum_Icc_one_eq_range (fun m ↦ ∫ k : ℝ, ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2) n
  have h3 : ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
        ∑ m ∈ Finset.range n, ∫ k : ℝ, ‖landauCoeff Ω B hfin (basis m) j k‖ ^ 2 ≤
      ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
        (B * volume.real (Ω : Set R2) / (2 * Real.pi)) :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (sum_norm_sq_landauCoeff_le hfin hB j basis.orthonormal (Finset.range n)
        fun m _ ↦ (memLp_and_norm_sq_landauCoeff_le hfin hB (basis m) j).1)
      (landau_sub_nonneg_of_lt_landauCutoff hB (Finset.mem_range.mp hj))
  have hquad : B * ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) ≤ lam ^ 2 / 4 := by
    linarith [landau_sum_identity B lam J, sq_nonneg (lam / 2 - B * (J : ℝ))]
  calc _ ≤ ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1)) *
          (B * volume.real (Ω : Set R2) / (2 * Real.pi)) := h1.trans (h2 ▸ h3)
    _ = (B * ∑ j ∈ Finset.range J, (lam - B * (2 * (j : ℝ) + 1))) *
          (volume.real (Ω : Set R2) / (2 * Real.pi)) := by rw [← Finset.sum_mul]; ring
    _ ≤ (lam ^ 2 / 4) * (volume.real (Ω : Set R2) / (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_right hquad (by positivity)
    _ = (1 / (8 * Real.pi)) * volume.real (Ω : Set R2) * lam ^ 2 := by ring

/-- **Erdős–Loss–Vougalter `γ = 1` Berezin upper bound for positive constant magnetic fields**
(`B > 0`) on every finite-measure open set `Ω ⊆ ℝ²`. -/
theorem rieszMean_berezin_one_of_pos {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    {B : ℝ} (hB : 0 < B) {lam : ℝ} (hlam : 0 ≤ lam) :
    rieszMean Ω B 1 lam ≤
      (1 / (8 * Real.pi)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ 2 := by
  have := Real.pi_pos
  rcases (Ω : Set R2).eq_empty_or_nonempty with hemp | hne
  · have hbot : Ω = ⊥ := Opens.ext hemp; subst hbot; rw [rieszMean_bot]; positivity
  · rcases hlam.eq_or_lt with rfl | _
    · rw [rieszMean_eq_zero_of_nonpos _ _ _ le_rfl]; positivity
    · exact rieszMean_berezin_one_pos_nonempty hne hfin hB lam

/-- **Erdős–Loss–Vougalter `γ = 1` Berezin upper bound for negative constant magnetic fields**
(`B < 0`) by magnetic field-reversal symmetry. -/
theorem rieszMean_berezin_one_of_neg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    {B : ℝ} (hB : B < 0) {lam : ℝ} (hlam : 0 ≤ lam) :
    rieszMean Ω B 1 lam ≤
      (1 / (8 * Real.pi)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ 2 := by
  rw [← rieszMean_neg_field Ω B 1 lam]
  exact rieszMean_berezin_one_of_pos hfin (neg_pos.mpr hB) hlam

end MagneticDirichlet
