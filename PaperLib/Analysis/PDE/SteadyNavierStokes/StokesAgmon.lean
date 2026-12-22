/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SteadyNavierStokes.TemamForm

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.FiniteMeasure

/-!
# Galerkin Velocity Forms and Discrete Stokes--Agmon Convective Bounds

standard Lean axioms Galerkin restrictions of the velocity gradient and `L²` forms, the
discrete Stokes
operator on finite-dimensional velocity subspaces `Vh ≤ H¹₀(Ω; ℝ^d)`, nontrivial positive and
negative discrete Stokes--Agmon witnesses, and higher-order / `L²`-test convective bounds for
steady incompressible Navier--Stokes equations on bounded open `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`).

## Main declarations

- **Galerkin velocity forms & discrete Stokes operator**: `galerkinGradForm`, `galerkinL2Form`,
  `velocityDiscreteStokesOp`, `velocityDiscreteStokesOp_spec`.
- **Discrete Stokes--Agmon regularity & witnesses**: `SatisfiesDiscreteStokesAgmon`,
  `satisfiesDiscreteStokesAgmon_iff`, `exists_nontrivial_satisfiesDiscreteStokesAgmon`,
  `not_satisfiesDiscreteStokesAgmon_zero_of_nontrivial`.
- **Discrete Stokes--Agmon convective bounds**:
  `exists_abs_temamTrilinearForm_le_higherOrder`,
  `exists_abs_temamTrilinearForm_le_stokesAgmon_L2`,
  `exists_abs_temamTrilinearForm_discreteStokes_le`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section Helpers

private theorem holderTriple_3_6_2 : ENNReal.HolderTriple (3 : ℝ≥0∞) 6 2 := ⟨by
  rw [show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    show (3 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ =
      (1 + (2 : ℝ≥0∞)⁻¹) * (3 : ℝ≥0∞)⁻¹ by rw [add_mul, one_mul],
    show (1 : ℝ≥0∞) + (2 : ℝ≥0∞)⁻¹ = 3 * (2 : ℝ≥0∞)⁻¹ by
      rw [← ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]; ring,
    mul_comm (3 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    mul_one]⟩

private theorem holderTriple_2_2_1 : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by rw [inv_one, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩

private theorem holderTriple_2_top_2 : ENNReal.HolderTriple (2 : ℝ≥0∞) ⊤ 2 := ⟨by simp⟩

private theorem abs_half_sub_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |(1 / 2 : ℝ) * (a - b)| ≤ (1 / 2 : ℝ) * (A + B) := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [abs_sub a b]

private theorem higher_order_combine {a b d C6 Cag vL2 Rw zG : ℝ}
    (hC6 : 0 < C6) (hvL2 : 0 ≤ vL2) (hRw : 0 ≤ Rw) (hzG : 0 ≤ zG)
    (h1 : |a| ≤ d ^ 2 * C6 * Cag * vL2 * Rw * zG) (h2 : |b| ≤ d ^ 2 * Cag * vL2 * Rw * zG) :
    |(1 / 2 : ℝ) * (a - b)| ≤ (1 / 2 : ℝ) * d ^ 2 * (C6 + 1) * (Cag + 1) * vL2 * Rw * zG := by
  have htri := abs_half_sub_le h1 h2
  have hmono : (1 / 2 : ℝ) * d ^ 2 * (C6 + 1) * Cag ≤
      (1 / 2 : ℝ) * d ^ 2 * (C6 + 1) * (Cag + 1) := by nlinarith [sq_nonneg d]
  exact (by linarith : |(1 / 2 : ℝ) * (a - b)| ≤
      (1 / 2 : ℝ) * d ^ 2 * (C6 + 1) * Cag * (vL2 * Rw * zG)).trans
    ((mul_le_mul_of_nonneg_right hmono (mul_nonneg (mul_nonneg hvL2 hRw) hzG)).trans_eq (by ring))

private theorem abs_sum_sum_le {ι : Type*} [Fintype ι] (f : ι → ι → ℝ) (B : ℝ)
    (hf : ∀ i j, |f i j| ≤ B) :
    |∑ i : ι, ∑ j : ι, f i j| ≤ (Fintype.card ι : ℝ) ^ 2 * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hf i j).trans_eq <| by
        simp [Finset.sum_const, Finset.card_univ, sq]; ring

private theorem integrable_and_abs_integral_mul_mul_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q r s : ℝ≥0∞} [ENNReal.HolderTriple p q s]
    [ENNReal.HolderTriple s r 1] {f g h : α → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) (hh : MemLp h r μ) :
    Integrable (fun x ↦ f x * g x * h x) μ ∧ |∫ x, f x * g x * h x ∂μ| ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal * (eLpNorm h r μ).toReal := by
  have hfg : MemLp (f * g) s μ := hf.mul hg
  have hfgh : MemLp ((f * g) * h) 1 μ := hfg.mul hh
  have hint : Integrable (fun x ↦ f x * g x * h x) μ := memLp_one_iff_integrable.mp hfgh
  have h1 : |∫ x, f x * g x * h x ∂μ| ≤ (eLpNorm ((f * g) * h) 1 μ).toReal :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans_eq <| by
      rw [eLpNorm_one_eq_lintegral_eNorm hfgh.aestronglyMeasurable]
      change ∫ x, ‖f x * g x * h x‖ ∂μ = (∫⁻ x, ‖f x * g x * h x‖ₑ ∂μ).toReal
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hint,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h2 := (eLpNorm_smul_le_mul_eLpNorm (p := s) (q := r) (r := 1)
    hfg.aestronglyMeasurable hh.aestronglyMeasurable).trans
    (mul_le_mul_left (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := s)
      hf.aestronglyMeasurable hg.aestronglyMeasurable) _)
  exact ⟨hint, h1.trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top
    hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hh.eLpNorm_ne_top) h2).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]))⟩

private theorem integrable_and_abs_integral_mul_mul_le_mid {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q r s : ℝ≥0∞} [ENNReal.HolderTriple p r s]
    [ENNReal.HolderTriple s q 1] {f g h : α → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) (hh : MemLp h r μ) :
    Integrable (fun x ↦ f x * g x * h x) μ ∧ |∫ x, f x * g x * h x ∂μ| ≤
      (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal * (eLpNorm h r μ).toReal := by
  have hres := integrable_and_abs_integral_mul_mul_le (s := s) hf hh hg
  have hcongr : (∫ x, f x * g x * h x ∂μ) = ∫ x, f x * h x * g x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  exact ⟨hres.1.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring),
    by rw [hcongr]; exact hres.2.trans_eq (by ring)⟩

private theorem abs_integral_mul_sum_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {D : α → ℝ} {W Z : Fin d → α → ℝ} {GD Cag Rw LZ : ℝ}
    (hGD : 0 ≤ GD) (hCag : 0 ≤ Cag) (hRw : 0 ≤ Rw)
    (hD_mem : MemLp D 2 μ) (hD_le : (eLpNorm D 2 μ).toReal ≤ GD)
    (hW : ∀ j : Fin d, MemLp (W j) ⊤ μ ∧ (eLpNorm (W j) ⊤ μ).toReal ≤ Cag * Rw)
    (hZ_mem : ∀ j : Fin d, MemLp (Z j) 2 μ)
    (hZ_le : ∀ j : Fin d, (eLpNorm (Z j) 2 μ).toReal ≤ LZ) :
    |∫ x, D x * ∑ j : Fin d, W j x * Z j x ∂μ| ≤
      (d : ℝ) * GD * Cag * Rw * LZ := by
  have := holderTriple_2_2_1; have := holderTriple_2_top_2
  have hterm (j : Fin d) := integrable_and_abs_integral_mul_mul_le (s := 2)
    hD_mem (hW j).1 (hZ_mem j)
  have hrew : (∫ x, D x * ∑ j : Fin d, W j x * Z j x ∂μ) =
      ∑ j : Fin d, ∫ x, D x * W j x * Z j x ∂μ := by
    rw [← integral_finsetSum Finset.univ fun j _ ↦ (hterm j).1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [Finset.mul_sum, mul_assoc])
  rw [hrew]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦
      GD * (Cag * Rw) * LZ) fun j _ ↦ ?_)).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  exact (hterm j).2.trans (mul_le_mul (mul_le_mul hD_le (hW j).2 ENNReal.toReal_nonneg hGD)
    (hZ_le j) ENNReal.toReal_nonneg (mul_nonneg hGD (mul_nonneg hCag hRw)))

end Helpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instStokesNormedAddCommGroup :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instStokesInnerProductSpace :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instStokesNormedSpace :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instStokesAddCommGroup :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance instStokesModule :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

private def restrictMeas (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

private def valAt (u : SobolevH10Vec Ω) (i : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  W1p.value (u i : W1p volume Ω 2)

private def pderivAt (u : SobolevH10Vec Ω) (i j : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  w1pPartialDerivL i (u j : W1p volume Ω 2)

private theorem w1p_value_smul_ae (c : ℝ) (u : SobolevH10Vec Ω) (i : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, valAt (c • u) i x = c * valAt u i x := by
  dsimp only [valAt, restrictMeas]
  rw [← sobolevH10VecValueL_apply, map_smul, PiLp.smul_apply, sobolevH10VecValueL_apply]
  filter_upwards [Lp.coeFn_smul c (W1p.value (u i : W1p volume Ω 2))] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx

private theorem w1pPartialDerivL_smul_ae (c : ℝ) (u : SobolevH10Vec Ω) (i j : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, pderivAt (c • u) i j x = c * pderivAt u i j x := by
  dsimp only [pderivAt, restrictMeas]
  rw [← sobolevH10VecGradL_apply, map_smul, PiLp.smul_apply, PiLp.smul_apply,
    sobolevH10VecGradL_apply]
  filter_upwards [Lp.coeFn_smul c (w1pPartialDerivL i (u j : W1p volume Ω 2))] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx

private theorem eLpNorm_w1pPartialDerivL_le_formNorm_grad (w : SobolevH10Vec Ω) (i j : Fin d) :
    (eLpNorm (pderivAt w i j) 2 (restrictMeas Ω)).toReal ≤ formNorm (velocityGradForm Ω) w := by
  dsimp only [pderivAt, restrictMeas]; rw [← Lp.norm_def, formNorm_velocityGradForm_eq]
  refine (norm_w1pPartialDerivL_le i (w j : W1p volume Ω 2)).trans
    (le_of_sq_le_sq ?_ (norm_nonneg _)); rw [norm_sobolevH10VecGradL_sq_eq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W1p.gradient (w k : W1p volume Ω 2)‖)
    (Finset.mem_univ j)

private theorem eLpNorm_value_two_le_formNorm_L2 (v : SobolevH10Vec Ω) (i : Fin d) :
    (eLpNorm (valAt v i) 2 (restrictMeas Ω)).toReal ≤ formNorm (velocityL2Form Ω) v := by
  dsimp only [valAt, restrictMeas]; rw [← Lp.norm_def, formNorm_velocityL2Form_eq]
  refine le_of_sq_le_sq ?_ (norm_nonneg _); rw [norm_sobolevH10VecValueL_sq_eq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖W1p.value (v k : W1p volume Ω 2)‖)
    (Finset.mem_univ i)

section GalerkinFormsAndStokesAgmon

/-- Galerkin restriction of `velocityGradForm Ω` to `Vh ≤ H¹₀(Ω; ℝ^d)`. -/
def galerkinGradForm (Vh : Submodule ℝ (SobolevH10Vec Ω)) : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ :=
  (velocityGradForm Ω).compl₁₂ Vh.subtype Vh.subtype

theorem galerkinGradForm_def (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    galerkinGradForm Vh = (velocityGradForm Ω).compl₁₂ Vh.subtype Vh.subtype := by rfl

@[simp, grind =]
theorem galerkinGradForm_apply (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Vh) :
    galerkinGradForm Vh u v = velocityGradForm Ω u.val v.val := by rfl

@[simp, grind =]
theorem formNorm_galerkinGradForm_eq (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u : Vh) :
    formNorm (galerkinGradForm Vh) u = formNorm (velocityGradForm Ω) u.val := by
  rw [galerkinGradForm_def, formNorm_compl₁₂]; rfl

theorem isInnerProductForm_galerkinGradForm (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) : IsInnerProductForm (galerkinGradForm Vh) :=
  (isInnerProductForm_velocityGradForm hb).compl₁₂ Subtype.val_injective

/-- Galerkin restriction of `velocityL2Form Ω` to `Vh ≤ H¹₀(Ω; ℝ^d)`. -/
def galerkinL2Form (Vh : Submodule ℝ (SobolevH10Vec Ω)) : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ :=
  (velocityL2Form Ω).compl₁₂ Vh.subtype Vh.subtype

theorem galerkinL2Form_def (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    galerkinL2Form Vh = (velocityL2Form Ω).compl₁₂ Vh.subtype Vh.subtype := by rfl

@[simp, grind =]
theorem galerkinL2Form_apply (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Vh) :
    galerkinL2Form Vh u v = velocityL2Form Ω u.val v.val := by rfl

@[simp, grind =]
theorem formNorm_galerkinL2Form_eq (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u : Vh) :
    formNorm (galerkinL2Form Vh) u = formNorm (velocityL2Form Ω) u.val := by
  rw [galerkinL2Form_def, formNorm_compl₁₂]; rfl

theorem isInnerProductForm_galerkinL2Form (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    IsInnerProductForm (galerkinL2Form Vh) :=
  (isInnerProductForm_velocityL2Form (Ω := Ω)).compl₁₂ Subtype.val_injective

/-- Discrete Stokes operator `Δ_h : Vh →ₗ[ℝ] Vh` on finite-dimensional `Vh`. -/
def velocityDiscreteStokesOp (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] :
    Vh →ₗ[ℝ] Vh :=
  formDiscreteStokesOp (galerkinGradForm Vh) (galerkinL2Form Vh)
    (isInnerProductForm_galerkinL2Form Vh)

theorem velocityDiscreteStokesOp_def (Vh : Submodule ℝ (SobolevH10Vec Ω))
    [FiniteDimensional ℝ Vh] :
    velocityDiscreteStokesOp Vh = formDiscreteStokesOp (galerkinGradForm Vh) (galerkinL2Form Vh)
      (isInnerProductForm_galerkinL2Form Vh) := by rfl

@[grind =]
theorem velocityDiscreteStokesOp_spec (Vh : Submodule ℝ (SobolevH10Vec Ω))
    [FiniteDimensional ℝ Vh] (u v : Vh) :
    galerkinL2Form Vh (velocityDiscreteStokesOp Vh u) v = galerkinGradForm Vh u v :=
  formDiscreteStokesOp_spec (galerkinGradForm Vh) (galerkinL2Form Vh)
    (isInnerProductForm_galerkinL2Form Vh) u v

/-- Discrete Stokes--Agmon regularity on a finite-dimensional velocity subspace `Vh`. -/
def SatisfiesDiscreteStokesAgmon (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh]
    (Cag : ℝ) : Prop :=
  0 ≤ Cag ∧ ∀ (w : Vh) (i j : Fin d),
    MemLp (w1pPartialDerivL i (w.val j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 3
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    MemLp (W1p.value (w.val j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (eLpNorm (w1pPartialDerivL i (w.val j : W1p volume Ω 2) :
      EuclideanSpace ℝ (Fin d) → ℝ) 3
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal +
    (eLpNorm (W1p.value (w.val j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      Cag * Real.sqrt (formNorm (galerkinGradForm Vh) w) *
        Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w))

theorem satisfiesDiscreteStokesAgmon_iff (Vh : Submodule ℝ (SobolevH10Vec Ω))
    [FiniteDimensional ℝ Vh] (Cag : ℝ) :
    SatisfiesDiscreteStokesAgmon Vh Cag ↔ 0 ≤ Cag ∧ ∀ (w : Vh) (i j : Fin d),
      MemLp (w1pPartialDerivL i (w.val j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      MemLp (W1p.value (w.val j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (w1pPartialDerivL i (w.val j : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) 3
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal +
      (eLpNorm (W1p.value (w.val j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        Cag * Real.sqrt (formNorm (galerkinGradForm Vh) w) *
          Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w)) := by rfl

private theorem memLp_top_and_three_of_testFun (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hae : f =ᵐ[restrictMeas Ω] φ) :
    MemLp f 3 (restrictMeas Ω) ∧ MemLp f ⊤ (restrictMeas Ω) := by
  obtain ⟨M, hM⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  have htop_φ : MemLp φ ⊤ (restrictMeas Ω) :=
    memLp_top_of_bound hφ.aestronglyMeasurable (max M 0) (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ tsupport φ
      · exact (hM x hx).trans (le_max_left M 0)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right M 0)
  have htop : MemLp f ⊤ (restrictMeas Ω) := htop_φ.ae_eq hae.symm
  have : IsFiniteMeasure (restrictMeas Ω) :=
    ⟨by rw [restrictMeas, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  exact ⟨htop.mono_exponent le_top, htop⟩

private def bumpSingleVec (i₀ : Fin d) (φ : 𝓓(Ω, ℝ)) : SobolevH10Vec Ω :=
  WithLp.toLp 2 (fun k ↦ if k = i₀ then (⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
    W1p0 volume Ω 2) else 0)

private theorem bumpSingleVec_apply_eq (i₀ : Fin d) (φ : 𝓓(Ω, ℝ)) :
    (bumpSingleVec i₀ φ i₀ : W1p volume Ω 2) = W1p.ofTestFunctionₗ volume Ω 2 φ := by
  simp [bumpSingleVec]

private theorem bumpSingleVec_apply_ne (i₀ : Fin d) (φ : 𝓓(Ω, ℝ)) {j : Fin d} (hj : j ≠ i₀) :
    (bumpSingleVec i₀ φ j : W1p volume Ω 2) = 0 := by
  simp [bumpSingleVec, hj]

private theorem bumpSingleVec_memLp (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (i₀ : Fin d) (φ : 𝓓(Ω, ℝ)) (i j : Fin d) :
    MemLp (pderivAt (bumpSingleVec i₀ φ) i j) 3 (restrictMeas Ω) ∧
      MemLp (valAt (bumpSingleVec i₀ φ) j) ⊤ (restrictMeas Ω) := by
  by_cases hj : j = i₀
  · subst j
    let e := EuclideanSpace.single i (1 : ℝ)
    have hd := memLp_top_and_three_of_testFun hb (f := pderivAt (bumpSingleVec i₀ φ) i i₀)
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) e)
      (by
        dsimp only [pderivAt, restrictMeas]
        rw [bumpSingleVec_apply_eq]
        exact w1pPartialDerivL_ofTestFunctionₗ_ae i φ)
    have hv := memLp_top_and_three_of_testFun hb (f := valAt (bumpSingleVec i₀ φ) i₀)
      φ.contDiff.continuous φ.hasCompactSupport
      (by
        dsimp only [valAt, restrictMeas]
        rw [bumpSingleVec_apply_eq]
        exact W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ)
    exact ⟨hd.1, hv.2⟩
  · have hu : (bumpSingleVec i₀ φ j : W1p volume Ω 2) = 0 := bumpSingleVec_apply_ne i₀ φ hj
    have hae_d : pderivAt (bumpSingleVec i₀ φ) i j =ᵐ[restrictMeas Ω] 0 := by
      dsimp only [pderivAt, restrictMeas]; rw [hu, map_zero]; exact Lp.coeFn_zero _ _ _
    have hae_v : valAt (bumpSingleVec i₀ φ) j =ᵐ[restrictMeas Ω] 0 := by
      dsimp only [valAt, restrictMeas]
      rw [hu, map_zero]
      exact Lp.coeFn_zero _ _ _
    exact ⟨(MemLp.zero (p := 3)).ae_eq hae_d.symm, (MemLp.zero (p := ⊤)).ae_eq hae_v.symm⟩

private theorem stokesAgmon_scale_rhs (S₀ : ℝ) {c g₀ d₀ : ℝ}
    (hR₀ : 0 < Real.sqrt g₀ * Real.sqrt d₀)
    {gw dw : ℝ} (hgw : gw = |c| * g₀) (hdw : dw = |c| * d₀) :
    ((S₀ + 1) / (Real.sqrt g₀ * Real.sqrt d₀)) * Real.sqrt gw * Real.sqrt dw = |c| * (S₀ + 1) := by
  rw [hgw, hdw, Real.sqrt_mul (abs_nonneg c), Real.sqrt_mul (abs_nonneg c)]
  have hsqc : Real.sqrt |c| * Real.sqrt |c| = |c| := Real.mul_self_sqrt (abs_nonneg c)
  calc (S₀ + 1) / (Real.sqrt g₀ * Real.sqrt d₀) * (Real.sqrt |c| * Real.sqrt g₀) *
        (Real.sqrt |c| * Real.sqrt d₀)
      = (Real.sqrt |c| * Real.sqrt |c|) *
          ((S₀ + 1) / (Real.sqrt g₀ * Real.sqrt d₀) * (Real.sqrt g₀ * Real.sqrt d₀)) := by ring
    _ = |c| * (S₀ + 1) := by rw [hsqc, div_mul_cancel₀ _ hR₀.ne']

/-- Nontrivial positive witness: on any nonempty bounded open set `Ω ⊆ ℝ^d` (`1 ≤ d`), there exists
a nontrivial finite-dimensional velocity subspace `Vh ≤ H¹₀(Ω; ℝ^d)` and a constant `Cag > 0`
satisfying `SatisfiesDiscreteStokesAgmon Vh Cag`. -/
theorem exists_nontrivial_satisfiesDiscreteStokesAgmon
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (Vh : Submodule ℝ (SobolevH10Vec Ω)) (hfin : FiniteDimensional ℝ Vh),
      Nontrivial Vh ∧ ∃ Cag > 0, @SatisfiesDiscreteStokesAgmon d Ω Vh hfin Cag := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨g, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx₀)
  let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  let i₀ : Fin d := ⟨0, hd1⟩
  have hφne : W1p.ofTestFunctionₗ volume Ω 2 φ ≠ 0 := fun h0 ↦ by
    have hφ0 : φ = 0 := W1p.ofTestFunctionₗ_injective (mu := volume) (Omega := Ω) (p := 2)
      (h0.trans (map_zero _).symm)
    exact one_ne_zero (hgx₀.symm.trans (congrArg (fun ψ : 𝓓(Ω, ℝ) ↦ ψ x₀) hφ0))
  have hu₀_ne : bumpSingleVec i₀ φ ≠ 0 := fun h0 ↦ hφne (by
    rw [← bumpSingleVec_apply_eq i₀ φ, h0]; rfl)
  let Vh : Submodule ℝ (SobolevH10Vec Ω) := ℝ ∙ bumpSingleVec i₀ φ
  let b₀ : Vh := ⟨bumpSingleVec i₀ φ, Submodule.mem_span_singleton_self _⟩
  have hb₀_ne : b₀ ≠ 0 := Subtype.coe_ne_coe.mp hu₀_ne
  have hG : 0 < formNorm (galerkinGradForm Vh) b₀ :=
    (formNorm_pos_iff (isInnerProductForm_galerkinGradForm hb Vh)).mpr hb₀_ne
  have hspec := velocityDiscreteStokesOp_spec Vh b₀ b₀
  rw [← formNorm_sq (isInnerProductForm_galerkinGradForm hb Vh) b₀] at hspec
  have hD_ne : velocityDiscreteStokesOp Vh b₀ ≠ 0 := fun h0 ↦
    (sq_pos_of_pos hG).ne' (by rw [← hspec, h0, map_zero, LinearMap.zero_apply])
  have hD : 0 < formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh b₀) :=
    (formNorm_pos_iff (isInnerProductForm_galerkinL2Form Vh)).mpr hD_ne
  have hR₀ : 0 < Real.sqrt (formNorm (galerkinGradForm Vh) b₀) *
      Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh b₀)) :=
    mul_pos (Real.sqrt_pos.mpr hG) (Real.sqrt_pos.mpr hD)
  let term : Fin d → Fin d → ℝ := fun i' j' ↦
    (eLpNorm (pderivAt (bumpSingleVec i₀ φ) i' j') 3 (restrictMeas Ω)).toReal +
      (eLpNorm (valAt (bumpSingleVec i₀ φ) j') ⊤ (restrictMeas Ω)).toReal
  let S₀ : ℝ := ∑ i' : Fin d, ∑ j' : Fin d, term i' j'
  have hterm_nn (i' j' : Fin d) : 0 ≤ term i' j' :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hS₀_nn : 0 ≤ S₀ :=
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j'
  have hCag_pos : 0 < (S₀ + 1) / (Real.sqrt (formNorm (galerkinGradForm Vh) b₀) *
      Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh b₀))) :=
    div_pos (add_pos_of_nonneg_of_pos hS₀_nn zero_lt_one) hR₀
  refine ⟨Vh, inferInstance, Submodule.nontrivial_span_singleton hu₀_ne, _,
    hCag_pos, hCag_pos.le, fun w i j ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.property
  have hw : w = c • b₀ := Subtype.ext hc.symm
  have hmem := bumpSingleVec_memLp hb i₀ φ i j
  have hae_d : pderivAt w.val i j =ᵐ[restrictMeas Ω] c • pderivAt (bumpSingleVec i₀ φ) i j := by
    rw [← hc]; exact (w1pPartialDerivL_smul_ae c (bumpSingleVec i₀ φ) i j).mono fun _ hx ↦ hx
  have hae_v : valAt w.val j =ᵐ[restrictMeas Ω] c • valAt (bumpSingleVec i₀ φ) j := by
    rw [← hc]; exact (w1p_value_smul_ae c (bumpSingleVec i₀ φ) j).mono fun _ hx ↦ hx
  refine ⟨(hmem.1.const_smul c).ae_eq hae_d.symm, (hmem.2.const_smul c).ae_eq hae_v.symm, ?_⟩
  have hle_S₀ : term i j ≤ S₀ :=
    (Finset.single_le_sum (f := fun j' ↦ term i j') (fun j' _ ↦ hterm_nn i j')
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin d, term i' j')
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j') (Finset.mem_univ i))
  have hlhs : (eLpNorm (pderivAt w.val i j) 3 (restrictMeas Ω)).toReal +
      (eLpNorm (valAt w.val j) ⊤ (restrictMeas Ω)).toReal ≤ |c| * S₀ := by
    rw [eLpNorm_congr_ae hae_d, eLpNorm_congr_ae hae_v, eLpNorm_const_smul, eLpNorm_const_smul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, ← mul_add]
    exact mul_le_mul_of_nonneg_left hle_S₀ (abs_nonneg c)
  have hfg : formNorm (galerkinGradForm Vh) w = |c| * formNorm (galerkinGradForm Vh) b₀ := by
    rw [hw, formNorm_smul]
  have hfd : formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w) =
      |c| * formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh b₀) := by
    rw [hw, LinearMap.map_smul, formNorm_smul]
  have hrhs := stokesAgmon_scale_rhs S₀ hR₀ hfg hfd
  change (eLpNorm (pderivAt w.val i j) 3 (restrictMeas Ω)).toReal +
      (eLpNorm (valAt w.val j) ⊤ (restrictMeas Ω)).toReal ≤ _
  exact hlhs.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg c)).trans_eq hrhs.symm)

/-- Substantive negative witness: on any nontrivial finite-dimensional velocity subspace
`Vh ≤ H¹₀(Ω; ℝ^d)` (`1 ≤ d`), `SatisfiesDiscreteStokesAgmon Vh 0` fails despite `0 ≤ 0`. -/
theorem not_satisfiesDiscreteStokesAgmon_zero_of_nontrivial (hd1 : 1 ≤ d)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] [Nontrivial Vh] :
    ¬ SatisfiesDiscreteStokesAgmon Vh 0 := fun ⟨_, hAg⟩ ↦ by
  obtain ⟨w, hw⟩ := exists_ne (0 : Vh)
  have hval0 : sobolevH10VecValueL w.val = 0 := PiLp.ext fun j ↦ Lp.ext <| by
    have hle := (hAg w ⟨0, hd1⟩ j).2.2
    rw [zero_mul, zero_mul] at hle
    have htop0 : (eLpNorm (valAt w.val j) ⊤ (restrictMeas Ω)).toReal = 0 :=
      le_antisymm ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hle) ENNReal.toReal_nonneg
    have he0 : eLpNorm (valAt w.val j) ⊤ (restrictMeas Ω) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp htop0 |>.resolve_right (hAg w ⟨0, hd1⟩ j).2.1.eLpNorm_ne_top
    rw [sobolevH10VecValueL_apply]
    exact ((eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp he0).trans (Lp.coeFn_zero _ _ _).symm
  exact hw (Subtype.ext (sobolevH10VecValueL_injective (hval0.trans (map_zero _).symm)))

private theorem prod3_le_reassoc1 {x y z C6 CR vL2 : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hCR : 0 ≤ CR) (hC6 : 0 ≤ C6)
    (h1 : x ≤ CR) (h2 : y ≤ C6 * z)
    {t : ℝ} (ht : 0 ≤ t) (htv : t ≤ vL2) {I : ℝ} (hI : I ≤ x * y * t) :
    I ≤ C6 * CR * vL2 * z := by
  have hxy : x * y ≤ CR * (C6 * z) := mul_le_mul h1 h2 hy hCR
  have hxyt : x * y * t ≤ CR * (C6 * z) * vL2 :=
    mul_le_mul hxy htv ht (mul_nonneg hCR (mul_nonneg hC6 hz))
  linarith [show CR * (C6 * z) * vL2 = C6 * CR * vL2 * z by ring]

private theorem prod3_le_reassoc2 {x y z CR vL2 zG : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hvL2 : 0 ≤ vL2) (hzG : 0 ≤ zG)
    (h1 : x ≤ vL2) (h2 : y ≤ zG) (h3 : z ≤ CR) {I : ℝ} (hI : I ≤ x * y * z) :
    I ≤ CR * vL2 * zG := by
  have hxy : x * y ≤ vL2 * zG := mul_le_mul h1 h2 hy hvL2
  have hxyz : x * y * z ≤ vL2 * zG * CR := mul_le_mul hxy h3 hz (mul_nonneg hvL2 hzG)
  linarith [show vL2 * zG * CR = CR * vL2 * zG by ring]

/-- **Higher-order discrete Stokes--Agmon trilinear bound** on `|b*(v, w, z)|`. -/
theorem exists_abs_temamTrilinearForm_le_higherOrder
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] {Cag : ℝ}
    (hAg : SatisfiesDiscreteStokesAgmon Vh Cag) :
    ∃ c > 0, ∀ (v z : SobolevH10Vec Ω) (w : Vh), |temamTrilinearForm hb hd1 hd3 v w.val z| ≤
      c * formNorm (velocityL2Form Ω) v * Real.sqrt (formNorm (galerkinGradForm Vh) w) *
        Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w)) *
        formNorm (velocityGradForm Ω) z :=
  (exists_velocityL6Norm_le_grad (Ω := Ω) hd1 hd3 hb).elim fun C6 ⟨hC6, hL6⟩ ↦ by
    have := holderTriple_3_6_2; have := holderTriple_2_2_1; have := holderTriple_2_top_2
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hCag : 0 ≤ Cag := hAg.1
    have hc_pos : 0 < (1 / 2 : ℝ) * (d : ℝ) ^ 2 * (C6 + 1) * (Cag + 1) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hdpos))
        (add_pos_of_pos_of_nonneg hC6 zero_le_one))
        (add_pos_of_nonneg_of_pos hCag zero_lt_one)
    refine ⟨(1 / 2 : ℝ) * (d : ℝ) ^ 2 * (C6 + 1) * (Cag + 1), hc_pos, fun v z w ↦ ?_⟩
    set Rw : ℝ := Real.sqrt (formNorm (galerkinGradForm Vh) w) *
      Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w))
    have hRw : 0 ≤ Rw := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hAg_le (i j : Fin d) :
        (eLpNorm (pderivAt w.val i j) 3 (restrictMeas Ω)).toReal ≤ Cag * Rw ∧
          (eLpNorm (valAt w.val j) ⊤ (restrictMeas Ω)).toReal ≤ Cag * Rw := by
      have hsum : (eLpNorm (pderivAt w.val i j) 3 (restrictMeas Ω)).toReal +
          (eLpNorm (valAt w.val j) ⊤ (restrictMeas Ω)).toReal ≤ Cag * Rw := by
        simpa only [pderivAt, valAt, restrictMeas, mul_assoc] using (hAg.2 w i j).2.2
      exact ⟨le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) hsum,
        le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) hsum⟩
    have h1 : |sobolevConvectiveForm hb hd1 hd3 v w.val z| ≤
        (d : ℝ) ^ 2 * C6 * Cag * formNorm (velocityL2Form Ω) v * Rw *
          formNorm (velocityGradForm Ω) z := by
      rw [sobolevConvectiveForm_apply]
      change |∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        valAt v i x * pderivAt w.val i j x * valAt z j x| ≤ _
      have hsum_le := abs_sum_sum_le (fun i j : Fin d ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          valAt v i x * pderivAt w.val i j x * valAt z j x)
        (C6 * (Cag * Rw) * formNorm (velocityL2Form Ω) v * formNorm (velocityGradForm Ω) z)
        fun i j ↦ by
          have hcongr : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              valAt v i x * pderivAt w.val i j x * valAt z j x) =
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                pderivAt w.val i j x * valAt z j x * valAt v i x :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
          rw [hcongr]
          have hmem3 : MemLp (pderivAt w.val i j) 3 (restrictMeas Ω) := (hAg.2 w i j).1
          have hhold := (integrable_and_abs_integral_mul_mul_le (s := 2) hmem3
            (component_memLp_six hd1 hd3 hb z j) (Lp.memLp (W1p.value (v i : W1p volume Ω 2)))).2
          have hz6 : (eLpNorm (valAt z j) 6 (restrictMeas Ω)).toReal ≤
              C6 * formNorm (velocityGradForm Ω) z :=
            (eLpNorm_component_six_le_velocityL6Norm
              (memLp_six_velocityValFun hd1 hd3 hb z) j).trans (hL6 z)
          exact prod3_le_reassoc1 ENNReal.toReal_nonneg
            (formNorm_nonneg (velocityGradForm Ω) z) (mul_nonneg hCag hRw) hC6.le
            (hAg_le i j).1 hz6 ENNReal.toReal_nonneg
            (eLpNorm_value_two_le_formNorm_L2 v i) hhold
      rw [Fintype.card_fin] at hsum_le
      exact hsum_le.trans_eq (by ring)
    have h2 : |sobolevConvectiveForm hb hd1 hd3 v z w.val| ≤
        (d : ℝ) ^ 2 * Cag * formNorm (velocityL2Form Ω) v * Rw *
          formNorm (velocityGradForm Ω) z := by
      rw [sobolevConvectiveForm_apply]
      change |∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        valAt v i x * pderivAt z i j x * valAt w.val j x| ≤ _
      have hsum_le := abs_sum_sum_le (fun i j : Fin d ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          valAt v i x * pderivAt z i j x * valAt w.val j x)
        ((Cag * Rw) * formNorm (velocityL2Form Ω) v * formNorm (velocityGradForm Ω) z)
        fun i j ↦ by
          have hmem_top : MemLp (valAt w.val j) ⊤ (restrictMeas Ω) := (hAg.2 w i j).2.1
          have hhold := (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
            (Lp.memLp (W1p.value (v i : W1p volume Ω 2)))
            (Lp.memLp (w1pPartialDerivL i (z j : W1p volume Ω 2))) hmem_top).2
          exact prod3_le_reassoc2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
            (formNorm_nonneg (velocityL2Form Ω) v) (formNorm_nonneg (velocityGradForm Ω) z)
            (eLpNorm_value_two_le_formNorm_L2 v i) (eLpNorm_w1pPartialDerivL_le_formNorm_grad z i j)
            (hAg_le i j).2 hhold
      rw [Fintype.card_fin] at hsum_le
      exact hsum_le.trans_eq (by ring)
    rw [temamTrilinearForm_apply]
    have hcomb := higher_order_combine hC6 (formNorm_nonneg (velocityL2Form Ω) v) hRw
      (formNorm_nonneg (velocityGradForm Ω) z) h1 h2
    exact hcomb.trans_eq (by dsimp only [Rw]; ring)

private theorem abs_stokesAgmon_L2_div_le
    {Cag Rw : ℝ} (hCag : 0 ≤ Cag) (hRw : 0 ≤ Rw) {w0 : SobolevH10Vec Ω}
    (hw_top : ∀ j : Fin d, MemLp (W1p.value (w0 j : W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (W1p.value (w0 j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ Cag * Rw)
    (v z : SobolevH10Vec Ω) :
    |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivH10L v x *
        ∑ j : Fin d, W1p.value (w0 j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x| ≤
      (d : ℝ) * Real.sqrt (d : ℝ) * Cag * formNorm (velocityGradForm Ω) v *
        Rw * formNorm (velocityL2Form Ω) z := by
  have hdiv2 : (eLpNorm (sobolevDivH10L v : EuclideanSpace ℝ (Fin d) → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      Real.sqrt (d : ℝ) * formNorm (velocityGradForm Ω) v := by
    rw [← Lp.norm_def]; exact norm_sobolevDivH10L_le_sqrt_dim_mul_grad v
  exact (abs_integral_mul_sum_mul_le
    (mul_nonneg (Real.sqrt_nonneg _) (formNorm_nonneg (velocityGradForm Ω) v)) hCag hRw
    (Lp.memLp (sobolevDivH10L v)) hdiv2 hw_top
    (fun j ↦ Lp.memLp (W1p.value (z j : W1p volume Ω 2)))
    (fun j ↦ eLpNorm_value_two_le_formNorm_L2 z j)).trans_eq (by ring)

private theorem stokesAgmon_L2_combine {a b d s C6 Cag G R L : ℝ}
    (hK : 0 < d ^ 2 * C6 + (1 / 2 : ℝ) * d * s)
    (hG : 0 ≤ G) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (h1 : |a| ≤ d ^ 2 * C6 * Cag * G * R * L)
    (h2 : |b| ≤ d * s * Cag * G * R * L) :
    |a + (1 / 2 : ℝ) * b| ≤
      (d ^ 2 * C6 + (1 / 2 : ℝ) * d * s) * (Cag + 1) * G * R * L := by
  have htri : |a + (1 / 2 : ℝ) * b| ≤
      (d ^ 2 * C6 + (1 / 2 : ℝ) * d * s) * Cag * (G * R * L) := by
    have hadd := abs_add_le a ((1 / 2 : ℝ) * b)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hadd
    linarith
  have hmono : (d ^ 2 * C6 + (1 / 2 : ℝ) * d * s) * Cag ≤
      (d ^ 2 * C6 + (1 / 2 : ℝ) * d * s) * (Cag + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le
  exact htri.trans ((mul_le_mul_of_nonneg_right hmono
    (mul_nonneg (mul_nonneg hG hR) hL)).trans_eq (by ring))

/-- **Discrete Stokes--Agmon `L²`-test trilinear bound**: from
`SatisfiesDiscreteStokesAgmon Vh Cag`, there exists `Cs > 0` such that
`|b*(v, w, z)| ≤ Cs * ‖∇v‖ * √‖∇w‖ * √‖Δ_h w‖_{L²} * ‖z‖_{L²}` for all `v, z ∈ H¹₀(Ω; ℝ^d)` and
`w ∈ Vh`. -/
theorem exists_abs_temamTrilinearForm_le_stokesAgmon_L2
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] {Cag : ℝ}
    (hAg : SatisfiesDiscreteStokesAgmon Vh Cag) :
    ∃ Cs > 0, ∀ (v z : SobolevH10Vec Ω) (w : Vh), |temamTrilinearForm hb hd1 hd3 v w.val z| ≤
      Cs * formNorm (velocityGradForm Ω) v * Real.sqrt (formNorm (galerkinGradForm Vh) w) *
        Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w)) *
        formNorm (velocityL2Form Ω) z :=
  (exists_velocityL6Norm_le_grad (Ω := Ω) hd1 hd3 hb).elim fun C6 ⟨hC6, hL6⟩ ↦ by
    have := holderTriple_3_6_2; have := holderTriple_2_2_1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hCag : 0 ≤ Cag := hAg.1
    have hK_pos : 0 < (d : ℝ) ^ 2 * C6 + (1 / 2 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ) :=
      add_pos (mul_pos (sq_pos_of_pos hdpos) hC6)
        (mul_pos (mul_pos (by norm_num) hdpos) (Real.sqrt_pos.mpr hdpos))
    refine ⟨((d : ℝ) ^ 2 * C6 + (1 / 2 : ℝ) * (d : ℝ) * Real.sqrt (d : ℝ)) * (Cag + 1),
      mul_pos hK_pos (add_pos_of_nonneg_of_pos hCag zero_lt_one), fun v z w ↦ ?_⟩
    set Rw : ℝ := Real.sqrt (formNorm (galerkinGradForm Vh) w) *
      Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w))
    have hRw : 0 ≤ Rw := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : |sobolevConvectiveForm hb hd1 hd3 v w.val z| ≤
        (d : ℝ) ^ 2 * C6 * Cag * formNorm (velocityGradForm Ω) v * Rw *
          formNorm (velocityL2Form Ω) z := by
      rw [sobolevConvectiveForm_apply]
      change |∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        valAt v i x * pderivAt w.val i j x * valAt z j x| ≤ _
      have hsum_le := abs_sum_sum_le (fun i j : Fin d ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          valAt v i x * pderivAt w.val i j x * valAt z j x)
        (C6 * (Cag * Rw) * formNorm (velocityL2Form Ω) z * formNorm (velocityGradForm Ω) v)
        fun i j ↦ by
          have hcongr : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              valAt v i x * pderivAt w.val i j x * valAt z j x) =
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                pderivAt w.val i j x * valAt v i x * valAt z j x :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
          rw [hcongr]
          have hmem3 : MemLp (pderivAt w.val i j) 3 (restrictMeas Ω) := (hAg.2 w i j).1
          have hhold := (integrable_and_abs_integral_mul_mul_le (s := 2) hmem3
            (component_memLp_six hd1 hd3 hb v i) (Lp.memLp (W1p.value (z j : W1p volume Ω 2)))).2
          have hv6 : (eLpNorm (valAt v i) 6 (restrictMeas Ω)).toReal ≤
              C6 * formNorm (velocityGradForm Ω) v :=
            (eLpNorm_component_six_le_velocityL6Norm
              (memLp_six_velocityValFun hd1 hd3 hb v) i).trans (hL6 v)
          have hw3 : (eLpNorm (pderivAt w.val i j) 3 (restrictMeas Ω)).toReal ≤ Cag * Rw := by
            have hsum : (eLpNorm (pderivAt w.val i j) 3 (restrictMeas Ω)).toReal +
                (eLpNorm (valAt w.val j) ⊤ (restrictMeas Ω)).toReal ≤ Cag * Rw := by
              simpa only [pderivAt, valAt, restrictMeas, mul_assoc] using (hAg.2 w i j).2.2
            exact le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) hsum
          exact prod3_le_reassoc1 ENNReal.toReal_nonneg
            (formNorm_nonneg (velocityGradForm Ω) v) (mul_nonneg hCag hRw) hC6.le
            hw3 hv6 ENNReal.toReal_nonneg
            (eLpNorm_value_two_le_formNorm_L2 z j) hhold
      rw [Fintype.card_fin] at hsum_le
      exact hsum_le.trans_eq (by ring)
    have hw_top (j : Fin d) : MemLp (W1p.value (w.val j : W1p volume Ω 2) :
          EuclideanSpace ℝ (Fin d) → ℝ) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (eLpNorm (W1p.value (w.val j : W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ Cag * Rw := by
      have hsum := (hAg.2 w ⟨0, hd1⟩ j).2.2; rw [mul_assoc] at hsum
      exact ⟨(hAg.2 w ⟨0, hd1⟩ j).2.1, le_trans (le_add_of_nonneg_left ENNReal.toReal_nonneg) hsum⟩
    have h2 := abs_stokesAgmon_L2_div_le hCag hRw hw_top v z
    rw [temamTrilinearForm_eq_convective_add_half_div]
    have hcomb := stokesAgmon_L2_combine hK_pos (formNorm_nonneg (velocityGradForm Ω) v) hRw
      (formNorm_nonneg (velocityL2Form Ω) z) h1 h2
    exact hcomb.trans_eq (by dsimp only [Rw]; ring)

/-- **Discrete Stokes test specialization**: from `SatisfiesDiscreteStokesAgmon Vh Cag`, there
exists `Cs > 0` such that
`|b*(v, w, Δ_h w)| ≤ Cs * ‖∇v‖ * √‖∇w‖ * √‖Δ_h w‖_{L²} * ‖Δ_h w‖_{L²}` for all `v, w ∈ Vh`. -/
theorem exists_abs_temamTrilinearForm_discreteStokes_le
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Vh : Submodule ℝ (SobolevH10Vec Ω)) [FiniteDimensional ℝ Vh] {Cag : ℝ}
    (hAg : SatisfiesDiscreteStokesAgmon Vh Cag) :
    ∃ Cs > 0, ∀ v w : Vh,
      |galerkinTemamForm hb hd1 hd3 Vh v w (velocityDiscreteStokesOp Vh w)| ≤
        Cs * formNorm (galerkinGradForm Vh) v * Real.sqrt (formNorm (galerkinGradForm Vh) w) *
          Real.sqrt (formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w)) *
          formNorm (galerkinL2Form Vh) (velocityDiscreteStokesOp Vh w) :=
  (exists_abs_temamTrilinearForm_le_stokesAgmon_L2 hb hd1 hd3 Vh hAg).elim fun Cs ⟨hCs, hbd⟩ ↦
    ⟨Cs, hCs, fun v w ↦ by
      simpa only [galerkinTemamForm_apply, formNorm_galerkinGradForm_eq,
        formNorm_galerkinL2Form_eq] using hbd v.val (velocityDiscreteStokesOp Vh w).val w⟩

end GalerkinFormsAndStokesAgmon

end TauCeti.PDE
