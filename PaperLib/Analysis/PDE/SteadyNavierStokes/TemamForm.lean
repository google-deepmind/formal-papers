/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SteadyNavierStokes.AbstractOseen
public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
public import Mathlib.Analysis.InnerProductSpace.Subspace

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Temam Skew-Symmetric Convective Form, Green's Identity, and Convective Bounds

Under standard Lean axioms, convective and conservative trilinear form theory for steady
incompressible Navier--Stokes
equations on `TauCeti.PDE.SobolevH10Vec Ω` for bounded open `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`).

## Main declarations

- **Convective & Temam trilinear forms and Green's identity**:
  `integrable_convective_component`, `integrable_div_mul_inner`, `sobolevConvectiveForm`,
  `temamTrilinearForm`, `integral_div_mul_inner_add_convective_eq_zero`,
  `temamTrilinearForm_eq_convective_add_half_div`,
  `temamTrilinearForm_eq_convective_of_mem_solenoidal`, `galerkinTemamForm`.
- **Convective bounds & conservative `H⁻¹` dual form**:
  `exists_abs_temamTrilinearForm_le_L3`, `exists_temamCoupledConst`,
  `temamConservativeDualForm`, `temamConservativeDualForm_testVec`,
  `abs_temamTrilinearForm_le_half_dualFormNorm`.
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

private theorem abs_half_sub_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |(1 / 2 : ℝ) * (a - b)| ≤ (1 / 2 : ℝ) * (A + B) := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [abs_sub a b]

private theorem abs_le_two_mul_of_abs_half_le {a b : ℝ} (h : |(1 / 2 : ℝ) * a| ≤ b) :
    |a| ≤ 2 * b := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h; linarith

private theorem abs_half_le_of_abs_le {a b : ℝ} (h : |a| ≤ b) :
    |(1 / 2 : ℝ) * a| ≤ (1 / 2 : ℝ) * b := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith

private theorem temam_coupled_arith {C C3 Cp t l2 g1 g2 g3 : ℝ}
    (hC : 0 < C) (hC3 : 0 < C3) (hCp : 0 < Cp) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hg3 : 0 ≤ g3)
    (hl2 : l2 ≤ Cp * g1) (ht : t ≤ C * (C3 * Real.sqrt l2 * Real.sqrt g1) * g2 * g3) :
    t ≤ C * C3 * Real.sqrt Cp * (Real.sqrt Cp)⁻¹ * Real.sqrt l2 * Real.sqrt g1 * g2 * g3 ∧
      t ≤ C * C3 * Real.sqrt Cp * g1 * g2 * g3 := by
  have hsqrtCp : 0 < Real.sqrt Cp := Real.sqrt_pos.mpr hCp
  have hsq := (Real.sqrt_mul hCp.le g1).symm ▸ Real.sqrt_le_sqrt hl2
  have hmul : C * (C3 * Real.sqrt l2 * Real.sqrt g1) ≤ C * C3 * Real.sqrt Cp * g1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq hC3.le) (Real.sqrt_nonneg _)) hC.le).trans_eq <| by
        rw [show C * (C3 * (Real.sqrt Cp * Real.sqrt g1) * Real.sqrt g1) =
          C * C3 * Real.sqrt Cp * (Real.sqrt g1 * Real.sqrt g1) by ring, Real.mul_self_sqrt hg1]
  exact ⟨ht.trans_eq (by field_simp [hsqrtCp.ne']),
    ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hg2) hg3)⟩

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

private theorem sum_sum_integral_add {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {f g h : ι → ι → α → ℝ}
    (hg : ∀ i j, Integrable (g i j) μ) (hh : ∀ i j, Integrable (h i j) μ)
    (hae : ∀ i j, ∀ᵐ x ∂μ, f i j x = g i j x + h i j x) :
    (∑ i : ι, ∑ j : ι, ∫ x, f i j x ∂μ) =
      (∑ i : ι, ∑ j : ι, ∫ x, g i j x ∂μ) +
        ∑ i : ι, ∑ j : ι, ∫ x, h i j x ∂μ := by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (integral_congr_ae (hae i j)).trans (integral_add (hg i j) (hh i j))

private theorem sum_sum_integral_smul {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} (c : ℝ) {f g : ι → ι → α → ℝ}
    (hae : ∀ i j, ∀ᵐ x ∂μ, f i j x = c * g i j x) :
    (∑ i : ι, ∑ j : ι, ∫ x, f i j x ∂μ) =
      c * ∑ i : ι, ∑ j : ι, ∫ x, g i j x ∂μ := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (integral_congr_ae (hae i j)).trans (integral_const_mul c _)

private theorem lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i : Lp ℝ 2 μ) x = ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    simp only [Finset.sum_insert ha, hadd, Pi.add_apply, hs]
end Helpers

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private abbrev restrictMeas (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

private abbrev valAt (u : SobolevH10Vec Ω) (i : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  W1p.value (u i : W1p volume Ω 2)

private abbrev pderivAt (u : SobolevH10Vec Ω) (i j : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  w1pPartialDerivL i (u j : W1p volume Ω 2)

private theorem w1p_value_add_ae (u v : SobolevH10Vec Ω) (i : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, valAt (u + v) i x = valAt u i x + valAt v i x := by
  dsimp only [valAt, restrictMeas]
  rw [← sobolevH10VecValueL_apply, map_add, PiLp.add_apply, sobolevH10VecValueL_apply,
    sobolevH10VecValueL_apply]; exact Lp.coeFn_add _ _

private theorem w1p_value_smul_ae (c : ℝ) (u : SobolevH10Vec Ω) (i : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, valAt (c • u) i x = c * valAt u i x := by
  dsimp only [valAt, restrictMeas]
  rw [← sobolevH10VecValueL_apply, map_smul, PiLp.smul_apply, sobolevH10VecValueL_apply]
  filter_upwards [Lp.coeFn_smul c (W1p.value (u i : W1p volume Ω 2))] with x hx
  simpa only [Pi.smul_apply, smul_eq_mul] using hx

private theorem w1pPartialDerivL_add_ae (u v : SobolevH10Vec Ω) (i j : Fin d) :
    ∀ᵐ x ∂restrictMeas Ω, pderivAt (u + v) i j x = pderivAt u i j x + pderivAt v i j x := by
  dsimp only [pderivAt, restrictMeas]
  rw [← sobolevH10VecGradL_apply, map_add, PiLp.add_apply, PiLp.add_apply,
    sobolevH10VecGradL_apply, sobolevH10VecGradL_apply]; exact Lp.coeFn_add _ _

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

private theorem sobolevDivH10L_apply_ae (v : SobolevH10Vec Ω) :
    ∀ᵐ x ∂restrictMeas Ω, sobolevDivH10L v x = ∑ i : Fin d, pderivAt v i i x := by
  dsimp only [pderivAt, restrictMeas]; rw [sobolevDivH10L_apply, sobolevDivL_apply]
  filter_upwards [lp_coeFn_finset_sum Finset.univ
    (fun i : Fin d ↦ w1pPartialDerivL i (sobolevH10VecInclL v i))] with x hx
  rw [hx]; exact Finset.sum_congr rfl fun i _ ↦ by rw [sobolevH10VecInclL_apply]

section ScalarTripleIBP

private theorem scalar_w1p_memLp_three_six
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ∃ C3 > 0, ∃ C6 > 0, ∀ {a : W1p volume Ω 2}, a ∈ w1p0Submodule volume Ω 2 →
      MemLp (W1p.value a) 3 (restrictMeas Ω) ∧
      (eLpNorm (W1p.value a) 3 (restrictMeas Ω)).toReal ≤ C3 * ‖a‖ ∧
      MemLp (W1p.value a) 6 (restrictMeas Ω) ∧
      (eLpNorm (W1p.value a) 6 (restrictMeas Ω)).toReal ≤ C6 * ‖a‖ := by
  obtain ⟨c3, hc3, h3⟩ := w1p0_L3_bound (Ω := Ω) hd1 hd3 hb
  obtain ⟨c6, hc6, h6⟩ := exists_w1p0_L6_bound (Ω := Ω) hd1 hd3 hb
  refine ⟨c3, hc3, c6, hc6, fun {a} ha ↦ ?_⟩
  let a0 : W1p0 volume Ω 2 := ⟨a, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 ha⟩
  exact ⟨(h3 a0).1, (h3 a0).2.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le a) hc3.le),
    (h6 a0).1, (h6 a0).2.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le a) hc6.le)⟩

private theorem scalar_triple_ibp_test (i : Fin d) (a : W1p volume Ω 2) (ψ η : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i a x * (ψ : _ → ℝ) x * (η : _ → ℝ) x) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x (EuclideanSpace.single i 1) * (η : _ → ℝ) x) +
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value a x * (ψ : _ → ℝ) x *
        fderiv ℝ (η : _ → ℝ) x (EuclideanSpace.single i 1)) = 0 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn ψ.contDiff.contDiffOn η
  have hweak := (W1p.hasWeakFDerivOn a).hasWeakLineDerivOn e
  have hibp := hweak.integral_lineDeriv_smul_eq_neg_integral_smul Φ
  have hline (x : EuclideanSpace ℝ (Fin d)) :
      lineDeriv ℝ (Φ : _ → ℝ) x e =
        fderiv ℝ (ψ : _ → ℝ) x e * (η : _ → ℝ) x +
          (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e := by
    rw [hΦ, TestFunction.lineDeriv_fun_smul_of_differentiableOn
      (ψ.contDiff.differentiable (by simp)).differentiableOn η le_top x e,
      (η.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    simp only [smul_eq_mul]; ring
  have hI1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i a x * (ψ : _ → ℝ) x * (η : _ → ℝ) x =
      ∫ x, (Φ : _ → ℝ) x • innerSL ℝ (W1p.gradient a x) e := by
    rw [← setIntegral_smul_eq_integral_smul Φ]; refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae i a] with x hx
    rw [hx, innerSL_apply_apply, real_inner_comm, hΦ]; simp only [smul_eq_mul]; ring
  have hint_d (f g : 𝓓(Ω, ℝ)) :
      Integrable (fun x ↦ W1p.value a x * fderiv ℝ (f : _ → ℝ) x e * (g : _ → ℝ) x)
        (restrictMeas Ω) := by
    have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ (f : _ → ℝ) x e) Ω :=
      (f.contDiff.contDiffOn.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
    obtain ⟨Ψ, hΨ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hd g
    exact (Ψ.integrable_smul hweak.locallyIntegrableOn).integrableOn.congr
      (Filter.Eventually.of_forall fun x ↦ by
        change (Ψ : _ → ℝ) x • W1p.value a x = _
        rw [hΨ]; simp only [smul_eq_mul]; ring)
  have hI23 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x e * (η : _ → ℝ) x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e) =
      ∫ x, lineDeriv ℝ (Φ : _ → ℝ) x e • W1p.value a x := by
    have hη' : Integrable (fun x ↦ W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e)
        (restrictMeas Ω) :=
      (hint_d η ψ).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [show (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x e * (η : _ → ℝ) x) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e) =
        ∫ x, (W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x e * (η : _ → ℝ) x +
          W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x e) ∂restrictMeas Ω from
        (integral_add (hint_d ψ η) hη').symm,
      ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul Φ e]
    dsimp only [restrictMeas]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [hline x, smul_eq_mul]; ring)
  linarith

private def tripleIBPFun (i : Fin d) (u v w : W1p volume Ω 2) : ℝ :=
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    w1pPartialDerivL i u x * W1p.value v x * W1p.value w x) +
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    W1p.value u x * w1pPartialDerivL i v x * W1p.value w x) +
  (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    W1p.value u x * W1p.value v x * w1pPartialDerivL i w x)

private theorem tripleIBPFun_symm (i : Fin d) (u v w : W1p volume Ω 2) :
    tripleIBPFun i u v w = tripleIBPFun i u w v := by
  dsimp only [tripleIBPFun]
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i u x * W1p.value v x * W1p.value w x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL i u x * W1p.value w x * W1p.value v x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value u x * w1pPartialDerivL i v x * W1p.value w x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value u x * W1p.value w x * w1pPartialDerivL i v x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have h3 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value u x * W1p.value v x * w1pPartialDerivL i w x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value u x * w1pPartialDerivL i w x * W1p.value v x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  linarith

private theorem tripleIBPFun_abs_le_on_w1p0 {C3 C6 : ℝ} (hC3 : 0 < C3) (hC6 : 0 < C6)
    (h36 : ∀ {a : W1p volume Ω 2}, a ∈ w1p0Submodule volume Ω 2 →
      MemLp (W1p.value a) 3 (restrictMeas Ω) ∧
      (eLpNorm (W1p.value a) 3 (restrictMeas Ω)).toReal ≤ C3 * ‖a‖ ∧
      MemLp (W1p.value a) 6 (restrictMeas Ω) ∧
      (eLpNorm (W1p.value a) 6 (restrictMeas Ω)).toReal ≤ C6 * ‖a‖)
    (i : Fin d) {u v w : W1p volume Ω 2}
    (hu : u ∈ w1p0Submodule volume Ω 2) (hv : v ∈ w1p0Submodule volume Ω 2)
    (hw : w ∈ w1p0Submodule volume Ω 2) :
    |tripleIBPFun i u v w| ≤ 3 * C3 * C6 * ‖u‖ * ‖v‖ * ‖w‖ := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  have hd (z : W1p volume Ω 2) :
      (eLpNorm (w1pPartialDerivL i z) 2 (restrictMeas Ω)).toReal ≤ ‖z‖ := by
    dsimp only [restrictMeas]; rw [← Lp.norm_def]
    exact (norm_w1pPartialDerivL_le i z).trans (W1p.norm_gradient_le z)
  have hb1 : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i u x * W1p.value v x * W1p.value w x| ≤
      C3 * C6 * ‖u‖ * ‖v‖ * ‖w‖ := by
    have h := (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
      (h36 hv).1 (Lp.memLp (w1pPartialDerivL i u)) (h36 hw).2.2.1).2
    have hcongr : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL i u x * W1p.value v x * W1p.value w x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value v x * w1pPartialDerivL i u x * W1p.value w x :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hcongr]
    exact (h.trans (mul_le_mul (mul_le_mul (h36 hv).2.1 (hd u) ENNReal.toReal_nonneg
      (mul_nonneg hC3.le (norm_nonneg v))) (h36 hw).2.2.2 ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hC3.le (norm_nonneg v)) (norm_nonneg u)))).trans_eq (by ring)
  have hb2 : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value u x * w1pPartialDerivL i v x * W1p.value w x| ≤
      C3 * C6 * ‖u‖ * ‖v‖ * ‖w‖ := by
    have h := (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
      (h36 hu).1 (Lp.memLp (w1pPartialDerivL i v)) (h36 hw).2.2.1).2
    exact (h.trans (mul_le_mul (mul_le_mul (h36 hu).2.1 (hd v) ENNReal.toReal_nonneg
      (mul_nonneg hC3.le (norm_nonneg u))) (h36 hw).2.2.2 ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hC3.le (norm_nonneg u)) (norm_nonneg v)))).trans_eq (by ring)
  have hb3 : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value u x * W1p.value v x * w1pPartialDerivL i w x| ≤
      C3 * C6 * ‖u‖ * ‖v‖ * ‖w‖ := by
    have h := (integrable_and_abs_integral_mul_mul_le (s := 2)
      (h36 hu).1 (h36 hv).2.2.1 (Lp.memLp (w1pPartialDerivL i w))).2
    exact (h.trans (mul_le_mul (mul_le_mul (h36 hu).2.1 (h36 hv).2.2.2 ENNReal.toReal_nonneg
      (mul_nonneg hC3.le (norm_nonneg u))) (hd w) ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hC3.le (norm_nonneg u))
        (mul_nonneg hC6.le (norm_nonneg v))))).trans_eq (by ring)
  dsimp only [tripleIBPFun]
  exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
    ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring))

private theorem tripleIBPFun_sub_on_w1p0
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (i : Fin d) {u v w₁ w₂ : W1p volume Ω 2}
    (hu : u ∈ w1p0Submodule volume Ω 2) (hv0 : v ∈ w1p0Submodule volume Ω 2)
    (hw₁ : w₁ ∈ w1p0Submodule volume Ω 2) (hw₂ : w₂ ∈ w1p0Submodule volume Ω 2) :
    tripleIBPFun i u v (w₁ - w₂) = tripleIBPFun i u v w₁ - tripleIBPFun i u v w₂ := by
  obtain ⟨_, _, _, _, h36⟩ := scalar_w1p_memLp_three_six hb hd1 hd3
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  have hi1 {w : W1p volume Ω 2} (hw : w ∈ w1p0Submodule volume Ω 2) : Integrable (fun x ↦
      (w1pPartialDerivL i u x * W1p.value v x) * W1p.value w x) (restrictMeas Ω) :=
    (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
      (h36 hv0).1 (Lp.memLp (w1pPartialDerivL i u)) (h36 hw).2.2.1).1.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hi2 {w : W1p volume Ω 2} (hw : w ∈ w1p0Submodule volume Ω 2) : Integrable (fun x ↦
      (W1p.value u x * w1pPartialDerivL i v x) * W1p.value w x) (restrictMeas Ω) :=
    (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
      (h36 hu).1 (Lp.memLp (w1pPartialDerivL i v)) (h36 hw).2.2.1).1
  have hi3 (w : W1p volume Ω 2) : Integrable (fun x ↦
      (W1p.value u x * W1p.value v x) * w1pPartialDerivL i w x) (restrictMeas Ω) :=
    (integrable_and_abs_integral_mul_mul_le (s := 2)
      (h36 hu).1 (h36 hv0).2.2.1 (Lp.memLp (w1pPartialDerivL i w))).1
  have hv : ∀ᵐ x ∂restrictMeas Ω,
      W1p.value (w₁ - w₂) x = W1p.value w₁ x - W1p.value w₂ x :=
    W1p.value_sub_ae w₁ w₂
  have hd : ∀ᵐ x ∂restrictMeas Ω,
      w1pPartialDerivL i (w₁ - w₂) x = w1pPartialDerivL i w₁ x - w1pPartialDerivL i w₂ x := by
    rw [map_sub]; exact Lp.coeFn_sub (w1pPartialDerivL i w₁) (w1pPartialDerivL i w₂)
  have hsub_int {f g₁ g₂ g : EuclideanSpace ℝ (Fin d) → ℝ}
      (h₁ : Integrable (fun x ↦ f x * g₁ x) (restrictMeas Ω))
      (h₂ : Integrable (fun x ↦ f x * g₂ x) (restrictMeas Ω))
      (hae : ∀ᵐ x ∂restrictMeas Ω, g x = g₁ x - g₂ x) :
      ∫ x, f x * g x ∂restrictMeas Ω =
        (∫ x, f x * g₁ x ∂restrictMeas Ω) - ∫ x, f x * g₂ x ∂restrictMeas Ω :=
    (integral_congr_ae (hae.mono fun _ hx ↦ by rw [hx]; ring)).trans (integral_sub h₁ h₂)
  have e1 := hsub_int (hi1 hw₁) (hi1 hw₂) hv
  have e2 := hsub_int (hi2 hw₁) (hi2 hw₂) hv
  have e3 := hsub_int (hi3 w₁) (hi3 w₂) hd
  dsimp only [tripleIBPFun]; dsimp only [restrictMeas] at e1 e2 e3; rw [e1, e2, e3]; ring

private theorem w1p_eq_zero_of_test_third
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (i : Fin d) {u v w : W1p volume Ω 2}
    (hu : u ∈ w1p0Submodule volume Ω 2) (hv : v ∈ w1p0Submodule volume Ω 2)
    (hw : w ∈ w1p0Submodule volume Ω 2)
    (htest : ∀ ψ : 𝓓(Ω, ℝ),
      tripleIBPFun i u v (W1p.ofTestFunctionₗ volume Ω 2 ψ) = 0) :
    tripleIBPFun i u v w = 0 := by
  obtain ⟨C3, hC3, C6, hC6, h36⟩ := scalar_w1p_memLp_three_six hb hd1 hd3
  have hw_mem : w ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rwa [← coe_w1p0Submodule]
  rw [Metric.mem_closure_iff] at hw_mem
  by_contra hne
  set T := tripleIBPFun i u v w
  have hpos : 0 < |T| := abs_pos.mpr hne
  set K := 3 * C3 * C6 * ‖u‖ * ‖v‖ + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC3.le) hC6.le)
      (norm_nonneg _)) (norm_nonneg _)) zero_lt_one
  obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := hw_mem (|T| / K) (div_pos hpos hK)
  have hψ0 : W1p.ofTestFunctionₗ volume Ω 2 ψ ∈ w1p0Submodule volume Ω 2 :=
    W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ
  have hdiff_mem : w - W1p.ofTestFunctionₗ volume Ω 2 ψ ∈ w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 (Submodule.sub_mem _
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hw)
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hψ0))
  have heq : T = tripleIBPFun i u v (w - W1p.ofTestFunctionₗ volume Ω 2 ψ) := by
    dsimp only [T]
    rw [tripleIBPFun_sub_on_w1p0 hb hd1 hd3 i hu hv hw hψ0, htest ψ, sub_zero]
  have hlt : |T| < |T| := by
    calc |T|
        = |tripleIBPFun i u v (w - W1p.ofTestFunctionₗ volume Ω 2 ψ)| := congrArg abs heq
      _ ≤ 3 * C3 * C6 * ‖u‖ * ‖v‖ * ‖w - W1p.ofTestFunctionₗ volume Ω 2 ψ‖ :=
          tripleIBPFun_abs_le_on_w1p0 hC3 hC6 h36 i hu hv hdiff_mem
      _ ≤ K * ‖w - W1p.ofTestFunctionₗ volume Ω 2 ψ‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < K * (|T| / K) := mul_lt_mul_of_pos_left (by rwa [← dist_eq_norm]) hK
      _ = |T| := mul_div_cancel₀ _ hK.ne'
  exact hlt.false

private theorem tripleIBPFun_ofTestFunctionₗ (i : Fin d) (a : W1p volume Ω 2) (ψ η : 𝓓(Ω, ℝ)) :
    tripleIBPFun i a (W1p.ofTestFunctionₗ volume Ω 2 ψ) (W1p.ofTestFunctionₗ volume Ω 2 η) = 0 := by
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL i a x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x *
        W1p.value (W1p.ofTestFunctionₗ volume Ω 2 η) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL i a x * (ψ : _ → ℝ) x * (η : _ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) η] with x hψ hη; rw [hψ, hη]
  have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value a x * w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 ψ) x *
        W1p.value (W1p.ofTestFunctionₗ volume Ω 2 η) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value a x * fderiv ℝ (ψ : _ → ℝ) x (EuclideanSpace.single i 1) * (η : _ → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_ofTestFunctionₗ_ae i ψ,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) η] with x hψ hη; rw [hψ, hη]
  have h3 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value a x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x *
        w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 η) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value a x * (ψ : _ → ℝ) x * fderiv ℝ (η : _ → ℝ) x (EuclideanSpace.single i 1) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ,
      w1pPartialDerivL_ofTestFunctionₗ_ae i η] with x hψ hη; rw [hψ, hη]
  have h0 := scalar_triple_ibp_test i a ψ η
  dsimp only [tripleIBPFun]
  linarith

private theorem scalar_triple_ibp_w1p0
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (i : Fin d) (a b c : W1p0 volume Ω 2) :
    tripleIBPFun i (a : W1p volume Ω 2) (b : W1p volume Ω 2) (c : W1p volume Ω 2) = 0 := by
  have ha : (a : W1p volume Ω 2) ∈ w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 a.property
  have hb0 : (b : W1p volume Ω 2) ∈ w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 b.property
  have hc : (c : W1p volume Ω 2) ∈ w1p0Submodule volume Ω 2 :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).1 c.property
  have hany1 (ψ : 𝓓(Ω, ℝ)) :
      tripleIBPFun i (a : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 ψ)
        (c : W1p volume Ω 2) = 0 :=
    w1p_eq_zero_of_test_third hb hd1 hd3 i ha (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ) hc
      (tripleIBPFun_ofTestFunctionₗ i (a : W1p volume Ω 2) ψ)
  rw [tripleIBPFun_symm i (a : W1p volume Ω 2) (b : W1p volume Ω 2) (c : W1p volume Ω 2)]
  exact w1p_eq_zero_of_test_third hb hd1 hd3 i ha hc hb0 fun ψ ↦
    (tripleIBPFun_symm i (a : W1p volume Ω 2) (c : W1p volume Ω 2)
      (W1p.ofTestFunctionₗ volume Ω 2 ψ)).trans (hany1 ψ)

end ScalarTripleIBP

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instTemamNormedAddCommGroup :
    NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instTemamInnerProductSpace :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instTemamNormedSpace :
    NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `AddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instTemamAddCommGroup :
    AddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `Module` shortcut on `SobolevH10Vec Ω`. -/
local instance instTemamModule :
    Module ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedAddCommGroup` shortcut on submodules of `SobolevH10Vec Ω`. -/
local instance instTemamSubNormedAddCommGroup
    (V : Submodule ℝ (SobolevH10Vec Ω)) : NormedAddCommGroup V := Submodule.normedAddCommGroup V

/-- Local `InnerProductSpace` shortcut on submodules of `SobolevH10Vec Ω`. -/
local instance instTemamSubInnerProductSpace
    (V : Submodule ℝ (SobolevH10Vec Ω)) : InnerProductSpace ℝ V := Submodule.innerProductSpace V

/-- Local `NormedSpace` shortcut on submodules of `SobolevH10Vec Ω`. -/
local instance instTemamSubNormedSpace
    (V : Submodule ℝ (SobolevH10Vec Ω)) : NormedSpace ℝ V := InnerProductSpace.toNormedSpace

section ConvectiveTemam
variable (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
include hb hd1 hd3

/-- Componentwise `(3, 2, 6)` Hölder integrability of `v_i (∂_i w_j) z_j` on bounded `Ω`. -/
theorem integrable_convective_component (v w z : SobolevH10Vec Ω) (i j : Fin d) :
    Integrable (fun x ↦ (W1p.value (v i : W1p volume Ω 2) x) *
        (w1pPartialDerivL i (w j : W1p volume Ω 2) x) * (W1p.value (z j : W1p volume Ω 2) x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  exact (integrable_and_abs_integral_mul_mul_le_mid (s := 2) (component_memLp_three hd1 hd3 hb v i)
    (Lp.memLp (w1pPartialDerivL i (w j : W1p volume Ω 2))) (component_memLp_six hd1 hd3 hb z j)).1

/-- `(2, 3, 6)` Hölder integrability of `(div v) * (w · z)` on bounded `Ω`. -/
theorem integrable_div_mul_inner (v w z : SobolevH10Vec Ω) :
    Integrable (fun x ↦ sobolevDivH10L v x *
        ∑ j : Fin d, W1p.value (w j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  have hterm (j : Fin d) : Integrable (fun x ↦ sobolevDivH10L v x *
      W1p.value (w j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x) (restrictMeas Ω) :=
    (integrable_and_abs_integral_mul_mul_le_mid (s := 2) (component_memLp_three hd1 hd3 hb w j)
      (Lp.memLp (sobolevDivH10L v)) (component_memLp_six hd1 hd3 hb z j)).1.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  exact (integrable_finsetSum Finset.univ fun j _ ↦ hterm j).congr
    (Filter.Eventually.of_forall fun x ↦ by simp only [Finset.mul_sum, mul_assoc])

private theorem integral_div_mul_inner_eq_sum (v w z : SobolevH10Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivH10L v x *
        ∑ j : Fin d, W1p.value (w j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        pderivAt v i i x * valAt w j x * valAt z j x := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1
  have hint (i j : Fin d) : Integrable (fun x ↦
      pderivAt v i i x * valAt w j x * valAt z j x) (restrictMeas Ω) :=
    (integrable_and_abs_integral_mul_mul_le_mid (s := 2) (component_memLp_three hd1 hd3 hb w j)
      (Lp.memLp (w1pPartialDerivL i (v i : W1p volume Ω 2)))
      (component_memLp_six hd1 hd3 hb z j)).1.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [pderivAt, valAt]; ring)
  have hcongr : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivH10L v x *
      ∑ j : Fin d, W1p.value (w j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, ∑ j : Fin d, pderivAt v i i x * valAt w j x * valAt z j x := by
    refine integral_congr_ae ?_
    filter_upwards [sobolevDivH10L_apply_ae v] with x hx
    rw [hx, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.mul_sum, mul_assoc, valAt]
  rw [hcongr]
  dsimp only [restrictMeas] at hint
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint i j

private def convRaw (v w z : SobolevH10Vec Ω) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    valAt v i x * pderivAt w i j x * valAt z j x

private theorem convRaw_add_right (v w z₁ z₂ : SobolevH10Vec Ω) :
    convRaw v w (z₁ + z₂) = convRaw v w z₁ + convRaw v w z₂ :=
  sum_sum_integral_add (integrable_convective_component hb hd1 hd3 v w z₁)
    (integrable_convective_component hb hd1 hd3 v w z₂) fun _ j ↦ by
      filter_upwards [w1p_value_add_ae z₁ z₂ j] with x hx
      dsimp only [valAt, pderivAt] at hx ⊢; rw [hx]; ring

omit hb hd1 hd3 in
private theorem convRaw_smul_right (c : ℝ) (v w z : SobolevH10Vec Ω) :
    convRaw v w (c • z) = c * convRaw v w z :=
  sum_sum_integral_smul c fun _ j ↦ by
    filter_upwards [w1p_value_smul_ae c z j] with x hx
    dsimp only [valAt, pderivAt] at hx ⊢; rw [hx]; ring

private theorem convRaw_add_mid (v w₁ w₂ z : SobolevH10Vec Ω) :
    convRaw v (w₁ + w₂) z = convRaw v w₁ z + convRaw v w₂ z :=
  sum_sum_integral_add (integrable_convective_component hb hd1 hd3 v w₁ z)
    (integrable_convective_component hb hd1 hd3 v w₂ z) fun i j ↦ by
      filter_upwards [w1pPartialDerivL_add_ae w₁ w₂ i j] with x hx
      dsimp only [valAt, pderivAt] at hx ⊢; rw [hx]; ring

omit hb hd1 hd3 in
private theorem convRaw_smul_mid (c : ℝ) (v w z : SobolevH10Vec Ω) :
    convRaw v (c • w) z = c * convRaw v w z :=
  sum_sum_integral_smul c fun i j ↦ by
    filter_upwards [w1pPartialDerivL_smul_ae c w i j] with x hx
    dsimp only [valAt, pderivAt] at hx ⊢; rw [hx]; ring

private theorem convRaw_add_left (v₁ v₂ w z : SobolevH10Vec Ω) :
    convRaw (v₁ + v₂) w z = convRaw v₁ w z + convRaw v₂ w z :=
  sum_sum_integral_add (integrable_convective_component hb hd1 hd3 v₁ w z)
    (integrable_convective_component hb hd1 hd3 v₂ w z) fun i _ ↦ by
      filter_upwards [w1p_value_add_ae v₁ v₂ i] with x hx
      dsimp only [valAt, pderivAt] at hx ⊢; rw [hx]; ring

omit hb hd1 hd3 in
private theorem convRaw_smul_left (c : ℝ) (v w z : SobolevH10Vec Ω) :
    convRaw (c • v) w z = c * convRaw v w z :=
  sum_sum_integral_smul c fun i _ ↦ by
    filter_upwards [w1p_value_smul_ae c v i] with x hx
    dsimp only [valAt, pderivAt] at hx ⊢; rw [hx]; ring

private def convFormInner (v w : SobolevH10Vec Ω) : SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun z := convRaw v w z
  map_add' z₁ z₂ := convRaw_add_right hb hd1 hd3 v w z₁ z₂
  map_smul' c z := by rw [RingHom.id_apply, smul_eq_mul]; exact convRaw_smul_right c v w z

private def convFormMid (v : SobolevH10Vec Ω) :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun w := convFormInner hb hd1 hd3 v w
  map_add' w₁ w₂ := LinearMap.ext fun z ↦ convRaw_add_mid hb hd1 hd3 v w₁ w₂ z
  map_smul' c w := LinearMap.ext fun z ↦ convRaw_smul_mid c v w z

/-- Standard convective trilinear form `b(v, w, z) = ∑_{i,j} ∫_Ω v_i (∂_i w_j) z_j`. -/
def sobolevConvectiveForm :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun v := convFormMid hb hd1 hd3 v
  map_add' v₁ v₂ := LinearMap.ext fun w ↦ LinearMap.ext fun z ↦
    convRaw_add_left hb hd1 hd3 v₁ v₂ w z
  map_smul' c v := LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ convRaw_smul_left c v w z

@[simp, grind =]
theorem sobolevConvectiveForm_apply (v w z : SobolevH10Vec Ω) :
    sobolevConvectiveForm hb hd1 hd3 v w z =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (W1p.value (v i : W1p volume Ω 2) x) * (w1pPartialDerivL i (w j : W1p volume Ω 2) x) *
          (W1p.value (z j : W1p volume Ω 2) x) := by rfl

private def temamFormInner (v w : SobolevH10Vec Ω) : SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun z := (1 / 2 : ℝ) *
    (sobolevConvectiveForm hb hd1 hd3 v w z - sobolevConvectiveForm hb hd1 hd3 v z w)
  map_add' z₁ z₂ := by rw [map_add, map_add, LinearMap.add_apply]; ring
  map_smul' c z := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring

private def temamFormMid (v : SobolevH10Vec Ω) :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun w := temamFormInner hb hd1 hd3 v w
  map_add' w₁ w₂ := LinearMap.ext fun z ↦ by
    change (1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 v (w₁ + w₂) z -
        sobolevConvectiveForm hb hd1 hd3 v z (w₁ + w₂)) =
      (1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 v w₁ z -
        sobolevConvectiveForm hb hd1 hd3 v z w₁) +
      (1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 v w₂ z -
        sobolevConvectiveForm hb hd1 hd3 v z w₂)
    rw [map_add, map_add, LinearMap.add_apply]; ring
  map_smul' c w := LinearMap.ext fun z ↦ by
    change (1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 v (c • w) z -
        sobolevConvectiveForm hb hd1 hd3 v z (c • w)) =
      c * ((1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 v w z -
        sobolevConvectiveForm hb hd1 hd3 v z w))
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Temam skew-symmetric convective trilinear form `(1 / 2) * (b(v, w, z) - b(v, z, w))`. -/
def temamTrilinearForm :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun v := temamFormMid hb hd1 hd3 v
  map_add' v₁ v₂ := LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
    change (1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 (v₁ + v₂) w z -
        sobolevConvectiveForm hb hd1 hd3 (v₁ + v₂) z w) =
      (1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 v₁ w z -
        sobolevConvectiveForm hb hd1 hd3 v₁ z w) +
      (1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 v₂ w z -
        sobolevConvectiveForm hb hd1 hd3 v₂ z w)
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply]; ring
  map_smul' c v := LinearMap.ext fun w ↦ LinearMap.ext fun z ↦ by
    change (1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 (c • v) w z -
        sobolevConvectiveForm hb hd1 hd3 (c • v) z w) =
      c * ((1 / 2 : ℝ) * (sobolevConvectiveForm hb hd1 hd3 v w z -
        sobolevConvectiveForm hb hd1 hd3 v z w))
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring

theorem temamTrilinearForm_def (v w z : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 v w z = (1 / 2 : ℝ) *
      (sobolevConvectiveForm hb hd1 hd3 v w z - sobolevConvectiveForm hb hd1 hd3 v z w) := by rfl

@[simp, grind =]
theorem temamTrilinearForm_apply (v w z : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 v w z = (1 / 2 : ℝ) *
      (sobolevConvectiveForm hb hd1 hd3 v w z - sobolevConvectiveForm hb hd1 hd3 v z w) := by rfl

theorem temamTrilinearForm_skew (v w z : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 v w z = -temamTrilinearForm hb hd1 hd3 v z w := by
  simp only [temamTrilinearForm_apply]; ring

@[grind =]
theorem temamTrilinearForm_self_eq_zero (v w : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 v w w = 0 := by
  simp only [temamTrilinearForm_apply, sub_self, mul_zero]

/-- **Green's identity for convective trilinear forms on `H¹₀(Ω; ℝ^d)`**:
`∫_Ω (div v) (w · z) + c(v, w, z) + c(v, z, w) = 0`. -/
theorem integral_div_mul_inner_add_convective_eq_zero (v w z : SobolevH10Vec Ω) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivH10L v x *
        ∑ j : Fin d, W1p.value (w j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x) +
      sobolevConvectiveForm hb hd1 hd3 v w z +
      sobolevConvectiveForm hb hd1 hd3 v z w = 0 := by
  rw [integral_div_mul_inner_eq_sum hb hd1 hd3, sobolevConvectiveForm_apply,
    sobolevConvectiveForm_apply]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  dsimp only [valAt, pderivAt]
  have hswap : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL i (z j : W1p volume Ω 2) x *
        W1p.value (w j : W1p volume Ω 2) x) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (v i : W1p volume Ω 2) x * W1p.value (w j : W1p volume Ω 2) x *
          w1pPartialDerivL i (z j : W1p volume Ω 2) x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hswap]; exact scalar_triple_ibp_w1p0 hb hd1 hd3 i (v i) (w j) (z j)

/-- **Temam integral representation**:
`b*(v, w, z) = c(v, w, z) + (1 / 2) * ∫_Ω (div v) (w · z)`. -/
theorem temamTrilinearForm_eq_convective_add_half_div (v w z : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 v w z =
      sobolevConvectiveForm hb hd1 hd3 v w z +
        (1 / 2 : ℝ) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivH10L v x *
          ∑ j : Fin d, W1p.value (w j : W1p volume Ω 2) x *
            W1p.value (z j : W1p volume Ω 2) x := by
  have hgreen := integral_div_mul_inner_add_convective_eq_zero hb hd1 hd3 v w z
  rw [temamTrilinearForm_apply]; linarith

/-- **Solenoidal reduction**: when `v ∈ solenoidalH10Submodule Ω`, `b*(v, w, z) = c(v, w, z)`. -/
theorem temamTrilinearForm_eq_convective_of_mem_solenoidal {v : SobolevH10Vec Ω}
    (hv : v ∈ solenoidalH10Submodule Ω) (w z : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 v w z = sobolevConvectiveForm hb hd1 hd3 v w z := by
  rw [temamTrilinearForm_eq_convective_add_half_div]
  have hv0 : sobolevDivH10L v = 0 := (mem_solenoidalH10Submodule_iff v).mp hv
  have hzero : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivH10L v x *
      ∑ j : Fin d, W1p.value (w j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x = 0 := by
    have hae : (fun x ↦ sobolevDivH10L v x *
        ∑ j : Fin d, W1p.value (w j : W1p volume Ω 2) x * W1p.value (z j : W1p volume Ω 2) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx
      rw [hv0, hx, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  rw [hzero, mul_zero, add_zero]

private theorem abs_sobolevConvectiveForm_le_L3 {C6 : ℝ}
    (hL6 : ∀ u : SobolevH10Vec Ω, velocityL6Norm u ≤ C6 * formNorm (velocityGradForm Ω) u)
    (v w z : SobolevH10Vec Ω) :
    |sobolevConvectiveForm hb hd1 hd3 v w z| ≤
      (d : ℝ) ^ 2 * C6 * velocityL3Norm v * formNorm (velocityGradForm Ω) w *
        formNorm (velocityGradForm Ω) z := by
  have := holderTriple_3_6_2; have := holderTriple_2_2_1; rw [sobolevConvectiveForm_apply]
  refine (abs_sum_sum_le (fun i j ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (v i : W1p volume Ω 2) x * w1pPartialDerivL i (w j : W1p volume Ω 2) x *
        W1p.value (z j : W1p volume Ω 2) x)
      (C6 * velocityL3Norm v * formNorm (velocityGradForm Ω) w * formNorm (velocityGradForm Ω) z)
      fun i j ↦ ?_).trans_eq (by simp only [Fintype.card_fin]; ring)
  have h1 := (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
    (component_memLp_three hd1 hd3 hb v i) (Lp.memLp (w1pPartialDerivL i (w j : W1p volume Ω 2)))
    (component_memLp_six hd1 hd3 hb z j)).2
  have hv3 := eLpNorm_component_three_le_velocityL3Norm (memLp_three_velocityValFun hd1 hd3 hb v) i
  have hw2 := eLpNorm_w1pPartialDerivL_le_formNorm_grad w i j
  dsimp only [pderivAt, restrictMeas] at hw2
  have hz6 := (eLpNorm_component_six_le_velocityL6Norm
    (memLp_six_velocityValFun hd1 hd3 hb z) j).trans (hL6 z)
  exact (h1.trans (mul_le_mul (mul_le_mul hv3 hw2 ENNReal.toReal_nonneg (velocityL3Norm_nonneg v))
    hz6 ENNReal.toReal_nonneg
    (mul_nonneg (velocityL3Norm_nonneg v) (formNorm_nonneg (velocityGradForm Ω) w)))).trans_eq
    (by ring)

/-- **`L³`-velocity trilinear bound**. -/
theorem exists_abs_temamTrilinearForm_le_L3 :
    ∃ C > 0, ∀ v w z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 v w z| ≤
      C * velocityL3Norm v * formNorm (velocityGradForm Ω) w * formNorm (velocityGradForm Ω) z :=
  (exists_velocityL6Norm_le_grad (Ω := Ω) hd1 hd3 hb).elim fun C6 ⟨hC6, hL6⟩ ↦
    ⟨(d : ℝ) ^ 2 * C6, mul_pos (sq_pos_of_pos (by exact_mod_cast (by omega : 0 < d))) hC6,
      fun v w z ↦ (abs_half_sub_le (abs_sobolevConvectiveForm_le_L3 hb hd1 hd3 hL6 v w z)
        (abs_sobolevConvectiveForm_le_L3 hb hd1 hd3 hL6 v z w)).trans_eq (by ring)⟩

/-- **Coupled `L²`--`H¹₀` and `H¹₀` trilinear bounds** with shared constant `M > 0`. -/
theorem exists_temamCoupledConst {Cp : ℝ} (hCp_pos : 0 < Cp)
    (hCp : ∀ u : SobolevH10Vec Ω,
      formNorm (velocityL2Form Ω) u ≤ Cp * formNorm (velocityGradForm Ω) u) :
    ∃ M > 0,
      (∀ v w z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 v w z| ≤
        M * (Real.sqrt Cp)⁻¹ * Real.sqrt (formNorm (velocityL2Form Ω) v) *
          Real.sqrt (formNorm (velocityGradForm Ω) v) *
          formNorm (velocityGradForm Ω) w * formNorm (velocityGradForm Ω) z) ∧
      (∀ v w z : SobolevH10Vec Ω, |temamTrilinearForm hb hd1 hd3 v w z| ≤
        M * formNorm (velocityGradForm Ω) v * formNorm (velocityGradForm Ω) w *
          formNorm (velocityGradForm Ω) z) :=
  (exists_abs_temamTrilinearForm_le_L3 hb hd1 hd3).elim fun C ⟨hC, hL3⟩ ↦
    (exists_velocityL3Norm_le_interp (Ω := Ω) hd1 hd3 hb).elim fun C3 ⟨hC3, hinterp⟩ ↦
      have hcomb (v w z : SobolevH10Vec Ω) := temam_coupled_arith hC hC3 hCp_pos
        (formNorm_nonneg (velocityGradForm Ω) v) (formNorm_nonneg (velocityGradForm Ω) w)
        (formNorm_nonneg (velocityGradForm Ω) z) (hCp v)
        ((hL3 v w z).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hinterp v) hC.le) (formNorm_nonneg (velocityGradForm Ω) w))
          (formNorm_nonneg (velocityGradForm Ω) z))
      ⟨C * C3 * Real.sqrt Cp, mul_pos (mul_pos hC hC3) (Real.sqrt_pos.mpr hCp_pos),
        fun v w z ↦ (hcomb v w z).1, fun v w z ↦ (hcomb v w z).2⟩

/-- Conservative distributional pairing `z ↦ b(v, w, z) - b(v, z, w)` on `H¹₀(Ω; ℝ^d)`. -/
def temamConservativeDualForm (v w : SobolevH10Vec Ω) : SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun z := sobolevConvectiveForm hb hd1 hd3 v w z - sobolevConvectiveForm hb hd1 hd3 v z w
  map_add' z₁ z₂ := by rw [map_add, map_add, LinearMap.add_apply]; ring
  map_smul' c z := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      RingHom.id_apply]; ring

theorem temamConservativeDualForm_def (v w : SobolevH10Vec Ω) :
    temamConservativeDualForm hb hd1 hd3 v w =
      sobolevConvectiveForm hb hd1 hd3 v w - (sobolevConvectiveForm hb hd1 hd3 v).flip w :=
  LinearMap.ext fun _ ↦ rfl

@[simp, grind =]
theorem temamConservativeDualForm_apply (v w z : SobolevH10Vec Ω) :
    temamConservativeDualForm hb hd1 hd3 v w z =
      sobolevConvectiveForm hb hd1 hd3 v w z - sobolevConvectiveForm hb hd1 hd3 v z w := by rfl

theorem temamTrilinearForm_eq_half_temamConservativeDualForm (v w z : SobolevH10Vec Ω) :
    temamTrilinearForm hb hd1 hd3 v w z =
      (1 / 2 : ℝ) * temamConservativeDualForm hb hd1 hd3 v w z := by rfl

/-- On smooth compactly supported velocity fields `φ, ψ, η ∈ 𝓓(Ω, ℝ^d)` embedded into
`SobolevH10Vec Ω`, `temamConservativeDualForm` evaluates explicitly to the conservative integral
`∑_{i,j} ∫_Ω (φ_i ∂_i ψ_j + ∂_i(φ_i ψ_j)) η_j`. -/
theorem temamConservativeDualForm_testVec (φ ψ η : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) :
    let embed (u : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) : SobolevH10Vec Ω :=
      WithLp.toLp 2 fun k ↦
        ⟨W1p.ofTestFunctionₗ volume Ω 2
            (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) k) u),
          W1p.ofTestFunctionₗ_mem_w1p0Submodule _⟩
    temamConservativeDualForm hb hd1 hd3 (embed φ) (embed ψ) (embed η) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ((φ : _ → _) x i * fderiv ℝ (fun y ↦ (ψ : _ → _) y j) x (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ (φ : _ → _) y i * (ψ : _ → _) y j) x (EuclideanSpace.single i 1)) *
          (η : _ → _) x j := by
  intro embed
  have hgreen := integral_div_mul_inner_add_convective_eq_zero hb hd1 hd3
    (embed φ) (embed ψ) (embed η)
  rw [temamConservativeDualForm_apply,
    show sobolevConvectiveForm hb hd1 hd3 (embed φ) (embed ψ) (embed η) -
        sobolevConvectiveForm hb hd1 hd3 (embed φ) (embed η) (embed ψ) =
      2 * sobolevConvectiveForm hb hd1 hd3 (embed φ) (embed ψ) (embed η) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevDivH10L (embed φ) x *
          ∑ j : Fin d, W1p.value ((embed ψ) j : W1p volume Ω 2) x *
            W1p.value ((embed η) j : W1p volume Ω 2) x by linarith,
    integral_div_mul_inner_eq_sum hb hd1 hd3, sobolevConvectiveForm_apply, Finset.mul_sum]
  have hval (u : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) (k : Fin d) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((embed u) k : W1p volume Ω 2) x = (u : _ → _) x k :=
    (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) k) u)).mono fun _ hx ↦ hx
  have hpd (u : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) (i k : Fin d) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        w1pPartialDerivL i ((embed u) k : W1p volume Ω 2) x =
          fderiv ℝ (fun y ↦ (u : _ → _) y k) x (EuclideanSpace.single i 1) :=
    (w1pPartialDerivL_ofTestFunctionₗ_ae i
      (TestFunction.postcompCLM (EuclideanSpace.proj (𝕜 := ℝ) k) u)).mono fun _ hx ↦ hx
  have hdiv_int (i j : Fin d) : Integrable (fun x ↦
      pderivAt (embed φ) i i x * valAt (embed ψ) j x * valAt (embed η) j x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have := holderTriple_3_6_2; have := holderTriple_2_2_1
    exact (integrable_and_abs_integral_mul_mul_le_mid (s := 2)
      (component_memLp_three hd1 hd3 hb (embed ψ) j)
      (Lp.memLp (w1pPartialDerivL i ((embed φ) i : W1p volume Ω 2)))
      (component_memLp_six hd1 hd3 hb (embed η) j)).1.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [pderivAt, valAt]; ring)
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul, ← integral_add
    ((integrable_convective_component hb hd1 hd3 (embed φ) (embed ψ) (embed η) i j).const_mul 2)
    (hdiv_int i j)]
  refine integral_congr_ae ?_
  filter_upwards [hval φ i, hval ψ j, hval η j, hpd φ i i, hpd ψ i j] with x hφ hψ hη hdφ hdψ
  have hd1' : DifferentiableAt ℝ (fun y ↦ (φ : _ → _) y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp φ.contDiff).differentiable (by simp) x
  have hd2' : DifferentiableAt ℝ (fun y ↦ (ψ : _ → _) y j) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp ψ.contDiff).differentiable (by simp) x
  have hprod : fderiv ℝ (fun y ↦ (φ : _ → _) y i * (ψ : _ → _) y j) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ (φ : _ → _) y i) x (EuclideanSpace.single i 1) * (ψ : _ → _) x j +
        (φ : _ → _) x i * fderiv ℝ (fun y ↦ (ψ : _ → _) y j) x (EuclideanSpace.single i 1) := by
    rw [fderiv_fun_mul hd1' hd2', add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  dsimp only [pderivAt, valAt]
  rw [hφ, hψ, hη, hdφ, hdψ, hprod]; ring

/-- **Conservative `H⁻¹` dual bound**. -/
theorem abs_temamTrilinearForm_le_half_dualFormNorm (v w z : SobolevH10Vec Ω) :
    |temamTrilinearForm hb hd1 hd3 v w z| ≤
      (1 / 2 : ℝ) * dualFormNorm (velocityGradForm Ω)
        (temamConservativeDualForm hb hd1 hd3 v w) * formNorm (velocityGradForm Ω) z :=
  (exists_poincare_velocityH10 (Ω := Ω) hb).elim fun _ ⟨hCp_pos, hCp⟩ ↦
    (exists_temamCoupledConst hb hd1 hd3 hCp_pos hCp).elim fun M ⟨_, _, hM⟩ ↦
      have hbdd : ∃ C : ℝ, ∀ u : SobolevH10Vec Ω,
          |temamConservativeDualForm hb hd1 hd3 v w u| ≤ C * formNorm (velocityGradForm Ω) u :=
        ⟨2 * M * formNorm (velocityGradForm Ω) v * formNorm (velocityGradForm Ω) w, fun u ↦
          (abs_le_two_mul_of_abs_half_le (hM v w u)).trans_eq (by ring)⟩
      (abs_half_le_of_abs_le
        (abs_apply_le_dualFormNorm_mul (isInnerProductForm_velocityGradForm hb) hbdd z)).trans_eq
        (mul_assoc _ _ _).symm

private def galerkinTemamMid (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u : Vh) :
    Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ where
  toFun v := (temamTrilinearForm hb hd1 hd3 u.val v.val).comp Vh.subtype
  map_add' v₁ v₂ := LinearMap.ext fun w ↦ by
    change temamTrilinearForm hb hd1 hd3 u.val (v₁.val + v₂.val) w.val =
      temamTrilinearForm hb hd1 hd3 u.val v₁.val w.val +
          temamTrilinearForm hb hd1 hd3 u.val v₂.val w.val
    rw [map_add, LinearMap.add_apply]
  map_smul' c v := LinearMap.ext fun w ↦ by
    change temamTrilinearForm hb hd1 hd3 u.val (c • v.val) w.val =
      c * temamTrilinearForm hb hd1 hd3 u.val v.val w.val
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Galerkin restriction of `temamTrilinearForm` to `Vh ≤ H¹₀(Ω; ℝ^d)`. -/
def galerkinTemamForm (Vh : Submodule ℝ (SobolevH10Vec Ω)) :
    Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ where
  toFun u := galerkinTemamMid hb hd1 hd3 Vh u
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    change temamTrilinearForm hb hd1 hd3 (u₁.val + u₂.val) v.val w.val =
      temamTrilinearForm hb hd1 hd3 u₁.val v.val w.val +
          temamTrilinearForm hb hd1 hd3 u₂.val v.val w.val
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
  map_smul' c u := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
    change temamTrilinearForm hb hd1 hd3 (c • u.val) v.val w.val =
      c * temamTrilinearForm hb hd1 hd3 u.val v.val w.val
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

theorem galerkinTemamForm_def (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v w : Vh) :
    galerkinTemamForm hb hd1 hd3 Vh u v w = temamTrilinearForm hb hd1 hd3 u.val v.val w.val := by
        rfl

@[simp, grind =]
theorem galerkinTemamForm_apply (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v w : Vh) :
    galerkinTemamForm hb hd1 hd3 Vh u v w = temamTrilinearForm hb hd1 hd3 u.val v.val w.val := by
        rfl

theorem galerkinTemamForm_skew (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v w : Vh) :
    galerkinTemamForm hb hd1 hd3 Vh u v w = -galerkinTemamForm hb hd1 hd3 Vh u w v :=
  temamTrilinearForm_skew hb hd1 hd3 u.val v.val w.val

@[grind =]
theorem galerkinTemamForm_self_eq_zero (Vh : Submodule ℝ (SobolevH10Vec Ω)) (u v : Vh) :
    galerkinTemamForm hb hd1 hd3 Vh u v v = 0 :=
  temamTrilinearForm_self_eq_zero hb hd1 hd3 u.val v.val

end ConvectiveTemam

end TauCeti.PDE
