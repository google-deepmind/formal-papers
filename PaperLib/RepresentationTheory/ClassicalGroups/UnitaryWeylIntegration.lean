/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
public import PaperLib.RepresentationTheory.Compact.ClassFunction
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.RepresentationTheory.ClassicalGroups.Contragredient
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Classification
import TauCeti.RepresentationTheory.Compact.Invariants

/-!
# The Weyl Integration Formula for the Unitary Group `U(N)`

This module establishes the Weyl integration formula on the compact unitary group
`Matrix.unitaryGroup (Fin N) ℂ` for every `N : ℕ` without differential geometry, together with
monotone-convergence and dominated-convergence extensions suitable for singular class functions.

## Main declarations

* **Maximal torus, Weyl weight, and torus measures**: `TauCeti.unitaryTorusDiag`,
  `TauCeti.unitaryWeylWeight`, `TauCeti.unitaryWeylWeight_eq_prod_Ioi`,
  `TauCeti.unitaryWeylWeight_eq_prod_filter`, `TauCeti.unitaryTorusMeasure`,
  `TauCeti.integral_unitaryTorusMeasure_eq_Ioc_neg_pi_pi`, `TauCeti.unitaryWeylMeasure`,
  `TauCeti.isProbabilityMeasure_unitaryWeylMeasure`.
* **Character integrals and completeness**: `TauCeti.unitaryWeylChar`,
  `TauCeti.integral_haarProb_unitaryWeylChar`,
  `TauCeti.integral_unitaryTorusMeasure_unitaryWeylChar_mul_weight`,
  `TauCeti.integral_unitaryTorusMeasure_unitaryWeylWeight`,
  `TauCeti.topologicalClosure_span_unitaryWeylChar_eq_classFunctionSubmodule`.
* **Continuous Weyl integration formulas**:
  `TauCeti.integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous`,
  `TauCeti.integral_haarProb_unitaryGroup_eq_torus_of_continuous`,
  `TauCeti.integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous_real`,
  `TauCeti.integral_haarProb_unitaryGroup_eq_torus_of_continuous_real`.
* **Extended-real monotone and dominated convergence extensions**:
  `TauCeti.lintegral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous`,
  `TauCeti.lintegral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_monotone`,
  `TauCeti.integrable_haarProb_unitaryGroup_and_integral_eq_of_tendsto`.
* **Concrete witnesses (`N = 1` and `N = 2`)**: `TauCeti.unitaryWeylWeight_one`,
  `TauCeti.unitaryWeylMeasure_one`, `TauCeti.integral_haarProb_unitaryGroup_one_of_continuous`,
  `TauCeti.unitaryWeylWeight_two`, `TauCeti.unitaryWeylWeight_two_eq_four_sin_sq`,
  `TauCeti.unitaryWeylWeight_two_witness_pos_neg`,
  `TauCeti.integral_haarProb_unitaryGroup_two_trace`,
  `TauCeti.integral_haarProb_unitaryGroup_two_norm_sq_trace`.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace TensorProduct Topology

namespace TauCeti

/-! ### Maximal torus parametrization, Weyl weight, and torus measures -/

section Setup

/-- The diagonal unitary matrix $\mathrm{diag}(e^{i\theta_0}, \dots, e^{i\theta_{N-1}}) \in U(N)$
parametrized by eigenangles $\theta : \mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def unitaryTorusDiag (N : ℕ) (θ : Fin N → ℝ) : Matrix.unitaryGroup (Fin N) ℂ :=
  unitaryTorusHom (Fin N) fun j ↦ Circle.exp (θ j)

theorem unitaryTorusDiag_def (N : ℕ) (θ : Fin N → ℝ) :
    unitaryTorusDiag N θ = unitaryTorusHom (Fin N) fun j ↦ Circle.exp (θ j) := (rfl)

@[simp, grind =]
theorem coe_unitaryTorusDiag (N : ℕ) (θ : Fin N → ℝ) :
    (unitaryTorusDiag N θ : _root_.Matrix (Fin N) (Fin N) ℂ) =
      _root_.Matrix.diagonal fun j ↦ Complex.exp (Complex.I * (θ j : ℂ)) := by
  rw [unitaryTorusDiag_def, coe_unitaryTorusHom]
  congr 1; funext j; rw [Circle.coe_exp, mul_comm]

@[simp, grind =]
theorem toUnits_unitaryTorusDiag (N : ℕ) (θ : Fin N → ℝ) :
    Unitary.toUnits (unitaryTorusDiag N θ) =
      Matrix.GeneralLinearGroup.diagonal fun j ↦ Circle.toUnits (Circle.exp (θ j)) := by
  rw [unitaryTorusDiag_def, toUnits_unitaryTorusHom]

@[fun_prop]
theorem continuous_unitaryTorusDiag (N : ℕ) : Continuous (unitaryTorusDiag N) :=
  continuous_unitaryTorusHom.comp (continuous_pi fun j ↦ Circle.exp.continuous.comp
    (continuous_apply j))

/-- `TauCeti.unitaryTorusDiag` is $2\pi$-periodic in every eigenangle coordinate. -/
theorem unitaryTorusDiag_update_add_two_pi (N : ℕ) (θ : Fin N → ℝ) (j : Fin N) :
    unitaryTorusDiag N (Function.update θ j (θ j + 2 * Real.pi)) = unitaryTorusDiag N θ := by
  rw [unitaryTorusDiag_def, unitaryTorusDiag_def]; congr 1; funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

/-- The Weyl integration density factor $|\Delta(e^{i\theta_0}, \dots, e^{i\theta_{N-1}})|^2$ on
eigenangles $\theta : \mathrm{Fin}\,N \to \mathbb{R}$. -/
noncomputable def unitaryWeylWeight (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  ‖glWeylDenom N fun j ↦ Circle.toUnits (Circle.exp (θ j))‖ ^ 2

theorem unitaryWeylWeight_def (N : ℕ) (θ : Fin N → ℝ) :
    unitaryWeylWeight N θ = ‖glWeylDenom N fun j ↦ Circle.toUnits (Circle.exp (θ j))‖ ^ 2 := (rfl)

/-- `TauCeti.unitaryWeylWeight` is everywhere nonnegative. -/
theorem unitaryWeylWeight_nonneg (N : ℕ) (θ : Fin N → ℝ) : 0 ≤ unitaryWeylWeight N θ :=
  sq_nonneg _

/-- Complex factorization `unitaryWeylWeight N θ = Δ(e^{iθ}) · conj (Δ(e^{iθ}))`. -/
theorem ofReal_unitaryWeylWeight_eq_mul_conj (N : ℕ) (θ : Fin N → ℝ) :
    (unitaryWeylWeight N θ : ℂ) =
      glWeylDenom N (fun j ↦ Circle.toUnits (Circle.exp (θ j))) *
        starRingEnd ℂ (glWeylDenom N fun j ↦ Circle.toUnits (Circle.exp (θ j))) := by
  rw [unitaryWeylWeight_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Vandermonde product formula for `TauCeti.unitaryWeylWeight` indexed by `Finset.Ioi`. -/
theorem unitaryWeylWeight_eq_prod_Ioi (N : ℕ) (θ : Fin N → ℝ) :
    unitaryWeylWeight N θ =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
        ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 := by
  rw [unitaryWeylWeight_def, glWeylDenom_eq_prod_sub, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, mul_comm (Complex.I)]

/-- Vandermonde product formula for `TauCeti.unitaryWeylWeight` indexed by `Finset.univ.filter`. -/
theorem unitaryWeylWeight_eq_prod_filter (N : ℕ) (θ : Fin N → ℝ) :
    unitaryWeylWeight N θ =
      ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
        ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 := by
  rw [unitaryWeylWeight_eq_prod_Ioi]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl

@[fun_prop]
theorem continuous_unitaryWeylWeight (N : ℕ) : Continuous (unitaryWeylWeight N) := by
  rw [show unitaryWeylWeight N = fun θ ↦ ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
    ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ ^ 2 from
      funext (unitaryWeylWeight_eq_prod_Ioi N)]
  fun_prop

/-- `TauCeti.unitaryWeylWeight` is $2\pi$-periodic in every eigenangle coordinate. -/
theorem unitaryWeylWeight_update_add_two_pi (N : ℕ) (θ : Fin N → ℝ) (j : Fin N) :
    unitaryWeylWeight N (Function.update θ j (θ j + 2 * Real.pi)) = unitaryWeylWeight N θ := by
  rw [unitaryWeylWeight_def, unitaryWeylWeight_def]
  have ht : (fun k ↦ Circle.toUnits (Circle.exp (Function.update θ j (θ j + 2 * Real.pi) k))) =
      fun k ↦ Circle.toUnits (Circle.exp (θ k)) := by
    funext k; by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [ht]

private theorem unitaryWeylWeight_le (N : ℕ) (θ : Fin N → ℝ) :
    unitaryWeylWeight N θ ≤ ∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (4 : ℝ) := by
  rw [unitaryWeylWeight_eq_prod_Ioi]
  gcongr with i _ j _
  have h1 : ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]; norm_num)
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ i : ℂ)) -
    Complex.exp (Complex.I * (θ j : ℂ)))]

/-- Normalized Lebesgue probability measure on `(0, 2π]^N`. -/
noncomputable def unitaryTorusMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))

theorem unitaryTorusMeasure_def (N : ℕ) :
    unitaryTorusMeasure N =
      Measure.pi fun _ : Fin N ↦
        (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)) := (rfl)

private theorem isProbabilityMeasure_circleAngleIoc (a : ℝ) :
    IsProbabilityMeasure
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc a (a + 2 * Real.pi))) :=
  ⟨by
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc,
      add_sub_cancel_left]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top⟩

/-- `TauCeti.unitaryTorusMeasure N` is a probability measure on `Fin N → ℝ`. -/
instance isProbabilityMeasure_unitaryTorusMeasure (N : ℕ) :
    IsProbabilityMeasure (unitaryTorusMeasure N) := by
  have : IsProbabilityMeasure
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    simpa only [zero_add] using isProbabilityMeasure_circleAngleIoc 0
  rw [unitaryTorusMeasure_def]; infer_instance

/-- The Weyl integration measure `(N!)⁻¹ |Δ(e^{iθ})|² dθ / (2π)^N` on `Fin N → ℝ`. -/
noncomputable def unitaryWeylMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  (unitaryTorusMeasure N).withDensity fun θ ↦
    ENNReal.ofReal ((N.factorial : ℝ)⁻¹ * unitaryWeylWeight N θ)

theorem unitaryWeylMeasure_def (N : ℕ) :
    unitaryWeylMeasure N =
      (unitaryTorusMeasure N).withDensity fun θ ↦
        ENNReal.ofReal ((N.factorial : ℝ)⁻¹ * unitaryWeylWeight N θ) := (rfl)

private noncomputable def shiftNegPiPi1D (x : ℝ) : ℝ :=
  if x ∈ Set.Ioc (-Real.pi) 0 then x + 2 * Real.pi
  else if x ∈ Set.Ioc Real.pi (2 * Real.pi) then x - 2 * Real.pi
  else x

private theorem shiftNegPiPi1D_involutive : Function.Involutive shiftNegPiPi1D := fun x ↦ by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold shiftNegPiPi1D
  by_cases h1 : x ∈ Set.Ioc (-Real.pi) 0
  · simp only [Set.mem_Ioc] at h1
    have h1' : ¬ (x + 2 * Real.pi ∈ Set.Ioc (-Real.pi) 0) := fun h ↦ by linarith [h.2]
    have h2' : x + 2 * Real.pi ∈ Set.Ioc Real.pi (2 * Real.pi) := ⟨by linarith, by linarith⟩
    simp [h1, h1', h2']
  · by_cases h2 : x ∈ Set.Ioc Real.pi (2 * Real.pi)
    · simp only [Set.mem_Ioc] at h2
      have h1' : x - 2 * Real.pi ∈ Set.Ioc (-Real.pi) 0 := ⟨by linarith, by linarith⟩
      simp [h1, h2, h1']
    · simp [h1, h2]

private noncomputable def shiftNegPiPiEquiv1D : ℝ ≃ᵐ ℝ where
  toFun := shiftNegPiPi1D
  invFun := shiftNegPiPi1D
  left_inv := shiftNegPiPi1D_involutive
  right_inv := shiftNegPiPi1D_involutive
  measurable_toFun := Measurable.ite measurableSet_Ioc (measurable_id.add_const _)
    (Measurable.ite measurableSet_Ioc (measurable_id.sub_const _) measurable_id)
  measurable_invFun := Measurable.ite measurableSet_Ioc (measurable_id.add_const _)
    (Measurable.ite measurableSet_Ioc (measurable_id.sub_const _) measurable_id)

private theorem measurePreserving_shiftNegPiPiEquiv (N : ℕ) :
    MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin N ↦ shiftNegPiPiEquiv1D)
      (Measure.pi fun _ : Fin N ↦
        (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      (unitaryTorusMeasure N) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : IsProbabilityMeasure
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      isProbabilityMeasure_circleAngleIoc (-Real.pi)
  have h2 : IsProbabilityMeasure
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    simpa only [zero_add] using isProbabilityMeasure_circleAngleIoc 0
  have h1D : MeasurePreserving shiftNegPiPiEquiv1D
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi))
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    refine MeasurePreserving.smul_measure
      ⟨shiftNegPiPiEquiv1D.measurable, Measure.ext fun s hs ↦ ?_⟩ _
    have hsp1 : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hpi.le).symm
    have hsp2 : Set.Ioc (0 : ℝ) (2 * Real.pi) =
        Set.Ioc 0 Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) :=
      (Set.Ioc_union_Ioc_eq_Ioc hpi.le (by linarith)).symm
    rw [Measure.map_apply shiftNegPiPiEquiv1D.measurable hs,
      Measure.restrict_apply (shiftNegPiPiEquiv1D.measurable hs), Measure.restrict_apply hs,
      hsp1, hsp2, Set.inter_union_distrib_left, Set.inter_union_distrib_left,
      measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (Set.Ioc_disjoint_Ioc_of_le le_rfl))
        ((shiftNegPiPiEquiv1D.measurable hs).inter measurableSet_Ioc),
      measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (Set.Ioc_disjoint_Ioc_of_le le_rfl)) (hs.inter measurableSet_Ioc), add_comm]
    congr 1
    · have hset : shiftNegPiPiEquiv1D ⁻¹' s ∩ Set.Ioc 0 Real.pi = s ∩ Set.Ioc 0 Real.pi := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
        refine and_congr_left fun ⟨h0, h1⟩ ↦ ?_
        have hfx : shiftNegPiPiEquiv1D x = x := by
          change shiftNegPiPi1D x = x; unfold shiftNegPiPi1D
          rw [ite_eq_right (fun h : x ∈ Set.Ioc (-Real.pi) 0 ↦ by linarith [h.2]),
            ite_eq_right (fun h : x ∈ Set.Ioc Real.pi (2 * Real.pi) ↦ by linarith [h.1])]
        rw [hfx]
      rw [hset]
    · have hset : shiftNegPiPiEquiv1D ⁻¹' s ∩ Set.Ioc (-Real.pi) 0 =
          (fun x ↦ x + 2 * Real.pi) ⁻¹' (s ∩ Set.Ioc Real.pi (2 * Real.pi)) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
        refine ⟨fun ⟨hx, h0, h1⟩ ↦ ?_, fun ⟨hx, h0, h1⟩ ↦ ?_⟩
        · have hfx : shiftNegPiPiEquiv1D x = x + 2 * Real.pi := by
            change shiftNegPiPi1D x = _; unfold shiftNegPiPi1D; exact ite_eq_left ⟨h0, h1⟩
          rw [hfx] at hx; exact ⟨hx, by linarith, by linarith⟩
        · have hI : x ∈ Set.Ioc (-Real.pi) 0 := ⟨by linarith, by linarith⟩
          have hfx : shiftNegPiPiEquiv1D x = x + 2 * Real.pi := by
            change shiftNegPiPi1D x = _; unfold shiftNegPiPi1D; exact ite_eq_left hI
          exact ⟨by rwa [hfx], hI⟩
      rw [hset]; exact measure_preimage_add_right volume (2 * Real.pi) _
  exact measurePreserving_pi _ _ fun _ ↦ h1D

private theorem periodic_comp_shiftNegPiPi {N : ℕ} {E : Type*} {f : (Fin N → ℝ) → E}
    (hper : ∀ (θ : Fin N → ℝ) (j : Fin N), f (Function.update θ j (θ j + 2 * Real.pi)) = f θ)
    (θ : Fin N → ℝ) : f (fun j ↦ shiftNegPiPiEquiv1D (θ j)) = f θ := by
  have hsub : ∀ (φ : Fin N → ℝ) (j : Fin N),
      f (Function.update φ j (φ j - 2 * Real.pi)) = f φ := fun φ j ↦ by
    have h := hper (Function.update φ j (φ j - 2 * Real.pi)) j
    simp only [Function.update_self, sub_add_cancel, Function.update_idem] at h
    rw [Function.update_eq_self] at h; exact h.symm
  have hstep : ∀ s : Finset (Fin N),
      f (fun j ↦ if j ∈ s then shiftNegPiPiEquiv1D (θ j) else θ j) = f θ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hupd : (fun j ↦ if j ∈ insert a s then shiftNegPiPiEquiv1D (θ j) else θ j) =
          Function.update (fun j ↦ if j ∈ s then shiftNegPiPiEquiv1D (θ j) else θ j) a
            (shiftNegPiPiEquiv1D (θ a)) := by
        funext j; by_cases hj : j = a
        · subst hj; simp
        · simp [hj]
      rw [hupd]
      set φ : Fin N → ℝ := fun j ↦ if j ∈ s then shiftNegPiPiEquiv1D (θ j) else θ j
      have hφa : φ a = θ a := ite_eq_right ha
      change f (Function.update φ a (shiftNegPiPi1D (θ a))) = f θ
      unfold shiftNegPiPi1D; split_ifs
      · rw [← hφa, hper φ a, ih]
      · rw [← hφa, hsub φ a, ih]
      · rw [← hφa, Function.update_eq_self, ih]
  simpa using hstep Finset.univ

/-- Periodic-shift invariance for Bochner integrals over `TauCeti.unitaryTorusMeasure`:
any coordinatewise $2\pi$-periodic function has the same integral over `(0, 2π]^N` as over
`(-π, π]^N`. -/
theorem integral_unitaryTorusMeasure_eq_Ioc_neg_pi_pi {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin N → ℝ) → E}
    (hper : ∀ (θ : Fin N → ℝ) (j : Fin N), f (Function.update θ j (θ j + 2 * Real.pi)) = f θ) :
    ∫ θ, f θ ∂(unitaryTorusMeasure N) =
      ∫ θ, f θ ∂(Measure.pi fun _ : Fin N ↦
        (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  let e := MeasurableEquiv.piCongrRight fun _ : Fin N ↦ shiftNegPiPiEquiv1D
  rw [← (measurePreserving_shiftNegPiPiEquiv N).integral_comp e.measurableEmbedding f]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ periodic_comp_shiftNegPiPi hper θ)

/-- Periodic-shift invariance for extended-real Lebesgue integrals over
`TauCeti.unitaryTorusMeasure` between `(0, 2π]^N` and `(-π, π]^N`. -/
theorem lintegral_unitaryTorusMeasure_eq_Ioc_neg_pi_pi {N : ℕ} {g : (Fin N → ℝ) → ℝ≥0∞}
    (hper : ∀ (θ : Fin N → ℝ) (j : Fin N), g (Function.update θ j (θ j + 2 * Real.pi)) = g θ) :
    ∫⁻ θ, g θ ∂(unitaryTorusMeasure N) =
      ∫⁻ θ, g θ ∂(Measure.pi fun _ : Fin N ↦
        (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  let e := MeasurableEquiv.piCongrRight fun _ : Fin N ↦ shiftNegPiPiEquiv1D
  rw [← (measurePreserving_shiftNegPiPiEquiv N).lintegral_comp_emb e.measurableEmbedding g]
  exact lintegral_congr fun θ ↦ periodic_comp_shiftNegPiPi hper θ

/-- Periodic-shift invariance for integrability over `TauCeti.unitaryTorusMeasure` between
`(0, 2π]^N` and `(-π, π]^N`. -/
theorem integrable_unitaryTorusMeasure_iff_Ioc_neg_pi_pi {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f : (Fin N → ℝ) → E}
    (hper : ∀ (θ : Fin N → ℝ) (j : Fin N), f (Function.update θ j (θ j + 2 * Real.pi)) = f θ) :
    Integrable f (unitaryTorusMeasure N) ↔
      Integrable f (Measure.pi fun _ : Fin N ↦
        (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  let e := MeasurableEquiv.piCongrRight fun _ : Fin N ↦ shiftNegPiPiEquiv1D
  rw [← (measurePreserving_shiftNegPiPiEquiv N).integrable_comp_emb e.measurableEmbedding]
  exact integrable_congr (Eventually.of_forall fun θ ↦ periodic_comp_shiftNegPiPi hper θ)

end Setup

/-! ### Continuous transport of rational representations to `U(N)` and character integrals -/

section CharacterIntegrals

private noncomputable def rationalToEuclideanEquiv {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
  have : Module.Finite ℂ W := hρ.finite
  (Module.finBasis ℂ W).equivFun.trans (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv

private noncomputable def rationalToUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    ContRepresentation ℂ (Matrix.unitaryGroup (Fin N) ℂ)
      (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))) :=
  let T := rationalToEuclideanEquiv hρ
  .ofMonoidHom
    { toFun U := LinearMap.toContinuousLinearMap (T.conj (ρ (Unitary.toUnits U)))
      map_one' := by ext x; simp [LinearEquiv.conj_apply]
      map_mul' U V := by ext x; simp [LinearEquiv.conj_apply, map_mul] }

private theorem rationalToUnitaryContRep_apply {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (w : W) :
    rationalToUnitaryContRep hρ U (rationalToEuclideanEquiv hρ w) =
      rationalToEuclideanEquiv hρ (ρ (Unitary.toUnits U) w) :=
  congrArg (fun v ↦ rationalToEuclideanEquiv hρ (ρ (Unitary.toUnits U) v))
    ((rationalToEuclideanEquiv hρ).symm_apply_apply w)

private theorem continuous_rationalToUnitaryContRep {N : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ) :
    Continuous (rationalToUnitaryContRep hρ) := by
  have : Module.Finite ℂ W := hρ.finite
  refine continuous_clm_apply.mpr fun y ↦
    (EuclideanSpace.equiv _ ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact hρ.continuous_dual_apply_toUnits ((Module.finBasis ℂ W).coord i)
    ((rationalToEuclideanEquiv hρ).symm y)

/-- The continuous character $\chi_\lambda : U(N) \to \mathbb{C}$ of the rational Weyl module
`TauCeti.rationalWeylRep ℂ N l` restricted to the unitary group. -/
noncomputable def unitaryWeylChar (N : ℕ) (l : DominantWeight N) :
    C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) :=
  ContRepresentation.character
    (rationalToUnitaryContRep (isRationalRep_rationalWeylRep N l))
    (continuous_rationalToUnitaryContRep (isRationalRep_rationalWeylRep N l))

@[simp, grind =]
theorem unitaryWeylChar_apply (N : ℕ) (l : DominantWeight N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N l U = (rationalWeylRep ℂ N l).character (Unitary.toUnits U) := by
  have hρ := isRationalRep_rationalWeylRep N l
  have : Module.Finite ℂ _ := hρ.finite
  let eqv : Representation.Equiv
      ((rationalWeylRep ℂ N l).comp
        (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ))
      (rationalToUnitaryContRep hρ).toRepresentation :=
    Representation.Equiv.mk (rationalToEuclideanEquiv hρ) fun V ↦ LinearMap.ext fun w ↦ by
      simpa [_root_.ContRepresentation.toMonoidHom_apply] using
        (rationalToUnitaryContRep_apply hρ V w).symm
  rw [unitaryWeylChar, ContRepresentation.coe_character]
  exact (congrFun (Representation.char_iso eqv) U).symm

/-- Every rational Weyl character `TauCeti.unitaryWeylChar N l` is a class function on `U(N)`. -/
theorem isClassFunction_unitaryWeylChar (N : ℕ) (l : DominantWeight N) :
    IsClassFunction (unitaryWeylChar N l) :=
  ContRepresentation.isClassFunction_character _ _

private theorem char_rationalWeylRep_eq_one_of_zero {N : ℕ} {l : DominantWeight N} (hl : l.val = 0)
    (t : Fin N → ℂˣ) :
    (rationalWeylRep ℂ N l).character (Matrix.GeneralLinearGroup.diagonal t) = 1 := by
  have hdet : l.detShift = 0 := by
    cases N with
    | zero => exact DominantWeight.detShift_eq_zero_of_isEmpty l
    | succ m => rw [DominantWeight.detShift_succ, hl]; rfl
  have hshape : l.detShiftShape = ⊥ := by
    apply YoungDiagram.rowLen_injective; funext i
    have hbot : (⊥ : YoungDiagram).rowLen i = 0 := Nat.eq_zero_of_not_pos fun h ↦
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    rw [hbot]; by_cases hi : i < N
    · have h := DominantWeight.rowLen_detShiftShape l ⟨i, hi⟩
      rw [hdet, hl] at h; simpa using h
    · exact DominantWeight.rowLen_detShiftShape_eq_zero_of_le l (by omega)
  change (rationalWeylFDRep ℂ N l).character (Matrix.GeneralLinearGroup.diagonal t) = 1
  rw [char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly, hdet, hshape,
    diagramSchurPoly_bot, zpow_zero, Units.val_one, one_mul, map_one]

/-- The rational Weyl character of the trivial weight `l = 0` is identically `1`. -/
theorem unitaryWeylChar_eq_one_of_zero {N : ℕ} {l : DominantWeight N} (hl : l.val = 0)
    (U : Matrix.unitaryGroup (Fin N) ℂ) : unitaryWeylChar N l U = 1 := by
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom U
  rw [(isClassFunction_unitaryWeylChar N l).apply_eq_of_isConj hz, unitaryWeylChar_apply,
    toUnits_unitaryTorusHom, char_rationalWeylRep_eq_one_of_zero hl]

/-- **Haar integral of rational Weyl characters on `U(N)`**: for every dominant weight `l`,
$\int_{U(N)} \chi_l(U)\,dU = \delta_{l, 0}$. -/
theorem integral_haarProb_unitaryWeylChar (N : ℕ) (l : DominantWeight N) :
    ∫ U, unitaryWeylChar N l U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      if l.val = 0 then 1 else 0 := by
  by_cases hl : l.val = 0
  · simp [hl, unitaryWeylChar_eq_one_of_zero hl]
  · simp only [hl, ↓reduceIte]
    let π := rationalToUnitaryContRep (isRationalRep_rationalWeylRep N l)
    have hπ := continuous_rationalToUnitaryContRep (isRationalRep_rationalWeylRep N l)
    refine (ContRepresentation.integral_character_eq_zero_iff π hπ).mpr ?_
    rw [Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    let T := rationalToEuclideanEquiv (isRationalRep_rationalWeylRep N l)
    let w : ↥(weylModuleOfShape ℂ N l.detShiftShape).toSubmodule := T.symm v
    have hw0 : w ≠ 0 := fun h ↦ hv0 (by simpa [w] using congrArg T h)
    have hwinv : ∀ U : Matrix.unitaryGroup (Fin N) ℂ,
        rationalWeylRep ℂ N l (Unitary.toUnits U) w = w := fun U ↦ by
      apply T.injective
      rw [← rationalToUnitaryContRep_apply (isRationalRep_rationalWeylRep N l) U w,
        show T w = v from T.apply_symm_apply v]; exact hv U
    let φ : ℂ →ₗ[ℂ] ↥(weylModuleOfShape ℂ N l.detShiftShape).toSubmodule :=
      LinearMap.toSpanSingleton ℂ _ w
    have hφ_gl : (detPowerRep ℂ N 0).IsIntertwiningMap (rationalWeylRep ℂ N l) φ :=
      (isRationalRep_detPowerRep 0).isIntertwiningMap_of_comp_toUnits
        (isRationalRep_rationalWeylRep N l) ⟨fun U c ↦ by simp [φ, hwinv U]⟩
    let S : Subrepresentation (rationalWeylRep ℂ N l) :=
      { toSubmodule := LinearMap.range φ
        apply_mem_toSubmodule g _ := by
          rintro ⟨c, rfl⟩; exact ⟨detPowerRep ℂ N 0 g c, hφ_gl.isIntertwining g c⟩ }
    have hS_ne_bot : S ≠ ⊥ := fun hbot ↦ by
      have hwS : w ∈ S.toSubmodule := ⟨1, by simp [φ]⟩
      rw [show S.toSubmodule = ⊥ from congrArg Subrepresentation.toSubmodule hbot] at hwS
      exact hw0 hwS
    have hφ_surj : Function.Surjective φ := LinearMap.range_eq_top.mp <|
      congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top S).resolve_left hS_ne_bot)
    have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
      have : (c₁ - c₂) • w = 0 := by simpa [φ, sub_smul] using sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw0)
    let e₁ : (detPowerRep ℂ N 0).Equiv (rationalWeylRep ℂ N l) :=
      Representation.Equiv.mk (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
        fun g ↦ LinearMap.ext fun c ↦ hφ_gl.isIntertwining g c
    let l₀ : DominantWeight N := ⟨0, antitone_const⟩
    obtain ⟨e₀⟩ := (isRationalRep_rationalWeylRep N l₀).nonempty_equiv_of_forall_character_diagGL_eq
      (isRationalRep_detPowerRep 0) fun t ↦ by
        rw [char_rationalWeylRep_eq_one_of_zero rfl, Representation.character,
          detPowerRep_def, LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.singleton Unit ℂ)]
        simp [_root_.Matrix.trace]
    exact hl (congrArg Subtype.val ((nonempty_equiv_rationalWeylRep_iff ℂ).mp ⟨e₀.trans e₁⟩).symm)

private theorem integral_circleAngle_exp_I_mul_int (k : ℤ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
      ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) =
      if k = 0 then 1 else 0 := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpi.le,
    ← intervalIntegral.integral_of_le hpi.le, Complex.real_smul]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    push_cast at hpiC ⊢; field_simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using h1.cexp.div_const c
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show c * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by simp [c]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, h2pi, sub_self, mul_zero]

private theorem integral_unitaryTorusMeasure_prod_exp {N : ℕ} (m : Fin N → ℤ) :
    ∫ θ : Fin N → ℝ, (∏ j : Fin N, Complex.exp (Complex.I * (m j : ℂ) * (θ j : ℂ)))
      ∂(unitaryTorusMeasure N) = if m = 0 then 1 else 0 := by
  have : IsProbabilityMeasure
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    simpa only [zero_add] using isProbabilityMeasure_circleAngleIoc 0
  rw [unitaryTorusMeasure_def,
    MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin N ↦ ℝ)
      (fun j x ↦ Complex.exp (Complex.I * (m j : ℂ) * (x : ℂ)))]
  simp_rw [integral_circleAngle_exp_I_mul_int]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    obtain ⟨j, hj⟩ : ∃ j : Fin N, m j ≠ 0 := by by_contra h; push Not at h; exact hm (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem perm_eq_one_of_strictMono {N : ℕ} {π : Equiv.Perm (Fin N)}
    (hmono : StrictMono π) : π = 1 := by
  cases N with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    have hge : ∀ (σ : Equiv.Perm (Fin (n + 1))), StrictMono σ → ∀ i : Fin (n + 1), (i : ℕ) ≤ σ i :=
      fun σ hσ i ↦ by
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt : (σ k.castSucc : ℕ) < σ k.succ := hσ Fin.castSucc_lt_succ
          have hv : (k.castSucc : ℕ) = k := Fin.val_castSucc k
          simp only [Fin.val_succ]; omega
    have hmono_inv : StrictMono π.symm := fun i j hij ↦ by
      by_contra hle; push Not at hle
      have := hmono.monotone hle
      simp only [Equiv.apply_symm_apply] at this
      exact (not_le_of_gt hij) this
    ext i
    have h2 := hge π.symm hmono_inv (π i); simp only [Equiv.symm_apply_apply] at h2
    exact le_antisymm h2 (hge π hmono i)

private theorem strictAnti_comp_perm_eq_iff {N : ℕ} {f g : Fin N → ℤ}
    (hf : StrictAnti f) (hg : StrictAnti g) (σ τ : Equiv.Perm (Fin N)) :
    (∀ j : Fin N, f (σ j) = g (τ j)) ↔ f = g ∧ σ = τ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩ _; rfl⟩
  have hcomp : ∀ k : Fin N, f ((σ * τ⁻¹) k) = g k := fun k ↦ by
    simpa [Equiv.Perm.mul_apply] using h (τ⁻¹ k)
  have h1 : σ * τ⁻¹ = 1 := perm_eq_one_of_strictMono fun i j hij ↦ by
    have hgj : g j < g i := hg hij
    rw [← hcomp i, ← hcomp j] at hgj
    exact hf.lt_iff_gt.mp hgj
  exact ⟨funext fun k ↦ by simpa [h1] using hcomp k, mul_inv_eq_one.mp h1⟩

private theorem circleExp_toUnits_zpow (k : ℤ) (x : ℝ) :
    (((Circle.toUnits (Circle.exp x)) ^ k : ℂˣ) : ℂ) =
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  rw [Units.val_zpow_eq_zpow_val, Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp,
    ← Complex.exp_intCast_mul]; congr 1; ring

private theorem conj_exp_I_mul_int (k : ℤ) (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]; ring

private theorem integrable_unitaryTorusMeasure_prod_exp {N : ℕ} (m : Fin N → ℤ) :
    Integrable (fun θ : Fin N → ℝ ↦
      ∏ j : Fin N, Complex.exp (Complex.I * (m j : ℂ) * (θ j : ℂ))) (unitaryTorusMeasure N) :=
  Integrable.of_bound
    (by fun_prop : Continuous fun θ : Fin N → ℝ ↦
      ∏ j : Fin N, Complex.exp (Complex.I * (m j : ℂ) * (θ j : ℂ))).aestronglyMeasurable
    1 (Eventually.of_forall fun θ ↦ by
      rw [norm_prod, Finset.prod_eq_one fun j _ ↦ by
        rw [show Complex.I * (m j : ℂ) * (θ j : ℂ) =
          Complex.I * (((m j : ℝ) * θ j : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal]])

/-- **Torus integral of `χ_l · unitaryWeylWeight`**: for every dominant weight `l`,
$(N!)^{-1} \int_{(0, 2\pi]^N} \chi_l(\mathrm{diag}(e^{i\theta}))\,|\Delta(e^{i\theta})|^2\,
\frac{d\theta}{(2\pi)^N} = \delta_{l, 0}$. -/
theorem integral_unitaryTorusMeasure_unitaryWeylChar_mul_weight (N : ℕ) (l : DominantWeight N) :
    (N.factorial : ℂ)⁻¹ *
        ∫ θ, unitaryWeylChar N l (unitaryTorusDiag N θ) * (unitaryWeylWeight N θ : ℂ)
          ∂(unitaryTorusMeasure N) =
      if l.val = 0 then 1 else 0 := by
  have hpoint : ∀ θ : Fin N → ℝ,
      unitaryWeylChar N l (unitaryTorusDiag N θ) * (unitaryWeylWeight N θ : ℂ) =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ j : Fin N, Complex.exp
              (Complex.I * ((l.val (σ j) +
                  glRho N (σ j) - glRho N (τ j) : ℤ) : ℂ) * (θ j : ℂ)) := by
    intro θ
    rw [unitaryWeylChar_apply, toUnits_unitaryTorusDiag, ofReal_unitaryWeylWeight_eq_mul_conj,
      ← mul_assoc]
    have hchar : (rationalWeylRep ℂ N l).character
          (Matrix.GeneralLinearGroup.diagonal fun j ↦ Circle.toUnits (Circle.exp (θ j))) *
        glWeylDenom N (fun j ↦ Circle.toUnits (Circle.exp (θ j))) =
        glWeylNum N l.val (fun j ↦ Circle.toUnits (Circle.exp (θ j))) :=
      char_rationalWeylFDRep_diagGL_mul_glWeylDenom (K := ℂ) l _
    rw [hchar, glWeylNum_def, glWeylDenom_def, _root_.Matrix.det_apply, _root_.Matrix.det_apply,
      map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod,
      glAlternantMatrix_apply, Pi.add_apply, circleExp_toUnits_zpow, conj_exp_I_mul_int]
    calc (Equiv.Perm.sign σ : ℂ) * (∏ j : Fin N,
            Complex.exp (Complex.I * ((l.val (σ j) + glRho N (σ j) : ℤ) : ℂ) * (θ j : ℂ))) *
            ((Equiv.Perm.sign τ : ℂ) * ∏ j : Fin N,
              Complex.exp (Complex.I * ((-glRho N (τ j) : ℤ) : ℂ) * (θ j : ℂ)))
        = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ((∏ j : Fin N, Complex.exp (Complex.I * ((l.val (σ j) + glRho N (σ j) : ℤ) : ℂ) *
                (θ j : ℂ))) *
              ∏ j : Fin N, Complex.exp (Complex.I * ((-glRho N (τ j) : ℤ) : ℂ) * (θ j : ℂ))) := by
          ring
      _ = _ := by
          congr 1; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hpoint]
  have hint : ∀ σ τ : Equiv.Perm (Fin N),
      Integrable (fun θ : Fin N → ℝ ↦
        ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          ∏ j : Fin N, Complex.exp
            (Complex.I * ((l.val (σ j) + glRho N (σ j) - glRho N (τ j) : ℤ) : ℂ) * (θ j : ℂ)))
        (unitaryTorusMeasure N) := fun _ _ ↦ (integrable_unitaryTorusMeasure_prod_exp _).const_mul _
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint σ τ]
  have hstrict : StrictAnti (l.val + glRho N) := fun _ _ hij ↦
    add_lt_add_of_le_of_lt (l.antitone hij.le) (strictAnti_glRho N hij)
  have heval : ∀ σ : Equiv.Perm (Fin N),
      ∫ θ, (∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
          ∏ j : Fin N, Complex.exp
            (Complex.I * ((l.val (σ j) + glRho N (σ j) - glRho N (τ j) : ℤ) : ℂ) * (θ j : ℂ)))
        ∂(unitaryTorusMeasure N) = if l.val = 0 then 1 else 0 := fun σ ↦ by
    rw [integral_finsetSum _ fun τ _ ↦ hint σ τ]
    have hterm : ∀ τ : Equiv.Perm (Fin N),
        ∫ θ, ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ j : Fin N, Complex.exp
              (Complex.I * ((l.val (σ j) + glRho N (σ j) - glRho N (τ j) : ℤ) : ℂ) * (θ j : ℂ))
          ∂(unitaryTorusMeasure N) = if l.val = 0 ∧ σ = τ then 1 else 0 := fun τ ↦ by
      rw [integral_const_mul, integral_unitaryTorusMeasure_prod_exp]
      have hiff : (fun j : Fin N ↦ l.val (σ j) + glRho N (σ j) - glRho N (τ j)) = 0 ↔
          l.val = 0 ∧ σ = τ := by
        rw [funext_iff]; simp only [Pi.zero_apply, sub_eq_zero]
        change (∀ j : Fin N, (l.val + glRho N) (σ j) = glRho N (τ j)) ↔ _
        rw [strictAnti_comp_perm_eq_iff hstrict (strictAnti_glRho N) σ τ]
        exact and_congr_left' ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h i,
          fun h ↦ by simp [h]⟩
      by_cases hcond : l.val = 0 ∧ σ = τ
      · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond, mul_one, hcond.2]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
      · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond, mul_zero]
    simp_rw [hterm]; by_cases hl : l.val = 0 <;> simp [hl]
  simp_rw [heval]
  by_cases hl : l.val = 0
  · simp [hl, Fintype.card_perm,
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr (Nat.factorial_ne_zero N))]
  · simp [hl]

private theorem integral_complex_ofReal {α : Type} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) : ∫ x, (g x : ℂ) ∂μ = ((∫ x, g x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ) (f := g)

/-- **Normalization of the Weyl weight**: $\int_{(0, 2\pi]^N} |\Delta(e^{i\theta})|^2\,
\frac{d\theta}{(2\pi)^N} = N!$. -/
theorem integral_unitaryTorusMeasure_unitaryWeylWeight (N : ℕ) :
    ∫ θ, unitaryWeylWeight N θ ∂(unitaryTorusMeasure N) = (N.factorial : ℝ) := by
  let l₀ : DominantWeight N := ⟨0, antitone_const⟩
  have h := integral_unitaryTorusMeasure_unitaryWeylChar_mul_weight N l₀
  have h1 : ∀ θ : Fin N → ℝ, unitaryWeylChar N l₀ (unitaryTorusDiag N θ) = 1 :=
    fun θ ↦ unitaryWeylChar_eq_one_of_zero (l := l₀) rfl (unitaryTorusDiag N θ)
  simp only [h1, one_mul] at h
  rw [integral_complex_ofReal, ite_eq_left (rfl : l₀.val = 0)] at h
  have hfact : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hC : ((∫ θ, unitaryWeylWeight N θ ∂(unitaryTorusMeasure N) : ℝ) : ℂ) =
      (N.factorial : ℂ) := by
    simpa [mul_inv_cancel_left₀ hfact] using congrArg (fun z : ℂ ↦ (N.factorial : ℂ) * z) h
  exact_mod_cast hC

/-- `TauCeti.unitaryWeylWeight N` is integrable with respect to `TauCeti.unitaryTorusMeasure N`. -/
theorem integrable_unitaryWeylWeight (N : ℕ) :
    Integrable (unitaryWeylWeight N) (unitaryTorusMeasure N) :=
  Integrable.of_bound (continuous_unitaryWeylWeight N).aestronglyMeasurable
    (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, (4 : ℝ))
    (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (unitaryWeylWeight_nonneg N θ)]; exact unitaryWeylWeight_le N θ)

/-- The total mass of `TauCeti.unitaryWeylMeasure N` is `1`. -/
theorem unitaryWeylMeasure_univ (N : ℕ) : unitaryWeylMeasure N Set.univ = 1 := by
  rw [unitaryWeylMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_unitaryWeylWeight N).const_mul _)
      (Eventually.of_forall fun θ ↦ mul_nonneg (by positivity) (unitaryWeylWeight_nonneg N θ)),
    integral_const_mul, integral_unitaryTorusMeasure_unitaryWeylWeight,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), ENNReal.ofReal_one]

/-- `TauCeti.unitaryWeylMeasure N` is a probability measure on `Fin N → ℝ`. -/
instance isProbabilityMeasure_unitaryWeylMeasure (N : ℕ) :
    IsProbabilityMeasure (unitaryWeylMeasure N) :=
  ⟨unitaryWeylMeasure_univ N⟩

/-- Expansion of a Bochner integral against `TauCeti.unitaryWeylMeasure N` as a weighted integral
against `TauCeti.unitaryTorusMeasure N`. -/
theorem integral_unitaryWeylMeasure_eq_torus {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin N → ℝ) → E) :
    ∫ θ, f θ ∂(unitaryWeylMeasure N) =
      (N.factorial : ℝ)⁻¹ •
        ∫ θ, unitaryWeylWeight N θ • f θ ∂(unitaryTorusMeasure N) := by
  rw [unitaryWeylMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun θ ↦ ENNReal.ofReal ((N.factorial : ℝ)⁻¹ * unitaryWeylWeight N θ))
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (continuous_unitaryWeylWeight N).measurable))
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (unitaryWeylWeight_nonneg N _)), mul_smul]
  rw [integral_smul]

/-- Expansion of a Lebesgue integral against `TauCeti.unitaryWeylMeasure N` as a weighted integral
against `TauCeti.unitaryTorusMeasure N`. -/
theorem lintegral_unitaryWeylMeasure_eq_torus {N : ℕ} {g : (Fin N → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ θ, g θ ∂(unitaryWeylMeasure N) =
      ∫⁻ θ, ENNReal.ofReal ((N.factorial : ℝ)⁻¹ * unitaryWeylWeight N θ) * g θ
        ∂(unitaryTorusMeasure N) :=
  lintegral_withDensity_eq_lintegral_mul _
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (continuous_unitaryWeylWeight N).measurable)) hg

/-- Integral of `TauCeti.unitaryWeylChar N l` against `TauCeti.unitaryWeylMeasure N`. -/
theorem integral_unitaryWeylMeasure_unitaryWeylChar (N : ℕ) (l : DominantWeight N) :
    ∫ θ, unitaryWeylChar N l (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) =
      if l.val = 0 then 1 else 0 := by
  rw [integral_unitaryWeylMeasure_eq_torus]
  simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_comm] using
    integral_unitaryTorusMeasure_unitaryWeylChar_mul_weight N l

end CharacterIntegrals

/-! ### Uniform completeness of rational Weyl characters on `U(N)` -/

section CharacterCompleteness

/-- The `ℂ`-linear span of the rational Weyl characters `TauCeti.unitaryWeylChar N l` inside
`C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)`. -/
noncomputable def unitaryWeylCharSpan (N : ℕ) :
    Submodule ℂ C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) :=
  Submodule.span ℂ (Set.range fun l : DominantWeight N ↦ unitaryWeylChar N l)

theorem unitaryWeylCharSpan_def (N : ℕ) :
    unitaryWeylCharSpan N =
      Submodule.span ℂ (Set.range fun l : DominantWeight N ↦ unitaryWeylChar N l) := (rfl)

theorem unitaryWeylChar_mem_unitaryWeylCharSpan (N : ℕ) (l : DominantWeight N) :
    unitaryWeylChar N l ∈ unitaryWeylCharSpan N :=
  Submodule.subset_span ⟨l, rfl⟩

theorem unitaryWeylCharSpan_le_classFunctionSubmodule (N : ℕ) :
    unitaryWeylCharSpan N ≤ classFunctionSubmodule ℂ (Matrix.unitaryGroup (Fin N) ℂ) ℂ := by
  rw [unitaryWeylCharSpan_def, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  exact mem_classFunctionSubmodule_iff.mpr (isClassFunction_unitaryWeylChar N l)

private def IsRationalMatrixCoeff (N : ℕ) (f : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (ρ : Representation ℂ (GL (Fin N) ℂ) W),
    IsRationalRep ρ ∧ ∃ (φ : Module.Dual ℂ W) (w : W),
      ∀ U : Matrix.unitaryGroup (Fin N) ℂ, f U = φ (ρ (Unitary.toUnits U) w)

private theorem exists_unitaryModel_inner_eq {N : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    (φ : Module.Dual ℂ W) (w : W) :
    ∃ (π : ContRepresentation ℂ (Matrix.unitaryGroup (Fin N) ℂ)
          (EuclideanSpace ℂ (Fin (Module.finrank ℂ W))))
      (_ : Continuous π) (_ : ContRepresentation.IsUnitary π)
      (T : W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)))
      (u v : EuclideanSpace ℂ (Fin (Module.finrank ℂ W))),
      (∀ U x, π U (T x) = T (ρ (Unitary.toUnits U) x)) ∧
        ∀ U, φ (ρ (Unitary.toUnits U) w) = ⟪u, π U v⟫_ℂ := by
  have : Module.Finite ℂ W := hρ.finite
  let π₀ := rationalToUnitaryContRep hρ
  have hπ₀ := continuous_rationalToUnitaryContRep hρ
  obtain ⟨e, he⟩ := π₀.exists_isUnitary_congr hπ₀
  let E := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))
  let π := ContinuousLinearEquiv.congr e π₀
  let T : W ≃ₗ[ℂ] E := (rationalToEuclideanEquiv hρ).trans (e : E ≃L[ℂ] E).toLinearEquiv
  have hT : ∀ U x, π U (T x) = T (ρ (Unitary.toUnits U) x) := fun U x ↦ by
    rw [ContinuousLinearEquiv.congr_apply]
    simp only [T, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg e (rationalToUnitaryContRep_apply hρ U x)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let φE : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (φ.comp T.symm.toLinearMap)
  let u : E := (InnerProductSpace.toDual ℂ E).symm φE
  have hu : ∀ y : E, φ (T.symm y) = ⟪u, y⟫_ℂ := fun y ↦ by
    have h := DFunLike.congr_fun ((InnerProductSpace.toDual ℂ E).apply_symm_apply φE) y
    simp only [InnerProductSpace.toDual_apply_apply] at h
    exact h.symm
  refine ⟨π, ContinuousLinearEquiv.continuous_congr e hπ₀, he, T, u, T w, hT, fun U ↦ ?_⟩
  rw [← T.symm_apply_apply (ρ (Unitary.toUnits U) w), hu, ← hT U w]

private theorem isRationalMatrixCoeff_of_const (N : ℕ) (c : ℂ) :
    IsRationalMatrixCoeff N (algebraMap ℂ C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) c) :=
  ⟨ℂ, inferInstance, inferInstance, detPowerRep ℂ N 0, isRationalRep_detPowerRep 0,
    c • LinearMap.id, 1, fun _ ↦ by simp⟩

private theorem isRationalMatrixCoeff_add {N : ℕ} {f₁ f₂ : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)}
    (hf₁ : IsRationalMatrixCoeff N f₁) (hf₂ : IsRationalMatrixCoeff N f₂) :
    IsRationalMatrixCoeff N (f₁ + f₂) := by
  obtain ⟨W₁, _, _, ρ₁, hρ₁, φ₁, w₁, hf₁⟩ := hf₁
  obtain ⟨W₂, _, _, ρ₂, hρ₂, φ₂, w₂, hf₂⟩ := hf₂
  exact ⟨W₁ × W₂, inferInstance, inferInstance, ρ₁.prod ρ₂, hρ₁.prod hρ₂,
    φ₁.comp (LinearMap.fst ℂ W₁ W₂) + φ₂.comp (LinearMap.snd ℂ W₁ W₂), (w₁, w₂),
    fun U ↦ by simp [hf₁ U, hf₂ U]⟩

private theorem isRationalMatrixCoeff_mul {N : ℕ} {f₁ f₂ : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)}
    (hf₁ : IsRationalMatrixCoeff N f₁) (hf₂ : IsRationalMatrixCoeff N f₂) :
    IsRationalMatrixCoeff N (f₁ * f₂) := by
  obtain ⟨W₁, _, _, ρ₁, hρ₁, φ₁, w₁, hf₁⟩ := hf₁
  obtain ⟨W₂, _, _, ρ₂, hρ₂, φ₂, w₂, hf₂⟩ := hf₂
  let B : W₁ →ₗ[ℂ] W₂ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun x y ↦ φ₁ x * φ₂ y)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring)
  exact ⟨W₁ ⊗[ℂ] W₂, inferInstance, inferInstance, ρ₁.tprod ρ₂, hρ₁.tprod hρ₂,
    TensorProduct.lift B, w₁ ⊗ₜ[ℂ] w₂, fun U ↦ by simp [hf₁ U, hf₂ U, B]⟩

private theorem isRationalMatrixCoeff_star {N : ℕ} {f : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)}
    (hf : IsRationalMatrixCoeff N f) : IsRationalMatrixCoeff N (star f) := by
  obtain ⟨W, _, _, ρ, hρ, φ, w, hf⟩ := hf
  obtain ⟨π, -, he, T, u, v, hT, hinner⟩ := exists_unitaryModel_inner_eq hρ φ w
  let x₀ : W := T.symm u
  let ψ : Module.Dual ℂ W := (innerSL ℂ v).toLinearMap.comp T.toLinearMap
  refine ⟨Module.Dual ℂ W, inferInstance, inferInstance, ρ.dual, hρ.dual,
    Module.Dual.eval ℂ W x₀, ψ, fun U ↦ ?_⟩
  calc (star f) U = (starRingEnd ℂ) (f U) := rfl
    _ = ⟪π U v, u⟫_ℂ := by rw [hf U, hinner U, inner_conj_symm]
    _ = ⟪v, π U⁻¹ u⟫_ℂ := by
        have h1 := he.inner_map_map U⁻¹ (π U v) u
        have h2 : π U⁻¹ (π U v) = v := by
          change (π.toMonoidHom U⁻¹ * π.toMonoidHom U) v = v
          rw [← map_mul, inv_mul_cancel, map_one]; rfl
        rw [← h1, h2]
    _ = ψ (ρ (Unitary.toUnits U)⁻¹ x₀) := by
        rw [← show T x₀ = u from T.apply_symm_apply u, hT U⁻¹ x₀, map_inv]; rfl
    _ = Module.Dual.eval ℂ W x₀ (ρ.dual (Unitary.toUnits U) ψ) := rfl

private noncomputable def rationalMatrixCoeffStarSubalgebra (N : ℕ) :
    StarSubalgebra ℂ C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) where
  carrier := {f | IsRationalMatrixCoeff N f}
  mul_mem' := isRationalMatrixCoeff_mul
  one_mem' := isRationalMatrixCoeff_of_const N 1
  add_mem' := isRationalMatrixCoeff_add
  zero_mem' := isRationalMatrixCoeff_of_const N 0
  algebraMap_mem' := isRationalMatrixCoeff_of_const N
  star_mem' := isRationalMatrixCoeff_star

private theorem rationalMatrixCoeffStarSubalgebra_separatesPoints (N : ℕ) :
    (rationalMatrixCoeffStarSubalgebra N).SeparatesPoints := by
  intro U₁ U₂ hne
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin N,
      (U₁ : _root_.Matrix (Fin N) (Fin N) ℂ) i j ≠ (U₂ : _root_.Matrix (Fin N) (Fin N) ℂ) i j := by
    by_contra hall; push Not at hall; exact hne (Subtype.ext (_root_.Matrix.ext hall))
  let f : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) :=
    ⟨fun U ↦ (U : _root_.Matrix (Fin N) (Fin N) ℂ) i j,
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)⟩
  refine ⟨f, ⟨f, ⟨Fin N → ℂ, inferInstance, inferInstance, stdRep ℂ N,
    (isPolynomialRep_stdRep N).isRationalRep, LinearMap.proj i, Pi.single j 1, fun U ↦ by
      simp [f, stdRep_apply, _root_.Matrix.mulVec_single]⟩, rfl⟩, hij⟩

private theorem isRationalRep_subrepresentation {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin N) ℂ) W} (hρ : IsRationalRep ρ)
    (S : Subrepresentation ρ) : IsRationalRep S.toRepresentation := by
  have : Module.Finite ℂ W := hρ.finite
  have : Module.Finite ℂ S.toSubmodule := inferInstance
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun φ v ↦ ?_
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S.toSubmodule
  let Φ : Module.Dual ℂ W := φ.comp (Submodule.projectionOnto S.toSubmodule T hT)
  have heq : (fun g : GL (Fin N) ℂ ↦ φ (S.toRepresentation g v)) =
      fun g : GL (Fin N) ℂ ↦ Φ (ρ g v.val) := funext fun g ↦ by
    change φ (S.toRepresentation g v) = φ (Submodule.projectionOnto S.toSubmodule T hT (ρ g v.val))
    exact congrArg φ
      (Submodule.projectionOnto_apply_left hT ⟨ρ g v.val, S.apply_mem_toSubmodule g
          v.property⟩).symm
  rw [heq]; exact hρ.dual_apply_mem_rationalFunctions Φ v.val

private theorem conjAverage_star {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (f : C(G, ℂ)) :
    conjAverage G (𝕜 := ℂ) (star f) = star (conjAverage G (𝕜 := ℂ) f) := by
  ext g
  rw [conjAverage_apply_apply, ContinuousMap.star_apply, conjAverage_apply_apply,
    Complex.star_def, ← integral_conj]; rfl

private theorem conjAverage_mem_unitaryWeylCharSpan_of_isRationalMatrixCoeff {N : ℕ}
    {f : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ)} (hf : IsRationalMatrixCoeff N f) :
    conjAverage (Matrix.unitaryGroup (Fin N) ℂ) (𝕜 := ℂ) f ∈ unitaryWeylCharSpan N := by
  obtain ⟨W, _, _, ρ, hρ, φ, w, hf⟩ := hf
  have : Module.Finite ℂ W := hρ.finite
  obtain ⟨π, hπ, he, T, u, v, hT, hinner⟩ := exists_unitaryModel_inner_eq hρ φ w
  let E := EuclideanSpace ℂ (Fin (Module.finrank ℂ W))
  have hstarf : star f = ContRepresentation.matrixCoeff π hπ v u := by
    ext U; rw [ContinuousMap.star_apply, ContRepresentation.matrixCoeff_apply, Complex.star_def,
      hf U, hinner U, inner_conj_symm]
  obtain ⟨m, S, hirr, horth, hinternal, -⟩ := he.exists_orthogonal_irreducible_decomposition
  let decomp := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun k ↦ (S k).toSubmodule) hinternal
  have hdecomp_sum : ∀ z : E, z = ∑ k : Fin m, (decomp.symm z k : E) := fun z ↦ by
    calc z = decomp (decomp.symm z) := (decomp.apply_symm_apply z).symm
      _ = decomp (∑ k : Fin m, DirectSum.of _ k (decomp.symm z k)) := by rw [DirectSum.sum_univ_of]
      _ = ∑ k : Fin m, (decomp.symm z k : E) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ DirectSum.coeLinearMap_of _ k _
  let πk : ∀ k : Fin m, ContRepresentation ℂ (Matrix.unitaryGroup (Fin N) ℂ) (S k).toSubmodule :=
    fun k ↦ .ofMonoidHom
      { toFun U := LinearMap.toContinuousLinearMap ((S k).toRepresentation U)
        map_one' := by ext x; simp
        map_mul' U V := by ext x; simp [map_mul] }
  have hπk_cont : ∀ k : Fin m, Continuous (πk k) := fun k ↦
    continuous_clm_apply.mpr fun x ↦ continuous_induced_rng.mpr
      ((ContinuousLinearMap.apply ℂ E x.val).continuous.comp hπ)
  have hπk_unitary : ∀ k : Fin m, ContRepresentation.IsUnitary (πk k) := fun k ↦
    (ContRepresentation.isUnitary_iff_norm_map _).mpr fun U ↦
      (LinearMap.norm_map_iff_inner_map_map _).mpr fun x y ↦ he.inner_map_map U x.val y.val
  have hmc_sum : star f =
      ∑ k : Fin m, ContRepresentation.matrixCoeff (πk k) (hπk_cont k)
        (decomp.symm v k) (decomp.symm u k) := by
    ext U; rw [hstarf, ContRepresentation.matrixCoeff_apply, sum_apply]
    conv_lhs => rw [hdecomp_sum v, hdecomp_sum u, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [ContRepresentation.matrixCoeff_apply]; rfl
    · intro j _ hjk
      exact horth hjk.symm ⟨π U (decomp.symm v k : E),
        (S k).apply_mem_toSubmodule U (decomp.symm v k).property⟩ (decomp.symm u j)
    · simp
  have hchar_mem : ∀ k : Fin m,
      ContRepresentation.character (πk k) (hπk_cont k) ∈ unitaryWeylCharSpan N := fun k ↦ by
    let S'u : Subrepresentation
        (ρ.comp (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ)) :=
      { toSubmodule := (S k).toSubmodule.comap T.toLinearMap
        apply_mem_toSubmodule U x hx := by
          simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply] at hx ⊢
          rw [← hT U x]; exact (S k).apply_mem_toSubmodule U hx }
    let S' : Subrepresentation ρ := hρ.subrepresentationOrderIso S'u
    have hS'_sub : S'.toSubmodule = (S k).toSubmodule.comap T.toLinearMap :=
      hρ.subrepresentationOrderIso_apply_toSubmodule S'u
    have hS'_rat : IsRationalRep S'.toRepresentation := isRationalRep_subrepresentation hρ S'
    let hTeq : Representation.Equiv
        (S'.toRepresentation.comp
          (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ))
        (πk k).toRepresentation :=
      Representation.Equiv.mk
        { toFun x := ⟨T x.val, by simpa [hS'_sub] using x.property⟩
          invFun y := ⟨T.symm y.val, by rw [hS'_sub]; simp [y.property]⟩
          left_inv x := Subtype.ext (T.symm_apply_apply x.val)
          right_inv y := Subtype.ext (T.apply_symm_apply y.val)
          map_add' _ _ := Subtype.ext (map_add T _ _)
          map_smul' _ _ := Subtype.ext (map_smul T _ _) }
        fun U ↦ LinearMap.ext fun x ↦ Subtype.ext (hT U x.val).symm
    have hS'_irr : S'.toRepresentation.IsIrreducible :=
      hS'_rat.isIrreducible_comp_toUnits_iff.mp <|
        Representation.isIrreducible_of_linearEquiv hTeq.toLinearEquiv.symm
          (fun U y ↦ LinearMap.congr_fun (hTeq.symm.isIntertwining' U) y) (hirr k)
    obtain ⟨l, ⟨el⟩⟩ := hS'_rat.exists_nonempty_equiv_rationalWeylRep
    have hchar_eq : ContRepresentation.character (πk k) (hπk_cont k) = unitaryWeylChar N l := by
      ext U; rw [ContRepresentation.coe_character, unitaryWeylChar_apply]
      exact (congrFun (Representation.char_iso hTeq) U).symm.trans
        (congrFun (Representation.char_iso el) (Unitary.toUnits U))
    rw [hchar_eq]; exact unitaryWeylChar_mem_unitaryWeylCharSpan N l
  have havg_star : conjAverage (Matrix.unitaryGroup (Fin N) ℂ) (𝕜 := ℂ) (star f) =
      ∑ k : Fin m, ((Module.finrank ℂ (S k).toSubmodule : ℂ)⁻¹ *
          ⟪decomp.symm v k, decomp.symm u k⟫_ℂ) •
        star (ContRepresentation.character (πk k) (hπk_cont k)) := by
    rw [hmc_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ ContRepresentation.conjAverage_matrixCoeff
      (πk k) (hπk_cont k) (hπk_unitary k) (hirr k) (decomp.symm v k) (decomp.symm u k)
  have havg : conjAverage (Matrix.unitaryGroup (Fin N) ℂ) (𝕜 := ℂ) f =
      ∑ k : Fin m, star ((Module.finrank ℂ (S k).toSubmodule : ℂ)⁻¹ *
          ⟪decomp.symm v k, decomp.symm u k⟫_ℂ) •
        ContRepresentation.character (πk k) (hπk_cont k) := by
    have h := congrArg Star.star havg_star
    rw [conjAverage_star, star_star, star_sum] at h
    simpa [star_smul] using h
  rw [havg]; exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hchar_mem k)

/-- **Uniform completeness of rational Weyl characters on `U(N)`**: the uniform closure of
`span {χ_l}` inside `C(U(N), ℂ)` equals the space of all continuous class functions on `U(N)`. -/
theorem topologicalClosure_span_unitaryWeylChar_eq_classFunctionSubmodule (N : ℕ) :
    (unitaryWeylCharSpan N).topologicalClosure =
      classFunctionSubmodule ℂ (Matrix.unitaryGroup (Fin N) ℂ) ℂ := by
  refine SetLike.ext' (Set.Subset.antisymm ?_ fun F hF ↦ ?_)
  · rw [Submodule.topologicalClosure_coe]
    exact (isClosed_classFunctionSubmodule ℂ (Matrix.unitaryGroup (Fin N) ℂ) ℂ).closure_subset_iff
      |>.mpr (unitaryWeylCharSpan_le_classFunctionSubmodule N)
  · have hdense : (rationalMatrixCoeffStarSubalgebra N).topologicalClosure = ⊤ :=
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
        (rationalMatrixCoeffStarSubalgebra N)
        (rationalMatrixCoeffStarSubalgebra_separatesPoints N)
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    have hF_mem : F ∈ (rationalMatrixCoeffStarSubalgebra N).topologicalClosure :=
      hdense ▸ StarSubalgebra.mem_top
    rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hF_mem
    obtain ⟨f, hf, hdist⟩ := hF_mem ε hε
    refine ⟨conjAverage (Matrix.unitaryGroup (Fin N) ℂ) (𝕜 := ℂ) f,
      conjAverage_mem_unitaryWeylCharSpan_of_isRationalMatrixCoeff hf, ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    rw [← (mem_classFunctionSubmodule_iff.mp hF).conjAverage_eq (𝕜 := ℂ), ← map_sub]
    exact (norm_conjAverage_apply_le (Matrix.unitaryGroup (Fin N) ℂ) (F - f)).trans_lt hdist

end CharacterCompleteness

/-! ### Continuous Weyl integration formula for `U(N)` -/

section ContinuousWeylIntegration

private noncomputable def unitaryWeylFunctional (N : ℕ) :
    C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ θ, f (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N)
      map_add' := fun f g ↦ by
        have hint : ∀ h : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ),
            Integrable (fun θ ↦ h (unitaryTorusDiag N θ)) (unitaryWeylMeasure N) := fun h ↦
          Integrable.of_bound
            (h.continuous.comp (continuous_unitaryTorusDiag N)).aestronglyMeasurable
            ‖h‖ (Eventually.of_forall fun θ ↦ h.norm_coe_le_norm _)
        simpa using integral_add (hint f) (hint g)
      map_smul' := fun _ _ ↦ by simp [integral_const_mul] }
    1 fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖∫ θ, f (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N)‖
          ≤ ∫ θ, ‖f (unitaryTorusDiag N θ)‖ ∂(unitaryWeylMeasure N) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _θ, ‖f‖ ∂(unitaryWeylMeasure N) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun θ ↦ f.norm_coe_le_norm _)
        _ = ‖f‖ := by simp

/-- **Weyl integration formula for `U(N)` (Weyl measure form, `ℂ`-valued).** For every continuous
complex-valued class function `f` on `Matrix.unitaryGroup (Fin N) ℂ`,
$\int_{U(N)} f(U)\,dU = \int_{\mathbb{R}^N} f(\mathrm{diag}(e^{i\theta}))\,d\mu_{\mathrm{Weyl}}$. -/
theorem integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous {N : ℕ}
    {f : Matrix.unitaryGroup (Fin N) ℂ → ℂ} (hf : Continuous f) (hconj : IsClassFunction f) :
    ∫ U, f U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      ∫ θ, f (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := by
  let F : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) := ⟨f, hf⟩
  let D : C(Matrix.unitaryGroup (Fin N) ℂ, ℂ) →L[ℂ] ℂ :=
    haarAverage (Matrix.unitaryGroup (Fin N) ℂ) - unitaryWeylFunctional N
  have hspan : unitaryWeylCharSpan N ≤ LinearMap.ker (D : _ →ₗ[ℂ] ℂ) := by
    rw [unitaryWeylCharSpan_def, Submodule.span_le]
    rintro _ ⟨l, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
    change haarAverage (Matrix.unitaryGroup (Fin N) ℂ) (unitaryWeylChar N l) -
      unitaryWeylFunctional N (unitaryWeylChar N l) = 0
    rw [haarAverage_apply, integral_haarProb_unitaryWeylChar]
    exact sub_eq_zero.mpr (integral_unitaryWeylMeasure_unitaryWeylChar N l).symm
  have hF : F ∈ (unitaryWeylCharSpan N).topologicalClosure := by
    rw [topologicalClosure_span_unitaryWeylChar_eq_classFunctionSubmodule]
    exact mem_classFunctionSubmodule_iff.mpr hconj
  have hD := LinearMap.mem_ker.mp
    (Submodule.topologicalClosure_minimal _ hspan D.isClosed_ker hF)
  change haarAverage (Matrix.unitaryGroup (Fin N) ℂ) F - unitaryWeylFunctional N F = 0 at hD
  rw [haarAverage_apply, sub_eq_zero] at hD; exact hD

/-- **Weyl integration formula for `U(N)` (explicit torus density form, `ℂ`-valued).** For every
continuous complex-valued class function `f` on `Matrix.unitaryGroup (Fin N) ℂ`,
$\int_{U(N)} f(U)\,dU = \frac{1}{N!} \int_{(0, 2\pi]^N} f(\mathrm{diag}(e^{i\theta}))\,
|\Delta(e^{i\theta})|^2\,\frac{d\theta}{(2\pi)^N}$. -/
theorem integral_haarProb_unitaryGroup_eq_torus_of_continuous {N : ℕ}
    {f : Matrix.unitaryGroup (Fin N) ℂ → ℂ} (hf : Continuous f) (hconj : IsClassFunction f) :
    ∫ U, f U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (N.factorial : ℂ)⁻¹ *
        ∫ θ, f (unitaryTorusDiag N θ) * (unitaryWeylWeight N θ : ℂ)
          ∂(unitaryTorusMeasure N) := by
  rw [integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous hf hconj,
    integral_unitaryWeylMeasure_eq_torus]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_comm]

/-- **Weyl integration formula for `U(N)` (Weyl measure form, `ℝ`-valued).** For every continuous
real-valued class function `f` on `Matrix.unitaryGroup (Fin N) ℂ`,
$\int_{U(N)} f(U)\,dU = \int_{\mathbb{R}^N} f(\mathrm{diag}(e^{i\theta}))\,d\mu_{\mathrm{Weyl}}$. -/
theorem integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous_real {N : ℕ}
    {f : Matrix.unitaryGroup (Fin N) ℂ → ℝ} (hf : Continuous f) (hconj : IsClassFunction f) :
    ∫ U, f U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      ∫ θ, f (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := by
  have hC := integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous
    (Complex.continuous_ofReal.comp hf) (hconj.comp Complex.ofReal)
  simp only [Function.comp_apply] at hC
  rw [integral_complex_ofReal, integral_complex_ofReal] at hC
  exact Complex.ofReal_injective hC

/-- **Weyl integration formula for `U(N)` (explicit torus density form, `ℝ`-valued).** For every
continuous real-valued class function `f` on `Matrix.unitaryGroup (Fin N) ℂ`,
$\int_{U(N)} f(U)\,dU = \frac{1}{N!} \int_{(0, 2\pi]^N} f(\mathrm{diag}(e^{i\theta}))\,
|\Delta(e^{i\theta})|^2\,\frac{d\theta}{(2\pi)^N}$. -/
theorem integral_haarProb_unitaryGroup_eq_torus_of_continuous_real {N : ℕ}
    {f : Matrix.unitaryGroup (Fin N) ℂ → ℝ} (hf : Continuous f) (hconj : IsClassFunction f) :
    ∫ U, f U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (N.factorial : ℝ)⁻¹ *
        ∫ θ, f (unitaryTorusDiag N θ) * unitaryWeylWeight N θ ∂(unitaryTorusMeasure N) := by
  rw [integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous_real hf hconj,
    integral_unitaryWeylMeasure_eq_torus]
  simp only [smul_eq_mul, mul_comm]

end ContinuousWeylIntegration

/-! ### Nonnegative monotone and dominated convergence extensions -/

section Extensions

/-- **Extended-real Weyl integration formula for continuous `ℝ≥0∞`-valued class functions** (even
allowing the value `⊤`), proved by truncation `min g k` and monotone convergence. -/
theorem lintegral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous {N : ℕ}
    {g : Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞} (hg : Continuous g) (hconj : IsClassFunction g) :
    ∫⁻ U, g U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      ∫⁻ θ, g (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := by
  let g_trunc : ℕ → Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞ := fun k U ↦ min (g U) (k : ℝ≥0∞)
  have hsup : ∀ U, g U = ⨆ k : ℕ, g_trunc k U := fun U ↦ le_antisymm (by
    by_cases htop : g U = ⊤
    · rw [htop, top_le_iff, eq_top_iff]
      refine le_of_forall_lt fun b hb ↦ ?_
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hb.ne
      exact hk.trans_le (le_iSup_of_le k (by simp [g_trunc, htop]))
    · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt htop
      exact le_iSup_of_le k (by simp [g_trunc, hk.le])) (iSup_le fun _ ↦ min_le_left _ _)
  have hmono : Monotone g_trunc := fun _ _ hmn U ↦ min_le_min_left (g U) (Nat.cast_le.mpr hmn)
  have hmeas_g : ∀ k : ℕ, Measurable (g_trunc k) := fun k ↦ (hg.min continuous_const).measurable
  have htrunc_eq : ∀ k : ℕ,
      ∫⁻ U, g_trunc k U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
        ∫⁻ θ, g_trunc k (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := fun k ↦ by
    let fk : Matrix.unitaryGroup (Fin N) ℂ → ℝ := fun U ↦ (g_trunc k U).toReal
    have hfk_ne_top : ∀ U, g_trunc k U ≠ ⊤ := fun U ↦
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _)
    have hfk_cont : Continuous fk :=
      ENNReal.continuousOn_toReal.comp_continuous (hg.min continuous_const) hfk_ne_top
    have hfk_conj : IsClassFunction fk :=
      (hconj.comp (fun x : ℝ≥0∞ ↦ min x (k : ℝ≥0∞))).comp ENNReal.toReal
    have hint1 : Integrable fk (haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
      hfk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun θ ↦ fk (unitaryTorusDiag N θ)) (unitaryWeylMeasure N) :=
      Integrable.of_bound (hfk_cont.comp (continuous_unitaryTorusDiag N)).aestronglyMeasurable
        (k : ℝ) (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg k)
            ((min_le_right _ _).trans (by simp)))
    simp_rw [show ∀ U, g_trunc k U = ENNReal.ofReal (fk U) from fun U ↦
      (ENNReal.ofReal_toReal (hfk_ne_top U)).symm]
    rw [← ofReal_integral_eq_lintegral_ofReal hint1
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal hint2
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
      integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous_real hfk_cont hfk_conj]
  calc ∫⁻ U, g U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ)
      = ∫⁻ U, ⨆ k : ℕ, g_trunc k U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) := by simp_rw [hsup]
    _ = ⨆ k : ℕ, ∫⁻ U, g_trunc k U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) :=
        lintegral_iSup hmeas_g hmono
    _ = ⨆ k : ℕ, ∫⁻ θ, g_trunc k (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := by
        simp_rw [htrunc_eq]
    _ = ∫⁻ θ, ⨆ k : ℕ, g_trunc k (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) :=
        (lintegral_iSup (fun k ↦ (hmeas_g k).comp (continuous_unitaryTorusDiag N).measurable)
          (fun _ _ hmn θ ↦ hmono hmn (unitaryTorusDiag N θ))).symm
    _ = ∫⁻ θ, g (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := by simp_rw [← hsup]

/-- **Monotone convergence extension of Weyl integration on `U(N)`**: if `g_n` is a monotone
sequence of continuous `ℝ≥0∞`-valued class functions increasing pointwise to `g`, then
$\int_{U(N)} g(U)\,dU = \int_{\mathbb{R}^N} g(\mathrm{diag}(e^{i\theta}))\,d\mu_{\mathrm{Weyl}}$. -/
theorem lintegral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_monotone {N : ℕ}
    {g_n : ℕ → Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞}
    {g : Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞}
    (hg_cont : ∀ n, Continuous (g_n n)) (hg_conj : ∀ n, IsClassFunction (g_n n))
    (hg_mono : Monotone g_n) (hg_sup : ∀ U, g U = ⨆ n, g_n n U) :
    ∫⁻ U, g U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      ∫⁻ θ, g (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := by
  calc ∫⁻ U, g U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ)
      = ∫⁻ U, ⨆ n, g_n n U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) := by simp_rw [hg_sup]
    _ = ⨆ n, ∫⁻ U, g_n n U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) :=
        lintegral_iSup (fun n ↦ (hg_cont n).measurable) hg_mono
    _ = ⨆ n, ∫⁻ θ, g_n n (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) :=
        iSup_congr fun n ↦
          lintegral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous
            (hg_cont n) (hg_conj n)
    _ = ∫⁻ θ, ⨆ n, g_n n (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) :=
        (lintegral_iSup (fun n ↦ ((hg_cont n).comp (continuous_unitaryTorusDiag N)).measurable)
          (fun _ _ hmn θ ↦ hg_mono hmn (unitaryTorusDiag N θ))).symm
    _ = ∫⁻ θ, g (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := by simp_rw [← hg_sup]

/-- **Dominated convergence extension of Weyl integration for singular class functions on `U(N)`**:
given continuous class functions `f_n : ℕ → U(N) → ℂ` dominated by the monotone supremum `g` of
continuous `ℝ≥0∞`-valued class functions `g_n` whose Weyl integral is finite, with `f_n U → f U`
wherever `g U ≠ ⊤`, the limit `f` is integrable on `U(N)` and on the torus against
`unitaryWeylMeasure N`, and the Weyl integration formula holds for `f`. -/
theorem integrable_haarProb_unitaryGroup_and_integral_eq_of_tendsto {N : ℕ}
    {f_n : ℕ → Matrix.unitaryGroup (Fin N) ℂ → ℂ} {f : Matrix.unitaryGroup (Fin N) ℂ → ℂ}
    {g_n : ℕ → Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞} {g : Matrix.unitaryGroup (Fin N) ℂ → ℝ≥0∞}
    (hf_cont : ∀ n, Continuous (f_n n)) (hf_conj : ∀ n, IsClassFunction (f_n n))
    (hg_cont : ∀ n, Continuous (g_n n)) (hg_conj : ∀ n, IsClassFunction (g_n n))
    (hg_mono : Monotone g_n) (hg_sup : ∀ U, g U = ⨆ n, g_n n U)
    (hg_fin : ∫⁻ θ, g (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) < ⊤)
    (hbound : ∀ n U, ‖f_n n U‖ₑ ≤ g U)
    (htendsto : ∀ U, g U ≠ ⊤ → Tendsto (fun n ↦ f_n n U) atTop (nhds (f U))) :
    Integrable f (haarProb (Matrix.unitaryGroup (Fin N) ℂ)) ∧
      Integrable (fun θ ↦ f (unitaryTorusDiag N θ)) (unitaryWeylMeasure N) ∧
      ∫ U, f U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
        ∫ θ, f (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := by
  have hmeas_g : Measurable g := by
    rw [show g = fun U ↦ ⨆ n, g_n n U from funext hg_sup]
    exact Measurable.iSup fun n ↦ (hg_cont n).measurable
  have hg_haar_fin : ∫⁻ U, g U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) < ⊤ :=
    (lintegral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_monotone
      hg_cont hg_conj hg_mono hg_sup).symm ▸ hg_fin
  have hae_haar : ∀ᵐ U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ), g U ≠ ⊤ :=
    (ae_lt_top hmeas_g hg_haar_fin.ne).mono fun _ h ↦ h.ne
  have hae_weyl : ∀ᵐ θ ∂(unitaryWeylMeasure N), g (unitaryTorusDiag N θ) ≠ ⊤ :=
    (ae_lt_top (hmeas_g.comp (continuous_unitaryTorusDiag N).measurable) hg_fin.ne).mono
      fun _ h ↦ h.ne
  have hae_haar_tend := hae_haar.mono fun U hU ↦ htendsto U hU
  have hae_weyl_tend := hae_weyl.mono fun θ hθ ↦ htendsto (unitaryTorusDiag N θ) hθ
  have hbound_lim : ∀ U, g U ≠ ⊤ → ‖f U‖ₑ ≤ g U := fun U hU ↦
    le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp (htendsto U hU))
      (Eventually.of_forall fun n ↦ hbound n U)
  have hf_int_haar : Integrable f (haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf_cont n).aestronglyMeasurable)
        hae_haar_tend,
      (lintegral_mono_ae (hae_haar.mono hbound_lim)).trans_lt hg_haar_fin⟩
  have hf_int_weyl : Integrable (fun θ ↦ f (unitaryTorusDiag N θ)) (unitaryWeylMeasure N) :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ ((hf_cont n).comp (continuous_unitaryTorusDiag N)).aestronglyMeasurable)
        hae_weyl_tend,
      (lintegral_mono_ae (hae_weyl.mono fun θ hθ ↦
        hbound_lim (unitaryTorusDiag N θ) hθ)).trans_lt hg_fin⟩
  have hbound_toReal : ∀ n U, g U ≠ ⊤ → ‖f_n n U‖ ≤ (g U).toReal := fun n U hU ↦ by
    rw [← ENNReal.ofReal_le_iff_le_toReal hU, ofReal_norm]; exact hbound n U
  have htoReal_int : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ≥0∞},
      Measurable h → ∫⁻ x, h x ∂μ < ⊤ → Integrable (fun x ↦ (h x).toReal) μ :=
    fun hm hfin ↦ ⟨hm.ennreal_toReal.aestronglyMeasurable,
      (lintegral_mono fun _ ↦ by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le).trans_lt
        hfin⟩
  have htend_haar := tendsto_integral_of_dominated_convergence (fun U ↦ (g U).toReal)
    (fun n ↦ (hf_cont n).aestronglyMeasurable) (htoReal_int hmeas_g hg_haar_fin)
    (fun n ↦ hae_haar.mono fun U hU ↦ hbound_toReal n U hU) hae_haar_tend
  have htend_weyl := tendsto_integral_of_dominated_convergence
    (fun θ ↦ (g (unitaryTorusDiag N θ)).toReal)
    (fun n ↦ ((hf_cont n).comp (continuous_unitaryTorusDiag N)).aestronglyMeasurable)
    (htoReal_int (hmeas_g.comp (continuous_unitaryTorusDiag N).measurable) hg_fin)
    (fun n ↦ hae_weyl.mono fun θ hθ ↦ hbound_toReal n (unitaryTorusDiag N θ) hθ) hae_weyl_tend
  have heq_n : (fun n ↦ ∫ U, f_n n U ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      fun n ↦ ∫ θ, f_n n (unitaryTorusDiag N θ) ∂(unitaryWeylMeasure N) := funext fun n ↦
    integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous (hf_cont n) (hf_conj n)
  exact ⟨hf_int_haar, hf_int_weyl, tendsto_nhds_unique htend_haar (heq_n ▸ htend_weyl)⟩

end Extensions

/-! ### Concrete witnesses for `N = 1` and `N = 2` -/

section Witnesses

/-- For `N = 1`, the Weyl weight `TauCeti.unitaryWeylWeight 1 θ` is identically `1`. -/
@[simp]
theorem unitaryWeylWeight_one (θ : Fin 1 → ℝ) : unitaryWeylWeight 1 θ = 1 := by
  rw [unitaryWeylWeight_eq_prod_Ioi, Fin.prod_univ_one,
    show Finset.Ioi (0 : Fin 1) = ∅ by ext j; fin_cases j; simp, Finset.prod_empty]

/-- For `N = 1`, `TauCeti.unitaryWeylMeasure 1` coincides with `TauCeti.unitaryTorusMeasure 1`. -/
@[simp]
theorem unitaryWeylMeasure_one : unitaryWeylMeasure 1 = unitaryTorusMeasure 1 := by
  simp [unitaryWeylMeasure_def, unitaryWeylWeight_one]

/-- **`N = 1` witness**: on the commutative group `U(1)`, every continuous `f : U(1) → ℂ`
satisfies $\int_{U(1)} f(U)\,dU = (2\pi)^{-1} \int_0^{2\pi} f(\mathrm{diag}(e^{i\theta}))\,d\theta$.
-/
theorem integral_haarProb_unitaryGroup_one_of_continuous
    {f : Matrix.unitaryGroup (Fin 1) ℂ → ℂ} (hf : Continuous f) :
    ∫ U, f U ∂haarProb (Matrix.unitaryGroup (Fin 1) ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f (unitaryTorusDiag 1 fun _ ↦ θ) := by
  have hcl : IsClassFunction f := isClassFunction_iff.mpr fun U V ↦ by
    have hcomm : V * U = U * V := Subtype.ext <| by
      ext i j; fin_cases i; fin_cases j; simp [_root_.Matrix.mul_apply, mul_comm]
    rw [hcomm, mul_inv_cancel_right]
  rw [integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous hf hcl,
    unitaryWeylMeasure_one, unitaryTorusMeasure_def]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hmp := MeasureTheory.measurePreserving_piUnique
    (fun _ : Fin 1 ↦ (ENNReal.ofReal (2 * Real.pi))⁻¹ •
      volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
  have hfun : (fun θ : Fin 1 → ℝ ↦ f (unitaryTorusDiag 1 θ)) =
      fun θ : Fin 1 → ℝ ↦ f (unitaryTorusDiag 1 fun _ ↦ θ 0) :=
    funext fun θ ↦ congrArg (fun x ↦ f (unitaryTorusDiag 1 x)) (funext fun i ↦ by fin_cases i; rfl)
  rw [hfun]
  have hcomp := hmp.integral_comp (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ).measurableEmbedding
    (fun θ : ℝ ↦ f (unitaryTorusDiag 1 fun _ ↦ θ))
  change ∫ θ : Fin 1 → ℝ, f (unitaryTorusDiag 1 fun _ ↦ θ 0) ∂_ = _ at hcomp
  rw [hcomp, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpi.le,
    ← intervalIntegral.integral_of_le hpi.le, Complex.real_smul]
  push_cast; rfl

/-- Explicit `N = 2` formula for `TauCeti.unitaryWeylWeight`:
$|\Delta(e^{i\theta_0}, e^{i\theta_1})|^2 = |e^{i\theta_0} - e^{i\theta_1}|^2$. -/
theorem unitaryWeylWeight_two (θ : Fin 2 → ℝ) :
    unitaryWeylWeight 2 θ =
      ‖Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 1 : ℂ))‖ ^ 2 := by
  rw [unitaryWeylWeight_def, glWeylDenom_two]
  simp only [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, mul_comm (Complex.I)]

/-- Trigonometric `N = 2` formula for `TauCeti.unitaryWeylWeight`:
$|\Delta(e^{i\theta_0}, e^{i\theta_1})|^2 = 4 \sin^2\bigl(\frac{\theta_0 - \theta_1}{2}\bigr)$. -/
theorem unitaryWeylWeight_two_eq_four_sin_sq (θ : Fin 2 → ℝ) :
    unitaryWeylWeight 2 θ = 4 * Real.sin ((θ 0 - θ 1) / 2) ^ 2 := by
  rw [unitaryWeylWeight_two]
  have hfac : Complex.exp (Complex.I * (θ 0 : ℂ)) - Complex.exp (Complex.I * (θ 1 : ℂ)) =
      Complex.exp (Complex.I * (θ 1 : ℂ)) *
        (Complex.exp (Complex.I * ((θ 0 - θ 1 : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Positive and negative non-vacuity witnesses for `TauCeti.unitaryWeylWeight 2`:
it attains `4` at `(0, π)` and vanishes at `(0, 0)`. -/
theorem unitaryWeylWeight_two_witness_pos_neg :
    unitaryWeylWeight 2 ![0, Real.pi] = 4 ∧ unitaryWeylWeight 2 ![0, 0] = 0 := by
  constructor
  · rw [unitaryWeylWeight_two_eq_four_sin_sq]
    simp [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  · rw [unitaryWeylWeight_two_eq_four_sin_sq]; simp

private theorem continuous_unitaryTrace (N : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (U : _root_.Matrix (Fin N) (Fin N) ℂ).trace) :=
  continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).comp ((continuous_apply i).comp continuous_subtypeVal)

private theorem isClassFunction_unitaryTrace (N : ℕ) :
    IsClassFunction (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      (U : _root_.Matrix (Fin N) (Fin N) ℂ).trace) :=
  isClassFunction_iff.mpr fun U V ↦ by
    change ((V : _root_.Matrix (Fin N) (Fin N) ℂ) * (U : _root_.Matrix (Fin N) (Fin N) ℂ) *
      ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : _root_.Matrix (Fin N) (Fin N) ℂ)).trace = _
    rw [_root_.Matrix.trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      one_mul]

/-- **`N = 2` Haar trace witness**: $\int_{U(2)} \mathrm{tr}(U)\,dU = 0$. -/
theorem integral_haarProb_unitaryGroup_two_trace :
    ∫ U : Matrix.unitaryGroup (Fin 2) ℂ, (U : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace
      ∂haarProb (Matrix.unitaryGroup (Fin 2) ℂ) = 0 := by
  rw [integral_haarProb_unitaryGroup_eq_unitaryWeylMeasure_of_continuous
    (continuous_unitaryTrace 2) (isClassFunction_unitaryTrace 2)]
  have hchar : ∀ θ : Fin 2 → ℝ,
      (unitaryTorusDiag 2 θ : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace =
        unitaryWeylChar 2 stdWeightTwo (unitaryTorusDiag 2 θ) := fun θ ↦ by
    rw [coe_unitaryTorusDiag, _root_.Matrix.trace_diagonal, Fin.sum_univ_two,
      unitaryWeylChar_apply, toUnits_unitaryTorusDiag]
    change _ = (rationalWeylFDRep ℂ 2 stdWeightTwo).character _
    rw [char_rationalWeylFDRep_stdWeightTwo_diagGL]
    simp only [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, mul_comm (Complex.I)]
  simp_rw [hchar]; rw [integral_unitaryWeylMeasure_unitaryWeylChar]
  exact ite_eq_right fun h ↦ by have := congrFun h 0; simp at this

/-- **`N = 2` second-moment trace witness**: $\int_{U(2)} |\mathrm{tr}(U)|^2\,dU = 1$. -/
theorem integral_haarProb_unitaryGroup_two_norm_sq_trace :
    ∫ U : Matrix.unitaryGroup (Fin 2) ℂ, ‖(U : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2
      ∂haarProb (Matrix.unitaryGroup (Fin 2) ℂ) = 1 := by
  rw [integral_haarProb_unitaryGroup_eq_torus_of_continuous_real
    (f := fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ ‖(U : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2)
    ((continuous_unitaryTrace 2).norm.pow 2)
    ((isClassFunction_unitaryTrace 2).comp fun z : ℂ ↦ ‖z‖ ^ 2)]
  have hint_eq : ∀ θ : Fin 2 → ℝ,
      ((‖(unitaryTorusDiag 2 θ : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2 *
          unitaryWeylWeight 2 θ : ℝ) : ℂ) =
        2 - (∏ j : Fin 2, Complex.exp (Complex.I * ((![(2 : ℤ), -2] j : ℤ) : ℂ) * (θ j : ℂ))) -
          (∏ j : Fin 2, Complex.exp (Complex.I * ((![(-2 : ℤ), 2] j : ℤ) : ℂ) * (θ j : ℂ))) := by
    intro θ
    rw [coe_unitaryTorusDiag, _root_.Matrix.trace_diagonal, Fin.sum_univ_two, unitaryWeylWeight_two]
    set z₀ : ℂ := Complex.exp (Complex.I * (θ 0 : ℂ))
    set z₁ : ℂ := Complex.exp (Complex.I * (θ 1 : ℂ))
    have hmul : (‖z₀ + z₁‖ ^ 2 * ‖z₀ - z₁‖ ^ 2 : ℝ) = ‖z₀ ^ 2 - z₁ ^ 2‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul]; congr 2; ring
    rw [hmul, Complex.ofReal_pow, ← Complex.mul_conj']
    have hz : ∀ x : ℝ, starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) =
        Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (x : ℂ)) := fun x ↦ by
      simpa using conj_exp_I_mul_int 1 x
    have hinv : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) ^ 2 *
        (starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ)))) ^ 2 = 1 := fun x ↦ by
      rw [← mul_pow, Complex.mul_conj', Complex.norm_exp_I_mul_ofReal]; simp
    have hprod1 : (∏ j : Fin 2,
        Complex.exp (Complex.I * ((![(2 : ℤ), -2] j : ℤ) : ℂ) * (θ j : ℂ))) =
        z₀ ^ 2 * (starRingEnd ℂ z₁) ^ 2 := by
      rw [Fin.prod_univ_two, hz]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, z₀]
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]; congr 1 <;> congr 1 <;> push_cast
          <;> ring
    have hprod2 : (∏ j : Fin 2,
        Complex.exp (Complex.I * ((![(-2 : ℤ), 2] j : ℤ) : ℂ) * (θ j : ℂ))) =
        (starRingEnd ℂ z₀) ^ 2 * z₁ ^ 2 := by
      rw [Fin.prod_univ_two, hz]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, z₁]
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]; congr 1 <;> congr 1 <;> push_cast
          <;> ring
    rw [hprod1, hprod2, map_sub, map_pow, map_pow]; linear_combination hinv (θ 0) + hinv (θ 1)
  have hC : ((∫ θ, ‖(unitaryTorusDiag 2 θ : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2 *
        unitaryWeylWeight 2 θ ∂(unitaryTorusMeasure 2) : ℝ) : ℂ) = 2 := by
    rw [← integral_complex_ofReal]; simp_rw [hint_eq]
    rw [integral_sub
        (f := fun θ : Fin 2 → ℝ ↦
          (2 : ℂ) - ∏ j : Fin 2, Complex.exp (Complex.I * ((![(2 : ℤ), -2] j : ℤ) : ℂ) * (θ j : ℂ)))
        ((integrable_const (2 : ℂ)).sub (integrable_unitaryTorusMeasure_prod_exp _))
        (integrable_unitaryTorusMeasure_prod_exp _),
      integral_sub (integrable_const (2 : ℂ)) (integrable_unitaryTorusMeasure_prod_exp _),
      integral_const, integral_unitaryTorusMeasure_prod_exp,
      integral_unitaryTorusMeasure_prod_exp]
    have hne1 : (![(2 : ℤ), -2] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
    have hne2 : (![(-2 : ℤ), 2] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
    simp [hne1, hne2]
  have hR : ∫ θ, ‖(unitaryTorusDiag 2 θ : _root_.Matrix (Fin 2) (Fin 2) ℂ).trace‖ ^ 2 *
      unitaryWeylWeight 2 θ ∂(unitaryTorusMeasure 2) = 2 := by exact_mod_cast hC
  rw [hR]; norm_num

end Witnesses

end TauCeti
