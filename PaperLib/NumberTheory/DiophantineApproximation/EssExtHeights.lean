/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssExtMatrix
public import PaperLib.NumberTheory.DiophantineApproximation.EssRoyThunder

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Exterior twisted height systems and local-to-global exterior height bounds

This module defines the `p`-th exterior power and exterior-dual twisted height systems
(`extForms`, `extDualForms`, `extWeights`, `essExtThreshold`) and proves the five local-to-global
height inequalities used in the Plücker dual-gap reduction (`EssExterior.lean`):

* `twistedHeight_extBasis_le`: primal exterior basis height bound.
* `twistedHeight_dualBasis_le`: dual exterior basis cofactor height bound.
* `one_le_mul_twistedHeight_of_inv_int_le_one`: height lower bound for systems with `{-1, 0, 1}`
  inverse matrices.
* `one_le_mul_dual_mul_primal_of_dotProduct_ne_zero`: primal-dual pairing lower bound.
* `twistedHeight_ext_intVec_le`: Liouville comparison for an integer vector sharing the zero-set
  of `z`.
-/

public noncomputable section

open Finset Function IsDedekindDomain Matrix Module NumberField
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### Archimedean Scaling Factors and Local Norm Bounds -/

section ArchHelpers

variable {E : Type*} [Field E] [NumberField E]

private def archFactor (C : ℝ) (v : Place E) : ℝ :=
  match v with
  | Sum.inl _ => 1
  | Sum.inr w => C ^ ((w.mult : ℝ) / (Module.finrank ℚ E : ℝ))

private theorem archFactor_nonneg {C : ℝ} (hC : 0 ≤ C) (v : Place E) :
    0 ≤ archFactor (E := E) C v := by
  cases v with
  | inl _ => exact zero_le_one
  | inr _ => exact Real.rpow_nonneg hC _

private theorem one_le_archFactor {C : ℝ} (hC : 1 ≤ C) (v : Place E) :
    1 ≤ archFactor (E := E) C v := by
  cases v with
  | inl _ => exact le_rfl
  | inr _ => exact Real.one_le_rpow hC (by positivity)

private theorem hasFiniteMulSupport_archFactor (C : ℝ) :
    HasFiniteMulSupport (archFactor (E := E) C) := by
  refine ((Set.finite_univ (α := InfinitePlace E)).image Sum.inr).subset ?_
  rintro (p | w) hv
  · exact absurd rfl hv
  · exact ⟨w, Set.mem_univ w, rfl⟩

private theorem finprod_archFactor {C : ℝ} (hC : 0 < C) :
    ∏ᶠ v : Place E, archFactor (E := E) C v = C := by
  classical
  have hsub : Function.mulSupport (archFactor (E := E) C) ⊆
      ((Finset.univ.image (Sum.inr : InfinitePlace E → Place E) : Finset (Place E)) :
        Set (Place E)) := by
    rintro (p | w) hv
    · exact absurd rfl hv
    · simp
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  simp only [archFactor]
  rw [← Real.rpow_sum_of_pos hC, ← Finset.sum_div]
  have hsum : (∑ w : InfinitePlace E, (w.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := E)
  have hEpos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [hsum, div_self hEpos.ne', Real.rpow_one]

private theorem hasFiniteMulSupport_mul_fun {α : Type*} {f g : α → ℝ}
    (hf : HasFiniteMulSupport f) (hg : HasFiniteMulSupport g) :
    HasFiniteMulSupport (fun a ↦ f a * g a) :=
  (hf.union hg).subset fun a ha ↦ by
    by_contra h
    rw [Set.mem_union, not_or] at h
    simp only [Function.mem_mulSupport, ne_eq, not_not] at h ha
    exact ha (by rw [h.1, h.2, mul_one])

private theorem hasFiniteMulSupport_finset_prod {α ι : Type*} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, HasFiniteMulSupport (f i)) :
    HasFiniteMulSupport (fun a ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasFiniteMulSupport]
  | insert i s' hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi] using hasFiniteMulSupport_mul_fun h1 h2

private theorem finprod_finset_prod {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, HasFiniteMulSupport (f i)) :
    ∏ᶠ a, (∏ i ∈ s, f i a) = ∏ i ∈ s, ∏ᶠ a, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s' hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := hasFiniteMulSupport_finset_prod s' f
      (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.prod_insert hi]
    rw [finprod_mul_distrib h1 h2, ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

private theorem adicAbv_natCast_le_one (p : HeightOneSpectrum (𝓞 E)) (k : ℕ) :
    NumberField.HeightOneSpectrum.adicAbv E p (k : E) ≤ 1 := by
  let abv := NumberField.HeightOneSpectrum.adicAbv E p
  have hna : IsNonarchimedean abv := fun a b ↦ by
    simpa only [abv, ← FinitePlace.norm_embedding, ← FinitePlace.mk_apply] using
      (FinitePlace.mk p).add_le a b
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact (hna _ _).trans (max_le ih (by simp [abv]))

private theorem normAbs_intCast_le_archFactor (v : Place E) (m : ℤ) :
    normAbs v (m : E) ≤ archFactor (E := E) (max 1 |(m : ℝ)|) v := by
  cases v with
  | inl p =>
    simp only [archFactor, normAbs_inl]
    have h1 : NumberField.HeightOneSpectrum.adicAbv E p (m : E) ≤ 1 := by
      rcases Int.natAbs_eq m with hm | hm
      · rw [hm, Int.cast_natCast]; exact adicAbv_natCast_le_one p m.natAbs
      · rw [hm, Int.cast_neg, map_neg_eq_map, Int.cast_natCast]
        exact adicAbv_natCast_le_one p m.natAbs
    exact Real.rpow_le_one (apply_nonneg _ _) h1 (by positivity)
  | inr w =>
    simp only [archFactor, normAbs_inr]
    rw [show w (m : E) = |(m : ℝ)| by
      rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]]
    exact Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) (by positivity)

private theorem normAbs_intCast_le_one (v : Place E) {m : ℤ} (hm : |(m : ℝ)| ≤ 1) :
    normAbs v (m : E) ≤ 1 := by
  have h := normAbs_intCast_le_archFactor (E := E) v m
  rwa [max_eq_left hm, show archFactor (E := E) 1 v = 1 by cases v <;> simp [archFactor]] at h

private theorem normAbs_sum_le_archFactor_mul {ι : Type*} (v : Place E) (s : Finset ι)
    (f : ι → E) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, normAbs v (f i) ≤ B) :
    normAbs v (∑ i ∈ s, f i) ≤ archFactor (E := E) (max 1 (s.card : ℝ)) v * B := by
  have hEpos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  cases v with
  | inl p =>
    simp only [archFactor, one_mul, normAbs_inl]
    let abv := NumberField.HeightOneSpectrum.adicAbv E p
    have hna : IsNonarchimedean abv := fun a b ↦ by
      simpa only [abv, ← FinitePlace.norm_embedding, ← FinitePlace.mk_apply] using
        (FinitePlace.mk p).add_le a b
    have hsum : abv (∑ i ∈ s, f i) ≤ B ^ Module.finrank ℚ E := by
      induction s using Finset.cons_induction with
      | empty => simp [pow_nonneg hB]
      | cons a s' ha ih =>
        rw [Finset.sum_cons]
        refine (hna _ _).trans (max_le ?_ (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))
        have ha' := pow_le_pow_left₀ (normAbs_nonneg _ _)
          (hf a (Finset.mem_cons_self a s')) (Module.finrank ℚ E)
        simpa only [abv, normAbs_pow_finrank, normalizedAbsValue_inl] using ha'
    have h1 := Real.rpow_le_rpow (apply_nonneg abv _) hsum
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (Module.finrank ℚ E : ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast hB Module.finrank_pos.ne'] at h1
    simpa only [abv, one_div] using h1
  | inr w =>
    simp only [archFactor, normAbs_inr]
    set α : ℝ := (w.mult : ℝ) / (Module.finrank ℚ E : ℝ)
    have hα : 0 < α := div_pos (Nat.cast_pos.mpr w.mult_pos) hEpos
    have hsum : w.val (∑ i ∈ s, f i) ≤ max 1 (s.card : ℝ) * B ^ α⁻¹ := by
      calc w.val (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w.val (f i) := w.val.sum_le s f
        _ ≤ ∑ _i ∈ s, B ^ α⁻¹ := Finset.sum_le_sum fun i hi ↦ by
            have h1 := Real.rpow_le_rpow (normAbs_nonneg _ _) (hf i hi) (inv_nonneg.mpr hα.le)
            rw [normAbs_inr, ← Real.rpow_mul (apply_nonneg w _),
              mul_inv_cancel₀ hα.ne', Real.rpow_one] at h1
            exact h1
        _ = (s.card : ℝ) * B ^ α⁻¹ := by simp
        _ ≤ max 1 (s.card : ℝ) * B ^ α⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hB _)
    calc (w.val (∑ i ∈ s, f i)) ^ α
        ≤ (max 1 (s.card : ℝ) * B ^ α⁻¹) ^ α :=
          Real.rpow_le_rpow (apply_nonneg w.val _) hsum hα.le
      _ = (max 1 (s.card : ℝ)) ^ α * (B ^ α⁻¹) ^ α :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hB _)
      _ = (max 1 (s.card : ℝ)) ^ α * B := by
          rw [← Real.rpow_mul hB, inv_mul_cancel₀ hα.ne', Real.rpow_one]

private theorem normAbs_det_le_archFactor_mul {m : ℕ} (v : Place E)
    (M : Matrix (Fin m) (Fin m) E) {B : ℝ} (hB : 0 ≤ B)
    (hperm : ∀ σ : Equiv.Perm (Fin m), normAbs v (∏ j : Fin m, M (σ j) j) ≤ B) :
    normAbs v M.det ≤ archFactor (E := E) (m.factorial : ℝ) v * B := by
  have h1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin m))).card : ℝ) = (m.factorial : ℝ) := by
    simp [Fintype.card_perm]
  rw [Matrix.det_apply]
  have hsum := normAbs_sum_le_archFactor_mul v Finset.univ
    (fun σ : Equiv.Perm (Fin m) ↦ Equiv.Perm.sign σ • ∏ j : Fin m, M (σ j) j) hB
    (fun σ _ ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simpa [h] using hperm σ
      · simpa [h, Units.smul_def, normAbs_neg] using hperm σ)
  rwa [hcard, max_eq_right h1] at hsum

private theorem finprod_max_one_inv_eq {α : E} (hα : α ≠ 0) :
    ∏ᶠ v : Place E, max 1 (normAbs v α)⁻¹ = ∏ᶠ v : Place E, max 1 (normAbs v α) := by
  have hfin1 : HasFiniteMulSupport (fun v : Place E ↦ max 1 (normAbs v α)⁻¹) :=
    (hasFiniteMulSupport_normAbs hα).subset fun v hv h ↦ hv (by beta_reduce at h ⊢; simp [h])
  have hpt : ∀ v : Place E, max 1 (normAbs v α) = normAbs v α * max 1 (normAbs v α)⁻¹ := by
    intro v
    have hp : 0 < normAbs v α := normAbs_pos v hα
    by_cases h1 : 1 ≤ normAbs v α
    · rw [max_eq_right h1, max_eq_left (inv_le_one_of_one_le₀ h1), mul_one]
    · push Not at h1
      rw [max_eq_left h1.le, max_eq_right ((one_le_inv₀ hp).mpr h1.le), mul_inv_cancel₀ hp.ne']
  calc ∏ᶠ v : Place E, max 1 (normAbs v α)⁻¹
      = (∏ᶠ v : Place E, normAbs v α) * ∏ᶠ v : Place E, max 1 (normAbs v α)⁻¹ := by
        rw [finprod_normAbs_eq_one hα, one_mul]
    _ = ∏ᶠ v : Place E, (normAbs v α * max 1 (normAbs v α)⁻¹) :=
        (finprod_mul_distrib (hasFiniteMulSupport_normAbs hα) hfin1).symm
    _ = ∏ᶠ v : Place E, max 1 (normAbs v α) := finprod_congr fun v ↦ (hpt v).symm

/-- Upper bound for `rationalSuccessiveInfimum` from `k` linearly independent vectors. -/
theorem rationalSuccessiveInfimum_le_of_linearIndependent {n k : ℕ}
    {L : Place E → Fin n → Fin n → E} {c : Place E → Fin n → ℝ}
    {Q r : ℝ} (hr : 0 ≤ r) {v : Fin k → Fin n → E} (hv : LinearIndependent E v)
    (hbd : ∀ a : Fin k, twistedHeight L c Q (v a) ≤ r) :
    rationalSuccessiveInfimum L c Q k ≤ r := by
  refine rationalSuccessiveInfimum_le L c Q hr ?_
  have hsub : Submodule.span E (Set.range v) ≤ twistedHeightSpan L c Q r := by
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩
    exact mem_twistedHeightSpan_of_le L c Q (hbd a)
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = Module.finrank E (Submodule.span E (Set.range v)) := (finrank_span_eq_card hv).symm
    _ ≤ Module.finrank E (twistedHeightSpan L c Q r) := Submodule.finrank_mono hsub

end ArchHelpers

/-! ### Exterior Forms, Exterior-Dual Forms, and Exterior Weights -/

section ExtSystems

/-- The `p`-th exterior power linear-form system `extPowMatrix (Matrix.of (L v))`. -/
def extForms {K : Type*} [Field K] {n : ℕ} (L : Place K → Fin n → Fin n → K) (p : ℕ) :
    Place K → Fin (n.choose p) → Fin (n.choose p) → K :=
  fun v i j ↦ extPowMatrix (p := p) (Matrix.of (L v)) i j

/-- The `p`-th exterior-dual linear-form system `(extPowMatrix (Matrix.of (L v))⁻¹)ᵀ`. -/
def extDualForms {K : Type*} [Field K] {n : ℕ} (L : Place K → Fin n → Fin n → K) (p : ℕ) :
    Place K → Fin (n.choose p) → Fin (n.choose p) → K :=
  fun v i j ↦ ((extPowMatrix (p := p) (Matrix.of (L v))⁻¹)ᵀ) i j

/-- The `p`-th exterior weight function `extWeights w p v i = ∑ a ∈ s_i, w v a`. -/
def extWeights {K : Type*} [Field K] {n : ℕ} (w : Place K → Fin n → ℝ) (p : ℕ) :
    Place K → Fin (n.choose p) → ℝ :=
  fun v i ↦ ∑ a ∈ (extEquiv n p i).val, w v a

/-- Height threshold `1024 * n ^ 6 * 4 ^ n` for the Plücker dual-gap reduction. -/
def essExtThreshold (n : ℕ) : ℝ :=
  1024 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n

theorem extForms_def {K : Type*} [Field K] {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (p : ℕ) (v : Place K) (i j : Fin (n.choose p)) :
    extForms L p v i j = extPowMatrix (p := p) (Matrix.of (L v)) i j := by
  rfl

theorem extDualForms_def {K : Type*} [Field K] {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (p : ℕ) (v : Place K) (i j : Fin (n.choose p)) :
    extDualForms L p v i j = ((extPowMatrix (p := p) (Matrix.of (L v))⁻¹)ᵀ) i j := by
  rfl

theorem extWeights_def {K : Type*} [Field K] {n : ℕ} (w : Place K → Fin n → ℝ) (p : ℕ)
    (v : Place K) (i : Fin (n.choose p)) :
    extWeights w p v i = ∑ a ∈ (extEquiv n p i).val, w v a := by
  rfl

theorem essExtThreshold_def (n : ℕ) :
    essExtThreshold n = 1024 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n := by
  rfl

@[simp]
theorem extWeights_zero {K : Type*} [Field K] {n : ℕ} (p : ℕ) :
    extWeights (0 : Place K → Fin n → ℝ) p = 0 := by
  ext v i; simp [extWeights]

@[simp]
theorem extWeights_neg {K : Type*} [Field K] {n : ℕ} (w : Place K → Fin n → ℝ) (p : ℕ) :
    extWeights (-w) p = -extWeights w p := by
  ext v i; simp [extWeights, Finset.sum_neg_distrib]

theorem hasFiniteSupport_extWeights {K : Type*} [Field K] {n : ℕ}
    {w : Place K → Fin n → ℝ} (hw : HasFiniteSupport w) (p : ℕ) :
    HasFiniteSupport (extWeights w p) :=
  hw.subset fun v hv h0 ↦ hv (by funext i; simp [extWeights, h0])

@[simp]
theorem pullbackWeights_extWeights {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {n : ℕ}
    (w : Place K → Fin n → ℝ) (p : ℕ) :
    pullbackWeights K E (extWeights w p) = extWeights (pullbackWeights K E w) p := by
  ext u i; simp [pullbackWeights_def, extWeights_def, Finset.mul_sum]

theorem pullbackForms_extForms {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (p : ℕ) :
    pullbackForms K E (extForms L p) = extForms (pullbackForms K E L) p := by
  ext u i j
  simp only [pullbackForms_def, extForms_def]
  have hM : Matrix.of (pullbackForms K E L u) =
      (Matrix.of (L (placeComap K E u))).map (algebraMap K E) := by
    ext a b; simp [pullbackForms_def]
  rw [hM, extPowMatrix_map, Matrix.map_apply]

theorem pullbackForms_extDualForms {K E : Type*} [Field K] [NumberField K]
    [Field E] [Algebra K E] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v)) (p : ℕ) :
    pullbackForms K E (extDualForms L p) = extDualForms (pullbackForms K E L) p := by
  ext u i j
  simp only [pullbackForms_def, extDualForms_def, Matrix.transpose_apply]
  set A := Matrix.of (L (placeComap K E u))
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_row_iff_isUnit.mp (hL _))
  have hM : Matrix.of (pullbackForms K E L u) = A.map (algebraMap K E) := by
    ext a b; simp [A, pullbackForms_def]
  have hinv : (A.map (algebraMap K E))⁻¹ = A⁻¹.map (algebraMap K E) := by
    refine Matrix.inv_eq_right_inv ?_
    have hm : A.map (algebraMap K E) * A⁻¹.map (algebraMap K E) =
        (A * A⁻¹).map (algebraMap K E) :=
      ((algebraMap K E).mapMatrix.map_mul A A⁻¹).symm
    rw [hm, Matrix.mul_nonsing_inv A hA]
    exact (algebraMap K E).mapMatrix.map_one
  rw [hM, hinv, extPowMatrix_map, Matrix.map_apply]

theorem linearIndependent_extForms {K : Type*} [Field K] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v)) (p : ℕ)
    (v : Place K) : LinearIndependent K (extForms L p v) := by
  have hA : IsUnit (Matrix.of (L v)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp (hL v))
  exact Matrix.linearIndependent_row_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_extPowMatrix hA))

theorem linearIndependent_extDualForms {K : Type*} [Field K] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v)) (p : ℕ)
    (v : Place K) : LinearIndependent K (extDualForms L p v) := by
  have hA : IsUnit (Matrix.of (L v)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp (hL v))
  have hAinv : IsUnit ((Matrix.of (L v))⁻¹).det := by
    have h := congrArg Matrix.det (Matrix.mul_nonsing_inv _ hA)
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at h
    exact IsUnit.of_mul_eq_one _ h
  have hdet : IsUnit (Matrix.of (extDualForms L p v)).det := by
    change IsUnit ((extPowMatrix (p := p) (Matrix.of (L v))⁻¹)ᵀ).det
    rw [Matrix.det_transpose]
    exact isUnit_det_extPowMatrix hAinv
  exact Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)

theorem finite_range_extForms {K : Type*} [Field K] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hLfin : (Set.range L).Finite) (p : ℕ) :
    (Set.range (extForms L p)).Finite := by
  rw [show extForms L p = (fun M : Fin n → Fin n → K ↦
    fun i j ↦ extPowMatrix (p := p) (Matrix.of M) i j) ∘ L from rfl, Set.range_comp]
  exact hLfin.image _

theorem finite_range_extDualForms {K : Type*} [Field K] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hLfin : (Set.range L).Finite) (p : ℕ) :
    (Set.range (extDualForms L p)).Finite := by
  rw [show extDualForms L p = (fun M : Fin n → Fin n → K ↦
    fun i j ↦ ((extPowMatrix (p := p) (Matrix.of M)⁻¹)ᵀ) i j) ∘ L from rfl, Set.range_comp]
  exact hLfin.image _

theorem finsum_extWeights {K : Type*} [Field K] {n p : ℕ} (hp1 : 1 ≤ p)
    {w : Place K → Fin n → ℝ} (_hw : HasFiniteSupport w) :
    ∑ᶠ v : Place K, ∑ i : Fin (n.choose p), extWeights w p v i =
      ((n - 1).choose (p - 1) : ℝ) * ∑ᶠ v : Place K, ∑ a : Fin n, w v a := by
  simp_rw [extWeights_def, sum_extWeights_eq hp1]
  exact (mul_finsum (fun v : Place K ↦ ∑ a : Fin n, w v a) _).symm

theorem finsum_abs_extWeights_le {K : Type*} [Field K] {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n)
    {w : Place K → Fin n → ℝ} (hw : HasFiniteSupport w) :
    ∑ᶠ v : Place K, ∑ i : Fin (n.choose p), |extWeights w p v i| ≤
      (n.choose p : ℝ) * ∑ᶠ v : Place K, ∑ a : Fin n, |w v a| := by
  have hfin1 : HasFiniteSupport
      (fun v : Place K ↦ ∑ i : Fin (n.choose p), |extWeights w p v i|) :=
    (hasFiniteSupport_extWeights hw p).subset fun v hv h0 ↦ hv (by simp [h0])
  have hfin3 : HasFiniteSupport
      (fun v : Place K ↦ ((n - 1).choose (p - 1) : ℝ) * ∑ a : Fin n, |w v a|) :=
    hw.subset fun v hv h0 ↦ hv (by simp [h0])
  have hle := finsum_le_finsum hfin1 hfin3 fun v ↦
    (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_extWeights_eq hp1 _)
  rw [← mul_finsum (fun v : Place K ↦ ∑ a : Fin n, |w v a|)] at hle
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (finsum_nonneg fun v ↦
    Finset.sum_nonneg fun a _ ↦ abs_nonneg _))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  exact_mod_cast (by simp [Nat.choose_succ_succ] : m.choose q ≤ (m + 1).choose (q + 1))

theorem finsum_ciSup_extWeights_le {K : Type*} [Field K] {n p : ℕ} (hpn : p ≤ n)
    {w : Place K → Fin n → ℝ} (hw : HasFiniteSupport w)
    (hw_sum : ∑ᶠ v : Place K, ∑ a : Fin n, w v a = 0) :
    ∑ᶠ v : Place K, (⨆ i : Fin (n.choose p), extWeights w p v i) ≤
      (1 / 2 : ℝ) * ∑ᶠ v : Place K, ∑ a : Fin n, |w v a| := by
  let _ : Nonempty (Fin (n.choose p)) := ⟨⟨0, Nat.choose_pos hpn⟩⟩
  have hfin_sup : HasFiniteSupport
      (fun v : Place K ↦ ⨆ i : Fin (n.choose p), extWeights w p v i) :=
    (hasFiniteSupport_extWeights hw p).subset fun v hv h0 ↦ hv (by
      have : extWeights w p v = 0 := h0; simp [this])
  have hfin_s' : HasFiniteSupport (fun v : Place K ↦ (1 / 2 : ℝ) * ∑ a : Fin n, w v a) :=
    hw.subset fun v hv h0 ↦ hv (by simp [h0])
  have hfin_a' : HasFiniteSupport (fun v : Place K ↦ (1 / 2 : ℝ) * ∑ a : Fin n, |w v a|) :=
    hw.subset fun v hv h0 ↦ hv (by simp [h0])
  have hle := finsum_le_finsum hfin_sup (hfin_s'.add hfin_a') fun v ↦ ciSup_le fun i ↦ calc
    extWeights w p v i ≤ ∑ a ∈ (extEquiv n p i).val, ((1 / 2 : ℝ) * (w v a + |w v a|)) :=
        Finset.sum_le_sum fun a _ ↦ by linarith [le_abs_self (w v a)]
    _ ≤ ∑ a : Fin n, ((1 / 2 : ℝ) * (w v a + |w v a|)) :=
        Finset.sum_le_univ_sum_of_nonneg fun a ↦ by linarith [neg_le_abs (w v a)]
    _ = ((fun v ↦ (1 / 2 : ℝ) * ∑ a : Fin n, w v a) +
          fun v ↦ (1 / 2 : ℝ) * ∑ a : Fin n, |w v a|) v := by
        simp [Pi.add_apply, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  simp only [Pi.add_apply] at hle
  rw [finsum_add_distrib hfin_s' hfin_a', ← mul_finsum (fun v : Place K ↦ ∑ a : Fin n, w v a),
    ← mul_finsum (fun v : Place K ↦ ∑ a : Fin n, |w v a|), hw_sum, mul_zero, zero_add] at hle
  exact hle

end ExtSystems

/-! ### Exterior Primal, Dual, Box, and Height-Comparison Bounds -/

section ExteriorHeightBounds

variable {E : Type*} [Field E] [NumberField E]

/-- Primal exterior height bound:
`H_ext(U_ext I) ≤ p! * ∏ a ∈ s_I, H_E(u a)`. -/
theorem twistedHeight_extBasis_le {n p : ℕ} (hpn : p ≤ n)
    {L : Place E → Fin n → Fin n → E} (hL : ∀ v, LinearIndependent E (L v))
    (hLfin : (Set.range L).Finite) {w : Place E → Fin n → ℝ} (hw : HasFiniteSupport w)
    {Q : ℝ} (hQ : 0 < Q) {u : Fin n → Fin n → E} (hu : LinearIndependent E u)
    (I : Fin (n.choose p)) :
    twistedHeight (extForms L p) (extWeights w p) Q (extPowMatrix (p := p) (Matrix.of u) I) ≤
      (p.factorial : ℝ) * ∏ a ∈ (extEquiv n p I).val, twistedHeight L w Q (u a) := by
  classical
  let _ : Nonempty (Fin (n.choose p)) := ⟨⟨0, Nat.choose_pos hpn⟩⟩
  have hUunit : IsUnit (Matrix.of u).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hu)
  have hUI_ne : extPowMatrix (p := p) (Matrix.of u) I ≠ 0 :=
    (Matrix.linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_extPowMatrix hUunit))).ne_zero I
  set eI := (extEquiv n p I).val.orderEmbOfFin (extEquiv n p I).property
  have hImgI : Finset.univ.image (eI : Fin p → Fin n) = (extEquiv n p I).val := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
  have hloc : ∀ v : Place E,
      twistedLocalHeight (extForms L p) (extWeights w p) Q v
          (extPowMatrix (p := p) (Matrix.of u) I) ≤
        archFactor (E := E) (p.factorial : ℝ) v *
          ∏ a ∈ (extEquiv n p I).val, twistedLocalHeight L w Q v (u a) := fun v ↦ by
    rw [twistedLocalHeight_def]
    refine ciSup_le fun J ↦ ?_
    set eJ := (extEquiv n p J).val.orderEmbOfFin (extEquiv n p J).property
    have hImgJ : Finset.univ.image (eJ : Fin p → Fin n) = (extEquiv n p J).val := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
    have hdot : extForms L p v J ⬝ᵥ extPowMatrix (p := p) (Matrix.of u) I =
        (Matrix.of fun a b : Fin p ↦ L v (eJ a) ⬝ᵥ u (eI b)).det := by
      have h1 : extForms L p v J ⬝ᵥ extPowMatrix (p := p) (Matrix.of u) I =
          (extPowMatrix (p := p) (Matrix.of (L v)) *
            (extPowMatrix (p := p) (Matrix.of u))ᵀ) J I := by
        simp [extForms, Matrix.mul_apply, dotProduct]
      rw [h1, ← extPowMatrix_transpose, ← extPowMatrix_mul, extPowMatrix_apply]
      congr 1
    rw [hdot]
    let B : ℝ := (∏ a ∈ (extEquiv n p I).val, twistedLocalHeight L w Q v (u a)) *
      Q ^ (extWeights w p v J)
    have hB_nn : 0 ≤ B := mul_nonneg
      (Finset.prod_nonneg fun a _ ↦ twistedLocalHeight_nonneg hQ.le _ _)
      (Real.rpow_nonneg hQ.le _)
    have hperm : ∀ σ : Equiv.Perm (Fin p),
        normAbs v (∏ b : Fin p, L v (eJ (σ b)) ⬝ᵥ u (eI b)) ≤ B := fun σ ↦ by
      have hprod_I : ∏ b : Fin p, twistedLocalHeight L w Q v (u (eI b)) =
          ∏ a ∈ (extEquiv n p I).val, twistedLocalHeight L w Q v (u a) := by
        rw [← hImgI, Finset.prod_image (fun _ _ _ _ h ↦ eI.injective h)]
      have hsum_w : ∑ b : Fin p, w v (eJ (σ b)) = extWeights w p v J := by
        rw [Equiv.sum_comp σ (fun a ↦ w v (eJ a)), extWeights_def, ← hImgJ,
          Finset.sum_image (fun _ _ _ _ h ↦ eJ.injective h)]
      have hmul : normAbs v (∏ b : Fin p, L v (eJ (σ b)) ⬝ᵥ u (eI b)) *
          Q ^ (-extWeights w p v J) ≤
          ∏ a ∈ (extEquiv n p I).val, twistedLocalHeight L w Q v (u a) := by
        rw [map_prod, ← hsum_w, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hQ,
          ← Finset.prod_mul_distrib, ← hprod_I]
        exact Finset.prod_le_prod₀
          (fun b _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) fun b _ ↦ by
            rw [twistedLocalHeight_def]
            exact le_ciSup (f := fun i ↦ normAbs v (L v i ⬝ᵥ u (eI b)) * Q ^ (-w v i))
              (Set.finite_range _).bddAbove (eJ (σ b))
      calc normAbs v (∏ b : Fin p, L v (eJ (σ b)) ⬝ᵥ u (eI b))
          = normAbs v (∏ b : Fin p, L v (eJ (σ b)) ⬝ᵥ u (eI b)) * Q ^ (-extWeights w p v J) *
              Q ^ (extWeights w p v J) := by
            rw [mul_assoc, ← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ B := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hQ.le _)
    have hdet := normAbs_det_le_archFactor_mul v
      (Matrix.of fun a b : Fin p ↦ L v (eJ a) ⬝ᵥ u (eI b)) hB_nn hperm
    calc normAbs v (Matrix.of fun a b : Fin p ↦ L v (eJ a) ⬝ᵥ u (eI b)).det *
            Q ^ (-extWeights w p v J)
        ≤ (archFactor (E := E) (p.factorial : ℝ) v * B) * Q ^ (-extWeights w p v J) :=
          mul_le_mul_of_nonneg_right hdet (Real.rpow_nonneg hQ.le _)
      _ = archFactor (E := E) (p.factorial : ℝ) v *
            ∏ a ∈ (extEquiv n p I).val, twistedLocalHeight L w Q v (u a) := by
          simp only [B, mul_assoc]
          rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, mul_one]
  have hfinL := hasFiniteMulSupport_twistedLocalHeight (Q := Q)
    (linearIndependent_extForms hL p) (finite_range_extForms hLfin p)
    (hasFiniteSupport_extWeights hw p) hUI_ne
  have hfinU : ∀ a ∈ (extEquiv n p I).val,
      HasFiniteMulSupport (fun v : Place E ↦ twistedLocalHeight L w Q v (u a)) :=
    fun a _ ↦ hasFiniteMulSupport_twistedLocalHeight hL hLfin hw (hu.ne_zero a)
  rw [twistedHeight_of_ne_zero hUI_ne]
  calc ∏ᶠ v : Place E, twistedLocalHeight (extForms L p) (extWeights w p) Q v
          (extPowMatrix (p := p) (Matrix.of u) I)
      ≤ ∏ᶠ v : Place E, (archFactor (E := E) (p.factorial : ℝ) v *
          ∏ a ∈ (extEquiv n p I).val, twistedLocalHeight L w Q v (u a)) :=
        finprod_le_finprod₀ hfinL (fun v ↦ twistedLocalHeight_nonneg hQ.le _ _)
          (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor _)
            (hasFiniteMulSupport_finset_prod _ _ hfinU)) hloc
    _ = (p.factorial : ℝ) * ∏ a ∈ (extEquiv n p I).val, twistedHeight L w Q (u a) := by
        rw [finprod_mul_distrib (hasFiniteMulSupport_archFactor _)
          (hasFiniteMulSupport_finset_prod _ _ hfinU),
          finprod_archFactor (Nat.cast_pos.mpr (Nat.factorial_pos p)),
          finprod_finset_prod _ _ hfinU]
        exact congrArg _ (Finset.prod_congr rfl fun a _ ↦
          (twistedHeight_of_ne_zero (hu.ne_zero a)).symm)

/-- Dual exterior height bound:
`H_dual((MU⁻¹)ᵀ I) ≤ (N - 1)! * ∏_{I' ≠ I} H_ext(MU I')`. -/
theorem twistedHeight_dualBasis_le {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    {L : Place E → Fin n → Fin n → E} (hL : ∀ v, LinearIndependent E (L v))
    (hLfin : (Set.range L).Finite)
    (hdetExt : ∀ v, normAbs v (extPowMatrix (p := p) (Matrix.of (L v))).det = 1)
    {w : Place E → Fin n → ℝ} (hw : HasFiniteSupport w)
    (hw_sum : ∑ᶠ v : Place E, ∑ a : Fin n, w v a = 0)
    {Q : ℝ} (hQ : 0 < Q) {u : Fin n → Fin n → E} (hu : LinearIndependent E u)
    (I : Fin (n.choose p)) :
    let MU := extPowMatrix (p := p) (Matrix.of u)
    twistedHeight (extDualForms L p) (fun v i ↦ -extWeights w p v i) Q ((MU⁻¹)ᵀ I) ≤
      (((n.choose p - 1).factorial : ℝ)) *
        ∏ I' ∈ Finset.univ.erase I,
          twistedHeight (extForms L p) (extWeights w p) Q (MU I') := by
  classical
  intro MU
  have hN2 : 2 ≤ n.choose p := two_le_choose hp1 hpn
  let _ : Nonempty (Fin (n.choose p)) := ⟨⟨0, by omega⟩⟩
  let eN : Fin (n.choose p) ≃ Fin ((n.choose p - 1) + 1) := finCongr (by omega)
  have hUunit : IsUnit (Matrix.of u).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hu)
  have hMUunit : IsUnit MU.det := isUnit_det_extPowMatrix hUunit
  have hMUinv_unit : IsUnit ((MU⁻¹)ᵀ).det := by
    rw [Matrix.det_transpose]
    have h := congrArg Matrix.det (Matrix.mul_nonsing_inv MU hMUunit)
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at h
    exact IsUnit.of_mul_eq_one _ h
  have hξ_ne : (MU⁻¹)ᵀ I ≠ 0 :=
    (Matrix.linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hMUinv_unit)).ne_zero I
  have hMU_ne : ∀ I' : Fin (n.choose p), MU I' ≠ 0 := fun I' ↦
    (Matrix.linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr hMUunit)).ne_zero I'
  have hloc : ∀ v : Place E, normAbs v MU.det *
      twistedLocalHeight (extDualForms L p) (fun v i ↦ -extWeights w p v i)
        Q v ((MU⁻¹)ᵀ I) ≤
      archFactor (E := E) ((n.choose p - 1).factorial : ℝ) v *
        Q ^ (∑ J' : Fin (n.choose p), extWeights w p v J') *
        ∏ I' ∈ Finset.univ.erase I,
          twistedLocalHeight (extForms L p) (extWeights w p) Q v (MU I') := fun v ↦ by
    have hLvunit : IsUnit (Matrix.of (L v)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp (hL v))
    let Mv : Matrix (Fin (n.choose p)) (Fin (n.choose p)) E :=
      extPowMatrix (p := p) (Matrix.of (L v)) * MUᵀ
    have hMv_unit : IsUnit Mv.det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact (isUnit_det_extPowMatrix hLvunit).mul hMUunit
    have hMv_det_norm : normAbs v Mv.det = normAbs v MU.det := by
      rw [Matrix.det_mul, Matrix.det_transpose, map_mul, hdetExt v, one_mul]
    have hMv_invT : Matrix.of (extDualForms L p v) * ((MU⁻¹)ᵀ)ᵀ = (Mv⁻¹)ᵀ := by
      have hLdual : Matrix.of (extDualForms L p v) =
          ((extPowMatrix (p := p) (Matrix.of (L v)))⁻¹)ᵀ := by
        ext a b; simp [extDualForms, extPowMatrix_inv hLvunit]
      have hinv : Mv⁻¹ = (MUᵀ)⁻¹ * (extPowMatrix (p := p) (Matrix.of (L v)))⁻¹ := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc MUᵀ,
          Matrix.mul_nonsing_inv MUᵀ (by simpa using hMUunit), Matrix.one_mul,
          Matrix.mul_nonsing_inv _ (isUnit_det_extPowMatrix hLvunit)]
      have hMU_tr : ((MUᵀ)⁻¹)ᵀ = MU⁻¹ := by
        rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
      rw [Matrix.transpose_transpose, hLdual, hinv, Matrix.transpose_mul, hMU_tr]
    rw [twistedLocalHeight_def, Real.mul_iSup_of_nonneg (normAbs_nonneg _ _)]
    refine ciSup_le fun J ↦ ?_
    have hdot : extDualForms L p v J ⬝ᵥ (MU⁻¹)ᵀ I = Mv⁻¹ I J := by
      have h1 : extDualForms L p v J ⬝ᵥ (MU⁻¹)ᵀ I =
          (Matrix.of (extDualForms L p v) * ((MU⁻¹)ᵀ)ᵀ) J I := by
        simp [Matrix.mul_apply, dotProduct]
      rw [h1, hMv_invT, Matrix.transpose_apply]
    have hdot_adj : normAbs v MU.det * normAbs v (extDualForms L p v J ⬝ᵥ (MU⁻¹)ᵀ I) =
        normAbs v (Mv.adjugate I J) := by
      rw [hdot, Matrix.nonsing_inv_apply Mv hMv_unit, Matrix.smul_apply, smul_eq_mul,
        map_mul, ← hMv_det_norm, ← mul_assoc, ← map_mul,
        show Mv.det * (↑(hMv_unit.unit⁻¹) : E) = 1 from hMv_unit.mul_val_inv,
        map_one, one_mul]
    rw [← mul_assoc, hdot_adj, neg_neg]
    let Mv' : Matrix (Fin ((n.choose p - 1) + 1)) (Fin ((n.choose p - 1) + 1)) E :=
      Mv.submatrix eN.symm eN.symm
    have hadj_eq : Mv.adjugate I J = Mv'.adjugate (eN I) (eN J) := by
      have h := congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self eN.symm Mv) (eN I)) (eN J)
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
      exact h.symm
    rw [hadj_eq, Matrix.adjugate_fin_succ_eq_det_submatrix, map_mul,
      show normAbs v ((-1 : E) ^ ((eN J).val + (eN I).val)) = 1 by
        rw [map_pow, normAbs_neg, map_one, one_pow], one_mul]
    let rowIdx : Fin (n.choose p - 1) → Fin (n.choose p) := fun a ↦ eN.symm ((eN J).succAbove a)
    let colIdx : Fin (n.choose p - 1) → Fin (n.choose p) := fun b ↦ eN.symm ((eN I).succAbove b)
    have hrow_inj : Function.Injective rowIdx :=
      eN.symm.injective.comp Fin.succAbove_right_injective
    have hcol_inj : Function.Injective colIdx :=
      eN.symm.injective.comp Fin.succAbove_right_injective
    have hrow_img : Finset.univ.image rowIdx = Finset.univ.erase J := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true, rowIdx]
      constructor
      · rintro ⟨a, rfl⟩ h
        exact Fin.succAbove_ne (eN J) a (by simpa using congrArg eN h)
      · intro hx
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (fun h ↦ hx (eN.injective h))
        exact ⟨a, by simp [ha]⟩
    have hcol_img : Finset.univ.image colIdx = Finset.univ.erase I := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true, colIdx]
      constructor
      · rintro ⟨b, rfl⟩ h
        exact Fin.succAbove_ne (eN I) b (by simpa using congrArg eN h)
      · intro hx
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (fun h ↦ hx (eN.injective h))
        exact ⟨b, by simp [hb]⟩
    let B : ℝ := (∏ I' ∈ Finset.univ.erase I,
        twistedLocalHeight (extForms L p) (extWeights w p) Q v (MU I')) *
      Q ^ (∑ J' ∈ Finset.univ.erase J, extWeights w p v J')
    have hB_nn : 0 ≤ B := mul_nonneg
      (Finset.prod_nonneg fun I' _ ↦ twistedLocalHeight_nonneg hQ.le _ _)
      (Real.rpow_nonneg hQ.le _)
    have hperm : ∀ σ : Equiv.Perm (Fin (n.choose p - 1)),
        normAbs v (∏ b : Fin (n.choose p - 1),
          (Mv'.submatrix (eN J).succAbove (eN I).succAbove) (σ b) b) ≤ B := fun σ ↦ by
      have hprod_I : ∏ b : Fin (n.choose p - 1),
            twistedLocalHeight (extForms L p) (extWeights w p) Q v (MU (colIdx b)) =
          ∏ I' ∈ Finset.univ.erase I,
            twistedLocalHeight (extForms L p) (extWeights w p) Q v (MU I') := by
        rw [← hcol_img, Finset.prod_image (fun _ _ _ _ h ↦ hcol_inj h)]
      have hsum_J : ∑ b : Fin (n.choose p - 1), extWeights w p v (rowIdx (σ b)) =
          ∑ J' ∈ Finset.univ.erase J, extWeights w p v J' := by
        rw [Equiv.sum_comp σ (fun a ↦ extWeights w p v (rowIdx a)), ← hrow_img,
          Finset.sum_image (fun _ _ _ _ h ↦ hrow_inj h)]
      have hmul : normAbs v (∏ b : Fin (n.choose p - 1),
            (Mv'.submatrix (eN J).succAbove (eN I).succAbove) (σ b) b) *
          Q ^ (-(∑ J' ∈ Finset.univ.erase J, extWeights w p v J')) ≤
          ∏ I' ∈ Finset.univ.erase I,
            twistedLocalHeight (extForms L p) (extWeights w p) Q v (MU I') := by
        rw [map_prod, ← hsum_J, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hQ,
          ← Finset.prod_mul_distrib, ← hprod_I]
        exact Finset.prod_le_prod₀
          (fun b _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) fun b _ ↦ by
            have hentry : (Mv'.submatrix (eN J).succAbove (eN I).succAbove) (σ b) b =
                extForms L p v (rowIdx (σ b)) ⬝ᵥ MU (colIdx b) := by
              simp [Mv', Mv, rowIdx, colIdx, extForms, Matrix.mul_apply, dotProduct]
            rw [hentry, twistedLocalHeight_def]
            exact le_ciSup
              (f := fun k ↦ normAbs v (extForms L p v k ⬝ᵥ MU (colIdx b)) *
                Q ^ (-extWeights w p v k))
              (Set.finite_range _).bddAbove (rowIdx (σ b))
      calc normAbs v (∏ b : Fin (n.choose p - 1),
              (Mv'.submatrix (eN J).succAbove (eN I).succAbove) (σ b) b)
          = normAbs v (∏ b : Fin (n.choose p - 1),
              (Mv'.submatrix (eN J).succAbove (eN I).succAbove) (σ b) b) *
              Q ^ (-(∑ J' ∈ Finset.univ.erase J, extWeights w p v J')) *
              Q ^ (∑ J' ∈ Finset.univ.erase J, extWeights w p v J') := by
            rw [mul_assoc, ← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ B := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hQ.le _)
    have hdet := normAbs_det_le_archFactor_mul v
      (Mv'.submatrix (eN J).succAbove (eN I).succAbove) hB_nn hperm
    have hsplit : (∑ J' ∈ Finset.univ.erase J, extWeights w p v J') + extWeights w p v J =
        ∑ J' : Fin (n.choose p), extWeights w p v J' := by
      rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ J)]
    calc normAbs v (Mv'.submatrix (eN J).succAbove (eN I).succAbove).det *
            Q ^ (extWeights w p v J)
        ≤ archFactor (E := E) ((n.choose p - 1).factorial : ℝ) v * B *
            Q ^ (extWeights w p v J) :=
          mul_le_mul_of_nonneg_right hdet (Real.rpow_nonneg hQ.le _)
      _ = archFactor (E := E) ((n.choose p - 1).factorial : ℝ) v *
            Q ^ (∑ J' : Fin (n.choose p), extWeights w p v J') *
            ∏ I' ∈ Finset.univ.erase I,
              twistedLocalHeight (extForms L p) (extWeights w p) Q v (MU I') := by
          dsimp only [B]; rw [mul_assoc, mul_assoc, ← Real.rpow_add hQ, hsplit]; ring
  have hfinMUdet := hasFiniteMulSupport_normAbs hMUunit.ne_zero
  have hfinNeg : HasFiniteSupport (fun v i ↦ -extWeights w p v i) :=
    (hasFiniteSupport_extWeights hw p).subset fun v hv h0 ↦ hv (by
      funext i; have hi : extWeights w p v i = 0 := congrFun h0 i; simp [hi])
  have hfinDual := hasFiniteMulSupport_twistedLocalHeight (Q := Q)
    (linearIndependent_extDualForms hL p) (finite_range_extDualForms hLfin p) hfinNeg hξ_ne
  have hfinWsum : HasFiniteSupport (fun v : Place E ↦
      ∑ J' : Fin (n.choose p), extWeights w p v J') :=
    (hasFiniteSupport_extWeights hw p).subset fun v hv h0 ↦ hv (by simp [h0])
  have hfinQw : HasFiniteMulSupport (fun v : Place E ↦
      Q ^ (∑ J' : Fin (n.choose p), extWeights w p v J')) :=
    hfinWsum.subset fun v hv h0 ↦ hv (by simp [h0])
  have hfinExt : ∀ I' ∈ Finset.univ.erase I,
      HasFiniteMulSupport (fun v : Place E ↦
        twistedLocalHeight (extForms L p) (extWeights w p) Q v (MU I')) :=
    fun I' _ ↦ hasFiniteMulSupport_twistedLocalHeight (linearIndependent_extForms hL p)
      (finite_range_extForms hLfin p) (hasFiniteSupport_extWeights hw p) (hMU_ne I')
  have hglobal := finprod_le_finprod₀ (hasFiniteMulSupport_mul_fun hfinMUdet hfinDual)
    (fun v ↦ mul_nonneg (normAbs_nonneg _ _) (twistedLocalHeight_nonneg hQ.le _ _))
    (hasFiniteMulSupport_mul_fun
      (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor _) hfinQw)
      (hasFiniteMulSupport_finset_prod _ _ hfinExt)) hloc
  rw [finprod_mul_distrib hfinMUdet hfinDual, finprod_normAbs_eq_one hMUunit.ne_zero, one_mul,
    ← twistedHeight_of_ne_zero hξ_ne,
    finprod_mul_distrib (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor _) hfinQw)
      (hasFiniteMulSupport_finset_prod _ _ hfinExt),
    finprod_mul_distrib (hasFiniteMulSupport_archFactor _) hfinQw,
    finprod_archFactor (Nat.cast_pos.mpr (Nat.factorial_pos _)),
    ← Real.rpow_finsum_of_pos hQ hfinWsum, finsum_extWeights hp1 hw, hw_sum, mul_zero,
    Real.rpow_zero, mul_one, finprod_finset_prod _ _ hfinExt] at hglobal
  exact hglobal.trans_eq (congrArg _ (Finset.prod_congr rfl fun I' _ ↦
    (twistedHeight_of_ne_zero (hMU_ne I')).symm))

/-- Lower bound for any twisted system whose inverse matrices have integer entries in
`{-1, 0, 1}`: `1 ≤ N * Q ^ B * H(x)`. -/
theorem one_le_mul_twistedHeight_of_inv_int_le_one {N : ℕ} (hN : 0 < N)
    {L : Place E → Fin N → Fin N → E} (hL : ∀ v, LinearIndependent E (L v))
    (hLfin : (Set.range L).Finite)
    (hLinv : ∀ v, ∃ A : Matrix (Fin N) (Fin N) ℤ,
      (Matrix.of (L v))⁻¹ = A.map (Int.castRingHom E) ∧ ∀ i j, |(A i j : ℝ)| ≤ 1)
    {c : Place E → Fin N → ℝ} (hc : HasFiniteSupport c)
    {B : ℝ} (hB : ∑ᶠ v : Place E, (⨆ i : Fin N, c v i) ≤ B)
    {Q : ℝ} (hQ1 : 1 ≤ Q) {x : Fin N → E} (hx : x ≠ 0) :
    1 ≤ (N : ℝ) * Q ^ B * twistedHeight L c Q x := by
  have hQ : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hloc : ∀ v : Place E,
      twistedLocalHeight (coordForms E N) 0 1 v x ≤
        archFactor (E := E) (N : ℝ) v * Q ^ (⨆ i : Fin N, c v i) *
          twistedLocalHeight L c Q v x := fun v ↦ by
    rw [twistedLocalHeight_coordForms_zero]
    refine ciSup_le fun j ↦ ?_
    obtain ⟨A, hAeq, hA1⟩ := hLinv v
    have hLv_unit : IsUnit (Matrix.of (L v)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp (hL v))
    have hx_eq : x j = ∑ i : Fin N, (A j i : E) * (L v i ⬝ᵥ x) := by
      have h1 : ((Matrix.of (L v))⁻¹ *ᵥ (Matrix.of (L v) *ᵥ x)) j = x j := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLv_unit, Matrix.one_mulVec]
      rw [← h1, hAeq]; simp [mulVec, dotProduct]
    rw [hx_eq]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        normAbs v ((A j i : E) * (L v i ⬝ᵥ x)) ≤
          Q ^ (⨆ k : Fin N, c v k) * twistedLocalHeight L c Q v x := fun i _ ↦ by
      rw [map_mul]
      have hci := Real.rpow_le_rpow_of_exponent_le hQ1
        (le_ciSup (f := fun k ↦ c v k) (Set.finite_range _).bddAbove i)
      have hli : normAbs v (L v i ⬝ᵥ x) * Q ^ (-c v i) ≤ twistedLocalHeight L c Q v x := by
        rw [twistedLocalHeight_def]
        exact le_ciSup (f := fun k ↦ normAbs v (L v k ⬝ᵥ x) * Q ^ (-c v k))
          (Set.finite_range _).bddAbove i
      calc normAbs v (A j i : E) * normAbs v (L v i ⬝ᵥ x)
          ≤ 1 * normAbs v (L v i ⬝ᵥ x) :=
            mul_le_mul_of_nonneg_right (normAbs_intCast_le_one v (hA1 j i)) (normAbs_nonneg _ _)
        _ = Q ^ (c v i) * (normAbs v (L v i ⬝ᵥ x) * Q ^ (-c v i)) := by
            rw [one_mul, mul_comm (Q ^ _), mul_assoc, ← Real.rpow_add hQ, neg_add_cancel,
              Real.rpow_zero, mul_one]
        _ ≤ Q ^ (⨆ k : Fin N, c v k) * twistedLocalHeight L c Q v x :=
            mul_le_mul hci hli (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
              (Real.rpow_nonneg hQ.le _)
    simpa [Fintype.card_fin, max_eq_right hN1, mul_assoc] using
      normAbs_sum_le_archFactor_mul v Finset.univ
        (fun i : Fin N ↦ (A j i : E) * (L v i ⬝ᵥ x))
        (mul_nonneg (Real.rpow_nonneg hQ.le _) (twistedLocalHeight_nonneg hQ.le _ _)) hterm
  have hfinSup : HasFiniteSupport (fun v : Place E ↦ ⨆ i : Fin N, c v i) :=
    hc.subset fun v hv h0 ↦ hv (by simp [h0])
  have hfinQ : HasFiniteMulSupport (fun v : Place E ↦ Q ^ (⨆ i : Fin N, c v i)) :=
    hfinSup.subset fun v hv h0 ↦ hv (by simp [h0])
  have hfinCoord : HasFiniteMulSupport (fun v : Place E ↦
      twistedLocalHeight (coordForms E N) 0 1 v x) := by
    simp_rw [twistedLocalHeight_coordForms_zero]; exact hasFiniteMulSupport_iSup_normAbs hx
  have hfinH := hasFiniteMulSupport_twistedLocalHeight (Q := Q) hL hLfin hc hx
  have hglobal := finprod_le_finprod₀ hfinCoord
    (fun v ↦ twistedLocalHeight_nonneg zero_le_one _ _)
    (hasFiniteMulSupport_mul_fun
      (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor (N : ℝ)) hfinQ) hfinH) hloc
  rw [← twistedHeight_of_ne_zero (L := coordForms E N) (c := 0) (Q := 1) hx,
    twistedHeight_coordForms_zero (Q := 1) hx,
    finprod_mul_distrib
      (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor _) hfinQ) hfinH,
    finprod_mul_distrib (hasFiniteMulSupport_archFactor _) hfinQ,
    finprod_archFactor (Nat.cast_pos.mpr hN), ← Real.rpow_finsum_of_pos hQ hfinSup,
    ← twistedHeight_of_ne_zero hx] at hglobal
  calc (1 : ℝ) ≤ Height.mulHeight x ^ ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) :=
        Real.one_le_rpow (Height.one_le_mulHeight x) (by positivity)
    _ ≤ (N : ℝ) * Q ^ (∑ᶠ v : Place E, ⨆ i : Fin N, c v i) *
          twistedHeight L c Q x := hglobal
    _ ≤ (N : ℝ) * Q ^ B * twistedHeight L c Q x := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 hB) (by positivity))
        (twistedHeight_nonneg hQ.le _)

/-- Duality lower bound: if `ξ ⬝ᵥ b ≠ 0`, then `1 ≤ N * H_dual(ξ) * H_ext(b)`. -/
theorem one_le_mul_dual_mul_primal_of_dotProduct_ne_zero {n p : ℕ} (hpn : p < n)
    {L : Place E → Fin n → Fin n → E} (hL : ∀ v, LinearIndependent E (L v))
    (hLfin : (Set.range L).Finite) {w : Place E → Fin n → ℝ} (hw : HasFiniteSupport w)
    {Q : ℝ} (hQ : 0 < Q) {ξ b : Fin (n.choose p) → E} (hdot : ξ ⬝ᵥ b ≠ 0) :
    1 ≤ (n.choose p : ℝ) *
      twistedHeight (extDualForms L p) (fun v i ↦ -extWeights w p v i) Q ξ *
      twistedHeight (extForms L p) (extWeights w p) Q b := by
  have hNpos : 0 < n.choose p := Nat.choose_pos hpn.le
  have hN1 : (1 : ℝ) ≤ (n.choose p : ℝ) := by exact_mod_cast hNpos
  have hξ_ne : ξ ≠ 0 := fun h ↦ hdot (by simp [h])
  have hb_ne : b ≠ 0 := fun h ↦ hdot (by simp [h])
  have hloc : ∀ v : Place E,
      normAbs v (ξ ⬝ᵥ b) ≤ archFactor (E := E) (n.choose p : ℝ) v *
        twistedLocalHeight (extDualForms L p) (fun v i ↦ -extWeights w p v i) Q v ξ *
        twistedLocalHeight (extForms L p) (extWeights w p) Q v b := fun v ↦ by
    have hLv : IsUnit (Matrix.of (L v)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp (hL v))
    have hpair : ξ ⬝ᵥ b = ∑ i : Fin (n.choose p),
        (extDualForms L p v i ⬝ᵥ ξ) * (extForms L p v i ⬝ᵥ b) := by
      have hid : (Matrix.of (extDualForms L p v))ᵀ * Matrix.of (extForms L p v) = 1 := by
        change ((extPowMatrix (p := p) (Matrix.of (L v))⁻¹)ᵀ)ᵀ *
            extPowMatrix (p := p) (Matrix.of (L v)) = 1
        rw [Matrix.transpose_transpose, ← extPowMatrix_mul, Matrix.nonsing_inv_mul _ hLv,
          extPowMatrix_one]
      have h1 : ∑ i : Fin (n.choose p),
            (extDualForms L p v i ⬝ᵥ ξ) * (extForms L p v i ⬝ᵥ b) =
          ξ ⬝ᵥ ((Matrix.of (extDualForms L p v))ᵀ *ᵥ
            (Matrix.of (extForms L p v) *ᵥ b)) := by
        calc ∑ i : Fin (n.choose p),
              (extDualForms L p v i ⬝ᵥ ξ) * (extForms L p v i ⬝ᵥ b)
            = ∑ i, ∑ j, ∑ k,
                (extDualForms L p v i j * ξ j) * (extForms L p v i k * b k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [dotProduct]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum ..
          _ = ∑ j, ∑ i, ∑ k,
                ξ j * (extDualForms L p v i j * (extForms L p v i k * b k)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ξ ⬝ᵥ ((Matrix.of (extDualForms L p v))ᵀ *ᵥ
                (Matrix.of (extForms L p v) *ᵥ b)) := by
              simp only [dotProduct, mulVec, Matrix.transpose_apply, Matrix.of_apply,
                Finset.mul_sum]
      rw [h1, Matrix.mulVec_mulVec, hid, Matrix.one_mulVec]
    rw [hpair]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (n.choose p))),
        normAbs v ((extDualForms L p v i ⬝ᵥ ξ) * (extForms L p v i ⬝ᵥ b)) ≤
          twistedLocalHeight (extDualForms L p) (fun v i ↦ -extWeights w p v i) Q v ξ *
          twistedLocalHeight (extForms L p) (extWeights w p) Q v b := fun i _ ↦ by
      rw [map_mul]
      have h1 : normAbs v (extDualForms L p v i ⬝ᵥ ξ) * Q ^ (extWeights w p v i) ≤
          twistedLocalHeight (extDualForms L p) (fun v i ↦ -extWeights w p v i) Q v ξ := by
        rw [twistedLocalHeight_def]
        simpa [neg_neg] using le_ciSup (f := fun k ↦ normAbs v (extDualForms L p v k ⬝ᵥ ξ) *
          Q ^ (-(-extWeights w p v k))) (Set.finite_range _).bddAbove i
      have h2 : normAbs v (extForms L p v i ⬝ᵥ b) * Q ^ (-extWeights w p v i) ≤
          twistedLocalHeight (extForms L p) (extWeights w p) Q v b := by
        rw [twistedLocalHeight_def]
        exact le_ciSup (f := fun k ↦ normAbs v (extForms L p v k ⬝ᵥ b) *
          Q ^ (-extWeights w p v k)) (Set.finite_range _).bddAbove i
      have heq :
          normAbs v (extDualForms L p v i ⬝ᵥ ξ) * normAbs v (extForms L p v i ⬝ᵥ b) =
          (normAbs v (extDualForms L p v i ⬝ᵥ ξ) * Q ^ (extWeights w p v i)) *
            (normAbs v (extForms L p v i ⬝ᵥ b) * Q ^ (-extWeights w p v i)) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, mul_one]
      rw [heq]
      exact mul_le_mul h1 h2
        (mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _))
        (twistedLocalHeight_nonneg hQ.le _ _)
    simpa [Fintype.card_fin, max_eq_right hN1, mul_assoc] using
      normAbs_sum_le_archFactor_mul v Finset.univ
        (fun i ↦ (extDualForms L p v i ⬝ᵥ ξ) * (extForms L p v i ⬝ᵥ b))
        (mul_nonneg (twistedLocalHeight_nonneg hQ.le _ _) (twistedLocalHeight_nonneg hQ.le _ _))
        hterm
  have hfinNeg : HasFiniteSupport (fun v i ↦ -extWeights w p v i) :=
    (hasFiniteSupport_extWeights hw p).subset fun v hv h0 ↦ hv (by
      funext i; have hi : extWeights w p v i = 0 := congrFun h0 i; simp [hi])
  have hfinD := hasFiniteMulSupport_twistedLocalHeight (Q := Q)
    (linearIndependent_extDualForms hL p) (finite_range_extDualForms hLfin p) hfinNeg hξ_ne
  have hfinP := hasFiniteMulSupport_twistedLocalHeight (Q := Q)
    (linearIndependent_extForms hL p) (finite_range_extForms hLfin p)
    (hasFiniteSupport_extWeights hw p) hb_ne
  have hglobal := finprod_le_finprod₀ (hasFiniteMulSupport_normAbs hdot)
    (fun v ↦ normAbs_nonneg _ _)
    (hasFiniteMulSupport_mul_fun
      (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor (n.choose p : ℝ)) hfinD)
      hfinP) hloc
  rwa [finprod_normAbs_eq_one hdot,
    finprod_mul_distrib
      (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor _) hfinD) hfinP,
    finprod_mul_distrib (hasFiniteMulSupport_archFactor _) hfinD,
    finprod_archFactor (Nat.cast_pos.mpr hNpos),
    ← twistedHeight_of_ne_zero hξ_ne, ← twistedHeight_of_ne_zero hb_ne] at hglobal

/-- Liouville comparison for an integer vector `b` vanishing on the zero-set `Z` of `z`:
`H_ext(b) ≤ (N * N!) * (N * H_coord(z)) ^ ((n + 1) * N) * H_ext(z)`. -/
theorem twistedHeight_ext_intVec_le {n p : ℕ} (hn : 0 < n) (hpn : p < n)
    {L : Place E → Fin n → Fin n → E}
    (hL_fixed : ∀ v, ∃ k : Fin (n + 1),
      Matrix.of (L v) = (essFixedMatrix hn k).map (Int.castRingHom E))
    {w : Place E → Fin n → ℝ} (hw : HasFiniteSupport w) {Q : ℝ} (hQ : 0 < Q)
    {z : Fin (n.choose p) → E} (hz : z ≠ 0)
    (Z : Finset (Fin ((n + 1) * n.choose p)))
    (hZ_def : ∀ idx : Fin ((n + 1) * n.choose p),
      idx ∈ Z ↔ (fun j ↦ (essExtRows hn p idx j : E)) ⬝ᵥ z = 0)
    {b : Fin (n.choose p) → ℤ} (hb_orth : ∀ idx ∈ Z, essExtRows hn p idx ⬝ᵥ b = 0)
    (hb_bd : ∀ j, |(b j : ℝ)| ≤ ((n.choose p).factorial : ℝ))
    (hb_ne : (fun j ↦ (b j : E)) ≠ 0) :
    let N := n.choose p
    let Hz := Height.mulHeight z ^ ((1 : ℝ) / (Module.finrank ℚ E : ℝ))
    twistedHeight (extForms L p) (extWeights w p) Q (fun j ↦ (b j : E)) ≤
      ((N * N.factorial : ℕ) : ℝ) * ((N : ℝ) * Hz) ^ ((n + 1) * N) *
        twistedHeight (extForms L p) (extWeights w p) Q z := by
  classical
  intro N Hz
  have hNpos : 0 < N := Nat.choose_pos hpn.le
  let _ : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
  have hNNf1 : (1 : ℝ) ≤ ((N * N.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hNpos (Nat.factorial_pos N)
  have hL : ∀ v, LinearIndependent E (L v) := fun v ↦ by
    obtain ⟨k, hk⟩ := hL_fixed v
    refine Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr ?_)
    change IsUnit (Matrix.of (L v)).det
    rw [hk, show (essFixedMatrix hn k).map (Int.castRingHom E) =
      (Int.castRingHom E).mapMatrix (essFixedMatrix hn k) from rfl, ← RingHom.map_det]
    exact (isUnit_det_essFixedMatrix hn k).map (Int.castRingHom E)
  have hLfin : (Set.range L).Finite := by
    refine ((Set.finite_univ (α := Fin (n + 1))).image
      (fun k : Fin (n + 1) ↦ fun i j ↦ ((essFixedMatrix hn k i j : ℤ) : E))).subset ?_
    rintro _ ⟨v, rfl⟩
    obtain ⟨k, hk⟩ := hL_fixed v
    exact ⟨k, Set.mem_univ k, by funext i j; simpa using (congrFun (congrFun hk i) j).symm⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, z j₀ ≠ 0 := Function.ne_iff.mp hz
  let z' : Fin N → E := (z j₀)⁻¹ • z
  have hz'_ne : z' ≠ 0 := smul_ne_zero (inv_ne_zero hj₀) hz
  have hz'_j0 : z' j₀ = 1 := by simp [z', inv_mul_cancel₀ hj₀]
  have hHz'_eq : twistedHeight (extForms L p) (extWeights w p) Q z' =
      twistedHeight (extForms L p) (extWeights w p) Q z :=
    twistedHeight_smul (inv_ne_zero hj₀) z
  have hMHz'_eq : Height.mulHeight z' = Height.mulHeight z :=
    Height.mulHeight_smul_eq_mulHeight z (inv_ne_zero hj₀)
  let Zc : Finset (Fin ((n + 1) * N)) := Finset.univ \ Z
  let r : Fin ((n + 1) * N) → E := fun idx ↦ (fun j ↦ (essExtRows hn p idx j : E)) ⬝ᵥ z'
  have hr_ne : ∀ idx ∈ Zc, r idx ≠ 0 := fun idx hidx h0 ↦ by
    apply (Finset.mem_sdiff.mp hidx).2
    rw [hZ_def]
    have hsm : r idx = (z j₀)⁻¹ * ((fun j ↦ (essExtRows hn p idx j : E)) ⬝ᵥ z) := by
      simp [r, z', dotProduct_smul]
    rw [hsm, mul_eq_zero] at h0
    exact h0.resolve_left (inv_ne_zero hj₀)
  have hloc : ∀ v : Place E,
      twistedLocalHeight (extForms L p) (extWeights w p) Q v (fun j ↦ (b j : E)) ≤
        archFactor (E := E) ((N * N.factorial : ℕ) : ℝ) v *
          (∏ idx ∈ Zc, max 1 (normAbs v (r idx))⁻¹) *
          twistedLocalHeight (extForms L p) (extWeights w p) Q v z' := fun v ↦ by
    obtain ⟨k, hk⟩ := hL_fixed v
    rw [twistedLocalHeight_def]
    refine ciSup_le fun i ↦ ?_
    let idx : Fin ((n + 1) * N) := finProdFinEquiv (k, i)
    have hrow_eq : extForms L p v i = fun j ↦ (essExtRows hn p idx j : E) := by
      funext j
      rw [extForms_def, hk, extPowMatrix_map, Matrix.map_apply, Int.coe_castRingHom,
        essExtRows_apply]
      simp [idx]
    by_cases hmem : idx ∈ Z
    · have h0 : extForms L p v i ⬝ᵥ (fun j ↦ (b j : E)) = 0 := by
        rw [hrow_eq]; simpa [dotProduct] using congrArg (Int.cast : ℤ → E) (hb_orth idx hmem)
      rw [h0, map_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (archFactor_nonneg (by positivity) v)
        (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)))
        (twistedLocalHeight_nonneg hQ.le _ _)
    · have hZc_mem : idx ∈ Zc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩
      have hdot_int :
          |((essExtRows hn p idx ⬝ᵥ b : ℤ) : ℝ)| ≤ ((N * N.factorial : ℕ) : ℝ) := by
        rw [dotProduct, Int.cast_sum]
        calc |∑ j : Fin N, ((essExtRows hn p idx j * b j : ℤ) : ℝ)|
            ≤ ∑ j : Fin N, |((essExtRows hn p idx j * b j : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin N, (N.factorial : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              rw [Int.cast_mul, abs_mul]
              exact (mul_le_mul (abs_essExtRows_le_one hn p idx j) (hb_bd j) (abs_nonneg _)
                zero_le_one).trans_eq (one_mul _)
          _ = ((N * N.factorial : ℕ) : ℝ) := by simp [Nat.cast_mul]
      have hb_norm : normAbs v (extForms L p v i ⬝ᵥ (fun j ↦ (b j : E))) ≤
          archFactor (E := E) ((N * N.factorial : ℕ) : ℝ) v := by
        have heq : extForms L p v i ⬝ᵥ (fun j ↦ (b j : E)) =
            ((essExtRows hn p idx ⬝ᵥ b : ℤ) : E) := by rw [hrow_eq]; simp [dotProduct]
        rw [heq]
        refine (normAbs_intCast_le_archFactor v _).trans ?_
        cases v with
        | inl _ => exact le_rfl
        | inr _ => exact Real.rpow_le_rpow (by positivity) (max_le hNNf1 hdot_int) (by positivity)
      have hrinv_le : (normAbs v (r idx))⁻¹ ≤
          ∏ idx' ∈ Zc, max 1 (normAbs v (r idx'))⁻¹ := by
        refine (le_max_right 1 _).trans ?_
        rw [← Finset.mul_prod_erase _ _ hZc_mem]
        exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _))
          ((by simp : (1 : ℝ) = ∏ _idx' ∈ Zc.erase idx, (1 : ℝ)).trans_le
            (Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun _ _ ↦ le_max_left _ _))
      have hz'_le : normAbs v (r idx) * Q ^ (-extWeights w p v i) ≤
          twistedLocalHeight (extForms L p) (extWeights w p) Q v z' := by
        rw [show r idx = extForms L p v i ⬝ᵥ z' by rw [hrow_eq], twistedLocalHeight_def]
        exact le_ciSup (f := fun k ↦ normAbs v (extForms L p v k ⬝ᵥ z') *
          Q ^ (-extWeights w p v k)) (Set.finite_range _).bddAbove i
      have hrpos : 0 < normAbs v (r idx) := normAbs_pos v (hr_ne idx hZc_mem)
      calc normAbs v (extForms L p v i ⬝ᵥ (fun j ↦ (b j : E))) * Q ^ (-extWeights w p v i)
          = normAbs v (extForms L p v i ⬝ᵥ (fun j ↦ (b j : E))) * (normAbs v (r idx))⁻¹ *
              (normAbs v (r idx) * Q ^ (-extWeights w p v i)) := by field_simp [hrpos.ne']
        _ ≤ archFactor (E := E) ((N * N.factorial : ℕ) : ℝ) v *
              (∏ idx' ∈ Zc, max 1 (normAbs v (r idx'))⁻¹) *
              twistedLocalHeight (extForms L p) (extWeights w p) Q v z' :=
            mul_le_mul (mul_le_mul hb_norm hrinv_le (inv_nonneg.mpr hrpos.le)
              (archFactor_nonneg (by positivity) v)) hz'_le
              (mul_nonneg hrpos.le (Real.rpow_nonneg hQ.le _))
              (mul_nonneg (archFactor_nonneg (by positivity) v)
                (Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)))
  have hfin_r : ∀ idx ∈ Zc,
      HasFiniteMulSupport (fun v : Place E ↦ max 1 (normAbs v (r idx))⁻¹) :=
    fun idx hidx ↦ (hasFiniteMulSupport_normAbs (hr_ne idx hidx)).subset fun v hv h ↦
      hv (by beta_reduce at h ⊢; simp [h])
  have hr_global : ∀ idx ∈ Zc,
      ∏ᶠ v : Place E, max 1 (normAbs v (r idx))⁻¹ ≤ (N : ℝ) * Hz := fun idx hidx ↦ by
    rw [finprod_max_one_inv_eq (hr_ne idx hidx), show Hz =
        Height.mulHeight z' ^ ((1 : ℝ) / (Module.finrank ℚ E : ℝ)) by rw [hMHz'_eq],
      ← twistedHeight_coordForms_zero (Q := 1) hz'_ne, twistedHeight_of_ne_zero hz'_ne]
    have hfin1 : HasFiniteMulSupport (fun v : Place E ↦ max 1 (normAbs v (r idx))) :=
      (hasFiniteMulSupport_normAbs (hr_ne idx hidx)).subset fun v hv h ↦
        hv (by beta_reduce at h ⊢; simp [h])
    have hfin2 : HasFiniteMulSupport (fun v : Place E ↦
        twistedLocalHeight (coordForms E N) 0 1 v z') := by
      simp_rw [twistedLocalHeight_coordForms_zero]; exact hasFiniteMulSupport_iSup_normAbs hz'_ne
    have hpt : ∀ v : Place E, max 1 (normAbs v (r idx)) ≤
        archFactor (E := E) (N : ℝ) v *
          twistedLocalHeight (coordForms E N) 0 1 v z' := fun v ↦ by
      rw [twistedLocalHeight_coordForms_zero]
      have h1_le : 1 ≤ ⨆ j : Fin N, normAbs v (z' j) :=
        (by rw [hz'_j0, map_one] : (1 : ℝ) = normAbs v (z' j₀)).trans_le
          (le_ciSup (f := fun j ↦ normAbs v (z' j)) (Set.finite_range _).bddAbove j₀)
      refine max_le (one_le_mul_of_one_le_of_one_le (one_le_archFactor hN1 v) h1_le) ?_
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          normAbs v ((essExtRows hn p idx j : E) * z' j) ≤ ⨆ k : Fin N, normAbs v (z' k) :=
        fun j _ ↦ by
          rw [map_mul]
          exact (mul_le_mul_of_nonneg_right
            (normAbs_intCast_le_one v (abs_essExtRows_le_one hn p idx j))
            (normAbs_nonneg _ _)).trans (by
              rw [one_mul]
              exact le_ciSup (f := fun k ↦ normAbs v (z' k)) (Set.finite_range _).bddAbove j)
      simpa [r, dotProduct, Fintype.card_fin, max_eq_right hN1] using
        normAbs_sum_le_archFactor_mul v Finset.univ
          (fun j : Fin N ↦ (essExtRows hn p idx j : E) * z' j) (le_trans zero_le_one h1_le) hterm
    have hg := finprod_le_finprod₀ hfin1
      (fun v ↦ le_trans zero_le_one (le_max_left _ _))
      (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor (N : ℝ)) hfin2) hpt
    rwa [finprod_mul_distrib (hasFiniteMulSupport_archFactor (N : ℝ)) hfin2,
      finprod_archFactor (Nat.cast_pos.mpr hNpos)] at hg
  have hfinB := hasFiniteMulSupport_twistedLocalHeight (Q := Q)
    (linearIndependent_extForms hL p) (finite_range_extForms hLfin p)
    (hasFiniteSupport_extWeights hw p) hb_ne
  have hfinZ' := hasFiniteMulSupport_twistedLocalHeight (Q := Q)
    (linearIndependent_extForms hL p) (finite_range_extForms hLfin p)
    (hasFiniteSupport_extWeights hw p) hz'_ne
  have hfinProdR := hasFiniteMulSupport_finset_prod Zc _ hfin_r
  have hglobal := finprod_le_finprod₀ hfinB
    (fun v ↦ twistedLocalHeight_nonneg hQ.le _ _)
    (hasFiniteMulSupport_mul_fun
      (hasFiniteMulSupport_mul_fun
        (hasFiniteMulSupport_archFactor ((N * N.factorial : ℕ) : ℝ)) hfinProdR) hfinZ') hloc
  rw [finprod_mul_distrib
      (hasFiniteMulSupport_mul_fun (hasFiniteMulSupport_archFactor _) hfinProdR) hfinZ',
    finprod_mul_distrib (hasFiniteMulSupport_archFactor _) hfinProdR,
    finprod_archFactor (Nat.cast_pos.mpr (Nat.mul_pos hNpos (Nat.factorial_pos N))),
    finprod_finset_prod Zc _ hfin_r, ← twistedHeight_of_ne_zero hz'_ne, hHz'_eq] at hglobal
  rw [twistedHeight_of_ne_zero hb_ne]
  refine hglobal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (twistedHeight_nonneg hQ.le _))
  have hbase1 : 1 ≤ (N : ℝ) * Hz := one_le_mul_of_one_le_of_one_le hN1
    (Real.one_le_rpow (Height.one_le_mulHeight z) (by positivity))
  have hcardZc : Zc.card ≤ (n + 1) * N := by
    simpa using Finset.card_le_card (Finset.subset_univ (s := Zc))
  calc ∏ idx ∈ Zc, ∏ᶠ v : Place E, max 1 (normAbs v (r idx))⁻¹
      ≤ ∏ _idx ∈ Zc, ((N : ℝ) * Hz) := Finset.prod_le_prod₀
        (fun idx _ ↦ finprod_nonneg fun v ↦ le_trans zero_le_one (le_max_left _ _)) hr_global
    _ = ((N : ℝ) * Hz) ^ Zc.card := by simp
    _ ≤ ((N : ℝ) * Hz) ^ ((n + 1) * N) := pow_le_pow_right₀ hbase1 hcardZc

end ExteriorHeightBounds

end TauCeti
