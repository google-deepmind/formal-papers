/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssSpecialization
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.Height.Twisted.Basic
public import TauCeti.NumberTheory.Height.Twisted.Determinant
public import TauCeti.NumberTheory.Height.Twisted.Infimum
public import TauCeti.NumberTheory.NumberField.Global.Places.Extension

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic

/-!
# Place pullback, twisted determinants, and absolute successive infima

This module develops extension invariance for twisted heights on `K ^ n`, defines the
determinant-weight normalization `twistedDelta` and the absolute successive infima
`absSuccessiveInf` over finite extensions of `K`, and proves the sharp lower bound
`twistedDelta / n! ≤ ∏ j, twistedHeight (v j)` for any linearly independent family `v`.
-/

public noncomputable section

open Finset Function IsDedekindDomain Matrix Module NumberField
open TauCeti TauCeti.GlobalNumberFields
open scoped NumberField AdicCompletionExtension

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti

section PlacePullback

variable (K E : Type*) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]

/-- Restriction of a place of `E` to the base number field `K`. -/
def placeComap (u : Place E) : Place K :=
  match u with
  | Sum.inl w => Sum.inl (w.under (𝓞 K))
  | Sum.inr w => Sum.inr (w.comap (algebraMap K E))

/-- The local completion degree `[E_u : K_v]` for a place `u` of `E` lying over `v = placeComap u`.
-/
def placeLocalDeg (u : Place E) : ℕ :=
  match u with
  | Sum.inl w =>
      have _ : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ w⟩
      Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion E)
  | Sum.inr w =>
      (w.comap (algebraMap K E)).inertiaDeg w

omit [NumberField K] [NumberField E] in
@[simp]
theorem placeComap_inl (w : HeightOneSpectrum (𝓞 E)) :
    placeComap K E (Sum.inl w) = Sum.inl (w.under (𝓞 K)) := by
  rfl

omit [NumberField K] [NumberField E] in
@[simp]
theorem placeComap_inr (w : InfinitePlace E) :
    placeComap K E (Sum.inr w) = Sum.inr (w.comap (algebraMap K E)) := by
  rfl

@[simp]
theorem placeLocalDeg_inl (w : HeightOneSpectrum (𝓞 E)) :
    have _ : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ w⟩
    placeLocalDeg K E (Sum.inl w) =
      Module.finrank ((w.under (𝓞 K)).adicCompletion K) (w.adicCompletion E) := by
  rfl

@[simp]
theorem placeLocalDeg_inr (w : InfinitePlace E) :
    placeLocalDeg K E (Sum.inr w) = (w.comap (algebraMap K E)).inertiaDeg w := by
  rfl

theorem placeLocalDeg_pos (u : Place E) : 0 < placeLocalDeg K E u := by
  cases u with
  | inl w =>
    have _ : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ w⟩
    rw [placeLocalDeg_inl]
    exact Module.finrank_pos
  | inr w =>
    rw [placeLocalDeg_inr]
    have _ : w.LiesOver (w.comap (algebraMap K E)) := InfinitePlace.liesOver_iff_comap_eq.mpr rfl
    rw [InfinitePlace.inertiaDeg_eq_finrank]
    exact Module.finrank_pos

/-- The degree-normalized absolute value at `u : Place E` evaluated on `algebraMap K E x` equals
the `(localDeg u / [E : K])`-th power of the degree-normalized absolute value at `placeComap u`. -/
theorem normAbs_algebraMap (u : Place E) (x : K) :
    normAbs u (algebraMap K E x) =
      normAbs (placeComap K E u) x ^
        ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) := by
  have hKpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hKEpos : (0 : ℝ) < (Module.finrank K E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hEeq : (Module.finrank ℚ E : ℝ) =
      (Module.finrank ℚ K : ℝ) * (Module.finrank K E : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K E).symm
  have hexp :
      ((placeLocalDeg K E u : ℝ) * (1 / (Module.finrank ℚ E : ℝ))) =
        (1 / (Module.finrank ℚ K : ℝ)) *
          ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) := by
    rw [hEeq]
    field_simp [hKpos.ne', hKEpos.ne']
  cases u with
  | inl w =>
    have _ : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ w⟩
    rw [normAbs_apply, normalizedAbsValue_inl_algebraMap (w.under (𝓞 K)) w x,
      ← Real.rpow_natCast, ← Real.rpow_mul (normalizedAbsValue_nonneg _ _),
      placeComap_inl, placeLocalDeg_inl, normAbs_apply,
      ← Real.rpow_mul (normalizedAbsValue_nonneg _ _)]
    congr 1
  | inr w =>
    have _ : w.LiesOver (w.comap (algebraMap K E)) := InfinitePlace.liesOver_iff_comap_eq.mpr rfl
    rw [normAbs_apply, normalizedAbsValue_inr_algebraMap (w.comap (algebraMap K E)) w x,
      ← Real.rpow_natCast, ← Real.rpow_mul (normalizedAbsValue_nonneg _ _),
      placeComap_inr, placeLocalDeg_inr, InfinitePlace.inertiaDeg_eq_finrank,
      normAbs_apply, ← Real.rpow_mul (normalizedAbsValue_nonneg _ _)]
    congr 1
    have hdeg := hexp
    rw [placeLocalDeg_inr, InfinitePlace.inertiaDeg_eq_finrank] at hdeg
    exact hdeg

omit [NumberField K] in
/-- Every place of `K` has finitely many places of `E` lying over it. -/
theorem finite_fiber_placeComap (v : Place K) :
    ({u : Place E | placeComap K E u = v}).Finite := by
  cases v with
  | inl p =>
    have hsub : {u : Place E | placeComap K E u = Sum.inl p} ⊆
        Sum.inl '' {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.LiesOver p.asIdeal} := by
      rintro (w | w) hw
      · simp only [Set.mem_ofPred_eq, placeComap_inl, Sum.inl.injEq] at hw
        exact ⟨w, ⟨by rw [← hw, HeightOneSpectrum.under_asIdeal]⟩, rfl⟩
      · simp [placeComap_inr] at hw
    have hfin : ({w : HeightOneSpectrum (𝓞 E) | w.asIdeal.LiesOver p.asIdeal}).Finite :=
      Set.finite_coe_iff.mp (inferInstance : Finite {w : HeightOneSpectrum (𝓞 E) //
        w.asIdeal.LiesOver p.asIdeal})
    exact (hfin.image Sum.inl).subset hsub
  | inr w =>
    have hsub : {u : Place E | placeComap K E u = Sum.inr w} ⊆
        Sum.inr '' (Set.univ : Set (InfinitePlace E)) := by
      rintro (u | u) hu
      · simp [placeComap_inl] at hu
      · exact ⟨u, Set.mem_univ u, rfl⟩
    exact ((Set.finite_univ).image Sum.inr).subset hsub

/-- Over each place `v` of `K`, the normalized local degrees `(localDeg u / [E : K])` sum to `1`.
-/
theorem finsum_placeLocalDeg_div_eq_one (v : Place K) :
    ∑ᶠ u : {u : Place E // placeComap K E u = v},
        ((placeLocalDeg K E u.val : ℝ) / (Module.finrank K E : ℝ)) = 1 := by
  classical
  have hKEpos : (0 : ℝ) < (Module.finrank K E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  cases v with
  | inl p =>
    let e : {u : Place E // placeComap K E u = Sum.inl p} ≃
        {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver p.asIdeal} :=
      { toFun := fun u ↦ match u with
          | ⟨Sum.inl w, hw⟩ =>
              ⟨w, ⟨by
                have h := Sum.inl.inj hw
                rw [← h, HeightOneSpectrum.under_asIdeal]⟩⟩
          | ⟨Sum.inr w, hw⟩ => absurd hw (by simp [placeComap_inr])
        invFun := fun w ↦ ⟨Sum.inl w.val, by
          simp only [placeComap_inl, Sum.inl.injEq]
          exact HeightOneSpectrum.asIdeal_injective w.property.over.symm⟩
        left_inv := fun u ↦ match u with
          | ⟨Sum.inl w, _⟩ => rfl
          | ⟨Sum.inr w, hw⟩ => absurd hw (by simp [placeComap_inr])
        right_inv := fun _ ↦ rfl }
    let _ : Fintype {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver p.asIdeal} :=
      Fintype.ofFinite _
    rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, ← Finset.sum_div]
    have hnum : (∑ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver p.asIdeal},
        (placeLocalDeg K E (e.symm w).val : ℝ)) = (Module.finrank K E : ℝ) := by
      have hnat : ∑ w : {w : HeightOneSpectrum (𝓞 E) // w.asIdeal.LiesOver p.asIdeal},
          placeLocalDeg K E (e.symm w).val = Module.finrank K E := by
        rw [← p.sum_finrank_adicCompletion_of_finite (K := K) (B := 𝓞 E) (L := E)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hunder : w.val.under (𝓞 K) = p :=
          HeightOneSpectrum.asIdeal_injective w.property.over.symm
        change placeLocalDeg K E (Sum.inl w.val) = _
        have _ : w.val.asIdeal.LiesOver (w.val.under (𝓞 K)).asIdeal :=
          ⟨HeightOneSpectrum.under_asIdeal _ w.val⟩
        rw [placeLocalDeg_inl]
        have hsub : ∀ q : HeightOneSpectrum (𝓞 K), (hq : w.val.under (𝓞 K) = q) →
            ∀ (_ : w.val.asIdeal.LiesOver q.asIdeal),
            Module.finrank ((w.val.under (𝓞 K)).adicCompletion K) (w.val.adicCompletion E) =
              Module.finrank (q.adicCompletion K) (w.val.adicCompletion E) := by
          intro q hq _
          cases hq
          rfl
        exact hsub p hunder w.property
      exact_mod_cast hnat
    rw [hnum, div_self hKEpos.ne']
  | inr w₀ =>
    let e : {u : Place E // placeComap K E u = Sum.inr w₀} ≃
        {w : InfinitePlace E // w.LiesOver w₀} :=
      { toFun := fun u ↦ match u with
          | ⟨Sum.inl w, hw⟩ => absurd hw (by simp [placeComap_inl])
          | ⟨Sum.inr w, hw⟩ =>
              ⟨w, InfinitePlace.liesOver_iff_comap_eq.mpr (Sum.inr.inj hw)⟩
        invFun := fun w ↦ ⟨Sum.inr w.val, by
          simp only [placeComap_inr, Sum.inr.injEq]
          exact InfinitePlace.liesOver_iff_comap_eq.mp w.property⟩
        left_inv := fun u ↦ match u with
          | ⟨Sum.inl w, hw⟩ => absurd hw (by simp [placeComap_inl])
          | ⟨Sum.inr w, _⟩ => rfl
        right_inv := fun _ ↦ rfl }
    rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, ← Finset.sum_div]
    have hnum : (∑ w : {w : InfinitePlace E // w.LiesOver w₀},
        (placeLocalDeg K E (e.symm w).val : ℝ)) = (Module.finrank K E : ℝ) := by
      have hnat : ∑ w : {w : InfinitePlace E // w.LiesOver w₀},
          placeLocalDeg K E (e.symm w).val = Module.finrank K E := by
        calc ∑ w : {w : InfinitePlace E // w.LiesOver w₀},
              placeLocalDeg K E (e.symm w).val
            = ∑ w : {w : InfinitePlace E // w.LiesOver w₀}, w₀.inertiaDeg w.val := by
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                have hcomap : w.val.comap (algebraMap K E) = w₀ :=
                  InfinitePlace.liesOver_iff_comap_eq.mp w.property
                simp only [e, Equiv.coe_fn_symm_mk, placeLocalDeg_inr, hcomap]
          _ = ∑ w ∈ w₀.placesOver E, w₀.inertiaDeg w := by
                exact Finset.sum_set_coe (f := fun w ↦ w₀.inertiaDeg w) (w₀.placesOver E)
          _ = Module.finrank K E := InfinitePlace.sum_inertiaDeg_eq_finrank K E w₀
      exact_mod_cast hnat
    rw [hnum, div_self hKEpos.ne']

/-- Fiberwise product of `(a ^ (localDeg u / [E : K]))` over places `u ∣ v` equals `a` for `0 < a`.
-/
theorem finprod_rpow_placeLocalDeg_eq (v : Place K) {a : ℝ} (ha : 0 < a) :
    ∏ᶠ u : {u : Place E // placeComap K E u = v},
        a ^ ((placeLocalDeg K E u.val : ℝ) / (Module.finrank K E : ℝ)) = a := by
  have hfin : Finite {u : Place E // placeComap K E u = v} :=
    Set.finite_coe_iff.mpr (finite_fiber_placeComap K E v)
  let _ : Fintype {u : Place E // placeComap K E u = v} := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype, ← Real.rpow_sum_of_pos ha,
    ← finsum_eq_sum_of_fintype, finsum_placeLocalDeg_div_eq_one K E v, Real.rpow_one]

/-- Pullback of linear-form systems from `K` to an extension `E / K`. -/
def pullbackForms {n : ℕ} (L : Place K → Fin n → Fin n → K) :
    Place E → Fin n → Fin n → E :=
  fun u i j ↦ algebraMap K E (L (placeComap K E u) i j)

/-- Pullback of twisted-height weights from `K` to an extension `E / K`. -/
def pullbackWeights {n : ℕ} (c : Place K → Fin n → ℝ) : Place E → Fin n → ℝ :=
  fun u i ↦ ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) * c (placeComap K E u) i

omit [NumberField K] [NumberField E] in
theorem pullbackForms_def {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (u : Place E) (i j : Fin n) :
    pullbackForms K E L u i j = algebraMap K E (L (placeComap K E u) i j) := by
  rfl

theorem pullbackWeights_def {n : ℕ} (c : Place K → Fin n → ℝ) (u : Place E) (i : Fin n) :
    pullbackWeights K E c u i =
      ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) * c (placeComap K E u) i := by
  rfl

theorem hasFiniteSupport_pullbackWeights {n : ℕ} {c : Place K → Fin n → ℝ}
    (hc : HasFiniteSupport c) : HasFiniteSupport (pullbackWeights K E c) := by
  have hsub : Function.support (pullbackWeights K E c) ⊆
      ⋃ v ∈ Function.support c, {u : Place E | placeComap K E u = v} := by
    intro u hu
    rw [Function.mem_support] at hu
    refine Set.mem_biUnion ?_ rfl
    rw [Function.mem_support]
    intro h0
    apply hu
    ext i
    simp [pullbackWeights_def, h0]
  exact (hc.biUnion fun v _ ↦ finite_fiber_placeComap K E v).subset hsub

theorem linearIndependent_pullbackForms {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (u : Place E) :
    LinearIndependent E (pullbackForms K E L u) := by
  have hunit : IsUnit (Matrix.of (L (placeComap K E u))) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L (placeComap K E u)))).mp
      (hL (placeComap K E u))
  have hdet : (Matrix.of (L (placeComap K E u))).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hmat : Matrix.of (pullbackForms K E L u) =
      (algebraMap K E).mapMatrix (Matrix.of (L (placeComap K E u))) := by
    ext i j
    simp [pullbackForms_def]
  have hunitE : IsUnit (Matrix.of (pullbackForms K E L u)) := by
    rw [Matrix.isUnit_iff_isUnit_det, hmat, ← RingHom.map_det]
    exact Ne.isUnit ((map_ne_zero (algebraMap K E)).mpr hdet)
  exact (Matrix.linearIndependent_row_iff_isUnit
    (A := Matrix.of (pullbackForms K E L u))).mpr hunitE

omit [NumberField K] [NumberField E] in
theorem finite_range_pullbackForms {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hLfin : (Set.range L).Finite) :
    (Set.range (pullbackForms K E L)).Finite := by
  let f : (Fin n → Fin n → K) → (Fin n → Fin n → E) := fun M i j ↦ algebraMap K E (M i j)
  refine (hLfin.image f).subset ?_
  rintro _ ⟨u, rfl⟩
  exact ⟨L (placeComap K E u), Set.mem_range_self _, rfl⟩

/-- Pulling back linear forms preserves `deltaL`. -/
theorem deltaL_pullback {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLfin : (Set.range L).Finite) :
    deltaL (fun u ↦ Matrix.of (pullbackForms K E L u)) =
      deltaL (fun v ↦ Matrix.of (L v)) := by
  have hunitE : ∀ u, IsUnit (Matrix.of (pullbackForms K E L u)) := fun u ↦
    (Matrix.linearIndependent_row_iff_isUnit
      (A := Matrix.of (pullbackForms K E L u))).mp (linearIndependent_pullbackForms K E hL u)
  have hLfinM : (Set.range fun u ↦ Matrix.of (pullbackForms K E L u)).Finite := by
    rw [show (fun u ↦ Matrix.of (pullbackForms K E L u)) = Matrix.of ∘ pullbackForms K E L from rfl,
      Set.range_comp]
    exact (finite_range_pullbackForms K E hLfin).image Matrix.of
  have hfin : HasFiniteMulSupport
      (fun u : Place E ↦ normAbs u (Matrix.of (pullbackForms K E L u)).det) :=
    hasFiniteMulSupport_normAbs_det hunitE hLfinM
  rw [deltaL_def, deltaL_def, ← TauCeti.finprod_fiberwise (placeComap K E) _ hfin]
  refine finprod_congr fun v ↦ ?_
  have hunitv : IsUnit (Matrix.of (L v)) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mp (hL v)
  have hdetv : (Matrix.of (L v)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunitv).ne_zero
  have hcongr : ∀ u : {u : Place E // placeComap K E u = v},
      normAbs u.val (Matrix.of (pullbackForms K E L u.val)).det =
        normAbs v (Matrix.of (L v)).det ^
          ((placeLocalDeg K E u.val : ℝ) / (Module.finrank K E : ℝ)) := by
    intro u
    have hmat : Matrix.of (pullbackForms K E L u.val) =
        (algebraMap K E).mapMatrix (Matrix.of (L v)) := by
      ext i j
      simp [pullbackForms_def, u.property]
    rw [hmat, ← RingHom.map_det, normAbs_algebraMap, u.property]
  simp_rw [hcongr]
  exact finprod_rpow_placeLocalDeg_eq K E v (normAbs_pos v hdetv)

/-- Pulling back weights preserves their global sum. -/
theorem finsum_pullbackWeights {n : ℕ} {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c) :
    ∑ᶠ u : Place E, ∑ i : Fin n, pullbackWeights K E c u i =
      ∑ᶠ v : Place K, ∑ i : Fin n, c v i := by
  have hfin : HasFiniteSupport fun u : Place E ↦ ∑ i : Fin n, pullbackWeights K E c u i :=
    (hasFiniteSupport_pullbackWeights K E hc).subset fun u hu h0 ↦ hu (by simp [h0])
  rw [← TauCeti.finsum_fiberwise (placeComap K E) _ hfin]
  refine finsum_congr fun v ↦ ?_
  have hfinF : Finite {u : Place E // placeComap K E u = v} :=
    Set.finite_coe_iff.mpr (finite_fiber_placeComap K E v)
  let _ : Fintype {u : Place E // placeComap K E u = v} := Fintype.ofFinite _
  have hrew : ∀ u : {u : Place E // placeComap K E u = v},
      (∑ i : Fin n, pullbackWeights K E c u.val i) =
        ((placeLocalDeg K E u.val : ℝ) / (Module.finrank K E : ℝ)) * (∑ i : Fin n, c v i) := by
    intro u
    simp only [pullbackWeights_def, u.property, Finset.mul_sum]
  simp_rw [hrew]
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
    finsum_placeLocalDeg_div_eq_one K E v, one_mul]

/-- Pulling back weights preserves their global `ℓ¹`-norm. -/
theorem finsum_abs_pullbackWeights {n : ℕ} {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c) :
    ∑ᶠ u : Place E, ∑ i : Fin n, |pullbackWeights K E c u i| =
      ∑ᶠ v : Place K, ∑ i : Fin n, |c v i| := by
  have hfin : HasFiniteSupport fun u : Place E ↦ ∑ i : Fin n, |pullbackWeights K E c u i| :=
    (hasFiniteSupport_pullbackWeights K E hc).subset fun u hu h0 ↦ hu (by simp [h0])
  rw [← TauCeti.finsum_fiberwise (placeComap K E) _ hfin]
  refine finsum_congr fun v ↦ ?_
  have hfinF : Finite {u : Place E // placeComap K E u = v} :=
    Set.finite_coe_iff.mpr (finite_fiber_placeComap K E v)
  let _ : Fintype {u : Place E // placeComap K E u = v} := Fintype.ofFinite _
  have hrew : ∀ u : {u : Place E // placeComap K E u = v},
      (∑ i : Fin n, |pullbackWeights K E c u.val i|) =
        ((placeLocalDeg K E u.val : ℝ) / (Module.finrank K E : ℝ)) * (∑ i : Fin n, |c v i|) := by
    intro u
    have hnn : 0 ≤ (placeLocalDeg K E u.val : ℝ) / (Module.finrank K E : ℝ) := by positivity
    simp only [pullbackWeights_def, u.property, abs_mul, abs_of_nonneg hnn, Finset.mul_sum]
  simp_rw [hrew]
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
    finsum_placeLocalDeg_div_eq_one K E v, one_mul]

/-- Local twisted height under field extension raises to `(localDeg u / [E : K])`. -/
theorem twistedLocalHeight_pullback {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q) (u : Place E) (x : Fin n → K) :
    twistedLocalHeight (pullbackForms K E L) (pullbackWeights K E c) Q u
        (algebraMap K E ∘ x) =
      twistedLocalHeight L c Q (placeComap K E u) x ^
        ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) := by
  have hpos : 0 < (placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ) :=
    div_pos (Nat.cast_pos.mpr (placeLocalDeg_pos K E u)) (Nat.cast_pos.mpr Module.finrank_pos)
  rw [twistedLocalHeight_def, twistedLocalHeight_def]
  have hdot : ∀ i : Fin n,
      pullbackForms K E L u i ⬝ᵥ (algebraMap K E ∘ x) =
        algebraMap K E (L (placeComap K E u) i ⬝ᵥ x) := by
    intro i
    simp only [dotProduct, pullbackForms_def, Function.comp_apply, map_sum, map_mul]
  have hterm : ∀ i : Fin n,
      normAbs u (pullbackForms K E L u i ⬝ᵥ (algebraMap K E ∘ x)) *
          Q ^ (-pullbackWeights K E c u i) =
        (normAbs (placeComap K E u) (L (placeComap K E u) i ⬝ᵥ x) *
          Q ^ (-c (placeComap K E u) i)) ^
          ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) := by
    intro i
    rw [hdot i, normAbs_algebraMap, pullbackWeights_def,
      Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _),
      ← Real.rpow_mul hQ.le]
    congr 2
    ring
  simp_rw [hterm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow hpos.ne']
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    set f : Fin n → ℝ := fun i ↦
      normAbs (placeComap K E u) (L (placeComap K E u) i ⬝ᵥ x) * Q ^ (-c (placeComap K E u) i)
    have hf_nn : ∀ i, 0 ≤ f i := fun i ↦
      mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)
    have hsup_nn : 0 ≤ ⨆ i, f i := Real.iSup_nonneg hf_nn
    set α : ℝ := (placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun i ↦ Real.rpow_le_rpow (hf_nn i)
        (le_ciSup (Set.finite_range f).bddAbove i) hpos.le
    · rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hsup_nn _)
        (Real.iSup_nonneg fun i ↦ Real.rpow_nonneg (hf_nn i) _) (inv_pos.mpr hpos),
        ← Real.rpow_mul hsup_nn, mul_inv_cancel₀ hpos.ne', Real.rpow_one]
      refine ciSup_le fun i ↦ ?_
      have hi := le_ciSup (Set.finite_range fun j ↦ f j ^ α).bddAbove i
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hf_nn i) _) hi (inv_pos.mpr hpos).le
      rwa [← Real.rpow_mul (hf_nn i), mul_inv_cancel₀ hpos.ne', Real.rpow_one] at h1

/-- **Extension invariance of twisted height**: pulling back `(L, c)` to any finite extension
`E / K` leaves the twisted height of every `K`-vector unchanged. -/
theorem twistedHeight_pullback {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLfin : (Set.range L).Finite)
    {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c) {Q : ℝ} (hQ : 0 < Q)
    (x : Fin n → K) :
    twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (algebraMap K E ∘ x) =
      twistedHeight L c Q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : algebraMap K E ∘ (0 : Fin n → K) = 0 := by ext i; simp
    rw [h0, twistedHeight_zero, twistedHeight_zero]
  · have hxE : algebraMap K E ∘ x ≠ 0 := by
      intro h
      apply hx
      ext i
      exact (map_eq_zero_iff _ (algebraMap K E).injective).mp (congrFun h i)
    have hfinE : HasFiniteMulSupport (fun u : Place E ↦
        twistedLocalHeight (pullbackForms K E L) (pullbackWeights K E c) Q u
          (algebraMap K E ∘ x)) :=
      hasFiniteMulSupport_twistedLocalHeight (linearIndependent_pullbackForms K E hL)
        (finite_range_pullbackForms K E hLfin) (hasFiniteSupport_pullbackWeights K E hc) hxE
    rw [twistedHeight_of_ne_zero hxE, twistedHeight_of_ne_zero hx,
      ← TauCeti.finprod_fiberwise (placeComap K E) _ hfinE]
    refine finprod_congr fun v ↦ ?_
    have hcongr : ∀ u : {u : Place E // placeComap K E u = v},
        twistedLocalHeight (pullbackForms K E L) (pullbackWeights K E c) Q u.val
            (algebraMap K E ∘ x) =
          twistedLocalHeight L c Q v x ^
            ((placeLocalDeg K E u.val : ℝ) / (Module.finrank K E : ℝ)) := by
      intro u
      rw [twistedLocalHeight_pullback K E L c hQ u.val x, u.property]
    simp_rw [hcongr]
    exact finprod_rpow_placeLocalDeg_eq K E v (twistedLocalHeight_pos hQ (hL v) hx)

end PlacePullback

section Tower

variable (K E F : Type*) [Field K] [NumberField K] [Field E] [NumberField E]
  [Field F] [NumberField F] [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]

omit [NumberField K] [NumberField E] [NumberField F] in
theorem placeComap_trans (u : Place F) :
    placeComap K E (placeComap E F u) = placeComap K F u := by
  cases u with
  | inl w =>
    simp only [placeComap_inl, Sum.inl.injEq]
    apply HeightOneSpectrum.asIdeal_injective
    simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_under]
  | inr w =>
    simp only [placeComap_inr, Sum.inr.injEq]
    ext x
    simp [InfinitePlace.comap_apply, IsScalarTower.algebraMap_apply K E F]

theorem placeLocalDeg_trans (u : Place F) :
    placeLocalDeg K E (placeComap E F u) * placeLocalDeg E F u = placeLocalDeg K F u := by
  have hKpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  cases u with
  | inl w =>
    set pE := w.under (𝓞 E)
    set pK := pE.under (𝓞 K)
    have hpK : w.under (𝓞 K) = pK := by
      apply HeightOneSpectrum.asIdeal_injective
      simp [pK, pE, HeightOneSpectrum.under_asIdeal]
    obtain ⟨x, hx0, hx1⟩ : ∃ x : K, x ≠ 0 ∧ normAbs (Sum.inl pK) x ≠ 1 := by
      obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot pK.ne_bot
      refine ⟨(a : K), by simpa using ha_ne, ?_⟩
      have hlt : NumberField.HeightOneSpectrum.adicAbv K pK (a : K) < 1 := by
        rw [← FinitePlace.norm_embedding]
        exact (FinitePlace.norm_lt_one_iff_mem K pK a).mpr ha_mem
      have hlt' : normAbs (Sum.inl pK) (a : K) < 1 := by
        rw [normAbs_inl]
        exact Real.rpow_lt_one (apply_nonneg _ _) hlt (by positivity)
      exact hlt'.ne
    have hA := normAbs_algebraMap K F (Sum.inl w) x
    have hB := normAbs_algebraMap E F (Sum.inl w) (algebraMap K E x)
    have hC := normAbs_algebraMap K E (Sum.inl pE) x
    rw [IsScalarTower.algebraMap_apply K E F x] at hA
    rw [placeComap_inl, hC, ← Real.rpow_mul (normAbs_nonneg _ _)] at hB
    rw [hB, placeComap_inl, placeComap_inl, hpK] at hA
    have hbase_pos : 0 < normAbs (Sum.inl pK) x := normAbs_pos _ hx0
    have hexp := (Real.rpow_right_inj hbase_pos hx1).mp hA
    have hmul : (Module.finrank K F : ℝ) =
        (Module.finrank K E : ℝ) * (Module.finrank E F : ℝ) := by
      exact_mod_cast (Module.finrank_mul_finrank K E F).symm
    have hKE : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hEF : (Module.finrank E F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [hmul] at hexp
    have hreal : (placeLocalDeg K E (Sum.inl pE) : ℝ) * (placeLocalDeg E F (Sum.inl w) : ℝ) =
        (placeLocalDeg K F (Sum.inl w) : ℝ) := by
      field_simp [hKE, hEF] at hexp
      linarith
    exact_mod_cast hreal
  | inr w =>
    set wE := w.comap (algebraMap E F)
    set wK := wE.comap (algebraMap K E)
    have hwK : w.comap (algebraMap K F) = wK := by
      ext x
      simp [wK, wE, InfinitePlace.comap_apply, IsScalarTower.algebraMap_apply K E F]
    have h2pos : (0 : ℝ) < normAbs (Sum.inr wK) (2 : K) := normAbs_pos _ two_ne_zero
    have h2ne1 : normAbs (Sum.inr wK) (2 : K) ≠ 1 := by
      have hw2 : wK (2 : K) = 2 := by
        rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
        norm_num
      rw [normAbs_inr, hw2]
      have hgt : (1 : ℝ) < (2 : ℝ) ^ ((wK.mult : ℝ) / (Module.finrank ℚ K : ℝ)) :=
        Real.one_lt_rpow one_lt_two (div_pos (Nat.cast_pos.mpr wK.mult_pos) hKpos)
      exact hgt.ne'
    have hA := normAbs_algebraMap K F (Sum.inr w) (2 : K)
    have hB := normAbs_algebraMap E F (Sum.inr w) (algebraMap K E (2 : K))
    have hC := normAbs_algebraMap K E (Sum.inr wE) (2 : K)
    rw [IsScalarTower.algebraMap_apply K E F (2 : K)] at hA
    rw [placeComap_inr, hC, ← Real.rpow_mul (normAbs_nonneg _ _)] at hB
    rw [hB, placeComap_inr, placeComap_inr, hwK] at hA
    have hexp := (Real.rpow_right_inj h2pos h2ne1).mp hA
    have hmul : (Module.finrank K F : ℝ) =
        (Module.finrank K E : ℝ) * (Module.finrank E F : ℝ) := by
      exact_mod_cast (Module.finrank_mul_finrank K E F).symm
    have hKE : (Module.finrank K E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hEF : (Module.finrank E F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [hmul] at hexp
    have hreal : (placeLocalDeg K E (Sum.inr wE) : ℝ) * (placeLocalDeg E F (Sum.inr w) : ℝ) =
        (placeLocalDeg K F (Sum.inr w) : ℝ) := by
      field_simp [hKE, hEF] at hexp
      linarith
    exact_mod_cast hreal

omit [NumberField K] [NumberField E] [NumberField F] in
theorem pullbackForms_trans {n : ℕ} (L : Place K → Fin n → Fin n → K) :
    pullbackForms E F (pullbackForms K E L) = pullbackForms K F L := by
  ext u i j
  simp only [pullbackForms_def, placeComap_trans K E F u, ← IsScalarTower.algebraMap_apply K E F]

theorem pullbackWeights_trans {n : ℕ} (c : Place K → Fin n → ℝ) :
    pullbackWeights E F (pullbackWeights K E c) = pullbackWeights K F c := by
  ext u i
  simp only [pullbackWeights_def, placeComap_trans K E F u]
  have hdeg : (placeLocalDeg K F u : ℝ) =
      (placeLocalDeg K E (placeComap E F u) : ℝ) * (placeLocalDeg E F u : ℝ) := by
    exact_mod_cast (placeLocalDeg_trans K E F u).symm
  have hfin : (Module.finrank K F : ℝ) =
      (Module.finrank K E : ℝ) * (Module.finrank E F : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank K E F).symm
  rw [hdeg, hfin]
  ring

end Tower

section DeterminantAndInfimum

variable {K : Type*} [Field K] [NumberField K]

/-- The determinant-weight normalization `Δ_{L, c, Q} = Δ_L * Q ^ (-∑_v ∑_i c v i)`. -/
def twistedDelta {n : ℕ} (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
    (Q : ℝ) : ℝ :=
  deltaL (fun v ↦ Matrix.of (L v)) * Q ^ (-(∑ᶠ v : Place K, ∑ i : Fin n, c v i))

theorem twistedDelta_def {n : ℕ} (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
    (Q : ℝ) :
    twistedDelta L c Q =
      deltaL (fun v ↦ Matrix.of (L v)) * Q ^ (-(∑ᶠ v : Place K, ∑ i : Fin n, c v i)) := by
  rfl

theorem twistedDelta_pos {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q) :
    0 < twistedDelta L c Q := by
  rw [twistedDelta_def]
  have hunit : ∀ v, IsUnit (Matrix.of (L v)) := fun v ↦
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mp (hL v)
  exact mul_pos (deltaL_pos hunit) (Real.rpow_pos_of_pos hQ _)

theorem twistedDelta_pullback {E : Type*} [Field E] [NumberField E] [Algebra K E] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c) (Q : ℝ) :
    twistedDelta (pullbackForms K E L) (pullbackWeights K E c) Q = twistedDelta L c Q := by
  rw [twistedDelta_def, twistedDelta_def, deltaL_pullback K E hL hLfin,
    finsum_pullbackWeights K E hc]

private theorem abv_det_le_of_forall_perm_nonarch {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {abv : AbsoluteValue R ℝ} (habv : IsNonarchimedean abv)
    {B : ℝ} (hA : ∀ σ : Equiv.Perm (Fin n), ∏ j, abv (A (σ j) j) ≤ B) :
    abv A.det ≤ B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim A.det 0, map_zero]
    exact (Finset.prod_nonneg fun _ _ ↦ abv.nonneg _).trans (hA 1)
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ :=
    habv.finset_image_add_of_nonempty _ (Finset.univ_nonempty (α := Equiv.Perm (Fin n)))
  refine hσ.trans ?_
  rw [abv.map_units_int_smul, abv.map_prod]
  exact hA σ

/-- **Absolute determinant lower bound**: for any linearly independent `x 0, …, x (n - 1) ∈ K ^ n`,
`Δ_{L, c, Q} ≤ n! * ∏ j, twistedHeight L c Q (x j)`, independent of `[K : ℚ]`. -/
theorem twistedDelta_le_factorial_mul_prod_twistedHeight {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {x : Fin n → Fin n → K} (hx : LinearIndependent K x) :
    twistedDelta L c Q ≤ (n.factorial : ℝ) * ∏ j : Fin n, twistedHeight L c Q (x j) := by
  classical
  have hLunit : ∀ v, IsUnit (Matrix.of (L v)) := fun v ↦
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of (L v))).mp (hL v)
  have hXunit : IsUnit (Matrix.of x) :=
    (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of x)).mp hx
  have hXdet : (Matrix.of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hXunit).ne_zero
  have hxne : ∀ j : Fin n, x j ≠ 0 := fun j ↦ hx.ne_zero j
  have hKpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  let fac : Place K → ℝ := fun v ↦
    match v with
    | Sum.inl _ => 1
    | Sum.inr w => (n.factorial : ℝ) ^ ((w.mult : ℝ) / (Module.finrank ℚ K : ℝ))
  have hloc : ∀ v : Place K,
      normAbs v (Matrix.of (L v)).det * normAbs v (Matrix.of x).det *
          Q ^ (-(∑ i : Fin n, c v i)) ≤
        fac v * ∏ j : Fin n, twistedLocalHeight L c Q v (x j) := by
    intro v
    let M : Matrix (Fin n) (Fin n) K := Matrix.of (L v) * (Matrix.of x)ᵀ
    have hMdet : M.det = (Matrix.of (L v)).det * (Matrix.of x).det := by
      dsimp only [M]; rw [Matrix.det_mul, Matrix.det_transpose]
    have hMentry : ∀ i j : Fin n, M i j = L v i ⬝ᵥ x j := fun i j ↦ by
      simp [M, Matrix.mul_apply, dotProduct]
    let B : ℝ := (∏ j : Fin n, twistedLocalHeight L c Q v (x j)) * Q ^ (∑ i : Fin n, c v i)
    have hB_nn : 0 ≤ B :=
      mul_nonneg (Finset.prod_nonneg fun j _ ↦ twistedLocalHeight_nonneg hQ.le _ _)
        (Real.rpow_nonneg hQ.le _)
    have hperm : ∀ σ : Equiv.Perm (Fin n), normAbs v (∏ j : Fin n, M (σ j) j) ≤ B := by
      intro σ
      have h1 : normAbs v (∏ j : Fin n, M (σ j) j) * Q ^ (-(∑ i : Fin n, c v i)) ≤
          ∏ j : Fin n, twistedLocalHeight L c Q v (x j) := by
        have hsumc : ∑ i : Fin n, c v i = ∑ j : Fin n, c v (σ j) :=
          (Equiv.sum_comp σ (fun i ↦ c v i)).symm
        rw [map_prod, hsumc, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hQ,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod_of_nonneg_of_le
          (fun j _ ↦ mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _)) fun j _ ↦ ?_
        rw [hMentry, twistedLocalHeight_def]
        exact le_ciSup (f := fun i ↦ normAbs v (L v i ⬝ᵥ x j) * Q ^ (-c v i))
          (Set.finite_range _).bddAbove (σ j)
      calc normAbs v (∏ j : Fin n, M (σ j) j)
          = (normAbs v (∏ j : Fin n, M (σ j) j) * Q ^ (-(∑ i : Fin n, c v i))) *
              Q ^ (∑ i : Fin n, c v i) := by
              rw [mul_assoc, ← Real.rpow_add hQ, neg_add_cancel, Real.rpow_zero, mul_one]
        _ ≤ B := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hQ.le _)
    have hdet_le : normAbs v M.det ≤ fac v * B := by
      cases v with
      | inl p =>
        simp only [fac, one_mul]
        let abv := NumberField.HeightOneSpectrum.adicAbv K p
        have hna_abv : IsNonarchimedean abv := by
          intro a b
          simpa only [abv, ← FinitePlace.norm_embedding, ← FinitePlace.mk_apply] using
            (FinitePlace.mk p).add_le a b
        have hbound : ∀ σ : Equiv.Perm (Fin n),
            ∏ j : Fin n, abv (M (σ j) j) ≤ B ^ Module.finrank ℚ K := by
          intro σ
          rw [← map_prod]
          have hpow := pow_le_pow_left₀ (normAbs_nonneg _ _) (hperm σ) (Module.finrank ℚ K)
          simpa only [abv, normAbs_pow_finrank, normalizedAbsValue_inl] using hpow
        have habv_det := abv_det_le_of_forall_perm_nonarch M hna_abv hbound
        rw [normAbs_inl]
        have h1 : abv M.det ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) ≤
            (B ^ Module.finrank ℚ K) ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) :=
          Real.rpow_le_rpow (apply_nonneg _ _) habv_det (by positivity)
        rw [one_div, Real.pow_rpow_inv_natCast hB_nn Module.finrank_pos.ne'] at h1
        simpa only [abv, one_div] using h1
      | inr w =>
        simp only [fac]
        set α : ℝ := (w.mult : ℝ) / (Module.finrank ℚ K : ℝ)
        have hα : 0 < α := div_pos (Nat.cast_pos.mpr w.mult_pos) hKpos
        have hbound : ∀ σ : Equiv.Perm (Fin n),
            ∏ j : Fin n, w.val (M (σ j) j) ≤ B ^ α⁻¹ := by
          intro σ
          rw [← map_prod]
          have h1 := Real.rpow_le_rpow (normAbs_nonneg _ _) (hperm σ) (inv_nonneg.mpr hα.le)
          rw [normAbs_inr, ← Real.rpow_mul (apply_nonneg w _),
            mul_inv_cancel₀ hα.ne', Real.rpow_one] at h1
          exact h1
        have hdetw : w.val M.det ≤ (n.factorial : ℝ) * B ^ α⁻¹ := by
          simpa [Fintype.card_fin] using
            Matrix.abv_det_le_factorial_mul_of_forall_perm M w.val hbound
        rw [normAbs_inr]
        calc (w.val M.det) ^ α
            ≤ ((n.factorial : ℝ) * B ^ α⁻¹) ^ α :=
              Real.rpow_le_rpow (apply_nonneg w.val _) hdetw hα.le
          _ = (n.factorial : ℝ) ^ α * (B ^ α⁻¹) ^ α :=
              Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hB_nn _)
          _ = (n.factorial : ℝ) ^ α * B := by
              rw [← Real.rpow_mul hB_nn, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    rw [← map_mul, ← hMdet]
    calc normAbs v M.det * Q ^ (-(∑ i : Fin n, c v i))
        ≤ (fac v * B) * Q ^ (-(∑ i : Fin n, c v i)) :=
          mul_le_mul_of_nonneg_right hdet_le (Real.rpow_nonneg hQ.le _)
      _ = fac v * ∏ j : Fin n, twistedLocalHeight L c Q v (x j) := by
          simp only [B, mul_assoc]
          rw [← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, mul_one]
  -- Assemble the global product over all places via finite multiplicative supports.
  have hLfinM : (Set.range fun v ↦ Matrix.of (L v)).Finite := by
    rw [show (fun v ↦ Matrix.of (L v)) = Matrix.of ∘ L from rfl, Set.range_comp]
    exact hLfin.image Matrix.of
  have hfinL : HasFiniteMulSupport (fun v : Place K ↦ normAbs v (Matrix.of (L v)).det) :=
    hasFiniteMulSupport_normAbs_det hLunit hLfinM
  have hfinX : HasFiniteMulSupport (fun v : Place K ↦ normAbs v (Matrix.of x).det) :=
    hasFiniteMulSupport_normAbs hXdet
  have hfinC : HasFiniteMulSupport (fun v : Place K ↦ Q ^ (-(∑ i : Fin n, c v i))) := by
    refine hc.subset fun v hv h0 ↦ hv ?_
    simp [h0]
  have hfinFac : HasFiniteMulSupport fac := by
    refine ((Set.finite_univ (α := InfinitePlace K)).image Sum.inr).subset ?_
    rintro (p | w) hv
    · exact absurd rfl hv
    · exact ⟨w, Set.mem_univ w, rfl⟩
  have hfinH :
      ∀ j : Fin n, HasFiniteMulSupport (fun v : Place K ↦ twistedLocalHeight L c Q v (x j)) :=
    fun j ↦ hasFiniteMulSupport_twistedLocalHeight hL hLfin hc (hxne j)
  have hfinProdH :
      HasFiniteMulSupport (fun v : Place K ↦ ∏ j : Fin n, twistedLocalHeight L c Q v (x j)) := by
    refine (Set.finite_iUnion fun j : Fin n ↦ hfinH j).subset fun v hv ↦ ?_
    simp only [Function.mem_mulSupport] at hv
    simp only [Set.mem_iUnion, Function.mem_mulSupport]
    by_contra hall
    push Not at hall
    exact hv (Finset.prod_eq_one fun j _ ↦ hall j)
  let S : Finset (Place K) :=
    hfinL.toFinset ∪ hfinX.toFinset ∪ hfinC.toFinset ∪ hfinFac.toFinset ∪ hfinProdH.toFinset
  have hLHS_sub :
      Function.mulSupport (fun v : Place K ↦
          normAbs v (Matrix.of (L v)).det * normAbs v (Matrix.of x).det *
            Q ^ (-(∑ i : Fin n, c v i))) ⊆ (S : Set (Place K)) := by
    intro v hv
    by_contra hnot
    have hL1 : normAbs v (Matrix.of (L v)).det = 1 := by
      by_contra hne
      exact hnot (by simp [S, hfinL.mem_toFinset, hne])
    have hX1 : normAbs v (Matrix.of x).det = 1 := by
      by_contra hne
      exact hnot (by simp [S, hfinX.mem_toFinset, hne])
    have hC1 : Q ^ (-(∑ i : Fin n, c v i)) = 1 := by
      by_contra hne
      exact hnot (by simp [S, hfinC.mem_toFinset, hne])
    exact hv (by simp [hL1, hX1, hC1])
  have hRHS_sub :
      Function.mulSupport (fun v : Place K ↦
          fac v * ∏ j : Fin n, twistedLocalHeight L c Q v (x j)) ⊆ (S : Set (Place K)) := by
    intro v hv
    by_contra hnot
    have hF1 : fac v = 1 := by
      by_contra hne
      exact hnot (by simp [S, hfinFac.mem_toFinset, hne])
    have hH1 : ∏ j : Fin n, twistedLocalHeight L c Q v (x j) = 1 := by
      by_contra hne
      exact hnot (by simp [S, hfinProdH.mem_toFinset, hne])
    exact hv (by simp [hF1, hH1])
  have hprod_le :
      ∏ᶠ v : Place K,
          (normAbs v (Matrix.of (L v)).det * normAbs v (Matrix.of x).det *
            Q ^ (-(∑ i : Fin n, c v i))) ≤
        ∏ᶠ v : Place K, (fac v * ∏ j : Fin n, twistedLocalHeight L c Q v (x j)) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hLHS_sub,
      finprod_eq_prod_of_mulSupport_subset _ hRHS_sub]
    refine Finset.prod_le_prod_of_nonneg_of_le (fun v _ ↦ ?_) (fun v _ ↦ hloc v)
    exact mul_nonneg (mul_nonneg (normAbs_nonneg _ _) (normAbs_nonneg _ _))
      (Real.rpow_nonneg hQ.le _)
  have hLHS_eq :
      ∏ᶠ v : Place K,
          (normAbs v (Matrix.of (L v)).det * normAbs v (Matrix.of x).det *
            Q ^ (-(∑ i : Fin n, c v i))) = twistedDelta L c Q := by
    have hfinLX : HasFiniteMulSupport (fun v : Place K ↦
        normAbs v (Matrix.of (L v)).det * normAbs v (Matrix.of x).det) :=
      hfinL.mul hfinX
    rw [finprod_mul_distrib hfinLX hfinC, finprod_mul_distrib hfinL hfinX,
      finprod_normAbs_eq_one hXdet, mul_one, ← deltaL_def, twistedDelta_def]
    congr 1
    have hfinNeg : HasFiniteSupport (fun v : Place K ↦ -(∑ i : Fin n, c v i)) :=
      hc.subset fun v hv h0 ↦ hv (by simp [h0])
    rw [← Real.rpow_finsum_of_pos hQ hfinNeg, finsum_neg_distrib]
  have hfac_eq : ∏ᶠ v : Place K, fac v = (n.factorial : ℝ) := by
    have hsubInf : Function.mulSupport fac ⊆
        ((Finset.univ.image (Sum.inr : InfinitePlace K → Place K) : Finset (Place K)) :
          Set (Place K)) := by
      rintro (p | w) hv
      · exact absurd rfl hv
      · simp
    rw [finprod_eq_prod_of_mulSupport_subset _ hsubInf,
      Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    simp only [fac]
    rw [← Real.rpow_sum_of_pos hnf_pos, ← Finset.sum_div]
    have hsum : (∑ w : InfinitePlace K, (w.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
    rw [hsum, div_self hKpos.ne', Real.rpow_one]
  have hprodH_eq :
      ∏ᶠ v : Place K, (∏ j : Fin n, twistedLocalHeight L c Q v (x j)) =
        ∏ j : Fin n, twistedHeight L c Q (x j) := by
    let SH : Finset (Place K) := Finset.univ.biUnion fun j : Fin n ↦ (hfinH j).toFinset
    have hsubAll :
        Function.mulSupport (fun v : Place K ↦ ∏ j : Fin n, twistedLocalHeight L c Q v (x j)) ⊆
          (SH : Set (Place K)) := by
      intro v hv
      rw [Finset.mem_coe, Finset.mem_biUnion]
      by_contra hall
      push Not at hall
      refine hv (Finset.prod_eq_one fun j _ ↦ ?_)
      by_contra hne
      exact hall j (Finset.mem_univ j) ((hfinH j).mem_toFinset.mpr hne)
    have hsubEach : ∀ j : Fin n,
        Function.mulSupport (fun v : Place K ↦ twistedLocalHeight L c Q v (x j)) ⊆
          (SH : Set (Place K)) := fun j v hv ↦ by
      rw [Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ j, (hfinH j).mem_toFinset.mpr hv⟩
    rw [finprod_eq_prod_of_mulSupport_subset _ hsubAll, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [twistedHeight_of_ne_zero (hxne j), finprod_eq_prod_of_mulSupport_subset _ (hsubEach j)]
  rw [hLHS_eq, finprod_mul_distrib hfinFac hfinProdH, hfac_eq, hprodH_eq] at hprod_le
  exact hprod_le

end DeterminantAndInfimum

section AbsoluteInfima

variable {K : Type*} [Field K] [NumberField K]

/-- Any finite-dimensional field extension of a number field is a number field. -/
theorem numberField_of_finiteDimensional {E : Type*} [Field E] [Algebra K E]
    [FiniteDimensional K E] : NumberField E := by
  have hcharE : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let _ : CharZero E := hcharE
  let _ : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  let _ : Module.Finite ℚ E := Module.Finite.trans K E
  exact @NumberField.mk E _ hcharE inferInstance

/-- The `i`-th absolute successive infimum of `(L, c, Q)`, taking the infimum of the `i`-th
rational successive infimum over all finite extensions `E / K` inside `AlgebraicClosure K`. -/
def absSuccessiveInf {n : ℕ} (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
    (Q : ℝ) (i : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
    let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
    r = rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q i}

theorem absSuccessiveInf_def {n : ℕ} (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
    (Q : ℝ) (i : ℕ) :
    absSuccessiveInf L c Q i =
      sInf {r : ℝ | ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
        r = rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q i} := by
  rfl

omit [NumberField K] in
private theorem linearIndependent_comp_algebraMap {E : Type*} [Field E] [Algebra K E]
    {ι : Type*} {n : ℕ} {v : ι → Fin n → K} (hv : LinearIndependent K v) :
    LinearIndependent E (fun j i ↦ algebraMap K E (v j i)) := by
  rw [linearIndependent_iff']
  intro s c hc j hj
  by_contra hcj
  let b := Module.Basis.ofVectorSpace K E
  have hrepr : b.repr (c j) ≠ 0 := by
    intro h0
    exact hcj (b.repr.injective (by simpa using h0))
  obtain ⟨ι₀, hι₀⟩ : ∃ ι₀, b.repr (c j) ι₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  let f : E →ₗ[K] K := b.coord ι₀
  have hsum : ∑ k ∈ s, f (c k) • v k = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hmul : ∀ k ∈ s, f (c k) * v k i = f (c k * algebraMap K E (v k i)) := fun k _ ↦ by
      rw [mul_comm (c k), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hmul, ← map_sum]
    have hci : ∑ k ∈ s, c k * algebraMap K E (v k i) = 0 := by
      have := congrFun hc i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    rw [hci, map_zero]
  exact hι₀ (linearIndependent_iff'.mp hv s (fun k ↦ f (c k)) hsum j hj)

/-- Passing to a finite extension `E / K` can only increase the dimension of a bounded-height span,
hence can only decrease every rational successive infimum. -/
theorem rationalSuccessiveInfimum_pullback_le {E : Type*} [Field E] [NumberField E] [Algebra K E]
    {n : ℕ} {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {i : ℕ} (hi : i ≤ n) :
    rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q i ≤
      rationalSuccessiveInfimum L c Q i := by
  have hspan_le : ∀ r : ℝ,
      Module.finrank K (twistedHeightSpan L c Q r) ≤
        Module.finrank E (twistedHeightSpan (pullbackForms K E L) (pullbackWeights K E c) Q r) := by
    intro r
    let WK := twistedHeightSpan L c Q r
    let WE := twistedHeightSpan (pullbackForms K E L) (pullbackWeights K E c) Q r
    let ιMap : (Fin n → K) →ₗ[K] (Fin n → E) :=
      { toFun := fun x j ↦ algebraMap K E (x j)
        map_add' := fun x y ↦ by ext j; simp
        map_smul' := fun a x ↦ by ext j; simp [Algebra.smul_def] }
    have hWK_sub : WK ≤ (WE.restrictScalars K).comap ιMap := by
      rw [twistedHeightSpan_le]
      intro x hx
      change ιMap x ∈ WE
      apply mem_twistedHeightSpan_of_le
      simpa [ιMap, Function.comp_def] using
        (twistedHeight_pullback K E hL hLfin hc hQ x).trans_le hx
    let d := Module.finrank K WK
    let b : Module.Basis (Fin d) K WK := Module.finBasis K WK
    have hliK : LinearIndependent K (fun j : Fin d ↦ (b j : Fin n → K)) :=
      b.linearIndependent.map' WK.subtype WK.ker_subtype
    have hliE : LinearIndependent E (fun j : Fin d ↦ ιMap (b j : Fin n → K)) :=
      linearIndependent_comp_algebraMap hliK
    have hmemE : ∀ j : Fin d, ιMap (b j : Fin n → K) ∈ WE := fun j ↦ hWK_sub (b j).property
    let vE : Fin d → WE := fun j ↦ ⟨ιMap (b j : Fin n → K), hmemE j⟩
    have hliWE : LinearIndependent E vE := by
      have hcomp : WE.subtype ∘ vE = fun j ↦ ιMap (b j : Fin n → K) := rfl
      exact LinearIndependent.of_comp WE.subtype (hcomp.symm ▸ hliE)
    simpa [d, Fintype.card_fin] using hliWE.fintype_card_le_finrank
  have hne : {r : ℝ | 0 ≤ r ∧ i ≤ Module.finrank K (twistedHeightSpan L c Q r)}.Nonempty := by
    obtain ⟨r, hr, htop⟩ := exists_twistedHeightSpan_eq_top L c Q
    refine ⟨r, hr, ?_⟩
    rw [htop, finrank_top, Module.finrank_fin_fun]
    exact hi
  rw [rationalSuccessiveInfimum_def, rationalSuccessiveInfimum_def]
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hne fun r hr ↦ ⟨hr.1, hr.2.trans (hspan_le r)⟩

private theorem absSuccessiveInf_set_nonempty {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) (i : ℕ) :
    {r : ℝ | ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      r = rationalSuccessiveInfimum (pullbackForms K E L)
        (pullbackWeights K E c) Q i}.Nonempty := by
  let _ : FiniteDimensional K (⊥ : IntermediateField K (AlgebraicClosure K)) := inferInstance
  let _ : NumberField (⊥ : IntermediateField K (AlgebraicClosure K)) :=
    numberField_of_finiteDimensional (K := K)
  exact ⟨_, ⊥, inferInstance, rfl⟩

private theorem absSuccessiveInf_set_bddBelow {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) (i : ℕ) :
    BddBelow {r : ℝ | ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      r = rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q i} := by
  refine ⟨0, ?_⟩
  rintro r ⟨E, hfin, rfl⟩
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  exact rationalSuccessiveInfimum_nonneg _ _ _ _

theorem absSuccessiveInf_nonneg {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) (i : ℕ) :
    0 ≤ absSuccessiveInf L c Q i :=
  Real.sInf_nonneg fun r hr ↦ by
    rcases hr with ⟨E, hfin, rfl⟩
    let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
    exact rationalSuccessiveInfimum_nonneg _ _ _ _

@[simp]
theorem absSuccessiveInf_zero {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) :
    absSuccessiveInf L c Q 0 = 0 := by
  refine le_antisymm ?_ (absSuccessiveInf_nonneg L c Q 0)
  rw [absSuccessiveInf_def]
  let _ : FiniteDimensional K (⊥ : IntermediateField K (AlgebraicClosure K)) := inferInstance
  let _ : NumberField (⊥ : IntermediateField K (AlgebraicClosure K)) :=
    numberField_of_finiteDimensional (K := K)
  have hmem :
      rationalSuccessiveInfimum (pullbackForms K (⊥ : IntermediateField K (AlgebraicClosure K)) L)
          (pullbackWeights K (⊥ : IntermediateField K (AlgebraicClosure K)) c) Q 0 ∈
        {r : ℝ | ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
          let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
          r = rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q 0} :=
    ⟨⊥, inferInstance, rfl⟩
  have hle := csInf_le (absSuccessiveInf_set_bddBelow L c Q 0) hmem
  simpa using hle

/-- The absolute successive infimum is bounded above by the rational successive infimum over any
finite extension `E / K`. -/
theorem absSuccessiveInf_le_rationalSuccessiveInfimum {E : Type*} [Field E] [NumberField E]
    [Algebra K E] {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLfin : (Set.range L).Finite)
    {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c) {Q : ℝ} (hQ : 0 < Q)
    {i : ℕ} (hi : i ≤ n) :
    absSuccessiveInf L c Q i ≤
      rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q i := by
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have _ : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  let φ : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E' : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let e : E ≃ₐ[K] E' := AlgEquiv.ofInjectiveField φ
  have _ : FiniteDimensional K E' := e.toLinearEquiv.finiteDimensional
  let _ : NumberField E' := numberField_of_finiteDimensional (K := K) (E := E')
  let _ : Algebra E E' := e.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap K E' x = e (algebraMap K E x)
    exact (e.commutes x).symm
  have hstep :
      rationalSuccessiveInfimum (pullbackForms K E' L) (pullbackWeights K E' c) Q i ≤
        rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q i := by
    rw [← pullbackForms_trans K E E' L, ← pullbackWeights_trans K E E' c]
    exact rationalSuccessiveInfimum_pullback_le (linearIndependent_pullbackForms K E hL)
      (finite_range_pullbackForms K E hLfin) (hasFiniteSupport_pullbackWeights K E hc) hQ hi
  rw [absSuccessiveInf_def]
  exact (csInf_le (absSuccessiveInf_set_bddBelow L c Q i) ⟨E', inferInstance, rfl⟩).trans hstep

/-- Extension invariance of absolute successive infima: pulling back `(L, c)` to any finite
extension `E / K` leaves every `absSuccessiveInf` unchanged. -/
theorem absSuccessiveInf_pullback {E : Type*} [Field E] [NumberField E] [Algebra K E] {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {i : ℕ} (hi : i ≤ n) :
    absSuccessiveInf (pullbackForms K E L) (pullbackWeights K E c) Q i =
      absSuccessiveInf L c Q i := by
  have _ : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have _ : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  apply le_antisymm
  · rw [absSuccessiveInf_def (L := L)]
    refine le_csInf (absSuccessiveInf_set_nonempty L c Q i) ?_
    rintro r ⟨E₁, hfin₁, rfl⟩
    let _ : NumberField E₁ := numberField_of_finiteDimensional (K := K) (E := E₁)
    let φ : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    let E₂ : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
    let e : E ≃ₐ[K] E₂ := AlgEquiv.ofInjectiveField φ
    have _ : FiniteDimensional K E₂ := e.toLinearEquiv.finiteDimensional
    let F : IntermediateField K (AlgebraicClosure K) := E₁ ⊔ E₂
    have _ : FiniteDimensional K F := IntermediateField.finiteDimensional_sup E₁ E₂
    let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
    let incl₁ : E₁ →ₐ[K] F := IntermediateField.inclusion le_sup_left
    let incl₂ : E →ₐ[K] F := (IntermediateField.inclusion le_sup_right).comp e.toAlgHom
    have hEF :
        absSuccessiveInf (pullbackForms K E L) (pullbackWeights K E c) Q i ≤
          rationalSuccessiveInfimum (pullbackForms K F L) (pullbackWeights K F c) Q i := by
      let _ : Algebra E F := incl₂.toRingHom.toAlgebra
      have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun x ↦ by
        change algebraMap K F x = incl₂ (algebraMap K E x)
        exact (incl₂.commutes x).symm
      rw [← pullbackForms_trans K E F L, ← pullbackWeights_trans K E F c]
      exact absSuccessiveInf_le_rationalSuccessiveInfimum (linearIndependent_pullbackForms K E hL)
        (finite_range_pullbackForms K E hLfin) (hasFiniteSupport_pullbackWeights K E hc) hQ hi
    have hE₁F :
        rationalSuccessiveInfimum (pullbackForms K F L) (pullbackWeights K F c) Q i ≤
          rationalSuccessiveInfimum (pullbackForms K E₁ L) (pullbackWeights K E₁ c) Q i := by
      let _ : Algebra E₁ F := incl₁.toRingHom.toAlgebra
      have _ : IsScalarTower K E₁ F := IsScalarTower.of_algebraMap_eq fun x ↦ by
        change algebraMap K F x = incl₁ (algebraMap K E₁ x)
        exact (incl₁.commutes x).symm
      rw [← pullbackForms_trans K E₁ F L, ← pullbackWeights_trans K E₁ F c]
      exact rationalSuccessiveInfimum_pullback_le (linearIndependent_pullbackForms K E₁ hL)
        (finite_range_pullbackForms K E₁ hLfin) (hasFiniteSupport_pullbackWeights K E₁ hc) hQ hi
    exact hEF.trans hE₁F
  · rw [absSuccessiveInf_def (L := pullbackForms K E L)]
    refine le_csInf (absSuccessiveInf_set_nonempty _ _ Q i) ?_
    rintro r ⟨F, hfinF, rfl⟩
    let _ : NumberField F := numberField_of_finiteDimensional (K := E) (E := F)
    let _ : Algebra K F := ((algebraMap E F).comp (algebraMap K E)).toAlgebra
    have _ : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    rw [pullbackForms_trans K E F L, pullbackWeights_trans K E F c]
    exact absSuccessiveInf_le_rationalSuccessiveInfimum hL hLfin hc hQ hi

theorem absSuccessiveInf_mono {n : ℕ} (L : Place K → Fin n → Fin n → K)
    (c : Place K → Fin n → ℝ) (Q : ℝ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    absSuccessiveInf L c Q i ≤ absSuccessiveInf L c Q j := by
  rw [absSuccessiveInf_def (i := i), absSuccessiveInf_def (i := j)]
  refine le_csInf (absSuccessiveInf_set_nonempty L c Q j) ?_
  rintro r ⟨E, hfin, rfl⟩
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  exact (csInf_le (absSuccessiveInf_set_bddBelow L c Q i) ⟨E, hfin, rfl⟩).trans
    (rationalSuccessiveInfimum_mono _ _ Q hij hj)

private theorem exists_linearIndependent_twistedHeight_le {n : ℕ}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {Q : ℝ}
    {r : Fin n → ℝ} (hr : ∀ j : Fin n, rationalSuccessiveInfimum L c Q (j.val + 1) < r j) :
    ∃ x : Fin n → Fin n → K, LinearIndependent K x ∧
      ∀ j : Fin n, twistedHeight L c Q (x j) ≤ r j := by
  have hbuild : ∀ k : ℕ, (hkn : k ≤ n) →
      ∃ x : Fin k → Fin n → K, LinearIndependent K x ∧
        ∀ j : Fin k, twistedHeight L c Q (x j) ≤ r ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ Fin.elim0 j⟩
    | succ k ih =>
      intro hkn
      obtain ⟨x, hxli, hxle⟩ := ih (Nat.le_of_succ_le hkn)
      set W : Submodule K (Fin n → K) := Submodule.span K (Set.range x)
      have hW_dim : Module.finrank K W = k := by
        simpa [Fintype.card_fin] using finrank_span_eq_card hxli
      have hspan_dim : k + 1 ≤ Module.finrank K (twistedHeightSpan L c Q (r ⟨k, hkn⟩)) :=
        le_finrank_twistedHeightSpan_of_infimum_lt L c Q hkn (hr ⟨k, hkn⟩)
      have hnot_sub : ¬ twistedHeightSpan L c Q (r ⟨k, hkn⟩) ≤ W := by
        intro hle
        have hdim := Submodule.finrank_mono hle
        omega
      rw [twistedHeightSpan_le] at hnot_sub
      push Not at hnot_sub
      obtain ⟨y, hy_le, hy_not⟩ := hnot_sub
      let x' : Fin (k + 1) → Fin n → K := Fin.snoc x y
      refine ⟨x', ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsplit : ∑ j : Fin k, g j.castSucc • x j + g (Fin.last k) • y = 0 := by
          simpa [x', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hg
        have hlast : g (Fin.last k) = 0 := by
          by_contra hne
          have hyW : y ∈ W := by
            have h1 : y = -(g (Fin.last k))⁻¹ • ∑ j : Fin k, g j.castSucc • x j := by
              rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
              have h2 := congrArg ((g (Fin.last k))⁻¹ • ·) hsplit
              simpa [smul_add, smul_smul, inv_mul_cancel₀ hne] using h2
            rw [h1]
            exact W.smul_mem _ (W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
          exact hy_not hyW
        have hsum0 : ∑ j : Fin k, g j.castSucc • x j = 0 := by
          simpa [hlast] using hsplit
        have hprev := Fintype.linearIndependent_iff.mp hxli (fun j ↦ g j.castSucc) hsum0
        intro j
        refine Fin.lastCases hlast (fun j₀ ↦ hprev j₀) j
      · intro j
        refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · simpa [x'] using hy_le
        · simpa [x'] using hxle j₀
  exact hbuild n le_rfl

/-- **Simultaneous realization of absolute successive infima**: given thresholds strictly above
each `absSuccessiveInf L c Q (j + 1)`, there is a single finite extension `E / K` and an
`E`-linearly independent basis whose twisted heights lie below those thresholds. -/
theorem exists_extension_basis_twistedHeight_le {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) {r : Fin n → ℝ}
    (hr : ∀ j : Fin n, absSuccessiveInf L c Q (j.val + 1) < r j) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      ∃ x : Fin n → Fin n → E, LinearIndependent E x ∧
        ∀ j : Fin n,
          twistedHeight (pullbackForms K E L) (pullbackWeights K E c) Q (x j) ≤ r j := by
  classical
  have hex : ∀ j : Fin n,
      ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
        rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q (j.val + 1) <
          r j := by
    intro j
    obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (absSuccessiveInf_set_nonempty L c Q (j.val + 1))
      (hr j)
    rcases ht with ⟨E, hfin, rfl⟩
    exact ⟨E, hfin, htr⟩
  choose Ej hfinj hltj using hex
  have hcomp : ∀ s : Finset (Fin n),
      ∃ (F : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K F),
        ∀ j ∈ s, Ej j ≤ F := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⊥, inferInstance, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert a s _ ih =>
      obtain ⟨F, hfinF, hleF⟩ := ih
      have _ := hfinj a
      refine ⟨Ej a ⊔ F, IntermediateField.finiteDimensional_sup (Ej a) F, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact le_sup_left
      · exact (hleF j hjs).trans le_sup_right
  obtain ⟨E, hfinE, hleE⟩ := hcomp Finset.univ
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  have hratE : ∀ j : Fin n,
      rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q (j.val + 1) <
        r j := by
    intro j
    have _ := hfinj j
    let _ : NumberField (Ej j) := numberField_of_finiteDimensional (K := K) (E := Ej j)
    let incl : Ej j →ₐ[K] E := IntermediateField.inclusion (hleE j (Finset.mem_univ j))
    let _ : Algebra (Ej j) E := incl.toRingHom.toAlgebra
    have _ : IsScalarTower K (Ej j) E := IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap K E x = incl (algebraMap K (Ej j) x)
      exact (incl.commutes x).symm
    have hmono :
        rationalSuccessiveInfimum (pullbackForms K E L) (pullbackWeights K E c) Q (j.val + 1) ≤
          rationalSuccessiveInfimum (pullbackForms K (Ej j) L) (pullbackWeights K (Ej j) c) Q
            (j.val + 1) := by
      rw [← pullbackForms_trans K (Ej j) E L, ← pullbackWeights_trans K (Ej j) E c]
      exact rationalSuccessiveInfimum_pullback_le (linearIndependent_pullbackForms K (Ej j) hL)
        (finite_range_pullbackForms K (Ej j) hLfin)
        (hasFiniteSupport_pullbackWeights K (Ej j) hc) hQ j.isLt
    exact hmono.trans_lt (hltj j)
  obtain ⟨x, hxli, hxle⟩ := exists_linearIndependent_twistedHeight_le hratE
  exact ⟨E, hfinE, x, hxli, hxle⟩

/-- **Absolute determinant lower bound for successive infima**:
`Δ_{L, c, Q} ≤ n! * ∏ j : Fin n, absSuccessiveInf L c Q (j + 1)`. -/
theorem twistedDelta_le_factorial_mul_prod_absSuccessiveInf {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q) :
    twistedDelta L c Q ≤
      (n.factorial : ℝ) * ∏ j : Fin n, absSuccessiveInf L c Q (j.val + 1) := by
  have hε : ∀ ε : ℝ, 0 < ε →
      twistedDelta L c Q ≤
        (n.factorial : ℝ) * ∏ j : Fin n, (absSuccessiveInf L c Q (j.val + 1) + ε) := by
    intro ε hε_pos
    obtain ⟨E, hfinE, x, hxli, hxle⟩ := exists_extension_basis_twistedHeight_le hL hLfin hc hQ
      (r := fun j ↦ absSuccessiveInf L c Q (j.val + 1) + ε) (fun j ↦ lt_add_of_pos_right _ hε_pos)
    let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
    have hdet := twistedDelta_le_factorial_mul_prod_twistedHeight
      (linearIndependent_pullbackForms K E hL) (finite_range_pullbackForms K E hLfin)
      (hasFiniteSupport_pullbackWeights K E hc) hQ hxli
    rw [twistedDelta_pullback hL hLfin hc Q] at hdet
    refine hdet.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact Finset.prod_le_prod_of_nonneg_of_le
      (fun j _ ↦ twistedHeight_nonneg hQ.le _) (fun j _ ↦ hxle j)
  have hlim : Filter.Tendsto
      (fun ε : ℝ ↦ (n.factorial : ℝ) * ∏ j : Fin n, (absSuccessiveInf L c Q (j.val + 1) + ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((n.factorial : ℝ) * ∏ j : Fin n, absSuccessiveInf L c Q (j.val + 1))) := by
    have hcont : Continuous
        (fun ε : ℝ ↦ (n.factorial : ℝ) * ∏ j : Fin n, (absSuccessiveInf L c Q (j.val + 1) +
          ε)) := by
      fun_prop
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [add_zero] using ht
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε_pos ↦ hε ε hε_pos)

/-- Every positive-index absolute successive infimum is strictly positive. -/
theorem absSuccessiveInf_pos {n : ℕ} {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLfin : (Set.range L).Finite)
    {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c) {Q : ℝ} (hQ : 0 < Q)
    {i : ℕ} (hi0 : 0 < i) (hin : i ≤ n) :
    0 < absSuccessiveInf L c Q i := by
  by_contra hle
  push Not at hle
  have h0 : absSuccessiveInf L c Q i = 0 :=
    le_antisymm hle (absSuccessiveInf_nonneg L c Q i)
  have hprod0 : ∏ j : Fin n, absSuccessiveInf L c Q (j.val + 1) = 0 := by
    refine Finset.prod_eq_zero (i := ⟨i - 1, by omega⟩) (Finset.mem_univ _) ?_
    have : i - 1 + 1 = i := by omega
    simpa [this] using h0
  have hdet := twistedDelta_le_factorial_mul_prod_absSuccessiveInf hL hLfin hc hQ
  rw [hprod0, mul_zero] at hdet
  exact (twistedDelta_pos hL c hQ).not_ge hdet

end AbsoluteInfima

end TauCeti

