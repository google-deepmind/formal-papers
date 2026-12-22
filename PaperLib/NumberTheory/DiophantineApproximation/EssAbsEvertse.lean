/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssMinkowskiTwo
public import PaperLib.NumberTheory.DiophantineApproximation.EssVectorBalance

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Evertse's absolute triangularization and gluing lemma

This module proves Evertse's absolute triangularization/gluing lemma (Evertse 2002, Lemma 22)
using single-place vector balancing (`EssVectorBalance`) and the `n = 2` global-product
simultaneous approximation corollary (`EssMinkowskiTwo`):

* `exists_triangular_basis_at_place`: given a twisted height system `(L, c, Q)` of dimension
  `N ≥ 2` over a number field `K`, an infinite place `w₀ : InfinitePlace K`, and `N - 1`
  linearly independent vectors `y` of monotonically nondecreasing twisted heights `μ a`, there
  exist a finite extension `E / K` inside `AlgebraicClosure K`, an `E`-basis `w` with the same
  `E`-span as `algebraMap K E ∘ y`, a permutation `π : Equiv.Perm (Fin N)`, and a place factor
  `A : Place E → ℝ` with `1 ≤ A u`, `HasFiniteMulSupport A`, and `∏ᶠ u, A u ≤ (10 * N) ^ (N ^ 2)`
  such that the twisted local coordinates of `w a` are bounded by `A u` away from `w₀` and by
  `A u * μ (min i a) ^ (placeLocalDeg K E u / [E : K])` above `w₀`.
* `exists_triangular_basis_family`: simultaneous multi-block version for `m` systems over a
  single common finite extension `E / K`.
* `localCoord_sum_zsmul_le`: coordinate-bound corollary for bounded integer linear combinations
  `∑ a, (t a : E) • w a`.
-/

public noncomputable section

open Finset Function IsDedekindDomain Matrix Module NumberField
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### Private Local Coordinate, Archimedean Factor, and Linear Algebra Helpers -/

section LocalHelpers

private def localCoord {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (Q : ℝ)
    (v : Place K) (x : Fin n → K) (j : Fin n) : ℝ :=
  normAbs v (L v j ⬝ᵥ x) * Q ^ (-c v j)

private def infPlacePow (F : Type*) [Field F] [NumberField F] (R : ℝ) (u : Place F) : ℝ :=
  match u with
  | Sum.inl _ => 1
  | Sum.inr w => R ^ ((w.mult : ℝ) / (Module.finrank ℚ F : ℝ))

private lemma one_le_infPlacePow (F : Type*) [Field F] [NumberField F] {R : ℝ} (hR : 1 ≤ R)
    (u : Place F) : 1 ≤ infPlacePow F R u := by
  cases u with
  | inl _ => exact le_rfl
  | inr w => exact Real.one_le_rpow hR (by positivity)

private lemma hasFiniteMulSupport_infPlacePow (F : Type*) [Field F] [NumberField F] (R : ℝ) :
    HasFiniteMulSupport (infPlacePow F R) := by
  refine ((Set.finite_univ (α := InfinitePlace F)).image Sum.inr).subset ?_
  rintro (p | w) hu
  · exact absurd rfl hu
  · exact ⟨w, Set.mem_univ w, rfl⟩

private lemma finprod_infPlacePow (F : Type*) [Field F] [NumberField F] {R : ℝ} (hR : 0 < R) :
    ∏ᶠ u : Place F, infPlacePow F R u = R := by
  classical
  have hsub : Function.mulSupport (infPlacePow F R) ⊆
      ((Finset.univ.image (Sum.inr : InfinitePlace F → Place F) : Finset (Place F)) :
        Set (Place F)) := by
    rintro (p | w) hu
    · exact absurd rfl hu
    · simp
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
    Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
  dsimp only [infPlacePow]
  have hDpos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [← Real.rpow_sum_of_pos hR, ← Finset.sum_div]
  have hsum : (∑ w : InfinitePlace F, (w.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := F)
  rw [hsum, div_self hDpos.ne', Real.rpow_one]

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mult_div_finrank_mul_placeLocalDeg_div {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (w : InfinitePlace E) :
    ((w.comap (algebraMap K E)).mult : ℝ) / (Module.finrank ℚ K : ℝ) *
        ((placeLocalDeg K E (Sum.inr w) : ℝ) / (Module.finrank K E : ℝ)) =
      (w.mult : ℝ) / (Module.finrank ℚ E : ℝ) := by
  set w₀ := w.comap (algebraMap K E)
  have h2w : w (2 : E) = 2 := by rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; norm_num
  have h2w₀ : w₀ (2 : K) = 2 := by rw [← InfinitePlace.norm_embedding_eq, map_ofNat]; norm_num
  have hmap := normAbs_algebraMap K E (Sum.inr w) (2 : K)
  rw [map_ofNat, placeComap_inr, normAbs_inr, normAbs_inr, h2w, h2w₀,
    ← Real.rpow_mul zero_le_two] at hmap
  exact ((Real.rpow_right_inj zero_lt_two (by norm_num)).mp hmap).symm

private lemma localCoord_nonneg {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (v : Place K) (x : Fin n → K) (j : Fin n) : 0 ≤ localCoord L c Q v x j :=
  mul_nonneg (normAbs_nonneg _ _) (Real.rpow_nonneg hQ _)

private lemma localCoord_smul {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (Q : ℝ)
    (v : Place K) (a : K) (x : Fin n → K) (j : Fin n) :
    localCoord L c Q v (a • x) j = normAbs v a * localCoord L c Q v x j := by
  simp only [localCoord, dotProduct_smul, smul_eq_mul, map_mul, mul_assoc]

private lemma localCoord_le_twistedLocalHeight {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) (Q : ℝ)
    (v : Place K) (x : Fin n → K) (j : Fin n) :
    localCoord L c Q v x j ≤ twistedLocalHeight L c Q v x := by
  rw [localCoord, twistedLocalHeight_def]
  exact le_ciSup (f := fun i ↦ normAbs v (L v i ⬝ᵥ x) * Q ^ (-c v i))
    (Set.finite_range _).bddAbove j

private lemma localCoord_pullback {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (u : Place E) (x : Fin n → K) (j : Fin n) :
    localCoord (pullbackForms K E L) (pullbackWeights K E c) Q u (fun r ↦ algebraMap K E (x r)) j =
      localCoord L c Q (placeComap K E u) x j ^
        ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) := by
  have hdot : pullbackForms K E L u j ⬝ᵥ (fun r ↦ algebraMap K E (x r)) =
      algebraMap K E (L (placeComap K E u) j ⬝ᵥ x) := by
    simp only [dotProduct, pullbackForms_def, map_sum, map_mul]
  rw [localCoord, localCoord, hdot, normAbs_algebraMap, pullbackWeights_def,
    Real.mul_rpow (normAbs_nonneg _ _) (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]
  congr 2; ring

private lemma localCoord_pullback_tower_away {K E F : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (w₀ : InfinitePlace K) {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (x : Fin n → E) (j : Fin n) (A : Place E → ℝ)
    (h : ∀ v : Place E, placeComap K E v ≠ Sum.inr w₀ →
      localCoord (pullbackForms K E L) (pullbackWeights K E c) Q v x j ≤ A v)
    (u : Place F) (hu : placeComap K F u ≠ Sum.inr w₀) :
    localCoord (pullbackForms K F L) (pullbackWeights K F c) Q u
        (fun r ↦ algebraMap E F (x r)) j ≤
      pullbackPlaceFactor E F A u := by
  have hv : placeComap K E (placeComap E F u) ≠ Sum.inr w₀ := by rwa [placeComap_trans K E F u]
  rw [← pullbackForms_trans K E F L, ← pullbackWeights_trans K E F c,
    localCoord_pullback _ _ hQ, pullbackPlaceFactor_def]
  exact Real.rpow_le_rpow (localCoord_nonneg _ _ hQ.le _ _ _) (h _ hv) (by positivity)

private lemma localCoord_pullback_tower_above {K E F : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Field F] [NumberField F]
    [Algebra K E] [Algebra E F] [Algebra K F] [IsScalarTower K E F]
    (w₀ : InfinitePlace K) {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (x : Fin n → E) (j : Fin n) {A : Place E → ℝ} (hA : ∀ v, 0 ≤ A v)
    {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ v : Place E, placeComap K E v = Sum.inr w₀ →
      localCoord (pullbackForms K E L) (pullbackWeights K E c) Q v x j ≤
        A v * H ^ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ)))
    (u : Place F) (hu : placeComap K F u = Sum.inr w₀) :
    localCoord (pullbackForms K F L) (pullbackWeights K F c) Q u
        (fun r ↦ algebraMap E F (x r)) j ≤
      pullbackPlaceFactor E F A u *
        H ^ ((placeLocalDeg K F u : ℝ) / (Module.finrank K F : ℝ)) := by
  set v : Place E := placeComap E F u
  have hv : placeComap K E v = Sum.inr w₀ := by rwa [placeComap_trans K E F u]
  have hα : 0 ≤ (placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ) := by positivity
  rw [← pullbackForms_trans K E F L, ← pullbackWeights_trans K E F c,
    localCoord_pullback _ _ hQ, pullbackPlaceFactor_def]
  calc localCoord (pullbackForms K E L) (pullbackWeights K E c) Q v x j ^
          ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ))
      ≤ (A v * H ^ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ))) ^
          ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) :=
        Real.rpow_le_rpow (localCoord_nonneg _ _ hQ.le _ _ _) (h v hv) hα
    _ = A v ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) *
          (H ^ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ))) ^
            ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) :=
        Real.mul_rpow (hA v) (Real.rpow_nonneg hH _)
    _ = A v ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) *
          H ^ ((placeLocalDeg K F u : ℝ) / (Module.finrank K F : ℝ)) := by
        rw [← Real.rpow_mul hH]
        have hdeg : (placeLocalDeg K F u : ℝ) =
            (placeLocalDeg K E v : ℝ) * (placeLocalDeg E F u : ℝ) := by
          exact_mod_cast (placeLocalDeg_trans K E F u).symm
        have hfin : (Module.finrank K F : ℝ) =
            (Module.finrank K E : ℝ) * (Module.finrank E F : ℝ) := by
          exact_mod_cast (Module.finrank_mul_finrank K E F).symm
        rw [hdeg, hfin]; congr 2; ring

private lemma normAbs_sum_le {F : Type*} [Field F] [NumberField F]
    {ι : Type*} [Fintype ι] (u : Place F) (f : ι → F)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ r : ι, normAbs u (f r) ≤ B) :
    normAbs u (∑ r : ι, f r) ≤ infPlacePow F (Fintype.card ι : ℝ) u * B := by
  classical
  have hDpos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  cases u with
  | inl p =>
    dsimp only [infPlacePow]; rw [one_mul]
    let abv : AbsoluteValue F ℝ := HeightOneSpectrum.adicAbv F p
    have hna : IsNonarchimedean abv := fun a b ↦ by
      simpa only [abv, ← FinitePlace.norm_embedding, ← FinitePlace.mk_apply] using
        (FinitePlace.mk p).add_le a b
    have hsum_abv : ∀ s : Finset ι, abv (∑ r ∈ s, f r) ≤ B ^ (Module.finrank ℚ F) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, map_zero]; exact pow_nonneg hB _
      | @insert a s has ih =>
        rw [Finset.sum_insert has]
        refine (hna _ _).trans (max_le ?_ ih)
        have hpow := pow_le_pow_left₀ (normAbs_nonneg _ _) (hf a) (Module.finrank ℚ F)
        simpa only [abv, normAbs_pow_finrank, normalizedAbsValue_inl] using hpow
    rw [normAbs_inl]
    have h1 := Real.rpow_le_rpow (apply_nonneg abv _) (hsum_abv Finset.univ)
      (show (0 : ℝ) ≤ 1 / (Module.finrank ℚ F : ℝ) by positivity)
    rw [one_div, Real.pow_rpow_inv_natCast hB Module.finrank_pos.ne'] at h1
    simpa only [abv, one_div] using h1
  | inr w =>
    dsimp only [infPlacePow]
    set α : ℝ := (w.mult : ℝ) / (Module.finrank ℚ F : ℝ)
    have hα : 0 < α := div_pos (Nat.cast_pos.mpr w.mult_pos) hDpos
    have hw_each : ∀ r : ι, w (f r) ≤ B ^ α⁻¹ := fun r ↦ by
      have h1 := Real.rpow_le_rpow (normAbs_nonneg _ _) (hf r) (inv_nonneg.mpr hα.le)
      rwa [normAbs_inr, ← Real.rpow_mul (apply_nonneg w _),
        mul_inv_cancel₀ hα.ne', Real.rpow_one] at h1
    have hw_sum : w (∑ r : ι, f r) ≤ (Fintype.card ι : ℝ) * B ^ α⁻¹ :=
      calc w (∑ r : ι, f r)
          ≤ ∑ r : ι, w (f r) := w.val.sum_le Finset.univ f
        _ ≤ ∑ _r : ι, B ^ α⁻¹ := Finset.sum_le_sum fun r _ ↦ hw_each r
        _ = (Fintype.card ι : ℝ) * B ^ α⁻¹ := by simp
    rw [normAbs_inr]
    calc (w (∑ r : ι, f r)) ^ α
        ≤ ((Fintype.card ι : ℝ) * B ^ α⁻¹) ^ α :=
          Real.rpow_le_rpow (apply_nonneg w _) hw_sum hα.le
      _ = (Fintype.card ι : ℝ) ^ α * (B ^ α⁻¹) ^ α :=
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hB _)
      _ = (Fintype.card ι : ℝ) ^ α * B := by
          rw [← Real.rpow_mul hB, inv_mul_cancel₀ hα.ne', Real.rpow_one]

private lemma localCoord_sum_le {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ι : Type*} [Fintype ι]
    (L : Place F → Fin n → Fin n → F) (c : Place F → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (u : Place F) (x : ι → Fin n → F) (j : Fin n) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ r : ι, localCoord L c Q u (x r) j ≤ B) :
    localCoord L c Q u (∑ r : ι, x r) j ≤ infPlacePow F (Fintype.card ι : ℝ) u * B := by
  have hQpos : 0 < Q ^ (-c u j) := Real.rpow_pos_of_pos hQ _
  have hdot : L u j ⬝ᵥ (∑ r : ι, x r) = ∑ r : ι, (L u j ⬝ᵥ x r) := by
    simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
  rw [localCoord, hdot]
  have hsum := normAbs_sum_le u (fun r ↦ L u j ⬝ᵥ x r) (div_nonneg hB hQpos.le)
    (fun r ↦ (le_div_iff₀ hQpos).mpr (hx r))
  calc normAbs u (∑ r : ι, L u j ⬝ᵥ x r) * Q ^ (-c u j)
      ≤ (infPlacePow F (Fintype.card ι : ℝ) u * (B / Q ^ (-c u j))) * Q ^ (-c u j) :=
        mul_le_mul_of_nonneg_right hsum hQpos.le
    _ = infPlacePow F (Fintype.card ι : ℝ) u * B := by
        rw [mul_assoc, div_mul_cancel₀ B hQpos.ne']

private lemma normAbs_inl_intCast_le_one {F : Type*} [Field F] [NumberField F]
    (p : HeightOneSpectrum (𝓞 F)) (m : ℤ) : normAbs (Sum.inl p) (m : F) ≤ 1 := by
  let abv : AbsoluteValue F ℝ := HeightOneSpectrum.adicAbv F p
  have hna : IsNonarchimedean abv := fun a b ↦ by
    simpa only [abv, ← FinitePlace.norm_embedding, ← FinitePlace.mk_apply] using
      (FinitePlace.mk p).add_le a b
  have hnat : ∀ n : ℕ, abv (n : F) ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp [abv]
    | succ n ih => rw [Nat.cast_succ]; exact (hna _ _).trans (max_le ih (by simp [abv]))
  have hint : abv (m : F) ≤ 1 := by
    rcases Int.natAbs_eq m with h | h
    · rw [h, Int.cast_natCast]; exact hnat m.natAbs
    · rw [h, Int.cast_neg, Int.cast_natCast, abv.map_neg]; exact hnat m.natAbs
  rw [normAbs_inl]
  exact Real.rpow_le_one (apply_nonneg abv _) hint (by positivity)

private lemma normAbs_inr_intCast_le {F : Type*} [Field F] [NumberField F]
    (w : InfinitePlace F) (m : ℤ) {Z : ℝ} (hm : |(m : ℝ)| ≤ Z) :
    normAbs (Sum.inr w) (m : F) ≤ Z ^ ((w.mult : ℝ) / (Module.finrank ℚ F : ℝ)) := by
  have hwm : w (m : F) = |(m : ℝ)| := by
    rw [← InfinitePlace.norm_embedding_eq, map_intCast,
      show ((m : ℤ) : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.norm_real, Real.norm_eq_abs]
  rw [normAbs_inr, hwm]
  exact Real.rpow_le_rpow (abs_nonneg _) hm (by positivity)

private lemma linearIndependent_map_ringHom {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) {ι : Type*} {n : ℕ} {v : ι → Fin n → F₁} (hv : LinearIndependent F₁ v) :
    LinearIndependent F₂ (fun a j ↦ φ (v a j)) := by
  let _ : Algebra F₁ F₂ := φ.toAlgebra
  rw [linearIndependent_iff']
  intro s c hc j hj
  by_contra hcj
  let b := Module.Basis.ofVectorSpace F₁ F₂
  have hrepr : b.repr (c j) ≠ 0 := fun h0 ↦ hcj (b.repr.injective (by simpa using h0))
  obtain ⟨ι₀, hι₀⟩ : ∃ ι₀, b.repr (c j) ι₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
  let f : F₂ →ₗ[F₁] F₁ := b.coord ι₀
  have hsum : ∑ k ∈ s, f (c k) • v k = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hmul : ∀ k ∈ s, f (c k) * v k i = f (c k * φ (v k i)) := fun k _ ↦ by
      rw [mul_comm (c k), show φ (v k i) * c k = v k i • c k from rfl,
        map_smul, smul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hmul, ← map_sum]
    have hci : ∑ k ∈ s, c k * φ (v k i) = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc i
    rw [hci, map_zero]
  exact hι₀ (linearIndependent_iff'.mp hv s (fun k ↦ f (c k)) hsum j hj)

private lemma span_map_ringHom_le {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) {ι κ : Type*} [Finite κ] {n : ℕ} {u : ι → Fin n → F₁} {v : κ → Fin n → F₁}
    (h : Submodule.span F₁ (Set.range u) ≤ Submodule.span F₁ (Set.range v)) :
    Submodule.span F₂ (Set.range fun a j ↦ φ (u a j)) ≤
      Submodule.span F₂ (Set.range fun b j ↦ φ (v b j)) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun F₁).mp
    (h (Submodule.subset_span ⟨a, rfl⟩))
  refine (Submodule.mem_span_range_iff_exists_fun F₂).mpr ⟨fun b ↦ φ (r b), ?_⟩
  funext j
  have hj := congrFun hr j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  rw [← hj, map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ (map_mul φ _ _).symm

private lemma span_map_ringHom_eq {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) {ι κ : Type*} [Finite ι] [Finite κ] {n : ℕ}
    {u : ι → Fin n → F₁} {v : κ → Fin n → F₁}
    (h : Submodule.span F₁ (Set.range u) = Submodule.span F₁ (Set.range v)) :
    Submodule.span F₂ (Set.range fun a j ↦ φ (u a j)) =
      Submodule.span F₂ (Set.range fun b j ↦ φ (v b j)) :=
  le_antisymm (span_map_ringHom_le φ h.le) (span_map_ringHom_le φ h.ge)

private lemma not_mem_span_prefix {F : Type*} [Field F] {n m k : ℕ} (hk : k < m)
    {y : Fin m → Fin n → F} (hy : LinearIndependent F y) :
    y ⟨k, hk⟩ ∉ Submodule.span F (Set.range fun l : Fin k ↦ y ⟨l.val, by omega⟩) := by
  intro hmem
  have hsub : Set.range (fun l : Fin k ↦ y ⟨l.val, by omega⟩) ⊆ y '' {a : Fin m | a ≠ ⟨k, hk⟩} := by
    rintro _ ⟨l, rfl⟩
    exact ⟨⟨l.val, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, rfl⟩
  exact hy.notMem_span_image (s := {a : Fin m | a ≠ ⟨k, hk⟩}) (fun h ↦ h rfl)
    (Submodule.span_mono hsub hmem)

private lemma linearIndependent_snoc {F : Type*} [Field F] {k n : ℕ}
    {w : Fin k → Fin n → F} (hw : LinearIndependent F w)
    {v : Fin n → F} (hv : v ∉ Submodule.span F (Set.range w)) :
    LinearIndependent F (Fin.snoc w v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsplit : ∑ l : Fin k, g l.castSucc • w l + g (Fin.last k) • v = 0 := by
    simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hg
  have hlast : g (Fin.last k) = 0 := by
    by_contra hne
    apply hv
    have h1 : v = -(g (Fin.last k))⁻¹ • ∑ l : Fin k, g l.castSucc • w l := by
      rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
      have h2 := congrArg ((g (Fin.last k))⁻¹ • ·) hsplit
      simpa [smul_add, smul_smul, inv_mul_cancel₀ hne] using h2
    rw [h1]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  have hsum0 : ∑ l : Fin k, g l.castSucc • w l = 0 := by simpa [hlast] using hsplit
  exact Fin.lastCases hlast (Fintype.linearIndependent_iff.mp hw (fun l ↦ g l.castSucc) hsum0)

end LocalHelpers

/-! ### Stage 1: Exact Column-Pivoted Gaussian Elimination at `w₀` -/

section StageOneElimination

private theorem exists_pivoted_elimination {K : Type*} [Field K] [NumberField K]
    (w₀ : InfinitePlace K) {N : ℕ} (hN : 2 ≤ N)
    {L : Place K → Fin N → Fin N → K} (hL : ∀ v, LinearIndependent K (L v))
    {c : Place K → Fin N → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : Fin (N - 1) → Fin N → K} (hy : LinearIndependent K y) :
    ∃ (vK : Fin (N - 1) → Fin N → K) (π : Equiv.Perm (Fin N)),
      (∀ a : Fin (N - 1),
        vK a - y a ∈ Submodule.span K (Set.range fun l : Fin a.val ↦ y ⟨l.val, by omega⟩)) ∧
      (∀ (i : Fin N) (a : Fin (N - 1)), i.val < a.val → L (Sum.inr w₀) (π i) ⬝ᵥ vK a = 0) ∧
      (∀ (a : Fin (N - 1)) (j : Fin N),
        localCoord L c Q (Sum.inr w₀) (vK a) j ≤
          (2 : ℝ) ^ ((a.val : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ)) *
            twistedLocalHeight L c Q (Sum.inr w₀) (y a)) := by
  classical
  have hbuild : ∀ k : ℕ, (hk : k ≤ N - 1) →
      ∃ (vK : Fin k → Fin N → K) (p : Fin k → Fin N),
        Function.Injective p ∧
        (∀ a : Fin k, vK a - y ⟨a.val, by omega⟩ ∈
          Submodule.span K (Set.range fun l : Fin a.val ↦ y ⟨l.val, by omega⟩)) ∧
        (∀ (l a : Fin k), l.val < a.val → L (Sum.inr w₀) (p l) ⬝ᵥ vK a = 0) ∧
        (∀ a : Fin k, L (Sum.inr w₀) (p a) ⬝ᵥ vK a ≠ 0) ∧
        (∀ (a : Fin k) (j : Fin N),
          localCoord L c Q (Sum.inr w₀) (vK a) j ≤
            localCoord L c Q (Sum.inr w₀) (vK a) (p a)) ∧
        (∀ (a : Fin k) (j : Fin N),
          localCoord L c Q (Sum.inr w₀) (vK a) j ≤
            (2 : ℝ) ^ ((a.val : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ)) *
              twistedLocalHeight L c Q (Sum.inr w₀) (y ⟨a.val, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, Fin.elim0, fun a _ _ ↦ Fin.elim0 a,
        fun a ↦ Fin.elim0 a, fun l ↦ Fin.elim0 l, fun a ↦ Fin.elim0 a,
        fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ k ih =>
      intro hk
      obtain ⟨vK, p, hp_inj, hv_span, hv_zero, hv_piv_ne, hv_piv_max, hv_bd⟩ :=
        ih (Nat.le_of_succ_le hk)
      let ak : Fin (N - 1) := ⟨k, by omega⟩
      have hinner : ∀ m : ℕ, (hm : m ≤ k) →
          ∃ t : Fin N → K,
            (t - y ak ∈ Submodule.span K (Set.range fun l : Fin m ↦ y ⟨l.val, by omega⟩)) ∧
            (∀ l : Fin k, l.val < m → L (Sum.inr w₀) (p l) ⬝ᵥ t = 0) ∧
            (∀ j : Fin N, localCoord L c Q (Sum.inr w₀) t j ≤
              (2 : ℝ) ^ ((m : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ)) *
                twistedLocalHeight L c Q (Sum.inr w₀) (y ak)) := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨y ak, by simp, fun l hl ↦ absurd hl (Nat.not_lt_zero _), fun j ↦ ?_⟩
          simpa using localCoord_le_twistedLocalHeight L c Q (Sum.inr w₀) (y ak) j
        | succ m ihm =>
          intro hm
          obtain ⟨t, ht_span, ht_zero, ht_bd⟩ := ihm (Nat.le_of_succ_le hm)
          let l₀ : Fin k := ⟨m, hm⟩
          let denom : K := L (Sum.inr w₀) (p l₀) ⬝ᵥ vK l₀
          have hdenom : denom ≠ 0 := hv_piv_ne l₀
          let c₀ : K := (L (Sum.inr w₀) (p l₀) ⬝ᵥ t) / denom
          let t' : Fin N → K := t - c₀ • vK l₀
          refine ⟨t', ?_, ?_, ?_⟩
          · have hsub1 : Submodule.span K (Set.range fun l : Fin m ↦ y ⟨l.val, by omega⟩) ≤
                Submodule.span K (Set.range fun l : Fin (m + 1) ↦ y ⟨l.val, by omega⟩) := by
              rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
              exact Submodule.subset_span ⟨⟨l.val, by omega⟩, rfl⟩
            have hv_mem : vK l₀ ∈
                Submodule.span K (Set.range fun l : Fin (m + 1) ↦ y ⟨l.val, by omega⟩) := by
              have h1 : vK l₀ - y ⟨m, by omega⟩ ∈
                  Submodule.span K (Set.range fun l : Fin (m + 1) ↦ y ⟨l.val, by omega⟩) :=
                hsub1 (hv_span l₀)
              have h2 : y ⟨m, by omega⟩ ∈
                  Submodule.span K (Set.range fun l : Fin (m + 1) ↦ y ⟨l.val, by omega⟩) :=
                Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩
              simpa [sub_add_cancel] using Submodule.add_mem _ h1 h2
            rw [show t' - y ak = (t - y ak) - c₀ • vK l₀ by dsimp only [t']; abel]
            exact Submodule.sub_mem _ (hsub1 ht_span) (Submodule.smul_mem _ _ hv_mem)
          · intro l hl
            have hdot : L (Sum.inr w₀) (p l) ⬝ᵥ t' =
                L (Sum.inr w₀) (p l) ⬝ᵥ t - c₀ * (L (Sum.inr w₀) (p l) ⬝ᵥ vK l₀) := by
              simp [t', dotProduct_sub, dotProduct_smul, smul_eq_mul]
            rw [hdot]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | heq
            · rw [ht_zero l hlt, hv_zero l l₀ hlt, mul_zero, sub_zero]
            · rw [show l = l₀ from Fin.ext heq]; dsimp only [c₀, denom]
              rw [div_mul_cancel₀ _ hdenom, sub_self]
          · intro j
            set Mm : ℝ := (2 : ℝ) ^ ((m : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ)) *
              twistedLocalHeight L c Q (Sum.inr w₀) (y ak)
            have hMm_nn : 0 ≤ Mm := mul_nonneg (Real.rpow_nonneg zero_le_two _)
              (twistedLocalHeight_nonneg hQ.le _ _)
            have hterm2 : localCoord L c Q (Sum.inr w₀) (-(c₀ • vK l₀)) j ≤ Mm := by
              have hQpos : 0 < Q ^ (-c (Sum.inr w₀) (p l₀)) := Real.rpow_pos_of_pos hQ _
              have hpiv_pos : 0 < localCoord L c Q (Sum.inr w₀) (vK l₀) (p l₀) :=
                mul_pos (normAbs_pos _ hdenom) hQpos
              have hneg : localCoord L c Q (Sum.inr w₀) (-(c₀ • vK l₀)) j =
                  normAbs (Sum.inr w₀) c₀ * localCoord L c Q (Sum.inr w₀) (vK l₀) j := by
                rw [← neg_smul, localCoord_smul, normAbs_neg]
              have hc₀_eq : normAbs (Sum.inr w₀) c₀ =
                  localCoord L c Q (Sum.inr w₀) t (p l₀) /
                    localCoord L c Q (Sum.inr w₀) (vK l₀) (p l₀) := by
                rw [show c₀ = (L (Sum.inr w₀) (p l₀) ⬝ᵥ t) / denom from rfl, map_div₀,
                  localCoord, localCoord, mul_div_mul_right _ _ hQpos.ne']
              rw [hneg, hc₀_eq, div_mul_eq_mul_div, div_le_iff₀ hpiv_pos]
              exact (mul_le_mul_of_nonneg_left (hv_piv_max l₀ j)
                (localCoord_nonneg L c hQ.le (Sum.inr w₀) t (p l₀))).trans
                (mul_le_mul_of_nonneg_right (ht_bd (p l₀)) hpiv_pos.le)
            let pair : Fin 2 → Fin N → K := ![t, -(c₀ • vK l₀)]
            have hsum_eq : t' = ∑ r : Fin 2, pair r := by
              simp [t', pair, Fin.sum_univ_two, sub_eq_add_neg]
            rw [hsum_eq]
            have hstep := localCoord_sum_le L c hQ (Sum.inr w₀) pair j hMm_nn
              (fun r ↦ by
                fin_cases r
                · exact ht_bd j
                · exact hterm2)
            refine hstep.trans_eq ?_
            simp only [infPlacePow, Fintype.card_fin, Nat.cast_ofNat, Mm, ← mul_assoc]
            congr 1; rw [← Real.rpow_add zero_lt_two]; congr 1; push_cast; ring
      obtain ⟨vNew, hvNew_span, hvNew_zero, hvNew_bd⟩ := hinner k le_rfl
      have hvNew_ne : vNew ≠ 0 := fun h0 ↦
        not_mem_span_prefix (show k < N - 1 by omega) hy (by simpa [h0, ak] using hvNew_span)
      have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      obtain ⟨pNew, hpNew_max⟩ :=
        Finite.exists_max (fun j : Fin N ↦ localCoord L c Q (Sum.inr w₀) vNew j)
      have hpNew_ne : L (Sum.inr w₀) pNew ⬝ᵥ vNew ≠ 0 := by
        have hpos := twistedLocalHeight_pos (c := c) hQ (hL (Sum.inr w₀)) hvNew_ne
        have hsup : twistedLocalHeight L c Q (Sum.inr w₀) vNew ≤
            localCoord L c Q (Sum.inr w₀) vNew pNew := by
          rw [twistedLocalHeight_def]; exact ciSup_le hpNew_max
        intro h0
        have hle := hpos.trans_le hsup
        rw [localCoord, h0, map_zero, zero_mul] at hle
        exact lt_irrefl 0 hle
      refine ⟨Fin.snoc vK vNew, Fin.snoc p pNew, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        cases a using Fin.lastCases with
        | last =>
          cases b using Fin.lastCases with
          | last => rfl
          | cast b₀ =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact absurd (hab ▸ hvNew_zero b₀ b₀.isLt) hpNew_ne
        | cast a₀ =>
          cases b using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
            exact absurd (hab.symm ▸ hvNew_zero a₀ a₀.isLt) hpNew_ne
          | cast b₀ =>
            simp only [Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (hp_inj hab)
      · exact Fin.lastCases (by simpa [ak] using hvNew_span) (fun a₀ ↦ by simpa using hv_span a₀)
      · intro l a hla
        cases a using Fin.lastCases with
        | last =>
          cases l using Fin.lastCases with
          | last => exact absurd hla (lt_irrefl _)
          | cast l₀ => simpa using hvNew_zero l₀ l₀.isLt
        | cast a₀ =>
          cases l using Fin.lastCases with
          | last => simp at hla; omega
          | cast l₀ => simpa using hv_zero l₀ a₀ (by simpa using hla)
      · exact Fin.lastCases (by simpa using hpNew_ne) (fun a₀ ↦ by simpa using hv_piv_ne a₀)
      · intro a j
        cases a using Fin.lastCases with
        | last => simpa using hpNew_max j
        | cast a₀ => simpa using hv_piv_max a₀ j
      · intro a j
        cases a using Fin.lastCases with
        | last => simpa [ak] using hvNew_bd j
        | cast a₀ => simpa using hv_bd a₀ j
  obtain ⟨vK, p, hp_inj, hv_span, hv_zero, _, _, hv_bd⟩ := hbuild (N - 1) le_rfl
  let S : Finset (Fin N) := Finset.univ.image p
  have hScard : S.card = N - 1 := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hcompl_pos : 0 < Sᶜ.card := by
    have := Finset.card_compl S; simp only [Fintype.card_fin, hScard] at this; omega
  obtain ⟨lastIdx, hlastIdx⟩ := Finset.card_pos.mp hcompl_pos
  have hlast_not : ∀ a : Fin (N - 1), p a ≠ lastIdx := fun a hEq ↦
    (Finset.mem_compl.mp hlastIdx) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, hEq⟩)
  let f : Fin N → Fin N := fun i ↦ if h : i.val < N - 1 then p ⟨i.val, h⟩ else lastIdx
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    dsimp only [f] at hEq
    split_ifs at hEq with h₁ h₂ h₂
    · exact Fin.ext (congrArg (fun x : Fin (N - 1) ↦ x.val) (hp_inj hEq))
    · exact absurd hEq (hlast_not _)
    · exact absurd hEq.symm (hlast_not _)
    · exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨vK, π, hv_span, ?_, hv_bd⟩
  intro i a hia
  have hi : i.val < N - 1 := lt_trans hia a.isLt
  rw [show π i = p ⟨i.val, hi⟩ by simp [π, f, hi]]
  exact hv_zero ⟨i.val, hi⟩ a hia

end StageOneElimination

/-! ### Stage 3 Helper: Lifting Simultaneous Approximations inside `AlgebraicClosure K` -/

section StageThreeApproxLift

private lemma lift_finite_to_algClosed {F₀ F₁ Ω : Type*} [Field F₀] [Field F₁] [Field Ω]
    [Algebra F₀ F₁] [Algebra F₀ Ω] [FiniteDimensional F₀ F₁] [IsAlgClosed Ω] :
    Nonempty (F₁ →ₐ[F₀] Ω) :=
  ⟨IsAlgClosed.lift⟩

private lemma finiteDimensional_fieldRange_restrict {K E F₁ Ω : Type*}
    [Field K] [Field E] [Field F₁] [Field Ω]
    [Algebra K E] [Algebra E F₁] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
    [FiniteDimensional K E] [FiniteDimensional E F₁] (φ : F₁ →ₐ[E] Ω) :
    let _ : Algebra K F₁ := ((algebraMap E F₁).comp (algebraMap K E)).toAlgebra
    have _ : IsScalarTower K E F₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    FiniteDimensional K (φ.restrictScalars K).fieldRange := by
  let _ : Algebra K F₁ := ((algebraMap E F₁).comp (algebraMap K E)).toAlgebra
  have _ : IsScalarTower K E F₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K F₁ := Module.Finite.trans E F₁
  exact (AlgEquiv.ofInjectiveField (φ.restrictScalars K)).toLinearEquiv.finiteDimensional

private lemma pullback_approx_factor {K E Fl F : Type*} [Field K]
    [Field E] [Field Fl] [NumberField Fl] [Field F] [NumberField F]
    [Algebra K E] [Algebra E Fl] [Algebra Fl F] [Algebra E F] [Algebra K F]
    [IsScalarTower K E F] [IsScalarTower E Fl F] [DecidableEq (InfinitePlace E)]
    (w₀ : InfinitePlace K) (WE : Finset (InfinitePlace E))
    (hWE : ∀ w : InfinitePlace E, w ∈ WE ↔ placeComap K E (Sum.inr w) = Sum.inr w₀)
    (γ : E) (ξl : Fl)
    (hprod : ∏ᶠ v : Place Fl,
      (match placeComap E Fl v with
        | Sum.inr w =>
          if w ∈ WE then max (1 : ℝ) (normAbs v (ξl - algebraMap E Fl γ))
          else max (1 : ℝ) (normAbs v ξl)
        | Sum.inl _ => max (1 : ℝ) (normAbs v ξl)) ≤ 5) :
    ∃ g : Place F → ℝ,
      (∀ u, 1 ≤ g u) ∧
      HasFiniteMulSupport g ∧
      ∏ᶠ u : Place F, g u ≤ 5 ∧
      (∀ u, placeComap K F u ≠ Sum.inr w₀ → normAbs u (algebraMap Fl F ξl) ≤ g u) ∧
      (∀ u, placeComap K F u = Sum.inr w₀ →
        normAbs u (algebraMap E F γ - algebraMap Fl F ξl) ≤ g u) := by
  let fl : Place Fl → ℝ := fun v ↦
    match placeComap E Fl v with
    | Sum.inr w =>
      if w ∈ WE then max (1 : ℝ) (normAbs v (ξl - algebraMap E Fl γ))
      else max (1 : ℝ) (normAbs v ξl)
    | Sum.inl _ => max (1 : ℝ) (normAbs v ξl)
  have hfl_1 : ∀ v, 1 ≤ fl v := fun v ↦ by
    dsimp only [fl]
    cases h : placeComap E Fl v with
    | inl _ => exact le_max_left _ _
    | inr w => dsimp only; split_ifs <;> exact le_max_left _ _
  have hfl_fin : HasFiniteMulSupport fl := by
    have hinf_fin : ((Sum.inr : InfinitePlace Fl → Place Fl) '' Set.univ).Finite :=
      (Set.finite_univ).image Sum.inr
    rcases eq_or_ne ξl 0 with h0 | hne
    · refine hinf_fin.subset ?_
      rintro (p | w) hv
      · exact absurd (by simp [fl, h0]) hv
      · exact ⟨w, Set.mem_univ w, rfl⟩
    · refine (hinf_fin.union (hasFiniteMulSupport_normAbs hne)).subset ?_
      rintro (p | w) hv
      · right; intro h1; exact hv (by simp [fl, h1])
      · left; exact ⟨w, Set.mem_univ w, rfl⟩
  have hrpow_max_one : ∀ {a α : ℝ}, 0 ≤ a → 0 ≤ α → (max 1 a) ^ α = max 1 (a ^ α) := by
    intro a α ha hα
    refine le_antisymm ?_ (max_le (Real.one_le_rpow (le_max_left _ _) hα)
      (Real.rpow_le_rpow ha (le_max_right _ _) hα))
    rcases le_total 1 a with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h, Real.one_rpow]; exact le_max_left _ _
  refine ⟨pullbackPlaceFactor Fl F fl, one_le_pullbackPlaceFactor Fl F hfl_1,
    hasFiniteMulSupport_pullbackPlaceFactor Fl F hfl_fin,
    (finprod_pullbackPlaceFactor Fl F
      (fun v ↦ lt_of_lt_of_le zero_lt_one (hfl_1 v)) hfl_fin).trans_le hprod, ?_, ?_⟩
  · intro u hu
    rw [pullbackPlaceFactor_def]
    have hval : fl (placeComap Fl F u) = max 1 (normAbs (placeComap Fl F u) ξl) := by
      dsimp only [fl]
      rw [placeComap_trans E Fl F u]
      cases hEFu : placeComap E F u with
      | inl _ => rfl
      | inr w =>
        have hw : w ∉ WE := fun hw ↦ hu (by
          rw [← placeComap_trans K E F u, hEFu]; exact (hWE w).mp hw)
        simp [hw]
    rw [hval, hrpow_max_one (normAbs_nonneg _ _) (by positivity), ← normAbs_algebraMap Fl F u]
    exact le_max_right _ _
  · intro u hu
    rw [pullbackPlaceFactor_def]
    have hval : fl (placeComap Fl F u) =
        max 1 (normAbs (placeComap Fl F u) (ξl - algebraMap E Fl γ)) := by
      dsimp only [fl]
      rw [placeComap_trans E Fl F u]
      cases hEFu : placeComap E F u with
      | inl p =>
        exfalso
        have hK := placeComap_trans K E F u
        rw [hEFu, hu, placeComap_inl] at hK
        exact Sum.inl_ne_inr hK
      | inr w =>
        have hw : w ∈ WE := (hWE w).mpr (by rw [← hEFu, placeComap_trans K E F u, hu])
        simp [hw]
    have hsub : algebraMap Fl F (ξl - algebraMap E Fl γ) =
        -(algebraMap E F γ - algebraMap Fl F ξl) := by
      rw [map_sub, ← IsScalarTower.algebraMap_apply E Fl F γ, neg_sub]
    rw [hval, hrpow_max_one (normAbs_nonneg _ _) (by positivity), ← normAbs_algebraMap Fl F u,
      hsub, normAbs_neg]
    exact le_max_right _ _

private theorem exists_approx_family_over_intermediateField
    {K : Type*} [Field K] [NumberField K] (w₀ : InfinitePlace K)
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (k : ℕ) (γ : Fin k → E) :
    let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
    ∃ (F : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K F) (hEF : E ≤ F),
      let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
      ∃ (ξ : Fin k → F) (g : Fin k → Place F → ℝ),
        (∀ l u, 1 ≤ g l u) ∧
        (∀ l, HasFiniteMulSupport (g l)) ∧
        (∀ l, ∏ᶠ u : Place F, g l u ≤ 5) ∧
        (∀ l u, placeComap K F u ≠ Sum.inr w₀ → normAbs u (ξ l) ≤ g l u) ∧
        (∀ l u, placeComap K F u = Sum.inr w₀ →
          normAbs u (IntermediateField.inclusion hEF (γ l) - ξ l) ≤ g l u) := by
  classical
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  let WE : Finset (InfinitePlace E) :=
    Finset.univ.filter fun w : InfinitePlace E ↦ placeComap K E (Sum.inr w) = Sum.inr w₀
  have hWE : ∀ w : InfinitePlace E, w ∈ WE ↔ placeComap K E (Sum.inr w) = Sum.inr w₀ := by
    intro w; simp [WE]
  choose Fl hfinFl ξl hprodFl using fun l : Fin k ↦ exists_approx_global_prod_le WE (γ l)
  have hlift : ∀ l : Fin k, Nonempty (Fl l →ₐ[E] AlgebraicClosure K) := fun l ↦ by
    have _ := hfinFl l; exact lift_finite_to_algClosed
  let φ : ∀ l : Fin k, Fl l →ₐ[E] AlgebraicClosure K := fun l ↦ (hlift l).some
  let Fl' : Fin k → IntermediateField K (AlgebraicClosure K) := fun l ↦
    let _ : Algebra K (Fl l) := ((algebraMap E (Fl l)).comp (algebraMap K E)).toAlgebra
    have _ : IsScalarTower K E (Fl l) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    ((φ l).restrictScalars K).fieldRange
  have hfinFl' : ∀ l : Fin k, FiniteDimensional K (Fl' l) := fun l ↦ by
    have _ := hfinFl l; exact finiteDimensional_fieldRange_restrict (φ l)
  let F : IntermediateField K (AlgebraicClosure K) := E ⊔ ⨆ l : Fin k, Fl' l
  have _ : FiniteDimensional K ↥(⨆ l : Fin k, Fl' l) := compositum_finiteDimensional Fl' hfinFl'
  have hfinF : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_sup E (⨆ l : Fin k, Fl' l)
  have hEF : E ≤ F := le_sup_left
  let _ : NumberField F := numberField_of_finiteDimensional (K := K) (E := F)
  let inclEF : E →ₐ[K] F := IntermediateField.inclusion hEF
  let _ : Algebra E F := inclEF.toRingHom.toAlgebra
  have _ : IsScalarTower K E F :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (inclEF.commutes x).symm
  have hmemF : ∀ (l : Fin k) (x : Fl l), φ l x ∈ F := fun l x ↦
    (le_iSup Fl' l |>.trans le_sup_right) ⟨x, rfl⟩
  let ψ : ∀ l : Fin k, Fl l →ₐ[E] F := fun l ↦
    { toFun := fun x ↦ ⟨φ l x, hmemF l x⟩
      map_one' := Subtype.ext (map_one (φ l))
      map_mul' := fun x y ↦ Subtype.ext (map_mul (φ l) x y)
      map_zero' := Subtype.ext (map_zero (φ l))
      map_add' := fun x y ↦ Subtype.ext (map_add (φ l) x y)
      commutes' := fun a ↦ Subtype.ext ((φ l).commutes a) }
  have hex_g : ∀ l : Fin k, ∃ g : Place F → ℝ,
      (∀ u, 1 ≤ g u) ∧ HasFiniteMulSupport g ∧ ∏ᶠ u : Place F, g u ≤ 5 ∧
      (∀ u, placeComap K F u ≠ Sum.inr w₀ → normAbs u (ψ l (ξl l)) ≤ g u) ∧
      (∀ u, placeComap K F u = Sum.inr w₀ →
        normAbs u (IntermediateField.inclusion hEF (γ l) - ψ l (ξl l)) ≤ g u) := by
    intro l
    have _ := hfinFl l
    let _ : NumberField (Fl l) := numberField_of_finiteDimensional (K := E) (E := Fl l)
    let _ : Algebra (Fl l) F := (ψ l).toRingHom.toAlgebra
    have _ : IsScalarTower E (Fl l) F :=
      IsScalarTower.of_algebraMap_eq fun a ↦ ((ψ l).commutes a).symm
    exact pullback_approx_factor w₀ WE hWE (γ l) (ξl l) (hprodFl l)
  choose g hg1 hgfin hgprod hgaway hgabove using hex_g
  exact ⟨F, hfinF, hEF, fun l ↦ ψ l (ξl l), g, hg1, hgfin, hgprod, hgaway, hgabove⟩

end StageThreeApproxLift

/-! ### Main Public Theorems: Evertse's Absolute Triangularization Lemma -/

section TriangularBasis

private lemma stage3_const_le {N : ℕ} (hN : 2 ≤ N) :
    (2 : ℝ) ^ N * ((N - 1).factorial : ℝ) * (5 : ℝ) ^ ((N - 1) * (N - 2) / 2) ≤
      ((10 * N : ℕ) : ℝ) ^ (N ^ 2) := by
  suffices hnat : 2 ^ N * (N - 1).factorial * 5 ^ ((N - 1) * (N - 2) / 2) ≤ (10 * N) ^ (N ^ 2) by
    exact_mod_cast hnat
  have h1 : N ≤ N ^ 2 := by nlinarith
  have h2 : (N - 1) * (N - 2) / 2 ≤ N ^ 2 := by
    have hle1 : (N - 1) * (N - 2) / 2 ≤ (N - 1) * (N - 2) := Nat.div_le_self _ _
    have hle2 : (N - 1) * (N - 2) ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    simpa [sq] using hle1.trans hle2
  have h3 : (N - 1).factorial ≤ N ^ (N ^ 2) :=
    calc (N - 1).factorial
        ≤ (N - 1) ^ (N - 1) := Nat.factorial_le_pow (N - 1)
      _ ≤ N ^ (N - 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ N ^ (N ^ 2) := Nat.pow_le_pow_right (by omega) ((Nat.sub_le N 1).trans h1)
  calc 2 ^ N * (N - 1).factorial * 5 ^ ((N - 1) * (N - 2) / 2)
      ≤ 2 ^ (N ^ 2) * N ^ (N ^ 2) * 5 ^ (N ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h1) h3)
          (Nat.pow_le_pow_right (by omega) h2)
    _ = (2 * N * 5) ^ (N ^ 2) := by rw [← mul_pow, ← mul_pow]
    _ = (10 * N) ^ (N ^ 2) := by congr 1; ring

private lemma tri_exponent_succ (k : ℕ) :
    k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
  have hev1 : 2 ∣ k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · refine ⟨(2 * m + 1) * m, ?_⟩
      have : 2 * m + 1 - 1 = 2 * m := by omega
      rw [this]; ring
  have hev2 : 2 ∣ (k + 1) * k := by rw [mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
  have h1 := Nat.mul_div_cancel' hev1
  have h2 := Nat.mul_div_cancel' hev2
  have hmul : k * (k - 1) + 2 * k = (k + 1) * k := by
    cases k with
    | zero => simp
    | succ k => simp; ring
  omega

private def Stage3Inv {K : Type*} [Field K] [NumberField K]
    (w₀ : InfinitePlace K) {N : ℕ} (L : Place K → Fin N → Fin N → K) (c : Place K → Fin N → ℝ)
    (Q : ℝ) (μ : Fin (N - 1) → ℝ) (π : Equiv.Perm (Fin N))
    (E₀ : IntermediateField K (AlgebraicClosure K)) (z vE : Fin (N - 1) → Fin N → E₀)
    (k : ℕ) (hk : k ≤ N - 1)
    (Ek : IntermediateField K (AlgebraicClosure K)) [NumberField Ek] (hE₀ : E₀ ≤ Ek)
    (w : Fin k → Fin N → Ek) (Ak : Place Ek → ℝ) : Prop :=
  LinearIndependent Ek w ∧
  Submodule.span Ek (Set.range w) =
    Submodule.span Ek (Set.range fun l : Fin k ↦
      fun j : Fin N ↦ IntermediateField.inclusion hE₀ (z ⟨l.val, by omega⟩ j)) ∧
  (∀ u, 1 ≤ Ak u) ∧
  HasFiniteMulSupport Ak ∧
  ∏ᶠ u : Place Ek, Ak u ≤ (2 : ℝ) ^ N * (k.factorial : ℝ) * (5 : ℝ) ^ (k * (k - 1) / 2) ∧
  (∀ (a : Fin (N - 1)) (u : Place Ek), placeComap K Ek u ≠ Sum.inr w₀ → ∀ j : Fin N,
    localCoord (pullbackForms K Ek L) (pullbackWeights K Ek c) Q u
      (fun j' ↦ IntermediateField.inclusion hE₀ (z a j')) j ≤ Ak u) ∧
  (∀ (a : Fin (N - 1)) (u : Place Ek), placeComap K Ek u = Sum.inr w₀ → ∀ j : Fin N,
    localCoord (pullbackForms K Ek L) (pullbackWeights K Ek c) Q u
      (fun j' ↦ IntermediateField.inclusion hE₀ (vE a j')) j ≤
      Ak u * (μ a) ^ ((placeLocalDeg K Ek u : ℝ) / (Module.finrank K Ek : ℝ))) ∧
  (∀ (l : Fin k) (u : Place Ek), placeComap K Ek u ≠ Sum.inr w₀ → ∀ j : Fin N,
    localCoord (pullbackForms K Ek L) (pullbackWeights K Ek c) Q u (w l) j ≤ Ak u) ∧
  (∀ (l : Fin k) (u : Place Ek), placeComap K Ek u = Sum.inr w₀ → ∀ i : Fin N,
    localCoord (pullbackForms K Ek L) (pullbackWeights K Ek c) Q u (w l) (π i) ≤
      Ak u * (μ ⟨min i.val l.val, by omega⟩) ^
        ((placeLocalDeg K Ek u : ℝ) / (Module.finrank K Ek : ℝ)))

private theorem stage3_gluing_step {K : Type*} [Field K] [NumberField K]
    (w₀ : InfinitePlace K) {N : ℕ}
    {L : Place K → Fin N → Fin N → K} {c : Place K → Fin N → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {μ : Fin (N - 1) → ℝ} (hμ_pos : ∀ a, 0 < μ a) (hmono : Monotone μ)
    (π : Equiv.Perm (Fin N))
    (E₀ : IntermediateField K (AlgebraicClosure K))
    (z vE : Fin (N - 1) → Fin N → E₀) (hz_li : LinearIndependent E₀ z)
    (hzv_span : ∀ a : Fin (N - 1),
      z a - vE a ∈ Submodule.span E₀ (Set.range fun l : Fin a.val ↦ z ⟨l.val, by omega⟩))
    (hvE_zero : ∀ (i : Fin N) (a : Fin (N - 1)), i.val < a.val →
      (fun j ↦ algebraMap K E₀ (L (Sum.inr w₀) (π i) j)) ⬝ᵥ vE a = 0)
    {k : ℕ} (hk : k + 1 ≤ N - 1)
    (Ek : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K Ek] [NumberField Ek]
    (hE₀ : E₀ ≤ Ek) (w : Fin k → Fin N → Ek) (Ak : Place Ek → ℝ)
    (hinv : Stage3Inv w₀ L c Q μ π E₀ z vE k (Nat.le_of_succ_le hk) Ek hE₀ w Ak) :
    ∃ (Ek1 : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K Ek1)
      (hE₀' : E₀ ≤ Ek1),
      let _ : NumberField Ek1 := numberField_of_finiteDimensional (K := K) (E := Ek1)
      ∃ (w' : Fin (k + 1) → Fin N → Ek1) (Ak1 : Place Ek1 → ℝ),
        Stage3Inv w₀ L c Q μ π E₀ z vE (k + 1) hk Ek1 hE₀' w' Ak1 := by
  classical
  rcases hinv with ⟨hw_li, hw_span, hAk1, hAkfin, hAkprod, hAk_z, hAk_vE, hAk_w_away, hAk_w_above⟩
  let ak : Fin (N - 1) := ⟨k, by omega⟩
  let zk : Fin N → Ek := fun j ↦ IntermediateField.inclusion hE₀ (z ak j)
  let vk : Fin N → Ek := fun j ↦ IntermediateField.inclusion hE₀ (vE ak j)
  have hzk_vk_mem : zk - vk ∈ Submodule.span Ek (Set.range w) := by
    rw [hw_span]
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun E₀).mp (hzv_span ak)
    refine (Submodule.mem_span_range_iff_exists_fun Ek).mpr
      ⟨fun l ↦ IntermediateField.inclusion hE₀ (r l), ?_⟩
    funext j
    have hj := congrFun hr j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hj ⊢
    rw [show zk j - vk j = IntermediateField.inclusion hE₀ (z ak j - vE ak j) from
      (map_sub (IntermediateField.inclusion hE₀) _ _).symm, ← hj, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (map_mul (IntermediateField.inclusion hE₀) _ _).symm
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun Ek).mp hzk_vk_mem
  obtain ⟨Ek1, hfinEk1, hstep, ξ, g, hg1, hgfin, hgprod, hg_away, hg_above⟩ :=
    exists_approx_family_over_intermediateField w₀ Ek k γ
  let _ : NumberField Ek1 := numberField_of_finiteDimensional (K := K) (E := Ek1)
  let inclStep : Ek →ₐ[K] Ek1 := IntermediateField.inclusion hstep
  let _ : Algebra Ek Ek1 := inclStep.toRingHom.toAlgebra
  have _ : IsScalarTower K Ek Ek1 :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (inclStep.commutes x).symm
  have hE₀' : E₀ ≤ Ek1 := hE₀.trans hstep
  let incl₀ : E₀ →ₐ[K] Ek1 := IntermediateField.inclusion hE₀'
  let wLift : Fin k → Fin N → Ek1 := fun l j ↦ inclStep (w l j)
  let zk' : Fin N → Ek1 := fun j ↦ incl₀ (z ak j)
  let vk' : Fin N → Ek1 := fun j ↦ incl₀ (vE ak j)
  let wNew : Fin N → Ek1 := zk' - ∑ l : Fin k, ξ l • wLift l
  have hwNew_alt : wNew = vk' + ∑ l : Fin k, (inclStep (γ l) - ξ l) • wLift l := by
    funext j
    have hj := congrFun hγ j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
      wNew, wLift, zk', vk'] at hj ⊢
    have hmap : incl₀ (z ak j) - incl₀ (vE ak j) =
        ∑ l : Fin k, inclStep (γ l) * inclStep (w l j) := by
      have h1 : incl₀ (z ak j) - incl₀ (vE ak j) = inclStep (zk j - vk j) := by
        rw [map_sub]; rfl
      rw [h1, ← hj, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ map_mul inclStep _ _
    have hdiff : ∑ l : Fin k, (inclStep (γ l) - ξ l) * inclStep (w l j) =
        (∑ l : Fin k, inclStep (γ l) * inclStep (w l j)) -
          ∑ l : Fin k, ξ l * inclStep (w l j) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hdiff, ← hmap]; ring
  let w' : Fin (k + 1) → Fin N → Ek1 := Fin.snoc wLift wNew
  let Apull : Place Ek1 → ℝ := pullbackPlaceFactor Ek Ek1 Ak
  let T : Place Ek1 → ℝ := infPlacePow Ek1 ((k + 1 : ℕ) : ℝ)
  let G : Place Ek1 → ℝ := fun u ↦ ∏ l : Fin k, g l u
  let Ak1 : Place Ek1 → ℝ := fun u ↦ Apull u * T u * G u
  have hApull_1 : ∀ u, 1 ≤ Apull u := one_le_pullbackPlaceFactor Ek Ek1 hAk1
  have hT_1 : ∀ u, 1 ≤ T u := one_le_infPlacePow Ek1 (by exact_mod_cast Nat.succ_pos k)
  have hG_1 : ∀ u, 1 ≤ G u := fun u ↦ one_le_finset_prod Finset.univ fun l _ ↦ hg1 l u
  have hApull_le : ∀ u, Apull u ≤ Ak1 u := fun u ↦ by
    dsimp only [Ak1]; rw [mul_assoc]
    exact le_mul_of_one_le_right (zero_le_one.trans (hApull_1 u))
      (one_le_mul_of_one_le_of_one_le (hT_1 u) (hG_1 u))
  have hApull_fin : HasFiniteMulSupport Apull :=
    hasFiniteMulSupport_pullbackPlaceFactor Ek Ek1 hAkfin
  have hT_fin : HasFiniteMulSupport T := hasFiniteMulSupport_infPlacePow Ek1 _
  have hAT_fin : HasFiniteMulSupport (fun u ↦ Apull u * T u) := hApull_fin.mul hT_fin
  have hG_fin : HasFiniteMulSupport G := by
    refine (Set.finite_iUnion fun l : Fin k ↦ hgfin l).subset fun u hu ↦ ?_
    by_contra hnot
    exact hu (Finset.prod_eq_one fun l _ ↦ by
      by_contra hne; exact hnot (Set.mem_iUnion.mpr ⟨l, hne⟩))
  have hAk1_prod : ∏ᶠ u : Place Ek1, Ak1 u ≤
      (2 : ℝ) ^ N * ((k + 1).factorial : ℝ) * (5 : ℝ) ^ ((k + 1) * k / 2) := by
    have hApull_prod : ∏ᶠ u : Place Ek1, Apull u ≤
        (2 : ℝ) ^ N * (k.factorial : ℝ) * (5 : ℝ) ^ (k * (k - 1) / 2) :=
      (finprod_pullbackPlaceFactor Ek Ek1
        (fun v ↦ lt_of_lt_of_le zero_lt_one (hAk1 v)) hAkfin).trans_le hAkprod
    have hT_prod : ∏ᶠ u : Place Ek1, T u = ((k + 1 : ℕ) : ℝ) :=
      finprod_infPlacePow Ek1 (Nat.cast_pos.mpr (Nat.succ_pos k))
    have hG_prod : ∏ᶠ u : Place Ek1, G u ≤ (5 : ℝ) ^ k := by
      dsimp only [G]
      rw [finprod_prod_comm Finset.univ (fun u l ↦ g l u) (fun l _ ↦ hgfin l)]
      calc ∏ l : Fin k, ∏ᶠ u : Place Ek1, g l u
          ≤ ∏ _l : Fin k, (5 : ℝ) :=
            Finset.prod_le_prod₀ (fun l _ ↦ finprod_nonneg fun u ↦
              zero_le_one.trans (hg1 l u)) (fun l _ ↦ hgprod l)
        _ = (5 : ℝ) ^ k := by simp
    dsimp only [Ak1]
    rw [finprod_mul_distrib hAT_fin hG_fin, finprod_mul_distrib hApull_fin hT_fin, hT_prod]
    calc (∏ᶠ u, Apull u) * ((k + 1 : ℕ) : ℝ) * ∏ᶠ u, G u
        ≤ ((2 : ℝ) ^ N * (k.factorial : ℝ) * (5 : ℝ) ^ (k * (k - 1) / 2)) *
            ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right hApull_prod (Nat.cast_nonneg _))
            hG_prod (finprod_nonneg fun u ↦ zero_le_one.trans (hG_1 u)) (by positivity)
      _ = (2 : ℝ) ^ N * ((k + 1).factorial : ℝ) * (5 : ℝ) ^ ((k + 1) * k / 2) := by
          rw [Nat.factorial_succ, Nat.cast_mul, ← tri_exponent_succ k, pow_add]; ring
  have hwLift_li : LinearIndependent Ek1 wLift :=
    linearIndependent_map_ringHom inclStep.toRingHom hw_li
  have hwLift_span : Submodule.span Ek1 (Set.range wLift) =
      Submodule.span Ek1 (Set.range fun l : Fin k ↦ fun j ↦ incl₀ (z ⟨l.val, by omega⟩ j)) :=
    span_map_ringHom_eq inclStep.toRingHom hw_span
  have hwNew_not : wNew ∉ Submodule.span Ek1 (Set.range wLift) := by
    intro hmem
    have hsum_mem : (∑ l : Fin k, ξ l • wLift l) ∈ Submodule.span Ek1 (Set.range wLift) :=
      Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hzk_mem : zk' ∈ Submodule.span Ek1
        (Set.range fun l : Fin k ↦ fun j ↦ incl₀ (z ⟨l.val, by omega⟩ j)) := by
      rw [← hwLift_span]
      simpa [wNew, sub_add_cancel] using Submodule.add_mem _ hmem hsum_mem
    exact not_mem_span_prefix (show k < N - 1 by omega)
      (linearIndependent_map_ringHom incl₀.toRingHom hz_li) hzk_mem
  have hw'_span : Submodule.span Ek1 (Set.range w') =
      Submodule.span Ek1 (Set.range fun l : Fin (k + 1) ↦
        fun j : Fin N ↦ incl₀ (z ⟨l.val, by omega⟩ j)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      have hsub : Submodule.span Ek1 (Set.range wLift) ≤
          Submodule.span Ek1 (Set.range fun r : Fin (k + 1) ↦
            fun j ↦ incl₀ (z ⟨r.val, by omega⟩ j)) := by
        rw [hwLift_span, Submodule.span_le]; rintro _ ⟨r, rfl⟩
        exact Submodule.subset_span ⟨⟨r.val, by omega⟩, rfl⟩
      cases l using Fin.lastCases with
      | last =>
        simp only [w', Fin.snoc_last, wNew]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩)
          (hsub (Submodule.sum_mem _ fun r _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)))
      | cast l₀ => simp only [w', Fin.snoc_castSucc]; exact hsub (Submodule.subset_span ⟨l₀, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      have hsub : Submodule.span Ek1 (Set.range wLift) ≤ Submodule.span Ek1 (Set.range w') := by
        rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
        exact Submodule.subset_span ⟨r.castSucc, by simp [w']⟩
      cases l using Fin.lastCases with
      | last =>
        have h1 : wNew ∈ Submodule.span Ek1 (Set.range w') :=
          Submodule.subset_span ⟨Fin.last k, by simp [w']⟩
        have h2 : (∑ r : Fin k, ξ r • wLift r) ∈ Submodule.span Ek1 (Set.range w') :=
          hsub (Submodule.sum_mem _ fun r _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
        simpa [wNew, sub_add_cancel, zk', ak] using Submodule.add_mem _ h1 h2
      | cast l₀ => apply hsub; rw [hwLift_span]; exact Submodule.subset_span ⟨l₀, rfl⟩
  have hpull_z : ∀ (a : Fin (N - 1)) (u : Place Ek1), placeComap K Ek1 u ≠ Sum.inr w₀ →
      ∀ j : Fin N, localCoord (pullbackForms K Ek1 L) (pullbackWeights K Ek1 c) Q u
        (fun j' ↦ incl₀ (z a j')) j ≤ Apull u := fun a u hu j ↦
    localCoord_pullback_tower_away w₀ L c hQ
      (fun j' ↦ IntermediateField.inclusion hE₀ (z a j')) j Ak (fun v hv ↦ hAk_z a v hv j) u hu
  have hpull_vE : ∀ (a : Fin (N - 1)) (u : Place Ek1), placeComap K Ek1 u = Sum.inr w₀ →
      ∀ j : Fin N, localCoord (pullbackForms K Ek1 L) (pullbackWeights K Ek1 c) Q u
        (fun j' ↦ incl₀ (vE a j')) j ≤
        Apull u * (μ a) ^ ((placeLocalDeg K Ek1 u : ℝ) / (Module.finrank K Ek1 : ℝ)) :=
    fun a u hu j ↦ localCoord_pullback_tower_above w₀ L c hQ
      (fun j' ↦ IntermediateField.inclusion hE₀ (vE a j')) j
      (fun v ↦ zero_le_one.trans (hAk1 v)) (hμ_pos a).le (fun v hv ↦ hAk_vE a v hv j) u hu
  have hpull_w_away : ∀ (l : Fin k) (u : Place Ek1), placeComap K Ek1 u ≠ Sum.inr w₀ →
      ∀ j : Fin N, localCoord (pullbackForms K Ek1 L) (pullbackWeights K Ek1 c) Q u
        (wLift l) j ≤ Apull u := fun l u hu j ↦
    localCoord_pullback_tower_away w₀ L c hQ (w l) j Ak (fun v hv ↦ hAk_w_away l v hv j) u hu
  have hpull_w_above : ∀ (l : Fin k) (u : Place Ek1), placeComap K Ek1 u = Sum.inr w₀ →
      ∀ i : Fin N, localCoord (pullbackForms K Ek1 L) (pullbackWeights K Ek1 c) Q u
        (wLift l) (π i) ≤
        Apull u * (μ ⟨min i.val l.val, by omega⟩) ^
          ((placeLocalDeg K Ek1 u : ℝ) / (Module.finrank K Ek1 : ℝ)) := fun l u hu i ↦
    localCoord_pullback_tower_above w₀ L c hQ (w l) (π i)
      (fun v ↦ zero_le_one.trans (hAk1 v)) (hμ_pos _).le (fun v hv ↦ hAk_w_above l v hv i) u hu
  have hg_le_G : ∀ (l : Fin k) (u : Place Ek1), g l u ≤ G u := fun l u ↦ by
    dsimp only [G]
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ g r u) (Finset.mem_univ l)]
    exact le_mul_of_one_le_right (zero_le_one.trans (hg1 l u))
      (one_le_finset_prod _ fun r _ ↦ hg1 r u)
  refine ⟨Ek1, hfinEk1, hE₀', w', Ak1, linearIndependent_snoc hwLift_li hwNew_not, hw'_span,
    fun u ↦ (hApull_1 u).trans (hApull_le u), hAT_fin.mul hG_fin, hAk1_prod,
    fun a u hu j ↦ (hpull_z a u hu j).trans (hApull_le u),
    fun a u hu j ↦ (hpull_vE a u hu j).trans
      (mul_le_mul_of_nonneg_right (hApull_le u) (Real.rpow_nonneg (hμ_pos a).le _)), ?_, ?_⟩
  · intro l u hu j
    cases l using Fin.lastCases with
    | last =>
      simp only [w', Fin.snoc_last]
      let terms : Fin (k + 1) → Fin N → Ek1 := Fin.snoc (fun r : Fin k ↦ (-ξ r) • wLift r) zk'
      have hsum_eq : wNew = ∑ r : Fin (k + 1), terms r := by
        rw [Fin.sum_univ_castSucc]
        simp only [terms, Fin.snoc_castSucc, Fin.snoc_last, wNew, neg_smul,
          Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]
      rw [hsum_eq]
      have hB_nn : 0 ≤ Apull u * G u :=
        mul_nonneg (zero_le_one.trans (hApull_1 u)) (zero_le_one.trans (hG_1 u))
      have hstep_bd := localCoord_sum_le (pullbackForms K Ek1 L) (pullbackWeights K Ek1 c) hQ u
        terms j hB_nn (Fin.lastCases
          (by
            simpa only [terms, Fin.snoc_last] using (hpull_z ak u hu j).trans
              (le_mul_of_one_le_right (zero_le_one.trans (hApull_1 u)) (hG_1 u)))
          (fun r ↦ by
            simp only [terms, Fin.snoc_castSucc, localCoord_smul, normAbs_neg]
            calc normAbs u (ξ r) *
                  localCoord (pullbackForms K Ek1 L) (pullbackWeights K Ek1 c) Q u (wLift r) j
                ≤ g r u * Apull u :=
                  mul_le_mul (hg_away r u hu) (hpull_w_away r u hu j)
                    (localCoord_nonneg _ _ hQ.le _ _ _) (zero_le_one.trans (hg1 r u))
              _ ≤ G u * Apull u :=
                  mul_le_mul_of_nonneg_right (hg_le_G r u) (zero_le_one.trans (hApull_1 u))
              _ = Apull u * G u := mul_comm _ _))
      refine hstep_bd.trans_eq ?_
      simp only [Ak1, T, Fintype.card_fin]; ring
    | cast l₀ =>
      simpa only [w', Fin.snoc_castSucc] using (hpull_w_away l₀ u hu j).trans (hApull_le u)
  · intro l u hu i
    cases l using Fin.lastCases with
    | last =>
      simp only [w', Fin.snoc_last, Fin.val_last]
      set α : ℝ := (placeLocalDeg K Ek1 u : ℝ) / (Module.finrank K Ek1 : ℝ)
      set Htarget : ℝ := (μ ⟨min i.val k, by omega⟩) ^ α
      have hH_nn : 0 ≤ Htarget := Real.rpow_nonneg (hμ_pos _).le _
      let terms : Fin (k + 1) → Fin N → Ek1 :=
        Fin.snoc (fun r : Fin k ↦ (inclStep (γ r) - ξ r) • wLift r) vk'
      have hsum_eq : wNew = ∑ r : Fin (k + 1), terms r := by
        rw [hwNew_alt, Fin.sum_univ_castSucc]
        simp only [terms, Fin.snoc_castSucc, Fin.snoc_last, add_comm]
      rw [hsum_eq]
      have hB_nn : 0 ≤ Apull u * G u * Htarget :=
        mul_nonneg (mul_nonneg (zero_le_one.trans (hApull_1 u))
          (zero_le_one.trans (hG_1 u))) hH_nn
      have hstep_bd := localCoord_sum_le (pullbackForms K Ek1 L) (pullbackWeights K Ek1 c) hQ u
        terms (π i) hB_nn (Fin.lastCases
          (by
            simp only [terms, Fin.snoc_last]
            by_cases hik : i.val < k
            · have hdot0 : pullbackForms K Ek1 L u (π i) ⬝ᵥ vk' = 0 := by
                have heq : pullbackForms K Ek1 L u (π i) ⬝ᵥ vk' =
                    incl₀ ((fun j ↦ algebraMap K E₀ (L (Sum.inr w₀) (π i) j)) ⬝ᵥ vE ak) := by
                  simp only [dotProduct, pullbackForms_def, hu, vk', map_sum, map_mul]
                  exact Finset.sum_congr rfl fun j _ ↦ by rw [incl₀.commutes]
                rw [heq, hvE_zero i ak hik, map_zero]
              simp only [localCoord, hdot0, map_zero, zero_mul]
              exact hB_nn
            · have hmin : (⟨min i.val k, by omega⟩ : Fin (N - 1)) = ak :=
                Fin.ext (by simp [ak]; omega)
              have hHt : Htarget = (μ ak) ^ α := by dsimp only [Htarget]; rw [hmin]
              rw [hHt]
              exact (hpull_vE ak u hu (π i)).trans (mul_le_mul_of_nonneg_right
                (le_mul_of_one_le_right (zero_le_one.trans (hApull_1 u)) (hG_1 u))
                (Real.rpow_nonneg (hμ_pos _).le _)))
          (fun r ↦ by
            simp only [terms, Fin.snoc_castSucc, localCoord_smul]
            have hμ_le : μ ⟨min i.val r.val, by omega⟩ ≤ μ ⟨min i.val k, by omega⟩ :=
              hmono (show (⟨min i.val r.val, by omega⟩ : Fin (N - 1)) ≤
                ⟨min i.val k, by omega⟩ from min_le_min_left i.val r.isLt.le)
            have hH_le : (μ ⟨min i.val r.val, by omega⟩) ^ α ≤ Htarget :=
              Real.rpow_le_rpow (hμ_pos _).le hμ_le (by positivity)
            calc normAbs u (inclStep (γ r) - ξ r) *
                  localCoord (pullbackForms K Ek1 L) (pullbackWeights K Ek1 c) Q u
                    (wLift r) (π i)
                ≤ g r u * (Apull u * (μ ⟨min i.val r.val, by omega⟩) ^ α) :=
                  mul_le_mul (hg_above r u hu) (hpull_w_above r u hu i)
                    (localCoord_nonneg _ _ hQ.le _ _ _) (zero_le_one.trans (hg1 r u))
              _ ≤ G u * (Apull u * Htarget) :=
                  mul_le_mul (hg_le_G r u)
                    (mul_le_mul_of_nonneg_left hH_le (zero_le_one.trans (hApull_1 u)))
                    (mul_nonneg (zero_le_one.trans (hApull_1 u))
                      (Real.rpow_nonneg (hμ_pos _).le _))
                    (zero_le_one.trans (hG_1 u))
              _ = Apull u * G u * Htarget := by ring))
      refine hstep_bd.trans_eq ?_
      simp only [Ak1, T, Fintype.card_fin]; ring
    | cast l₀ =>
      simpa only [w', Fin.snoc_castSucc, Fin.val_castSucc] using
        (hpull_w_above l₀ u hu i).trans
          (mul_le_mul_of_nonneg_right (hApull_le u) (Real.rpow_nonneg (hμ_pos _).le _))

/-- **Evertse's absolute triangularization lemma (single system at a place `w₀`)**:
given a twisted height system `(L, c, Q)` of dimension `N ≥ 2` over a number field `K`, an
infinite place `w₀ : InfinitePlace K`, and `N - 1` linearly independent vectors `y` of
monotonically nondecreasing twisted heights, there exist a finite extension `E / K` inside
`AlgebraicClosure K`, a basis `w` of the `E`-span of `y`, a permutation `π : Equiv.Perm (Fin N)`,
and a global-product-bounded place factor `A : Place E → ℝ` (`∏ᶠ u, A u ≤ (10 * N) ^ (N ^ 2)`)
controlling all twisted local coordinates of `w a` away from `w₀` and triangularly above `w₀`. -/
theorem exists_triangular_basis_at_place {K : Type*} [Field K] [NumberField K]
    (w₀ : InfinitePlace K) {N : ℕ} (hN : 2 ≤ N)
    {L : Place K → Fin N → Fin N → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin N → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q)
    {y : Fin (N - 1) → Fin N → K} (hy : LinearIndependent K y)
    (hmono : Monotone fun a : Fin (N - 1) ↦ twistedHeight L c Q (y a)) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      ∃ (w : Fin (N - 1) → Fin N → E) (π : Equiv.Perm (Fin N)) (A : Place E → ℝ),
        LinearIndependent E w ∧
        Submodule.span E (Set.range w) =
          Submodule.span E
            (Set.range fun a : Fin (N - 1) ↦ fun j : Fin N ↦ algebraMap K E (y a j)) ∧
        (∀ u, 1 ≤ A u) ∧
        HasFiniteMulSupport A ∧
        ∏ᶠ u : Place E, A u ≤ ((10 * N : ℕ) : ℝ) ^ (N ^ 2) ∧
        (∀ (a : Fin (N - 1)) (u : Place E), placeComap K E u ≠ Sum.inr w₀ → ∀ j : Fin N,
          normAbs u (pullbackForms K E L u j ⬝ᵥ w a) *
            Q ^ (-pullbackWeights K E c u j) ≤ A u) ∧
        (∀ (a : Fin (N - 1)) (u : Place E), placeComap K E u = Sum.inr w₀ → ∀ i : Fin N,
          normAbs u (pullbackForms K E L u (π i) ⬝ᵥ w a) *
            Q ^ (-pullbackWeights K E c u (π i)) ≤
            A u * (twistedHeight L c Q (y ⟨min i.val a.val, by omega⟩)) ^
              ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))) := by
  classical
  let μ : Fin (N - 1) → ℝ := fun a ↦ twistedHeight L c Q (y a)
  have hμ_pos : ∀ a, 0 < μ a := fun a ↦ twistedHeight_pos hQ hL (hy.ne_zero a)
  obtain ⟨vK, π, hvK_span, hvK_zero, hvK_bd⟩ := exists_pivoted_elimination w₀ hN hL hQ hy
  obtain ⟨E₀, hfinE₀, s, B, hs_ne, hB1, hBfin, hBprod, hB_away, hB_above⟩ :=
    exists_vector_balance_single_system w₀ hL hLfin hc hQ y (fun a ↦ hy.ne_zero a)
      (Real.log_pos one_lt_two)
  rw [Real.exp_log zero_lt_two] at hBprod
  let _ : NumberField E₀ := numberField_of_finiteDimensional (K := K) (E := E₀)
  let z : Fin (N - 1) → Fin N → E₀ := fun a ↦ s a • (fun j ↦ algebraMap K E₀ (y a j))
  let vE : Fin (N - 1) → Fin N → E₀ := fun a ↦ s a • (fun j ↦ algebraMap K E₀ (vK a j))
  have hz_li : LinearIndependent E₀ z := by
    have hyE₀ := linearIndependent_map_ringHom (algebraMap K E₀) hy
    rw [Fintype.linearIndependent_iff] at hyE₀ ⊢
    intro g hg a
    have hg' : ∑ b : Fin (N - 1), (g b * s b) • (fun j ↦ algebraMap K E₀ (y b j)) = 0 := by
      simpa only [z, smul_smul] using hg
    exact (mul_eq_zero.mp (hyE₀ (fun b ↦ g b * s b) hg' a)).resolve_right (hs_ne a)
  have hzv_span : ∀ a : Fin (N - 1),
      z a - vE a ∈ Submodule.span E₀ (Set.range fun l : Fin a.val ↦ z ⟨l.val, by omega⟩) := by
    intro a
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hvK_span a)
    refine (Submodule.mem_span_range_iff_exists_fun E₀).mpr
      ⟨fun l ↦ -(s a * algebraMap K E₀ (r l) * (s ⟨l.val, by omega⟩)⁻¹), ?_⟩
    funext j
    have hj := congrFun hr j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hj ⊢
    have hstep : ∀ l : Fin a.val,
        -(s a * algebraMap K E₀ (r l) * (s ⟨l.val, by omega⟩)⁻¹) * z ⟨l.val, by omega⟩ j =
          -(s a * algebraMap K E₀ (r l * y ⟨l.val, by omega⟩ j)) := fun l ↦ by
      simp only [z, Pi.smul_apply, smul_eq_mul, map_mul]
      have hs0 := hs_ne ⟨l.val, by omega⟩
      field_simp [hs0]
    simp_rw [hstep, Finset.sum_neg_distrib, ← Finset.mul_sum, ← map_sum, hj, map_sub]
    simp only [z, vE, Pi.smul_apply, smul_eq_mul]; ring
  have hvE_zero : ∀ (i : Fin N) (a : Fin (N - 1)), i.val < a.val →
      (fun j ↦ algebraMap K E₀ (L (Sum.inr w₀) (π i) j)) ⬝ᵥ vE a = 0 := by
    intro i a hia
    have heq : (fun j ↦ algebraMap K E₀ (L (Sum.inr w₀) (π i) j)) ⬝ᵥ vE a =
        s a * algebraMap K E₀ (L (Sum.inr w₀) (π i) ⬝ᵥ vK a) := by
      simp only [dotProduct, vE, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, hvK_zero i a hia, map_zero, mul_zero]
  let A₀ : Place E₀ → ℝ := fun u ↦ B u * infPlacePow E₀ ((2 : ℝ) ^ (N - 1)) u
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (N - 1) := one_le_pow₀ one_le_two
  have hA₀_1 : ∀ u, 1 ≤ A₀ u := fun u ↦
    one_le_mul_of_one_le_of_one_le (hB1 u) (one_le_infPlacePow E₀ h2pow_ge1 u)
  have hA₀_fin : HasFiniteMulSupport A₀ := hBfin.mul (hasFiniteMulSupport_infPlacePow E₀ _)
  have hA₀_prod : ∏ᶠ u : Place E₀, A₀ u ≤ (2 : ℝ) ^ N := by
    rw [finprod_mul_distrib hBfin (hasFiniteMulSupport_infPlacePow E₀ _),
      finprod_infPlacePow E₀ (pow_pos zero_lt_two _)]
    calc (∏ᶠ u : Place E₀, B u) * (2 : ℝ) ^ (N - 1)
        ≤ 2 * (2 : ℝ) ^ (N - 1) := mul_le_mul_of_nonneg_right hBprod (by positivity)
      _ = (2 : ℝ) ^ N := by rw [← pow_succ', show N - 1 + 1 = N by omega]
  have hA₀_z_away : ∀ (a : Fin (N - 1)) (u : Place E₀), placeComap K E₀ u ≠ Sum.inr w₀ →
      ∀ j : Fin N, localCoord (pullbackForms K E₀ L) (pullbackWeights K E₀ c) Q u (z a) j ≤
        A₀ u := fun a u hu j ↦
    (localCoord_le_twistedLocalHeight _ _ _ _ _ _).trans ((hB_away a u hu).trans
      (le_mul_of_one_le_right (zero_le_one.trans (hB1 u)) (one_le_infPlacePow E₀ h2pow_ge1 u)))
  have hA₀_vE_above : ∀ (a : Fin (N - 1)) (u : Place E₀), placeComap K E₀ u = Sum.inr w₀ →
      ∀ j : Fin N, localCoord (pullbackForms K E₀ L) (pullbackWeights K E₀ c) Q u (vE a) j ≤
        A₀ u * (μ a) ^ ((placeLocalDeg K E₀ u : ℝ) / (Module.finrank K E₀ : ℝ)) := by
    intro a u hu j
    cases u with
    | inl p => exact absurd hu (by simp [placeComap_inl])
    | inr w =>
      have hw₀ : w.comap (algebraMap K E₀) = w₀ := by simpa [placeComap_inr] using hu
      set α : ℝ := (placeLocalDeg K E₀ (Sum.inr w) : ℝ) / (Module.finrank K E₀ : ℝ)
      have hfac1 : ((2 : ℝ) ^ ((a.val : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ))) ^ α ≤
          infPlacePow E₀ ((2 : ℝ) ^ (N - 1)) (Sum.inr w) := by
        dsimp only [infPlacePow]
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) (N - 1),
          ← Real.rpow_mul zero_le_two]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hexp := mult_div_finrank_mul_placeLocalDeg_div (K := K) (E := E₀) w
        rw [hw₀] at hexp; rw [mul_div_assoc, mul_assoc, hexp]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (by positivity)
      have hfac2 : normAbs (Sum.inr w) (s a) *
          twistedLocalHeight L c Q (Sum.inr w₀) (y a) ^ α ≤ B (Sum.inr w) * (μ a) ^ α := by
        have hpull := twistedLocalHeight_pullback K E₀ L c hQ (Sum.inr w) (y a)
        rw [hu] at hpull
        have hsm := twistedLocalHeight_smul (L := pullbackForms K E₀ L)
          (c := pullbackWeights K E₀ c) (Q := Q) (Sum.inr w) (s a) (algebraMap K E₀ ∘ y a)
        rw [← hpull, ← hsm]; exact hB_above a (Sum.inr w) hu
      have hstep : localCoord (pullbackForms K E₀ L) (pullbackWeights K E₀ c) Q (Sum.inr w)
            (vE a) j ≤
          ((2 : ℝ) ^ ((a.val : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ))) ^ α *
            (normAbs (Sum.inr w) (s a) *
              twistedLocalHeight L c Q (Sum.inr w₀) (y a) ^ α) := by
        dsimp only [vE]; rw [localCoord_smul, localCoord_pullback _ _ hQ, hu]
        calc normAbs (Sum.inr w) (s a) * localCoord L c Q (Sum.inr w₀) (vK a) j ^ α
            ≤ normAbs (Sum.inr w) (s a) *
                ((2 : ℝ) ^ ((a.val : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ)) *
                  twistedLocalHeight L c Q (Sum.inr w₀) (y a)) ^ α :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (localCoord_nonneg _ _ hQ.le _ _ _) (hvK_bd a j) (by positivity))
                (normAbs_nonneg _ _)
          _ = ((2 : ℝ) ^ ((a.val : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ))) ^ α *
                (normAbs (Sum.inr w) (s a) *
                  twistedLocalHeight L c Q (Sum.inr w₀) (y a) ^ α) := by
              rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _)
                (twistedLocalHeight_nonneg hQ.le _ _)]; ring
      calc localCoord (pullbackForms K E₀ L) (pullbackWeights K E₀ c) Q (Sum.inr w) (vE a) j
          ≤ ((2 : ℝ) ^ ((a.val : ℝ) * (w₀.mult : ℝ) / (Module.finrank ℚ K : ℝ))) ^ α *
              (normAbs (Sum.inr w) (s a) *
                twistedLocalHeight L c Q (Sum.inr w₀) (y a) ^ α) := hstep
        _ ≤ infPlacePow E₀ ((2 : ℝ) ^ (N - 1)) (Sum.inr w) * (B (Sum.inr w) * (μ a) ^ α) :=
            mul_le_mul hfac1 hfac2
              (mul_nonneg (normAbs_nonneg _ _)
                (Real.rpow_nonneg (twistedLocalHeight_nonneg hQ.le _ _) _))
              (zero_le_one.trans (one_le_infPlacePow E₀ h2pow_ge1 _))
        _ = A₀ (Sum.inr w) * (μ a) ^ α := by dsimp only [A₀]; ring
  have hstage3 : ∀ k : ℕ, (hk : k ≤ N - 1) →
      ∃ (Ek : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K Ek)
        (hE₀ : E₀ ≤ Ek),
        let _ : NumberField Ek := numberField_of_finiteDimensional (K := K) (E := Ek)
        ∃ (w : Fin k → Fin N → Ek) (Ak : Place Ek → ℝ),
          Stage3Inv w₀ L c Q μ π E₀ z vE k hk Ek hE₀ w Ak := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨E₀, hfinE₀, le_rfl, Fin.elim0, A₀, linearIndependent_empty_type, by simp,
        hA₀_1, hA₀_fin, by simpa using hA₀_prod, fun a u hu j ↦ by simpa using hA₀_z_away a u hu j,
        fun a u hu j ↦ by simpa using hA₀_vE_above a u hu j,
        fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩
    | succ k ih =>
      intro hk
      obtain ⟨Ek, hfinEk, hE₀, w, Ak, hinv⟩ := ih (Nat.le_of_succ_le hk)
      let _ : NumberField Ek := numberField_of_finiteDimensional (K := K) (E := Ek)
      exact stage3_gluing_step w₀ hQ hμ_pos hmono π E₀ z vE hz_li hzv_span hvE_zero hk
        Ek hE₀ w Ak hinv
  obtain ⟨E, hfinE, hE₀, w, A, hw_li, hw_span, hA1, hAfin, hAprod, _, _, hA_away, hA_above⟩ :=
    hstage3 (N - 1) le_rfl
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  let incl₀E : E₀ →ₐ[K] E := IntermediateField.inclusion hE₀
  have hspan_y : Submodule.span E (Set.range w) =
      Submodule.span E
        (Set.range fun a : Fin (N - 1) ↦ fun j : Fin N ↦ algebraMap K E (y a j)) := by
    rw [hw_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      dsimp only
      have heq : (fun j : Fin N ↦ IntermediateField.inclusion hE₀ (z ⟨a.val, a.isLt⟩ j)) =
          incl₀E (s a) • (fun j : Fin N ↦ algebraMap K E (y a j)) := by
        funext j
        simp only [z, Pi.smul_apply, smul_eq_mul, Fin.eta]
        rw [show IntermediateField.inclusion hE₀ = incl₀E from rfl, map_mul, incl₀E.commutes]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      dsimp only
      have hsE : incl₀E (s a) ≠ 0 := (map_ne_zero incl₀E).mpr (hs_ne a)
      have heq : (fun j : Fin N ↦ algebraMap K E (y a j)) =
          (incl₀E (s a))⁻¹ •
            (fun j : Fin N ↦ IntermediateField.inclusion hE₀ (z ⟨a.val, a.isLt⟩ j)) := by
        funext j
        simp only [z, Pi.smul_apply, smul_eq_mul, Fin.eta]
        rw [show IntermediateField.inclusion hE₀ = incl₀E from rfl, map_mul, incl₀E.commutes,
          inv_mul_cancel_left₀ hsE]
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hprod_final : ∏ᶠ u : Place E, A u ≤ ((10 * N : ℕ) : ℝ) ^ (N ^ 2) := by
    rw [show N - 1 - 1 = N - 2 by omega] at hAprod
    exact hAprod.trans (stage3_const_le hN)
  exact ⟨E, hfinE, w, π, A, hw_li, hspan_y, hA1, hAfin, hprod_final, hA_away, hA_above⟩

/-- **Multi-block Evertse triangularization**: simultaneously triangularizes `m` twisted height
systems `(L h, c h, Q h)` with monotone-height linearly independent families `y h` at a shared
infinite place `w₀ : InfinitePlace K` over a single common finite extension `E / K` inside
`AlgebraicClosure K`. -/
theorem exists_triangular_basis_family {K : Type*} [Field K] [NumberField K]
    (w₀ : InfinitePlace K) {m N : ℕ} (hN : 2 ≤ N)
    {L : Fin m → Place K → Fin N → Fin N → K} (hL : ∀ h v, LinearIndependent K (L h v))
    (hLfin : ∀ h, (Set.range (L h)).Finite)
    {c : Fin m → Place K → Fin N → ℝ} (hc : ∀ h, HasFiniteSupport (c h))
    {Q : Fin m → ℝ} (hQ : ∀ h, 0 < Q h)
    {y : Fin m → Fin (N - 1) → Fin N → K} (hy : ∀ h, LinearIndependent K (y h))
    (hmono : ∀ h, Monotone fun a : Fin (N - 1) ↦ twistedHeight (L h) (c h) (Q h) (y h a)) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      ∃ (w : Fin m → Fin (N - 1) → Fin N → E)
        (π : Fin m → Equiv.Perm (Fin N))
        (A : Fin m → Place E → ℝ),
        ∀ h : Fin m,
          LinearIndependent E (w h) ∧
          Submodule.span E (Set.range (w h)) =
            Submodule.span E
              (Set.range fun a : Fin (N - 1) ↦ fun j : Fin N ↦ algebraMap K E (y h a j)) ∧
          (∀ u, 1 ≤ A h u) ∧
          HasFiniteMulSupport (A h) ∧
          ∏ᶠ u : Place E, A h u ≤ ((10 * N : ℕ) : ℝ) ^ (N ^ 2) ∧
          (∀ (a : Fin (N - 1)) (u : Place E), placeComap K E u ≠ Sum.inr w₀ → ∀ j : Fin N,
            normAbs u (pullbackForms K E (L h) u j ⬝ᵥ w h a) *
              (Q h) ^ (-pullbackWeights K E (c h) u j) ≤ A h u) ∧
          (∀ (a : Fin (N - 1)) (u : Place E), placeComap K E u = Sum.inr w₀ → ∀ i : Fin N,
            normAbs u (pullbackForms K E (L h) u (π h i) ⬝ᵥ w h a) *
              (Q h) ^ (-pullbackWeights K E (c h) u (π h i)) ≤
              A h u * (twistedHeight (L h) (c h) (Q h) (y h ⟨min i.val a.val, by omega⟩)) ^
                ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))) := by
  classical
  choose Eh hfinEh wh πh Ah hli hspan hA1 hAfin hAprod haway habove using
    fun h : Fin m ↦
      exists_triangular_basis_at_place w₀ hN (hL h) (hLfin h) (hc h) (hQ h) (hy h) (hmono h)
  let E : IntermediateField K (AlgebraicClosure K) := ⨆ h : Fin m, Eh h
  have hfinE : FiniteDimensional K E := compositum_finiteDimensional Eh hfinEh
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  let incl : ∀ h : Fin m, Eh h →ₐ[K] E := fun h ↦ IntermediateField.inclusion (le_iSup Eh h)
  let w : Fin m → Fin (N - 1) → Fin N → E := fun h a j ↦ incl h (wh h a j)
  let A : Fin m → Place E → ℝ := fun h u ↦
    have _ := hfinEh h
    let _ : NumberField (Eh h) := numberField_of_finiteDimensional (K := K) (E := Eh h)
    let _ : Algebra (Eh h) E := (incl h).toRingHom.toAlgebra
    pullbackPlaceFactor (Eh h) E (Ah h) u
  refine ⟨E, hfinE, w, πh, A, fun h ↦ ?_⟩
  have _ := hfinEh h
  let _ : NumberField (Eh h) := numberField_of_finiteDimensional (K := K) (E := Eh h)
  let _ : Algebra (Eh h) E := (incl h).toRingHom.toAlgebra
  have _ : IsScalarTower K (Eh h) E :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((incl h).commutes x).symm
  refine ⟨linearIndependent_map_ringHom (incl h).toRingHom (hli h), ?_,
    one_le_pullbackPlaceFactor (Eh h) E (hA1 h),
    hasFiniteMulSupport_pullbackPlaceFactor (Eh h) E (hAfin h),
    (finprod_pullbackPlaceFactor (Eh h) E
      (fun v ↦ lt_of_lt_of_le zero_lt_one (hA1 h v)) (hAfin h)).trans_le (hAprod h), ?_, ?_⟩
  · have hsp := span_map_ringHom_eq (incl h).toRingHom (hspan h)
    have hrew : (fun a : Fin (N - 1) ↦ fun j : Fin N ↦
          incl h (algebraMap K (Eh h) (y h a j))) =
        (fun a : Fin (N - 1) ↦ fun j : Fin N ↦ algebraMap K E (y h a j)) := by
      funext a j; exact (incl h).commutes (y h a j)
    simpa only [w, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hrew] using hsp
  · intro a u hu j
    exact localCoord_pullback_tower_away w₀ (L h) (c h) (hQ h) (wh h a) j (Ah h)
      (fun v hv ↦ haway h a v hv j) u hu
  · intro a u hu i
    exact localCoord_pullback_tower_above w₀ (L h) (c h) (hQ h) (wh h a) (πh h i)
      (fun v ↦ zero_le_one.trans (hA1 h v))
      (twistedHeight_nonneg (hQ h).le _)
      (fun v hv ↦ habove h a v hv i) u hu

/-- **Coordinate-bound corollary for integer linear combinations**: if `w` satisfies the
triangular coordinate bounds with respect to `(π, A, μ)` (with `μ` monotone and nonnegative),
then any integer linear combination `x = ∑ a, (t a : E) • w a` with `|(t a : ℝ)| ≤ Z` (`1 ≤ Z`)
satisfies uniform coordinate bounds away from `w₀` and above `w₀` with an explicit archimedean
factor `T` of global product `(N - 1) * Z`. -/
theorem localCoord_sum_zsmul_le {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E]
    (w₀ : InfinitePlace K) {N : ℕ} (hN : 2 ≤ N)
    {L : Place K → Fin N → Fin N → K} {c : Place K → Fin N → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {μ : Fin (N - 1) → ℝ} (hμ_nn : ∀ a, 0 ≤ μ a) (hmono : Monotone μ)
    {w : Fin (N - 1) → Fin N → E} {π : Equiv.Perm (Fin N)}
    {A : Place E → ℝ} (hA_nn : ∀ u, 0 ≤ A u)
    (haway : ∀ (a : Fin (N - 1)) (u : Place E), placeComap K E u ≠ Sum.inr w₀ → ∀ j : Fin N,
      normAbs u (pullbackForms K E L u j ⬝ᵥ w a) *
        Q ^ (-pullbackWeights K E c u j) ≤ A u)
    (habove : ∀ (a : Fin (N - 1)) (u : Place E), placeComap K E u = Sum.inr w₀ → ∀ i : Fin N,
      normAbs u (pullbackForms K E L u (π i) ⬝ᵥ w a) *
        Q ^ (-pullbackWeights K E c u (π i)) ≤
        A u * μ ⟨min i.val a.val, by omega⟩ ^
          ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)))
    (t : Fin (N - 1) → ℤ) {Z : ℝ} (hZ : 1 ≤ Z) (ht : ∀ a, |(t a : ℝ)| ≤ Z) :
    let T : Place E → ℝ := fun u ↦
      match u with
      | Sum.inl _ => 1
      | Sum.inr v => (((N - 1 : ℕ) : ℝ) * Z) ^ ((v.mult : ℝ) / (Module.finrank ℚ E : ℝ))
    let x : Fin N → E := ∑ a : Fin (N - 1), (t a : E) • w a
    (∀ u, 1 ≤ T u) ∧
    HasFiniteMulSupport T ∧
    ∏ᶠ u : Place E, T u = ((N - 1 : ℕ) : ℝ) * Z ∧
    (∀ u : Place E, placeComap K E u ≠ Sum.inr w₀ → ∀ j : Fin N,
      normAbs u (pullbackForms K E L u j ⬝ᵥ x) * Q ^ (-pullbackWeights K E c u j) ≤
        T u * A u) ∧
    (∀ u : Place E, placeComap K E u = Sum.inr w₀ → ∀ i : Fin N,
      normAbs u (pullbackForms K E L u (π i) ⬝ᵥ x) * Q ^ (-pullbackWeights K E c u (π i)) ≤
        T u * A u * μ ⟨min i.val (N - 2), by omega⟩ ^
          ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))) := by
  have hN1_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
  have hNZ_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) * Z := one_le_mul_of_one_le_of_one_le hN1_ge1 hZ
  have hNZ_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) * Z := lt_of_lt_of_le zero_lt_one hNZ_ge1
  refine ⟨one_le_infPlacePow E hNZ_ge1, hasFiniteMulSupport_infPlacePow E _,
    finprod_infPlacePow E hNZ_pos, ?_, ?_⟩
  · intro u hu j
    have hterm : ∀ a : Fin (N - 1),
        localCoord (pullbackForms K E L) (pullbackWeights K E c) Q u ((t a : E) • w a) j ≤
          infPlacePow E Z u * A u := fun a ↦ by
      rw [localCoord_smul]
      refine mul_le_mul ?_ (haway a u hu j) (localCoord_nonneg _ _ hQ.le _ _ _)
        (zero_le_one.trans (one_le_infPlacePow E hZ u))
      cases u with
      | inl p => exact normAbs_inl_intCast_le_one p (t a)
      | inr v => exact normAbs_inr_intCast_le v (t a) (ht a)
    have hsum := localCoord_sum_le (pullbackForms K E L) (pullbackWeights K E c) hQ u
      (fun a ↦ (t a : E) • w a) j
      (mul_nonneg (zero_le_one.trans (one_le_infPlacePow E hZ u)) (hA_nn u)) hterm
    refine hsum.trans_eq ?_
    cases u with
    | inl p => simp [infPlacePow]
    | inr v =>
      simp only [infPlacePow, Fintype.card_fin, ← mul_assoc]
      congr 1; exact (Real.mul_rpow (Nat.cast_nonneg _) (zero_le_one.trans hZ)).symm
  · intro u hu i
    set α : ℝ := (placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)
    set H : ℝ := μ ⟨min i.val (N - 2), by omega⟩ ^ α
    have hH_nn : 0 ≤ H := Real.rpow_nonneg (hμ_nn _) _
    have hterm : ∀ a : Fin (N - 1),
        localCoord (pullbackForms K E L) (pullbackWeights K E c) Q u ((t a : E) • w a) (π i) ≤
          infPlacePow E Z u * (A u * H) := fun a ↦ by
      rw [localCoord_smul]
      have hμ_le : μ ⟨min i.val a.val, by omega⟩ ≤ μ ⟨min i.val (N - 2), by omega⟩ :=
        hmono (show (⟨min i.val a.val, by omega⟩ : Fin (N - 1)) ≤
          ⟨min i.val (N - 2), by omega⟩ from min_le_min_left i.val (by omega))
      have hab : localCoord (pullbackForms K E L) (pullbackWeights K E c) Q u (w a) (π i) ≤
          A u * H :=
        (habove a u hu i).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hμ_nn _) hμ_le (by positivity)) (hA_nn u))
      refine mul_le_mul ?_ hab (localCoord_nonneg _ _ hQ.le _ _ _)
        (zero_le_one.trans (one_le_infPlacePow E hZ u))
      cases u with
      | inl p => exact normAbs_inl_intCast_le_one p (t a)
      | inr v => exact normAbs_inr_intCast_le v (t a) (ht a)
    have hsum := localCoord_sum_le (pullbackForms K E L) (pullbackWeights K E c) hQ u
      (fun a ↦ (t a : E) • w a) (π i)
      (mul_nonneg (zero_le_one.trans (one_le_infPlacePow E hZ u)) (mul_nonneg (hA_nn u) hH_nn))
      hterm
    refine hsum.trans_eq ?_
    cases u with
    | inl p => simp [infPlacePow]
    | inr v =>
      simp only [infPlacePow, Fintype.card_fin]
      rw [← mul_assoc, ← mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (zero_le_one.trans hZ)]

end TriangularBasis

end TauCeti
