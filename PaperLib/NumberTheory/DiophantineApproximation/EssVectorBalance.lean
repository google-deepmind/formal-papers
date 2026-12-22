/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssPlaceExt

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.SUnits.Lattice

/-!
# Single-place vector balancing over a finite extension

This module provides finite-extension balancing tools for twisted height systems over a number
field `K`, concentrating the twisted heights of finitely many vectors `x i` onto the places lying
above a single chosen infinite place `w₀ : InfinitePlace K`, up to a globally negligible factor `B`
satisfying `1 ≤ B u` and `∏ᶠ u, B u ≤ Real.exp ε`:

* `compositum_finiteDimensional`: the compositum `⨆ i, E i` of finitely many finite extensions
  inside an ambient field extension `Ω / K` is finite-dimensional over `K`.
* `exists_adjoin_nth_roots`: adjoining `M`-th roots of finitely many nonzero elements of `K`
  inside `AlgebraicClosure K` yields a finite extension `E / K`.
* `pullbackPlaceFactor`, `vector_balance_tower`, `vector_balance_extend`: tower stability of
  place-indexed balancing factors `B` and balancing inequalities under further finite extensions
  `F / E`.
* `exists_vector_balance`: simultaneous single-place `w₀` balancing for finitely many twisted
  height systems `(n i, L i, c i, Q i, x i)` over a single finite extension `E / K`.
* `exists_vector_balance_single_system`: specialization when all vectors share a single system
  `(L, c, Q)` of dimension `n`.
-/

public noncomputable section

open Finset Function IsDedekindDomain Module NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### Finite Composita and Adjoining `M`-th Roots -/

section FieldExtensions

/-- The compositum `⨆ i, E i` of finitely many finite extensions of `K` inside a field extension
`Ω / K` is finite-dimensional over `K`. -/
theorem compositum_finiteDimensional {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Finite ι] (E : ι → IntermediateField K Ω) (hE : ∀ i, FiniteDimensional K (E i)) :
    FiniteDimensional K ↥(⨆ i, E i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, FiniteDimensional K ↥(s.sup E) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact (inferInstance : FiniteDimensional K (⊥ : IntermediateField K Ω))
    | @insert a s _ ih =>
      have _ := hE a
      have _ := ih
      rw [Finset.sup_insert]
      exact IntermediateField.finiteDimensional_sup (E a) (s.sup E)
  have heq : (⨆ i : ι, E i) = Finset.univ.sup E := by
    rw [Finset.sup_eq_iSup]
    simp
  rw [heq]
  exact hfin Finset.univ

/-- Adjoining `M`-th roots (`0 < M`) of finitely many nonzero elements `u : ι → K` inside
`AlgebraicClosure K` produces a single finite extension `E / K` containing nonzero `M`-th roots
`γ i ∈ E` of `algebraMap K E (u i)`. -/
theorem exists_adjoin_nth_roots {K ι : Type*} [Field K] [Finite ι]
    (u : ι → K) (hu : ∀ i, u i ≠ 0) {M : ℕ} (hM : 0 < M) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      ∃ γ : ι → E, (∀ i, γ i ^ M = algebraMap K E (u i)) ∧ (∀ i, γ i ≠ 0) := by
  have hex : ∀ i : ι, ∃ α : AlgebraicClosure K,
      α ^ M = algebraMap K (AlgebraicClosure K) (u i) := by
    intro i
    let P : (AlgebraicClosure K)[X] :=
      X ^ M - C (algebraMap K (AlgebraicClosure K) (u i))
    have hdeg : P.degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C hM]
      exact_mod_cast hM.ne'
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
    refine ⟨α, ?_⟩
    rw [Polynomial.IsRoot.def] at hα
    simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hα
    exact hα
  choose α hα using hex
  have hint : ∀ y ∈ Set.range α, IsIntegral K y := by
    rintro _ ⟨i, rfl⟩
    refine ⟨X ^ M - C (u i), Polynomial.monic_X_pow_sub_C (u i) hM.ne', ?_⟩
    simp [hα i]
  let E : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K (Set.range α)
  have _ : Finite (Set.range α) := (Set.finite_range α).to_subtype
  have hfinE : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hint
  let γ : ι → E := fun i ↦ ⟨α i, IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩⟩
  have hγ_pow : ∀ i, γ i ^ M = algebraMap K E (u i) := by
    intro i
    apply Subtype.ext
    simpa [γ] using hα i
  have hγ_ne : ∀ i, γ i ≠ 0 := by
    intro i h0
    apply hu i
    apply (algebraMap K E).injective
    rw [map_zero, ← hγ_pow i, h0, zero_pow hM.ne']
  exact ⟨E, hfinE, γ, hγ_pow, hγ_ne⟩

end FieldExtensions

/-! ### Place-Factor Pullback and Tower Stability -/

section TowerStability

variable (E F : Type*) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

/-- Pullback of a place-indexed positive factor `B : Place E → ℝ` to a finite extension `F / E`,
defined at `u : Place F` by `B (placeComap E F u) ^ (placeLocalDeg E F u / [F : E])`. -/
def pullbackPlaceFactor (B : Place E → ℝ) (u : Place F) : ℝ :=
  B (placeComap E F u) ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ))

theorem pullbackPlaceFactor_def (B : Place E → ℝ) (u : Place F) :
    pullbackPlaceFactor E F B u =
      B (placeComap E F u) ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) := by
  rfl

@[simp]
theorem pullbackPlaceFactor_one (u : Place F) :
    pullbackPlaceFactor E F (fun _ ↦ 1) u = 1 := by
  rw [pullbackPlaceFactor_def, Real.one_rpow]

theorem pullbackPlaceFactor_nonneg {B : Place E → ℝ} (hB : ∀ v, 0 ≤ B v) (u : Place F) :
    0 ≤ pullbackPlaceFactor E F B u := by
  rw [pullbackPlaceFactor_def]
  exact Real.rpow_nonneg (hB _) _

theorem pullbackPlaceFactor_pos {B : Place E → ℝ} (hB : ∀ v, 0 < B v) (u : Place F) :
    0 < pullbackPlaceFactor E F B u := by
  rw [pullbackPlaceFactor_def]
  exact Real.rpow_pos_of_pos (hB _) _

theorem one_le_pullbackPlaceFactor {B : Place E → ℝ} (hB : ∀ v, 1 ≤ B v) (u : Place F) :
    1 ≤ pullbackPlaceFactor E F B u := by
  rw [pullbackPlaceFactor_def]
  exact Real.one_le_rpow (hB _) (by positivity)

theorem hasFiniteMulSupport_pullbackPlaceFactor {B : Place E → ℝ} (hB : HasFiniteMulSupport B) :
    HasFiniteMulSupport (pullbackPlaceFactor E F B) := by
  have hsub : Function.mulSupport (pullbackPlaceFactor E F B) ⊆
      ⋃ v ∈ Function.mulSupport B, {u : Place F | placeComap E F u = v} := by
    intro u hu
    rw [Function.mem_mulSupport] at hu
    refine Set.mem_biUnion ?_ rfl
    rw [Function.mem_mulSupport]
    intro h1
    exact hu (by rw [pullbackPlaceFactor_def, h1, Real.one_rpow])
  exact (hB.biUnion fun v _ ↦ finite_fiber_placeComap E F v).subset hsub

theorem finprod_pullbackPlaceFactor {B : Place E → ℝ} (hBpos : ∀ v, 0 < B v)
    (hBfin : HasFiniteMulSupport B) :
    ∏ᶠ u : Place F, pullbackPlaceFactor E F B u = ∏ᶠ v : Place E, B v := by
  rw [← TauCeti.finprod_fiberwise (placeComap E F) _
    (hasFiniteMulSupport_pullbackPlaceFactor E F hBfin)]
  refine finprod_congr fun v ↦ ?_
  have hrew : ∀ u : {u : Place F // placeComap E F u = v},
      pullbackPlaceFactor E F B u.val =
        B v ^ ((placeLocalDeg E F u.val : ℝ) / (Module.finrank E F : ℝ)) := fun u ↦ by
    rw [pullbackPlaceFactor_def, u.property]
  simp_rw [hrew]
  exact finprod_rpow_placeLocalDeg_eq E F v (hBpos v)

theorem pullbackPlaceFactor_trans {K : Type*} [Field K] [NumberField K]
    [Algebra K E] [Algebra K F] [IsScalarTower K E F]
    {B : Place K → ℝ} (hB : ∀ v, 0 ≤ B v) (u : Place F) :
    pullbackPlaceFactor E F (pullbackPlaceFactor K E B) u = pullbackPlaceFactor K F B u := by
  rw [pullbackPlaceFactor_def, pullbackPlaceFactor_def, pullbackPlaceFactor_def,
    ← Real.rpow_mul (hB _), placeComap_trans K E F u]
  have hdeg : (placeLocalDeg K F u : ℝ) =
      (placeLocalDeg K E (placeComap E F u) : ℝ) * (placeLocalDeg E F u : ℝ) := by
    exact_mod_cast (placeLocalDeg_trans K E F u).symm
  have hfin : (Module.finrank K F : ℝ) =
      (Module.finrank K E : ℝ) * (Module.finrank E F : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank K E F).symm
  rw [hdeg, hfin]
  congr 1
  ring

/-- **Three-level tower stability of single-place vector balancing.** Given a tower `K → E → F`
of number fields and a balancing factor `B : Place E → ℝ` satisfying the `w₀`-balancing
inequalities for `xE : Fin n → E` over `E`, the pulled-back factor
`B_F := pullbackPlaceFactor E F B` satisfies `1 ≤ B_F`, `HasFiniteMulSupport B_F`,
`∏ᶠ u, B_F u = ∏ᶠ v, B v`, and preserves both balancing inequalities for
`fun j ↦ algebraMap E F (xE j)` over `F`. -/
theorem vector_balance_tower {K : Type*} [Field K] [NumberField K]
    [Algebra K E] [Algebra K F] [IsScalarTower K E F]
    (w₀ : InfinitePlace K) {n : ℕ}
    (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (xE : Fin n → E) {H : ℝ} (hH : 0 ≤ H)
    {B : Place E → ℝ} (hB1 : ∀ v, 1 ≤ B v) (hBfin : HasFiniteMulSupport B)
    (hne : ∀ v : Place E, placeComap K E v ≠ Sum.inr w₀ →
      twistedLocalHeight (pullbackForms K E L) (pullbackWeights K E c) Q v xE ≤ B v)
    (heq : ∀ v : Place E, placeComap K E v = Sum.inr w₀ →
      twistedLocalHeight (pullbackForms K E L) (pullbackWeights K E c) Q v xE ≤
        B v * H ^ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ))) :
    let B_F := pullbackPlaceFactor E F B
    (∀ u, 1 ≤ B_F u) ∧
    HasFiniteMulSupport B_F ∧
    ∏ᶠ u, B_F u = ∏ᶠ v, B v ∧
    (∀ u : Place F, placeComap K F u ≠ Sum.inr w₀ →
      twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u
        (fun j ↦ algebraMap E F (xE j)) ≤ B_F u) ∧
    (∀ u : Place F, placeComap K F u = Sum.inr w₀ →
      twistedLocalHeight (pullbackForms K F L) (pullbackWeights K F c) Q u
        (fun j ↦ algebraMap E F (xE j)) ≤
        B_F u * H ^ ((placeLocalDeg K F u : ℝ) / (Module.finrank K F : ℝ))) := by
  have hBpos : ∀ v, 0 < B v := fun v ↦ lt_of_lt_of_le zero_lt_one (hB1 v)
  refine ⟨one_le_pullbackPlaceFactor E F hB1,
    hasFiniteMulSupport_pullbackPlaceFactor E F hBfin,
    finprod_pullbackPlaceFactor E F hBpos hBfin, ?_, ?_⟩
  · intro u hu
    let v : Place E := placeComap E F u
    have hv : placeComap K E v ≠ Sum.inr w₀ := by
      rwa [placeComap_trans K E F u]
    have hα_nn : 0 ≤ (placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ) := by positivity
    rw [← pullbackForms_trans K E F L, ← pullbackWeights_trans K E F c]
    change twistedLocalHeight (pullbackForms E F (pullbackForms K E L))
        (pullbackWeights E F (pullbackWeights K E c)) Q u (algebraMap E F ∘ xE) ≤ _
    rw [twistedLocalHeight_pullback E F _ _ hQ u xE, pullbackPlaceFactor_def]
    exact Real.rpow_le_rpow (twistedLocalHeight_nonneg hQ.le v xE) (hne v hv) hα_nn
  · intro u hu
    let v : Place E := placeComap E F u
    have hv : placeComap K E v = Sum.inr w₀ := by
      rwa [placeComap_trans K E F u]
    have hα_nn : 0 ≤ (placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ) := by positivity
    rw [← pullbackForms_trans K E F L, ← pullbackWeights_trans K E F c]
    change twistedLocalHeight (pullbackForms E F (pullbackForms K E L))
        (pullbackWeights E F (pullbackWeights K E c)) Q u (algebraMap E F ∘ xE) ≤ _
    rw [twistedLocalHeight_pullback E F _ _ hQ u xE, pullbackPlaceFactor_def]
    calc twistedLocalHeight (pullbackForms K E L) (pullbackWeights K E c) Q v xE ^
            ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ))
        ≤ (B v * H ^ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ))) ^
            ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) :=
          Real.rpow_le_rpow (twistedLocalHeight_nonneg hQ.le v xE) (heq v hv) hα_nn
      _ = B v ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) *
            (H ^ ((placeLocalDeg K E v : ℝ) / (Module.finrank K E : ℝ))) ^
              ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) :=
          Real.mul_rpow (hBpos v).le (Real.rpow_nonneg hH _)
      _ = B v ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) *
            H ^ ((placeLocalDeg K F u : ℝ) / (Module.finrank K F : ℝ)) := by
          rw [← Real.rpow_mul hH]
          have hdeg : (placeLocalDeg K F u : ℝ) =
              (placeLocalDeg K E v : ℝ) * (placeLocalDeg E F u : ℝ) := by
            exact_mod_cast (placeLocalDeg_trans K E F u).symm
          have hfin : (Module.finrank K F : ℝ) =
              (Module.finrank K E : ℝ) * (Module.finrank E F : ℝ) := by
            exact_mod_cast (Module.finrank_mul_finrank K E F).symm
          rw [hdeg, hfin]
          congr 2
          ring

/-- **Two-level extension stability of single-place vector balancing.** Given a balancing factor
`B : Place E → ℝ` for `(L, c, Q, xE)` with respect to `w₀ : InfinitePlace E` and a finite
extension `F / E`, `B_F := pullbackPlaceFactor E F B` preserves `1 ≤ B_F`, `HasFiniteMulSupport`,
the global product `∏ᶠ u, B_F u = ∏ᶠ v, B v`, and both balancing inequalities over `F`. -/
theorem vector_balance_extend (w₀ : InfinitePlace E) {n : ℕ}
    (L : Place E → Fin n → Fin n → E) (c : Place E → Fin n → ℝ) {Q : ℝ} (hQ : 0 < Q)
    (xE : Fin n → E) {H : ℝ} (hH : 0 ≤ H)
    {B : Place E → ℝ} (hB1 : ∀ v, 1 ≤ B v) (hBfin : HasFiniteMulSupport B)
    (hne : ∀ v : Place E, v ≠ Sum.inr w₀ → twistedLocalHeight L c Q v xE ≤ B v)
    (heq : twistedLocalHeight L c Q (Sum.inr w₀) xE ≤ B (Sum.inr w₀) * H) :
    let B_F := pullbackPlaceFactor E F B
    (∀ u, 1 ≤ B_F u) ∧
    HasFiniteMulSupport B_F ∧
    ∏ᶠ u, B_F u = ∏ᶠ v, B v ∧
    (∀ u : Place F, placeComap E F u ≠ Sum.inr w₀ →
      twistedLocalHeight (pullbackForms E F L) (pullbackWeights E F c) Q u
        (fun j ↦ algebraMap E F (xE j)) ≤ B_F u) ∧
    (∀ u : Place F, placeComap E F u = Sum.inr w₀ →
      twistedLocalHeight (pullbackForms E F L) (pullbackWeights E F c) Q u
        (fun j ↦ algebraMap E F (xE j)) ≤
        B_F u * H ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ))) := by
  have hBpos : ∀ v, 0 < B v := fun v ↦ lt_of_lt_of_le zero_lt_one (hB1 v)
  refine ⟨one_le_pullbackPlaceFactor E F hB1,
    hasFiniteMulSupport_pullbackPlaceFactor E F hBfin,
    finprod_pullbackPlaceFactor E F hBpos hBfin, ?_, ?_⟩
  · intro u hu
    have hα_nn : 0 ≤ (placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ) := by positivity
    change twistedLocalHeight (pullbackForms E F L) (pullbackWeights E F c) Q u
        (algebraMap E F ∘ xE) ≤ _
    rw [twistedLocalHeight_pullback E F L c hQ u xE, pullbackPlaceFactor_def]
    exact Real.rpow_le_rpow (twistedLocalHeight_nonneg hQ.le _ xE) (hne _ hu) hα_nn
  · intro u hu
    have hα_nn : 0 ≤ (placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ) := by positivity
    change twistedLocalHeight (pullbackForms E F L) (pullbackWeights E F c) Q u
        (algebraMap E F ∘ xE) ≤ _
    rw [twistedLocalHeight_pullback E F L c hQ u xE, pullbackPlaceFactor_def, hu]
    calc twistedLocalHeight L c Q (Sum.inr w₀) xE ^
            ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ))
        ≤ (B (Sum.inr w₀) * H) ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) :=
          Real.rpow_le_rpow (twistedLocalHeight_nonneg hQ.le _ xE) heq hα_nn
      _ = B (Sum.inr w₀) ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) *
            H ^ ((placeLocalDeg E F u : ℝ) / (Module.finrank E F : ℝ)) :=
          Real.mul_rpow (hBpos _).le hH

end TowerStability

/-! ### Single-Place `w₀` Vector Balancing -/

section VectorBalancing

variable {K : Type*} [Field K] [NumberField K]

private lemma normAbs_inl_sunit_eq_one (S : Finset (HeightOneSpectrum (𝓞 K)))
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    normAbs (Sum.inl v) ((u : Kˣ) : K) = 1 := by
  have hvone : v.valuation K ((u : Kˣ) : K) = 1 :=
    Set.unit_valuation_eq_one (S : Set (HeightOneSpectrum (𝓞 K))) K u hv
  rw [normAbs_inl, HeightOneSpectrum.adicAbv_def, hvone]
  simp

private lemma finrank_mul_log_normAbs_inl (v : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    (Module.finrank ℚ K : ℝ) * Real.log (normAbs (Sum.inl v) x) =
      Real.log (FinitePlace.mk v x) := by
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hpos : 0 < HeightOneSpectrum.adicAbv K v x := (HeightOneSpectrum.adicAbv K v).pos hx
  rw [normAbs_inl, Real.log_rpow hpos, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  field_simp [hD.ne']

private lemma finrank_mul_log_normAbs_inr (w : InfinitePlace K) {x : K} (hx : x ≠ 0) :
    (Module.finrank ℚ K : ℝ) * Real.log (normAbs (Sum.inr w) x) =
      (w.mult : ℝ) * Real.log (w x) := by
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hpos : 0 < w x := w.pos_iff.mpr hx
  rw [normAbs_inr, Real.log_rpow hpos]
  field_simp [hD.ne']

private lemma normAbs_nth_root {E : Type*} [Field E] [NumberField E] [Algebra K E]
    {M : ℕ} (hM : 0 < M) {γ : E} {x : K} (hγ : γ ^ M = algebraMap K E x) (u : Place E) :
    normAbs u γ =
      (normAbs (placeComap K E u) x ^ ((1 : ℝ) / (M : ℝ))) ^
        ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) := by
  have hpow : normAbs u γ ^ M =
      normAbs (placeComap K E u) x ^ ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ)) := by
    rw [← map_pow, hγ, normAbs_algebraMap]
  have h1 : normAbs u γ = (normAbs u γ ^ M) ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [one_div, Real.pow_rpow_inv_natCast (normAbs_nonneg u γ) hM.ne']
  rw [h1, hpow, ← Real.rpow_mul (normAbs_nonneg _ _), mul_comm,
    Real.rpow_mul (normAbs_nonneg _ _)]

/-- **Single-place `w₀` vector balancing (general multi-system form).** Given finitely many twisted
height systems `(n i, L i, c i, Q i)` over a number field `K`, nonzero vectors
`x i : Fin (n i) → K`, a chosen infinite place `w₀ : InfinitePlace K`, and `ε > 0`, there exist a
single finite extension `E / K` inside `AlgebraicClosure K`, nonzero scalars `s : ι → E`, and a
balancing factor `B : Place E → ℝ` with `1 ≤ B u`, `HasFiniteMulSupport B`, and
`∏ᶠ u, B u ≤ Real.exp ε`, such that for every `i` and every place `u : Place E`:
* if `placeComap K E u ≠ Sum.inr w₀`, the local twisted height of `s i • (algebraMap K E ∘ x i)`
  is at most `B u`;
* if `placeComap K E u = Sum.inr w₀`, it is at most
  `B u * twistedHeight (L i) (c i) (Q i) (x i) ^ (placeLocalDeg K E u / [E : K])`. -/
theorem exists_vector_balance {ι : Type*} [Finite ι]
    (w₀ : InfinitePlace K)
    (n : ι → ℕ)
    (L : ∀ i, Place K → Fin (n i) → Fin (n i) → K)
    (hL : ∀ i v, LinearIndependent K (L i v))
    (hLfin : ∀ i, (Set.range (L i)).Finite)
    (c : ∀ i, Place K → Fin (n i) → ℝ)
    (hc : ∀ i, HasFiniteSupport (c i))
    (Q : ι → ℝ) (hQ : ∀ i, 0 < Q i)
    (x : ∀ i, Fin (n i) → K) (hx : ∀ i, x i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      ∃ (s : ι → E) (B : Place E → ℝ),
        (∀ i, s i ≠ 0) ∧
        (∀ u, 1 ≤ B u) ∧
        HasFiniteMulSupport B ∧
        ∏ᶠ u, B u ≤ Real.exp ε ∧
        (∀ i u, placeComap K E u ≠ Sum.inr w₀ →
          twistedLocalHeight (pullbackForms K E (L i)) (pullbackWeights K E (c i)) (Q i) u
            (s i • (fun j ↦ algebraMap K E (x i j))) ≤ B u) ∧
        (∀ i u, placeComap K E u = Sum.inr w₀ →
          twistedLocalHeight (pullbackForms K E (L i)) (pullbackWeights K E (c i)) (Q i) u
            (s i • (fun j ↦ algebraMap K E (x i j))) ≤
            B u * (twistedHeight (L i) (c i) (Q i) (x i)) ^
              ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let D : ℝ := (Module.finrank ℚ K : ℝ)
  have hDpos : 0 < D := Nat.cast_pos.mpr Module.finrank_pos
  let f : ι → Place K → ℝ := fun i v ↦ twistedLocalHeight (L i) (c i) (Q i) v (x i)
  have hf_pos : ∀ i v, 0 < f i v := fun i v ↦ twistedLocalHeight_pos (hQ i) (hL i v) (hx i)
  have hf_fin : ∀ i, HasFiniteMulSupport (f i) := fun i ↦
    hasFiniteMulSupport_twistedLocalHeight (hL i) (hLfin i) (hc i) (hx i)
  let H : ι → ℝ := fun i ↦ twistedHeight (L i) (c i) (Q i) (x i)
  have hH_pos : ∀ i, 0 < H i := fun i ↦ twistedHeight_pos (hQ i) (hL i) (hx i)
  have hfin_inl : ∀ i : ι,
      (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ f i (Sum.inl v)).Finite :=
    fun i ↦ (hf_fin i).preimage Sum.inl_injective.injOn
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    Finset.univ.biUnion fun i : ι ↦ (hfin_inl i).toFinset
  have hf_outside : ∀ i : ι, ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → f i (Sum.inl v) = 1 := by
    intro i v hvS
    by_contra hne
    apply hvS
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hfin_inl i).mem_toFinset.mpr hne⟩
  let T : Finset (Place K) := S.image Sum.inl ∪ Finset.univ.image Sum.inr
  have hdisj : Disjoint (S.image (Sum.inl : HeightOneSpectrum (𝓞 K) → Place K))
      (Finset.univ.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨w, _, hEq⟩ := Finset.mem_image.mp hv2
    exact Sum.inl_ne_inr hEq.symm
  have hlogH : ∀ i : ι,
      Real.log (H i) =
        (∑ w : InfinitePlace K, Real.log (f i (Sum.inr w))) +
          ∑ v ∈ S, Real.log (f i (Sum.inl v)) := by
    intro i
    have hsub : Function.mulSupport (f i) ⊆ (T : Set (Place K)) := by
      rintro (p | w) hv
      · have hpS : p ∈ S := by
          by_contra hnot
          exact hv (hf_outside i p hnot)
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpS))
      · exact Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
    have hHprod : H i = (∏ v ∈ S, f i (Sum.inl v)) * ∏ w : InfinitePlace K, f i (Sum.inr w) := by
      rw [show H i = ∏ᶠ v, f i v from twistedHeight_of_ne_zero (hx i),
        finprod_eq_prod_of_mulSupport_subset _ hsub,
        Finset.prod_union hdisj,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    rw [hHprod, Real.log_mul (Finset.prod_pos fun v _ ↦ hf_pos i _).ne'
      (Finset.prod_pos fun w _ ↦ hf_pos i _).ne',
      Real.log_prod (fun v _ ↦ (hf_pos i _).ne'),
      Real.log_prod (fun w _ ↦ (hf_pos i _).ne'), add_comm]
  obtain ⟨R, hRnn, hRapprox⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le (K := K) S
  let Np : ℕ := S.card + Fintype.card (InfinitePlace K)
  let δ : ℝ := ε / ((Np : ℝ) + 1)
  have hδpos : 0 < δ := by positivity
  obtain ⟨M, hMgt⟩ := exists_nat_gt (R / (D * δ))
  have hMpos_real : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (by positivity) hMgt
  have hMpos : 0 < M := Nat.cast_pos.mp hMpos_real
  have hR_div : R / ((M : ℝ) * D) ≤ δ := by
    have h1 : R < (M : ℝ) * (D * δ) := (div_lt_iff₀ (mul_pos hDpos hδpos)).mp hMgt
    rw [div_le_iff₀ (mul_pos hMpos_real hDpos)]
    linarith
  have hex_u : ∀ i : ι, ∃ u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      (∀ w : InfinitePlace K, w ≠ w₀ →
        normAbs (Sum.inr w) ((u : Kˣ) : K) ^ ((1 : ℝ) / (M : ℝ)) * f i (Sum.inr w) ≤ Real.exp δ) ∧
      (normAbs (Sum.inr w₀) ((u : Kˣ) : K) ^ ((1 : ℝ) / (M : ℝ)) * f i (Sum.inr w₀) ≤
        Real.exp δ * H i) ∧
      (∀ v ∈ S,
        normAbs (Sum.inl v) ((u : Kˣ) : K) ^ ((1 : ℝ) / (M : ℝ)) * f i (Sum.inl v) ≤
          Real.exp δ) := by
    intro i
    let z : InfinitePlace K → ℝ := fun w ↦
      if w = w₀ then (M : ℝ) * D * (Real.log (H i) - Real.log (f i (Sum.inr w₀)))
      else -((M : ℝ) * D * Real.log (f i (Sum.inr w)))
    let z' : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
      -((M : ℝ) * D * Real.log (f i (Sum.inl v)))
    have hsum0 : ∑ w : InfinitePlace K, z w + ∑ v ∈ S, z' v = 0 := by
      have hsplit : ∑ w : InfinitePlace K, z w =
          (M : ℝ) * D * Real.log (H i) -
            (M : ℝ) * D * ∑ w : InfinitePlace K, Real.log (f i (Sum.inr w)) := by
        rw [← Finset.add_sum_erase _ z (Finset.mem_univ w₀),
          ← Finset.add_sum_erase _ (fun w ↦ Real.log (f i (Sum.inr w))) (Finset.mem_univ w₀)]
        have herase : ∑ w ∈ Finset.univ.erase w₀, z w =
            -((M : ℝ) * D * ∑ w ∈ Finset.univ.erase w₀, Real.log (f i (Sum.inr w))) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          simp [z, (Finset.mem_erase.mp hw).1]
        simp only [z, ↓reduceIte, herase]
        ring
      have hfin : ∑ v ∈ S, z' v = -((M : ℝ) * D * ∑ v ∈ S, Real.log (f i (Sum.inl v))) := by
        simp only [z', Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hsplit, hfin, hlogH i]
      ring
    obtain ⟨u, hu_inf, hu_fin⟩ := hRapprox z z' hsum0
    have hu_ne : ((u : Kˣ) : K) ≠ 0 := (u : Kˣ).ne_zero
    have hMDpos : 0 < (M : ℝ) * D := mul_pos hMpos_real hDpos
    refine ⟨u, ?_, ?_, ?_⟩
    · intro w hw
      have h1 := (abs_le.mp (hu_inf w)).2
      rw [← finrank_mul_log_normAbs_inr w hu_ne] at h1
      simp only [z, hw, ↓reduceIte, sub_neg_eq_add] at h1
      have hlog : Real.log (normAbs (Sum.inr w) ((u : Kˣ) : K) ^ ((1 : ℝ) / (M : ℝ)) *
          f i (Sum.inr w)) ≤ δ := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (normAbs_pos _ hu_ne) _).ne' (hf_pos i _).ne',
          Real.log_rpow (normAbs_pos _ hu_ne)]
        have hdiv : ((1 : ℝ) / (M : ℝ)) * Real.log (normAbs (Sum.inr w) ((u : Kˣ) : K)) +
            Real.log (f i (Sum.inr w)) =
            (D * Real.log (normAbs (Sum.inr w) ((u : Kˣ) : K)) +
              (M : ℝ) * D * Real.log (f i (Sum.inr w))) / ((M : ℝ) * D) := by
          field_simp [hMpos_real.ne', hDpos.ne']
        rw [hdiv]
        exact (div_le_div_of_nonneg_right h1 hMDpos.le).trans hR_div
      exact (Real.log_le_iff_le_exp (mul_pos (Real.rpow_pos_of_pos (normAbs_pos _ hu_ne) _)
        (hf_pos i _))).mp hlog
    · have h1 := (abs_le.mp (hu_inf w₀)).2
      rw [← finrank_mul_log_normAbs_inr w₀ hu_ne] at h1
      simp only [z, ↓reduceIte] at h1
      have hlog : Real.log (normAbs (Sum.inr w₀) ((u : Kˣ) : K) ^ ((1 : ℝ) / (M : ℝ)) *
          f i (Sum.inr w₀)) ≤ Real.log (Real.exp δ * H i) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (normAbs_pos _ hu_ne) _).ne' (hf_pos i _).ne',
          Real.log_rpow (normAbs_pos _ hu_ne),
          Real.log_mul (Real.exp_pos δ).ne' (hH_pos i).ne', Real.log_exp]
        have hdiv : ((1 : ℝ) / (M : ℝ)) * Real.log (normAbs (Sum.inr w₀) ((u : Kˣ) : K)) +
            Real.log (f i (Sum.inr w₀)) - Real.log (H i) =
            (D * Real.log (normAbs (Sum.inr w₀) ((u : Kˣ) : K)) -
              (M : ℝ) * D * (Real.log (H i) - Real.log (f i (Sum.inr w₀)))) / ((M : ℝ) * D) := by
          field_simp [hMpos_real.ne', hDpos.ne']
          ring
        have hle : ((1 : ℝ) / (M : ℝ)) * Real.log (normAbs (Sum.inr w₀) ((u : Kˣ) : K)) +
            Real.log (f i (Sum.inr w₀)) - Real.log (H i) ≤ δ := by
          rw [hdiv]
          exact (div_le_div_of_nonneg_right h1 hMDpos.le).trans hR_div
        linarith
      exact (Real.log_le_log_iff
        (mul_pos (Real.rpow_pos_of_pos (normAbs_pos _ hu_ne) _) (hf_pos i _))
        (mul_pos (Real.exp_pos δ) (hH_pos i))).mp hlog
    · intro v hvS
      have h1 := (abs_le.mp (hu_fin v hvS)).2
      rw [← finrank_mul_log_normAbs_inl v hu_ne] at h1
      simp only [z', sub_neg_eq_add] at h1
      have hlog : Real.log (normAbs (Sum.inl v) ((u : Kˣ) : K) ^ ((1 : ℝ) / (M : ℝ)) *
          f i (Sum.inl v)) ≤ δ := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (normAbs_pos _ hu_ne) _).ne' (hf_pos i _).ne',
          Real.log_rpow (normAbs_pos _ hu_ne)]
        have hdiv : ((1 : ℝ) / (M : ℝ)) * Real.log (normAbs (Sum.inl v) ((u : Kˣ) : K)) +
            Real.log (f i (Sum.inl v)) =
            (D * Real.log (normAbs (Sum.inl v) ((u : Kˣ) : K)) +
              (M : ℝ) * D * Real.log (f i (Sum.inl v))) / ((M : ℝ) * D) := by
          field_simp [hMpos_real.ne', hDpos.ne']
        rw [hdiv]
        exact (div_le_div_of_nonneg_right h1 hMDpos.le).trans hR_div
      exact (Real.log_le_iff_le_exp (mul_pos (Real.rpow_pos_of_pos (normAbs_pos _ hu_ne) _)
        (hf_pos i _))).mp hlog
  choose uS hu_inf hu_w₀ hu_fin using hex_u
  obtain ⟨E, hfinE, s, hs_pow, hs_ne⟩ :=
    exists_adjoin_nth_roots (fun i ↦ ((uS i : Kˣ) : K)) (fun i ↦ (uS i : Kˣ).ne_zero) hMpos
  let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
  let B₀ : Place K → ℝ := fun v ↦
    match v with
    | Sum.inl p => if p ∈ S then Real.exp δ else 1
    | Sum.inr _ => Real.exp δ
  have hB₀_1 : ∀ v, 1 ≤ B₀ v := by
    rintro (p | w)
    · simp only [B₀]; split_ifs
      · exact Real.one_le_exp hδpos.le
      · exact le_rfl
    · exact Real.one_le_exp hδpos.le
  have hB₀_pos : ∀ v, 0 < B₀ v := fun v ↦ lt_of_lt_of_le zero_lt_one (hB₀_1 v)
  have hB₀_sub : Function.mulSupport B₀ ⊆ (T : Set (Place K)) := by
    rintro (p | w) hv
    · have hpS : p ∈ S := by
        by_contra hnot
        exact hv (by simp [B₀, hnot])
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpS))
    · exact Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))
  have hB₀_fin : HasFiniteMulSupport B₀ := T.finite_toSet.subset hB₀_sub
  have hB₀_prod : ∏ᶠ v : Place K, B₀ v ≤ Real.exp ε := by
    have hTval : ∀ v ∈ T, B₀ v = Real.exp δ := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hv1
        simp [B₀, hpS]
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv2
        simp [B₀]
    have hTcard : T.card = Np := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    rw [finprod_eq_prod_of_mulSupport_subset _ hB₀_sub,
      Finset.prod_congr rfl hTval, Finset.prod_const, hTcard, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hle : (Np : ℝ) * (ε / ((Np : ℝ) + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact hle
  let B : Place E → ℝ := pullbackPlaceFactor K E B₀
  refine ⟨E, hfinE, s, B, hs_ne, one_le_pullbackPlaceFactor K E hB₀_1,
    hasFiniteMulSupport_pullbackPlaceFactor K E hB₀_fin,
    (finprod_pullbackPlaceFactor K E hB₀_pos hB₀_fin).trans_le hB₀_prod, ?_, ?_⟩
  · intro i u hu
    have hα_nn : 0 ≤ (placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ) := by positivity
    change twistedLocalHeight (pullbackForms K E (L i)) (pullbackWeights K E (c i)) (Q i) u
        (s i • (algebraMap K E ∘ x i)) ≤ B u
    dsimp only [B]
    rw [twistedLocalHeight_smul, twistedLocalHeight_pullback K E (L i) (c i) (hQ i) u (x i),
      normAbs_nth_root hMpos (hs_pow i) u,
      ← Real.mul_rpow (Real.rpow_nonneg (normAbs_nonneg _ _) _)
        (twistedLocalHeight_nonneg (hQ i).le _ _),
      pullbackPlaceFactor_def]
    refine Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (normAbs_nonneg _ _) _)
        (twistedLocalHeight_nonneg (hQ i).le _ _)) ?_ hα_nn
    cases hv : placeComap K E u with
    | inl p =>
      by_cases hpS : p ∈ S
      · simpa only [B₀, hpS, ↓reduceIte] using hu_fin i p hpS
      · have h1 : normAbs (Sum.inl p) ((uS i : Kˣ) : K) = 1 :=
          normAbs_inl_sunit_eq_one S (uS i) hpS
        have h2 : f i (Sum.inl p) = 1 := hf_outside i p hpS
        change normAbs (Sum.inl p) ((uS i : Kˣ) : K) ^ ((1 : ℝ) / (M : ℝ)) * f i (Sum.inl p) ≤ _
        rw [h1, h2, Real.one_rpow, mul_one]
        simp [B₀, hpS]
    | inr w =>
      have hw : w ≠ w₀ := fun h ↦ hu (by rw [hv, h])
      simpa only [B₀] using hu_inf i w hw
  · intro i u hu
    have hα_nn : 0 ≤ (placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ) := by positivity
    change twistedLocalHeight (pullbackForms K E (L i)) (pullbackWeights K E (c i)) (Q i) u
        (s i • (algebraMap K E ∘ x i)) ≤
      B u * (H i) ^ ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))
    dsimp only [B]
    rw [twistedLocalHeight_smul, twistedLocalHeight_pullback K E (L i) (c i) (hQ i) u (x i),
      normAbs_nth_root hMpos (hs_pow i) u,
      ← Real.mul_rpow (Real.rpow_nonneg (normAbs_nonneg _ _) _)
        (twistedLocalHeight_nonneg (hQ i).le _ _),
      pullbackPlaceFactor_def, hu,
      ← Real.mul_rpow (hB₀_pos (Sum.inr w₀)).le (hH_pos i).le]
    refine Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (normAbs_nonneg _ _) _)
        (twistedLocalHeight_nonneg (hQ i).le _ _)) ?_ hα_nn
    simpa only [B₀] using hu_w₀ i

/-- **Single-place `w₀` vector balancing (single-system special case).** Balances finitely many
nonzero vectors `x : ι → Fin n → K` for a shared twisted height system `(L, c, Q)` simultaneously
over a single finite extension `E / K`. -/
theorem exists_vector_balance_single_system {ι : Type*} [Finite ι]
    (w₀ : InfinitePlace K) {n : ℕ}
    {L : Place K → Fin n → Fin n → K} (hL : ∀ v, LinearIndependent K (L v))
    (hLfin : (Set.range L).Finite) {c : Place K → Fin n → ℝ} (hc : HasFiniteSupport c)
    {Q : ℝ} (hQ : 0 < Q)
    (x : ι → Fin n → K) (hx : ∀ i, x i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
      let _ : NumberField E := numberField_of_finiteDimensional (K := K) (E := E)
      ∃ (s : ι → E) (B : Place E → ℝ),
        (∀ i, s i ≠ 0) ∧
        (∀ u, 1 ≤ B u) ∧
        HasFiniteMulSupport B ∧
        ∏ᶠ u, B u ≤ Real.exp ε ∧
        (∀ i u, placeComap K E u ≠ Sum.inr w₀ →
          twistedLocalHeight (pullbackForms K E L) (pullbackWeights K E c) Q u
            (s i • (fun j ↦ algebraMap K E (x i j))) ≤ B u) ∧
        (∀ i u, placeComap K E u = Sum.inr w₀ →
          twistedLocalHeight (pullbackForms K E L) (pullbackWeights K E c) Q u
            (s i • (fun j ↦ algebraMap K E (x i j))) ≤
            B u * (twistedHeight L c Q (x i)) ^
              ((placeLocalDeg K E u : ℝ) / (Module.finrank K E : ℝ))) :=
  exists_vector_balance w₀ (fun _ ↦ n) (fun _ ↦ L) (fun _ ↦ hL) (fun _ ↦ hLfin)
    (fun _ ↦ c) (fun _ ↦ hc) (fun _ ↦ Q) (fun _ ↦ hQ) x hx hε

end VectorBalancing

end TauCeti
