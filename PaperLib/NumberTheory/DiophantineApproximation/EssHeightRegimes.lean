/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssSpecialization
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Height-regime decomposition for the quantitative unit equation theorem

This module provides the structural reductions linking the specialized number-field unit equation
to the small-height, medium-height, and large-height engines:

* `exists_coeff_absorbed`: absorbs nonzero coefficients `a` into a generator set of rank at most
  `r + 1` while preserving nondegeneracy and cardinality.
* `card_nondegenerate_in_proper_subspace`: bounds the number of nondegenerate solutions lying in
  any proper linear subspace of `K ^ n` by `2 ^ (n - 1)` times the inductive product bound, without
  increasing the multiplicative rank `r`.
* `exists_proper_subspaces_medium_height`: covers every dyadic medium-height shell `(R₀, 2^k R₀]`
  (`R₀ ≥ 2 n² log n`) by at most `k * (1 + 8 n²) ^ r` proper subspaces via Cramer's rule and the
  rank-`r` covering lemma.
-/

public noncomputable section

open Finset Function Matrix Module NumberField Submodule
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

section CoefficientAbsorption

variable {K : Type*} [Field K]

/-- Reindexing a nondegenerate solution along an equivalence preserves nondegeneracy. -/
theorem isNondegenerateSolution_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a x : ι → K} (h : IsNondegenerateSolution a x) (e : κ ≃ ι) :
    IsNondegenerateSolution (a ∘ e) (x ∘ e) := by
  classical
  rw [isNondegenerateSolution_iff]
  refine ⟨?_, fun I hI ↦ ?_⟩
  · have hsum : (∑ j : κ, a (e j) * x (e j)) = ∑ i : ι, a i * x i :=
      Fintype.sum_equiv e (fun j ↦ a (e j) * x (e j)) (fun i ↦ a i * x i) fun _ ↦ rfl
    simp only [Function.comp_apply]
    rw [hsum]
    exact h.sum_eq_one
  · have hsum : (∑ j ∈ I, a (e j) * x (e j)) = ∑ i ∈ I.image e, a i * x i := by
      rw [Finset.sum_image (fun j₁ _ j₂ _ hj ↦ e.injective hj)]
    simp only [Function.comp_apply]
    rw [hsum]
    exact h.subsum_ne_zero (hI.image e)

/-- Absorb the coefficients `a` of a nondegenerate unit equation into a unit vector `aU`, adding at
most one generator to `S`. -/
theorem exists_coeff_absorbed {n r : ℕ} {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {a : Fin n → K} {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsol : ∀ x ∈ T, IsNondegenerateSolution a (fun i ↦ (x i : K))) :
    ∃ (aU : Fin n → Kˣ) (S' : Finset (Fin n → Kˣ)),
      S'.card ≤ r + 1 ∧
      (∀ x ∈ T, ∀ i : Fin n, (aU i : K) = a i) ∧
      (∀ x ∈ T, ∃ k : ℕ, 0 < k ∧
        (aU * x) ^ k ∈ Subgroup.closure (S' : Set (Fin n → Kˣ))) ∧
      (∀ x ∈ T, IsNondegenerateSolution (fun _ : Fin n ↦ (1 : K))
        (fun i ↦ ((aU * x) i : K))) := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hT
    have ha_ne : ∀ i : Fin n, a i ≠ 0 := fun i ↦
      left_ne_zero_of_mul ((hTsol x₀ hx₀).ne_zero i)
    let aU : Fin n → Kˣ := fun i ↦ Units.mk0 (a i) (ha_ne i)
    let S' : Finset (Fin n → Kˣ) := insert aU S
    refine ⟨aU, S', ?_, fun _ _ i ↦ by simp [aU], fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (Finset.card_insert_le aU S).trans (Nat.add_le_add_right hS 1)
    · obtain ⟨k, hk, hxk⟩ := hTrank x hx
      refine ⟨k, hk, ?_⟩
      rw [mul_pow]
      have haU_mem : aU ∈ Subgroup.closure (S' : Set (Fin n → Kˣ)) :=
        Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self aU S))
      have hS_sub : Subgroup.closure (S : Set (Fin n → Kˣ)) ≤
          Subgroup.closure (S' : Set (Fin n → Kˣ)) :=
        Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert aU S))
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ haU_mem k) (hS_sub hxk)
    · have hsol := hTsol x hx
      have hcoord : ∀ i : Fin n, (1 : K) * ((aU * x) i : K) = a i * (x i : K) := fun i ↦ by
        simp [aU]
      rw [isNondegenerateSolution_iff]
      refine ⟨?_, fun I hI ↦ ?_⟩
      · simp_rw [hcoord]
        exact hsol.sum_eq_one
      · simp_rw [hcoord]
        exact hsol.subsum_ne_zero hI
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    subst hT
    exact ⟨1, S, hS.trans (Nat.le_succ r), by simp, by simp, by simp⟩

end CoefficientAbsorption

section ProperSubspaceBound

variable {K : Type*} [Field K]

/-- Every proper subspace of `K ^ n` is orthogonal to a nonzero vector `c : Fin n → K`. -/
theorem exists_nonzero_dotProduct_eq_zero_of_lt_top {n : ℕ} {V : Submodule K (Fin n → K)}
    (hV : V < ⊤) :
    ∃ c : Fin n → K, c ≠ 0 ∧ ∀ x ∈ V, ∑ i : Fin n, c i * x i = 0 := by
  classical
  have hne : V ≠ ⊤ := hV.ne
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n → K, v₀ ∉ V := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.mpr fun x _ ↦ h x)
  let q : (Fin n → K) ⧸ V := Submodule.Quotient.mk v₀
  have hq : q ≠ 0 := by
    intro h0
    exact hv₀ ((Submodule.Quotient.mk_eq_zero V).mp h0)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ q)
  let proj : ((Fin n → K) ⧸ V) →ₗ[K] (K ∙ q) := Submodule.projectionOnto (K ∙ q) W hW
  let toK : (K ∙ q) →ₗ[K] K := (LinearEquiv.toSpanNonzeroSingleton K ((Fin n → K) ⧸ V) q hq).symm
  let φ : (Fin n → K) →ₗ[K] K := (toK.comp proj).comp (Submodule.mkQ V)
  have hφ_ker : ∀ x ∈ V, φ x = 0 := fun x hx ↦ by
    simp [φ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  have hφ_v₀ : φ v₀ ≠ 0 := by
    have hproj_q : proj q = ⟨q, Submodule.mem_span_singleton_self q⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨q, Submodule.mem_span_singleton_self q⟩
    have htoK_q : toK ⟨q, Submodule.mem_span_singleton_self q⟩ = 1 :=
      (LinearEquiv.symm_apply_eq _).mpr (by simp)
    change toK (proj q) ≠ 0
    rw [hproj_q, htoK_q]
    exact one_ne_zero
  let c : Fin n → K := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ x : Fin n → K, φ x = ∑ i : Fin n, c i * x i := fun x ↦ by
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨c, ?_, fun x hx ↦ ?_⟩
  · intro hc0
    apply hφ_v₀
    rw [hφ_eq, hc0]
    simp
  · rw [← hφ_eq]
    exact hφ_ker x hx

/-- Projecting a division-group along a group homomorphism preserves membership in the generated
closure. -/
private theorem divisionGroup_map_hom {m n : ℕ} (f : (Fin n → Kˣ) →* (Fin m → Kˣ))
    {S : Set (Fin n → Kˣ)} {x : Fin n → Kˣ} {k : ℕ}
    (hx : x ^ k ∈ Subgroup.closure S) :
    (f x) ^ k ∈ Subgroup.closure (f '' S) := by
  have hcl : ∀ y ∈ Subgroup.closure S, f y ∈ Subgroup.closure (f '' S) := by
    intro y hy
    refine Subgroup.closure_induction (p := fun y _ ↦ f y ∈ Subgroup.closure (f '' S))
      (fun s hs ↦ Subgroup.subset_closure ⟨s, hs, rfl⟩)
      (by rw [map_one]; exact Subgroup.one_mem _)
      (fun a b _ _ ha hb ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
      (fun a _ ha ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ha) hy
  simpa [map_pow] using hcl (x ^ k) hx

/-- **Proper-subspace induction bound.** If all smaller-dimension unit equations in rank-`r`
division-groups have at most `B m` nondegenerate solutions, then the nondegenerate solutions of
`∑ aᵢ xᵢ = 1` whose weighted point `(aᵢ xᵢ)` lies in a proper subspace `V < ⊤` have cardinality at
most `2 ^ (n - 1) * M`, where `B k * B (n - k) ≤ M` for `1 ≤ k < n`. -/
theorem card_nondegenerate_in_proper_subspace {n r : ℕ} {S : Finset (Fin n → Kˣ)}
    (hS : S.card ≤ r) {a : Fin n → K} {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsol : ∀ x ∈ T, IsNondegenerateSolution a (fun i ↦ (x i : K)))
    {V : Submodule K (Fin n → K)} (hV : V < ⊤)
    (hTV : ∀ x ∈ T, (fun i ↦ a i * (x i : K)) ∈ V)
    {B : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hBmul : ∀ k, 0 < k → k < n → B k * B (n - k) ≤ M)
    (hIH : ∀ (m : ℕ), 0 < m → m < n →
      ∀ (Sm : Finset (Fin m → Kˣ)), Sm.card ≤ r →
      ∀ (am : Fin m → K) (Tm : Finset (Fin m → Kˣ)),
        (∀ x ∈ Tm, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (Sm : Set (Fin m → Kˣ))) →
        (∀ x ∈ Tm, IsNondegenerateSolution am (fun i ↦ (x i : K))) →
        (Tm.card : ℝ) ≤ B m) :
    (T.card : ℝ) ≤ (2 : ℝ) ^ (n - 1) * M := by
  classical
  obtain ⟨c, hc_ne, hcV⟩ := exists_nonzero_dotProduct_eq_zero_of_lt_top hV
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, c i₀ ≠ 0 := Function.ne_iff.mp hc_ne
  let b : Fin n → K := fun i ↦ (1 - c i / c i₀) * a i
  have hb_i₀ : b i₀ = 0 := by simp [b, div_self hi₀]
  have hb_sum : ∀ x ∈ T, ∑ i : Fin n, b i * (x i : K) = 1 := by
    intro x hx
    have hlin : ∑ i : Fin n, c i * (a i * (x i : K)) = 0 := hcV _ (hTV x hx)
    have hsplit : (∑ i : Fin n, b i * (x i : K)) =
        (∑ i : Fin n, a i * (x i : K)) - (c i₀)⁻¹ * ∑ i : Fin n, c i * (a i * (x i : K)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [b]
      ring
    rw [hsplit, (hTsol x hx).sum_eq_one, hlin, mul_zero, sub_zero]
  let subs : Finset (Finset (Fin n)) := (Finset.univ.erase i₀).powerset.filter Finset.Nonempty
  let part (P : Finset (Fin n)) : Finset (Fin n → Kˣ) :=
    T.filter fun x ↦ IsNondegenerateSolution (fun i : ↥P ↦ b i) (fun i : ↥P ↦ (x i : K))
  have hcover : T ⊆ subs.biUnion part := by
    intro x hx
    obtain ⟨I, _, hnd⟩ := exists_sum_eq_zero_and_isNondegenerateSolution_compl (hb_sum x hx)
    refine Finset.mem_biUnion.mpr ⟨Iᶜ, ?_, Finset.mem_filter.mpr ⟨hx, hnd⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
      intro hi0
      have hnz : b i * (x i : K) ≠ 0 := hnd.ne_zero ⟨i, hi⟩
      rw [hi0, hb_i₀, zero_mul] at hnz
      exact hnz rfl
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 := hnd.sum_eq_one
      have h0 : (∑ i : ↥(Iᶜ), b i * (x i : K)) = 0 := by
        rw [Finset.sum_coe_sort Iᶜ fun i ↦ b i * (x i : K), hemp, Finset.sum_empty]
      exact zero_ne_one (h0.symm.trans h1)
  have hpart_le : ∀ P ∈ subs, ((part P).card : ℝ) ≤ M := by
    intro P hP
    have hPsub : P ⊆ Finset.univ.erase i₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
    have hPne : P.Nonempty := (Finset.mem_filter.mp hP).2
    have hi₀P : i₀ ∉ P := fun h ↦ (Finset.mem_erase.mp (hPsub h)).1 rfl
    have hPpos : 0 < P.card := hPne.card_pos
    have hPlt : P.card < n := by
      have h1 : P.card ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hPsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at h1
      have hn0 : 0 < n := Fin.pos i₀
      omega
    let Q : Finset (Fin n) := Pᶜ
    have hQcard : Q.card = n - P.card := by
      simp [Q, Finset.card_compl, Fintype.card_fin]
    have hQpos : 0 < Q.card := by omega
    have hQlt : Q.card < n := by omega
    let eP : Fin P.card ≃ ↥P := P.equivFin.symm
    let eQ : Fin Q.card ≃ ↥Q := Q.equivFin.symm
    let projP : (Fin n → Kˣ) →* (Fin P.card → Kˣ) :=
      MonoidHom.pi fun j ↦ Pi.evalMonoidHom (fun _ : Fin n ↦ Kˣ) (eP j).val
    let projQ : (Fin n → Kˣ) →* (Fin Q.card → Kˣ) :=
      MonoidHom.pi fun j ↦ Pi.evalMonoidHom (fun _ : Fin n ↦ Kˣ) (eQ j).val
    let UP := (part P).image projP
    have hUP_le : (UP.card : ℝ) ≤ B P.card := by
      refine hIH P.card hPpos hPlt (S.image projP) (Finset.card_image_le.trans hS)
        (fun j ↦ b (eP j).val) UP ?_ ?_
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
        obtain ⟨k, hk, hxk⟩ := hTrank x hxT
        refine ⟨k, hk, ?_⟩
        rw [Finset.coe_image]
        exact divisionGroup_map_hom projP hxk
      · intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        have hnd := (Finset.mem_filter.mp hx).2
        exact isNondegenerateSolution_comp_equiv hnd eP
    have hfib_le : ∀ u ∈ UP, (((part P).filter fun x ↦ projP x = u).card : ℝ) ≤ B (n - P.card) := by
      intro u hu
      let fib := (part P).filter fun x ↦ projP x = u
      obtain ⟨x₀, hx₀, hx₀u⟩ := Finset.mem_image.mp hu
      let s_u : K := 1 - ∑ j : Fin P.card, a (eP j).val * (u j : K)
      have hQsum : ∀ x ∈ fib, ∑ i ∈ Q, a i * (x i : K) = s_u := by
        intro x hx
        have hxP : x ∈ part P := (Finset.mem_filter.mp hx).1
        have hxu : projP x = u := (Finset.mem_filter.mp hx).2
        have hxT : x ∈ T := (Finset.mem_filter.mp hxP).1
        have htot : (∑ i ∈ P, a i * (x i : K)) + ∑ i ∈ Q, a i * (x i : K) = 1 := by
          rw [Finset.sum_add_sum_compl P]
          exact (hTsol x hxT).sum_eq_one
        have hPsum : (∑ i ∈ P, a i * (x i : K)) = ∑ j : Fin P.card, a (eP j).val * (u j : K) := by
          rw [← Finset.sum_coe_sort P fun i ↦ a i * (x i : K)]
          refine (Fintype.sum_equiv eP (fun j ↦ a (eP j).val * (u j : K))
            (fun i : ↥P ↦ a i.val * (x i.val : K)) fun j ↦ ?_).symm
          have hj := congrFun hxu j
          simp only [projP, MonoidHom.pi_apply, Pi.evalMonoidHom_apply] at hj
          rw [hj]
        have : ∑ i ∈ Q, a i * (x i : K) = 1 - ∑ i ∈ P, a i * (x i : K) := eq_sub_of_add_eq' htot
        rw [this, hPsum]
      have hsu_ne : s_u ≠ 0 := by
        have hx₀fib : x₀ ∈ fib := Finset.mem_filter.mpr ⟨hx₀, hx₀u⟩
        have hx₀T : x₀ ∈ T := (Finset.mem_filter.mp hx₀).1
        rw [← hQsum x₀ hx₀fib]
        exact (hTsol x₀ hx₀T).subsum_ne_zero ⟨i₀, Finset.mem_compl.mpr hi₀P⟩
      have hinjQ : Set.InjOn projQ (fib : Set (Fin n → Kˣ)) := by
        intro x hx y hy hxy
        have hxu : projP x = u := (Finset.mem_filter.mp hx).2
        have hyu : projP y = u := (Finset.mem_filter.mp hy).2
        funext i
        by_cases hi : i ∈ P
        · let j := eP.symm ⟨i, hi⟩
          have h1 := congrFun hxu j
          have h2 := congrFun hyu j
          simp only [projP, MonoidHom.pi_apply, Pi.evalMonoidHom_apply, j,
            Equiv.apply_symm_apply] at h1 h2
          exact h1.trans h2.symm
        · let j := eQ.symm ⟨i, Finset.mem_compl.mpr hi⟩
          have h1 := congrFun hxy j
          simp only [projQ, MonoidHom.pi_apply, Pi.evalMonoidHom_apply, j,
            Equiv.apply_symm_apply] at h1
          exact h1
      have hcard_eq : fib.card = (fib.image projQ).card :=
        (Finset.card_image_of_injOn hinjQ).symm
      rw [hcard_eq, ← hQcard]
      refine hIH Q.card hQpos hQlt (S.image projQ) (Finset.card_image_le.trans hS)
        (fun j ↦ s_u⁻¹ * a (eQ j).val) (fib.image projQ) ?_ ?_
      · intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        have hxT : x ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        obtain ⟨k, hk, hxk⟩ := hTrank x hxT
        refine ⟨k, hk, ?_⟩
        rw [Finset.coe_image]
        exact divisionGroup_map_hom projQ hxk
      · intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        have hxT : x ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        rw [isNondegenerateSolution_iff]
        refine ⟨?_, fun J hJ ↦ ?_⟩
        · have hsumQ : (∑ j : Fin Q.card, a (eQ j).val * (projQ x j : K)) = s_u := by
            rw [← hQsum x hx, ← Finset.sum_coe_sort Q fun i ↦ a i * (x i : K)]
            exact Fintype.sum_equiv eQ (fun j ↦ a (eQ j).val * (projQ x j : K))
              (fun i : ↥Q ↦ a i.val * (x i.val : K)) fun _ ↦ rfl
          calc ∑ j : Fin Q.card, s_u⁻¹ * a (eQ j).val * (projQ x j : K)
              = s_u⁻¹ * ∑ j : Fin Q.card, a (eQ j).val * (projQ x j : K) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 1 := by rw [hsumQ, inv_mul_cancel₀ hsu_ne]
        · let J' : Finset (Fin n) := J.image fun j ↦ (eQ j).val
          have hJ'ne : J'.Nonempty := hJ.image _
          have hJsum : (∑ j ∈ J, a (eQ j).val * (projQ x j : K)) =
              ∑ i ∈ J', a i * (x i : K) := by
            rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ eQ.injective (Subtype.ext h))]
            rfl
          have hmul : (∑ j ∈ J, s_u⁻¹ * a (eQ j).val * (projQ x j : K)) =
              s_u⁻¹ * ∑ i ∈ J', a i * (x i : K) := by
            rw [← hJsum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hmul]
          exact mul_ne_zero (inv_ne_zero hsu_ne) ((hTsol x hxT).subsum_ne_zero hJ'ne)
    have hB_nonneg : 0 ≤ B (n - P.card) := by
      have h0 := hIH (n - P.card) (by omega) (by omega) ∅ (by simp) 0 ∅ (by simp) (by simp)
      simpa using h0
    calc ((part P).card : ℝ)
        = ∑ u ∈ UP, (((part P).filter fun x ↦ projP x = u).card : ℝ) := by
            exact_mod_cast Finset.card_eq_sum_card_fiberwise
              (f := projP) (s := part P) (t := UP) fun x hx ↦ Finset.mem_image_of_mem projP hx
      _ ≤ ∑ _u ∈ UP, B (n - P.card) := Finset.sum_le_sum hfib_le
      _ = (UP.card : ℝ) * B (n - P.card) := by simp
      _ ≤ B P.card * B (n - P.card) := mul_le_mul_of_nonneg_right hUP_le hB_nonneg
      _ ≤ M := hBmul P.card hPpos hPlt
  have hsubs_card : subs.card ≤ 2 ^ (n - 1) := by
    have h1 : subs.card ≤ (Finset.univ.erase i₀).powerset.card := Finset.card_filter_le _ _
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  calc (T.card : ℝ)
      ≤ ((subs.biUnion part).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ P ∈ subs, ((part P).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ subs, M := Finset.sum_le_sum hpart_le
    _ = (subs.card : ℝ) * M := by simp
    _ ≤ (2 : ℝ) ^ (n - 1) * M := by
          gcongr
          exact_mod_cast hsubs_card

end ProperSubspaceBound

section MediumHeightCramer

variable {K : Type*} [Field K] [NumberField K]

/-- For nonzero `a, b : K`, `absLogH (a / b)` equals `∑ᶠ v, max (log |a|_v) (log |b|_v)`. -/
theorem absLogH_div_eq_finsum_max {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    absLogH (a / b) =
      ∑ᶠ v : Place K, max (Real.log (normAbs v a)) (Real.log (normAbs v b)) := by
  have hsupp_max : Function.HasFiniteSupport
      fun v : Place K ↦ max (Real.log (normAbs v a)) (Real.log (normAbs v b)) := by
    refine ((hasFiniteSupport_log_normAbs a).union (hasFiniteSupport_log_normAbs b)).subset
      fun v hv ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
    exact hv (by simp [hnot.1, hnot.2])
  have hpt : ∀ v : Place K,
      max 0 (Real.log (normAbs v (a / b))) =
        max (Real.log (normAbs v a)) (Real.log (normAbs v b)) - Real.log (normAbs v b) := by
    intro v
    rw [map_div₀, Real.log_div (normAbs_pos v ha).ne' (normAbs_pos v hb).ne']
    rcases le_total (Real.log (normAbs v a)) (Real.log (normAbs v b)) with h | h
    · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_self]
    · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
  have hb0 : ∑ᶠ v : Place K, Real.log (normAbs v b) = 0 := finsum_log_normAbs b
  rw [absLogH_eq_finsum_posLog_normAbs]
  simp_rw [hpt]
  rw [finsum_sub_distrib hsupp_max (hasFiniteSupport_log_normAbs b), hb0, sub_zero]

/-- Local determinant bound at a place `v`: `|det M|_v ≤ C_v * ∏ j, max 1 (⨆ i, |M j i|_v)`,
where `C_v = 1` at finite places and `C_v = (n!) ^ (w.mult / [K : ℚ])` at infinite places `w`. -/
theorem normAbs_det_le_prod_max_one {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (v : Place K) :
    normAbs v M.det ≤
      (match v with
        | Sum.inl _ => (1 : ℝ)
        | Sum.inr w => (n.factorial : ℝ) ^ ((w.mult : ℝ) / finrank ℚ K)) *
      ∏ j : Fin n, max 1 (⨆ i : Fin n, normAbs v (M j i)) := by
  classical
  have hDpos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  cases v with
  | inl p =>
    simp only [one_mul, normAbs_inl]
    let abv := NumberField.HeightOneSpectrum.adicAbv K p
    have hna : IsNonarchimedean abv := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K p
    have hdet : abv M.det ≤ ∏ j : Fin n, max 1 (⨆ i : Fin n, abv (M j i)) := by
      refine Matrix.abv_det_le_prod_of_le M hna fun j i ↦ ?_
      exact le_max_of_le_right
        (le_ciSup (f := fun i : Fin n ↦ abv (M j i)) (Set.finite_range _).bddAbove i)
    have hpow := Real.rpow_le_rpow (abv.nonneg M.det) hdet
      (by positivity : (0 : ℝ) ≤ 1 / finrank ℚ K)
    refine hpow.trans_eq ?_
    rw [← Real.finsetProd_rpow Finset.univ _ (fun j _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have : Nonempty (Fin n) := ⟨j⟩
    have hsup_nn : 0 ≤ ⨆ i : Fin n, abv (M j i) :=
      Real.iSup_nonneg fun i ↦ abv.nonneg (M j i)
    have hrpow_sup : (⨆ i : Fin n, abv (M j i)) ^ ((1 : ℝ) / finrank ℚ K) =
        ⨆ i : Fin n, abv (M j i) ^ ((1 : ℝ) / finrank ℚ K) := by
      have hpos : (0 : ℝ) < 1 / finrank ℚ K := by positivity
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Fin n ↦ abv (M j i)
      have h1 : (⨆ i : Fin n, abv (M j i)) = abv (M j i₀) :=
        le_antisymm (ciSup_le hi₀)
          (le_ciSup (f := fun i ↦ abv (M j i)) (Set.finite_range _).bddAbove i₀)
      have h2 : (⨆ i : Fin n, abv (M j i) ^ ((1 : ℝ) / finrank ℚ K)) =
          abv (M j i₀) ^ ((1 : ℝ) / finrank ℚ K) :=
        le_antisymm (ciSup_le fun i ↦ Real.rpow_le_rpow (abv.nonneg _) (hi₀ i) hpos.le)
          (le_ciSup (f := fun i ↦ abv (M j i) ^ ((1 : ℝ) / finrank ℚ K))
            (Set.finite_range _).bddAbove i₀)
      rw [h1, h2]
    rcases le_total 1 (⨆ i : Fin n, abv (M j i)) with h | h
    · rw [max_eq_right h, hrpow_sup, max_eq_right]
      rw [← hrpow_sup]
      exact Real.one_le_rpow h (by positivity)
    · rw [max_eq_left h, Real.one_rpow, max_eq_left]
      rw [← hrpow_sup]
      exact Real.rpow_le_one hsup_nn h (by positivity)
  | inr w =>
    simp only [normAbs_inr]
    have hαpos : (0 : ℝ) < (w.mult : ℝ) / finrank ℚ K := by
      have hm : (0 : ℝ) < w.mult := Nat.cast_pos.mpr (Nat.pos_of_ne_zero InfinitePlace.mult_ne_zero)
      exact div_pos hm hDpos
    have hdet : w M.det ≤ (n.factorial : ℝ) * ∏ j : Fin n, max 1 (⨆ i : Fin n, w (M j i)) := by
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      have h := Matrix.abv_det_le_factorial_mul_of_forall_perm M.transpose w.val
        (B := ∏ j : Fin n, max 1 (⨆ i : Fin n, w (M j i))) fun σ ↦ by
        refine Finset.prod_le_prod_of_nonneg_of_le (fun j _ ↦ w.val.nonneg _) fun j _ ↦ ?_
        exact le_max_of_le_right
          (le_ciSup (f := fun i : Fin n ↦ w (M j i)) (Set.finite_range _).bddAbove (σ j))
      rw [hcard, Matrix.det_transpose] at h
      exact h
    have hpow := Real.rpow_le_rpow (apply_nonneg w M.det) hdet hαpos.le
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity),
      ← Real.finsetProd_rpow Finset.univ _ (fun _ _ ↦ by positivity)]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have : Nonempty (Fin n) := ⟨j⟩
    have hsup_nn : 0 ≤ ⨆ i : Fin n, w (M j i) := Real.iSup_nonneg fun i ↦ apply_nonneg w (M j i)
    have hrpow_sup : (⨆ i : Fin n, w (M j i)) ^ ((w.mult : ℝ) / finrank ℚ K) =
        ⨆ i : Fin n, w (M j i) ^ ((w.mult : ℝ) / finrank ℚ K) := by
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Fin n ↦ w (M j i)
      have h1 : (⨆ i : Fin n, w (M j i)) = w (M j i₀) :=
        le_antisymm (ciSup_le hi₀)
          (le_ciSup (f := fun i ↦ w (M j i)) (Set.finite_range _).bddAbove i₀)
      have h2 : (⨆ i : Fin n, w (M j i) ^ ((w.mult : ℝ) / finrank ℚ K)) =
          w (M j i₀) ^ ((w.mult : ℝ) / finrank ℚ K) :=
        le_antisymm (ciSup_le fun i ↦ Real.rpow_le_rpow (apply_nonneg w _) (hi₀ i) hαpos.le)
          (le_ciSup (f := fun i ↦ w (M j i) ^ ((w.mult : ℝ) / finrank ℚ K))
            (Set.finite_range _).bddAbove i₀)
      rw [h1, h2]
    rcases le_total 1 (⨆ i : Fin n, w (M j i)) with h | h
    · rw [max_eq_right h, hrpow_sup, max_eq_right]
      rw [← hrpow_sup]
      exact Real.one_le_rpow h hαpos.le
    · rw [max_eq_left h, Real.one_rpow, max_eq_left]
      rw [← hrpow_sup]
      exact Real.rpow_le_one hsup_nn h hαpos.le

/-- Helper: `log (max 1 (⨆ i, normAbs v (u i))) = max 0 (⨆ i, log (normAbs v (u i)))` for units
`u : Fin n → Kˣ`. -/
theorem log_max_one_iSup_normAbs {n : ℕ} (u : Fin n → Kˣ) (v : Place K) :
    Real.log (max 1 (⨆ i : Fin n, normAbs v (u i : K))) =
      max 0 (⨆ i : Fin n, Real.log (normAbs v (u i : K))) := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Fin n ↦ normAbs v (u i : K)
    have hsup1 : (⨆ i : Fin n, normAbs v (u i : K)) = normAbs v (u i₀ : K) :=
      le_antisymm (ciSup_le hi₀)
        (le_ciSup (f := fun i ↦ normAbs v (u i : K)) (Set.finite_range _).bddAbove i₀)
    have hsup2 : (⨆ i : Fin n, Real.log (normAbs v (u i : K))) =
        Real.log (normAbs v (u i₀ : K)) :=
      le_antisymm
        (ciSup_le fun i ↦ Real.log_le_log (normAbs_pos v (u i).ne_zero) (hi₀ i))
        (le_ciSup (f := fun i ↦ Real.log (normAbs v (u i : K))) (Set.finite_range _).bddAbove i₀)
    rw [hsup1, hsup2]
    rcases le_total 1 (normAbs v (u i₀ : K)) with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
    · rw [max_eq_left h, Real.log_one,
        max_eq_left (Real.log_nonpos (normAbs_nonneg v _) h)]
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    simp

/-- **Cramer height bound on a `δ`-ball.** If `n ≥ 1` unit-equation solutions `y 0, …, y (n - 1)`
with `∑ i, y j i = 1` are `K`-linearly independent and lie within `symLogH`-distance `δ` of a
center `c`, then `symLogH c ≤ n² log n + n² δ`. -/
theorem symLogH_le_of_linearIndependent_ball {n : ℕ} (hn : 0 < n) (c : Fin n → Kˣ)
    {δ : ℝ} (y : Fin n → Fin n → Kˣ)
    (hysum : ∀ j : Fin n, ∑ i : Fin n, (y j i : K) = 1)
    (hyli : LinearIndependent K (fun j i ↦ (y j i : K)))
    (hyball : ∀ j : Fin n, symLogH (y j * c⁻¹) ≤ δ) :
    symLogH c ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) + (n : ℝ) ^ 2 * δ := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let u : Fin n → Fin n → Kˣ := fun j ↦ y j * c⁻¹
  let U : Matrix (Fin n) (Fin n) K := Matrix.of fun j i ↦ (u j i : K)
  let Y : Matrix (Fin n) (Fin n) K := Matrix.of fun j i ↦ (y j i : K)
  have hYU : Y = U * Matrix.diagonal (fun i ↦ (c i : K)) := by
    ext j i
    simp [Y, U, u, Matrix.mul_diagonal]
  have hYdet : Y.det ≠ 0 := by
    have hli : LinearIndependent K Y.row := by simpa [Y] using hyli
    have hYunit : IsUnit Y := Matrix.linearIndependent_row_iff_isUnit.mp hli
    exact ((Matrix.isUnit_iff_isUnit_det Y).mp hYunit).ne_zero
  have hUdet : U.det ≠ 0 := by
    intro h0
    apply hYdet
    rw [hYU, Matrix.det_mul, h0, zero_mul]
  have hU_mulVec : U *ᵥ (fun i ↦ (c i : K)) = fun _ ↦ 1 := by
    ext j
    simp only [U, Matrix.mulVec, dotProduct, Matrix.of_apply, u, Pi.mul_apply, Pi.inv_apply,
      Units.val_mul, Units.val_inv_eq_inv_val]
    calc ∑ i : Fin n, (y j i : K) * (c i : K)⁻¹ * (c i : K)
        = ∑ i : Fin n, (y j i : K) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, inv_mul_cancel₀ (c i).ne_zero, mul_one]
      _ = 1 := hysum j
  have hU_unit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hUdet)
  have hcramer : U.cramer (fun _ ↦ (1 : K)) = U.det • (fun i ↦ (c i : K)) := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hU_unit)
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hU_mulVec]
  let archFac : Place K → ℝ := fun v ↦ match v with
    | Sum.inl _ => 1
    | Sum.inr w => (n.factorial : ℝ) ^ ((w.mult : ℝ) / finrank ℚ K)
  let arch : Place K → ℝ := fun v ↦ match v with
    | Sum.inl _ => 0
    | Sum.inr w => ((w.mult : ℝ) / finrank ℚ K) * Real.log (n.factorial : ℝ)
  have harchFac_pos : ∀ v : Place K, 0 < archFac v := fun v ↦ by
    cases v with
    | inl _ => exact zero_lt_one
    | inr w => exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.factorial_pos) _
  have harchFac_log : ∀ v : Place K, Real.log (archFac v) = arch v := fun v ↦ by
    cases v with
    | inl _ => simp [archFac, arch]
    | inr w => simp [archFac, arch, Real.log_rpow (Nat.cast_pos.mpr n.factorial_pos)]
  have hsupp_arch : Function.HasFiniteSupport arch := by
    refine (Set.finite_range (Sum.inr : InfinitePlace K → Place K)).subset fun v hv ↦ ?_
    cases v with
    | inl _ => exact (hv rfl).elim
    | inr w => exact ⟨w, rfl⟩
  have hsum_arch : ∑ᶠ v : Place K, arch v = Real.log (n.factorial : ℝ) := by
    let sInf : Finset (Place K) := Finset.univ.image Sum.inr
    rw [finsum_eq_sum_of_support_subset _ (s := sInf)]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      simp only [arch, ← Finset.sum_mul, ← Finset.sum_div]
      have hmult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
      rw [hmult, div_self (Nat.cast_ne_zero.mpr finrank_pos.ne'), one_mul]
    · intro v hv
      cases v with
      | inl _ => exact (hv rfl).elim
      | inr w => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ w)
  have hcoord : ∀ k : Fin n,
      absLogH (c k : K) ≤ Real.log (n.factorial : ℝ) + ∑ j : Fin n, affLogH (u j) := by
    intro k
    have hck_eq : (U.updateCol k (fun _ ↦ 1)).det = U.det * (c k : K) := by
      have h := congrFun hcramer k
      simpa [Matrix.cramer_apply] using h
    have hnum_ne : (U.updateCol k (fun _ ↦ 1)).det ≠ 0 := by
      rw [hck_eq]
      exact mul_ne_zero hUdet (c k).ne_zero
    have hdiv : (c k : K) = (U.updateCol k (fun _ ↦ 1)).det / U.det := by
      rw [hck_eq, mul_div_cancel_left₀ _ hUdet]
    rw [hdiv, absLogH_div_eq_finsum_max hnum_ne hUdet]
    have hpt : ∀ v : Place K,
        max (Real.log (normAbs v (U.updateCol k (fun _ ↦ 1)).det))
            (Real.log (normAbs v U.det)) ≤
          arch v + ∑ j : Fin n, max 0 (⨆ i : Fin n, Real.log (normAbs v (u j i : K))) := by
      intro v
      have hlog_bound : ∀ (M : Matrix (Fin n) (Fin n) K), M.det ≠ 0 →
          (∀ j i, normAbs v (M j i) ≤ max 1 (⨆ l : Fin n, normAbs v (u j l : K))) →
          Real.log (normAbs v M.det) ≤
            arch v + ∑ j : Fin n, max 0 (⨆ l : Fin n, Real.log (normAbs v (u j l : K))) := by
        intro M hMdet hMle
        have h1 : normAbs v M.det ≤
            archFac v * ∏ j : Fin n, max 1 (⨆ l : Fin n, normAbs v (M j l)) :=
          normAbs_det_le_prod_max_one M v
        have h2 : (∏ j : Fin n, max 1 (⨆ l : Fin n, normAbs v (M j l))) ≤
            ∏ j : Fin n, max 1 (⨆ l : Fin n, normAbs v (u j l : K)) := by
          refine Finset.prod_le_prod_of_nonneg_of_le (fun _ _ ↦ by positivity) fun j _ ↦ ?_
          refine max_le (le_max_left _ _) ?_
          exact ciSup_le fun l ↦ hMle j l
        have hPpos : 0 < ∏ j : Fin n, max 1 (⨆ l : Fin n, normAbs v (u j l : K)) :=
          Finset.prod_pos fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have hle := h1.trans (mul_le_mul_of_nonneg_left h2 (harchFac_pos v).le)
        have hlog := Real.log_le_log (normAbs_pos v hMdet) hle
        rw [Real.log_mul (harchFac_pos v).ne' hPpos.ne', harchFac_log v,
          Real.log_prod (fun j _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')] at hlog
        refine hlog.trans_eq ?_
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ log_max_one_iSup_normAbs (u j) v
      refine max_le (hlog_bound (U.updateCol k (fun _ ↦ 1)) hnum_ne fun j i ↦ ?_)
        (hlog_bound U hUdet fun j i ↦ ?_)
      · by_cases hik : i = k
        · subst hik
          simp [Matrix.updateCol_self]
        · rw [Matrix.updateCol_ne hik]
          exact le_max_of_le_right (le_ciSup (f := fun l ↦ normAbs v (u j l : K))
            (Set.finite_range _).bddAbove i)
      · exact le_max_of_le_right (le_ciSup (f := fun l ↦ normAbs v (u j l : K))
          (Set.finite_range _).bddAbove i)
    have hsupp_lhs : Function.HasFiniteSupport
        fun v : Place K ↦ max (Real.log (normAbs v (U.updateCol k (fun _ ↦ 1)).det))
          (Real.log (normAbs v U.det)) := by
      refine ((hasFiniteSupport_log_normAbs (U.updateCol k (fun _ ↦ 1)).det).union
        (hasFiniteSupport_log_normAbs U.det)).subset fun v hv ↦ ?_
      by_contra hnot
      simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
      exact hv (by simp [hnot.1, hnot.2])
    let sU : Finset (Place K) :=
      Finset.univ.biUnion fun j : Fin n ↦ (hasFiniteSupport_max_iSup_log_normAbs (u j)).toFinset
    have hsU : ∀ j : Fin n,
        Function.support (fun v : Place K ↦ max 0 (⨆ i : Fin n, Real.log (normAbs v (u j i : K)))) ⊆
          (sU : Set (Place K)) := fun j v hv ↦ by
      simp only [Finset.mem_coe, sU, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, (Set.Finite.mem_toFinset (hasFiniteSupport_max_iSup_log_normAbs (u j))).mpr hv⟩
    have hsupp_sum : Function.HasFiniteSupport
        fun v : Place K ↦ ∑ j : Fin n, max 0 (⨆ i : Fin n, Real.log (normAbs v (u j i : K))) := by
      refine sU.finite_toSet.subset fun v hv ↦ ?_
      by_contra hvsU
      apply hv
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_contra hne
      exact hvsU (hsU j hne)
    have hcomm : (∑ᶠ v : Place K, ∑ j : Fin n,
          max 0 (⨆ i : Fin n, Real.log (normAbs v (u j i : K)))) =
        ∑ j : Fin n, affLogH (u j) := by
      rw [finsum_eq_sum_of_support_subset _ (s := sU) (fun v hv ↦ by
        by_contra hvsU
        apply hv
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_contra hne
        exact hvsU (hsU j hne)), Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [affLogH_def, finsum_eq_sum_of_support_subset _ (s := sU) (hsU j)]
    calc ∑ᶠ v : Place K, max (Real.log (normAbs v (U.updateCol k (fun _ ↦ 1)).det))
            (Real.log (normAbs v U.det))
        ≤ ∑ᶠ v : Place K,
            (arch v + ∑ j : Fin n, max 0 (⨆ i : Fin n, Real.log (normAbs v (u j i : K)))) :=
          finsum_le_finsum hsupp_lhs (hsupp_arch.add hsupp_sum) hpt
      _ = (∑ᶠ v : Place K, arch v) +
            ∑ᶠ v : Place K, ∑ j : Fin n, max 0 (⨆ i : Fin n, Real.log (normAbs v (u j i : K))) :=
          finsum_add_distrib hsupp_arch hsupp_sum
      _ = Real.log (n.factorial : ℝ) + ∑ j : Fin n, affLogH (u j) := by
          rw [hsum_arch, hcomm]
  have hfact_le : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have h1 : (n.factorial : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le_pow n
    have h2 := Real.log_le_log (Nat.cast_pos.mpr n.factorial_pos) h1
    simpa [Nat.cast_pow, Real.log_pow] using h2
  have hsum_u : (∑ j : Fin n, affLogH (u j)) ≤ (n : ℝ) * δ := by
    calc ∑ j : Fin n, affLogH (u j)
        ≤ ∑ j : Fin n, symLogH (u j) := Finset.sum_le_sum fun j _ ↦ affLogH_le_symLogH (u j)
      _ ≤ ∑ _j : Fin n, δ := Finset.sum_le_sum fun j _ ↦ hyball j
      _ = (n : ℝ) * δ := by simp
  calc symLogH c = ∑ k : Fin n, absLogH (c k : K) := rfl
    _ ≤ ∑ _k : Fin n, (Real.log (n.factorial : ℝ) + ∑ j : Fin n, affLogH (u j)) :=
          Finset.sum_le_sum fun k _ ↦ hcoord k
    _ = (n : ℝ) * (Real.log (n.factorial : ℝ) + ∑ j : Fin n, affLogH (u j)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * δ) := by gcongr
    _ = (n : ℝ) ^ 2 * Real.log (n : ℝ) + (n : ℝ) ^ 2 * δ := by ring

/-- Any `δ`-ball around a center `c` with `symLogH c > n² log n + n² δ` lies in a single proper
linear subspace of `K ^ n`. -/
theorem exists_proper_subspace_of_medium_ball {n : ℕ} (hn : 0 < n) (c : Fin n → Kˣ)
    {δ : ℝ} (hc : (n : ℝ) ^ 2 * Real.log (n : ℝ) + (n : ℝ) ^ 2 * δ < symLogH c)
    (B : Finset (Fin n → Kˣ))
    (hBsum : ∀ y ∈ B, ∑ i : Fin n, (y i : K) = 1)
    (hBball : ∀ y ∈ B, symLogH (y * c⁻¹) ≤ δ) :
    ∃ V : Submodule K (Fin n → K), V < ⊤ ∧ ∀ y ∈ B, (fun i ↦ (y i : K)) ∈ V := by
  classical
  let Svec : Set (Fin n → K) := (fun y : Fin n → Kˣ ↦ fun i : Fin n ↦ (y i : K)) '' (B : Set _)
  let V : Submodule K (Fin n → K) := Submodule.span K Svec
  refine ⟨V, ?_, fun y hy ↦ Submodule.subset_span ⟨y, hy, rfl⟩⟩
  rw [lt_top_iff_ne_top]
  intro htop
  have hfin : n ≤ Module.finrank K V := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  obtain ⟨v, hvli, hvmem⟩ :=
    (Submodule.le_finrank_span_iff_exists_linearIndependent (s := Svec) (n := n)).mp hfin
  have hpick : ∀ j : Fin n, ∃ y ∈ B, (fun i ↦ (y i : K)) = v j := fun j ↦ hvmem j
  choose y hyB hyv using hpick
  have hyli : LinearIndependent K (fun j i ↦ (y j i : K)) := by
    convert hvli using 1
    ext j i
    exact congrFun (hyv j) i
  have hbound := symLogH_le_of_linearIndependent_ball hn c y
    (fun j ↦ hBsum (y j) (hyB j)) hyli (fun j ↦ hBball (y j) (hyB j))
  linarith

/-- One dyadic medium-height shell `(R, 2 R]` with `R ≥ 2 n² log n` is covered by at most
`(1 + 8 n²) ^ r` proper subspaces. -/
theorem exists_proper_subspaces_dyadic_shell {n r : ℕ} (hn : 0 < n)
    {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsum : ∀ x ∈ T, ∑ i : Fin n, (x i : K) = 1)
    {R : ℝ} (hRpos : 0 < R) (hR : 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ R) :
    ∃ 𝒱 : Finset (Submodule K (Fin n → K)),
      (𝒱.card : ℝ) ≤ (1 + 8 * (n : ℝ) ^ 2) ^ r ∧
      (∀ V ∈ 𝒱, V < ⊤) ∧
      ∀ y ∈ T, R < symLogH y → symLogH y ≤ 2 * R →
        ∃ V ∈ 𝒱, (fun i ↦ (y i : K)) ∈ V := by
  classical
  let Ts := T.filter fun y ↦ R < symLogH y ∧ symLogH y ≤ 2 * R
  let δ : ℝ := R / (2 * (n : ℝ) ^ 2)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδpos : 0 < δ := by positivity
  obtain ⟨C, hCTs, hCcard, hCcov⟩ :=
    exists_ball_cover_rank_symLogH hS (by positivity : 0 ≤ 2 * R) hδpos (T := Ts)
      (fun y hy ↦ hTrank y (Finset.mem_filter.mp hy).1)
      (fun y hy ↦ (Finset.mem_filter.mp hy).2.2)
  have hrad : 1 + 2 * (2 * R) / δ = 1 + 8 * (n : ℝ) ^ 2 := by
    dsimp only [δ]
    field_simp [hRpos.ne', hnR.ne']
    ring
  rw [hrad] at hCcard
  have hball : ∀ c ∈ C, ∃ V : Submodule K (Fin n → K),
      V < ⊤ ∧ ∀ y ∈ Ts.filter (fun y ↦ symLogH (y * c⁻¹) ≤ δ), (fun i ↦ (y i : K)) ∈ V := by
    intro c hc
    have hcR : R < symLogH c := (Finset.mem_filter.mp (hCTs hc)).2.1
    have hcrit : (n : ℝ) ^ 2 * Real.log (n : ℝ) + (n : ℝ) ^ 2 * δ < symLogH c := by
      have hterm : (n : ℝ) ^ 2 * δ = R / 2 := by
        dsimp only [δ]
        field_simp [hnR.ne']
      linarith
    exact exists_proper_subspace_of_medium_ball hn c hcrit
      (Ts.filter fun y ↦ symLogH (y * c⁻¹) ≤ δ)
      (fun y hy ↦ hTsum y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
  let pickV : (Fin n → Kˣ) → Submodule K (Fin n → K) := fun c ↦
    if hc : c ∈ C then (hball c hc).choose else ⊥
  let 𝒱 : Finset (Submodule K (Fin n → K)) := C.image pickV
  refine ⟨𝒱, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans hCcard
  · intro V hV
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hV
    simpa [pickV, hc] using (hball c hc).choose_spec.1
  · intro y hyT hygt hyle
    have hyTs : y ∈ Ts := Finset.mem_filter.mpr ⟨hyT, hygt, hyle⟩
    obtain ⟨c, hcC, hdist⟩ := hCcov y hyTs
    refine ⟨pickV c, Finset.mem_image_of_mem pickV hcC, ?_⟩
    simpa [pickV, hcC] using (hball c hcC).choose_spec.2 y (Finset.mem_filter.mpr ⟨hyTs, hdist⟩)

/-- **Medium-height cover across `m` dyadic shells.** Covers `{y ∈ T | R₀ < symLogH y ≤ 2^m R₀}`
(for `R₀ ≥ 2 n² log n`, `R₀ > 0`) by at most `m * (1 + 8 n²) ^ r` proper subspaces. -/
theorem exists_proper_subspaces_medium_height {n r : ℕ} (hn : 0 < n)
    {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsum : ∀ x ∈ T, ∑ i : Fin n, (x i : K) = 1)
    {R₀ : ℝ} (hR₀pos : 0 < R₀) (hR₀ : 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ R₀) (m : ℕ) :
    ∃ 𝒱 : Finset (Submodule K (Fin n → K)),
      (𝒱.card : ℝ) ≤ (m : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r ∧
      (∀ V ∈ 𝒱, V < ⊤) ∧
      ∀ y ∈ T, R₀ < symLogH y → symLogH y ≤ (2 : ℝ) ^ m * R₀ →
        ∃ V ∈ 𝒱, (fun i ↦ (y i : K)) ∈ V := by
  classical
  induction m with
  | zero =>
    refine ⟨∅, by simp, by simp, fun y _ h1 h2 ↦ ?_⟩
    simp only [pow_zero, one_mul] at h2
    linarith
  | succ k ih =>
    obtain ⟨𝒱₁, hcard₁, hlt₁, hcov₁⟩ := ih
    have hRkpos : 0 < (2 : ℝ) ^ k * R₀ := by positivity
    have hRk : 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (2 : ℝ) ^ k * R₀ := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    obtain ⟨𝒱₂, hcard₂, hlt₂, hcov₂⟩ :=
      exists_proper_subspaces_dyadic_shell hn hS hTrank hTsum hRkpos hRk
    refine ⟨𝒱₁ ∪ 𝒱₂, ?_, ?_, ?_⟩
    · calc ((𝒱₁ ∪ 𝒱₂).card : ℝ)
          ≤ (𝒱₁.card : ℝ) + (𝒱₂.card : ℝ) := by exact_mod_cast Finset.card_union_le 𝒱₁ 𝒱₂
        _ ≤ (k : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r + (1 + 8 * (n : ℝ) ^ 2) ^ r :=
            add_le_add hcard₁ hcard₂
        _ = ((k + 1 : ℕ) : ℝ) * (1 + 8 * (n : ℝ) ^ 2) ^ r := by push_cast; ring
    · intro V hV
      rcases Finset.mem_union.mp hV with h | h
      · exact hlt₁ V h
      · exact hlt₂ V h
    · intro y hyT hygt hyle
      by_cases hmid : symLogH y ≤ (2 : ℝ) ^ k * R₀
      · obtain ⟨V, hV, hyV⟩ := hcov₁ y hyT hygt hmid
        exact ⟨V, Finset.mem_union_left _ hV, hyV⟩
      · have hgt : (2 : ℝ) ^ k * R₀ < symLogH y := not_le.mp hmid
        have hle2 : symLogH y ≤ 2 * ((2 : ℝ) ^ k * R₀) := by
          have heq : (2 : ℝ) ^ (k + 1) * R₀ = 2 * ((2 : ℝ) ^ k * R₀) := by
            rw [pow_succ]; ring
          linarith
        obtain ⟨V, hV, hyV⟩ := hcov₂ y hyT hgt hle2
        exact ⟨V, Finset.mem_union_right _ hV, hyV⟩

end MediumHeightCramer

end TauCeti
