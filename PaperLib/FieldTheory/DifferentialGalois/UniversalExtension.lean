/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.DifferentialGalois.Liouvillian
public import PaperLib.FieldTheory.Transcendence.RationalFunctionField

import Mathlib.Algebra.Colimit.Ring

/-!
# Finitely Generated and Universal Differential Field Extensions

This module develops Kolchin's theory of finitely generated differential field extensions,
differential field amalgamation, and universal differential field extensions in characteristic zero
(Kolchin 1973, Chapter III, §7, p. 133). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Derivation.diffAdjoin`: the differential intermediate field `K⟨S⟩ ⊆ U` generated over `K` by
  all higher `D_U`-iterates of elements of `S`.
* `Derivation.IsDiffFinitelyGenerated`: predicate asserting that `(U, D_U)` is generated as a
  differential field over `K` by a finite subset.
* `Derivation.IsUniversalDiffExtension`: Kolchin's universality predicate for `(U, D_U)` over
  `(K, D_K)` in a fixed universe `u`.
* `Derivation.mvRatFuncODESystemDeriv`: canonical `k`-derivation on the multivariate rational
  function field `FractionRing (MvPolynomial ι F)` extending `D_F` and sending `X i ↦ f i`.

## Main results

* `Derivation.isDifferentialIntermediateField_diffAdjoin`, `Derivation.diffAdjoin_le_iff`,
  `Derivation.isDiffFinitelyGenerated_diffAdjoin`, `Derivation.IsDiffFinitelyGenerated.trans`:
  differential closure, Galois connection, finite generation of differential adjunctions, and tower
  transitivity.
* `Derivation.IsUniversalDiffExtension.exists_diffAlgHom`: universe-polymorphic universal
  embedding property for finitely generated differential extensions.
* `Derivation.exists_amalgamate_diffField`: binary amalgamation of differential field extensions in
  characteristic zero via maximal differential ideals in tensor products.
* `Derivation.exists_isUniversalDiffExtension`: Kolchin's existence theorem for universal
  differential field extensions in characteristic zero via countable direct limits.
* `Derivation.isDiffFinitelyGenerated_mvRatFuncODESystemDeriv`,
  `Derivation.IsUniversalDiffExtension.exists_algIndep_mvRatFuncODESystem_solution`,
  `Derivation.IsUniversalDiffExtension.isAlgClosed`: finite differential generation of rational ODE
  systems, existence of algebraically independent generic ODE solutions, and algebraic closedness
  of characteristic-zero universal differential extensions.
* `Derivation.exists_isUniversalDiffExtension_rat_witness`,
  `Derivation.not_isUniversalDiffExtension_rat_zero`: concrete positive and negative witnesses over
  `(ℚ, 0)`.

## References

* E. R. Kolchin, *Differential Algebra and Algebraic Groups* (1973), Pure and Applied Mathematics
  54, Chapter III, Section 7, p. 133, ISBN 0-12-417650-X.
* Partha Kumbhakar, Varadharaj Ravi Srinivasan, *A note on internality of certain differential
  systems*, arXiv:2509.02439 (2025) (source licensed under CC BY 4.0).

## Tags

differential field, differential intermediate field, universal differential extension,
Kolchin existence theorem, differential amalgamation, algebraic closedness
-/

public section

universe u v

open scoped Polynomial IntermediateField TensorProduct

noncomputable section

namespace Derivation

/-! ### Differential intermediate field generation and finite differential generation -/

section DiffAdjoin

variable (K : Type*) {k U : Type*} [CommSemiring k] [Field K] [Field U] [Algebra k U] [Algebra K U]

/-- The differential intermediate field `K⟨S⟩ ⊆ U` generated over `K` by all `(⇑D_U)^[n] s`. -/
@[expose] def diffAdjoin (D_U : Derivation k U U) (S : Set U) : IntermediateField K U :=
  IntermediateField.adjoin K {z : U | ∃ s ∈ S, ∃ n : ℕ, (⇑D_U)^[n] s = z}

/-- Definitional unfolding of `Derivation.diffAdjoin`. -/
theorem diffAdjoin_def (D_U : Derivation k U U) (S : Set U) :
    diffAdjoin K D_U S =
      IntermediateField.adjoin K {z : U | ∃ s ∈ S, ∃ n : ℕ, (⇑D_U)^[n] s = z} :=
  rfl

/-- Every generator in `S` belongs to `diffAdjoin K D_U S`. -/
theorem subset_diffAdjoin (D_U : Derivation k U U) (S : Set U) :
    S ⊆ (diffAdjoin K D_U S : Set U) :=
  fun s hs ↦ IntermediateField.subset_adjoin K _ ⟨s, hs, 0, rfl⟩

/-- Every `D_U`-iterate `(⇑D_U)^[n] s` of `s ∈ S` belongs to `diffAdjoin K D_U S`. -/
theorem iterate_mem_diffAdjoin (D_U : Derivation k U U) {S : Set U} {s : U}
    (hs : s ∈ S) (n : ℕ) :
    (⇑D_U)^[n] s ∈ diffAdjoin K D_U S :=
  IntermediateField.subset_adjoin K _ ⟨s, hs, n, rfl⟩

/-- Adjoining the empty set of differential generators yields `⊥`. -/
@[simp] theorem diffAdjoin_empty (D_U : Derivation k U U) :
    diffAdjoin K D_U (∅ : Set U) = ⊥ := by
  simp [diffAdjoin_def]

/-- Monotonicity of `diffAdjoin` with respect to subset inclusion. -/
theorem diffAdjoin_mono (D_U : Derivation k U U) {S T : Set U} (hST : S ⊆ T) :
    diffAdjoin K D_U S ≤ diffAdjoin K D_U T :=
  IntermediateField.adjoin_le_iff.mpr fun _ ⟨_, hs, n, hn⟩ ↦
    hn ▸ iterate_mem_diffAdjoin K D_U (hST hs) n

/-- Predicate asserting that `(U, D_U)` is finitely generated as a differential field over `K`. -/
@[expose] def IsDiffFinitelyGenerated (D_U : Derivation k U U) : Prop :=
  ∃ S : Finset U, diffAdjoin K D_U (S : Set U) = ⊤

end DiffAdjoin

private lemma apply_inv_eq_neg_inv_sq_mul {k U : Type*} [CommSemiring k] [Field U] [Algebra k U]
    (D_U : Derivation k U U) (x : U) : D_U x⁻¹ = -(x⁻¹ * (x⁻¹ * D_U x)) := by
  by_cases hx : x = 0
  · simp [hx]
  have h_prod := congrArg D_U (mul_inv_cancel₀ hx)
  rw [D_U.leibniz, D_U.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h_prod
  rw [← one_mul (D_U x⁻¹), ← inv_mul_cancel₀ hx, mul_assoc,
    eq_neg_of_add_eq_zero_left h_prod, mul_neg]

/-- When `D_U` extends `D_K`, `diffAdjoin K D_U S` is a differential intermediate field. -/
theorem isDifferentialIntermediateField_diffAdjoin {k K U : Type*} [CommSemiring k] [Field K]
    [Field U] [Algebra k K] [Algebra k U] [Algebra K U] {D_K : Derivation k K K}
    {D_U : Derivation k U U}
    (h_ext : ∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a)) (S : Set U) :
    (diffAdjoin K D_U S).IsDifferentialIntermediateField D_U := by
  let M := diffAdjoin K D_U S
  let closedSubfield : IntermediateField K U :=
    { carrier := {x : U | x ∈ M ∧ D_U x ∈ M}
      zero_mem' := ⟨M.zero_mem, by simp [M.zero_mem]⟩
      one_mem' := ⟨M.one_mem, by simp [M.zero_mem]⟩
      add_mem' := fun hx hy ↦ ⟨M.add_mem hx.1 hy.1, by rw [map_add]; exact M.add_mem hx.2 hy.2⟩
      mul_mem' := fun hx hy ↦ ⟨M.mul_mem hx.1 hy.1, by
        rw [D_U.leibniz, smul_eq_mul, smul_eq_mul]
        exact M.add_mem (M.mul_mem hx.1 hy.2) (M.mul_mem hy.1 hx.2)⟩
      inv_mem' := fun _ hx ↦ ⟨M.inv_mem hx.1, by
        rw [apply_inv_eq_neg_inv_sq_mul]
        exact M.neg_mem (M.mul_mem (M.inv_mem hx.1) (M.mul_mem (M.inv_mem hx.1) hx.2))⟩
      algebraMap_mem' := fun a ↦ ⟨M.algebraMap_mem a, by rw [h_ext]; exact M.algebraMap_mem _⟩ }
  have hle : M ≤ closedSubfield := IntermediateField.adjoin_le_iff.mpr fun _ ⟨_, hs, n, hn⟩ ↦
    hn ▸ ⟨iterate_mem_diffAdjoin K D_U hs n,
      Function.iterate_succ_apply' (⇑D_U) n _ ▸ iterate_mem_diffAdjoin K D_U hs (n + 1)⟩
  exact fun _ hx ↦ (hle hx).2

/-- Galois connection property of `diffAdjoin`: `diffAdjoin K D_U S ≤ F ↔ S ⊆ F`. -/
theorem diffAdjoin_le_iff {k K U : Type*} [CommSemiring k] [Field K] [Field U]
    [Algebra k U] [Algebra K U] {D_U : Derivation k U U} {S : Set U}
    {F : IntermediateField K U} (hF : F.IsDifferentialIntermediateField D_U) :
    diffAdjoin K D_U S ≤ F ↔ S ⊆ (F : Set U) := by
  refine ⟨fun h ↦ (subset_diffAdjoin K D_U S).trans h, fun hS ↦ ?_⟩
  rw [diffAdjoin_def, IntermediateField.adjoin_le_iff]
  rintro _ ⟨s, hs, n, rfl⟩
  induction n with
  | zero => exact hS hs
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact hF ih

/-- Characterization of `Derivation.IsDiffFinitelyGenerated` by a `Finset` of generators. -/
@[simp, grind =] theorem isDiffFinitelyGenerated_iff {K k U : Type*} [CommSemiring k] [Field K]
    [Field U] [Algebra k U] [Algebra K U] {D_U : Derivation k U U} :
    IsDiffFinitelyGenerated K D_U ↔ ∃ S : Finset U, diffAdjoin K D_U (S : Set U) = ⊤ :=
  Iff.rfl

/-- Every differential field `(K, D_K)` is finitely generated over itself (`S = ∅`). -/
theorem IsDiffFinitelyGenerated.self {k K : Type*} [CommSemiring k] [Field K] [Algebra k K]
    (D_K : Derivation k K K) : IsDiffFinitelyGenerated K D_K :=
  ⟨∅, eq_top_iff.mpr fun x _ ↦ (diffAdjoin K D_K _).algebraMap_mem x⟩

/-- Any field extension finitely generated over `K` is differentially finitely generated. -/
theorem IsDiffFinitelyGenerated.of_adjoin_eq_top {K k U : Type*} [CommSemiring k] [Field K]
    [Field U] [Algebra k U] [Algebra K U] (D_U : Derivation k U U) {S : Finset U}
    (hS : IntermediateField.adjoin K (S : Set U) = ⊤) : IsDiffFinitelyGenerated K D_U :=
  ⟨S, eq_top_iff.mpr <| hS ▸ IntermediateField.adjoin_le_iff.mpr (subset_diffAdjoin K D_U S)⟩

/-- Every finite-dimensional extension `U / K` is finitely generated as a differential field. -/
theorem IsDiffFinitelyGenerated.of_finiteDimensional {K k U : Type*} [CommSemiring k] [Field K]
    [Field U] [Algebra k U] [Algebra K U] [FiniteDimensional K U] (D_U : Derivation k U U) :
    IsDiffFinitelyGenerated K D_U := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := K) (M := U)
  have hle : (⊤ : Submodule K U) ≤ (IntermediateField.adjoin K (S : Set U)).toSubmodule :=
    hS ▸ Submodule.span_le.mpr (IntermediateField.subset_adjoin K (S : Set U))
  exact .of_adjoin_eq_top D_U (S := S) (eq_top_iff.mpr fun _ _ ↦ hle Submodule.mem_top)

private lemma map_iterate_deriv {k R S F : Type*} [CommSemiring k] [CommSemiring R]
    [CommSemiring S] [Algebra k R] [Algebra k S] [FunLike F R S]
    {D₁ : Derivation k R R} {D₂ : Derivation k S S} {φ : F}
    (hφ : ∀ x : R, φ (D₁ x) = D₂ (φ x)) (n : ℕ) (x : R) :
    φ ((⇑D₁)^[n] x) = (⇑D₂)^[n] (φ x) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', hφ, ih, Function.iterate_succ_apply']

private lemma diffAdjoin_map {K k E₁ E₂ : Type*} [CommSemiring k] [Field K] [Field E₁] [Field E₂]
    [Algebra k E₁] [Algebra k E₂] [Algebra K E₁] [Algebra K E₂]
    {D₁ : Derivation k E₁ E₁} {D₂ : Derivation k E₂ E₂}
    (f : E₁ →ₐ[K] E₂) (hf : ∀ x, f (D₁ x) = D₂ (f x)) (S : Set E₁) :
    (diffAdjoin K D₁ S).map f = diffAdjoin K D₂ (f '' S) := by
  rw [diffAdjoin_def, diffAdjoin_def, IntermediateField.adjoin_map]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, n, rfl⟩, rfl⟩
    exact ⟨f s, Set.mem_image_of_mem f hs, n, (map_iterate_deriv hf n s).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, n, rfl⟩
    exact ⟨(⇑D₁)^[n] s, ⟨s, hs, n, rfl⟩, map_iterate_deriv hf n s⟩

private lemma image_attach_image_eq {E U : Type*} [DecidableEq E] (S : Finset U)
    (lift : ∀ u ∈ S, E) (g : E → U) (hlift : ∀ (u : U) (hu : u ∈ S), g (lift u hu) = u) :
    g '' ((S.attach.image fun u ↦ lift u.val u.property) : Set E) = (S : Set U) := by
  ext u
  simp only [Finset.coe_image, Finset.coe_attach, Set.image_image, Set.mem_image, Set.mem_univ,
    true_and, Finset.mem_coe]
  exact ⟨by rintro ⟨v, rfl⟩; rw [hlift v.val v.property]; exact v.property, fun hu ↦ ⟨⟨u, hu⟩,
      hlift u hu⟩⟩

/-- For `S : Finset U` and `D_U` extending `D_K`, `diffAdjoin K D_U S` is finitely generated. -/
theorem isDiffFinitelyGenerated_diffAdjoin {k K U : Type*} [CommSemiring k] [Field K] [Field U]
    [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U}
    (h_ext : ∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a)) (S : Finset U) :
    IsDiffFinitelyGenerated K
      (isDifferentialIntermediateField_diffAdjoin h_ext (S : Set U)).restrictDerivation := by
  classical
  let F := diffAdjoin K D_U (S : Set U)
  let hF := isDifferentialIntermediateField_diffAdjoin h_ext (S : Set U)
  let S_F : Finset F :=
      S.attach.image fun s ↦ ⟨s.val, subset_diffAdjoin K D_U (S : Set U) s.property⟩
  have himg := image_attach_image_eq S (fun s hs ↦ (⟨s, subset_diffAdjoin K D_U _ hs⟩ : F))
    F.val (fun _ _ ↦ rfl)
  have hmap := diffAdjoin_map F.val (D₁ := hF.restrictDerivation) (D₂ := D_U) (fun _ ↦ rfl) S_F
  rw [himg] at hmap
  refine ⟨S_F, eq_top_iff.mpr fun x _ ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ : x.val ∈ (diffAdjoin K hF.restrictDerivation (S_F : Set F)).map F.val :=
    hmap.symm ▸ x.property
  exact Subtype.ext hyx ▸ hy

/-- Transitivity of finite differential generation across a tower `K → M → E`. -/
theorem IsDiffFinitelyGenerated.trans {K k M E : Type*} [CommSemiring k] [Field K] [Field M]
    [Field E] [Algebra k M] [Algebra k E] [Algebra K M] [Algebra M E] [Algebra K E]
    [IsScalarTower K M E] {D_M : Derivation k M M} {D_E : Derivation k E E}
    (hKM : IsDiffFinitelyGenerated K D_M) (hME : IsDiffFinitelyGenerated M D_E)
    (h_ext : ∀ m : M, D_E (algebraMap M E m) = algebraMap M E (D_M m)) :
    IsDiffFinitelyGenerated K D_E := by
  classical
  obtain ⟨S₁, hS₁⟩ := hKM
  obtain ⟨S₂, hS₂⟩ := hME
  let S : Finset E := S₁.image (algebraMap M E) ∪ S₂
  refine ⟨S, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hM_le : ∀ m : M, algebraMap M E m ∈ diffAdjoin K D_E (S : Set E) := fun m ↦ by
    have hmap := diffAdjoin_map (IsScalarTower.toAlgHom K M E) (D₁ := D_M) (D₂ := D_E)
      (fun m ↦ (h_ext m).symm) S₁
    have hsub : (IsScalarTower.toAlgHom K M E) '' (S₁ : Set M) ⊆ (S : Set E) := by
      simp [S, Finset.coe_union, Finset.coe_image]
    exact diffAdjoin_mono K D_E hsub (hmap ▸ ⟨m, hS₁ ▸ IntermediateField.mem_top, rfl⟩)
  let L_M : IntermediateField M E :=
    { (diffAdjoin K D_E (S : Set E)).toSubfield with algebraMap_mem' := hM_le }
  have hle₂ : diffAdjoin M D_E (S₂ : Set E) ≤ L_M :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨_, ht, n, hn⟩ ↦
      hn ▸ iterate_mem_diffAdjoin K D_E (Finset.mem_coe.mpr (Finset.mem_union_right _ ht)) n
  exact hle₂ (hS₂ ▸ IntermediateField.mem_top : x ∈ _)

/-! ### Universal differential field extensions and universe-polymorphic embedding -/

section UniversalDef

variable {k : Type*} {K U : Type u} [CommRing k] [Field K] [Field U]
  [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]

/-- Universal differential field extension `(U, D_U)` of `(K, D_K)` in `Type u` (Kolchin 1973). -/
@[expose] def IsUniversalDiffExtension (D_K : Derivation k K K) (D_U : Derivation k U U) : Prop :=
  (∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a)) ∧
    ∀ (F : IntermediateField K U) (hF : F.IsDifferentialIntermediateField D_U),
      IsDiffFinitelyGenerated K hF.restrictDerivation →
        ∀ (F₁ : Type u) [Field F₁] [Algebra k F₁] [Algebra F F₁] [IsScalarTower k F F₁]
          (D₁ : Derivation k F₁ F₁),
          (∀ x : F, D₁ (algebraMap F F₁ x) = algebraMap F F₁ (hF.restrictDerivation x)) →
            IsDiffFinitelyGenerated F D₁ → ∃ φ : F₁ →ₐ[F] U, ∀ z : F₁, D_U (φ z) = φ (D₁ z)

/-- Characterization of `Derivation.IsUniversalDiffExtension`. -/
@[simp, grind =] theorem isUniversalDiffExtension_iff {D_K : Derivation k K K}
    {D_U : Derivation k U U} :
    IsUniversalDiffExtension D_K D_U ↔
      (∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a)) ∧
        ∀ (F : IntermediateField K U) (hF : F.IsDifferentialIntermediateField D_U),
          IsDiffFinitelyGenerated K hF.restrictDerivation →
            ∀ (F₁ : Type u) [Field F₁] [Algebra k F₁] [Algebra F F₁] [IsScalarTower k F F₁]
              (D₁ : Derivation k F₁ F₁),
              (∀ x : F, D₁ (algebraMap F F₁ x) = algebraMap F F₁ (hF.restrictDerivation x)) →
                IsDiffFinitelyGenerated F D₁ → ∃ φ : F₁ →ₐ[F] U, ∀ z : F₁, D_U (φ z) = φ (D₁ z) :=
  Iff.rfl

/-- In any universal differential field extension `(U, D_U)` of `(K, D_K)`, `D_U` extends `D_K`. -/
theorem IsUniversalDiffExtension.extends {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : IsUniversalDiffExtension D_K D_U) (a : K) :
    D_U (algebraMap K U a) = algebraMap K U (D_K a) :=
  hU.1 a

end UniversalDef

private abbrev JetQuotField (F : Type u) [Field F] (m : ℕ)
    (p : Ideal (MvPolynomial (Fin m × ℕ) F)) : Type u :=
  FractionRing (MvPolynomial (Fin m × ℕ) F ⧸ p)

section JetQuot

open MvPolynomial

variable {k : Type*} {F : Type u} [CommRing k] [Field F] [Algebra k F]

private def jetQuotDerivation (D_F : Derivation k F F) (m : ℕ)
    (p : Ideal (MvPolynomial (Fin m × ℕ) F))
    (hp_diff : p.IsDifferential (differentialPolyDeriv (Fin m) D_F)) :
    Derivation k (JetQuotField F m p) (JetQuotField F m p) :=
  ((differentialPolyDeriv (Fin m) D_F).quotient p hp_diff).localization (nonZeroDivisors _) _

private lemma jetQuot_algebraMap_eq (m : ℕ) (p : Ideal (MvPolynomial (Fin m × ℕ) F)) (c : F) :
    algebraMap F (JetQuotField F m p) c =
      algebraMap _ (JetQuotField F m p) (Ideal.Quotient.mk p (C c)) := by
  rw [IsScalarTower.algebraMap_apply F (MvPolynomial (Fin m × ℕ) F) (JetQuotField F m p) c,
    algebraMap_eq]
  rfl

private lemma jetQuotDerivation_extends (D_F : Derivation k F F) (m : ℕ)
    (p : Ideal (MvPolynomial (Fin m × ℕ) F))
    (hp_diff : p.IsDifferential (differentialPolyDeriv (Fin m) D_F)) (x : F) :
    jetQuotDerivation D_F m p hp_diff (algebraMap F (JetQuotField F m p) x) =
      algebraMap F (JetQuotField F m p) (D_F x) := by
  let dP := differentialPolyDeriv (Fin m) D_F
  rw [jetQuot_algebraMap_eq m p x, jetQuot_algebraMap_eq m p (D_F x)]
  exact ((dP.quotient p hp_diff).localization_algebraMap _ (JetQuotField F m p) _).trans <|
    congrArg (algebraMap _ _) <| (dP.quotient_mk p hp_diff _).trans
      (congrArg (Ideal.Quotient.mk p) (differentialPolyDeriv_C (Fin m) D_F x))

private lemma isDiffFinitelyGenerated_jetQuotDerivation (D_F : Derivation k F F) (m : ℕ)
    (p : Ideal (MvPolynomial (Fin m × ℕ) F)) [p.IsPrime]
    (hp_diff : p.IsDifferential (differentialPolyDeriv (Fin m) D_F)) :
    IsDiffFinitelyGenerated F (jetQuotDerivation D_F m p hp_diff) := by
  classical
  let Q := MvPolynomial (Fin m × ℕ) F ⧸ p
  let JQ := JetQuotField F m p
  let D₀ := jetQuotDerivation D_F m p hp_diff
  let S₀ : Finset JQ := Finset.univ.image fun i : Fin m ↦
    algebraMap Q JQ (Ideal.Quotient.mk p (differentialX F i))
  refine ⟨S₀, eq_top_iff.mpr fun w _ ↦ ?_⟩
  have hpoly (P : MvPolynomial (Fin m × ℕ) F) :
      algebraMap Q JQ (Ideal.Quotient.mk p P) ∈ diffAdjoin F D₀ (S₀ : Set _) := by
    induction P using MvPolynomial.induction_on with
    | C c => exact jetQuot_algebraMap_eq m p c ▸ (diffAdjoin F D₀ _).algebraMap_mem c
    | add _ _ h₁ h₂ =>
      rw [map_add, map_add]
      exact (diffAdjoin F _ _).add_mem h₁ h₂
    | mul_X _ ij h₁ =>
      rw [map_mul, map_mul]
      refine (diffAdjoin F _ _).mul_mem h₁ ?_
      have hi := Finset.mem_image_of_mem
        (fun i : Fin m ↦ algebraMap Q JQ (Ideal.Quotient.mk p (differentialX F i)))
        (Finset.mem_univ ij.1)
      have hiter :
          (⇑D₀)^[ij.2] (algebraMap Q JQ (Ideal.Quotient.mk p (differentialX F ij.1))) =
            algebraMap Q JQ (Ideal.Quotient.mk p (X ij)) := by
        dsimp only [D₀, jetQuotDerivation]
        rw [Derivation.iterate_localization_algebraMap _ JQ _ ij.2,
          (differentialPolyDeriv (Fin m) D_F).quotient_iterate_mk p hp_diff ij.2,
          iterate_differentialPolyDeriv_differentialX]
      exact hiter ▸ iterate_mem_diffAdjoin F _ (Finset.mem_coe.mpr hi) ij.2
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Q) w
  obtain ⟨Pa, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨Pb, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact (diffAdjoin F _ _).div_mem (hpoly Pa) (hpoly Pb)

private lemma exists_jetQuotField_equiv {F₁ : Type v} [Field F₁] [Algebra k F₁] [Algebra F F₁]
    {D_F : Derivation k F F} {D₁ : Derivation k F₁ F₁}
    (h_ext₁ : ∀ x : F, D₁ (algebraMap F F₁ x) = algebraMap F F₁ (D_F x))
    (hF₁_fg : IsDiffFinitelyGenerated F D₁) :
    ∃ (m : ℕ) (p : Ideal (MvPolynomial (Fin m × ℕ) F)) (_ : p.IsPrime)
      (hp_diff : p.IsDifferential (differentialPolyDeriv (Fin m) D_F))
      (e : JetQuotField F m p ≃ₐ[F] F₁),
      ∀ z : JetQuotField F m p, e (jetQuotDerivation D_F m p hp_diff z) = D₁ (e z) := by
  classical
  -- Step 1: Present `F₁` as a quotient of the differential polynomial ring over `F`.
  obtain ⟨S₁, hS₁⟩ := hF₁_fg
  let m : ℕ := S₁.card
  let eS : Fin m ≃ S₁ := S₁.equivFin.symm
  let Φ_ring : MvPolynomial (Fin m × ℕ) F →+* F₁ :=
    differentialEval₂Hom (algebraMap F F₁) (⇑D₁) fun i ↦ (eS i).val
  let Φ : MvPolynomial (Fin m × ℕ) F →ₐ[F] F₁ :=
    { Φ_ring with
      commutes' := fun c ↦ by rw [algebraMap_eq]; exact differentialEval₂Hom_C _ _ _ c }
  let p := RingHom.ker Φ_ring
  have hp_prime : p.IsPrime := RingHom.ker_isPrime Φ_ring
  have hf_comm : ∀ x : F, algebraMap F F₁ (D_F x) = D₁ (algebraMap F F₁ x) :=
    fun x ↦ (h_ext₁ x).symm
  have hp_diff : p.IsDifferential (differentialPolyDeriv (Fin m) D_F) :=
    isDifferential_ker_differentialEval₂Hom hf_comm _
  -- Step 2: Descend `Φ` to an injective differential `F`-algebra homomorphism on `R ⧸ p`.
  let Q := MvPolynomial (Fin m × ℕ) F ⧸ p
  let ψ_Q : Q →ₐ[F] F₁ := Ideal.Quotient.liftₐ p Φ fun _ h ↦ h
  have hψ_mk : ∀ P, ψ_Q (Ideal.Quotient.mk p P) = Φ_ring P := fun _ ↦ rfl
  have hψ_Q_inj : Function.Injective ψ_Q := fun q₁ q₂ hq ↦ by
    obtain ⟨P₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨P₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    rw [← sub_eq_zero, ← map_sub] at hq ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  have hψ_Q_diff :
      ∀ q : Q, ψ_Q ((differentialPolyDeriv (Fin m) D_F).quotient p hp_diff q) = D₁ (ψ_Q q) :=
    fun q ↦ by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [(differentialPolyDeriv (Fin m) D_F).quotient_mk p hp_diff P, hψ_mk, hψ_mk]
      exact differentialEval₂Hom_differentialPolyDeriv hf_comm _ P
  -- Step 3: Lift to `JetQuotField F m p`, verify surjectivity, and match the localized derivation.
  let _ : p.IsPrime := hp_prime
  let ψ₀ : JetQuotField F m p →ₐ[F] F₁ := IsFractionRing.liftAlgHom hψ_Q_inj
  have hψ₀_algMap : ∀ q : Q, ψ₀ (algebraMap Q (JetQuotField F m p) q) = ψ_Q q :=
    IsFractionRing.lift_algebraMap hψ_Q_inj
  have hψ₀_surj : Function.Surjective ψ₀ := fun z ↦ by
    have hle : diffAdjoin F D₁ (S₁ : Set F₁) ≤ ψ₀.fieldRange :=
      IntermediateField.adjoin_le_iff.mpr fun _ ⟨s, hs, n, hn⟩ ↦ by
        subst hn
        refine ⟨algebraMap Q _ (Ideal.Quotient.mk p (X (eS.symm ⟨s, hs⟩, n))), ?_⟩
        change ψ₀ (algebraMap Q _ _) = (⇑D₁)^[n] s
        rw [hψ₀_algMap, hψ_mk, differentialEval₂Hom_X]
        exact congrArg (⇑D₁)^[n] (congrArg Subtype.val (eS.apply_symm_apply ⟨s, hs⟩))
    exact hle (hS₁ ▸ IntermediateField.mem_top : z ∈ _)
  refine ⟨m, p, hp_prime, hp_diff, AlgEquiv.ofBijective ψ₀ ⟨ψ₀.injective, hψ₀_surj⟩, ?_⟩
  let _ : Module (JetQuotField F m p) F₁ := ψ₀.toRingHom.toModule
  let D₀ := jetQuotDerivation D_F m p hp_diff
  refine fun z ↦ congrFun (IsLocalization.eq_of_leibniz (nonZeroDivisors Q)
    (δ₁ := fun z ↦ ψ₀ (D₀ z)) (δ₂ := fun z ↦ D₁ (ψ₀ z))
    (fun a b ↦ by change _ = ψ₀ a * _ + ψ₀ b * _; simp [D₀.leibniz, smul_eq_mul])
    (fun a b ↦ by change _ = ψ₀ a * _ + ψ₀ b * _; simp [D₁.leibniz, smul_eq_mul])
    fun q ↦ ?_) z
  change ψ₀ (((differentialPolyDeriv (Fin m) D_F).quotient p hp_diff).localization
    (nonZeroDivisors Q) _ (algebraMap Q _ q)) = D₁ (ψ₀ (algebraMap Q _ q))
  rw [Derivation.localization_algebraMap, hψ₀_algMap, hψ₀_algMap, hψ_Q_diff]

end JetQuot

/-- Universe-polymorphic universal embedding over a finitely generated differential subfield. -/
theorem IsUniversalDiffExtension.exists_diffAlgHom {k : Type*} {K U : Type u} [CommRing k]
    [Field K] [Field U] [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U} (hU : IsUniversalDiffExtension D_K D_U)
    {F : IntermediateField K U} (hF : F.IsDifferentialIntermediateField D_U)
    (hF_fg : IsDiffFinitelyGenerated K hF.restrictDerivation)
    (F₁ : Type v) [Field F₁] [Algebra k F₁] [Algebra F F₁] (D₁ : Derivation k F₁ F₁)
    (h_ext₁ : ∀ x : F, D₁ (algebraMap F F₁ x) = algebraMap F F₁ (hF.restrictDerivation x))
    (hF₁_fg : IsDiffFinitelyGenerated F D₁) :
    ∃ φ : F₁ →ₐ[F] U, ∀ z : F₁, D_U (φ z) = φ (D₁ z) := by
  let D_F := hF.restrictDerivation
  obtain ⟨m, p, hp_prime, hp_diff, e, he_diff⟩ := exists_jetQuotField_equiv h_ext₁ hF₁_fg
  let _ : p.IsPrime := hp_prime
  obtain ⟨φ₀, hφ₀⟩ := hU.2 F hF hF_fg (JetQuotField F m p) (jetQuotDerivation D_F m p hp_diff)
    (jetQuotDerivation_extends D_F m p hp_diff)
    (isDiffFinitelyGenerated_jetQuotDerivation D_F m p hp_diff)
  let _ : SMul F (JetQuotField F m p) := Algebra.toSMul
  refine ⟨φ₀.comp e.symm.toAlgHom, fun z ↦ ?_⟩
  have hsymm : jetQuotDerivation D_F m p hp_diff (e.symm z) = e.symm (D₁ z) :=
    e.injective (by rw [e.apply_symm_apply, he_diff, e.apply_symm_apply])
  change D_U (φ₀ (e.symm z)) = φ₀ (e.symm (D₁ z))
  rw [hφ₀, hsymm]

/-! ### Differential field amalgamation and Kolchin's existence theorem in characteristic zero -/

private lemma isPrime_of_isMaximalDifferential_charZero {k F R : Type*} [CommRing k] [Field F]
    [CharZero F] [CommRing R] [Algebra k R] [Algebra F R] {D : Derivation k R R} {m : Ideal R}
    (hm : m.IsMaximalDifferential D) : m.IsPrime := by
  let _ : Algebra ℚ R := ((algebraMap F R).comp (algebraMap ℚ F)).toAlgebra
  exact hm.isPrime

/-- Binary amalgamation of differential field extensions in characteristic zero over `(F, D_F)`. -/
theorem exists_amalgamate_diffField {k : Type*} {F E₁ E₂ : Type u} [CommRing k] [Field F]
    [CharZero F] [Field E₁] [Field E₂] [Algebra k F] [Algebra k E₁] [Algebra k E₂] [Algebra F E₁]
    [Algebra F E₂] [IsScalarTower k F E₁] {D_F : Derivation k F F} {D₁ : Derivation k E₁ E₁}
    {D₂ : Derivation k E₂ E₂}
    (h₁ : ∀ f : F, D₁ (algebraMap F E₁ f) = algebraMap F E₁ (D_F f))
    (h₂ : ∀ f : F, D₂ (algebraMap F E₂ f) = algebraMap F E₂ (D_F f)) :
    ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (_ : Algebra k L) (_ : Algebra F L)
      (_ : IsScalarTower k F L) (D_L : Derivation k L L) (ι₁ : E₁ →ₐ[F] L) (ι₂ : E₂ →ₐ[F] L),
      (∀ f : F, D_L (algebraMap F L f) = algebraMap F L (D_F f)) ∧
        (∀ x : E₁, D_L (ι₁ x) = ι₁ (D₁ x)) ∧ (∀ y : E₂, D_L (ι₂ y) = ι₂ (D₂ y)) := by
  have _ : Module.Free F E₁ := Module.Free.of_divisionRing F E₁
  have _ : Nontrivial (E₁ ⊗[F] E₂) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left F E₁ E₂
      (algebraMap F E₂).injective
  obtain ⟨m, hm⟩ := Ideal.exists_isMaximalDifferential (tensorDerivation h₁ h₂)
  have _ : m.IsPrime := isPrime_of_isMaximalDifferential_charZero (F := F) hm
  let Q := (E₁ ⊗[F] E₂) ⧸ m
  let _ : IsDomain Q := Ideal.Quotient.isDomain m
  let L := FractionRing Q
  let td := (tensorDerivation h₁ h₂).quotient m hm.isDifferential
  let D_L := td.localization (nonZeroDivisors Q) L
  let inc₁ : E₁ →ₐ[F] E₁ ⊗[F] E₂ := Algebra.TensorProduct.includeLeft
  let inc₂ : E₂ →ₐ[F] E₁ ⊗[F] E₂ := Algebra.TensorProduct.includeRight
  let ι₁ : E₁ →ₐ[F] L := (IsScalarTower.toAlgHom F Q L).comp ((Ideal.Quotient.mkₐ F m).comp inc₁)
  let ι₂ : E₂ →ₐ[F] L := (IsScalarTower.toAlgHom F Q L).comp ((Ideal.Quotient.mkₐ F m).comp inc₂)
  have hι₁ : ∀ x : E₁, D_L (ι₁ x) = ι₁ (D₁ x) := fun x ↦ by
    change td.localization _ L (algebraMap Q L (Ideal.Quotient.mk m (inc₁ x))) = _
    rw [Derivation.localization_algebraMap, Derivation.quotient_mk,
      tensorDerivation_algebraMap_left h₁ h₂ x]
    rfl
  have hι₂ : ∀ y : E₂, D_L (ι₂ y) = ι₂ (D₂ y) := fun y ↦ by
    change td.localization _ L (algebraMap Q L (Ideal.Quotient.mk m (inc₂ y))) = _
    rw [Derivation.localization_algebraMap, Derivation.quotient_mk,
      tensorDerivation_algebraMap_right h₁ h₂ y]
    rfl
  exact ⟨L, inferInstance, charZero_of_injective_ringHom (algebraMap F L).injective,
    inferInstance, inferInstance, inferInstance, D_L, ι₁, ι₂,
    fun f ↦ by rw [← ι₁.commutes f, hι₁, h₁, ι₁.commutes], hι₁, hι₂⟩

section FamilyAmalgamate

open MvPolynomial

private lemma exists_amalgamate_finset {k : Type*} {B I : Type u} [CommRing k] [Field B]
    [CharZero B] [Algebra k B] {D_B : Derivation k B B} (L : I → Type u) [∀ i, Field (L i)]
    [∀ i, Algebra k (L i)] [∀ i, Algebra B (L i)] [∀ i, IsScalarTower k B (L i)]
    (D_L : ∀ i, Derivation k (L i) (L i))
    (h_ext : ∀ i (b : B), D_L i (algebraMap B (L i) b) = algebraMap B (L i) (D_B b))
    (s : Finset I) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : CharZero Ω) (_ : Algebra k Ω) (_ : Algebra B Ω)
      (_ : IsScalarTower k B Ω) (D_Ω : Derivation k Ω Ω) (ψ : ∀ i ∈ s, L i →ₐ[B] Ω),
      (∀ b : B, D_Ω (algebraMap B Ω b) = algebraMap B Ω (D_B b)) ∧
        ∀ (i : I) (hi : i ∈ s) (x : L i), D_Ω (ψ i hi x) = ψ i hi (D_L i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, D_B,
      fun _ hi ↦ False.elim (Finset.notMem_empty _ hi), fun _ ↦ rfl,
      fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | insert i₀ s' _ ih =>
    obtain ⟨E', fE', cE', akE', aBE', tE', D_E', ψ', h_extE', hψ'⟩ := ih
    let _ := fE'
    have _ := cE'
    let _ := akE'
    let _ := aBE'
    have _ := tE'
    obtain ⟨Ω, fΩ, cΩ, akΩ, aBΩ, tΩ, D_Ω, ι₁, ι₂, h_extΩ, hι₁, hι₂⟩ :=
      exists_amalgamate_diffField (h_ext i₀) h_extE'
    let _ := fΩ
    let _ := aBΩ
    refine ⟨Ω, fΩ, cΩ, akΩ, aBΩ, tΩ, D_Ω,
      fun i hi ↦ if h : i = i₀ then h ▸ ι₁
        else ι₂.comp (ψ' i (Finset.mem_of_mem_insert_of_ne hi h)),
      h_extΩ, fun i hi x ↦ ?_⟩
    dsimp only
    split_ifs with h
    · subst h
      exact hι₁ x
    · simp only [AlgHom.comp_apply]
      rw [hι₂, hψ']

private def mvPolyVarDeriv {k B σ : Type*} [CommRing k] [Field B] [Algebra k B]
    (D_B : Derivation k B B) (d : σ → σ) :
    Derivation k (MvPolynomial σ B) (MvPolynomial σ B) :=
  coeffDerivation σ D_B + (mkDerivation B fun v ↦ X (d v)).restrictScalars k

private lemma mvPolyVarDeriv_C {k B σ : Type*} [CommRing k] [Field B] [Algebra k B]
    (D_B : Derivation k B B) (d : σ → σ) (b : B) :
    mvPolyVarDeriv D_B d (C b) = C (D_B b) := by
  simp only [mvPolyVarDeriv, add_apply, restrictScalars_apply, coeffDerivation_C]
  rw [← algebraMap_eq, Derivation.map_algebraMap, add_zero]

private lemma mvPolyVarDeriv_X {k B σ : Type*} [CommRing k] [Field B] [Algebra k B]
    (D_B : Derivation k B B) (d : σ → σ) (v : σ) :
    mvPolyVarDeriv D_B d (X v) = X (d v) := by
  simp [mvPolyVarDeriv]

private lemma exists_amalgamate_family {k : Type*} {B I : Type u} [CommRing k] [Field B]
    [CharZero B] [Algebra k B] {D_B : Derivation k B B} (L : I → Type u) [∀ i, Field (L i)]
    [∀ i, Algebra k (L i)] [∀ i, Algebra B (L i)] [∀ i, IsScalarTower k B (L i)]
    (D_L : ∀ i, Derivation k (L i) (L i))
    (h_ext : ∀ i (b : B), D_L i (algebraMap B (L i) b) = algebraMap B (L i) (D_B b)) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : CharZero Ω) (_ : Algebra k Ω) (_ : Algebra B Ω)
      (_ : IsScalarTower k B Ω) (D_Ω : Derivation k Ω Ω) (emb : ∀ i, L i →ₐ[B] Ω),
      (∀ b : B, D_Ω (algebraMap B Ω b) = algebraMap B Ω (D_B b)) ∧
        ∀ i (x : L i), D_Ω (emb i x) = emb i (D_L i x) := by
  classical
  -- Step 1: Form the universal polynomial ring over `B` and check `D_R`-stability of `span G`.
  let V : Type u := Σ i : I, L i
  let R : Type u := MvPolynomial V B
  let D_R : Derivation k R R := mvPolyVarDeriv D_B fun v ↦ ⟨v.1, D_L v.1 v.2⟩
  let G : Set R := {P : R | ∃ (i : I) (Q : MvPolynomial (L i) B),
    aeval (R := B) id Q = 0 ∧ rename (Sigma.mk i) Q = P}
  have hJ_diff : (Ideal.span G).IsDifferential D_R := by
    rw [Ideal.isDifferential_span_iff]
    rintro _ ⟨i, Q, hQ0, rfl⟩
    let D_i := mvPolyVarDeriv D_B (⇑(D_L i))
    have hren : ∀ P : MvPolynomial (L i) B,
        D_R (rename (Sigma.mk i) P) = rename (Sigma.mk i) (D_i P) := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C b => rw [rename_C, mvPolyVarDeriv_C, mvPolyVarDeriv_C, rename_C]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X _ x h₁ =>
        rw [map_mul, rename_X, D_R.leibniz, D_i.leibniz, map_add, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_mul, map_mul, h₁, mvPolyVarDeriv_X, mvPolyVarDeriv_X,
          rename_X, rename_X]
    have haev : ∀ P : MvPolynomial (L i) B,
        aeval (R := B) id (D_i P) = D_L i (aeval (R := B) id P) := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C b => rw [mvPolyVarDeriv_C, aeval_C, aeval_C, h_ext i b]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | mul_X _ x h₁ =>
        rw [D_i.leibniz, map_mul, (D_L i).leibniz, map_add, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, map_mul, map_mul, h₁, mvPolyVarDeriv_X, aeval_X, aeval_X]
        rfl
    rw [hren]
    exact Ideal.subset_span ⟨i, D_i Q, by rw [haev, hQ0, map_zero], rfl⟩
  -- Step 2: Show `Ideal.span G ≠ ⊤` via finite amalgamation over the indices in a finite witness.
  have hJ_ne_top : Ideal.span G ≠ ⊤ := fun htop ↦ by
    obtain ⟨F_gen, hF_sub, h1_mem⟩ :=
      Submodule.mem_span_finite_of_mem_span (htop.symm ▸ Submodule.mem_top : (1 : R) ∈ _)
    let s : Finset I := Finset.univ.image fun g : F_gen ↦ (hF_sub g.property).choose
    obtain ⟨E, fE, _, _, aBE, _, _, ψ, _, _⟩ := exists_amalgamate_finset L D_L h_ext s
    let _ := fE
    let _ := aBE
    let Ev : R →ₐ[B] E := aeval fun v : V ↦ if hv : v.1 ∈ s then ψ v.1 hv v.2 else 0
    have hEv_zero : (F_gen : Set R) ⊆ RingHom.ker Ev.toRingHom := fun g hg ↦ by
      let i := (hF_sub hg).choose
      obtain ⟨Q, hQ0, hQg⟩ := (hF_sub hg).choose_spec
      have his : i ∈ s := Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
      change Ev g = 0
      rw [← hQg]
      change aeval _ (rename _ Q) = 0
      rw [aeval_rename]
      have hfn :
          ((fun v : V ↦ if hv : v.1 ∈ s then ψ v.1 hv v.2 else 0) ∘ Sigma.mk i) = ⇑(ψ i his) := by
        ext x
        simp [his]
      have hcomp : aeval (R := B) (⇑(ψ i his)) = (ψ i his).comp (aeval (R := B) id) :=
        algHom_ext fun _ ↦ by simp
      rw [hfn, DFunLike.congr_fun hcomp Q, AlgHom.comp_apply, hQ0, map_zero]
    have h10 : Ev 1 = 0 := Ideal.span_le.mpr hEv_zero h1_mem
    exact one_ne_zero (map_one Ev ▸ h10)
  -- Step 3: Pass to the fraction field modulo a maximal differential ideal above `Ideal.span G`.
  obtain ⟨m, hJm, hm⟩ := Ideal.exists_le_isMaximalDifferential hJ_ne_top hJ_diff
  have _ : m.IsPrime := isPrime_of_isMaximalDifferential_charZero (F := B) hm
  let Q_m := R ⧸ m
  let _ : IsDomain Q_m := Ideal.Quotient.isDomain m
  let B' := FractionRing Q_m
  let dq := D_R.quotient m hm.isDifferential
  let D_B' := dq.localization (nonZeroDivisors Q_m) B'
  have hrel_mk : ∀ (i : I) (Q : MvPolynomial (L i) B),
      aeval (R := B) id Q = 0 → Ideal.Quotient.mk m (rename (Sigma.mk i) Q) = 0 := fun i Q hQ0 ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hJm (Ideal.subset_span ⟨i, Q, hQ0, rfl⟩))
  let embQ : ∀ i : I, L i →ₐ[B] Q_m := fun i ↦
    { toFun := fun x ↦ Ideal.Quotient.mk m (X ⟨i, x⟩)
      map_one' := by
        have h := hrel_mk i (X 1 - 1) (by simp)
        rwa [map_sub, rename_X, map_one, map_sub, map_one, sub_eq_zero] at h
      map_mul' := fun x y ↦ by
        have h := hrel_mk i (X (x * y) - X x * X y) (by simp)
        rwa [map_sub, map_mul, rename_X, rename_X, rename_X, map_sub, map_mul, sub_eq_zero] at h
      map_zero' := by simpa [rename_X] using hrel_mk i (X 0) (by simp)
      map_add' := fun x y ↦ by
        have h := hrel_mk i (X (x + y) - (X x + X y)) (by simp)
        rwa [map_sub, map_add, rename_X, rename_X, rename_X, map_sub, map_add, sub_eq_zero] at h
      commutes' := fun b ↦ by
        have h := hrel_mk i (X (algebraMap B _ b) - C b) (by simp)
        rw [map_sub, rename_X, rename_C, map_sub, sub_eq_zero] at h
        rw [h, IsScalarTower.algebraMap_apply B R Q_m, algebraMap_eq]
        rfl }
  let emb : ∀ i : I, L i →ₐ[B] B' := fun i ↦ (IsScalarTower.toAlgHom B Q_m B').comp (embQ i)
  have h_extB' : ∀ b : B, D_B' (algebraMap B B' b) = algebraMap B B' (D_B b) := fun b ↦ by
    have hmap (c : B) : algebraMap B B' c = algebraMap Q_m B' (Ideal.Quotient.mk m (C c)) := by
      rw [IsScalarTower.algebraMap_apply B R B' c, algebraMap_eq]
      rfl
    rw [hmap b, hmap (D_B b)]
    change dq.localization _ B' (algebraMap Q_m B' (Ideal.Quotient.mk m (C b))) = _
    rw [Derivation.localization_algebraMap, Derivation.quotient_mk, mvPolyVarDeriv_C]
  refine ⟨B', inferInstance, charZero_of_injective_ringHom (algebraMap B B').injective,
    inferInstance, inferInstance, inferInstance, D_B', emb, h_extB', fun i x ↦ ?_⟩
  change dq.localization _ B' (algebraMap Q_m B' (Ideal.Quotient.mk m (X ⟨i, x⟩))) = _
  rw [Derivation.localization_algebraMap, Derivation.quotient_mk, mvPolyVarDeriv_X]
  rfl

end FamilyAmalgamate

private structure DiffExt (k : Type*) (K : Type u) [CommRing k] [Field K] [Algebra k K]
    (D_K : Derivation k K K) where
  carrier : Type u
  instField : Field carrier
  instCharZero : CharZero carrier
  instAlgk : Algebra k carrier
  instAlgK : Algebra K carrier
  instTower : IsScalarTower k K carrier
  deriv : Derivation k carrier carrier
  h_ext : ∀ a : K, deriv (algebraMap K carrier a) = algebraMap K carrier (D_K a)

private structure StepIndex {k : Type*} {K B : Type u} [CommRing k] [Field K] [Field B]
    [Algebra k K] [Algebra k B] [Algebra K B] [IsScalarTower k K B] {D_K : Derivation k K K}
    {D_B : Derivation k B B}
    (h_extB : ∀ a : K, D_B (algebraMap K B a) = algebraMap K B (D_K a)) : Type u where
  S : Finset B
  m : ℕ
  p : Ideal (MvPolynomial (Fin m × ℕ) (diffAdjoin K D_B (S : Set B)))
  hp_prime : p.IsPrime
  hp_diff : p.IsDifferential (MvPolynomial.differentialPolyDeriv (Fin m)
    (isDifferentialIntermediateField_diffAdjoin h_extB (S : Set B)).restrictDerivation)

private def JetEmbedSpec {k : Type*} {F Ω : Type u} [CommRing k] [Field F] [Field Ω]
    [Algebra k F] [Algebra k Ω] (D_F : Derivation k F F) (D_Ω : Derivation k Ω Ω)
    (j : F →+* Ω) (m : ℕ) (p : Ideal (MvPolynomial (Fin m × ℕ) F))
    (hp_diff : p.IsDifferential (MvPolynomial.differentialPolyDeriv (Fin m) D_F)) : Prop :=
  ∃ θ : JetQuotField F m p →+* Ω,
    (∀ f : F, θ (algebraMap F (JetQuotField F m p) f) = j f) ∧
      ∀ z, D_Ω (θ z) = θ (jetQuotDerivation D_F m p hp_diff z)

private def NextStageRel {k : Type*} {K B Ω : Type u} [CommRing k] [Field K] [Field B] [Field Ω]
    [Algebra k K] [Algebra k B] [Algebra K B] [IsScalarTower k K B] [Algebra k Ω] [Algebra K Ω]
    {D_K : Derivation k K K} {D_B : Derivation k B B} (D_Ω : Derivation k Ω Ω)
    (h_extB : ∀ a : K, D_B (algebraMap K B a) = algebraMap K B (D_K a)) : Prop :=
  ∃ ι : B →ₐ[K] Ω,
    (∀ x : B, D_Ω (ι x) = ι (D_B x)) ∧
      ∀ idx : StepIndex h_extB, JetEmbedSpec
        (isDifferentialIntermediateField_diffAdjoin h_extB (idx.S : Set B)).restrictDerivation
        D_Ω (ι.toRingHom.comp (algebraMap (diffAdjoin K D_B (idx.S : Set B)) B))
        idx.m idx.p idx.hp_diff

private lemma exists_next_stage_aux {k : Type*} {K B : Type u} [CommRing k] [Field K] [CharZero K]
    [Field B] [CharZero B] [Algebra k K] [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    {D_K : Derivation k K K} {D_B : Derivation k B B}
    (h_extB : ∀ a : K, D_B (algebraMap K B a) = algebraMap K B (D_K a)) :
    ∃ st' : DiffExt k K D_K, @NextStageRel k K B st'.carrier _ _ _
      st'.instField _ _ _ _ st'.instAlgk st'.instAlgK D_K D_B st'.deriv h_extB := by
  -- Step 1: Amalgamate `B` with each jet quotient field over its finitely generated base `F_idx`.
  have hpair : ∀ idx : StepIndex h_extB,
      let F_idx := diffAdjoin K D_B (idx.S : Set B)
      let hF := isDifferentialIntermediateField_diffAdjoin h_extB (idx.S : Set B)
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Algebra B L) (_ : IsScalarTower k B L)
        (D_L : Derivation k L L), (∀ b : B, D_L (algebraMap B L b) = algebraMap B L (D_B b)) ∧
        JetEmbedSpec hF.restrictDerivation D_L ((algebraMap B L).comp (algebraMap F_idx B))
          idx.m idx.p idx.hp_diff := fun idx ↦ by
    let F_idx := diffAdjoin K D_B (idx.S : Set B)
    let hF := isDifferentialIntermediateField_diffAdjoin h_extB (idx.S : Set B)
    have _ : CharZero F_idx := charZero_of_injective_ringHom (algebraMap K F_idx).injective
    let _ : idx.p.IsPrime := idx.hp_prime
    have _ : IsScalarTower k F_idx B := IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k K B, IsScalarTower.algebraMap_apply K F_idx B,
        ← IsScalarTower.algebraMap_apply k K F_idx]
    obtain ⟨L, fL, _, akL, _, _, D_L, j_B, ε_alg, _, hj_B, hε⟩ := exists_amalgamate_diffField
      (F := F_idx) (E₁ := B) (E₂ := JetQuotField F_idx idx.m idx.p) (fun _ ↦ rfl)
      (jetQuotDerivation_extends hF.restrictDerivation idx.m idx.p idx.hp_diff)
    let _ := fL
    let _ := akL
    let algBL : Algebra B L := j_B.toRingHom.toAlgebra
    let _ := algBL
    have htower : IsScalarTower k B L := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap k L c = j_B (algebraMap k B c)
      rw [IsScalarTower.algebraMap_apply k F_idx L, ← j_B.commutes,
        ← IsScalarTower.algebraMap_apply k F_idx B]
    exact ⟨L, fL, akL, algBL, htower, D_L, hj_B, ε_alg.toRingHom,
      fun f ↦ (ε_alg.commutes f).trans (j_B.commutes f).symm, hε⟩
  -- Step 2: Amalgamate all resulting extensions over `B` into a single stage extension `Ω`.
  choose L_fam fL akL aBL tL D_fam h_extL h_emb using hpair
  let _ := fL
  let _ := akL
  let _ := aBL
  have _ := tL
  obtain ⟨Ω, fΩ, cΩ, akΩ, aBΩ, tΩ, D_Ω, emb, h_extΩ, hemb⟩ :=
    exists_amalgamate_family L_fam D_fam h_extL
  let _ := fΩ
  let _ := akΩ
  let _ := aBΩ
  have _ := tΩ
  let algKΩ : Algebra K Ω := ((algebraMap B Ω).comp (algebraMap K B)).toAlgebra
  let _ := algKΩ
  have htower_kK : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k Ω c = algebraMap B Ω (algebraMap K B (algebraMap k K c))
    rw [← IsScalarTower.algebraMap_apply k K B, ← IsScalarTower.algebraMap_apply k B Ω]
  have h_extK : ∀ a : K, D_Ω (algebraMap K Ω a) = algebraMap K Ω (D_K a) := fun a ↦ by
    change D_Ω (algebraMap B Ω (algebraMap K B a)) = _
    rw [h_extΩ, h_extB]
    rfl
  refine ⟨⟨Ω, fΩ, cΩ, akΩ, algKΩ, htower_kK, D_Ω, h_extK⟩,
    { algebraMap B Ω with commutes' := fun _ ↦ rfl },
    h_extΩ, fun idx ↦ ?_⟩
  obtain ⟨ε, hε_base, hε_diff⟩ := h_emb idx
  refine ⟨(emb idx).toRingHom.comp ε, fun f ↦ ?_, fun z ↦ ?_⟩
  · simp only [RingHom.comp_apply]
    rw [hε_base f, RingHom.comp_apply]
    exact (emb idx).commutes _
  · simp only [RingHom.comp_apply]
    change D_Ω (emb idx _) = emb idx _
    rw [hemb, hε_diff]

private def natDirectedHom {G : ℕ → Type u} [∀ n, CommRing (G n)]
    (step : ∀ n, G n →+* G (n + 1)) (i j : ℕ) (h : i ≤ j) : G i →+* G j :=
  match j with
  | 0 => Nat.eq_zero_of_le_zero h ▸ RingHom.id (G 0)
  | j + 1 => if hij : i ≤ j then (step j).comp (natDirectedHom step i j hij)
      else (by omega : i = j + 1) ▸ RingHom.id (G (j + 1))

private lemma natDirectedHom_self {G : ℕ → Type u} [∀ n, CommRing (G n)]
    (step : ∀ n, G n →+* G (n + 1)) (i : ℕ) (x : G i) :
    natDirectedHom step i i (le_refl i) x = x := by
  cases i with
  | zero => rfl
  | succ i => simp [natDirectedHom, show ¬ i + 1 ≤ i by omega]

private lemma natDirectedHom_succ {G : ℕ → Type u} [∀ n, CommRing (G n)]
    (step : ∀ n, G n →+* G (n + 1)) {i j : ℕ} (hij : i ≤ j) :
    natDirectedHom step i (j + 1) (Nat.le_succ_of_le hij) =
      (step j).comp (natDirectedHom step i j hij) := by
  simp [natDirectedHom, hij]

private lemma natDirectedHom_comp {G : ℕ → Type u} [∀ n, CommRing (G n)]
    (step : ∀ n, G n →+* G (n + 1)) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (x : G i) :
    natDirectedHom step j l hjl (natDirectedHom step i j hij x) =
      natDirectedHom step i l (hij.trans hjl) x := by
  induction l with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hjl
    obtain rfl := Nat.eq_zero_of_le_zero hij
    rfl
  | succ l ih =>
    by_cases hjl' : j ≤ l
    · simp only [natDirectedHom, hjl', hij.trans hjl', ↓reduceDIte, RingHom.comp_apply, ih hjl']
    · obtain rfl : j = l + 1 := by omega
      rw [natDirectedHom_self]

section DirectLimAndTower

open Ring.DirectLimit

private lemma exists_nat_directLimit_diffField {k : Type*} {K : Type u} [CommRing k] [Field K]
    [CharZero K] [Algebra k K] (D_K : Derivation k K K) (G : ℕ → Type u) [∀ n, Field (G n)]
    [∀ n, Algebra k (G n)] [∀ n, Algebra K (G n)] [∀ n, IsScalarTower k K (G n)]
    (D : ∀ n, Derivation k (G n) (G n)) (stepAlg : ∀ n, G n →ₐ[K] G (n + 1))
    (hstep_deriv : ∀ n (x : G n), D (n + 1) (stepAlg n x) = stepAlg n (D n x))
    (hD0 : ∀ a : K, D 0 (algebraMap K (G 0) a) = algebraMap K (G 0) (D_K a)) :
    ∃ (U : Type u) (_ : Field U) (_ : CharZero U) (_ : Algebra k U) (_ : Algebra K U)
      (_ : IsScalarTower k K U) (D_U : Derivation k U U) (ofAlg : ∀ n, G n →ₐ[K] U),
      (∀ a : K, D_U (algebraMap K U a) = algebraMap K U (D_K a)) ∧
        (∀ n (x : G n), D_U (ofAlg n x) = ofAlg n (D n x)) ∧
        (∀ {i j : ℕ} (hij : i ≤ j) (x : G i),
          ofAlg j (natDirectedHom (fun m ↦ (stepAlg m).toRingHom) i j hij x) = ofAlg i x) ∧
        (∀ z : U, ∃ n x, ofAlg n x = z) := by
  classical
  -- Step 1: Assemble the `ℕ`-indexed directed system of differential `K`-algebras.
  let step : ∀ n, G n →+* G (n + 1) := fun n ↦ (stepAlg n).toRingHom
  let f' : ∀ i j, i ≤ j → G i →+* G j := natDirectedHom step
  let _ : DirectedSystem G (fun i j h ↦ f' i j h) :=
    { map_self := natDirectedHom_self step
      map_map := fun _ _ _ h₁ h₂ x ↦ natDirectedHom_comp step h₁ h₂ x }
  have hf'_deriv : ∀ {i j : ℕ} (hij : i ≤ j) (x : G i),
      D j (f' i j hij x) = f' i j hij (D i x) := fun {i j} hij x ↦ by
    induction j with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; rfl
    | succ j ih =>
      by_cases hij' : i ≤ j
      · simp only [f', natDirectedHom, hij', ↓reduceDIte, RingHom.comp_apply]
        exact (hstep_deriv j _).trans (congrArg (stepAlg j) (ih hij'))
      · obtain rfl : i = j + 1 := by omega
        dsimp only [f']
        rw [natDirectedHom_self, natDirectedHom_self]
  have hf'_K : ∀ n (a : K), f' 0 n (Nat.zero_le n) (algebraMap K (G 0) a) = algebraMap K _ a := by
    intro n a
    induction n with
    | zero => exact natDirectedHom_self step 0 _
    | succ n ih =>
      dsimp only [f']
      rw [natDirectedHom_succ step (Nat.zero_le n), RingHom.comp_apply]
      exact (congrArg (step n) ih).trans ((stepAlg n).commutes a)
  -- Step 2: Construct `Ring.DirectLimit` and equip it with `k`/`K`-algebra and field structure.
  let R_lim : Type u := Ring.DirectLimit G (fun i j h ↦ f' i j h)
  let ofHom : ∀ n, G n →+* R_lim := of G (fun i j h ↦ f' i j h)
  have hof_inj := of_injective f' (fun i j hij ↦ (f' i j hij).injective)
  let algKU : Algebra K R_lim := ((ofHom 0).comp (algebraMap K (G 0))).toAlgebra
  let algkU : Algebra k R_lim := ((ofHom 0).comp (algebraMap k (G 0))).toAlgebra
  let _ := algKU
  let _ := algkU
  have htowerU : IsScalarTower k K R_lim := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change ofHom 0 (algebraMap k (G 0) c) = ofHom 0 (algebraMap K (G 0) (algebraMap k K c))
    rw [IsScalarTower.algebraMap_apply k K (G 0)]
  -- Step 3: Define the colimit derivation `D_U` and verify the `k`-derivation and `K`-algebra laws.
  let duFun : R_lim → R_lim :=
    fun z ↦ ofHom (exists_of z).choose (D _ (exists_of z).choose_spec.choose)
  have hdu_of : ∀ n (x : G n), duFun (ofHom n x) = ofHom n (D n x) := fun n x ↦ by
    let ex := exists_of (ofHom n x)
    let i := ex.choose
    let y := ex.choose_spec.choose
    have hy := ex.choose_spec.choose_spec
    have heq_l : f' i (max i n) (le_max_left i n) y = f' n (max i n) (le_max_right i n) x :=
      hof_inj (max i n) (by rw [of_f, of_f, hy])
    change ofHom i (D i y) = ofHom n (D n x)
    rw [← of_f (f := fun i j h ↦ f' i j h) (le_max_left i n) (D i y), ← hf'_deriv, heq_l,
      hf'_deriv, of_f]
  have hcommon : ∀ z₁ z₂ : R_lim, ∃ (l : ℕ) (y₁ y₂ : G l), ofHom l y₁ = z₁ ∧ ofHom l y₂ = z₂ := by
    intro z₁ z₂
    obtain ⟨i₁, x₁, rfl⟩ := exists_of z₁
    obtain ⟨i₂, x₂, rfl⟩ := exists_of z₂
    exact ⟨max i₁ i₂, f' i₁ _ (le_max_left i₁ i₂) x₁, f' i₂ _ (le_max_right i₁ i₂) x₂,
      of_f _ _, of_f _ _⟩
  let D_U : Derivation k R_lim R_lim :=
    { toFun := duFun
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨l, y₁, y₂, rfl, rfl⟩ := hcommon z₁ z₂
        rw [← map_add, hdu_of, hdu_of, hdu_of, map_add, map_add]
      map_smul' := fun c z ↦ by
        obtain ⟨n, x, rfl⟩ := exists_of z
        change duFun (ofHom 0 (algebraMap k (G 0) c) * ofHom n x) =
          ofHom 0 (algebraMap k (G 0) c) * duFun (ofHom n x)
        have hc : ofHom 0 (algebraMap k (G 0) c) = ofHom n (algebraMap k (G n) c) := by
          rw [IsScalarTower.algebraMap_apply k K (G 0),
            ← of_f (f := fun i j h ↦ f' i j h) (Nat.zero_le n), hf'_K,
            ← IsScalarTower.algebraMap_apply k K (G n)]
        rw [hc, ← map_mul, hdu_of, hdu_of, ← Algebra.smul_def, (D n).map_smul, Algebra.smul_def,
          map_mul]
      map_one_eq_zero' := by
        change duFun 1 = 0
        rw [← (ofHom 0).map_one, hdu_of, (D 0).map_one_eq_zero, map_zero]
      leibniz' := fun z₁ z₂ ↦ by
        obtain ⟨l, y₁, y₂, rfl, rfl⟩ := hcommon z₁ z₂
        change duFun (ofHom l y₁ * ofHom l y₂) =
          ofHom l y₁ * duFun (ofHom l y₂) + ofHom l y₂ * duFun (ofHom l y₁)
        rw [← map_mul, hdu_of, hdu_of, hdu_of, (D l).leibniz, smul_eq_mul, smul_eq_mul, map_add,
          map_mul, map_mul] }
  let ofAlg : ∀ n, G n →ₐ[K] R_lim := fun n ↦
    { ofHom n with
      commutes' := fun a ↦ by
        change ofHom n (algebraMap K (G n) a) = ofHom 0 (algebraMap K (G 0) a)
        rw [← hf'_K n a]
        exact of_f (Nat.zero_le n) _ }
  have hIsField : IsField R_lim :=
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun hp ↦ Field.DirectLimit.exists_inv G _ hp }
  exact ⟨R_lim, hIsField.toField, charZero_of_injective_ringHom (algebraMap K R_lim).injective,
    algkU, algKU, htowerU, D_U, ofAlg, fun a ↦ by
      change duFun (ofHom 0 (algebraMap K (G 0) a)) = ofHom 0 (algebraMap K (G 0) (D_K a))
      rw [hdu_of, hD0], hdu_of, fun hij x ↦ of_f hij x, exists_of⟩

section StageTower

variable {k : Type*} {K : Type u} [CommRing k] [Field K] [CharZero K] [Algebra k K]
  (D_K : Derivation k K K)

private def towerStageSeq : ℕ → DiffExt k K D_K
  | 0 => ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, D_K,
      fun _ ↦ rfl⟩
  | n + 1 =>
    let st := towerStageSeq n
    (@exists_next_stage_aux k K st.carrier _ _ _ st.instField st.instCharZero _ st.instAlgk
      st.instAlgK st.instTower D_K st.deriv st.h_ext).choose

private lemma exists_isUniversalDiffExtension_aux :
    ∃ (U : Type u) (_ : Field U) (_ : CharZero U) (_ : Algebra k U) (_ : Algebra K U)
      (_ : IsScalarTower k K U) (D_U : Derivation k U U), IsUniversalDiffExtension D_K D_U := by
  classical
  -- Step 1: Build the countable tower of stage extensions and take its colimit `(U, D_U)`.
  let G (n : ℕ) : Type u := (towerStageSeq D_K n).carrier
  let _ (n : ℕ) : Field (G n) := (towerStageSeq D_K n).instField
  let _ (n : ℕ) : CharZero (G n) := (towerStageSeq D_K n).instCharZero
  let _ (n : ℕ) : Algebra k (G n) := (towerStageSeq D_K n).instAlgk
  let _ (n : ℕ) : Algebra K (G n) := (towerStageSeq D_K n).instAlgK
  let _ (n : ℕ) : IsScalarTower k K (G n) := (towerStageSeq D_K n).instTower
  let stageDeriv (n : ℕ) := (towerStageSeq D_K n).deriv
  have stageExt (n : ℕ) := (towerStageSeq D_K n).h_ext
  have hnext (n : ℕ) : NextStageRel (B := G n) (Ω := G (n + 1)) (stageDeriv (n + 1))
      (stageExt n) :=
    let st := towerStageSeq D_K n
    (@exists_next_stage_aux k K st.carrier _ _ _ st.instField st.instCharZero _ st.instAlgk
      st.instAlgK st.instTower D_K st.deriv st.h_ext).choose_spec
  choose stepAlg hstep_deriv hstep_emb using hnext
  obtain ⟨U, fU, cU, akU, aKU, towU, D_U, ofAlg, h_extU, hdu_of, hof_le, hex_of⟩ :=
    exists_nat_directLimit_diffField D_K G stageDeriv stepAlg hstep_deriv (fun _ ↦ rfl)
  let _ := fU
  let _ := akU
  let _ := aKU
  have _ := towU
  refine ⟨U, fU, cU, akU, aKU, towU, D_U, h_extU, fun F hF hF_fg F₁ _ _ _ _ D₁ h_ext₁ hF₁_fg ↦ ?_⟩
  -- Step 2: Pull back a finite generator set `S_F` of `F ⊆ U` to a single finite stage `G n`.
  obtain ⟨S_F, hS_F⟩ := hF_fg
  let S : Finset U := S_F.image Subtype.val
  have hF_eq : F = diffAdjoin K D_U (S : Set U) := by
    have hmap := diffAdjoin_map F.val (D₁ := hF.restrictDerivation) (D₂ := D_U) (fun _ ↦ rfl) S_F
    rw [hS_F, IntermediateField.coe_val, ← Finset.coe_image] at hmap
    exact (le_antisymm (fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property)
      fun u hu ↦ ⟨⟨u, hu⟩, trivial, rfl⟩).symm.trans hmap
  let n : ℕ := S.sup fun u ↦ (hex_of u).choose
  let liftElem : ∀ u ∈ S, G n := fun u hu ↦
    natDirectedHom (fun m ↦ (stepAlg m).toRingHom) _ n (Finset.le_sup hu)
      (hex_of u).choose_spec.choose
  have hlift : ∀ (u : U) (hu : u ∈ S), ofAlg n (liftElem u hu) = u := fun u hu ↦
    (hof_le (Finset.le_sup hu) _).trans (hex_of u).choose_spec.choose_spec
  let S_n : Finset (G n) := S.attach.image fun u ↦ liftElem u.val u.property
  let F_n := diffAdjoin K (stageDeriv n) (S_n : Set _)
  let hF_n := isDifferentialIntermediateField_diffAdjoin (stageExt n) (S_n : Set _)
  have hFn_map : F_n.map (ofAlg n) = F := by
    have himg := image_attach_image_eq S liftElem (ofAlg n) hlift
    rw [diffAdjoin_map (ofAlg n) (fun w ↦ (hdu_of n w).symm), himg, hF_eq]
  -- Step 3: Present `F₁` as a jet quotient over `F_n` and embed via stage `n + 1` into `U`.
  let α : F_n ≃ₐ[K] F := (F_n.equivMap (ofAlg n)).trans (IntermediateField.equivOfEq hFn_map)
  have hα_val : ∀ x : F_n, (α x : U) = ofAlg n x.val := fun _ ↦ rfl
  let _ : Algebra F_n F₁ := ((algebraMap F F₁).comp α.toAlgHom.toRingHom).toAlgebra
  have _ : IsScalarTower k F_n F₁ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k F₁ c = algebraMap F F₁ (α (algebraMap k F_n c))
    rw [IsScalarTower.algebraMap_apply k K F_n, α.commutes,
      ← IsScalarTower.algebraMap_apply k K F, ← IsScalarTower.algebraMap_apply k F F₁]
  have h_extFn :
      ∀ x : F_n, D₁ (algebraMap F_n F₁ x) = algebraMap F_n F₁ (hF_n.restrictDerivation x) :=
    fun x ↦ by
      change D₁ (algebraMap F F₁ (α x)) = algebraMap F F₁ (α (hF_n.restrictDerivation x))
      rw [h_ext₁]
      exact congrArg (algebraMap F F₁) (Subtype.ext (hdu_of n x.val))
  have hFn_fg : IsDiffFinitelyGenerated F_n D₁ := by
    obtain ⟨S₁, hS₁⟩ := hF₁_fg
    refine ⟨S₁, eq_top_iff.mpr fun z _ ↦ ?_⟩
    let L_F : IntermediateField F F₁ :=
      { (diffAdjoin F_n D₁ (S₁ : Set F₁)).toSubfield with
        algebraMap_mem' := fun y ↦
          (show algebraMap F F₁ y = algebraMap F_n F₁ (α.symm y) from
            congrArg (algebraMap F F₁) (α.apply_symm_apply y).symm) ▸
            (diffAdjoin F_n D₁ (S₁ : Set F₁)).algebraMap_mem (α.symm y) }
    have hle : diffAdjoin F D₁ (S₁ : Set F₁) ≤ L_F :=
      IntermediateField.adjoin_le_iff.mpr fun _ ⟨_, hs₁, r, hr⟩ ↦
        hr ▸ iterate_mem_diffAdjoin F_n D₁ hs₁ r
    exact hle (hS₁ ▸ IntermediateField.mem_top : z ∈ _)
  obtain ⟨m, p, hp_prime, hp_diff, e, he_diff⟩ := exists_jetQuotField_equiv h_extFn hFn_fg
  obtain ⟨θ, hθ_base, hθ_diff⟩ := hstep_emb n ⟨S_n, m, p, hp_prime, hp_diff⟩
  let _ : SMul F_n (JetQuotField F_n m p) := Algebra.toSMul
  let φ_ring : F₁ →+* U := (ofAlg (n + 1)).toRingHom.comp (θ.comp e.symm.toAlgHom.toRingHom)
  have hstep_of (x : G n) : ofAlg (n + 1) (stepAlg n x) = ofAlg n x := by
    have hstep_eq : stepAlg n x =
        natDirectedHom (fun m ↦ (stepAlg m).toRingHom) n (n + 1) (Nat.le_succ n) x := by
      rw [natDirectedHom_succ _ (le_refl n), RingHom.comp_apply, natDirectedHom_self]
      rfl
    exact hstep_eq ▸ hof_le (Nat.le_succ n) x
  let φ : F₁ →ₐ[F] U :=
    { φ_ring with
      commutes' := fun y ↦ by
        let x : F_n := α.symm y
        have hy : y = α x := (α.apply_symm_apply y).symm
        have he_x : e.symm (algebraMap F F₁ y) = algebraMap F_n _ x :=
          (congrArg (fun t : F ↦ e.symm (algebraMap F F₁ t)) hy).trans (e.symm.commutes x)
        change ofAlg (n + 1) (θ (e.symm (algebraMap F F₁ y))) = (y : U)
        rw [he_x, hθ_base x, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hstep_of, hy, hα_val]
        rfl }
  refine ⟨φ, fun z ↦ ?_⟩
  have hsymm : jetQuotDerivation hF_n.restrictDerivation m p hp_diff (e.symm z) = e.symm (D₁ z) :=
    e.injective (by rw [e.apply_symm_apply, he_diff, e.apply_symm_apply])
  change D_U (ofAlg (n + 1) (θ (e.symm z))) = ofAlg (n + 1) (θ (e.symm (D₁ z)))
  rw [hdu_of, hθ_diff, hsymm]

end StageTower

end DirectLimAndTower

/-- **Kolchin's existence theorem for universal differential field extensions** (Kolchin 1973,
Chapter III, §7, p. 133). -/
theorem exists_isUniversalDiffExtension {k : Type*} (K : Type u) [CommRing k] [Field K] [CharZero K]
    [Algebra k K] (D_K : Derivation k K K) :
    ∃ (U : Type u) (_ : Field U) (_ : CharZero U) (_ : Algebra k U) (_ : Algebra K U)
      (_ : IsScalarTower k K U) (D_U : Derivation k U U), IsUniversalDiffExtension D_K D_U :=
  exists_isUniversalDiffExtension_aux D_K

/-! ### Generic rational ODE solutions, algebraic closedness, and concrete witnesses -/

section RatFuncODESystem

open MvPolynomial PaperLib.MvPolynomial

variable {k F ι : Type*} [CommRing k] [Field F] [Algebra k F] (D_F : Derivation k F F)
  (f : ι → FractionRing (MvPolynomial ι F))

/-- Canonical `k`-derivation on `FractionRing (MvPolynomial ι F)` sending `X i` to `f i`. -/
@[expose] def mvRatFuncODESystemDeriv :
    Derivation k (FractionRing (MvPolynomial ι F)) (FractionRing (MvPolynomial ι F)) :=
  (((Algebra.linearMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))).compDer
    (coeffDerivation ι D_F)) +
    (mkDerivation F f).restrictScalars k).extendOfIsLocalization
      (nonZeroDivisors (MvPolynomial ι F))

/-- Definitional unfolding of `Derivation.mvRatFuncODESystemDeriv`. -/
theorem mvRatFuncODESystemDeriv_def :
    mvRatFuncODESystemDeriv D_F f =
      (((Algebra.linearMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F))).compDer
        (coeffDerivation ι D_F)) +
        (mkDerivation F f).restrictScalars k).extendOfIsLocalization (nonZeroDivisors _) :=
  rfl

/-- `mvRatFuncODESystemDeriv D_F f` extends `D_F` along `algebraMap F (FractionRing ...)`. -/
@[simp, grind =] theorem mvRatFuncODESystemDeriv_algebraMap (c : F) :
    mvRatFuncODESystemDeriv D_F f (algebraMap F (FractionRing (MvPolynomial ι F)) c) =
      algebraMap F _ (D_F c) := by
  have hmap : ∀ a : F, algebraMap F (FractionRing (MvPolynomial ι F)) a =
      algebraMap (MvPolynomial ι F) _ (C a) := fun a ↦ by
    rw [IsScalarTower.algebraMap_apply F (MvPolynomial ι F) _, algebraMap_eq]
  rw [hmap c, hmap (D_F c), mvRatFuncODESystemDeriv_def, extendOfIsLocalization_algebraMap]
  simp [derivation_C]

/-- `mvRatFuncODESystemDeriv D_F f` sends `algebraMap _ _ (X i)` to `f i`. -/
@[simp, grind =] theorem mvRatFuncODESystemDeriv_X (i : ι) :
    mvRatFuncODESystemDeriv D_F f (algebraMap (MvPolynomial ι F) _ (X i)) = f i := by
  rw [mvRatFuncODESystemDeriv_def, extendOfIsLocalization_algebraMap]
  simp

/-- `mvRatFuncODESystemDeriv D_F f` sends `PaperLib.MvPolynomial.fractionRingX F ι i` to `f i`. -/
@[grind =] theorem mvRatFuncODESystemDeriv_fractionRingX (i : ι) :
    mvRatFuncODESystemDeriv D_F f (fractionRingX F ι i) = f i :=
  mvRatFuncODESystemDeriv_X D_F f i

/-- Over finite `ι`, `FractionRing (MvPolynomial ι F)` is differentially finitely generated. -/
theorem isDiffFinitelyGenerated_mvRatFuncODESystemDeriv [Finite ι] :
    IsDiffFinitelyGenerated F (mvRatFuncODESystemDeriv D_F f) := by
  classical
  cases nonempty_fintype ι
  exact .of_adjoin_eq_top (mvRatFuncODESystemDeriv D_F f)
    (S := Finset.univ.image (fractionRingX F ι)) (by simp [Finset.coe_image])

end RatFuncODESystem

open MvPolynomial PaperLib.MvPolynomial in
/-- Generic solution existence for multivariate rational ODE systems in universal `U`. -/
theorem IsUniversalDiffExtension.exists_algIndep_mvRatFuncODESystem_solution {k : Type*}
    {K U : Type u} [CommRing k] [Field K] [Field U] [Algebra k K] [Algebra k U] [Algebra K U]
    [IsScalarTower k K U] {D_K : Derivation k K K} {D_U : Derivation k U U}
    (hU : IsUniversalDiffExtension D_K D_U) {M : IntermediateField K U}
    (hM : M.IsDifferentialIntermediateField D_U)
    (hM_fg : IsDiffFinitelyGenerated K hM.restrictDerivation)
    {n : ℕ} (f : Fin n → FractionRing (MvPolynomial (Fin n) M)) :
    ∃ (y : Fin n → U) (hy : AlgebraicIndependent M y),
      ∀ i : Fin n, D_U (y i) = fractionRingLiftOfAlgIndep hy (f i) := by
  let D_M := hM.restrictDerivation
  obtain ⟨φ, hφ⟩ := hU.2 M hM hM_fg (FractionRing (MvPolynomial (Fin n) M))
    (mvRatFuncODESystemDeriv D_M f) (mvRatFuncODESystemDeriv_algebraMap D_M f)
    (isDiffFinitelyGenerated_mvRatFuncODESystemDeriv D_M f)
  let y : Fin n → U := fun i ↦ φ (fractionRingX M (Fin n) i)
  have hy : AlgebraicIndependent M y := by
    have hcomp : aeval y = φ.comp (aeval (fractionRingX M (Fin n))) :=
      algHom_ext fun i ↦ by simp [y]
    rw [algebraicIndependent_iff_injective_aeval, hcomp]
    exact φ.injective.comp
      (algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_fractionRingX M (Fin n)))
  have hφ_eq : φ = fractionRingLiftOfAlgIndep hy :=
    (eq_fractionRingLiftOfAlgIndep_iff hy φ).mpr fun _ ↦ rfl
  refine ⟨y, hy, fun i ↦ ?_⟩
  change D_U (φ (fractionRingX M (Fin n) i)) = _
  rw [hφ, mvRatFuncODESystemDeriv_fractionRingX, hφ_eq]

open Polynomial in
/-- Every universal differential field extension in characteristic zero is algebraically closed. -/
theorem IsUniversalDiffExtension.isAlgClosed {k : Type*} {K U : Type u} [CommRing k] [Field K]
    [CharZero K] [Field U] [Algebra k K] [Algebra k U] [Algebra K U] [IsScalarTower k K U]
    {D_K : Derivation k K K} {D_U : Derivation k U U} (hU : IsUniversalDiffExtension D_K D_U) :
    IsAlgClosed U := by
  classical
  -- Step 1: Descend an irreducible `p ∈ U[X]` to `F[X]` over a f.g. differential subfield `F`.
  refine IsAlgClosed.of_exists_root U fun p _ hp_irr ↦ ?_
  let S : Finset U := p.support.image p.coeff
  let F := diffAdjoin K D_U (S : Set U)
  let hF : F.IsDifferentialIntermediateField D_U :=
    isDifferentialIntermediateField_diffAdjoin hU.1 (S : Set U)
  let D_F := hF.restrictDerivation
  have hcoeff_mem : ∀ r : ℕ, p.coeff r ∈ F := fun r ↦
    if hr : r ∈ p.support then subset_diffAdjoin K D_U (S : Set U) (Finset.mem_image_of_mem _ hr)
    else notMem_support_iff.mp hr ▸ F.zero_mem
  let Q : F[X] := ∑ r ∈ p.support, monomial r ⟨p.coeff r, hcoeff_mem r⟩
  have hQ_map : Q.map (algebraMap F U) = p := by
    rw [← coe_mapRingHom, map_sum]
    simp [map_monomial, ← as_sum_support]
  have hQ_irr : Irreducible Q :=
    ⟨fun hu ↦ hp_irr.not_isUnit (hQ_map ▸ (isUnit_map (algebraMap F U)).mpr hu),
      fun a b hab ↦ (hp_irr.isUnit_or_isUnit (by rw [← hQ_map, hab, Polynomial.map_mul])).imp
        (isUnit_map (algebraMap F U)).mp (isUnit_map (algebraMap F U)).mp⟩
  -- Step 2: Construct a differential derivation on `F[X] ⧸ (Q)` using separability of `Q`.
  have _ : CharZero F := charZero_of_injective_ringHom (algebraMap K F).injective
  obtain ⟨u, v, huv⟩ := hQ_irr.separable
  let D_poly : Derivation k F[X] F[X] :=
    D_F.polyMapCoeffs +
      (-D_F.polyMapCoeffs Q * v) • (derivative' : Derivation F F[X] F[X]).restrictScalars k
  let I : Ideal F[X] := Ideal.span {Q}
  have _ := PrincipalIdealRing.isMaximal_of_irreducible hQ_irr
  have hI_diff : I.IsDifferential D_poly := by
    refine Ideal.isDifferential_span_singleton_of_mem
      (Ideal.mem_span_singleton.mpr ⟨u * D_F.polyMapCoeffs Q, ?_⟩)
    simp only [D_poly, add_apply, smul_apply, restrictScalars_apply, derivative'_apply, smul_eq_mul]
    linear_combination -D_F.polyMapCoeffs Q * huv
  -- Step 3: Embed `F[X] ⧸ (Q)` differentially into `U` over `F` to obtain a root of `p`.
  let L : Type u := F[X] ⧸ I
  let _ : Field L := Ideal.Quotient.field I
  let π : F[X] →ₐ[F] L := Ideal.Quotient.mkₐ F I
  let α : L := π X
  have hπ_eq_aeval : π = aeval α := algHom_ext (by simp [α])
  let D_L : Derivation k L L := D_poly.quotient I hI_diff
  have h_extL : ∀ x : F, D_L (algebraMap F L x) = algebraMap F L (D_F x) := fun x ↦ by
    have hmap : ∀ c : F, algebraMap F L c = π (C c) := fun c ↦ by rw [← algebraMap_eq]; rfl
    rw [hmap x, hmap (D_F x)]
    exact (D_poly.quotient_mk I hI_diff (C x)).trans <|
      congrArg (Ideal.Quotient.mk I) (by simp [D_poly])
  have hL_fg : IsDiffFinitelyGenerated F D_L :=
    .of_adjoin_eq_top D_L (S := {α}) <| eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨R, rfl⟩ := Ideal.Quotient.mk_surjective z
      change π R ∈ IntermediateField.adjoin F (({α} : Finset L) : Set L)
      rw [DFunLike.congr_fun hπ_eq_aeval R, Finset.coe_singleton]
      exact (IntermediateField.mem_adjoin_simple_iff F _).mpr ⟨R, 1, by simp⟩
  obtain ⟨φ, _⟩ := hU.2 F hF (isDiffFinitelyGenerated_diffAdjoin hU.1 S) L D_L h_extL hL_fg
  refine ⟨φ α, ?_⟩
  have hπQ : π Q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self Q)
  rw [← hQ_map, eval_map, ← aeval_def, aeval_algHom_apply, ← DFunLike.congr_fun hπ_eq_aeval Q,
    hπQ, map_zero]

/-- Concrete positive witness over `(ℚ, 0)` with transcendental constant and `y' = y` solution. -/
theorem exists_isUniversalDiffExtension_rat_witness :
    ∃ (U : Type) (_ : Field U) (_ : Algebra ℚ U) (D_U : Derivation ℚ U U),
      IsUniversalDiffExtension (0 : Derivation ℚ ℚ ℚ) D_U ∧ CharZero U ∧ IsAlgClosed U ∧
        (∃ c : U, Transcendental ℚ c ∧ D_U c = 0) ∧
        (∃ y : U, Transcendental ℚ y ∧ y ≠ 0 ∧ D_U y = y) := by
  obtain ⟨U, fU, cU, alg1, alg2, towU, D_U, hU⟩ :=
    exists_isUniversalDiffExtension ℚ (0 : Derivation ℚ ℚ ℚ)
  let _ := fU
  have halg (a : Algebra ℚ U) : a = DivisionRing.toRatAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun (RingHom.ext_rat _ _))
  rcases halg alg1, halg alg2 with ⟨rfl, rfl⟩
  rw [Subsingleton.elim towU inferInstance] at hU
  let M : IntermediateField ℚ U := diffAdjoin ℚ D_U ((∅ : Finset U) : Set U)
  let hM := isDifferentialIntermediateField_diffAdjoin hU.1 ((∅ : Finset U) : Set U)
  have hM_fg := isDiffFinitelyGenerated_diffAdjoin hU.1 (∅ : Finset U)
  obtain ⟨c, hc_ind, hc_ode⟩ :=
    hU.exists_algIndep_mvRatFuncODESystem_solution hM hM_fg (n := 1) (fun _ ↦ 0)
  obtain ⟨y, hy_ind, hy_ode⟩ :=
    hU.exists_algIndep_mvRatFuncODESystem_solution hM hM_fg
      (n := 1) (fun i ↦ PaperLib.MvPolynomial.fractionRingX M (Fin 1) i)
  exact ⟨U, fU, DivisionRing.toRatAlgebra, D_U, hU, cU, hU.isAlgClosed,
    ⟨c 0, fun h ↦ hc_ind.transcendental 0 (h.tower_top M), by simpa using hc_ode 0⟩,
    ⟨y 0, fun h ↦ hy_ind.transcendental 0 (h.tower_top M),
      fun h0 ↦ hy_ind.transcendental 0 ((h0 ▸ isAlgebraic_zero (R := ℚ)).tower_top M),
      (hy_ode 0).trans (PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX hy_ind 0)⟩⟩

/-- Concrete negative witness: `(ℚ, 0)` is not a universal differential extension of itself. -/
theorem not_isUniversalDiffExtension_rat_zero :
    ¬ IsUniversalDiffExtension (0 : Derivation ℚ ℚ ℚ) (0 : Derivation ℚ ℚ ℚ) := by
  intro hU
  let S₀ : Finset ℚ := ∅
  let M := diffAdjoin ℚ (0 : Derivation ℚ ℚ ℚ) (S₀ : Set ℚ)
  obtain ⟨c, hc_ind, _⟩ := hU.exists_algIndep_mvRatFuncODESystem_solution
    (isDifferentialIntermediateField_diffAdjoin hU.1 (S₀ : Set ℚ))
    (isDiffFinitelyGenerated_diffAdjoin hU.1 S₀) (n := 1) (fun _ ↦ 0)
  exact hc_ind.transcendental 0 (isAlgebraic_algebraMap (⟨c 0, M.algebraMap_mem _⟩ : M))

end Derivation
