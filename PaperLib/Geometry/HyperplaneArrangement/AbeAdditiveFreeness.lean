/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AdditiveFreeness

import PaperLib.Geometry.HyperplaneArrangement.CombinatorialAddition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Abe's Combinatorial Invariance of Additive Freeness

This module establishes the essentialization and rank-`≤ 3` combinatorial invariance of additive
freeness, proves sharpness counterexamples refuting weaker lattice or filtration hypotheses, and
proves **Abe's Theorem on Combinatorial Invariance of Additive Freeness** (T. Abe,
*Addition-deletion theorem for free hyperplane arrangements and combinatorics*, *Math. Ann.*
**373** (2019), no. 1–2, 581–595, Theorem 1.4; T. Abe, *Addition-deletion theorems for
multiarrangements and hyperplane arrangements*, *J. Algebra* **610** (2022), 1–17) together with
its lattice-transport corollaries.

## Main declarations

- **Rank-`≤ 3` & essentialization results**:
  - `HyperplaneArrangement.isFreeCentral_prodCentral_empty_iff`
  - `HyperplaneArrangement.isAdditivelyFree_prodCentral_empty_iff`
  - `HyperplaneArrangement.isAdditivelyFree_essentialize_iff`
  - `HyperplaneArrangement.isInductivelyFree_iff_isAdditivelyFree_of_rank_le_three`
  - `HyperplaneArrangement.isAdditivelyFree_iff_of_flatOrderIso_of_rank_le_three`
- **Hypothesis-sharpness counterexamples**:
  - `HyperplaneArrangement.exists_card_eq_and_rank_eq_and_isAdditivelyFree_not_isAdditivelyFree`
  - `HyperplaneArrangement.exists_flatEquiv_and_isAdditivelyFree_not_isAdditivelyFree`
  - `HyperplaneArrangement.exists_filtration_free_proper_not_isAdditivelyFree`
- **Abe's theorem & lattice-transport corollaries**:
  - `HyperplaneArrangement.abe_isAdditivelyFree_of_flatOrderIso`
  - `HyperplaneArrangement.IsAdditivelyFree.of_flatOrderIso`
  - `HyperplaneArrangement.isAdditivelyFree_iff_of_flatOrderIso`
  - `HyperplaneArrangement.isFreeCentral_of_flatOrderIso_of_isAdditivelyFree`
  - `HyperplaneArrangement.IsFreeFiltration.mapSubarrangement`

## Source correspondence

- Abe, T. (2019), *Addition-deletion theorem for free hyperplane arrangements and combinatorics*,
  *Math. Ann.* 373(1–2), 581–595, Theorem 1.4.
- Abe, T. (2022), *Addition-deletion theorems for multiarrangements and hyperplane arrangements*,
  *J. Algebra* 610, 1–17.

## References

* Torsten Hoge, Gerhard Roehrle, *MAT-Freeness is not combinatorial*, arXiv:2512.04613 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped LinearAlgebra.Projectivization Finset
open Module (Dual finrank)
open PaperLib.Projectivization (hyperplane hyperplane_injective hyperplane_mk
  mem_hyperplane_iff_rep)

/-! ### 1. Essentialization and Rank-`≤ 3` Invariance (Standard Lean Axioms) -/

section EssentializeAndLowRank

/-- Taking a direct product with an empty arrangement preserves and reflects central freeness. -/
theorem isFreeCentral_prodCentral_empty_iff {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    (A₁ : Finset (ℙ K (Dual K V₁))) :
    IsFreeCentral (prodCentral A₁ (∅ : Finset (ℙ K (Dual K V₂)))) ↔ IsFreeCentral A₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.prodCentral isFreeCentral_empty⟩
  let E₂ : Finset (ℙ K (Dual K V₂)) := ∅
  let B : Finset (ℙ K (Dual K (V₁ × V₂))) := prodCentral A₁ E₂
  have hcent : center B = (center A₁).prod ⊤ := by
    rw [show B = prodCentral A₁ E₂ from rfl, center_prodCentral, center_empty]
  let f : V₁ × V₂ →ₗ[K] (V₁ ⧸ center A₁) := (center A₁).mkQ.comp (LinearMap.fst K V₁ V₂)
  have hker : LinearMap.ker f = center B := by
    rw [hcent]
    ext ⟨v₁, v₂⟩
    simp [f, Submodule.mem_prod, Submodule.Quotient.mk_eq_zero]
  have hf_surj : Function.Surjective f :=
    (Submodule.mkQ_surjective (center A₁)).comp LinearMap.fst_surjective
  let e : ((V₁ × V₂) ⧸ center B) ≃ₗ[K] (V₁ ⧸ center A₁) :=
    (Submodule.quotEquivOfEq (center B) (LinearMap.ker f) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective f hf_surj)
  have he_mkQ : ∀ v₁ : V₁, ∀ v₂ : V₂, e ((center B).mkQ (v₁, v₂)) = (center A₁).mkQ v₁ :=
    fun v₁ v₂ ↦ by
      change (LinearMap.quotKerEquivOfSurjective f hf_surj)
        ((Submodule.quotEquivOfEq (center B) (LinearMap.ker f) hker.symm)
          (Submodule.Quotient.mk (v₁, v₂))) = (center A₁).mkQ v₁
      rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
      rfl
  have hpt : ∀ {H₁ : ℙ K (Dual K V₁)} (hH₁ : H₁ ∈ A₁)
      (hB : inlDual (V₂ := V₂) H₁ ∈ B),
      mapDual e (essentializePoint B hB) = essentializePoint A₁ hH₁ := fun hH₁ hB ↦ by
    apply hyperplane_injective
    rw [hyperplane_mapDual, hyperplane_essentializePoint, hyperplane_essentializePoint,
      hyperplane_inlDual]
    ext q
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, ⟨⟨v₁, v₂⟩, hv, rfl⟩, rfl⟩
      exact ⟨v₁, (Submodule.mem_prod.mp hv).1, (he_mkQ v₁ v₂).symm⟩
    · rintro ⟨v₁, hv₁, rfl⟩
      exact ⟨(center B).mkQ (v₁, (0 : V₂)),
        ⟨(v₁, (0 : V₂)), Submodule.mem_prod.mpr ⟨hv₁, trivial⟩, rfl⟩, he_mkQ v₁ 0⟩
  have hmap : mapCentral e (essentialize B) = essentialize A₁ := by
    ext H'
    rw [mem_mapCentral_iff_exists, mem_essentialize_iff]
    constructor
    · rintro ⟨J, hJB, rfl⟩
      obtain ⟨L, hLB, rfl⟩ := mem_essentialize_iff.mp hJB
      obtain ⟨H₁, hH₁, rfl⟩ | ⟨H₂, hH₂, _⟩ := mem_prodCentral_iff.mp hLB
      · exact ⟨H₁, hH₁, (hpt hH₁ hLB).symm⟩
      · simp [E₂] at hH₂
    · rintro ⟨H₁, hH₁, rfl⟩
      have hLB : inlDual (V₂ := V₂) H₁ ∈ B :=
        mem_prodCentral_iff.mpr (Or.inl ⟨H₁, hH₁, rfl⟩)
      exact ⟨essentializePoint B hLB, mem_essentialize_iff.mpr ⟨_, hLB, rfl⟩, hpt hH₁ hLB⟩
  rw [← isFreeCentral_essentialize_iff A₁, ← hmap, isFreeCentral_mapCentral_iff,
    isFreeCentral_essentialize_iff]
  exact h

/-- Taking a direct product with an empty arrangement preserves and reflects additive freeness. -/
theorem isAdditivelyFree_prodCentral_empty_iff {K V₁ V₂ : Type*} [Field K]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    (A₁ : Finset (ℙ K (Dual K V₁))) :
    IsAdditivelyFree (prodCentral A₁ (∅ : Finset (ℙ K (Dual K V₂)))) ↔ IsAdditivelyFree A₁ := by
  classical
  let E₂ : Finset (ℙ K (Dual K V₂)) := ∅
  have hcard : (prodCentral A₁ E₂).card = A₁.card := by simp [E₂]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨F, hF⟩ := (isAdditivelyFree_iff _).mp h
    let G : Fin (A₁.card + 1) → Finset (ℙ K (Dual K V₁)) := fun i ↦
      A₁.filter fun H₁ ↦
        inlDual (V₂ := V₂) H₁ ∈ F (i.cast (congrArg (· + 1) hcard.symm))
    have hprod : ∀ i : Fin (A₁.card + 1),
        prodCentral (G i) E₂ = F (i.cast (congrArg (· + 1) hcard.symm)) := fun i ↦ by
      ext H
      simp only [G, E₂, mem_prodCentral_iff, Finset.mem_filter, Finset.notMem_empty,
        false_and, exists_false, or_false]
      constructor
      · rintro ⟨H₁, ⟨_, hmem⟩, rfl⟩
        exact hmem
      · intro hH
        obtain ⟨H₁, hH₁, rfl⟩ | ⟨H₂, hH₂, _⟩ := mem_prodCentral_iff.mp (hF.subset _ hH)
        · exact ⟨H₁, ⟨hH₁, hH⟩, rfl⟩
        · simp at hH₂
    rw [isAdditivelyFree_iff]
    refine ⟨G, (isFreeFiltration_iff A₁ G).mpr ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩⟩
    · ext H₁
      simp [G, hF.empty]
    · ext H₁
      simp only [G, Finset.mem_filter, Fin.cast_last, hF.last, mem_prodCentral_iff,
        Finset.notMem_empty, false_and, exists_false, or_false, and_iff_left_iff_imp]
      exact fun hH₁ ↦ ⟨H₁, hH₁, rfl⟩
    · intro H₁ hH₁
      simp only [G, Finset.mem_filter] at hH₁ ⊢
      exact ⟨hH₁.1, hF.monotone (Fin.le_def.mpr (Nat.le_succ i.val)) hH₁.2⟩
    · have hc := congrArg Finset.card (hprod i)
      rw [card_prodCentral, Finset.card_empty, add_zero, hF.card_eq] at hc
      exact hc
    · rw [← isFreeCentral_prodCentral_empty_iff (V₂ := V₂) (G i)]
      change IsFreeCentral (prodCentral (G i) E₂)
      rw [hprod i]
      exact hF.isFreeCentral_step _
  · obtain ⟨F, hF⟩ := (isAdditivelyFree_iff _).mp h
    let G : Fin ((prodCentral A₁ E₂).card + 1) → Finset (ℙ K (Dual K (V₁ × V₂))) :=
      fun i ↦ prodCentral (F (i.cast (congrArg (· + 1) hcard))) E₂
    rw [isAdditivelyFree_iff]
    refine ⟨G, (isFreeFiltration_iff (prodCentral A₁ E₂) G).mpr
      ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩⟩
    · ext H
      simp [G, E₂, hF.empty, mem_prodCentral_iff]
    · simp [G, E₂, Fin.cast_last, hF.last]
    · intro H hH
      simp only [G, E₂, mem_prodCentral_iff, Finset.notMem_empty, false_and, exists_false,
        or_false] at hH ⊢
      obtain ⟨H₁, hH₁, rfl⟩ := hH
      exact ⟨H₁, hF.monotone (Fin.le_def.mpr (Nat.le_succ i.val)) hH₁, rfl⟩
    · simp [G, E₂, hF.card_eq]
    · exact (hF.isFreeCentral_step _).prodCentral isFreeCentral_empty

/-- Over an arbitrary field `K` and finite-dimensional space `V`, a central arrangement `A` is
additively free if and only if its essentialization `essentialize A` is additively free. -/
theorem isAdditivelyFree_essentialize_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (A : Finset (ℙ K (Dual K V))) :
    IsAdditivelyFree (essentialize A) ↔ IsAdditivelyFree A := by
  obtain ⟨e, he⟩ := exists_linearEquiv_prod_essentialize A
  rw [← isAdditivelyFree_mapCentral_iff e A, he, isAdditivelyFree_prodCentral_empty_iff]

/-- In rank at most `3` (with arbitrary finite ambient dimension), inductive freeness and additive
freeness coincide. -/
theorem isInductivelyFree_iff_isAdditivelyFree_of_rank_le_three
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    {A : Finset (ℙ K (Dual K V))} (hrk : rank A ≤ 3) :
    IsInductivelyFree A ↔ IsAdditivelyFree A := by
  rw [← isInductivelyFree_essentialize_iff A, ← isAdditivelyFree_essentialize_iff A]
  apply isInductivelyFree_iff_isAdditivelyFree_of_finrank_le_three
  rwa [← rank_def]

/-- Unconditional base case (under standard Lean axioms): for central arrangements of rank at
most `3`, additive freeness is preserved and reflected by intersection-lattice order
isomorphisms. -/
theorem isAdditivelyFree_iff_of_flatOrderIso_of_rank_le_three
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (hrk : rank A ≤ 3) (φ : Flat A ≃o Flat B) :
    IsAdditivelyFree A ↔ IsAdditivelyFree B := by
  have hrkB : rank B ≤ 3 := flatOrderIso_arrangement_rank_eq φ ▸ hrk
  rw [← isInductivelyFree_iff_isAdditivelyFree_of_rank_le_three hrk,
    ← isInductivelyFree_iff_isAdditivelyFree_of_rank_le_three hrkB]
  exact isInductivelyFree_iff_of_flatOrderIso φ

end EssentializeAndLowRank

/-! ### 2. Hypothesis-Sharpness Counterexamples (Standard Lean Axioms) -/

section Sharpness

private def lineForm2 (K : Type*) [Field K] (a b : K) : Dual K (Fin 2 → K) :=
  a • LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) (0 : Fin 2) +
    b • LinearMap.proj (R := K) (φ := fun _ : Fin 2 ↦ K) (1 : Fin 2)

private lemma lineForm2_ne_zero (K : Type*) [Field K] {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) :
    lineForm2 K a b ≠ 0 := fun h ↦ by
  rcases hab with ha | hb
  · exact ha (by simpa [lineForm2] using LinearMap.congr_fun h (Pi.single (0 : Fin 2) (1 : K)))
  · exact hb (by simpa [lineForm2] using LinearMap.congr_fun h (Pi.single (1 : Fin 2) (1 : K)))

private def linePt2 (K : Type*) [Field K] (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    ℙ K (Dual K (Fin 2 → K)) :=
  Projectivization.mk K (lineForm2 K a b) (lineForm2_ne_zero K hab)

private lemma linePt2_ne {K : Type*} [Field K] {a₁ b₁ a₂ b₂ : K}
    {h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0} {h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0} (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    linePt2 K a₁ b₁ h₁ ≠ linePt2 K a₂ b₂ h₂ := fun hEq ↦ by
  have hv : (![-b₁, a₁] : Fin 2 → K) ∈ hyperplane (linePt2 K a₁ b₁ h₁) := by
    simp [linePt2, hyperplane_mk, lineForm2]
    ring
  rw [hEq] at hv
  simp only [linePt2, hyperplane_mk, LinearMap.mem_ker, lineForm2, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hv
  have h0 : a₁ * b₂ - a₂ * b₁ = a₂ * -b₁ + b₂ * a₁ := by ring
  rw [hv, zero_eq_neg.mpr rfl] at h0
  exact hdet (by simpa using h0)

private def ptOne (K : Type*) [Field K] : ℙ K (Dual K K) :=
  Projectivization.mk K (LinearMap.id : Dual K K) one_ne_zero

private lemma prodCentral_singleton_empty {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] (L : ℙ K (Dual K V₁)) :
    prodCentral ({L} : Finset (ℙ K (Dual K V₁))) (∅ : Finset (ℙ K (Dual K V₂))) =
      ({inlDual L} : Finset (ℙ K (Dual K (V₁ × V₂)))) := by
  ext H
  simp [mem_prodCentral_iff, eq_comm]

private lemma proj3_ne_zero (K : Type*) [Field K] (i : Fin 3) :
    (LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) i : Dual K (Fin 3 → K)) ≠ 0 := fun h0 ↦ by
  simpa using LinearMap.congr_fun h0 (Pi.single i (1 : K))

private def coordPlane3 (K : Type*) [Field K] (i : Fin 3) : ℙ K (Dual K (Fin 3 → K)) :=
  Projectivization.mk K (LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) i)
    (proj3_ne_zero K i)

private lemma sumProj3_ne_zero (K : Type*) [Field K] :
    (LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 0 +
      LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 1 +
      LinearMap.proj (R := K) (φ := fun _ : Fin 3 ↦ K) 2 : Dual K (Fin 3 → K)) ≠ 0 :=
  fun h0 ↦ by simpa using LinearMap.congr_fun h0 (Pi.single (0 : Fin 3) (1 : K))

private def sumPlane3 (K : Type*) [Field K] : ℙ K (Dual K (Fin 3 → K)) :=
  Projectivization.mk K _ (sumProj3_ne_zero K)

private noncomputable def gpFour3 (K : Type*) [Field K] :
    Finset (ℙ K (Dual K (Fin 3 → K))) := by
  classical
  exact {coordPlane3 K 0, coordPlane3 K 1, coordPlane3 K 2, sumPlane3 K}

private lemma coordPlane3_ne {K : Type*} [Field K] {i j : Fin 3} (hij : i ≠ j) :
    coordPlane3 K i ≠ coordPlane3 K j := fun heq ↦ by
  have hv : Pi.single j (1 : K) ∈ hyperplane (coordPlane3 K i) := by
    simp [coordPlane3, hyperplane_mk, hij.symm]
  rw [heq] at hv
  simp [coordPlane3, hyperplane_mk] at hv

private lemma coordPlane3_ne_sumPlane3 (K : Type*) [Field K] (i : Fin 3) :
    coordPlane3 K i ≠ sumPlane3 K := fun heq ↦ by
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> simp [j]
  have hv : Pi.single j (1 : K) ∈ hyperplane (coordPlane3 K i) := by
    simp [coordPlane3, hyperplane_mk, hij.symm]
  rw [heq] at hv
  fin_cases i <;> simp [sumPlane3, j, hyperplane_mk] at hv

private lemma card_gpFour3 (K : Type*) [Field K] : (gpFour3 K).card = 4 := by
  classical
  rw [gpFour3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair (coordPlane3_ne_sumPlane3 K 2)]
  · simp [coordPlane3_ne (by decide : (1 : Fin 3) ≠ 2), coordPlane3_ne_sumPlane3]
  · simp [coordPlane3_ne (by decide : (0 : Fin 3) ≠ 1),
      coordPlane3_ne (by decide : (0 : Fin 3) ≠ 2), coordPlane3_ne_sumPlane3]

private lemma rank_gpFour3 (K : Type*) [Field K] : rank (gpFour3 K) = 3 := by
  have hcent : center (gpFour3 K) = ⊥ := by
    ext v
    rw [mem_center_iff, Submodule.mem_bot]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun hv _ _ ↦ hv ▸ Submodule.zero_mem _⟩
    have hi : coordPlane3 K i ∈ gpFour3 K := by fin_cases i <;> simp [gpFour3]
    simpa [coordPlane3, hyperplane_mk] using h (coordPlane3 K i) hi
  have hess : IsEssentialCentral (gpFour3 K) := (isEssentialCentral_def _).mpr hcent
  simpa [Module.finrank_fin_fun] using (isEssentialCentral_iff_rank_eq _).mp hess

private lemma coordTriple3_eq_mapCentral (K : Type*) [Field K]
    [DecidableEq (ℙ K (Dual K (Fin 3 → K)))] [DecidableEq (ℙ K (Dual K (Fin 2 → K)))] :
    ({coordPlane3 K 0, coordPlane3 K 1, coordPlane3 K 2} : Finset (ℙ K (Dual K (Fin 3 → K)))) =
      mapCentral (snocLinearEquiv K 2)
        (prodCentral ({linePt2 K 1 0 (Or.inl one_ne_zero),
          linePt2 K 0 1 (Or.inr one_ne_zero)} : Finset _) {ptOne K}) := by
  let L₀ := linePt2 K 1 0 (Or.inl one_ne_zero)
  let L₁ := linePt2 K 0 1 (Or.inr one_ne_zero)
  have hmap0 : mapDual (snocLinearEquiv K 2) (inlDual L₀) = coordPlane3 K 0 := by
    apply hyperplane_injective
    ext v
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_inlDual, Submodule.mem_prod,
      snocLinearEquiv_symm_apply]
    simp [L₀, linePt2, lineForm2, coordPlane3, hyperplane_mk, Fin.init]
  have hmap1 : mapDual (snocLinearEquiv K 2) (inlDual L₁) = coordPlane3 K 1 := by
    apply hyperplane_injective
    ext v
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_inlDual, Submodule.mem_prod,
      snocLinearEquiv_symm_apply]
    simp [L₁, linePt2, lineForm2, coordPlane3, hyperplane_mk, Fin.init]
  have hmap2 : mapDual (snocLinearEquiv K 2) (inrDual (ptOne K)) = coordPlane3 K 2 := by
    apply hyperplane_injective
    ext v
    rw [hyperplane_mapDual, Submodule.mem_map_equiv, hyperplane_inrDual, Submodule.mem_prod,
      snocLinearEquiv_symm_apply]
    simp [ptOne, coordPlane3, hyperplane_mk]
  ext P
  rw [mem_mapCentral_iff_exists]
  simp only [mem_prodCentral_iff, Finset.mem_singleton]
  constructor
  · intro hP
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact ⟨inlDual L₀, Or.inl ⟨L₀, Finset.mem_insert_self _ _, rfl⟩, hmap0⟩
    · rcases Finset.mem_insert.mp hP with rfl | hP
      · exact ⟨inlDual L₁,
          Or.inl ⟨L₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩, hmap1⟩
      · rw [Finset.mem_singleton.mp hP]
        exact ⟨inrDual (ptOne K), Or.inr ⟨ptOne K, rfl, rfl⟩, hmap2⟩
  · rintro ⟨Q, ⟨L, hL, rfl⟩ | ⟨R, rfl, rfl⟩, rfl⟩
    · rcases Finset.mem_insert.mp hL with rfl | hL
      · exact hmap0 ▸ Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hL]
        exact hmap1 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact hmap2 ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private lemma not_isFreeCentral_gpFour3 (K : Type*) [Field K] : ¬ IsFreeCentral (gpFour3 K) := by
  classical
  let s := sumPlane3 K
  have hs : s ∈ gpFour3 K := by simp [gpFour3, s]
  have her : (gpFour3 K).erase s =
      {coordPlane3 K 0, coordPlane3 K 1, coordPlane3 K 2} := by
    ext P
    simp only [gpFour3, s, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact ⟨coordPlane3_ne_sumPlane3 K 0, Or.inl rfl⟩
      · exact ⟨coordPlane3_ne_sumPlane3 K 1, Or.inr (Or.inl rfl)⟩
      · exact ⟨coordPlane3_ne_sumPlane3 K 2, Or.inr (Or.inr (Or.inl rfl))⟩
  let L₀ := linePt2 K 1 0 (Or.inl one_ne_zero)
  let L₁ := linePt2 K 0 1 (Or.inr one_ne_zero)
  have h01 : L₀ ≠ L₁ := linePt2_ne (by norm_num)
  have hfree2 : IsFreeCentral ({L₀, L₁} : Finset (ℙ K (Dual K (Fin 2 → K)))) :=
    isFreeCentral_of_finrank_eq_two (by simp) _
  have hfree1 : IsFreeCentral ({ptOne K} : Finset (ℙ K (Dual K K))) :=
    isFreeCentral_singleton (ptOne K)
  have hFree' : IsFreeCentral ((gpFour3 K).erase s) := by
    rw [her, coordTriple3_eq_mapCentral, isFreeCentral_mapCentral_iff]
    exact hfree2.prodCentral hfree1
  have hExp' : exponents ((gpFour3 K).erase s) = {1, 1, 1} := by
    rw [her, coordTriple3_eq_mapCentral, exponents_mapCentral,
      exponents_prodCentral hfree2 hfree1,
      exponents_of_finrank_eq_two (by simp) ⟨L₀, by simp⟩,
      Finset.card_pair h01, exponents_singleton]
    simp
  have hne0 : coordPlane3 K 0 ≠ s := coordPlane3_ne_sumPlane3 K 0
  have hne1 : coordPlane3 K 1 ≠ s := coordPlane3_ne_sumPlane3 K 1
  have hne2 : coordPlane3 K 2 ≠ s := coordPlane3_ne_sumPlane3 K 2
  let R₀ := restrictPoint hne0
  let R₁ := restrictPoint hne1
  let R₂ := restrictPoint hne2
  have hR01 : R₀ ≠ R₁ := fun hEq ↦ by
    have hv : (![(0 : K), 1, -1] : Fin 3 → K) ∈ hyperplane s := by
      simp [s, sumPlane3, hyperplane_mk]
    have hm : (⟨![(0 : K), 1, -1], hv⟩ : ↥(hyperplane s)) ∈ hyperplane R₀ := by
      simp [R₀, hyperplane_restrictPoint, coordPlane3, hyperplane_mk]
    rw [hEq] at hm
    simp [R₁, hyperplane_restrictPoint, coordPlane3, hyperplane_mk] at hm
  have hR02 : R₀ ≠ R₂ := fun hEq ↦ by
    have hv : (![(0 : K), 1, -1] : Fin 3 → K) ∈ hyperplane s := by
      simp [s, sumPlane3, hyperplane_mk]
    have hm : (⟨![(0 : K), 1, -1], hv⟩ : ↥(hyperplane s)) ∈ hyperplane R₀ := by
      simp [R₀, hyperplane_restrictPoint, coordPlane3, hyperplane_mk]
    rw [hEq] at hm
    simp [R₂, hyperplane_restrictPoint, coordPlane3, hyperplane_mk] at hm
  have hR12 : R₁ ≠ R₂ := fun hEq ↦ by
    have hv : (![(1 : K), 0, -1] : Fin 3 → K) ∈ hyperplane s := by
      simp [s, sumPlane3, hyperplane_mk]
    have hm : (⟨![(1 : K), 0, -1], hv⟩ : ↥(hyperplane s)) ∈ hyperplane R₁ := by
      simp [R₁, hyperplane_restrictPoint, coordPlane3, hyperplane_mk]
    rw [hEq] at hm
    simp [R₂, hyperplane_restrictPoint, coordPlane3, hyperplane_mk] at hm
  have hres_eq : restrictCentral (gpFour3 K) s = {R₀, R₁, R₂} := by
    ext Q
    rw [mem_restrictCentral_iff]
    simp only [gpFour3, s, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨H', rfl | rfl | rfl | rfl, hne, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact ⟨coordPlane3 K 0, Or.inl rfl, hne0, rfl⟩
      · exact ⟨coordPlane3 K 1, Or.inr (Or.inl rfl), hne1, rfl⟩
      · exact ⟨coordPlane3 K 2, Or.inr (Or.inr (Or.inl rfl)), hne2, rfl⟩
  have hres_card : (restrictCentral (gpFour3 K) s).card = 3 := by
    rw [hres_eq, Finset.card_insert_of_notMem (by simp [hR01, hR02]), Finset.card_pair hR12]
  have hres_ne : (restrictCentral (gpFour3 K) s).Nonempty :=
    Finset.card_pos.mp (by omega)
  exact not_isFreeCentral_of_finrank_three_card_restrict (by simp) hs hFree' hExp' hres_ne
    (by omega) (by omega)

private lemma not_isAdditivelyFree_gpFour3 (K : Type*) [Field K] :
    ¬ IsAdditivelyFree (gpFour3 K) :=
  fun h ↦ not_isFreeCentral_gpFour3 K h.isFreeCentral

private lemma rank_pair_lines2 {K : Type*} [Field K]
    {L₀ L₁ : ℙ K (Dual K (Fin 2 → K))} (hL₀ : L₀ = linePt2 K 1 0 (Or.inl one_ne_zero))
    (hL₁ : L₁ = linePt2 K 0 1 (Or.inr one_ne_zero))
    {S : Finset (ℙ K (Dual K (Fin 2 → K)))} (h0 : L₀ ∈ S) (h1 : L₁ ∈ S) :
    center S = ⊥ ∧ rank S = 2 := by
  have hcent : center S = ⊥ := by
    ext v
    rw [mem_center_iff, Submodule.mem_bot]
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun hv _ _ ↦ hv ▸ Submodule.zero_mem _⟩
    fin_cases i
    · simpa [hL₀, linePt2, hyperplane_mk, lineForm2] using h L₀ h0
    · simpa [hL₁, linePt2, hyperplane_mk, lineForm2] using h L₁ h1
  have hess : IsEssentialCentral S := (isEssentialCentral_def S).mpr hcent
  exact ⟨hcent,
    by simpa [Module.finrank_fin_fun] using (isEssentialCentral_iff_rank_eq S).mp hess⟩

/-- Sharpness of the lattice-isomorphism hypothesis: over **every** field `K`, equal cardinality
and equal rank do not preserve additive freeness (`card = 4`, `rank = 3`). -/
theorem exists_card_eq_and_rank_eq_and_isAdditivelyFree_not_isAdditivelyFree
    (K : Type*) [Field K] :
    ∃ A B : Finset (ℙ K (Dual K (Fin 3 → K))),
      A.card = B.card ∧ rank A = rank B ∧ IsAdditivelyFree A ∧ ¬ IsAdditivelyFree B := by
  classical
  let L₀ := linePt2 K 1 0 (Or.inl one_ne_zero)
  let L₁ := linePt2 K 0 1 (Or.inr one_ne_zero)
  let L₂ := linePt2 K 1 1 (Or.inl one_ne_zero)
  have h01 : L₀ ≠ L₁ := linePt2_ne (by norm_num)
  have h02 : L₀ ≠ L₂ := linePt2_ne (by norm_num)
  have h12 : L₁ ≠ L₂ := linePt2_ne (by norm_num)
  let C : Finset (ℙ K (Dual K (Fin 2 → K))) := {L₀, L₁, L₂}
  have hC_card : C.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hC_rank : rank C = 2 :=
    (rank_pair_lines2 rfl rfl (by simp [C, L₀]) (by simp [C, L₁])).2
  let P : ℙ K (Dual K K) := ptOne K
  let A₀ : Finset (ℙ K (Dual K ((Fin 2 → K) × K))) := prodCentral C {P}
  let A := mapCentral (snocLinearEquiv K 2) A₀
  have hAF_C : IsAdditivelyFree (prodCentral C (∅ : Finset (ℙ K (Dual K K)))) :=
    (isAdditivelyFree_prodCentral_empty_iff (V₂ := K) C).mpr
      (isAdditivelyFree_of_finrank_le_two (by simp) C)
  have hAF_A₀ : IsAdditivelyFree A₀ := by
    have hins : A₀ = insert (inrDual P) (prodCentral C (∅ : Finset (ℙ K (Dual K K)))) := by
      ext H
      simp only [A₀, mem_prodCentral_iff, Finset.notMem_empty, false_and, exists_false, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr h1) fun ⟨_, hR, hEq⟩ ↦ Or.inl (hR ▸ hEq.symm),
        fun h ↦ h.elim (fun hEq ↦ Or.inr ⟨P, rfl, hEq.symm⟩) Or.inl⟩
    have hnot : inrDual (V₁ := Fin 2 → K) P ∉
        prodCentral C (∅ : Finset (ℙ K (Dual K K))) := by
      simp only [mem_prodCentral_iff, Finset.notMem_empty, false_and, exists_false, or_false]
      rintro ⟨L, -, hEq⟩
      exact inlDual_ne_inrDual L P hEq
    rw [hins]
    exact IsAdditivelyFree.of_insert hnot hAF_C (hins ▸
      (isFreeCentral_of_finrank_eq_two (by simp) C).prodCentral (isFreeCentral_singleton P))
  refine ⟨A, gpFour3 K, ?_, ?_,
    (isAdditivelyFree_mapCentral_iff _ A₀).mpr hAF_A₀, not_isAdditivelyFree_gpFour3 K⟩
  · rw [card_mapCentral, card_prodCentral, hC_card, Finset.card_singleton, card_gpFour3]
  · rw [rank_mapCentral, rank_prodCentral, hC_rank, rank_singleton, rank_gpFour3]

private lemma card_flat_singleton_one (K : Type*) [Field K] :
    Fintype.card (Flat ({ptOne K} : Finset (ℙ K (Dual K K)))) = 2 := by
  classical
  let A : Finset (ℙ K (Dual K K)) := {ptOne K}
  have hrk : rank A = 1 := rank_singleton (ptOne K)
  let f : Bool → Flat A := fun b ↦ if b then ⊤ else ⊥
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun X ↦ ?_⟩
    · cases a <;> cases b
      · rfl
      · have h0 := congrArg Flat.rank hab
        simp [f, Flat.rank_top, Flat.rank_bot, hrk] at h0
      · have h0 := congrArg Flat.rank hab
        simp [f, Flat.rank_top, Flat.rank_bot, hrk] at h0
      · rfl
    · obtain ⟨S, hS, hSX⟩ := mem_flatFinset_iff.mp X.subspace_mem_flatFinset
      rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
      · exact ⟨false, Flat.ext (by simp [f, Flat.subspace_bot, ← hSX])⟩
      · exact ⟨true, Flat.ext (by simp [f, Flat.subspace_top, ← hSX, A])⟩
  rw [← Fintype.card_of_bijective hbij, Fintype.card_bool]

private lemma card_flat_fourLines2 {K : Type*} [Field K] [DecidableEq (ℙ K (Dual K (Fin 2 → K)))]
    {L₀ L₁ L₂ L₃ : ℙ K (Dual K (Fin 2 → K))}
    (hL₀ : L₀ = linePt2 K 1 0 (Or.inl one_ne_zero))
    (hL₁ : L₁ = linePt2 K 0 1 (Or.inr one_ne_zero))
    (h01 : L₀ ≠ L₁) (h02 : L₀ ≠ L₂) (h03 : L₀ ≠ L₃)
    (h12 : L₁ ≠ L₂) (h13 : L₁ ≠ L₃) (h23 : L₂ ≠ L₃) :
    Fintype.card (Flat ({L₀, L₁, L₂, L₃} : Finset (ℙ K (Dual K (Fin 2 → K))))) = 6 := by
  classical
  let C : Finset (ℙ K (Dual K (Fin 2 → K))) := {L₀, L₁, L₂, L₃}
  have hC_card : C.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hC_rank : rank C = 2 :=
    (rank_pair_lines2 hL₀ hL₁ (by simp [C, hL₀]) (by simp [C, hL₁])).2
  let f : Bool ⊕ C → Flat C := fun
    | Sum.inl false => ⊥
    | Sum.inl true => ⊤
    | Sum.inr x => Flat.ofHyperplane C x.property
  have hinj : Function.Injective f := fun a b hab ↦ by
    rcases a with ⟨_ | _⟩ | x <;> rcases b with ⟨_ | _⟩ | y
    · rfl
    · have hr := congrArg Flat.rank hab; simp [f, Flat.rank_bot, Flat.rank_top, hC_rank] at hr
    · have hr := congrArg Flat.rank hab
      simp [f, Flat.rank_bot, Flat.rank_ofHyperplane] at hr
    · have hr := congrArg Flat.rank hab; simp [f, Flat.rank_bot, Flat.rank_top, hC_rank] at hr
    · rfl
    · have hr := congrArg Flat.rank hab
      simp [f, Flat.rank_top, hC_rank, Flat.rank_ofHyperplane] at hr
    · have hr := congrArg Flat.rank hab
      simp [f, Flat.rank_bot, Flat.rank_ofHyperplane] at hr
    · have hr := congrArg Flat.rank hab
      simp [f, Flat.rank_top, hC_rank, Flat.rank_ofHyperplane] at hr
    · exact congrArg Sum.inr (Flat.ofHyperplane_injective C hab)
  have hsurj : Function.Surjective f := fun X ↦ by
    obtain ⟨S, hSC, hSX⟩ := mem_flatFinset_iff.mp X.subspace_mem_flatFinset
    by_cases h0 : S.card = 0
    · obtain rfl := Finset.card_eq_zero.mp h0
      exact ⟨Sum.inl false, Flat.ext (by simp [f, Flat.subspace_bot, ← hSX])⟩
    · by_cases h1 : S.card = 1
      · obtain ⟨L, rfl⟩ := Finset.card_eq_one.mp h1
        have hLC : L ∈ C := hSC (Finset.mem_singleton_self L)
        exact ⟨Sum.inr ⟨L, hLC⟩, Flat.ext (by simp [f, Flat.subspace_ofHyperplane, ← hSX])⟩
      · have hgt : 1 < S.card := by omega
        obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := Finset.one_lt_card.mp hgt
        have hq : finrank K ((Fin 2 → K) ⧸ (hyperplane A₁ ⊓ hyperplane A₂)) = 2 :=
          finrank_quotient_inf_hyperplane hne
        have hsum := Submodule.finrank_quotient_add_finrank (hyperplane A₁ ⊓ hyperplane A₂)
        rw [hq, Module.finrank_fin_fun] at hsum
        have hinf : hyperplane A₁ ⊓ hyperplane A₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hSc : center S = ⊥ :=
          le_bot_iff.mp (hinf ▸ le_inf (center_le_hyperplane hA₁) (center_le_hyperplane hA₂))
        have hCc : center C = ⊥ :=
          (rank_pair_lines2 hL₀ hL₁ (by simp [C, hL₀]) (by simp [C, hL₁])).1
        exact ⟨Sum.inl true, Flat.ext (by simp [f, Flat.subspace_top, ← hSX, hSc, hCc])⟩
  rw [← Fintype.card_of_bijective ⟨hinj, hsurj⟩, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_coe, hC_card]

private lemma center_gpFour3_eq_bot_of_three_le {K : Type*} [Field K]
    {S : Finset (ℙ K (Dual K (Fin 3 → K)))}
    (hS : S ⊆ gpFour3 K) (hcard : 3 ≤ S.card) :
    center S = ⊥ := by
  classical
  have hsdiff : (gpFour3 K \ S).card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hS
    rw [card_gpFour3] at h
    omega
  have hmem_or : ∀ P ∈ gpFour3 K, P ∈ S ∨ ∀ Q ∈ gpFour3 K, Q ≠ P → Q ∈ S := fun P hPB ↦ by
    by_cases hPS : P ∈ S
    · exact Or.inl hPS
    · refine Or.inr fun Q hQB hQP ↦ by_contra fun hQS ↦ ?_
      have hpair : ({P, Q} : Finset _).card ≤ (gpFour3 K \ S).card :=
        Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hPB, hPS⟩, Finset.singleton_subset_iff.mpr
            (Finset.mem_sdiff.mpr ⟨hQB, hQS⟩)⟩)
      rw [Finset.card_pair hQP.symm] at hpair
      omega
  have h0B : coordPlane3 K 0 ∈ gpFour3 K := by simp [gpFour3]
  have h1B : coordPlane3 K 1 ∈ gpFour3 K := by simp [gpFour3]
  have h2B : coordPlane3 K 2 ∈ gpFour3 K := by simp [gpFour3]
  have hsB : sumPlane3 K ∈ gpFour3 K := by simp [gpFour3]
  ext v
  rw [mem_center_iff, Submodule.mem_bot]
  refine ⟨fun hv ↦ ?_, fun hv _ _ ↦ hv ▸ Submodule.zero_mem _⟩
  have hval : ∀ {i : Fin 3}, coordPlane3 K i ∈ S → v i = 0 := fun {i} hiS ↦ by
    simpa [coordPlane3, hyperplane_mk] using hv (coordPlane3 K i) hiS
  have hvals : sumPlane3 K ∈ S → v 0 + v 1 + v 2 = 0 := fun hsS ↦ by
    simpa [sumPlane3, hyperplane_mk] using hv (sumPlane3 K) hsS
  have hv012 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    rcases hmem_or (coordPlane3 K 0) h0B with h0S | hnot0
    · rcases hmem_or (coordPlane3 K 1) h1B with h1S | hnot1
      · rcases hmem_or (coordPlane3 K 2) h2B with h2S | hnot2
        · exact ⟨hval h0S, hval h1S, hval h2S⟩
        · have hsS := hnot2 (sumPlane3 K) hsB (coordPlane3_ne_sumPlane3 K 2).symm
          have e0 := hval h0S; have e1 := hval h1S; have es := hvals hsS
          exact ⟨e0, e1, by rw [e0, e1, zero_add, zero_add] at es; exact es⟩
      · have h2S := hnot1 (coordPlane3 K 2) h2B (coordPlane3_ne (by decide : (2 : Fin 3) ≠ 1))
        have hsS := hnot1 (sumPlane3 K) hsB (coordPlane3_ne_sumPlane3 K 1).symm
        have e0 := hval h0S; have e2 := hval h2S; have es := hvals hsS
        exact ⟨e0, by rw [e0, e2, zero_add, add_zero] at es; exact es, e2⟩
    · have h1S := hnot0 (coordPlane3 K 1) h1B (coordPlane3_ne (by decide : (1 : Fin 3) ≠ 0))
      have h2S := hnot0 (coordPlane3 K 2) h2B (coordPlane3_ne (by decide : (2 : Fin 3) ≠ 0))
      have hsS := hnot0 (sumPlane3 K) hsB (coordPlane3_ne_sumPlane3 K 0).symm
      have e1 := hval h1S; have e2 := hval h2S; have es := hvals hsS
      exact ⟨by rw [e1, e2, add_zero, add_zero] at es; exact es, e1, e2⟩
  ext j
  fin_cases j <;> simp [hv012.1, hv012.2.1, hv012.2.2]

private lemma card_flat_gpFour3 (K : Type*) [Field K] :
    Fintype.card (Flat (gpFour3 K)) = 12 := by
  classical
  let B := gpFour3 K
  have hB_card : B.card = 4 := card_gpFour3 K
  have hB_rank : rank B = 3 := rank_gpFour3 K
  let P2 := B.powersetCard 2
  have hP2_rank : ∀ s ∈ P2, rank s = 2 := fun s hs ↦ by
    obtain ⟨_, hsc⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨H₁, H₂, hne, rfl⟩ := Finset.card_eq_two.mp hsc
    rw [rank_def, center_insert, center_singleton]
    exact finrank_quotient_inf_hyperplane hne
  have hP2_loc : ∀ s ∈ P2, localize B (center s) = s := fun s hs ↦ by
    obtain ⟨hsB, hsc⟩ := Finset.mem_powersetCard.mp hs
    apply le_antisymm
    · intro H' hH'
      rw [mem_localize_iff] at hH'
      by_contra hn
      have hinsB : insert H' s ⊆ B := Finset.insert_subset_iff.mpr ⟨hH'.1, hsB⟩
      have hcard3 : 3 ≤ (insert H' s).card := by
        rw [Finset.card_insert_of_notMem hn, hsc]
      have hbot := center_gpFour3_eq_bot_of_three_le hinsB hcard3
      have hcent_eq : center (insert H' s) = center s := by
        rw [center_insert]
        exact inf_eq_right.mpr hH'.2
      have hrk2 := hP2_rank s hs
      have hrk_eq : rank (insert H' s) = rank s := by rw [rank_def, rank_def, hcent_eq]
      have hrk3 : rank (insert H' s) = 3 := by
        have hess : IsEssentialCentral (insert H' s) := (isEssentialCentral_def _).mpr hbot
        simpa [Module.finrank_fin_fun] using (isEssentialCentral_iff_rank_eq _).mp hess
      omega
    · exact fun H' hH' ↦ mem_localize_iff.mpr ⟨hsB hH', center_le_hyperplane hH'⟩
  let g : Bool ⊕ (B ⊕ P2) → Flat B := fun
    | Sum.inl false => ⊥
    | Sum.inl true => ⊤
    | Sum.inr (Sum.inl x) => Flat.ofHyperplane B x.property
    | Sum.inr (Sum.inr s) => Flat.ofSubspace (center s.val)
        (mem_flatFinset_iff.mpr ⟨s.val, (Finset.mem_powersetCard.mp s.property).1, rfl⟩)
  have hrank_p2 : ∀ s : P2, (Flat.ofSubspace (center s.val)
      (mem_flatFinset_iff.mpr
        ⟨s.val, (Finset.mem_powersetCard.mp s.property).1, rfl⟩)).rank = 2 :=
    fun s ↦ by
      rw [Flat.rank_def, Flat.subspace_ofSubspace, ← rank_def]
      exact hP2_rank s.val s.property
  have hinj : Function.Injective g := fun a b hab ↦ by
    rcases a with ⟨_ | _⟩ | (x | s₁) <;> rcases b with ⟨_ | _⟩ | (y | s₂) <;>
      first
      | rfl
      | exact congrArg (Sum.inr ∘ Sum.inl) (Flat.ofHyperplane_injective B hab)
      | (have hsub := congrArg Flat.subspace hab
         simp only [g, Flat.subspace_ofSubspace] at hsub
         have heq : s₁.val = s₂.val := by
           rw [← hP2_loc s₁.val s₁.property, hsub, hP2_loc s₂.val s₂.property]
         exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext heq))
      | (have hr := congrArg Flat.rank hab
         simp only [g, Flat.rank_bot, Flat.rank_top, hB_rank, Flat.rank_ofHyperplane,
           hrank_p2] at hr
         omega)
  have hsurj : Function.Surjective g := fun Y ↦ by
    obtain ⟨S, hSB, hSY⟩ := mem_flatFinset_iff.mp Y.subspace_mem_flatFinset
    by_cases h0 : S.card = 0
    · obtain rfl := Finset.card_eq_zero.mp h0
      exact ⟨Sum.inl false, Flat.ext (by simp [g, Flat.subspace_bot, ← hSY])⟩
    · by_cases h1 : S.card = 1
      · obtain ⟨H, rfl⟩ := Finset.card_eq_one.mp h1
        have hHB : H ∈ B := hSB (Finset.mem_singleton_self H)
        exact ⟨Sum.inr (Sum.inl ⟨H, hHB⟩),
          Flat.ext (by simp [g, Flat.subspace_ofHyperplane, ← hSY])⟩
      · by_cases h2 : S.card = 2
        · have hSP2 : S ∈ P2 := Finset.mem_powersetCard.mpr ⟨hSB, h2⟩
          exact ⟨Sum.inr (Sum.inr ⟨S, hSP2⟩),
            Flat.ext (by simp [g, Flat.subspace_ofSubspace, ← hSY])⟩
        · have h3 : 3 ≤ S.card := by omega
          have hbot := center_gpFour3_eq_bot_of_three_le hSB h3
          have htop : center B = ⊥ :=
            center_gpFour3_eq_bot_of_three_le Finset.Subset.rfl (by rw [hB_card]; omega)
          exact ⟨Sum.inl true, Flat.ext (by simp [g, Flat.subspace_top, ← hSY, hbot, htop])⟩
  rw [← Fintype.card_of_bijective ⟨hinj, hsurj⟩, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_sum, Fintype.card_coe, hB_card, Fintype.card_coe,
    Finset.card_powersetCard, hB_card]
  decide

/-- Sharpness of order preservation: over any infinite field `K`, a mere bijection
`Flat A ≃ Flat B` (without order preservation) does not preserve additive freeness
(`|Flat A| = |Flat B| = 12`). -/
theorem exists_flatEquiv_and_isAdditivelyFree_not_isAdditivelyFree
    (K : Type*) [Field K] [Infinite K] :
    ∃ A B : Finset (ℙ K (Dual K (Fin 3 → K))),
      Nonempty (Flat A ≃ Flat B) ∧ IsAdditivelyFree A ∧ ¬ IsAdditivelyFree B := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have hc0 : c ≠ 0 := fun h ↦ hc (by simp [h])
  have hc1 : c ≠ 1 := fun h ↦ hc (by simp [h])
  let L₀ := linePt2 K 1 0 (Or.inl one_ne_zero)
  let L₁ := linePt2 K 0 1 (Or.inr one_ne_zero)
  let L₂ := linePt2 K 1 1 (Or.inl one_ne_zero)
  let L₃ := linePt2 K 1 c (Or.inl one_ne_zero)
  have h01 : L₀ ≠ L₁ := linePt2_ne (by norm_num)
  have h02 : L₀ ≠ L₂ := linePt2_ne (by norm_num)
  have h03 : L₀ ≠ L₃ := linePt2_ne (by simpa using hc0)
  have h12 : L₁ ≠ L₂ := linePt2_ne (by norm_num)
  have h13 : L₁ ≠ L₃ := linePt2_ne (by norm_num)
  have h23 : L₂ ≠ L₃ := linePt2_ne (by
    have h : (1 : K) * c - 1 * 1 = c - 1 := by ring
    rw [h]
    exact sub_ne_zero.mpr hc1)
  let C : Finset (ℙ K (Dual K (Fin 2 → K))) := {L₀, L₁, L₂, L₃}
  let P : ℙ K (Dual K K) := ptOne K
  let A₀ : Finset (ℙ K (Dual K ((Fin 2 → K) × K))) := prodCentral C {P}
  let A := mapCentral (snocLinearEquiv K 2) A₀
  have hAF_C : IsAdditivelyFree (prodCentral C (∅ : Finset (ℙ K (Dual K K)))) :=
    (isAdditivelyFree_prodCentral_empty_iff (V₂ := K) C).mpr
      (isAdditivelyFree_of_finrank_le_two (by simp) C)
  have hAF_A₀ : IsAdditivelyFree A₀ := by
    have hins : A₀ = insert (inrDual P) (prodCentral C (∅ : Finset (ℙ K (Dual K K)))) := by
      ext H
      simp only [A₀, mem_prodCentral_iff, Finset.notMem_empty, false_and, exists_false, or_false,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr h1) fun ⟨_, hR, hEq⟩ ↦ Or.inl (hR ▸ hEq.symm),
        fun h ↦ h.elim (fun hEq ↦ Or.inr ⟨P, rfl, hEq.symm⟩) Or.inl⟩
    have hnot : inrDual (V₁ := Fin 2 → K) P ∉
        prodCentral C (∅ : Finset (ℙ K (Dual K K))) := by
      simp only [mem_prodCentral_iff, Finset.notMem_empty, false_and, exists_false, or_false]
      rintro ⟨L, -, hEq⟩
      exact inlDual_ne_inrDual L P hEq
    rw [hins]
    exact IsAdditivelyFree.of_insert hnot hAF_C (hins ▸
      (isFreeCentral_of_finrank_eq_two (by simp) C).prodCentral (isFreeCentral_singleton P))
  have hcardA : Fintype.card (Flat A) = 12 := by
    have h1 := Fintype.card_congr (flatOrderIsoMapCentral (snocLinearEquiv K 2) A₀).toEquiv
    have h2 :=
      Fintype.card_congr (flatOrderIsoProdCentral C ({P} : Finset (ℙ K (Dual K K)))).toEquiv
    rw [← h1, h2, Fintype.card_prod,
      card_flat_fourLines2 rfl rfl h01 h02 h03 h12 h13 h23, card_flat_singleton_one K]
  have hcardEq : Fintype.card (Flat A) = Fintype.card (Flat (gpFour3 K)) := by
    rw [hcardA, card_flat_gpFour3 K]
  exact ⟨A, gpFour3 K, ⟨Fintype.equivOfCardEq hcardEq⟩,
    (isAdditivelyFree_mapCentral_iff _ A₀).mpr hAF_A₀, not_isAdditivelyFree_gpFour3 K⟩

/-- Sharpness of freeness at every filtration stage: over **every** field `K`, there exists a
four-plane arrangement in `Fin 3 → K` admitting a maximal one-hyperplane-at-a-time filtration
whose proper stages `i < 4` are all free, failing only at the terminal stage `i = 4`. -/
theorem exists_filtration_free_proper_not_isAdditivelyFree (K : Type*) [Field K] :
    ∃ (A : Finset (ℙ K (Dual K (Fin 3 → K))))
      (F : Fin (A.card + 1) → Finset (ℙ K (Dual K (Fin 3 → K)))),
      F 0 = ∅ ∧ F (Fin.last A.card) = A ∧
        (∀ i : Fin A.card, F i.castSucc ⊆ F i.succ) ∧
        (∀ i : Fin (A.card + 1), (F i).card = i.val) ∧
        (∀ i : Fin (A.card + 1), i ≠ Fin.last A.card → IsFreeCentral (F i)) ∧
        ¬ IsAdditivelyFree A := by
  classical
  have hcard : (gpFour3 K).card = 4 := card_gpFour3 K
  have h01 : coordPlane3 K 0 ≠ coordPlane3 K 1 := coordPlane3_ne (by decide)
  have h02 : coordPlane3 K 0 ≠ coordPlane3 K 2 := coordPlane3_ne (by decide)
  have h12 : coordPlane3 K 1 ≠ coordPlane3 K 2 := coordPlane3_ne (by decide)
  let F₀ : ℕ → Finset (ℙ K (Dual K (Fin 3 → K)))
    | 0 => ∅
    | 1 => {coordPlane3 K 0}
    | 2 => {coordPlane3 K 0, coordPlane3 K 1}
    | 3 => {coordPlane3 K 0, coordPlane3 K 1, coordPlane3 K 2}
    | _ => gpFour3 K
  let F : Fin ((gpFour3 K).card + 1) → Finset (ℙ K (Dual K (Fin 3 → K))) := fun i ↦ F₀ i.val
  have hF0 : F 0 = ∅ := rfl
  have hFlast : F (Fin.last (gpFour3 K).card) = gpFour3 K := by
    simp [F, hcard, F₀]
  have hstep : ∀ i : Fin (gpFour3 K).card, F i.castSucc ⊆ F i.succ := fun i ↦ by
    have hi4 : i.val < 4 := hcard ▸ i.isLt
    change F₀ i.val ⊆ F₀ (i.val + 1)
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with
      h | h | h | h <;> rw [h]
    · simp [F₀]
    · simp [F₀]
    · intro x hx
      simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · intro x hx
      simp only [F₀, gpFour3, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hFcard : ∀ i : Fin ((gpFour3 K).card + 1), (F i).card = i.val := fun i ↦ by
    have hi5 : i.val < 5 := by have := i.isLt; omega
    change (F₀ i.val).card = i.val
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4) with
        h | h | h | h | h <;> rw [h]
    · rfl
    · simp [F₀]
    · exact Finset.card_pair h01
    · change ({coordPlane3 K 0, coordPlane3 K 1, coordPlane3 K 2} : Finset _).card = 3
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    · exact hcard
  have hFfree : ∀ i : Fin ((gpFour3 K).card + 1),
      i ≠ Fin.last (gpFour3 K).card → IsFreeCentral (F i) := fun i hi ↦ by
    have hne4 : i.val ≠ 4 := fun h ↦ hi (Fin.ext (by simp [h, hcard]))
    have hi4 : i.val < 4 := by have := i.isLt; omega
    change IsFreeCentral (F₀ i.val)
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with
      h | h | h | h <;> rw [h]
    · exact isFreeCentral_empty
    · exact isFreeCentral_singleton (coordPlane3 K 0)
    · have hcard2 := hFcard i
      dsimp only [F] at hcard2
      rw [h] at hcard2
      exact isFreeCentral_of_rank_le_two ((rank_le_card _).trans hcard2.le)
    · change IsFreeCentral {coordPlane3 K 0, coordPlane3 K 1, coordPlane3 K 2}
      rw [coordTriple3_eq_mapCentral, isFreeCentral_mapCentral_iff]
      exact (isFreeCentral_of_finrank_eq_two (by simp) _).prodCentral
        (isFreeCentral_singleton (ptOne K))
  exact ⟨gpFour3 K, F, hF0, hFlast, hstep, hFcard, hFfree, not_isAdditivelyFree_gpFour3 K⟩

end Sharpness

/-! ### 3. Abe's Combinatorial Invariance of Additive Freeness (`Abe 2019, Theorem 1.4`) -/

section AbeProof

private lemma isAdditivelyFree_of_flatOrderIso_card :
    ∀ (m : ℕ) {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁]
      [Module.Finite K₁ V₁] [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
      {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))},
      A.card = m → Flat A ≃o Flat B → IsAdditivelyFree A → IsAdditivelyFree B := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K₁ V₁ K₂ V₂ _ _ _ _ _ _ _ _ A B hm φ hAF
    classical
    rcases (isAdditivelyFree_iff_exists_erase A).mp hAF with rfl | ⟨hFA, H, hHA, hAF'⟩
    · have hB0 : B = ∅ := Finset.card_eq_zero.mp (by rw [← flatOrderIso_card_eq φ]; simp)
      exact hB0 ▸ isAdditivelyFree_empty
    · let x : A := ⟨H, hHA⟩
      let y : B := flatOrderIsoHyperplaneEquiv φ x
      have hmap : mapSubarrangement φ (A.erase H) = B.erase y.val := by
        rw [mapSubarrangement_erase φ hHA A, mapSubarrangement_self]
      let φ' : Flat (A.erase H) ≃o Flat (B.erase y.val) :=
        (flatOrderIsoSubarrangement φ (Finset.erase_subset H A)).trans
          (hmap ▸ OrderIso.refl _)
      have hlt : (A.erase H).card < m := by
        have := Finset.card_erase_lt_of_mem hHA
        omega
      have hAF_B' : IsAdditivelyFree (B.erase y.val) := ih _ hlt rfl φ' hAF'
      have hFB : IsFreeCentral B :=
        isFreeCentral_of_flatOrderIso_of_isFreeCentral_erase φ x hFA
          hAF'.isFreeCentral hAF_B'.isFreeCentral
      exact IsAdditivelyFree.of_erase y.property hAF_B' hFB

end AbeProof


section AbeTheorem

/-- **Abe's Combinatorial Invariance of Additive Freeness** (T. Abe, *Addition-deletion theorem
for free hyperplane arrangements and combinatorics*, Math. Ann. 373 (2019), no. 1–2, 581–595,
Theorem 1.4): if `A` and `B` are central hyperplane arrangements in finite-dimensional vector
spaces (over possibly different fields) with order-isomorphic intersection lattices, and `A` is
additively free, then `B` is additively free. -/
theorem abe_isAdditivelyFree_of_flatOrderIso
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) (hA : IsAdditivelyFree A) :
    IsAdditivelyFree B :=
  isAdditivelyFree_of_flatOrderIso_card A.card rfl φ hA

/-- Dot-notation interface for Abe's combinatorial invariance of additive freeness. -/
theorem IsAdditivelyFree.of_flatOrderIso
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) (hA : IsAdditivelyFree A) :
    IsAdditivelyFree B :=
  abe_isAdditivelyFree_of_flatOrderIso φ hA

/-- Additive freeness is preserved and reflected by intersection-lattice order isomorphisms across
arbitrary fields and finite-dimensional ambient spaces. -/
theorem isAdditivelyFree_iff_of_flatOrderIso
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) :
    IsAdditivelyFree A ↔ IsAdditivelyFree B :=
  ⟨IsAdditivelyFree.of_flatOrderIso φ, IsAdditivelyFree.of_flatOrderIso φ.symm⟩

/-- Terao's conjecture holds within the class of arrangements lattice-isomorphic to an additively
free arrangement: if `A` is additively free and `Flat A ≃o Flat B`, then `B` is free. -/
theorem isFreeCentral_of_flatOrderIso_of_isAdditivelyFree
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    (φ : Flat A ≃o Flat B) (hA : IsAdditivelyFree A) :
    IsFreeCentral B :=
  (hA.of_flatOrderIso φ).isFreeCentral

/-- Transporting a free filtration of `A` termwise along `mapSubarrangement φ` yields a free
filtration of `B`. -/
theorem IsFreeFiltration.mapSubarrangement
    {K₁ V₁ K₂ V₂ : Type*} [Field K₁] [AddCommGroup V₁] [Module K₁ V₁] [Module.Finite K₁ V₁]
    [Field K₂] [AddCommGroup V₂] [Module K₂ V₂] [Module.Finite K₂ V₂]
    {A : Finset (ℙ K₁ (Dual K₁ V₁))} {B : Finset (ℙ K₂ (Dual K₂ V₂))}
    {F : Fin (A.card + 1) → Finset (ℙ K₁ (Dual K₁ V₁))}
    (hF : IsFreeFiltration A F) (φ : Flat A ≃o Flat B) :
    IsFreeFiltration B
      (fun i ↦ HyperplaneArrangement.mapSubarrangement φ
        (F (i.cast (congrArg (· + 1) (flatOrderIso_card_eq φ).symm)))) := by
  have hcard : B.card = A.card := (flatOrderIso_card_eq φ).symm
  rw [isFreeFiltration_iff]
  refine ⟨?_, ?_, fun i ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · simp [hF.empty]
  · simp [Fin.cast_last, hF.last]
  · exact mapSubarrangement_mono φ (hF.monotone (Fin.le_def.mpr (Nat.le_succ i.val)))
  · rw [card_mapSubarrangement φ (hF.subset _), hF.card_eq]
    rfl
  · let k : Fin (A.card + 1) := i.cast (congrArg (· + 1) hcard)
    have hAFk : IsAdditivelyFree (F k) := by
      let Fk : Fin ((F k).card + 1) → Finset (ℙ K₁ (Dual K₁ V₁)) := fun j ↦
        F ⟨j.val, by have := j.isLt; have := hF.card_eq k; omega⟩
      rw [isAdditivelyFree_iff]
      refine ⟨Fk, (isFreeFiltration_iff (F k) Fk).mpr
        ⟨hF.empty, congrArg F (Fin.ext (by simp [hF.card_eq])),
          fun j ↦ hF.step_subset
            ⟨j.val, by have := j.isLt; have := hF.card_eq k; have := k.isLt; omega⟩,
          fun j ↦ ⟨hF.card_eq _, hF.isFreeCentral_step _⟩⟩⟩
    exact (abe_isAdditivelyFree_of_flatOrderIso
      (flatOrderIsoSubarrangement φ (hF.subset k)) hAFk).isFreeCentral

end AbeTheorem

end HyperplaneArrangement
