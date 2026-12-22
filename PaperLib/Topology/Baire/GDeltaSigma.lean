/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Separation.GDelta

import Mathlib.Topology.Baire.CompleteMetrizable
import PaperLib.Topology.Baire.Lavrentiev

/-!
# Topological Invariance of $G_{\delta\sigma}$ Sets

This module establishes the topological invariance of $G_{\delta\sigma}$ sets (countable unions of
$G_\delta$ subsets) under homeomorphisms between subsets of completely metrizable spaces,
deduced from Lavrentiev's $G_\delta$-homeomorphism extension theorem
(`exists_isGδ_homeomorph_extension` in `PaperLib.Topology.Baire.Lavrentiev`), together with
stability under relatively closed subsets in perfectly normal spaces and the closed-copy
obstruction criterion.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Topology.Baire.exists_isGδ_iUnion_of_homeomorph`: topological invariance of
  $G_{\delta\sigma}$ sets across homeomorphisms between subsets of completely metrizable spaces.
* `PaperLib.Topology.Baire.exists_isGδ_iUnion_iff_of_homeomorph`: symmetric equivalence of the
  $G_{\delta\sigma}$ property under homeomorphisms between subsets of completely metrizable spaces.
* `PaperLib.Topology.Baire.exists_isGδ_iUnion_of_isClosed_subtype`: closed-in-subspace stability of
  $G_{\delta\sigma}$ sets in perfectly normal spaces.
* `PaperLib.Topology.Baire.not_exists_isGδ_iUnion_of_closed_homeomorph_copy`: obstruction criterion
  ruling out $G_{\delta\sigma}$ supersets containing a closed homeomorphic copy of a
  non-$G_{\delta\sigma}$ set.

## References

* [M. Lavrentieff, *Contribution à la théorie des ensembles homéomorphes*][lavrentiev1924] (1924),
  Fundamenta Mathematicae 6, 149–160, DOI `10.4064/fm-6-1-149-160`.
* [R. Engelking, *General Topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, ISBN `3-88538-006-4`, MR1039321.
* [A. S. Kechris, *Classical Descriptive Set Theory*][kechris1995] (1995), Graduate Texts in
  Mathematics 156, Springer-Verlag, New York, DOI `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`,
  MR1321597.
* [S. M. Srivastava, *A Course on Borel Sets*][srivastava1998] (1998), Graduate Texts in
  Mathematics 180, Springer-Verlag, New York, DOI `10.1007/b98956`.
* Paweł Krupski, *On the descriptive complexity of homogeneous continua*, arXiv:2103.01202
  (2021) (source licensed under CC BY 4.0).

## Tags

G-delta-sigma, Lavrentiev theorem, topological invariance, completely metrizable space,
perfectly normal space
-/

public section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace PaperLib.Topology.Baire

section GDeltaSigmaInvariance

private lemma isGδ_image_val_of_isGδ {Z : Type*} [TopologicalSpace Z] {G : Set Z}
    (hG : IsGδ G) {S : Set G} (hS : IsGδ S) : IsGδ (((↑) : G → Z) '' S) := by
  obtain ⟨W, hWo, hSW⟩ := hS.eq_iInter_nat
  choose U hUo hUW using fun n ↦ isOpen_induced_iff.1 (hWo n)
  have heq : ((↑) : G → Z) '' S = G ∩ ⋂ n, U n := by
    ext x
    simp only [hSW, mem_image, mem_iInter, Subtype.exists, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hw, rfl⟩
      exact ⟨hz, fun n ↦ mem_preimage.1 (hUW n ▸ hw n)⟩
    · rintro ⟨hx, hU⟩
      exact ⟨x, hx, fun n ↦ (hUW n).symm ▸ mem_preimage.2 (hU n), rfl⟩
  rw [heq]
  exact hG.inter (.iInter_of_isOpen hUo)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Topological invariance of $G_{\delta\sigma}$ sets**: if `e : A ≃ₜ B` is a homeomorphism
between subsets `A ⊆ X` and `B ⊆ Y` of completely metrizable spaces and `A` is a countable union of
$G_\delta$ subsets of `X`, then `B` is a countable union of $G_\delta$ subsets of `Y`. -/
theorem exists_isGδ_iUnion_of_homeomorph
    [IsCompletelyMetrizableSpace X] [IsCompletelyMetrizableSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B)
    (hA : ∃ G : ℕ → Set X, (∀ k : ℕ, IsGδ (G k)) ∧ A = ⋃ k : ℕ, G k) :
    ∃ H : ℕ → Set Y, (∀ k : ℕ, IsGδ (H k)) ∧ B = ⋃ k : ℕ, H k := by
  obtain ⟨G, hG, hAG⟩ := hA
  obtain ⟨U, V, hAU, hBV, ehat, _, _, _, hVG, hAeq, hBeq⟩ :=
    exists_isGδ_homeomorph_extension e
  let φ : V → X := ((↑) : U → X) ∘ ehat.symm
  have hφ : Continuous φ := continuous_subtypeVal.comp ehat.symm.continuous
  refine ⟨fun k ↦ ((↑) : V → Y) '' (φ ⁻¹' G k), ?_, ?_⟩
  · intro k
    exact isGδ_image_val_of_isGδ hVG ((hG k).preimage hφ)
  · ext y
    simp only [mem_iUnion, mem_image, mem_preimage, φ, Function.comp_apply]
    constructor
    · intro hyB
      have haA : (e.symm ⟨y, hyB⟩ : X) ∈ ⋃ k, G k := hAG ▸ (e.symm ⟨y, hyB⟩).property
      obtain ⟨k, hk⟩ := mem_iUnion.1 haA
      refine ⟨k, ⟨y, hBV hyB⟩, ?_, rfl⟩
      rwa [hBeq ⟨y, hyB⟩]
    · rintro ⟨k, v, hvGk, rfl⟩
      have hvA : (ehat.symm v : X) ∈ A := hAG ▸ mem_iUnion.2 ⟨k, hvGk⟩
      let a : A := ⟨(ehat.symm v : X), hvA⟩
      have heq_u : (⟨a.val, hAU a.property⟩ : U) = ehat.symm v := Subtype.ext rfl
      have hval : (v : Y) = (e a : Y) := by
        have h1 : (ehat ⟨a.val, hAU a.property⟩ : Y) = (v : Y) := by
          rw [heq_u, ehat.apply_symm_apply v]
        exact h1.symm.trans (hAeq a)
      rw [hval]
      exact (e a).property

/-- **Topological invariance of $G_{\delta\sigma}$ sets (equivalence)**: under a homeomorphism
`e : A ≃ₜ B` between subsets `A ⊆ X` and `B ⊆ Y` of completely metrizable spaces, `A` is a
countable union of $G_\delta$ subsets of `X` if and only if `B` is a countable union of
$G_\delta$ subsets of `Y`. -/
theorem exists_isGδ_iUnion_iff_of_homeomorph
    [IsCompletelyMetrizableSpace X] [IsCompletelyMetrizableSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) :
    (∃ G : ℕ → Set X, (∀ k : ℕ, IsGδ (G k)) ∧ A = ⋃ k : ℕ, G k) ↔
      (∃ H : ℕ → Set Y, (∀ k : ℕ, IsGδ (H k)) ∧ B = ⋃ k : ℕ, H k) :=
  ⟨exists_isGδ_iUnion_of_homeomorph e, exists_isGδ_iUnion_of_homeomorph e.symm⟩

/-- **Relatively closed subsets of $G_{\delta\sigma}$ sets**: in a perfectly normal space `Y`, any
subset `B ⊆ S` that is closed in the subspace topology of `S` inherits the property of being a
countable union of $G_\delta$ subsets of `Y`. -/
theorem exists_isGδ_iUnion_of_isClosed_subtype
    [PerfectlyNormalSpace Y] {B S : Set Y} (hBS : B ⊆ S)
    (hB : IsClosed ((Subtype.val : S → Y) ⁻¹' B))
    (hS : ∃ H : ℕ → Set Y, (∀ k : ℕ, IsGδ (H k)) ∧ S = ⋃ k : ℕ, H k) :
    ∃ K : ℕ → Set Y, (∀ k : ℕ, IsGδ (K k)) ∧ B = ⋃ k : ℕ, K k := by
  obtain ⟨H, hH, hSH⟩ := hS
  obtain ⟨C, hCc, hCB⟩ := isClosed_induced_iff.mp hB
  refine ⟨fun k ↦ H k ∩ C, fun k ↦ (hH k).inter hCc.isGδ, ?_⟩
  ext y
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · intro hyB
    have hyS : y ∈ S := hBS hyB
    have hyB' : (⟨y, hyS⟩ : S) ∈ (Subtype.val : S → Y) ⁻¹' B := hyB
    rw [← hCB] at hyB'
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hSH ▸ hyS)
    exact ⟨k, hk, hyB'⟩
  · rintro ⟨k, hk, hyC⟩
    have hyS : y ∈ S := hSH ▸ mem_iUnion.2 ⟨k, hk⟩
    have hyC' : (⟨y, hyS⟩ : S) ∈ (Subtype.val : S → Y) ⁻¹' C := hyC
    rw [hCB] at hyC'
    exact hyC'

/-- **Obstruction criterion for $G_{\delta\sigma}$ sets**: if `A ⊆ X` is not a countable union of
$G_\delta$ subsets of the completely metrizable space `X`, then no $G_{\delta\sigma}$ subset `S`
of a completely metrizable space `Y` can contain a closed-in-`S` homeomorphic copy `B` of `A`. -/
theorem not_exists_isGδ_iUnion_of_closed_homeomorph_copy
    [IsCompletelyMetrizableSpace X] [IsCompletelyMetrizableSpace Y]
    {A : Set X} {B S : Set Y} (hBS : B ⊆ S)
    (hB : IsClosed ((Subtype.val : S → Y) ⁻¹' B)) (e : A ≃ₜ B)
    (hA : ¬ (∃ G : ℕ → Set X, (∀ k : ℕ, IsGδ (G k)) ∧ A = ⋃ k : ℕ, G k)) :
    ¬ (∃ H : ℕ → Set Y, (∀ k : ℕ, IsGδ (H k)) ∧ S = ⋃ k : ℕ, H k) :=
  fun hS ↦ hA (exists_isGδ_iUnion_of_homeomorph e.symm
    (exists_isGδ_iUnion_of_isClosed_subtype hBS hB hS))

end GDeltaSigmaInvariance

section Witness

-- Non-vacuity witness on `ℝ`: `A = range ((↑) : ℚ → ℝ) \ {0}` is a non-$G_\delta$ countable union
-- of $G_\delta$ subsets of `ℝ`, and transporting along the homeomorphism `x ↦ x⁻¹ + 1` onto
-- `B = range ((↑) : ℚ → ℝ) \ {1}` via `exists_isGδ_iUnion_of_homeomorph` witnesses that `B` is
-- likewise a countable union of $G_\delta$ subsets of `ℝ`.
example :
    (∃ G : ℕ → Set ℝ, (∀ k : ℕ, IsGδ (G k)) ∧
      range ((↑) : ℚ → ℝ) \ {(0 : ℝ)} = ⋃ k : ℕ, G k) ∧
    (∃ H : ℕ → Set ℝ, (∀ k : ℕ, IsGδ (H k)) ∧
      range ((↑) : ℚ → ℝ) \ {(1 : ℝ)} = ⋃ k : ℕ, H k) ∧
    ¬ IsGδ (range ((↑) : ℚ → ℝ) \ {(0 : ℝ)}) := by
  let A : Set ℝ := range ((↑) : ℚ → ℝ) \ {(0 : ℝ)}
  let B : Set ℝ := range ((↑) : ℚ → ℝ) \ {(1 : ℝ)}
  have hA_cnt : A.Countable := (countable_range ((↑) : ℚ → ℝ)).mono sdiff_subset
  have : Countable A := hA_cnt.to_subtype
  have : Nonempty A := ⟨⟨1, ⟨1, Rat.cast_one⟩, one_ne_zero⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat A
  have hA_gdelsig : ∃ G : ℕ → Set ℝ, (∀ k : ℕ, IsGδ (G k)) ∧ A = ⋃ k : ℕ, G k := by
    refine ⟨fun k ↦ {(f k : ℝ)}, fun _ ↦ isClosed_singleton.isGδ, ?_⟩
    ext x
    simp only [mem_iUnion, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ (f k).property⟩
    obtain ⟨k, hk⟩ := hf ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk.symm⟩
  have hto : ∀ x ∈ A, x⁻¹ + 1 ∈ B := by
    rintro _ ⟨⟨q, rfl⟩, hx0⟩
    refine ⟨⟨q⁻¹ + 1, by push_cast; rfl⟩, ?_⟩
    simp only [mem_singleton_iff, add_eq_right, inv_eq_zero]
    exact hx0
  have hinv : ∀ y ∈ B, (y - 1)⁻¹ ∈ A := by
    rintro _ ⟨⟨q, rfl⟩, hy1⟩
    refine ⟨⟨(q - 1)⁻¹, by push_cast; rfl⟩, ?_⟩
    simp only [mem_singleton_iff, inv_eq_zero, sub_eq_zero]
    exact hy1
  let e : A ≃ₜ B :=
    { toFun := fun a ↦ ⟨a.val⁻¹ + 1, hto a.val a.property⟩
      invFun := fun b ↦ ⟨(b.val - 1)⁻¹, hinv b.val b.property⟩
      left_inv := fun a ↦ Subtype.ext (by simp [add_sub_cancel_right, inv_inv])
      right_inv := fun b ↦ Subtype.ext (by simp [inv_inv, sub_add_cancel])
      continuous_toFun :=
        Continuous.subtype_mk
            ((continuous_subtypeVal.inv₀ fun a ↦ a.property.2).add continuous_const) _
      continuous_invFun :=
        Continuous.subtype_mk ((continuous_subtypeVal.sub continuous_const).inv₀
          fun b ↦ sub_ne_zero.2 b.property.2) _ }
  have hB_gdelsig : ∃ H : ℕ → Set ℝ, (∀ k : ℕ, IsGδ (H k)) ∧ B = ⋃ k : ℕ, H k :=
    exists_isGδ_iUnion_of_homeomorph e hA_gdelsig
  have hA_notGδ : ¬ IsGδ A := by
    intro hAGδ
    have hAd : Dense A := Dense.sdiff_singleton (Rat.denseRange_cast (𝕜 := ℝ)) 0
    have hA_res : A ∈ residual ℝ := residual_of_dense_Gδ hAGδ hAd
    have hqc_res : (range ((↑) : ℚ → ℝ))ᶜ ∈ residual ℝ := by
      have heq : (range ((↑) : ℚ → ℝ))ᶜ = ⋂ q : ℚ, {(q : ℝ)}ᶜ := by
        ext x
        simp [eq_comm]
      rw [heq]
      exact countable_iInter_mem.2 fun q ↦
        residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton (q : ℝ))
    obtain ⟨z, hzq, hzA⟩ := (dense_of_mem_residual (inter_mem hqc_res hA_res)).nonempty
    exact hzq hzA.1
  exact ⟨hA_gdelsig, hB_gdelsig, hA_notGδ⟩

end Witness

end PaperLib.Topology.Baire

end
