/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import PaperLib.Geometry.RealAlgebraic.Stereographic

import PaperLib.Algebra.Order.RealNullstellensatz

/-!
# Relative Zariski Topology, Products, and Zariski Irreducibility

This module develops coordinate-space products and the relative Zariski topology on arbitrary
subsets of affine coordinate spaces `σ → K` under standard Lean axioms:

1. **Product subsets of coordinate spaces** (`MvPolynomial.zariskiProd`,
   `MvPolynomial.zariskiProdHomeomorph`, `MvPolynomial.IsAlgebraicSet.zariskiProd`):
   identifies `Y × Z` inside `σ ⊕ τ → K` via `Equiv.sumArrowEquivProdArrow`.
2. **Relative Zariski topology and irreducibility** (`MvPolynomial.IsZariskiOpenIn`,
   `MvPolynomial.IsZariskiClosedIn`, `MvPolynomial.IsZariskiDenseIn`,
   `MvPolynomial.IsZariskiIrreducible`): lattice, transitivity, subspace-topology,
   Euclidean-openness, sum-of-squares, prime-ideal, and density characterizations, Zariski
   irreducibility of affine space `univ` over infinite fields, and `[Nontrivial]` separation
   witnesses.

## Main declarations

- `MvPolynomial.zariskiProd`, `MvPolynomial.zariskiProdHomeomorph`,
  `MvPolynomial.IsAlgebraicSet.zariskiProd`
- `MvPolynomial.IsZariskiOpenIn`, `MvPolynomial.IsZariskiClosedIn`,
  `MvPolynomial.IsZariskiDenseIn`, `MvPolynomial.IsZariskiIrreducible`
- `MvPolynomial.isZariskiOpenIn_iff_exists_isSumSq_eval_ne_zero`,
  `MvPolynomial.isZariskiIrreducible_iff_vanishingIdeal_isPrime`,
  `MvPolynomial.IsZariskiIrreducible.isZariskiDenseIn_of_isZariskiOpenIn`,
  `MvPolynomial.isZariskiIrreducible_univ`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace MvPolynomial

/-! ### 1. Product subsets of coordinate spaces -/

section Product

/-- The product of `Y : Set (σ → K)` and `Z : Set (τ → K)` embedded in `σ ⊕ τ → K` via
`Equiv.sumArrowEquivProdArrow`. -/
def zariskiProd {K σ τ : Type*} (Y : Set (σ → K)) (Z : Set (τ → K)) : Set (σ ⊕ τ → K) :=
  Equiv.sumArrowEquivProdArrow σ τ K ⁻¹' (Y ×ˢ Z)

/-- Explicit preimage definition of `MvPolynomial.zariskiProd`. -/
theorem zariskiProd_def {K σ τ : Type*} (Y : Set (σ → K)) (Z : Set (τ → K)) :
    zariskiProd Y Z = Equiv.sumArrowEquivProdArrow σ τ K ⁻¹' (Y ×ˢ Z) := rfl

/-- Membership characterization for `MvPolynomial.zariskiProd`. -/
@[simp, grind =]
theorem mem_zariskiProd_iff {K σ τ : Type*} {Y : Set (σ → K)} {Z : Set (τ → K)}
    {z : σ ⊕ τ → K} : z ∈ zariskiProd Y Z ↔ (z ∘ Sum.inl) ∈ Y ∧ (z ∘ Sum.inr) ∈ Z := Iff.rfl

/-- Membership characterization of `Sum.elim x y` in `MvPolynomial.zariskiProd`. -/
@[grind =]
theorem sumElim_mem_zariskiProd_iff {K σ τ : Type*} {Y : Set (σ → K)} {Z : Set (τ → K)}
    {x : σ → K} {y : τ → K} : Sum.elim x y ∈ zariskiProd Y Z ↔ x ∈ Y ∧ y ∈ Z := by
  simp [mem_zariskiProd_iff, Function.comp_def]

/-- Product with an empty left factor is empty. -/
@[simp]
theorem zariskiProd_empty_left {K σ τ : Type*} (Z : Set (τ → K)) :
    zariskiProd (∅ : Set (σ → K)) Z = ∅ := by ext z; simp

/-- Product with an empty right factor is empty. -/
@[simp]
theorem zariskiProd_empty_right {K σ τ : Type*} (Y : Set (σ → K)) :
    zariskiProd Y (∅ : Set (τ → K)) = ∅ := by ext z; simp

/-- Nonemptiness characterization for `MvPolynomial.zariskiProd`. -/
@[simp]
theorem zariskiProd_nonempty_iff {K σ τ : Type*} {Y : Set (σ → K)} {Z : Set (τ → K)} :
    (zariskiProd Y Z).Nonempty ↔ Y.Nonempty ∧ Z.Nonempty :=
  ⟨fun ⟨_, hz⟩ ↦ ⟨⟨_, hz.1⟩, ⟨_, hz.2⟩⟩,
    fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨Sum.elim x y, sumElim_mem_zariskiProd_iff.mpr ⟨hx, hy⟩⟩⟩

/-- The product `zariskiProd Y Z` of two algebraic sets is an algebraic set. -/
theorem IsAlgebraicSet.zariskiProd {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]
    {Y : Set (σ → K)} {Z : Set (τ → K)} (hY : IsAlgebraicSet k Y) (hZ : IsAlgebraicSet k Z) :
    IsAlgebraicSet k (MvPolynomial.zariskiProd Y Z) :=
  hY.preimage_sumArrowEquivProdArrow_prod hZ

/-- Canonical subspace homeomorphism between `zariskiProd Y Z` and `Y × Z`. -/
def zariskiProdHomeomorph {K σ τ : Type*} [TopologicalSpace K]
    (Y : Set (σ → K)) (Z : Set (τ → K)) : zariskiProd Y Z ≃ₜ Y × Z where
  toFun z :=
    (⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩,
      ⟨z.val ∘ Sum.inr, (mem_zariskiProd_iff.mp z.property).2⟩)
  invFun p := ⟨Sum.elim p.1.val p.2.val, sumElim_mem_zariskiProd_iff.mpr ⟨p.1.property,
      p.2.property⟩⟩
  left_inv _ := Subtype.ext (funext fun i ↦ by cases i <;> rfl)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
      exact (continuous_apply (Sum.inl i : σ ⊕ τ)).comp continuous_subtypeVal
    · refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
      exact (continuous_apply (Sum.inr i : σ ⊕ τ)).comp continuous_subtypeVal
  continuous_invFun := by
    refine (continuous_pi fun i ↦ ?_).subtype_mk _
    cases i with
    | inl a => exact (continuous_apply a).comp (continuous_subtypeVal.comp continuous_fst)
    | inr b => exact (continuous_apply b).comp (continuous_subtypeVal.comp continuous_snd)

/-- Forward evaluation of `MvPolynomial.zariskiProdHomeomorph`. -/
@[simp]
theorem zariskiProdHomeomorph_apply {K σ τ : Type*} [TopologicalSpace K]
    (Y : Set (σ → K)) (Z : Set (τ → K)) (z : zariskiProd Y Z) :
    zariskiProdHomeomorph Y Z z =
      (⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩,
        ⟨z.val ∘ Sum.inr, (mem_zariskiProd_iff.mp z.property).2⟩) := rfl

/-- Inverse evaluation of `MvPolynomial.zariskiProdHomeomorph`. -/
@[simp]
theorem zariskiProdHomeomorph_symm_apply {K σ τ : Type*} [TopologicalSpace K]
    (Y : Set (σ → K)) (Z : Set (τ → K)) (p : Y × Z) :
    (zariskiProdHomeomorph Y Z).symm p =
      ⟨Sum.elim p.1.val p.2.val, sumElim_mem_zariskiProd_iff.mpr ⟨p.1.property, p.2.property⟩⟩ :=
          rfl

end Product

/-! ### 2. Relative Zariski topology and irreducibility -/

section ZariskiTopology

variable {K σ : Type*} [Field K]

/-- A subset `U ⊆ σ → K` is *Zariski-open in `Y`* if `U = Y \ W` for some algebraic set `W`. -/
def IsZariskiOpenIn (U Y : Set (σ → K)) : Prop :=
  ∃ W : Set (σ → K), IsAlgebraicSet K W ∧ U = Y \ W

/-- Definitional equality for `MvPolynomial.IsZariskiOpenIn`. -/
theorem isZariskiOpenIn_def (U Y : Set (σ → K)) :
    IsZariskiOpenIn U Y = (∃ W : Set (σ → K), IsAlgebraicSet K W ∧ U = Y \ W) := rfl

/-- Equivalence characterization for `MvPolynomial.IsZariskiOpenIn`. -/
@[grind =]
theorem isZariskiOpenIn_iff {U Y : Set (σ → K)} :
    IsZariskiOpenIn U Y ↔ ∃ W : Set (σ → K), IsAlgebraicSet K W ∧ U = Y \ W := Iff.rfl

/-- Any subset Zariski-open in `Y` is a subset of `Y`. -/
theorem IsZariskiOpenIn.subset {U Y : Set (σ → K)} (hU : IsZariskiOpenIn U Y) : U ⊆ Y := by
  obtain ⟨_, _, rfl⟩ := hU; exact sdiff_subset

/-- Every set `Y` is Zariski-open in itself. -/
@[simp]
theorem isZariskiOpenIn_self (Y : Set (σ → K)) : IsZariskiOpenIn Y Y :=
  ⟨∅, isAlgebraicSet_empty, sdiff_empty.symm⟩

/-- The empty set is Zariski-open in every set `Y`. -/
@[simp]
theorem isZariskiOpenIn_empty (Y : Set (σ → K)) : IsZariskiOpenIn (∅ : Set (σ → K)) Y :=
  ⟨univ, isAlgebraicSet_univ, (sdiff_univ Y).symm⟩

/-- The intersection of two sets Zariski-open in `Y` is Zariski-open in `Y`. -/
theorem IsZariskiOpenIn.inter {U₁ U₂ Y : Set (σ → K)}
    (hU₁ : IsZariskiOpenIn U₁ Y) (hU₂ : IsZariskiOpenIn U₂ Y) : IsZariskiOpenIn (U₁ ∩ U₂) Y := by
  obtain ⟨W₁, hW₁, rfl⟩ := hU₁; obtain ⟨W₂, hW₂, rfl⟩ := hU₂
  exact ⟨W₁ ∪ W₂, hW₁.union hW₂, by ext y; simp; tauto⟩

/-- The union of two sets Zariski-open in `Y` is Zariski-open in `Y`. -/
theorem IsZariskiOpenIn.union {U₁ U₂ Y : Set (σ → K)}
    (hU₁ : IsZariskiOpenIn U₁ Y) (hU₂ : IsZariskiOpenIn U₂ Y) : IsZariskiOpenIn (U₁ ∪ U₂) Y := by
  obtain ⟨W₁, hW₁, rfl⟩ := hU₁; obtain ⟨W₂, hW₂, rfl⟩ := hU₂
  exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, by ext y; simp; tauto⟩

/-- An arbitrary indexed union of sets Zariski-open in `Y` is Zariski-open in `Y`. -/
theorem IsZariskiOpenIn.iUnion {ι : Sort*} {U : ι → Set (σ → K)} {Y : Set (σ → K)}
    (hU : ∀ i, IsZariskiOpenIn (U i) Y) : IsZariskiOpenIn (⋃ i, U i) Y := by
  choose W hW hUeq using hU
  exact ⟨⋂ i, W i, IsAlgebraicSet.iInter hW, by ext y; simp [hUeq, mem_iUnion]⟩

/-- A set-indexed union of sets Zariski-open in `Y` is Zariski-open in `Y`. -/
theorem IsZariskiOpenIn.biUnion {ι : Type*} {A : Set ι} {U : ι → Set (σ → K)} {Y : Set (σ → K)}
    (hU : ∀ i ∈ A, IsZariskiOpenIn (U i) Y) : IsZariskiOpenIn (⋃ i ∈ A, U i) Y := by
  rw [biUnion_eq_iUnion]; exact IsZariskiOpenIn.iUnion fun i ↦ hU i.val i.property

/-- Transitivity of relative Zariski openness. -/
theorem IsZariskiOpenIn.trans {V U Y : Set (σ → K)}
    (hVU : IsZariskiOpenIn V U) (hUY : IsZariskiOpenIn U Y) : IsZariskiOpenIn V Y := by
  obtain ⟨W₁, hW₁, rfl⟩ := hUY; obtain ⟨W₂, hW₂, rfl⟩ := hVU
  exact ⟨W₁ ∪ W₂, hW₁.union hW₂, sdiff_sdiff⟩

/-- Restricting a set Zariski-open in `Y` to a subset `Z ⊆ Y` yields a set Zariski-open in `Z`. -/
theorem IsZariskiOpenIn.mono_inter {U Y Z : Set (σ → K)}
    (hU : IsZariskiOpenIn U Y) (hZY : Z ⊆ Y) : IsZariskiOpenIn (Z ∩ U) Z := by
  obtain ⟨W, hW, rfl⟩ := hU
  refine ⟨W, hW, ?_⟩
  ext z
  exact ⟨fun ⟨hzZ, _, hzW⟩ ↦ ⟨hzZ, hzW⟩, fun ⟨hzZ, hzW⟩ ↦ ⟨hzZ, hZY hzZ, hzW⟩⟩

/-- Relative Zariski openness as intersection with an open set of `zariskiTopology K σ`. -/
theorem isZariskiOpenIn_iff_exists_isOpen_zariskiTopology {U Y : Set (σ → K)} :
    IsZariskiOpenIn U Y ↔
      ∃ Ω : Set (σ → K), @IsOpen (σ → K) (zariskiTopology K σ) Ω ∧ U = Y ∩ Ω := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨Wᶜ, isOpen_zariskiTopology_iff.mpr (by simpa), sdiff_eq⟩
  · rintro ⟨Ω, hΩ, rfl⟩
    exact ⟨Ωᶜ, isOpen_zariskiTopology_iff.mp hΩ, Set.sdiff_compl.symm⟩

/-- Relative Zariski openness in `Y` agrees with openness in the subspace topology on `Y` induced
by `zariskiTopology K σ`. -/
theorem isZariskiOpenIn_iff_isOpen_zariskiTopology {U Y : Set (σ → K)} :
    IsZariskiOpenIn U Y ↔
      U ⊆ Y ∧ @IsOpen Y (TopologicalSpace.induced Subtype.val (zariskiTopology K σ))
        ((Subtype.val : Y → (σ → K)) ⁻¹' U) := by
  let _ : TopologicalSpace (σ → K) := zariskiTopology K σ
  rw [isZariskiOpenIn_iff_exists_isOpen_zariskiTopology]
  refine ⟨?_, fun ⟨hUY, hopen⟩ ↦ ?_⟩
  · rintro ⟨Ω, hΩ, rfl⟩
    exact ⟨inter_subset_left, isOpen_induced_iff.mpr ⟨Ω, hΩ, by ext ⟨y, _⟩; simp⟩⟩
  · obtain ⟨Ω, hΩ, hpre⟩ := isOpen_induced_iff.mp hopen
    refine ⟨Ω, hΩ, ?_⟩
    ext y
    refine ⟨fun hyU ↦ ⟨hUY hyU, ?_⟩, fun ⟨hyY, hyΩ⟩ ↦ ?_⟩
    · exact show (⟨y, hUY hyU⟩ : Y) ∈ (Subtype.val : Y → (σ → K)) ⁻¹' Ω from hpre.symm ▸ hyU
    · exact show (⟨y, hyY⟩ : Y) ∈ (Subtype.val : Y → (σ → K)) ⁻¹' U from hpre ▸ hyΩ

/-- On `univ`, relative Zariski openness coincides with openness in `zariskiTopology K σ`. -/
theorem isZariskiOpenIn_univ_iff {U : Set (σ → K)} :
    IsZariskiOpenIn U univ ↔ @IsOpen (σ → K) (zariskiTopology K σ) U := by
  rw [isZariskiOpenIn_iff_exists_isOpen_zariskiTopology]
  exact ⟨fun ⟨Ω, hΩ, hU⟩ ↦ by rwa [hU, univ_inter], fun hU ↦ ⟨U, hU, (univ_inter U).symm⟩⟩

/-- Over a `T1` topological ring, every set Zariski-open in `Y` is the intersection of `Y` with
an ambient Euclidean-open set. -/
theorem IsZariskiOpenIn.exists_isOpen_inter [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    {U Y : Set (σ → K)} (hU : IsZariskiOpenIn U Y) : ∃ Ω : Set (σ → K), IsOpen Ω ∧ U = Y ∩ Ω := by
  obtain ⟨W, hW, rfl⟩ := hU; exact ⟨Wᶜ, hW.isClosed.isOpen_compl, sdiff_eq⟩

/-- Over a `T1` topological ring, the preimage of a set Zariski-open in `Y` under `Subtype.val`
is open in the Euclidean subspace topology on `Y`. -/
theorem IsZariskiOpenIn.isOpen_preimage_val [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    {U Y : Set (σ → K)} (hU : IsZariskiOpenIn U Y) :
    IsOpen ((Subtype.val : Y → (σ → K)) ⁻¹' U) := by
  obtain ⟨Ω, hΩ, rfl⟩ := hU.exists_isOpen_inter
  have hpre : (Subtype.val : Y → (σ → K)) ⁻¹' (Y ∩ Ω) = Subtype.val ⁻¹' Ω := by
    ext ⟨y, _⟩; simp
  rw [hpre]; exact hΩ.preimage continuous_subtypeVal

/-- A subset `Z ⊆ σ → K` is *Zariski-closed in `Y`* if `Z ⊆ Y` and `Y \ Z` is Zariski-open in
`Y`. -/
def IsZariskiClosedIn (Z Y : Set (σ → K)) : Prop := Z ⊆ Y ∧ IsZariskiOpenIn (Y \ Z) Y

/-- Definitional equality for `MvPolynomial.IsZariskiClosedIn`. -/
theorem isZariskiClosedIn_def (Z Y : Set (σ → K)) :
    IsZariskiClosedIn Z Y = (Z ⊆ Y ∧ IsZariskiOpenIn (Y \ Z) Y) := rfl

/-- A subset `Z` is Zariski-closed in `Y` iff `Z = Y ∩ W` for an algebraic set `W`. -/
theorem isZariskiClosedIn_iff_exists_isAlgebraicSet {Z Y : Set (σ → K)} :
    IsZariskiClosedIn Z Y ↔ ∃ W : Set (σ → K), IsAlgebraicSet K W ∧ Z = Y ∩ W := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hZY, W, hW, hdiff⟩
    refine ⟨W, hW, ?_⟩
    ext y
    have hy := congrArg (y ∈ ·) hdiff
    simp only [Set.mem_sdiff, eq_iff_iff] at hy
    exact ⟨fun hyZ ↦ ⟨hZY hyZ, by_contra fun hyW ↦ (hy.mpr ⟨hZY hyZ, hyW⟩).2 hyZ⟩,
      fun ⟨hyY, hyW⟩ ↦ by_contra fun hyZ ↦ (hy.mp ⟨hyY, hyZ⟩).2 hyW⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨inter_subset_left, W, hW, by ext y; simp⟩

/-- When `Y` is an algebraic set, `Z` is Zariski-closed in `Y` iff `Z ⊆ Y` and `Z` is an
algebraic set. -/
theorem IsAlgebraicSet.isZariskiClosedIn_iff {Z Y : Set (σ → K)} (hY : IsAlgebraicSet K Y) :
    IsZariskiClosedIn Z Y ↔ Z ⊆ Y ∧ IsAlgebraicSet K Z := by
  rw [isZariskiClosedIn_iff_exists_isAlgebraicSet]
  refine ⟨?_, fun ⟨hZY, hZ⟩ ↦ ⟨Z, hZ, (inter_eq_right.mpr hZY).symm⟩⟩
  rintro ⟨W, hW, rfl⟩
  exact ⟨inter_subset_left, hY.inter hW⟩

/-- Any subset Zariski-closed in `Y` is a subset of `Y`. -/
theorem IsZariskiClosedIn.subset {Z Y : Set (σ → K)} (hZ : IsZariskiClosedIn Z Y) : Z ⊆ Y := hZ.1

/-- Every set `Y` is Zariski-closed in itself. -/
@[simp]
theorem isZariskiClosedIn_self (Y : Set (σ → K)) : IsZariskiClosedIn Y Y :=
  ⟨Subset.rfl, by simp⟩

/-- The empty set is Zariski-closed in every set `Y`. -/
@[simp]
theorem isZariskiClosedIn_empty (Y : Set (σ → K)) : IsZariskiClosedIn (∅ : Set (σ → K)) Y :=
  ⟨empty_subset Y, by simp⟩

/-- The intersection of two sets Zariski-closed in `Y` is Zariski-closed in `Y`. -/
theorem IsZariskiClosedIn.inter {Z₁ Z₂ Y : Set (σ → K)}
    (hZ₁ : IsZariskiClosedIn Z₁ Y) (hZ₂ : IsZariskiClosedIn Z₂ Y) :
    IsZariskiClosedIn (Z₁ ∩ Z₂) Y :=
  ⟨inter_subset_left.trans hZ₁.subset, by rw [sdiff_inter]; exact hZ₁.2.union hZ₂.2⟩

/-- The union of two sets Zariski-closed in `Y` is Zariski-closed in `Y`. -/
theorem IsZariskiClosedIn.union {Z₁ Z₂ Y : Set (σ → K)}
    (hZ₁ : IsZariskiClosedIn Z₁ Y) (hZ₂ : IsZariskiClosedIn Z₂ Y) :
    IsZariskiClosedIn (Z₁ ∪ Z₂) Y := by
  refine ⟨union_subset hZ₁.subset hZ₂.subset, ?_⟩
  have h : Y \ (Z₁ ∪ Z₂) = (Y \ Z₁) ∩ (Y \ Z₂) := by ext y; simp; tauto
  rw [h]
  exact hZ₁.2.inter hZ₂.2

/-- The complement in `Y` of a Zariski-open subset is Zariski-closed in `Y`. -/
theorem IsZariskiOpenIn.isZariskiClosedIn_sdiff {U Y : Set (σ → K)} (hU : IsZariskiOpenIn U Y) :
    IsZariskiClosedIn (Y \ U) Y :=
  ⟨sdiff_subset, by rwa [sdiff_sdiff_right, sdiff_self, empty_union, inter_eq_right.mpr hU.subset]⟩

/-- The complement in `Y` of a Zariski-closed subset is Zariski-open in `Y`. -/
theorem IsZariskiClosedIn.isZariskiOpenIn_sdiff {Z Y : Set (σ → K)} (hZ : IsZariskiClosedIn Z Y) :
    IsZariskiOpenIn (Y \ Z) Y := hZ.2

/-- A subset `U ⊆ σ → K` is *Zariski-dense in `Y`* if `U ⊆ Y` and `Y ⊆ zariskiClosure K U`. -/
def IsZariskiDenseIn (U Y : Set (σ → K)) : Prop := U ⊆ Y ∧ Y ⊆ zariskiClosure K U

/-- Definitional equality for `MvPolynomial.IsZariskiDenseIn`. -/
theorem isZariskiDenseIn_def (U Y : Set (σ → K)) :
    IsZariskiDenseIn U Y = (U ⊆ Y ∧ Y ⊆ zariskiClosure K U) := rfl

/-- Any subset Zariski-dense in `Y` is a subset of `Y`. -/
theorem IsZariskiDenseIn.subset {U Y : Set (σ → K)} (hUY : IsZariskiDenseIn U Y) : U ⊆ Y := hUY.1

/-- Every set is Zariski-dense in itself. -/
@[simp]
theorem isZariskiDenseIn_self (Y : Set (σ → K)) : IsZariskiDenseIn Y Y :=
  ⟨Subset.rfl, subset_zariskiClosure Y⟩

/-- A Zariski-dense subset `U` of `Y` is nonempty iff `Y` is nonempty. -/
theorem IsZariskiDenseIn.nonempty_iff {U Y : Set (σ → K)} (hUY : IsZariskiDenseIn U Y) :
    U.Nonempty ↔ Y.Nonempty := by
  refine ⟨fun hU ↦ hU.mono hUY.subset, fun ⟨y, hy⟩ ↦ ?_⟩
  by_contra hU
  have hcl := hUY.2
  rw [not_nonempty_iff_eq_empty.mp hU, zariskiClosure_empty] at hcl
  exact hcl hy

/-- Ideal characterization of Zariski density: `U` is Zariski-dense in `Y` iff `U ⊆ Y` and
`vanishingIdeal K U ≤ vanishingIdeal K Y`. -/
theorem isZariskiDenseIn_iff_vanishingIdeal {U Y : Set (σ → K)} :
    IsZariskiDenseIn U Y ↔ U ⊆ Y ∧ vanishingIdeal K U ≤ vanishingIdeal K Y := by
  rw [isZariskiDenseIn_def, zariskiClosure_def, le_zeroLocus_iff_le_vanishingIdeal]

/-- A Zariski-dense subset `U` of `Y` has the same vanishing ideal as `Y`. -/
theorem IsZariskiDenseIn.vanishingIdeal_eq {U Y : Set (σ → K)} (hUY : IsZariskiDenseIn U Y) :
    vanishingIdeal K U = vanishingIdeal K Y :=
  le_antisymm (isZariskiDenseIn_iff_vanishingIdeal.mp hUY).2 (vanishingIdeal_anti_mono hUY.subset)

/-- Topological characterization of Zariski density: `U` is Zariski-dense in `Y` iff `U ⊆ Y` and
every nonempty Zariski-open subset of `Y` meets `U`. -/
theorem isZariskiDenseIn_iff_forall_zariskiOpenIn_nonempty {U Y : Set (σ → K)} :
    IsZariskiDenseIn U Y ↔
      U ⊆ Y ∧ ∀ V : Set (σ → K), IsZariskiOpenIn V Y → V.Nonempty → (V ∩ U).Nonempty := by
  refine ⟨fun ⟨hUY, hcl⟩ ↦ ⟨hUY, fun V ⟨W, hW, hV⟩ ⟨y, hyV⟩ ↦ ?_⟩, fun ⟨hUY, hmeet⟩ ↦ ⟨hUY, ?_⟩⟩
  · by_contra hdisj
    have hUW : U ⊆ W := fun u huU ↦ by_contra fun huW ↦ hdisj ⟨u, hV ▸ ⟨hUY huU, huW⟩, huU⟩
    exact (hV ▸ hyV).2 (hW.zariskiClosure_eq ▸ zariskiClosure_mono hUW (hcl (hV ▸ hyV).1))
  · intro y hyY
    by_contra hycl
    obtain ⟨u, ⟨_, hucl⟩, huU⟩ := hmeet _
      ⟨zariskiClosure K U, isAlgebraicSet_zariskiClosure U, rfl⟩ ⟨y, hyY, hycl⟩
    exact hucl (subset_zariskiClosure U huU)

/-- Transitivity of Zariski density. -/
theorem IsZariskiDenseIn.trans {V U Y : Set (σ → K)}
    (hVU : IsZariskiDenseIn V U) (hUY : IsZariskiDenseIn U Y) : IsZariskiDenseIn V Y :=
  ⟨hVU.1.trans hUY.1,
    hUY.2.trans ((zariskiClosure_mono hVU.2).trans (zariskiClosure_idem V).subset)⟩

/-- A subset `Y ⊆ σ → K` is *Zariski-irreducible* if it is nonempty and cannot be covered by two
algebraic sets neither of which contains `Y`. -/
def IsZariskiIrreducible (Y : Set (σ → K)) : Prop :=
  Y.Nonempty ∧ ∀ W₁ W₂ : Set (σ → K),
    IsAlgebraicSet K W₁ → IsAlgebraicSet K W₂ → Y ⊆ W₁ ∪ W₂ → Y ⊆ W₁ ∨ Y ⊆ W₂

/-- Definitional equality for `MvPolynomial.IsZariskiIrreducible`. -/
theorem isZariskiIrreducible_def (Y : Set (σ → K)) :
    IsZariskiIrreducible Y =
      (Y.Nonempty ∧ ∀ W₁ W₂ : Set (σ → K),
        IsAlgebraicSet K W₁ → IsAlgebraicSet K W₂ → Y ⊆ W₁ ∪ W₂ → Y ⊆ W₁ ∨ Y ⊆ W₂) := rfl

/-- Every Zariski-irreducible set is nonempty. -/
theorem IsZariskiIrreducible.nonempty {Y : Set (σ → K)} (hY : IsZariskiIrreducible Y) :
    Y.Nonempty := hY.1

/-- `IsZariskiIrreducible Y` coincides with topological irreducibility of `Y` in
`zariskiTopology K σ`. -/
theorem isZariskiIrreducible_iff_isIrreducible_zariskiTopology {Y : Set (σ → K)} :
    IsZariskiIrreducible Y ↔ @IsIrreducible (σ → K) (zariskiTopology K σ) Y := by
  let _ : TopologicalSpace (σ → K) := zariskiTopology K σ
  rw [IsZariskiIrreducible, IsIrreducible, isPreirreducible_iff_isClosed_union_isClosed]
  simp only [isClosed_iff_isAlgebraicSet]

/-- Prime-ideal criterion: `Y` is Zariski-irreducible iff `vanishingIdeal K Y` is prime. -/
theorem isZariskiIrreducible_iff_vanishingIdeal_isPrime {Y : Set (σ → K)} :
    IsZariskiIrreducible Y ↔ (vanishingIdeal K Y).IsPrime := by
  refine ⟨fun ⟨⟨y₀, hy₀⟩, hY⟩ ↦ ⟨fun htop ↦ ?_, fun {p q} hpq ↦ ?_⟩, fun hP ↦ ⟨?_, ?_⟩⟩
  · have h1 : (1 : MvPolynomial σ K) ∈ vanishingIdeal K Y := htop ▸ Submodule.mem_top
    have h0 := mem_vanishingIdeal_iff.mp h1 y₀ hy₀
    rw [map_one] at h0
    exact one_ne_zero h0
  · have hsub : Y ⊆ zeroLocus K (Ideal.span {p}) ∪ zeroLocus K (Ideal.span {q}) := by
      intro y hy
      have hev : eval y (p * q) = 0 := by simpa using mem_vanishingIdeal_iff.mp hpq y hy
      rw [map_mul, mul_eq_zero] at hev
      exact hev.elim (fun hp ↦ Or.inl (by simp [zeroLocus_span, hp]))
        (fun hq ↦ Or.inr (by simp [zeroLocus_span, hq]))
    rcases hY _ _ (IsAlgebraicSet.zeroLocus _) (IsAlgebraicSet.zeroLocus _) hsub with h1 | h2
    · exact Or.inl (mem_vanishingIdeal_iff.mpr fun y hy ↦ by
        simpa using mem_zeroLocus_iff.mp (h1 hy) p (Ideal.subset_span (mem_singleton p)))
    · exact Or.inr (mem_vanishingIdeal_iff.mpr fun y hy ↦ by
        simpa using mem_zeroLocus_iff.mp (h2 hy) q (Ideal.subset_span (mem_singleton q)))
  · by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, vanishingIdeal_empty] at hP
    exact hP.ne_top rfl
  · intro W₁ W₂ ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ hsub
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨p, hpI₁, hpV⟩ := not_le_iff_exists_mem_notMem.mp
      (fun hle ↦ hnot.1 (hI₁ ▸ le_zeroLocus_iff_le_vanishingIdeal.mpr hle))
    obtain ⟨q, hqI₂, hqV⟩ := not_le_iff_exists_mem_notMem.mp
      (fun hle ↦ hnot.2 (hI₂ ▸ le_zeroLocus_iff_le_vanishingIdeal.mpr hle))
    obtain ⟨y, hyY, hy0⟩ := by
      simpa [mem_vanishingIdeal_iff] using
        (fun hpq ↦ (hP.mem_or_mem hpq).elim hpV hqV : p * q ∉ vanishingIdeal K Y)
    rcases hsub hyY with hy1 | hy2
    · have hp0 : aeval y p = 0 := mem_zeroLocus_iff.mp (hI₁ ▸ hy1) p hpI₁
      rw [aeval_eq_eval] at hp0
      exact hy0.1 hp0
    · have hq0 : aeval y q = 0 := mem_zeroLocus_iff.mp (hI₂ ▸ hy2) q hqI₂
      rw [aeval_eq_eval] at hq0
      exact hy0.2 hq0

/-- A set is Zariski-irreducible iff its Zariski closure is Zariski-irreducible. -/
@[simp]
theorem isZariskiIrreducible_zariskiClosure_iff {Y : Set (σ → K)} :
    IsZariskiIrreducible (zariskiClosure K Y) ↔ IsZariskiIrreducible Y := by
  simp only [isZariskiIrreducible_iff_vanishingIdeal_isPrime, vanishingIdeal_zariskiClosure]

/-- Every nonempty Zariski-open subset of a Zariski-irreducible set `Y` is Zariski-dense in
`Y`. -/
theorem IsZariskiIrreducible.isZariskiDenseIn_of_isZariskiOpenIn {U Y : Set (σ → K)}
    (hY : IsZariskiIrreducible Y) (hU : IsZariskiOpenIn U Y) (hUne : U.Nonempty) :
    IsZariskiDenseIn U Y := by
  refine ⟨hU.subset, ?_⟩
  obtain ⟨W, hW, rfl⟩ := hU
  have hcov : Y ⊆ W ∪ zariskiClosure K (Y \ W) := fun y hy ↦
    by_cases (fun hyW ↦ Or.inl hyW) fun hyW ↦ Or.inr (subset_zariskiClosure _ ⟨hy, hyW⟩)
  rcases hY.2 W (zariskiClosure K (Y \ W)) hW (isAlgebraicSet_zariskiClosure _) hcov with
    hsub | hsub
  · exfalso; obtain ⟨u, huY, huW⟩ := hUne; exact huW (hsub huY)
  · exact hsub

/-- A Zariski-dense subset of `Y` is Zariski-irreducible iff `Y` is Zariski-irreducible. -/
theorem IsZariskiDenseIn.isZariskiIrreducible_iff {U Y : Set (σ → K)} (hUY : IsZariskiDenseIn U Y) :
    IsZariskiIrreducible U ↔ IsZariskiIrreducible Y := by
  simp only [isZariskiIrreducible_iff_vanishingIdeal_isPrime, hUY.vanishingIdeal_eq]

/-- Every nonempty Zariski-open subset of a Zariski-irreducible set is Zariski-irreducible. -/
theorem IsZariskiIrreducible.isZariskiIrreducible_of_isZariskiOpenIn {U Y : Set (σ → K)}
    (hY : IsZariskiIrreducible Y) (hU : IsZariskiOpenIn U Y) (hUne : U.Nonempty) :
    IsZariskiIrreducible U :=
  (hY.isZariskiDenseIn_of_isZariskiOpenIn hU hUne).isZariskiIrreducible_iff.mpr hY

/-- Two nonempty Zariski-open subsets of a Zariski-irreducible set have nonempty intersection. -/
theorem IsZariskiIrreducible.inter_nonempty {U V Y : Set (σ → K)} (hY : IsZariskiIrreducible Y)
    (hU : IsZariskiOpenIn U Y) (hV : IsZariskiOpenIn V Y) (hUne : U.Nonempty)
    (hVne : V.Nonempty) : (U ∩ V).Nonempty :=
  (isZariskiDenseIn_iff_forall_zariskiOpenIn_nonempty.mp
    (hY.isZariskiDenseIn_of_isZariskiOpenIn hV hVne)).2 U hU hUne

/-- Over any infinite field `K`, the whole affine space `univ : Set (σ → K)` is
Zariski-irreducible. -/
theorem isZariskiIrreducible_univ [Infinite K] : IsZariskiIrreducible (univ : Set (σ → K)) := by
  rw [isZariskiIrreducible_iff_vanishingIdeal_isPrime]
  have hpi : (univ : Set (σ → K)) = univ.pi fun _ : σ ↦ (univ : Set K) := by ext x; simp
  rw [hpi, vanishingIdeal_pi_eq_bot (k := K) (K := K) fun _ ↦ infinite_univ]
  exact ⟨by simp, fun {a b} h ↦ by simpa [mul_eq_zero] using h⟩

end ZariskiTopology

section OrderedZariskiOpen

/-- Over a linearly ordered field with finitely many coordinates, `U` is Zariski-open in `Y` iff
`U` is the nonvanishing locus in `Y` of a single sum-of-squares polynomial. -/
theorem isZariskiOpenIn_iff_exists_isSumSq_eval_ne_zero {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] {U Y : Set (σ → R)} :
    IsZariskiOpenIn U Y ↔ ∃ P : MvPolynomial σ R, IsSumSq P ∧ U = {y ∈ Y | eval y P ≠ 0} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨P, hPss, rfl⟩ := isAlgebraicSet_iff_exists_isSumSq_eval_eq_zero.mp hW
    exact ⟨P, hPss, by ext y; simp⟩
  · rintro ⟨P, _, rfl⟩
    exact ⟨{x : σ → R | eval x P = 0},
      isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨P, rfl⟩, by ext y; simp⟩

/-- Over a linearly ordered field with finitely many coordinates, `U` is Zariski-open in `Y` iff
`U = {y ∈ Y | eval y P ≠ 0}` for a single polynomial `P`. -/
theorem isZariskiOpenIn_iff_exists_eval_ne_zero {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Finite σ] {U Y : Set (σ → R)} :
    IsZariskiOpenIn U Y ↔ ∃ P : MvPolynomial σ R, U = {y ∈ Y | eval y P ≠ 0} :=
  ⟨fun hU ↦ let ⟨P, _, hP⟩ := isZariskiOpenIn_iff_exists_isSumSq_eval_ne_zero.mp hU; ⟨P, hP⟩,
    fun ⟨P, hP⟩ ↦ ⟨{x : σ → R | eval x P = 0},
      isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨P, rfl⟩, hP.trans (by ext y; simp)⟩⟩

end OrderedZariskiOpen

section ZariskiWitnesses

/-- Positive `[Nontrivial]` witness for `IsZariskiOpenIn`: `{0}ᶜ` is Zariski-open in `univ` on
`Fin 1 → ℝ`. -/
theorem isZariskiOpenIn_compl_singleton_zero_fin_one :
    IsZariskiOpenIn ({(0 : Fin 1 → ℝ)}ᶜ) (univ : Set (Fin 1 → ℝ)) :=
  ⟨{0}, isAlgebraicSet_singleton 0, by ext x; simp⟩

/-- Positive `[Nontrivial]` witness for `IsZariskiClosedIn`: `{0}` is Zariski-closed in `univ`
on `Fin 1 → ℝ`. -/
theorem isZariskiClosedIn_singleton_zero_fin_one :
    IsZariskiClosedIn ({(0 : Fin 1 → ℝ)}) (univ : Set (Fin 1 → ℝ)) :=
  (isAlgebraicSet_univ (K := ℝ) (σ := Fin 1)).isZariskiClosedIn_iff.mpr
    ⟨subset_univ _, isAlgebraicSet_singleton 0⟩

/-- Positive `[Nontrivial]` witness for `IsZariskiDenseIn`: `{0}ᶜ` is Zariski-dense in `univ`
on `Fin 1 → ℝ`. -/
theorem isZariskiDenseIn_compl_singleton_zero_fin_one :
    IsZariskiDenseIn ({(0 : Fin 1 → ℝ)}ᶜ) (univ : Set (Fin 1 → ℝ)) :=
  isZariskiIrreducible_univ.isZariskiDenseIn_of_isZariskiOpenIn
    isZariskiOpenIn_compl_singleton_zero_fin_one
    ⟨1, fun h ↦ one_ne_zero (congrFun (mem_singleton_iff.mp h) 0)⟩

/-- Negative `[Nontrivial]` witness for `IsZariskiClosedIn`: on `Fin 1 → ℝ`, `{z | 0 ≤ z 0}` is
not Zariski-closed in `univ`. -/
theorem not_isZariskiClosedIn_setOf_nonneg_fin_one :
    ¬ IsZariskiClosedIn {z : Fin 1 → ℝ | 0 ≤ z 0} (univ : Set (Fin 1 → ℝ)) := by
  rw [(isAlgebraicSet_univ (K := ℝ) (σ := Fin 1)).isZariskiClosedIn_iff]
  rintro ⟨_, h⟩
  exact not_isAlgebraicSet_setOf_nonneg_fin_one ℝ h

/-- Negative `[Nontrivial]` witness for `IsZariskiOpenIn`: on `Fin 1 → ℝ`, `{z | 0 ≤ z 0}` is not
Zariski-open in `univ`. -/
theorem not_isZariskiOpenIn_setOf_nonneg_fin_one :
    ¬ IsZariskiOpenIn {z : Fin 1 → ℝ | 0 ≤ z 0} (univ : Set (Fin 1 → ℝ)) := by
  intro hopen
  have hdiff : (univ : Set (Fin 1 → ℝ)) \ {z : Fin 1 → ℝ | 0 ≤ z 0} =
      {z : Fin 1 → ℝ | z 0 < 0} := by ext z; simp [not_le]
  have hzc := hopen.isZariskiClosedIn_sdiff
  rw [hdiff, (isAlgebraicSet_univ (K := ℝ) (σ := Fin 1)).isZariskiClosedIn_iff] at hzc
  have hpi : {z : Fin 1 → ℝ | z 0 < 0} = univ.pi fun _ : Fin 1 ↦ Iio (0 : ℝ) := by
    ext z; simp [Fin.forall_fin_one]
  have hcl_eq : zariskiClosure ℝ {z : Fin 1 → ℝ | z 0 < 0} = univ := by
    rw [hpi]; exact zariskiClosure_pi_eq_univ fun _ ↦ Iio_infinite 0
  rw [hzc.2.zariskiClosure_eq] at hcl_eq
  have hmem : (0 : Fin 1 → ℝ) ∈ {z : Fin 1 → ℝ | z 0 < 0} := hcl_eq ▸ mem_univ 0
  simp at hmem

/-- Negative `[Nontrivial]` witness for `IsZariskiDenseIn`: on `Fin 1 → ℝ`, `{0}` is not
Zariski-dense in `univ`. -/
theorem not_isZariskiDenseIn_singleton_fin_one :
    ¬ IsZariskiDenseIn ({0} : Set (Fin 1 → ℝ)) (univ : Set (Fin 1 → ℝ)) := by
  intro h
  have hcl := h.2
  rw [(isAlgebraicSet_singleton (0 : Fin 1 → ℝ)).zariskiClosure_eq] at hcl
  exact one_ne_zero (congrFun (mem_singleton_iff.mp (hcl (mem_univ 1))) 0)

/-- Negative `[Nontrivial]` witness for `IsZariskiIrreducible`: `TauCeti.unitSphereLocus 0` is
not Zariski-irreducible. -/
theorem not_isZariskiIrreducible_unitSphereLocus_zero :
    ¬ IsZariskiIrreducible (TauCeti.unitSphereLocus 0) := by
  intro h
  let a : Fin 1 → ℝ := fun _ ↦ -1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  have hcov : TauCeti.unitSphereLocus 0 ⊆ ({a} : Set (Fin 1 → ℝ)) ∪ {b} := fun z hz ↦ by
    rcases (by simpa [TauCeti.mem_unitSphereLocus_iff] using hz : z 0 = 1 ∨ z 0 = -1) with
      h1 | h1
    · exact Or.inr (mem_singleton_iff.mpr (funext fun i ↦ by rw [Fin.eq_zero i]; exact h1))
    · exact Or.inl (mem_singleton_iff.mpr (funext fun i ↦ by rw [Fin.eq_zero i]; exact h1))
  rcases h.2 {a} {b} (isAlgebraicSet_singleton a) (isAlgebraicSet_singleton b) hcov with ha | hb
  · have hbmem : b ∈ ({a} : Set (Fin 1 → ℝ)) :=
      ha (by simp [TauCeti.mem_unitSphereLocus_iff, b])
    have heq := congrFun (mem_singleton_iff.mp hbmem) 0
    norm_num [a, b] at heq
  · have hamem : a ∈ ({b} : Set (Fin 1 → ℝ)) :=
      hb (by simp [TauCeti.mem_unitSphereLocus_iff, a])
    have heq := congrFun (mem_singleton_iff.mp hamem) 0
    norm_num [a, b] at heq

end ZariskiWitnesses

end MvPolynomial
