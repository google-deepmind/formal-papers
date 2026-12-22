/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Dominant Coordinate Projections and Generic Fiber Degree for Affine Varieties

For an irreducible Zariski-closed affine variety `V ⊆ Fin n → K` over an algebraically closed
field `K`, this module establishes existence of dominant `d`-coordinate projections and defines
their generic fiber degree under standard Lean axioms:

1. **Exact coordinate-ring Krull dimension and dominant coordinate projections**: over any
   algebraically closed field `K`, a Zariski-closed subset `V ⊆ σ → K` has subspace Zariski Krull
   dimension equal to `ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V)`. When
   `V ⊆ Fin n → K` is also Zariski-irreducible of dimension `d`, selecting a transcendence basis
   among the coordinate functions yields an injective map `κ : Fin d → Fin n` whose coordinate
   projection `x ↦ (x ∘ κ)` is Zariski-dominant (`zariskiClosure = Set.univ`).
2. **Coordinate projection pullback and generic fiber degree**: the pullback
   `affineProjPullback V κ` embeds `MvPolynomial (Fin d) K` into the coordinate domain of `V` and
   induces a finite field extension of fraction fields of positive degree
   `m = affineProjDegree V κ`.

## Main declarations

* `AlgebraicGeometry.topologicalKrullDim_subspace_eq_ringKrullDim_quotient`: exact equality between
  Zariski subspace Krull dimension and coordinate-ring Krull dimension over algebraically closed
  fields.
* `AlgebraicGeometry.exists_injective_zariskiClosure_image_proj_eq_univ`: existence of a dominant
  `d`-coordinate projection `κ : Fin d → Fin n` for a `d`-dimensional Zariski-closed irreducible
  affine variety.
* `AlgebraicGeometry.affineProjPullback`, `AlgebraicGeometry.affineProjPullback_def`,
  `AlgebraicGeometry.affineProjPullback_X`, `AlgebraicGeometry.affineProjPullback_injective_iff`:
  coordinate projection pullback `K`-algebra homomorphism.
* `AlgebraicGeometry.affineProjDegree`,
  `AlgebraicGeometry.affineProjDegree_eq_finrank_fractionRing`,
  `AlgebraicGeometry.finiteDimensional_fractionRing_of_dominant`,
  `AlgebraicGeometry.affineProjDegree_pos`: generic fiber degree, finiteness of the fraction-field
  extension, and strict positivity for dominant projections.

## References

* Vahagn Aslanyan, *Complex solutions of polynomial equations on the unit circle*,
  arXiv:2409.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Order Set TopologicalSpace Topology
open scoped TensorProduct

namespace AlgebraicGeometry

/-! ### Coordinate-ring Krull dimension and dominant coordinate projections -/

section DominantProjection

private lemma isIrreducible_subtype_preimage_of_subset {K σ : Type*} [Field K]
    {V Z : Set (σ → K)} (hZV : Z ⊆ V)
    (hZ_irr : @IsIrreducible (σ → K) (affineZariskiTopology K σ) Z) :
    @IsIrreducible {x // x ∈ V} (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (Subtype.val ⁻¹' Z) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := hZ_irr.nonempty
    exact ⟨⟨z, hZV hz⟩, hz⟩
  · intro u₁ u₂ hu₁ hu₂ h1 h2
    obtain ⟨U₁, hU₁, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hu₁
    obtain ⟨U₂, hU₂, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hu₂
    obtain ⟨x₁, hx₁, hxU₁⟩ := h1
    obtain ⟨x₂, hx₂, hxU₂⟩ := h2
    obtain ⟨z, hzZ, hz1, hz2⟩ := hZ_irr.isPreirreducible U₁ U₂ hU₁ hU₂
      ⟨x₁.val, hx₁, hxU₁⟩ ⟨x₂.val, hx₂, hxU₂⟩
    exact ⟨⟨z, hZV hzZ⟩, hzZ, hz1, hz2⟩

/-- Over an algebraically closed field `K` and finite coordinate index `σ`, the Zariski subspace
Krull dimension of any Zariski-closed subset `V ⊆ σ → K` equals the ring Krull dimension of its
coordinate ring `MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V`. -/
theorem topologicalKrullDim_subspace_eq_ringKrullDim_quotient
    {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ] {V : Set (σ → K)}
    (hV : @IsClosed (σ → K) (affineZariskiTopology K σ) V) :
    @topologicalKrullDim {x // x ∈ V}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V) := by
  refine le_antisymm (topologicalKrullDim_subspace_le_ringKrullDim_quotient V) ?_
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let I : Ideal (MvPolynomial σ K) := MvPolynomial.vanishingIdeal K V
  have hzero_I : MvPolynomial.zeroLocus K I = V := by
    rw [← MvPolynomial.zariskiClosure_apply]
    exact isClosed_affineZariski_iff_zariskiClosure.1 hV
  let P_of (q : (PrimeSpectrum (MvPolynomial σ K ⧸ I))ᵒᵈ) : Ideal (MvPolynomial σ K) :=
    Ideal.comap (Ideal.Quotient.mk I) (OrderDual.ofDual q).asIdeal
  have hP_prime (q : (PrimeSpectrum (MvPolynomial σ K ⧸ I))ᵒᵈ) : (P_of q).IsPrime :=
    Ideal.IsPrime.comap (Ideal.Quotient.mk I)
  have hI_le (q : (PrimeSpectrum (MvPolynomial σ K ⧸ I))ᵒᵈ) : I ≤ P_of q := by
    intro p hp
    change Ideal.Quotient.mk I p ∈ (OrderDual.ofDual q).asIdeal
    rw [(Ideal.Quotient.eq_zero_iff_mem).2 hp]
    exact (OrderDual.ofDual q).asIdeal.zero_mem
  have hZ_sub (q : (PrimeSpectrum (MvPolynomial σ K ⧸ I))ᵒᵈ) :
      MvPolynomial.zeroLocus K (P_of q) ⊆ V :=
    hzero_I ▸ MvPolynomial.zeroLocus_anti_mono (hI_le q)
  have hZ_van (q : (PrimeSpectrum (MvPolynomial σ K ⧸ I))ᵒᵈ) :
      MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (P_of q)) = P_of q := by
    have := hP_prime q
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (P_of q)
  let emb : (PrimeSpectrum (MvPolynomial σ K ⧸ I))ᵒᵈ → IrreducibleCloseds {x // x ∈ V} :=
    fun q ↦
      ⟨Subtype.val ⁻¹' MvPolynomial.zeroLocus K (P_of q),
        isIrreducible_subtype_preimage_of_subset (hZ_sub q)
          (isIrreducible_affineZariski_of_zeroLocus_isPrime (hP_prime q) (hZ_van q)),
        (isClosed_affineZariski_zeroLocus (P_of q)).preimage continuous_subtypeVal⟩
  have hemb : StrictMono emb := by
    intro q₁ q₂ hlt
    have hlt_ideal : (OrderDual.ofDual q₂).asIdeal < (OrderDual.ofDual q₁).asIdeal := hlt
    have hP_le : P_of q₂ ≤ P_of q₁ := Ideal.comap_mono hlt_ideal.le
    refine lt_of_le_of_ne (Set.preimage_mono (MvPolynomial.zeroLocus_anti_mono hP_le)) fun heq ↦ ?_
    have hpre : Subtype.val ⁻¹' MvPolynomial.zeroLocus K (P_of q₁) =
        (Subtype.val ⁻¹' MvPolynomial.zeroLocus K (P_of q₂) : Set {x // x ∈ V}) :=
      congrArg SetLike.coe heq
    have hzl_eq : MvPolynomial.zeroLocus K (P_of q₁) = MvPolynomial.zeroLocus K (P_of q₂) := by
      have h1 : Subtype.val '' (Subtype.val ⁻¹' MvPolynomial.zeroLocus K (P_of q₁) :
          Set {x // x ∈ V}) = MvPolynomial.zeroLocus K (P_of q₁) :=
        Set.image_preimage_eq_of_subset (by simpa [Subtype.range_val] using hZ_sub q₁)
      have h2 : Subtype.val '' (Subtype.val ⁻¹' MvPolynomial.zeroLocus K (P_of q₂) :
          Set {x // x ∈ V}) = MvPolynomial.zeroLocus K (P_of q₂) :=
        Set.image_preimage_eq_of_subset (by simpa [Subtype.range_val] using hZ_sub q₂)
      rw [← h1, hpre, h2]
    have hP_eq : P_of q₁ = P_of q₂ := by
      rw [← hZ_van q₁, hzl_eq, hZ_van q₂]
    have hmap := congrArg (Ideal.map (Ideal.Quotient.mk I)) hP_eq
    rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
    exact hlt_ideal.ne hmap.symm
  rw [topologicalKrullDim, ringKrullDim, ← Order.krullDim_orderDual]
  exact Order.krullDim_le_of_strictMono emb hemb

/-- If `V ⊆ Fin n → K` over an algebraically closed field `K` is Zariski-closed,
Zariski-irreducible, and has Zariski Krull dimension `d : ℕ`, then there exists an injective
coordinate selection `κ : Fin d → Fin n` whose projection `(fun x i ↦ x (κ i))` maps `V` onto a
Zariski-dense subset of `Fin d → K` (`zariskiClosure = Set.univ`). -/
theorem exists_injective_zariskiClosure_image_proj_eq_univ
    {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ} {V : Set (Fin n → K)}
    (hV_closed : @IsClosed (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_irr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_dim : @topologicalKrullDim {x // x ∈ V}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n))) =
      (d : WithBot ℕ∞)) :
    ∃ κ : Fin d → Fin n, Function.Injective κ ∧
      MvPolynomial.zariskiClosure K ((fun x i ↦ x (κ i)) '' V) = Set.univ := by
  classical
  let I : Ideal (MvPolynomial (Fin n) K) := MvPolynomial.vanishingIdeal K V
  let A := MvPolynomial (Fin n) K ⧸ I
  have hI_prime : I.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV_irr
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  have hfg : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  have hring_dim : ringKrullDim A = (d : WithBot ℕ∞) := by
    rw [← topologicalKrullDim_subspace_eq_ringKrullDim_quotient hV_closed, hV_dim]
  have htoNat : (Algebra.trdeg K A).toNat = d := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg K A] at hring_dim
    exact_mod_cast hring_dim
  have htrdeg_fin : Algebra.trdeg K A < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType (R := K) (S := A)
  have htrdeg : Algebra.trdeg K A = (d : Cardinal) := by
    rw [← htoNat, Cardinal.cast_toNat_of_lt_aleph0 htrdeg_fin]
  let xCoord : Fin n → A := fun j ↦ Ideal.Quotient.mk I (MvPolynomial.X j)
  let s : Set A := Set.range xCoord
  have hadj_mem (a : A) : a ∈ Algebra.adjoin K s := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp₁ hp₂
    | mul_X p₁ j hp₁ =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp₁ (Algebra.subset_adjoin ⟨j, rfl⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin K s) A := by
    constructor
    intro a
    refine ⟨Polynomial.X - Polynomial.C ⟨a, hadj_mem a⟩, Polynomial.X_sub_C_ne_zero _, ?_⟩
    simp [Polynomial.aeval_def]
  obtain ⟨t, hts, ht_basis⟩ := exists_isTranscendenceBasis_subset (R := K) s
  have ht_fin : t.Finite := (Set.finite_range xCoord).subset hts
  let _ : Fintype t := ht_fin.fintype
  have hcard_t : Fintype.card t = d := by
    have hc := ht_basis.cardinalMk_eq_trdeg
    rw [htrdeg, Cardinal.mk_fintype] at hc
    exact_mod_cast hc
  let e : Fin d ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
  let κ : Fin d → Fin n := fun i ↦ Classical.choose (hts (e i).property)
  have hκ_eq (i : Fin d) : xCoord (κ i) = (e i : A) := Classical.choose_spec (hts (e i).property)
  have hκ_inj : Function.Injective κ := by
    intro i₁ i₂ h
    apply e.injective
    apply Subtype.ext
    rw [← hκ_eq i₁, ← hκ_eq i₂, h]
  have halg_ind : AlgebraicIndependent K (fun i : Fin d ↦ xCoord (κ i)) := by
    have hfun : (fun i : Fin d ↦ xCoord (κ i)) = ((↑) : t → A) ∘ e := funext hκ_eq
    rw [hfun]
    exact ht_basis.1.comp e e.injective
  refine ⟨κ, hκ_inj, ?_⟩
  have hvan_bot : MvPolynomial.vanishingIdeal K ((fun x i ↦ x (κ i)) '' V) = ⊥ := by
    rw [eq_bot_iff]
    intro p hp
    rw [Ideal.mem_bot]
    apply halg_ind.eq_zero_of_aeval_eq_zero
    have hmem : MvPolynomial.rename κ p ∈ I := by
      intro x hx
      rw [MvPolynomial.aeval_rename]
      exact hp (fun i ↦ x (κ i)) ⟨x, hx, rfl⟩
    have haeval : MvPolynomial.aeval (fun i ↦ xCoord (κ i)) p =
        Ideal.Quotient.mk I (MvPolynomial.rename κ p) := by
      rw [MvPolynomial.rename_eq_aeval]
      have h := DFunLike.congr_fun
        (MvPolynomial.comp_aeval (R := K) (MvPolynomial.X ∘ κ) (Ideal.Quotient.mkₐ K I)) p
      simpa [Function.comp_def, xCoord] using h.symm
    rw [haeval]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 hmem
  rw [MvPolynomial.zariskiClosure_apply, hvan_bot, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]

end DominantProjection

/-! ### Coordinate projection pullback and generic fiber degree -/

section AffineProjDegree

/-- Pullback `K`-algebra homomorphism from `MvPolynomial τ K` to the coordinate ring
`MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V` induced by the coordinate projection
`x ↦ (fun i ↦ x (κ i))`. -/
noncomputable def affineProjPullback {K σ τ : Type*} [Field K]
    (V : Set (σ → K)) (κ : τ → σ) :
    MvPolynomial τ K →ₐ[K] MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V :=
  (Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K V)).comp (MvPolynomial.rename κ)

/-- Explicit formula for `affineProjPullback`. -/
theorem affineProjPullback_def {K σ τ : Type*} [Field K]
    (V : Set (σ → K)) (κ : τ → σ) :
    affineProjPullback V κ =
      (Ideal.Quotient.mkₐ K (MvPolynomial.vanishingIdeal K V)).comp (MvPolynomial.rename κ) := by
  rfl

/-- `affineProjPullback V κ` sends coordinate `X i` to the class of `X (κ i)`. -/
@[simp]
theorem affineProjPullback_X {K σ τ : Type*} [Field K]
    (V : Set (σ → K)) (κ : τ → σ) (i : τ) :
    affineProjPullback V κ (MvPolynomial.X i) =
      Ideal.Quotient.mk (MvPolynomial.vanishingIdeal K V) (MvPolynomial.X (κ i)) := by
  simp [affineProjPullback]

/-- Over an infinite field `K`, `affineProjPullback V κ` is injective if and only if the projected
image `(fun x i ↦ x (κ i)) '' V` is Zariski dense in `τ → K`. -/
theorem affineProjPullback_injective_iff {K σ τ : Type*} [Field K] [Infinite K]
    {V : Set (σ → K)} {κ : τ → σ} :
    Function.Injective (affineProjPullback V κ) ↔
      MvPolynomial.zariskiClosure K ((fun x i ↦ x (κ i)) '' V) = Set.univ := by
  rw [← dense_affineZariski_iff_zariskiClosure_eq_univ,
    dense_affineZariski_iff_vanishingIdeal_eq_bot, injective_iff_map_eq_zero, eq_bot_iff]
  have hmem (p : MvPolynomial τ K) :
      affineProjPullback V κ p = 0 ↔
        p ∈ MvPolynomial.vanishingIdeal K ((fun x i ↦ x (κ i)) '' V) := by
    change Ideal.Quotient.mk (MvPolynomial.vanishingIdeal K V) (MvPolynomial.rename κ p) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x _ ↦ ?_
    rw [MvPolynomial.aeval_rename]
    rfl
  refine ⟨fun hinj p hp ↦ ?_, fun hbot p hp0 ↦ hbot ((hmem p).1 hp0)⟩
  rw [Ideal.mem_bot]
  exact hinj p ((hmem p).2 hp)

/-- Generic fiber degree of a coordinate projection `x ↦ (fun i ↦ x (κ i))` on `V ⊆ σ → K`,
defined unconditionally as the generic-fiber vector-space dimension
`finrank_{K(𝔸^τ)} (K(𝔸^τ) ⊗_{K[𝔸^τ]} K[V])` over `FractionRing (MvPolynomial τ K)`. -/
noncomputable def affineProjDegree {K σ τ : Type*} [Field K]
    (V : Set (σ → K)) (κ : τ → σ) : ℕ :=
  let _ : Algebra (MvPolynomial τ K) (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V) :=
    (affineProjPullback V κ).toRingHom.toAlgebra
  Module.finrank (FractionRing (MvPolynomial τ K))
    (FractionRing (MvPolynomial τ K) ⊗[MvPolynomial τ K]
      (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V))

private lemma exists_common_denom_tensor {R A K₀ : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Field K₀] [Algebra R K₀] [IsFractionRing R K₀]
    (z : K₀ ⊗[R] A) :
    ∃ (s : nonZeroDivisors R) (a : A), (algebraMap R K₀ s)⁻¹ ⊗ₜ[R] a = z := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro k a
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) k
    refine ⟨⟨s, hs⟩, r • a, ?_⟩
    rw [← TensorProduct.smul_tmul, Algebra.smul_def]
    dsimp only
    rw [← div_eq_mul_inv]
  · intro x y ⟨s₁, a₁, hx⟩ ⟨s₂, a₂, hy⟩
    subst hx hy
    refine ⟨s₁ * s₂, (s₂ : R) • a₁ + (s₁ : R) • a₂, ?_⟩
    have hs₁ : algebraMap R K₀ s₁ ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s₁.property
    have hs₂ : algebraMap R K₀ s₂ ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s₂.property
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
    congr 1
    · rw [Submonoid.coe_mul, map_mul, mul_inv, Algebra.smul_def]
      field_simp [hs₁, hs₂]
    · rw [Submonoid.coe_mul, map_mul, mul_inv, Algebra.smul_def]
      field_simp [hs₁, hs₂]

/-- When `V` is Zariski-irreducible and `affineProjPullback V κ` is injective,
`affineProjDegree V κ` coincides with the field extension degree
`[FractionRing (MvPolynomial σ K ⧸ vanishingIdeal K V) : FractionRing (MvPolynomial τ K)]`
with respect to the induced fraction-field embedding `IsFractionRing.map`. -/
theorem affineProjDegree_eq_finrank_fractionRing {K σ τ : Type*} [Field K]
    {V : Set (σ → K)} {κ : τ → σ}
    (hV_irr : @IsIrreducible (σ → K) (affineZariskiTopology K σ) V)
    (hinj : Function.Injective (affineProjPullback V κ)) :
    let _ : IsDomain (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V) :=
      (Ideal.Quotient.isDomain_iff_prime _).2
        (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV_irr)
    let _ : Algebra (FractionRing (MvPolynomial τ K))
        (FractionRing (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V)) :=
      (IsFractionRing.map (K := FractionRing (MvPolynomial τ K))
        (L := FractionRing (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V))
        (j := (affineProjPullback V κ).toRingHom) hinj).toAlgebra
    affineProjDegree V κ =
      Module.finrank (FractionRing (MvPolynomial τ K))
        (FractionRing (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K V)) := by
  let R := MvPolynomial τ K
  let I := MvPolynomial.vanishingIdeal K V
  let A := MvPolynomial σ K ⧸ I
  let K₀ := FractionRing R
  have hI_prime : I.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV_irr
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  let L := FractionRing A
  let _ : Algebra R A := (affineProjPullback V κ).toRingHom.toAlgebra
  let mapKL : K₀ →+* L := IsFractionRing.map (K := K₀) (L := L)
    (j := (affineProjPullback V κ).toRingHom) hinj
  let _ : Algebra K₀ L := mapKL.toAlgebra
  have hscalar (r : R) : mapKL (algebraMap R K₀ r) = algebraMap A L (algebraMap R A r) :=
    IsLocalization.map_eq _ r
  have hrL (r : R) : algebraMap R L r = algebraMap A L (algebraMap R A r) :=
    IsScalarTower.algebraMap_apply R A L r
  let ΨR : K₀ ⊗[R] A →ₗ[R] L :=
    TensorProduct.lift
      { toFun := fun k ↦
          { toFun := fun a ↦ mapKL k * algebraMap A L a
            map_add' := fun a₁ a₂ ↦ by rw [map_add, mul_add]
            map_smul' := fun r a ↦ by
              simp only [RingHom.id_apply, Algebra.smul_def, map_mul, hrL]
              ring }
        map_add' := fun k₁ k₂ ↦ LinearMap.ext fun a ↦ by simp [add_mul]
        map_smul' := fun r k ↦ LinearMap.ext fun a ↦ by
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Algebra.smul_def, map_mul, hscalar, hrL, mul_assoc] }
  let Ψ : K₀ ⊗[R] A →ₗ[K₀] L :=
    { toFun := ΨR
      map_add' := ΨR.map_add
      map_smul' := fun c z ↦ by
        refine TensorProduct.inductionOn z ?_ ?_
        · intro k a
          change mapKL (c * k) * algebraMap A L a = mapKL c * (mapKL k * algebraMap A L a)
          rw [map_mul, mul_assoc]
        · intro x y ihx ihy
          rw [smul_add, map_add, ihx, ihy, map_add, smul_add] }
  have hΨ_tmul (k : K₀) (a : A) : Ψ (k ⊗ₜ[R] a) = mapKL k * algebraMap A L a := rfl
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨s, a, rfl⟩ := exists_common_denom_tensor z
    have hsK : algebraMap R K₀ s ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property
    have hsL : mapKL (algebraMap R K₀ s) ≠ 0 := fun h0 ↦
      hsK (mapKL.injective (h0.trans mapKL.map_zero.symm))
    rw [hΨ_tmul, map_inv₀, mul_eq_zero, inv_eq_zero] at hz
    rcases hz with h1 | h2
    · exact (hsL h1).elim
    · rw [(IsFractionRing.injective A L) (h2.trans (map_zero _).symm), TensorProduct.tmul_zero]
  change Module.finrank K₀ (K₀ ⊗[R] A) = Module.finrank K₀ L
  have hmul_mem_range (a : A) {y : L} (hy : y ∈ Ψ.range) :
      algebraMap A L a * y ∈ Ψ.range := by
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨s, a', rfl⟩ := exists_common_denom_tensor z
    refine ⟨(algebraMap R K₀ s)⁻¹ ⊗ₜ[R] (a * a'), ?_⟩
    rw [hΨ_tmul, hΨ_tmul, map_mul]
    ring
  have hsurj_of_fin (hfin : Module.Finite K₀ Ψ.range) : Function.Surjective Ψ := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hb
    have hbL_ne : algebraMap A L b ≠ 0 := fun h0 ↦
      hb0 ((IsFractionRing.injective A L) (h0.trans (map_zero _).symm))
    let mulB : Ψ.range →ₗ[K₀] Ψ.range :=
      { toFun := fun y ↦ ⟨algebraMap A L b * y.val, hmul_mem_range b y.property⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add _ _ _)
        map_smul' := fun c y ↦ Subtype.ext (by
          change algebraMap A L b * (mapKL c * y.val) = mapKL c * (algebraMap A L b * y.val)
          ring) }
    have hmulB_inj : Function.Injective mulB := fun y₁ y₂ heq ↦
      Subtype.ext (mul_left_cancel₀ hbL_ne (congrArg Subtype.val heq))
    have h1_mem : (1 : L) ∈ Ψ.range := ⟨1 ⊗ₜ[R] 1, by simp [hΨ_tmul]⟩
    obtain ⟨inv_b, hinv_b⟩ := (LinearMap.injective_iff_surjective.1 hmulB_inj) ⟨1, h1_mem⟩
    obtain ⟨z_inv, hz_inv⟩ := hmul_mem_range a inv_b.property
    refine ⟨z_inv, ?_⟩
    have hmul_one : algebraMap A L b * inv_b.val = 1 := by
      simpa [mulB] using congrArg Subtype.val hinv_b
    rw [hz_inv, eq_div_iff hbL_ne]
    calc algebraMap A L a * inv_b.val * algebraMap A L b
        = algebraMap A L a * (algebraMap A L b * inv_b.val) := by ring
      _ = algebraMap A L a := by rw [hmul_one, mul_one]
  by_cases hfd : FiniteDimensional K₀ L
  · have _ : FiniteDimensional K₀ L := hfd
    have hrange_fin : Module.Finite K₀ Ψ.range := inferInstance
    exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hsurj_of_fin hrange_fin⟩)
  · have hnot_fd : ¬ Module.Finite K₀ (K₀ ⊗[R] A) := fun hfin ↦
      hfd (Module.Finite.of_surjective Ψ
        (hsurj_of_fin (Module.Finite.of_surjective Ψ.rangeRestrict Ψ.surjective_rangeRestrict)))
    rw [Module.finrank_of_not_finite hnot_fd, Module.finrank_of_not_finite hfd]

/-- When `V ⊆ Fin n → K` is a `d`-dimensional Zariski-closed irreducible variety over an
algebraically closed field `K` and `affineProjPullback V κ` is injective (`κ : Fin d → Fin n`),
the induced extension of fraction fields is finite-dimensional. -/
theorem finiteDimensional_fractionRing_of_dominant
    {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ} {V : Set (Fin n → K)} {κ : Fin d → Fin n}
    (hV_closed : @IsClosed (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_irr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_dim : @topologicalKrullDim {x // x ∈ V}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n))) =
      (d : WithBot ℕ∞))
    (hinj : Function.Injective (affineProjPullback V κ)) :
    let _ : IsDomain (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V) :=
      (Ideal.Quotient.isDomain_iff_prime _).2
        (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV_irr)
    let _ : Algebra (FractionRing (MvPolynomial (Fin d) K))
        (FractionRing (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V)) :=
      (IsFractionRing.map (K := FractionRing (MvPolynomial (Fin d) K))
        (L := FractionRing (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V))
        (j := (affineProjPullback V κ).toRingHom) hinj).toAlgebra
    FiniteDimensional (FractionRing (MvPolynomial (Fin d) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V)) := by
  let R := MvPolynomial (Fin d) K
  let I := MvPolynomial.vanishingIdeal K V
  let A := MvPolynomial (Fin n) K ⧸ I
  let K₀ := FractionRing R
  have hI_prime : I.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV_irr
  let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I).2 hI_prime
  let L := FractionRing A
  let mapKL : K₀ →+* L := IsFractionRing.map (K := K₀) (L := L)
    (j := (affineProjPullback V κ).toRingHom) hinj
  let _ : Algebra K₀ L := mapKL.toAlgebra
  have htower_KL : ∀ c : K, mapKL (algebraMap K K₀ c) = algebraMap K L c := fun c ↦ by
    have hc1 : algebraMap K K₀ c = algebraMap R K₀ (MvPolynomial.C c) :=
      IsScalarTower.algebraMap_apply K R K₀ c
    have hc2 : algebraMap K L c = algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.C c)) :=
      IsScalarTower.algebraMap_apply K A L c
    rw [hc1, hc2]
    dsimp only [mapKL]
    exact (IsLocalization.map_eq _ (MvPolynomial.C c)).trans
      (congrArg (fun x ↦ algebraMap A L (Ideal.Quotient.mk I x)) (MvPolynomial.rename_C κ c))
  have : IsScalarTower K K₀ L := IsScalarTower.of_algebraMap_eq (fun c ↦ (htower_KL c).symm)
  have : FaithfulSMul K₀ L := (faithfulSMul_iff_algebraMap_injective K₀ L).2 mapKL.injective
  have hfg_A : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
  have hfg_R : Algebra.FiniteType K R := inferInstance
  have htrdeg_K₀ : Algebra.trdeg K K₀ = (d : Cardinal) := by
    have h1 := TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K R K₀
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field K,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    have h1' : (Algebra.trdeg K K₀).toNat = d := by exact_mod_cast h1.symm
    have hfin : Algebra.trdeg K K₀ < Cardinal.aleph0 := by
      have : FaithfulSMul R K₀ :=
        (faithfulSMul_iff_algebraMap_injective R K₀).2 (IsFractionRing.injective R K₀)
      have := IsLocalization.isAlgebraic K₀ (nonZeroDivisors R)
      have hadd := lift_trdeg_add_eq K R K₀
      rw [trdeg_eq_zero (R := R) (A := K₀), Cardinal.lift_zero, add_zero,
        Cardinal.lift_id, Cardinal.lift_id] at hadd
      rw [← hadd]
      exact trdeg_lt_aleph0_of_finiteType (R := K) (S := R)
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin, h1']
  have htrdeg_L : Algebra.trdeg K L = (d : Cardinal) := by
    have h1 := TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K A L
    rw [← topologicalKrullDim_subspace_eq_ringKrullDim_quotient hV_closed, hV_dim] at h1
    have h1' : (Algebra.trdeg K L).toNat = d := by exact_mod_cast h1.symm
    have hfin : Algebra.trdeg K L < Cardinal.aleph0 := by
      have : FaithfulSMul A L :=
        (faithfulSMul_iff_algebraMap_injective A L).2 (IsFractionRing.injective A L)
      have := IsLocalization.isAlgebraic L (nonZeroDivisors A)
      have hadd := lift_trdeg_add_eq K A L
      rw [trdeg_eq_zero (R := A) (A := L), Cardinal.lift_zero, add_zero,
        Cardinal.lift_id, Cardinal.lift_id] at hadd
      rw [← hadd]
      exact trdeg_lt_aleph0_of_finiteType (R := K) (S := A)
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin, h1']
  have halg_KL : Algebra.IsAlgebraic K₀ L := by
    rw [← trdeg_eq_zero_iff]
    have hadd := lift_trdeg_add_eq K K₀ L
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_id, htrdeg_K₀, htrdeg_L] at hadd
    have hd_lt : (d : Cardinal) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    have hfin_rel : Algebra.trdeg K₀ L < Cardinal.aleph0 := by
      calc Algebra.trdeg K₀ L ≤ (d : Cardinal) + Algebra.trdeg K₀ L := le_add_self
        _ = (d : Cardinal) := hadd
        _ < Cardinal.aleph0 := hd_lt
    have hnat : d + (Algebra.trdeg K₀ L).toNat = d := by
      have h := congrArg Cardinal.toNat hadd
      rwa [Cardinal.toNat_add Cardinal.natCast_lt_aleph0 hfin_rel, Cardinal.toNat_natCast] at h
    have h0 : (Algebra.trdeg K₀ L).toNat = 0 := by omega
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin_rel, h0, Nat.cast_zero]
  let xbar : Fin n → L := fun j ↦ algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.X j))
  let E : IntermediateField K₀ L := IntermediateField.adjoin K₀ (Set.range xbar)
  have hE_top : E = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have ha_mem (u : A) : algebraMap A L u ∈ E := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hc : algebraMap A L (Ideal.Quotient.mk I (MvPolynomial.C c)) =
            mapKL (algebraMap K K₀ c) := by
          rw [htower_KL, IsScalarTower.algebraMap_apply K A L c]
          rfl
        rw [hc]
        exact E.algebraMap_mem (algebraMap K K₀ c)
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add]
        exact E.add_mem hp₁ hp₂
      | mul_X p₁ j hp₁ =>
        rw [map_mul, map_mul]
        exact E.mul_mem hp₁ (IntermediateField.subset_adjoin K₀ (Set.range xbar) ⟨j, rfl⟩)
    exact E.div_mem (ha_mem a) (ha_mem b)
  have _ : FiniteDimensional K₀ E := by
    classical
    have hrange : (Set.range xbar) = (Finset.univ.image xbar : Set L) := by
      ext y; simp
    have hE_eq : E = IntermediateField.adjoin K₀ (Finset.univ.image xbar : Set L) := by
      dsimp only [E]
      rw [hrange]
    rw [hE_eq]
    exact IntermediateField.finiteDimensional_adjoin fun y _ ↦
      (halg_KL.isAlgebraic y).isIntegral
  change FiniteDimensional K₀ L
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hE_top).trans IntermediateField.topEquiv).toLinearEquiv

/-- For a Zariski-closed, Zariski-irreducible `d`-dimensional subvariety `V ⊆ Fin n → K` over an
algebraically closed field `K` and a dominant `d`-coordinate projection `κ : Fin d → Fin n`, the
generic fiber degree `affineProjDegree V κ` is strictly positive. -/
theorem affineProjDegree_pos
    {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ} {V : Set (Fin n → K)} {κ : Fin d → Fin n}
    (hV_closed : @IsClosed (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_irr : @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V)
    (hV_dim : @topologicalKrullDim {x // x ∈ V}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n))) =
      (d : WithBot ℕ∞))
    (hdom : MvPolynomial.zariskiClosure K ((fun x i ↦ x (κ i)) '' V) = Set.univ) :
    0 < affineProjDegree V κ := by
  have hinj : Function.Injective (affineProjPullback V κ) :=
    affineProjPullback_injective_iff.2 hdom
  let _ : IsDomain (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V) :=
    (Ideal.Quotient.isDomain_iff_prime _).2
      (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hV_irr)
  let _ : Algebra (FractionRing (MvPolynomial (Fin d) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V)) :=
    (IsFractionRing.map (K := FractionRing (MvPolynomial (Fin d) K))
      (L := FractionRing (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V))
      (j := (affineProjPullback V κ).toRingHom) hinj).toAlgebra
  have _ : FiniteDimensional (FractionRing (MvPolynomial (Fin d) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K V)) :=
    finiteDimensional_fractionRing_of_dominant hV_closed hV_irr hV_dim hinj
  rw [affineProjDegree_eq_finrank_fractionRing hV_irr hinj]
  exact Module.finrank_pos

end AffineProjDegree

end AlgebraicGeometry
