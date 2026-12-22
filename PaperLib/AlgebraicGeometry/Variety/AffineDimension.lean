/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.Constructible
public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
public import PaperLib.RingTheory.Jacobian.Smoothness

import PaperLib.AlgebraicGeometry.Variety.AffineDimensionFiber
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Jacobson.FiniteType
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.QuasiFinite.Height
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.TensorProduct.Quotient
import TauCeti.Topology.Constructible.Basic
import TauCeti.Topology.KrullDimension.ClosedCover

/-!
# Krull Dimension of Classical Affine Varieties and Finite-Fiber Polynomial Images

Over an algebraically closed field `K` and finite coordinate index types `σ` and `τ`, this module
establishes exact topological Krull dimension theorems for subsets of `σ → K` endowed with
`AlgebraicGeometry.affineZariskiTopology K σ`:

1. **Coordinate-ring correspondence and locally closed / constructible invariance**: via the
   closed-point embedding `MvPolynomial.pointToPoint : (σ → K) → PrimeSpectrum (MvPolynomial σ K)`
   and Jacobson closed-point detection, `V(I)` has Zariski Krull dimension
   `ringKrullDim (MvPolynomial σ K ⧸ I)`, every Zariski-closed set `Z` has dimension
   `ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K Z)`, every locally closed and
   constructible subset `S` has the same dimension as `MvPolynomial.zariskiClosure K S`, every
   nonempty open subset (in particular `D(h)` for `h ≠ 0`) has dimension `Nat.card σ`, and finite
   unions of closed sets satisfy the exact supremum formula.
2. **Jacobian-smooth complete-intersection loci**: if `g : τ → MvPolynomial σ K` is
   Jacobian-smooth (`MvPolynomial.IsJacobianSmoothAt g x`) at every point `x` of a nonempty locus
   `V(g) ∩ U` with `U` Zariski-open (`D(h)`, general `U`, or `Set.univ`), then the locus has exact
   Krull dimension `Fintype.card σ - Fintype.card τ`.
3. **Finite-fiber polynomial maps and products**: if `Z ⊆ σ → K` is Zariski-constructible and
   every fiber of a polynomial map on `Z` is finite, then its image and Zariski closure have the
   same Krull dimension as `Z`. Moreover, products
   `{z : (σ ⊕ τ) → K | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}` satisfy `dim(S × T) = dim S + dim T`.
4. **Positive and sharpness witnesses over `ℂ`**: smooth hyperbola (`dim = 1`), non-reduced double
   line `(X 0 ^ 2)`, overdetermined singular `![X 0, X 0 ^ 2]`, away-from-origin nodal cubic,
   finite-fiber hyperbola projection, infinite-fiber drop, and product of two hyperbolas.

## Main declarations

* `AlgebraicGeometry.topologicalKrullDim_closedPoints_eq`,
  `AlgebraicGeometry.topologicalKrullDim_inter_closedPoints_eq`,
  `AlgebraicGeometry.topologicalKrullDim_zeroLocus_eq_ringKrullDim`,
  `AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed`,
  `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_of_isLocallyClosed`,
  `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_of_isConstructible`,
  `AlgebraicGeometry.topologicalKrullDim_of_isOpen_nonempty`,
  `AlgebraicGeometry.topologicalKrullDim_basicOpen_eq`,
  `AlgebraicGeometry.topologicalKrullDim_iUnion_of_isClosed`.
* `AlgebraicGeometry.topologicalKrullDim_zeroLocus_inter_basicOpen_eq_of_jacobianSmooth`,
  `AlgebraicGeometry.topologicalKrullDim_zeroLocus_inter_open_eq_of_jacobianSmooth`,
  `AlgebraicGeometry.topologicalKrullDim_zeroLocus_eq_of_jacobianSmooth`.
* `AlgebraicGeometry.topologicalKrullDim_image_eq_of_finite_fibers`,
  `AlgebraicGeometry.topologicalKrullDim_zariskiClosure_image_eq_of_finite_fibers`,
  `AlgebraicGeometry.topologicalKrullDim_prod_affineZariski`.
* Witnesses over `ℂ`: `AlgebraicGeometry.topologicalKrullDim_hyperbola_complex`,
  `AlgebraicGeometry.topologicalKrullDim_doubleLine_complex`,
  `AlgebraicGeometry.not_isJacobianSmoothAt_doubleLine_complex`,
  `AlgebraicGeometry.jacobianSmooth_sharpness_overdetermined_complex`,
  `AlgebraicGeometry.topologicalKrullDim_nodalCubic_away_complex`,
  `AlgebraicGeometry.topologicalKrullDim_proj_hyperbola_complex`,
  `AlgebraicGeometry.exists_polynomialMap_infinite_fiber_dim_drop_complex`,
  `AlgebraicGeometry.topologicalKrullDim_prod_hyperbola_complex`.

## References

* Riccardo Camerlo, Carla Massaza, *Reducibility by polynomial functions*, arXiv:2301.12771
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Order Set TopologicalSpace Topology
open scoped TensorProduct

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Jacobson closed points, coordinate rings, and locally closed invariance -/

section JacobsonAndClosedSets

/-- In any Jacobson space `X`, `closedPoints X` has the same Krull dimension as `X`. -/
theorem topologicalKrullDim_closedPoints_eq {X : Type*} [TopologicalSpace X] [JacobsonSpace X] :
    topologicalKrullDim (closedPoints X) = topologicalKrullDim X := by
  refine le_antisymm IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le ?_
  let f : IrreducibleCloseds X → IrreducibleCloseds (closedPoints X) := fun C ↦
    { carrier := Subtype.val ⁻¹' (C : Set X)
      isIrreducible' := by
        refine ⟨?_, fun U' V' hU' hV' hCU' hCV' ↦ ?_⟩
        · by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hsub : (C : Set X) ∩ closedPoints X = ∅ := by
            ext x; exact ⟨fun ⟨hxC, hxc⟩ ↦ Set.notMem_empty (⟨x, hxc⟩ : closedPoints X)
              (hempty ▸ (hxC : (⟨x, hxc⟩ : closedPoints X) ∈ Subtype.val ⁻¹' (C : Set X))),
              False.elim⟩
          exact C.isIrreducible.nonempty.ne_empty
            (by rw [← JacobsonSpace.closure_inter_closedPoints C.isClosed, hsub, closure_empty])
        · obtain ⟨U, hU, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hU'
          obtain ⟨V, hV, rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hV'
          obtain ⟨⟨x, _⟩, hxC, hxU⟩ := hCU'; obtain ⟨⟨y, _⟩, hyC, hyV⟩ := hCV'
          obtain ⟨z, hzC, hzU, hzV⟩ := C.isIrreducible.isPreirreducible U V hU hV
            ⟨x, hxC, hxU⟩ ⟨y, hyC, hyV⟩
          have hz_cl : z ∈ closure ((C : Set X) ∩ closedPoints X) :=
            (JacobsonSpace.closure_inter_closedPoints C.isClosed).symm ▸ hzC
          obtain ⟨w, ⟨hwU, hwV⟩, hwC, hwc⟩ :=
            mem_closure_iff.1 hz_cl (U ∩ V) (hU.inter hV) ⟨hzU, hzV⟩
          exact ⟨⟨w, hwc⟩, hwC, hwU, hwV⟩
      isClosed' := C.isClosed.preimage continuous_subtypeVal }
  refine Order.krullDim_le_of_strictMono f fun C₁ C₂ hlt ↦
    lt_of_le_of_ne (Set.preimage_mono hlt.le) fun heq ↦ hlt.ne ?_
  have himg (D : IrreducibleCloseds X) :
      Subtype.val '' (f D : Set (closedPoints X)) = (D : Set X) ∩ closedPoints X := by
    ext x; simp only [Set.mem_image, Subtype.exists, Set.mem_inter_iff, mem_closedPoints_iff, f]
    exact ⟨fun ⟨y, hy, hyD, hyx⟩ ↦ hyx ▸ ⟨hyD, hy⟩, fun ⟨hxD, hxc⟩ ↦ ⟨x, hxc, hxD, rfl⟩⟩
  apply IrreducibleCloseds.ext
  rw [← JacobsonSpace.closure_inter_closedPoints C₁.isClosed,
    ← JacobsonSpace.closure_inter_closedPoints C₂.isClosed, ← himg C₁, ← himg C₂, heq]

private lemma jacobsonSpace_of_isLocallyClosed {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {S : Set X} (hS : IsLocallyClosed S) : JacobsonSpace S := by
  rw [jacobsonSpace_iff_locallyClosed]; intro Z hZne hZ
  have hSrange : IsLocallyClosed (Set.range (Subtype.val : S → X)) := by
    simpa [Subtype.range_coe] using hS
  obtain ⟨_, ⟨z, hzZ, rfl⟩, hyc⟩ := nonempty_inter_closedPoints (hZne.image Subtype.val)
    (hZ.image IsEmbedding.subtypeVal.isInducing hSrange)
  refine ⟨z, hzZ, ?_⟩; rw [mem_closedPoints_iff] at hyc ⊢
  have hpre : (Subtype.val : S → X) ⁻¹' {z.val} = ({z} : Set S) := by ext w; simp [Subtype.ext_iff]
  exact hpre ▸ hyc.preimage continuous_subtypeVal

private lemma preimage_closedPoints_of_isLocallyClosed {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {S : Set X} (hS : IsLocallyClosed S) :
    (Subtype.val : S → X) ⁻¹' closedPoints X = closedPoints S := by
  refine subset_antisymm (preimage_closedPoints_subset Subtype.val_injective continuous_subtypeVal)
    fun x hx ↦ ?_
  rw [Set.mem_preimage, mem_closedPoints_iff]; apply isClosed_singleton_of_isLocallyClosed_singleton
  have hSrange : IsLocallyClosed (Set.range (Subtype.val : S → X)) := by
    simpa [Subtype.range_coe] using hS
  rw [← Set.image_singleton]
  exact (mem_closedPoints_iff.1 hx).isLocallyClosed.image IsEmbedding.subtypeVal.isInducing hSrange

/-- In any Jacobson space `X`, a locally closed subset `S ⊆ X` has the same topological Krull
dimension as `S ∩ closedPoints X`. -/
theorem topologicalKrullDim_inter_closedPoints_eq {X : Type*} [TopologicalSpace X]
    [JacobsonSpace X] {S : Set X} (hS : IsLocallyClosed S) :
    topologicalKrullDim ↥(S ∩ closedPoints X) = topologicalKrullDim S := by
  have _ : JacobsonSpace S := jacobsonSpace_of_isLocallyClosed hS
  have hpre := IsEmbedding.subtypeVal (p := (· ∈ S)).topologicalKrullDim_preimage (closedPoints X)
  rw [Subtype.range_coe] at hpre
  have hswap :=
    (Homeomorph.setCongr (Set.inter_comm S (closedPoints X))).isHomeomorph.topologicalKrullDim_eq
  have hcp := (Homeomorph.setCongr (preimage_closedPoints_of_isLocallyClosed hS)).isHomeomorph
    |>.topologicalKrullDim_eq
  rw [hswap, ← hpre, hcp, topologicalKrullDim_closedPoints_eq]

private lemma topologicalKrullDim_closure_primeSpectrum_of_isLocallyClosed
    {K A : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {S : Set (PrimeSpectrum A)} (hS : IsLocallyClosed S) :
    topologicalKrullDim (closure S) = topologicalKrullDim S := by
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  refine le_antisymm ?_
    (IsEmbedding.inclusion (subset_closure (s := S))).isInducing.topologicalKrullDim_le
  rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]; refine iSup_le fun C ↦ ?_
  let Z : Set (PrimeSpectrum A) := Subtype.val '' C.val
  have hZ : IsIrreducible Z := C.property.1.image _ continuous_subtypeVal.continuousOn
  have hZc : IsClosed Z := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ C.property)
  have hd : Dense ((Subtype.val : closure S → PrimeSpectrum A) ⁻¹' S) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr (subset_closure (s := S))]
  obtain ⟨V, hV, hVne, hVC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C.val C.property
  obtain ⟨y, hyV, hyS⟩ := hd.inter_open_nonempty V hV hVne
  have hZU : (Z ∩ coborder S).Nonempty := ⟨y.val, ⟨y, hVC hyV, rfl⟩, subset_coborder hyS⟩
  have hsub : Z ∩ coborder S ⊆ S := by
    rintro x ⟨⟨z, _, rfl⟩, hx⟩
    have hz : z.val ∈ coborder S ∩ closure S := ⟨hx, z.property⟩; rwa [coborder_inter_closure] at hz
  calc
    topologicalKrullDim C.val = topologicalKrullDim Z :=
      IsEmbedding.subtypeVal.homeomorphImage C.val |>.isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim ↥(Z ∩ coborder S) :=
      (TauCeti.topologicalKrullDim_inter_eq_of_finiteType K hZ hZc hS.isOpen_coborder hZU).symm
    _ ≤ topologicalKrullDim S := (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le

private lemma preimage_pointToPoint_zeroLocus {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' PrimeSpectrum.zeroLocus (I : Set _) =
      MvPolynomial.zeroLocus K I := by
  ext x; simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    MvPolynomial.pointToPoint, MvPolynomial.mem_zeroLocus_iff]
  exact ⟨fun h p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).1 (h hp),
    fun h p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).2 (h p hp)⟩

private lemma topologicalKrullDim_preimage_pointToPoint_eq {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {S : Set (PrimeSpectrum (MvPolynomial σ K))}
    (hS : IsLocallyClosed S) :
    @topologicalKrullDim {x // x ∈ MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      topologicalKrullDim S := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [isEmbedding_pointToPoint_affineZariski.topologicalKrullDim_preimage S,
    range_pointToPoint_eq_closedPoints]
  exact topologicalKrullDim_inter_closedPoints_eq hS

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, the Zariski Krull
dimension of `MvPolynomial.zeroLocus K I` equals `ringKrullDim (MvPolynomial σ K ⧸ I)`. -/
theorem topologicalKrullDim_zeroLocus_eq_ringKrullDim {K σ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    @topologicalKrullDim {x // x ∈ MvPolynomial.zeroLocus K I}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ringKrullDim (MvPolynomial σ K ⧸ I) := by
  rw [← preimage_pointToPoint_zeroLocus I,
    topologicalKrullDim_preimage_pointToPoint_eq
      (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed,
    Ideal.topologicalKrullDim_zeroLocus]

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, the Zariski Krull
dimension of any Zariski-closed set `Z ⊆ σ → K` equals
`ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K Z)`. -/
theorem topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {Z : Set (σ → K)}
    (hZ : @IsClosed (σ → K) (affineZariskiTopology K σ) Z) :
    @topologicalKrullDim {x // x ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K Z) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hcl : MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K Z) = Z := by
    rw [← MvPolynomial.zariskiClosure_apply (K := K) Z]
    exact isClosed_affineZariski_iff_zariskiClosure.1 hZ
  rw [← (Homeomorph.setCongr hcl).isHomeomorph.topologicalKrullDim_eq]
  exact topologicalKrullDim_zeroLocus_eq_ringKrullDim (MvPolynomial.vanishingIdeal K Z)

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, every
Zariski-locally-closed subset `S ⊆ σ → K` has the same topological Krull dimension as its Zariski
closure `MvPolynomial.zariskiClosure K S`. -/
theorem topologicalKrullDim_zariskiClosure_of_isLocallyClosed {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {S : Set (σ → K)}
    (hS : @IsLocallyClosed (σ → K) (affineZariskiTopology K σ) S) :
    @topologicalKrullDim {x // x ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      @topologicalKrullDim {x // x ∈ MvPolynomial.zariskiClosure K S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS
  obtain ⟨U', hU', hUeq⟩ := isInducing_pointToPoint_affineZariski.isOpen_iff.1 hU
  obtain ⟨Z', hZ', hZeq⟩ := isInducing_pointToPoint_affineZariski.isClosed_iff.1 hZ
  let T : Set (PrimeSpectrum (MvPolynomial σ K)) := U' ∩ Z'
  have hT_lc : IsLocallyClosed T := hU'.isLocallyClosed.inter hZ'.isLocallyClosed
  have hpre : MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' T = U ∩ Z := by
    rw [Set.preimage_inter, hUeq, hZeq]
  have hcl_eq : MvPolynomial.zariskiClosure K (U ∩ Z) =
      MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' closure T := by
    rw [← closure_affineZariski_eq_zariskiClosure,
      isInducing_pointToPoint_affineZariski.closure_eq_preimage_closure_image, ← hpre,
      Set.image_preimage_eq_inter_range, range_pointToPoint_eq_closedPoints,
      JacobsonSpace.closure_inter_closedPoints_eq_closure hT_lc]
  rw [hcl_eq, ← hpre, topologicalKrullDim_preimage_pointToPoint_eq hT_lc,
    topologicalKrullDim_preimage_pointToPoint_eq isClosed_closure.isLocallyClosed,
    topologicalKrullDim_closure_primeSpectrum_of_isLocallyClosed (K := K) hT_lc]

private lemma isRetrocompact_of_noetherian {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (s : Set X) : IsRetrocompact s := fun _ _ _ ↦ NoetherianSpace.isCompact _

private lemma exists_basicOpen_subset_inter_irreducibleComponent {K σ : Type*} [Field K]
    [Finite σ] {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S)
    (C : @irreducibleComponents (@closure (σ → K) (affineZariskiTopology K σ) S)
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))) :
    ∃ u₀ : MvPolynomial σ K,
      ((Subtype.val '' C.val) ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}).Nonempty ∧
        (Subtype.val '' C.val) ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0} ⊆ S ∧
        @IsClosed (σ → K) (affineZariskiTopology K σ) (Subtype.val '' C.val) ∧
        @IsIrreducible (σ → K) (affineZariskiTopology K σ) (Subtype.val '' C.val) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let C' : Set (σ → K) := Subtype.val '' C.val
  have hC'_closed : IsClosed C' := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ C.property)
  have hC'_irr : IsIrreducible C' := C.property.1.image _ continuous_subtypeVal.continuousOn
  obtain ⟨V, hVopen, hVne, hVC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C.val C.property
  obtain ⟨W₀, hW₀open, hW₀eq⟩ := isOpen_induced_iff.1 hVopen
  let V' : Set (σ → K) := Subtype.val '' V
  have hV'eq : V' = W₀ ∩ closure S := by
    ext x; simp only [V', Set.mem_image, Subtype.exists, Set.mem_inter_iff]
    exact ⟨fun ⟨y, hy, hyV, hyx⟩ ↦ hyx ▸ ⟨by rw [← hW₀eq] at hyV; exact hyV, hy⟩,
      fun ⟨hxW, hxcl⟩ ↦ ⟨x, hxcl, by rw [← hW₀eq]; exact hxW, rfl⟩⟩
  have hV'sub : V' ⊆ C' := Set.image_mono hVC
  have hSV'_dense : C' ⊆ closure (S ∩ V') := by
    intro x hxC; rw [mem_closure_iff]; intro U hU hxU
    have hC_W₀ : (C' ∩ W₀).Nonempty := by
      obtain ⟨y, hyV⟩ := hVne.image (Subtype.val : closure S → σ → K)
      have hy_mem : y ∈ W₀ ∩ closure S := hV'eq ▸ hyV; exact ⟨y, hV'sub hyV, hy_mem.1⟩
    obtain ⟨z, hzC, hzU, hzW⟩ := hC'_irr.isPreirreducible U W₀ hU hW₀open ⟨x, hxC, hxU⟩ hC_W₀
    have hz_cl : z ∈ closure S := by
      have hzC_sub : C' ⊆ closure S := by rintro _ ⟨w, _, rfl⟩; exact w.property
      exact hzC_sub hzC
    obtain ⟨w, ⟨hwU, hwW⟩, hwS⟩ := mem_closure_iff.1 hz_cl (U ∩ W₀) (hU.inter hW₀open) ⟨hzU, hzW⟩
    exact ⟨w, hwU, hwS, by rw [hV'eq]; exact ⟨hwW, subset_closure hwS⟩⟩
  have hSV'_cons : Topology.IsConstructible (S ∩ V') := hS.inter <| hV'eq ▸
    (isConstructible_affineZariski_of_isOpen hW₀open).inter
      (isConstructible_affineZariski_of_isClosed isClosed_closure)
  have hrel_cons : Topology.IsConstructible ((Subtype.val : C' → σ → K) ⁻¹' (S ∩ V')) :=
    hSV'_cons.preimage continuous_subtypeVal fun _ _ _ ↦ isRetrocompact_of_noetherian _
  have hrel_dense : Dense ((Subtype.val : C' → σ → K) ⁻¹' (S ∩ V')) := by
    rw [Subtype.dense_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 (Set.inter_subset_right.trans hV'sub)]; exact hSV'_dense
  have _ : Nonempty C' := hC'_irr.nonempty.to_subtype
  obtain ⟨y, hy⟩ := (hrel_cons.dense_interior hrel_dense).nonempty
  obtain ⟨U₁, hU₁open, hU₁eq⟩ := isOpen_induced_iff.1
    (isOpen_interior : IsOpen (interior ((Subtype.val : C' → σ → K) ⁻¹' (S ∩ V'))))
  obtain ⟨K₀, hK₀⟩ := isOpen_affineZariski_iff.1 hU₁open
  have hy_U₁ : y.val ∈ U₁ := by rw [← hU₁eq] at hy; exact hy
  have hy_notK₀ : y.val ∉ MvPolynomial.zeroLocus K K₀ := by
    rw [hK₀]; exact Set.notMem_compl_iff.2 hy_U₁
  rw [MvPolynomial.mem_zeroLocus_iff] at hy_notK₀; push Not at hy_notK₀
  obtain ⟨u₀, hu₀K₀, hyu₀⟩ := hy_notK₀
  refine ⟨u₀, ⟨y.val, y.property, hyu₀⟩, fun z ⟨hzC, hzu₀⟩ ↦ ?_, hC'_closed, hC'_irr⟩
  have hzU₁ : z ∈ U₁ := by
    by_contra hz_not
    have hzK₀ : z ∈ MvPolynomial.zeroLocus K K₀ := by rw [hK₀]; exact hz_not
    exact hzu₀ (hzK₀ u₀ hu₀K₀)
  have hz_int : (⟨z, hzC⟩ : C') ∈ interior ((Subtype.val : C' → σ → K) ⁻¹' (S ∩ V')) := by
    rw [← hU₁eq]; exact hzU₁
  exact (interior_subset hz_int).1

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, every
Zariski-constructible subset `S ⊆ σ → K` has the same topological Krull dimension as its Zariski
closure `MvPolynomial.zariskiClosure K S`. -/
theorem topologicalKrullDim_zariskiClosure_of_isConstructible {K σ : Type*} [Field K]
    [IsAlgClosed K] [Finite σ] {S : Set (σ → K)}
    (hS : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S) :
    @topologicalKrullDim {x // x ∈ S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      @topologicalKrullDim {x // x ∈ MvPolynomial.zariskiClosure K S}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  refine le_antisymm
    (topologicalKrullDim_subspace_mono ((MvPolynomial.zariskiClosure K).le_closure S)) ?_
  rw [← closure_affineZariski_eq_zariskiClosure,
    TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
  refine iSup_le fun C ↦ ?_
  obtain ⟨u₀, hU₀_ne, hU₀_sub, hC'_closed, hC'_irr⟩ :=
    exists_basicOpen_subset_inter_irreducibleComponent hS C
  let U₀ : Set (σ → K) := (Subtype.val '' C.val) ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}
  have hU₀_lc : IsLocallyClosed U₀ :=
    hC'_closed.isLocallyClosed.inter (isOpen_affineZariski_basicOpen u₀).isLocallyClosed
  have hU₀_cl : MvPolynomial.zariskiClosure K U₀ = Subtype.val '' C.val := by
    rw [← closure_affineZariski_eq_zariskiClosure]
    refine subset_antisymm (closure_minimal Set.inter_subset_left hC'_closed) fun x hxC ↦ ?_
    by_contra hxcl
    obtain ⟨z, hzC, hzu, hzcl⟩ := hC'_irr.isPreirreducible
      {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0} (closure U₀)ᶜ
      (isOpen_affineZariski_basicOpen u₀) isClosed_closure.isOpen_compl hU₀_ne ⟨x, hxC, hxcl⟩
    exact hzcl (subset_closure ⟨hzC, hzu⟩)
  calc
    topologicalKrullDim C.val = topologicalKrullDim (Subtype.val '' C.val) :=
      IsEmbedding.subtypeVal.homeomorphImage C.val |>.isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim U₀ :=
      hU₀_cl ▸ (topologicalKrullDim_zariskiClosure_of_isLocallyClosed hU₀_lc).symm
    _ ≤ topologicalKrullDim S := topologicalKrullDim_subspace_mono hU₀_sub

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, every nonempty
Zariski-open subset `U ⊆ σ → K` has topological Krull dimension `Nat.card σ`. -/
theorem topologicalKrullDim_of_isOpen_nonempty {K σ : Type*} [Field K] [IsAlgClosed K]
    [Finite σ] {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U) (hne : U.Nonempty) :
    @topologicalKrullDim {x // x ∈ U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      (Nat.card σ : WithBot ℕ∞) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have _ : IrreducibleSpace (σ → K) :=
    { isPreirreducible_univ := isIrreducible_affineZariski_univ.isPreirreducible
      toNonempty := isIrreducible_affineZariski_univ.nonempty.to_type }
  have hcl : MvPolynomial.zariskiClosure K U = Set.univ := by
    rw [← closure_affineZariski_eq_zariskiClosure]; exact (hU.dense hne).closure_eq
  rw [topologicalKrullDim_zariskiClosure_of_isLocallyClosed hU.isLocallyClosed,
    ((Homeomorph.setCongr hcl).trans (Homeomorph.Set.univ (σ → K))).isHomeomorph
      |>.topologicalKrullDim_eq,
    topologicalKrullDim_affineZariski_eq]

/-- Over an algebraically closed field `K` and finite coordinate type `σ`, for any nonzero
`h : MvPolynomial σ K`, `{x : σ → K | MvPolynomial.aeval x h ≠ 0}` has Krull dimension
`Nat.card σ`. -/
theorem topologicalKrullDim_basicOpen_eq {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]
    {h : MvPolynomial σ K} (hh : h ≠ 0) :
    @topologicalKrullDim {x // x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      (Nat.card σ : WithBot ℕ∞) := by
  refine topologicalKrullDim_of_isOpen_nonempty (isOpen_affineZariski_basicOpen h) ?_
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have hmem : h ∈ MvPolynomial.vanishingIdeal K (Set.univ : Set (σ → K)) := fun x _ ↦ by
    by_contra hx
    exact Set.notMem_empty x (hne ▸ (hx : x ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0}))
  rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hmem; exact hh hmem

/-- In any topological space, the topological Krull dimension of a finite union of closed sets
equals the supremum of their topological Krull dimensions. -/
theorem topologicalKrullDim_iUnion_of_isClosed {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {Z : ι → Set X} (hZ : ∀ i, IsClosed (Z i)) :
    @topologicalKrullDim {x // x ∈ ⋃ i, Z i} _ = ⨆ i, @topologicalKrullDim {x // x ∈ Z i} _ := by
  let U := {x : X // x ∈ ⋃ i, Z i}
  let W : ι → Set U := fun i ↦ ((↑) : U → X) ⁻¹' Z i
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isClosed W
    (fun i ↦ (hZ i).preimage continuous_subtypeVal)
    (fun y ↦ by simpa [W] using Set.mem_iUnion.1 y.property)]
  refine iSup_congr fun i ↦ ?_
  rw [IsEmbedding.subtypeVal.topologicalKrullDim_preimage (Z i), Subtype.range_val,
    Set.inter_eq_left.2 (Set.subset_iUnion Z i)]

end JacobsonAndClosedSets

/-! ### Exact Krull dimension of Jacobian-smooth complete-intersection loci -/

section JacobianSmoothDimension

private lemma ringKrullDim_localization_away_quotient_eq_of_jacobianSmooth
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Fintype σ] [Fintype τ]
    (g : τ → MvPolynomial σ K) (h : MvPolynomial σ K)
    (hne : (MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
      {x : σ → K | MvPolynomial.aeval x h ≠ 0}).Nonempty)
    (hsmooth : ∀ x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
      {x : σ → K | MvPolynomial.aeval x h ≠ 0}, MvPolynomial.IsJacobianSmoothAt g x) :
    ringKrullDim (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range g)) h)) =
      ((Fintype.card σ - Fintype.card τ : ℕ) : WithBot ℕ∞) := by
  classical
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range g)
  let Q := MvPolynomial σ K ⧸ I
  let hbar : Q := Ideal.Quotient.mk I h
  let A := Localization.Away hbar
  have hA_ft : Algebra.FiniteType K A := by
    have _ : Algebra.FinitePresentation Q A :=
      (Algebra.Presentation.localizationAway A hbar).finitePresentation_of_isFinite
    have _ : Algebra.FiniteType K Q :=
      Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K I)
    exact Algebra.FiniteType.trans (R := K) (S := Q) (A := A) inferInstance inferInstance
  let P_col (col : τ ↪ σ) : Algebra.PreSubmersivePresentation K Q σ τ :=
    Algebra.PreSubmersivePresentation.naive (v := g) col col.injective
  let J_col (col : τ ↪ σ) : MvPolynomial σ K :=
    Matrix.det (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (col i) (g j))
  let j_col (col : τ ↪ σ) : A := algebraMap Q A (Ideal.Quotient.mk I (J_col col))
  have hP_jac (col : τ ↪ σ) : (P_col col).jacobian = Ideal.Quotient.mk I (J_col col) := by
    have hmat : (P_col col).jacobiMatrix =
        Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (col i) (g j) := by
      refine Matrix.ext fun i j ↦ ?_; rw [Algebra.PreSubmersivePresentation.jacobiMatrix_naive]; rfl
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hmat]; rfl
  have hsmooth_std (col : τ ↪ σ) :
      Algebra.IsStandardSmoothOfRelativeDimension (Fintype.card σ - Fintype.card τ) K
        (Localization.Away (j_col col)) := by
    let Q_pres : Algebra.PreSubmersivePresentation Q A Unit Unit :=
      Algebra.PreSubmersivePresentation.localizationAway A hbar
    let PQ := Q_pres.comp (P_col col)
    have hPQ_dim : PQ.dimension = Fintype.card σ - Fintype.card τ := by
      have hcomp := Q_pres.dimension_comp_eq_dimension_add_dimension (P_col col)
      change PQ.dimension =
        (Algebra.Presentation.localizationAway A hbar).dimension + (P_col col).dimension at hcomp
      rw [Algebra.Presentation.localizationAway_dimension_zero] at hcomp
      simpa [PQ, Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hcomp
    have hPQ_jac : PQ.jacobian = j_col col * algebraMap Q A hbar := by
      change (Q_pres.comp (P_col col)).jacobian = _
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.smul_def, Algebra.PreSubmersivePresentation.localizationAway_jacobian, hP_jac]
    have hloc : IsLocalization.Away PQ.jacobian (Localization.Away (j_col col)) := by
      rw [hPQ_jac]
      exact IsLocalization.Away.mul_of_isUnit (j_col col) (algebraMap Q A hbar)
        ((IsLocalization.Away.algebraMap_isUnit hbar).map
          (algebraMap A (Localization.Away (j_col col))))
    have hstd :=
      @Algebra.PreSubmersivePresentation.isStandardSmoothOfRelativeDimension_localizationAway
        K A (Unit ⊕ σ) (Unit ⊕ τ) _ _ _ _ _ PQ (Localization.Away (j_col col)) _ _ _ _ hloc
    rwa [hPQ_dim] at hstd
  have hspan_top : Ideal.span (Set.range j_col) = ⊤ := by
    by_contra hne_top
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hne_top
    have _ : (m.under (MvPolynomial σ K)).IsMaximal := Ideal.isMaximal_under_of_finiteType K m
    obtain ⟨x, hx_eq⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1
      (inferInstance : (m.under (MvPolynomial σ K)).IsMaximal)
    have hx_zero : x ∈ MvPolynomial.zeroLocus K I := by
      rw [MvPolynomial.zeroLocus_span]; rintro _ ⟨j, rfl⟩
      have hmem_m : algebraMap (MvPolynomial σ K) A (g j) ∈ m := by
        rw [IsScalarTower.algebraMap_apply (MvPolynomial σ K) Q A,
          show algebraMap (MvPolynomial σ K) Q (g j) = 0 from
            (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span ⟨j, rfl⟩), map_zero]
        exact m.zero_mem
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x (g j)).1 (hx_eq ▸ hmem_m)
    have hx_h : MvPolynomial.aeval x h ≠ 0 := fun h0 ↦ by
      have hh_van : h ∈ MvPolynomial.vanishingIdeal K {x} :=
        (MvPolynomial.mem_vanishingIdeal_singleton_iff x h).2 h0
      rw [← hx_eq] at hh_van
      have hunit : IsUnit (algebraMap (MvPolynomial σ K) A h) := by
        rw [IsScalarTower.algebraMap_apply (MvPolynomial σ K) Q A]
        exact IsLocalization.Away.algebraMap_isUnit hbar
      exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m hh_van hunit)
    obtain ⟨col, hcol⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.1
      (Matrix.mulVec_surjective_iff_linearIndependent_row.1
        (MvPolynomial.isJacobianSmoothAt_iff_mulVec_surjective.1 (hsmooth x ⟨hx_zero, hx_h⟩)).2)
    have hj_eval : MvPolynomial.aeval x (J_col col) = 0 := by
      have hj_u : J_col col ∈ m.under (MvPolynomial σ K) := hm_le (Ideal.subset_span ⟨col, rfl⟩)
      rwa [hx_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hj_u
    have hj_det : MvPolynomial.aeval x (J_col col) =
        ((TauCeti.jacobiMatrixAt g x).submatrix id col).det := by
      have hmat :
          (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (col i) (g j)).map
            (MvPolynomial.aeval x).toRingHom =
            ((TauCeti.jacobiMatrixAt g x).submatrix id col).transpose := by
        ext i j; simp [TauCeti.jacobiMatrixAt_apply]
      dsimp only [J_col]; rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
      change ((Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (col i) (g j)).map
        (MvPolynomial.aeval x).toRingHom).det = _
      rw [hmat, Matrix.det_transpose]
    exact hcol (hj_det ▸ hj_eval)
  have hcover : ∀ p : PrimeSpectrum A, ∃ col : τ ↪ σ,
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away (j_col col)))) := by
    intro p; by_contra hall; push Not at hall
    have hle : Ideal.span (Set.range j_col) ≤ p.asIdeal := by
      rw [Ideal.span_le]; rintro _ ⟨col, rfl⟩; by_contra hmem
      have hp_basic : p ∈ (PrimeSpectrum.basicOpen (j_col col) : Set (PrimeSpectrum A)) := hmem
      rw [← PrimeSpectrum.localization_away_comap_range
        (Localization.Away (j_col col)) (j_col col)] at hp_basic
      exact hall col hp_basic
    exact p.isPrime.ne_top (top_le_iff.1 (hspan_top ▸ hle))
  have hA_ne : Nonempty (PrimeSpectrum A) := by
    obtain ⟨x₀, hx₀_zero, hx₀_h⟩ := hne
    let φ₀ : Q →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval x₀) fun p hp ↦ hx₀_zero p hp
    have hunit : IsUnit (φ₀ hbar) := by
      rw [Ideal.Quotient.liftₐ_apply]; exact isUnit_iff_ne_zero.2 hx₀_h
    have _ : Nontrivial A := (IsLocalization.Away.lift hbar hunit).domain_nontrivial
    exact inferInstance
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding
      (fun col : τ ↪ σ ↦ PrimeSpectrum.comap (algebraMap A (Localization.Away (j_col col))))
      (fun col ↦ PrimeSpectrum.localization_away_isOpenEmbedding
        (Localization.Away (j_col col)) (j_col col)) hcover]
  have hdim_std {S : Type _} [CommRing S] [Algebra K S]
      [Algebra.IsStandardSmoothOfRelativeDimension (Fintype.card σ - Fintype.card τ) K S]
      [Nontrivial S] :
      ringKrullDim S = ((Fintype.card σ - Fintype.card τ : ℕ) : WithBot ℕ∞) := by
    have hmax (q : Ideal S) [q.IsMaximal] :
        q.height = ((Fintype.card σ - Fintype.card τ : ℕ) : ℕ∞) := by
      obtain ⟨g₀, hg₀⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial
        (Fintype.card σ - Fintype.card τ) K S
      let P := MvPolynomial (Fin (Fintype.card σ - Fintype.card τ)) K
      let := g₀.toRingHom.toAlgebra
      have : Algebra.Etale P S := hg₀
      have : IsScalarTower K P S := .of_algebraMap_eq fun r ↦ (g₀.commutes r).symm
      have : Algebra.IsStandardSmooth K S :=
        Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth
          (Fintype.card σ - Fintype.card τ)
      have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
      have := q.isMaximal_under_of_finiteType K (A := P)
      rw [Ideal.height_eq_height_under_of_quasiFinite (R := P) q,
        MvPolynomial.height_eq_natCard_of_isMaximal (q.under P), Nat.card_fin]
    refine le_antisymm ((ringKrullDim_le_iff_height_le _).mpr fun p hp ↦ ?_) ?_
    · obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal hp.ne_top
      exact WithBot.coe_le_coe.mpr (hmax m ▸ Ideal.height_mono hpm)
    · obtain ⟨m, hm⟩ := Ideal.exists_maximal S
      have hm_le := Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top
      rwa [hmax m] at hm_le
  refine le_antisymm (iSup_le fun col ↦ ?_) ?_
  · rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    cases subsingleton_or_nontrivial (Localization.Away (j_col col)) with
    | inl _ => rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
    | inr _ =>
      have _ := hsmooth_std col
      rw [hdim_std]
  · obtain ⟨p₀⟩ := hA_ne; obtain ⟨col₀, q₀, _⟩ := hcover p₀
    have _ : Nontrivial (Localization.Away (j_col col₀)) :=
      not_subsingleton_iff_nontrivial.1 fun _ ↦ IsEmpty.false q₀
    have _ := hsmooth_std col₀
    refine le_iSup_of_le col₀ ?_
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hdim_std]

/-- Over an algebraically closed field `K` and finite types `σ, τ`, if `V(g) ∩ D(h)` is nonempty
and Jacobian-smooth at every point `x` in it, its Zariski Krull dimension is
`Fintype.card σ - Fintype.card τ`. -/
theorem topologicalKrullDim_zeroLocus_inter_basicOpen_eq_of_jacobianSmooth
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Fintype σ] [Fintype τ]
    (g : τ → MvPolynomial σ K) (h : MvPolynomial σ K)
    (hne : (MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
      {x : σ → K | MvPolynomial.aeval x h ≠ 0}).Nonempty)
    (hsmooth : ∀ x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
      {x : σ → K | MvPolynomial.aeval x h ≠ 0}, MvPolynomial.IsJacobianSmoothAt g x) :
    @topologicalKrullDim
        {x // x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
          {x : σ → K | MvPolynomial.aeval x h ≠ 0}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ((Fintype.card σ - Fintype.card τ : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range g)
  let Q := MvPolynomial σ K ⧸ I
  let hbar : Q := Ideal.Quotient.mk I h
  let A := Localization.Away hbar
  let S : Set (PrimeSpectrum (MvPolynomial σ K)) :=
    PrimeSpectrum.zeroLocus (I : Set _) ∩ (PrimeSpectrum.basicOpen h : Set _)
  have hS_lc : IsLocallyClosed S := (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
    (PrimeSpectrum.basicOpen h).isOpen.isLocallyClosed
  have hpre : MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' S =
      MvPolynomial.zeroLocus K I ∩ {x : σ → K | MvPolynomial.aeval x h ≠ 0} := by
    ext x; simp only [Set.mem_preimage, S, Set.mem_inter_iff, PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      MvPolynomial.mem_zeroLocus_iff, MvPolynomial.pointToPoint, Set.mem_ofPred_eq, ne_eq]
    exact ⟨fun ⟨hxI, hxh⟩ ↦ ⟨fun p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).1
        (hxI hp), fun h0 ↦ hxh ((MvPolynomial.mem_vanishingIdeal_singleton_iff x h).2 h0)⟩,
      fun ⟨hxI, hxh⟩ ↦ ⟨fun p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).2 (hxI p hp),
        fun h0 ↦ hxh ((MvPolynomial.mem_vanishingIdeal_singleton_iff x h).1 h0)⟩⟩
  let i : PrimeSpectrum Q → PrimeSpectrum (MvPolynomial σ K) :=
    PrimeSpectrum.comap (Ideal.Quotient.mk I)
  let j : PrimeSpectrum A → PrimeSpectrum Q := PrimeSpectrum.comap (algebraMap Q A)
  have hrange : Set.range (i ∘ j) = S := by
    ext p; refine ⟨?_, fun ⟨hpI, hph⟩ ↦ ?_⟩
    · rintro ⟨q, rfl⟩
      exact ⟨fun a ha ↦ by simp [i, j, Ideal.Quotient.eq_zero_iff_mem.2 ha],
        fun hmem ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
          (IsLocalization.Away.algebraMap_isUnit hbar))⟩
    · have hp_range : p ∈ Set.range i := by
        rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
        exact hpI
      obtain ⟨q₀, rfl⟩ := hp_range
      have hq₀_basic : q₀ ∈ (PrimeSpectrum.basicOpen hbar : Set (PrimeSpectrum Q)) := hph
      rw [← PrimeSpectrum.localization_away_comap_range A hbar] at hq₀_basic
      obtain ⟨q, rfl⟩ := hq₀_basic; exact ⟨q, rfl⟩
  have hij_emb : IsEmbedding (i ∘ j) :=
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
      Ideal.Quotient.mk_surjective).isEmbedding.comp
      (PrimeSpectrum.localization_away_isOpenEmbedding A hbar).isEmbedding
  have hS_dim : topologicalKrullDim S = ringKrullDim A := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact ((hij_emb.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.isHomeomorph
      |>.topologicalKrullDim_eq)
  have hpre_dim :
      @topologicalKrullDim
          {x // x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
            {x : σ → K | MvPolynomial.aeval x h ≠ 0}}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
        @topologicalKrullDim
          {x // x ∈ MvPolynomial.pointToPoint (k := K) (K := K) ⁻¹' S}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) :=
    (Homeomorph.setCongr hpre.symm).isHomeomorph.topologicalKrullDim_eq
  rw [hpre_dim, topologicalKrullDim_preimage_pointToPoint_eq hS_lc, hS_dim]
  exact ringKrullDim_localization_away_quotient_eq_of_jacobianSmooth g h hne hsmooth

/-- Over an algebraically closed field `K` and finite types `σ, τ`, if a nonempty locus `V(g) ∩ U`
(with `U` Zariski-open) is Jacobian-smooth at every point `x` in it, its Zariski Krull dimension is
`Fintype.card σ - Fintype.card τ`. -/
theorem topologicalKrullDim_zeroLocus_inter_open_eq_of_jacobianSmooth
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Fintype σ] [Fintype τ]
    (g : τ → MvPolynomial σ K) {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U)
    (hne : (MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩ U).Nonempty)
    (hsmooth : ∀ x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩ U,
      MvPolynomial.IsJacobianSmoothAt g x) :
    @topologicalKrullDim {x // x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩ U}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ((Fintype.card σ - Fintype.card τ : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  obtain ⟨J, hJ⟩ := isOpen_affineZariski_iff.1 hU
  let Z := MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩ U
  let ι := {h : J // (MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
    {x : σ → K | MvPolynomial.aeval x h.val ≠ 0}).Nonempty}
  have hsub (h : ι) : MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
      {x : σ → K | MvPolynomial.aeval x h.val.val ≠ 0} ⊆ Z := fun x ⟨hxg, hxh⟩ ↦ ⟨hxg, by
    by_contra hxU
    exact hxh ((by rw [hJ]; exact hxU : x ∈ MvPolynomial.zeroLocus K J) h.val.val h.val.property)⟩
  let emb (h : ι) : {x // x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
      {x : σ → K | MvPolynomial.aeval x h.val.val ≠ 0}} → {x // x ∈ Z} := Set.inclusion (hsub h)
  have hemb_open (h : ι) : IsOpenEmbedding (emb h) := by
    refine { toIsEmbedding := IsEmbedding.inclusion (hsub h), isOpen_range := ?_ }
    have hrange : Set.range (emb h) = (Subtype.val : {x // x ∈ Z} → σ → K) ⁻¹'
        {x : σ → K | MvPolynomial.aeval x h.val.val ≠ 0} := by
      ext ⟨x, hxZ⟩; simp only [emb, Set.range_inclusion, Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hxZ.1, hx⟩⟩
    exact hrange ▸ (isOpen_affineZariski_basicOpen h.val.val).preimage continuous_subtypeVal
  have hcov : ∀ z : {x // x ∈ Z}, ∃ h : ι, z ∈ Set.range (emb h) := by
    rintro ⟨x, hxg, hxU⟩
    have hx_notJ : x ∉ MvPolynomial.zeroLocus K J := by rw [hJ]; exact Set.notMem_compl_iff.2 hxU
    rw [MvPolynomial.mem_zeroLocus_iff] at hx_notJ; push Not at hx_notJ
    obtain ⟨h, hhJ, hxh⟩ := hx_notJ; exact ⟨⟨⟨h, hhJ⟩, ⟨x, hxg, hxh⟩⟩, ⟨x, hxg, hxh⟩, rfl⟩
  obtain ⟨z₀, hz₀⟩ := hne; obtain ⟨h₀, _⟩ := hcov ⟨z₀, hz₀⟩; have _ : Nonempty ι := ⟨h₀⟩
  have heq_sup : topologicalKrullDim {x // x ∈ Z} = ⨆ h : ι, @topologicalKrullDim
      {x // x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
        {x : σ → K | MvPolynomial.aeval x h.val.val ≠ 0}}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) :=
    TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding emb hemb_open hcov
  have hval (h : ι) : @topologicalKrullDim
      {x // x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
        {x : σ → K | MvPolynomial.aeval x h.val.val ≠ 0}}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ((Fintype.card σ - Fintype.card τ : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_zeroLocus_inter_basicOpen_eq_of_jacobianSmooth g h.val.val h.property
      fun x hx ↦ hsmooth x (hsub h hx)
  exact heq_sup.trans ((iSup_congr hval).trans iSup_const)

/-- Over an algebraically closed field `K` and finite types `σ, τ`, if a nonempty zero locus
`V(g)` is Jacobian-smooth at every point `x ∈ V(g)`, its Zariski Krull dimension is
`Fintype.card σ - Fintype.card τ`. -/
theorem topologicalKrullDim_zeroLocus_eq_of_jacobianSmooth
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Fintype σ] [Fintype τ]
    (g : τ → MvPolynomial σ K)
    (hne : (MvPolynomial.zeroLocus K (Ideal.span (Set.range g))).Nonempty)
    (hsmooth : ∀ x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g)),
      MvPolynomial.IsJacobianSmoothAt g x) :
    @topologicalKrullDim {x // x ∈ MvPolynomial.zeroLocus K (Ideal.span (Set.range g))}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) =
      ((Fintype.card σ - Fintype.card τ : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have h1 : MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) ∩
      {x : σ → K | MvPolynomial.aeval x (1 : MvPolynomial σ K) ≠ 0} =
      MvPolynomial.zeroLocus K (Ideal.span (Set.range g)) := by ext x; simp
  have hdim := topologicalKrullDim_zeroLocus_inter_basicOpen_eq_of_jacobianSmooth g 1
    (by simpa [h1] using hne) (fun x hx ↦ hsmooth x (h1 ▸ hx))
  exact (Homeomorph.setCongr h1).isHomeomorph.topologicalKrullDim_eq.symm.trans hdim

end JacobianSmoothDimension

/-! ### Finite-fiber polynomial maps and product dimension -/

section FiniteFiberAndProduct

/-- Over an algebraically closed field `K` and finite coordinate types `σ, τ`, if `Z ⊆ σ → K` is
Zariski-constructible and every fiber of `f x j := MvPolynomial.eval x (p j)` on `Z` is finite,
then `f '' Z` has the same Zariski Krull dimension as `Z`. -/
theorem topologicalKrullDim_image_eq_of_finite_fibers
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (p : τ → MvPolynomial σ K) {Z : Set (σ → K)}
    (hZ : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) Z)
    (hfin : ∀ y : τ → K, (Z ∩ (fun x j ↦ MvPolynomial.eval x (p j)) ⁻¹' {y}).Finite) :
    @topologicalKrullDim {y // y ∈ (fun x j ↦ MvPolynomial.eval x (p j)) '' Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) =
      @topologicalKrullDim {x // x ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (p j)
  have hf_eq : (fun x j ↦ MvPolynomial.eval x (p j)) = f := by
    ext x j; exact (congrFun (MvPolynomial.aeval_eq_eval x) (p j)).symm
  rw [hf_eq] at hfin ⊢
  by_cases hZne : Z.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hZne; subst hZne
    have _ : IsEmpty (IrreducibleCloseds {y // y ∈ f '' (∅ : Set (σ → K))}) :=
      ⟨fun C ↦ by obtain ⟨⟨_, hy⟩, _⟩ := C.isIrreducible.nonempty; simp at hy⟩
    have _ : IsEmpty (IrreducibleCloseds {x // x ∈ (∅ : Set (σ → K))}) :=
      ⟨fun C ↦ by obtain ⟨⟨_, hx⟩, _⟩ := C.isIrreducible.nonempty; exact hx⟩
    rw [topologicalKrullDim, topologicalKrullDim, Order.krullDim_eq_bot, Order.krullDim_eq_bot]
  have hcl_closed (S : Set (τ → K)) : IsClosed (MvPolynomial.zariskiClosure K S) :=
    isClosed_affineZariski_iff_zariskiClosure.2 ((MvPolynomial.zariskiClosure K).isClosed_iff.1
      ((MvPolynomial.zariskiClosure K).isClosed_closure S))
  refine le_antisymm ?_ ?_
  · let Z₀ : Set (σ → K) := closure Z
    let C' (C : irreducibleComponents Z₀) : Set (σ → K) := Subtype.val '' C.val
    have hC'_closed (C : irreducibleComponents Z₀) : IsClosed (C' C) :=
      isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ C.property)
    have hC'_irr (C : irreducibleComponents Z₀) : IsIrreducible (C' C) :=
      C.property.1.image _ continuous_subtypeVal.continuousOn
    have hZ_sub : f '' Z ⊆ ⋃ C : irreducibleComponents Z₀,
        MvPolynomial.zariskiClosure K (f '' C' C) := by
      rintro _ ⟨x, hxZ, rfl⟩
      have hx_cl : (⟨x, subset_closure hxZ⟩ : Z₀) ∈ ⋃₀ irreducibleComponents Z₀ := by
        rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx_cl
      exact Set.mem_iUnion.2 ⟨⟨C, hC⟩, (MvPolynomial.zariskiClosure K).le_closure _
        ⟨x, ⟨⟨x, subset_closure hxZ⟩, hxC, rfl⟩, rfl⟩⟩
    have _ : Finite (irreducibleComponents Z₀) :=
      (NoetherianSpace.finite_irreducibleComponents (α := Z₀)).to_subtype
    refine (topologicalKrullDim_iUnion_le (fun C ↦ hcl_closed _) hZ_sub).trans (iSup_le fun C ↦ ?_)
    have hle_ring : ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' C' C)) ≤
        ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K (C' C)) := by
      let A := MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' C' C)
      let B := MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K (C' C)
      let _ : IsDomain A := (Ideal.Quotient.isDomain_iff_prime _).2
        (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1
          (isIrreducible_affineZariski_image_poly p (hC'_irr C)))
      let _ : IsDomain B := (Ideal.Quotient.isDomain_iff_prime _).2
        (isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 (hC'_irr C))
      have _ : Algebra.FiniteType K A :=
        Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)
      have _ : Algebra.FiniteType K B :=
        Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)
      let g_pull : MvPolynomial τ K →ₐ[K] B := (Ideal.Quotient.mkₐ K _).comp (MvPolynomial.aeval p)
      have hker (q : MvPolynomial τ K) :
          g_pull q = 0 ↔ q ∈ MvPolynomial.vanishingIdeal K (f '' C' C) := by
        change Ideal.Quotient.mk _ (MvPolynomial.aeval p q) = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem]
        simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_image, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        refine forall₂_congr fun x _ ↦ ?_
        have hcomp :=
          DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) p (MvPolynomial.aeval x)) q
        change MvPolynomial.aeval x (MvPolynomial.aeval p q) = MvPolynomial.aeval (f x) q at hcomp
        rw [hcomp]
      let ψ : A →ₐ[K] B := Ideal.Quotient.liftₐ _ g_pull fun q hq ↦ (hker q).2 hq
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]; intro a ha
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
        change ψ (Ideal.Quotient.mk _ q) = 0 at ha; rw [Ideal.Quotient.liftₐ_apply] at ha
        exact (Ideal.Quotient.eq_zero_iff_mem).2 ((hker q).1 ha)
      have hfin_tr : Algebra.trdeg K B < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
      have hnat := Cardinal.toNat_le_toNat (lift_trdeg_le_of_injective ψ hψ_inj)
        (Cardinal.lift_lt_aleph0.2 hfin_tr)
      simp only [Cardinal.toNat_lift] at hnat
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg K A, TauCeti.ringKrullDim_eq_toNat_trdeg K B]
      exact_mod_cast hnat
    have hcl_eq : Z₀ = MvPolynomial.zariskiClosure K Z := closure_affineZariski_eq_zariskiClosure Z
    calc
      @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K (f '' C' C)} _
          = ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' C' C)) := by
            rw [topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed (hcl_closed _),
              MvPolynomial.vanishingIdeal_zariskiClosure]
      _ ≤ ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K (C' C)) := hle_ring
      _ = @topologicalKrullDim {x // x ∈ C' C} _ :=
            (topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed (hC'_closed C)).symm
      _ ≤ @topologicalKrullDim {x // x ∈ Z₀} _ :=
            topologicalKrullDim_subspace_mono (by rintro _ ⟨w, _, rfl⟩; exact w.property)
      _ = @topologicalKrullDim {x // x ∈ Z} _ := by
            rw [(Homeomorph.setCongr hcl_eq).isHomeomorph.topologicalKrullDim_eq]
            exact (topologicalKrullDim_zariskiClosure_of_isConstructible hZ).symm
  · rw [topologicalKrullDim_zariskiClosure_of_isConstructible hZ,
      ← closure_affineZariski_eq_zariskiClosure,
      TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
    refine iSup_le fun C ↦ ?_
    obtain ⟨u₀, hU₀_ne, hU₀_sub, hC'_closed, hC'_irr⟩ :=
      exists_basicOpen_subset_inter_irreducibleComponent hZ C
    let U₀ : Set (σ → K) := (Subtype.val '' C.val) ∩ {x : σ → K | MvPolynomial.aeval x u₀ ≠ 0}
    have hring_le := ringKrullDim_le_of_finite_fibers_irreducible p hC'_closed hC'_irr hU₀_ne
      fun y ↦ (hfin y).subset (Set.inter_subset_inter_left _ hU₀_sub)
    have hU₀_img_cons :
        @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ) (f '' U₀) :=
      isConstructible_affineZariski_image_polynomialMap p
        ((isConstructible_affineZariski_of_isClosed hC'_closed).inter
          (isConstructible_affineZariski_of_isOpen (isOpen_affineZariski_basicOpen u₀)))
    calc
      topologicalKrullDim C.val = topologicalKrullDim (Subtype.val '' C.val) :=
        IsEmbedding.subtypeVal.homeomorphImage C.val |>.isHomeomorph.topologicalKrullDim_eq
      _ = ringKrullDim (MvPolynomial σ K ⧸ MvPolynomial.vanishingIdeal K (Subtype.val '' C.val)) :=
        topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed hC'_closed
      _ ≤ ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.vanishingIdeal K (f '' U₀)) := hring_le
      _ = @topologicalKrullDim {y // y ∈ MvPolynomial.zariskiClosure K (f '' U₀)} _ := by
          rw [← MvPolynomial.vanishingIdeal_zariskiClosure (k := K) (f '' U₀)]
          exact (topologicalKrullDim_eq_ringKrullDim_vanishingIdeal_of_isClosed (hcl_closed _)).symm
      _ = @topologicalKrullDim {y // y ∈ f '' U₀} _ :=
          (topologicalKrullDim_zariskiClosure_of_isConstructible hU₀_img_cons).symm
      _ ≤ @topologicalKrullDim {y // y ∈ f '' Z} _ :=
          topologicalKrullDim_subspace_mono (Set.image_mono hU₀_sub)

/-- Zariski-closure corollary of `topologicalKrullDim_image_eq_of_finite_fibers`. -/
theorem topologicalKrullDim_zariskiClosure_image_eq_of_finite_fibers
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    (p : τ → MvPolynomial σ K) {Z : Set (σ → K)}
    (hZ : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) Z)
    (hfin : ∀ y : τ → K, (Z ∩ (fun x j ↦ MvPolynomial.eval x (p j)) ⁻¹' {y}).Finite) :
    @topologicalKrullDim
        {y // y ∈ MvPolynomial.zariskiClosure K ((fun x j ↦ MvPolynomial.eval x (p j)) '' Z)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) =
      @topologicalKrullDim {x // x ∈ Z}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) := by
  let f : (σ → K) → (τ → K) := fun x j ↦ MvPolynomial.aeval x (p j)
  have hf_eq : (fun x j ↦ MvPolynomial.eval x (p j)) = f := by
    ext x j; exact (congrFun (MvPolynomial.aeval_eq_eval x) (p j)).symm
  have hfZ_cons : @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.eval x (p j)) '' Z) := by
    rw [hf_eq]; exact isConstructible_affineZariski_image_polynomialMap p hZ
  rw [← topologicalKrullDim_zariskiClosure_of_isConstructible hfZ_cons]
  exact topologicalKrullDim_image_eq_of_finite_fibers p hZ hfin

private lemma zariskiClosure_prod_eq {K σ τ : Type*} [Field K]
    (S : Set (σ → K)) (T : Set (τ → K)) :
    MvPolynomial.zariskiClosure K {z : (σ ⊕ τ) → K | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T} =
      {z : (σ ⊕ τ) → K | z ∘ Sum.inl ∈ MvPolynomial.zariskiClosure K S ∧
          z ∘ Sum.inr ∈ MvPolynomial.zariskiClosure K T} := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let _ : TopologicalSpace ((σ ⊕ τ) → K) := affineZariskiTopology K (σ ⊕ τ)
  refine subset_antisymm ?_ ?_
  · rw [← closure_affineZariski_eq_zariskiClosure]
    refine closure_minimal (fun z ⟨hzS, hzT⟩ ↦ ⟨(MvPolynomial.zariskiClosure K).le_closure S hzS,
      (MvPolynomial.zariskiClosure K).le_closure T hzT⟩) ?_
    have hcl_S : IsClosed (MvPolynomial.zariskiClosure K S) :=
      isClosed_affineZariski_iff_zariskiClosure.2 ((MvPolynomial.zariskiClosure K).isClosed_iff.1
        ((MvPolynomial.zariskiClosure K).isClosed_closure S))
    have hcl_T : IsClosed (MvPolynomial.zariskiClosure K T) :=
      isClosed_affineZariski_iff_zariskiClosure.2 ((MvPolynomial.zariskiClosure K).isClosed_iff.1
        ((MvPolynomial.zariskiClosure K).isClosed_closure T))
    exact (hcl_S.preimage (continuous_precomp_affineZariski Sum.inl)).inter
      (hcl_T.preimage (continuous_precomp_affineZariski Sum.inr))
  · rintro z ⟨hzS, hzT⟩; rw [MvPolynomial.mem_zariskiClosure_iff]; intro p hp
    have hinl (x₀ : σ → K) (hx₀ : x₀ ∈ S) :
        MvPolynomial.aeval (Sum.elim x₀ (z ∘ Sum.inr)) p = 0 := by
      let q_τ : MvPolynomial τ K :=
        MvPolynomial.aeval (Sum.elim (fun s ↦ MvPolynomial.C (x₀ s)) MvPolynomial.X) p
      have hq_eval (y : τ → K) :
          MvPolynomial.aeval y q_τ = MvPolynomial.aeval (Sum.elim x₀ y) p := by
        have h1 := MvPolynomial.comp_aeval_apply
          (Sum.elim (fun s ↦ MvPolynomial.C (x₀ s)) MvPolynomial.X) (MvPolynomial.aeval y) p
        have heq : (fun i ↦ MvPolynomial.aeval y
            (Sum.elim (fun s ↦ MvPolynomial.C (x₀ s)) MvPolynomial.X i)) = Sum.elim x₀ y := by
          ext u; cases u <;> simp
        exact heq ▸ h1
      rw [← hq_eval]
      exact MvPolynomial.mem_zariskiClosure_iff.1 hzT q_τ fun y hy ↦
        (hq_eval y).symm ▸ hp (Sum.elim x₀ y) ⟨by simpa using hx₀, by simpa using hy⟩
    let q_σ : MvPolynomial σ K :=
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (z (.inr t)))) p
    have hq_eval (x : σ → K) :
        MvPolynomial.aeval x q_σ = MvPolynomial.aeval (Sum.elim x (z ∘ Sum.inr)) p := by
      have h1 := MvPolynomial.comp_aeval_apply
        (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (z (.inr t)))) (MvPolynomial.aeval x) p
      have heq : (fun i ↦ MvPolynomial.aeval x
          (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (z (.inr t))) i)) =
          Sum.elim x (z ∘ Sum.inr) := by ext u; cases u <;> simp
      exact heq ▸ h1
    have hzeq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext u; cases u <;> rfl
    rw [hzeq, ← hq_eval]
    exact MvPolynomial.mem_zariskiClosure_iff.1 hzS q_σ fun x hx ↦ (hq_eval x).symm ▸ hinl x hx

/-- Over an algebraically closed field `K` and finite coordinate types `σ, τ`, the Zariski Krull
dimension of `{z : (σ ⊕ τ) → K | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}` for Zariski-constructible
sets `S, T` equals the sum of their Zariski Krull dimensions. -/
theorem topologicalKrullDim_prod_affineZariski
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set (σ → K)} {T : Set (τ → K)}
    (hS : @Topology.IsConstructible (σ → K) (affineZariskiTopology K σ) S)
    (hT : @Topology.IsConstructible (τ → K) (affineZariskiTopology K τ) T) :
    @topologicalKrullDim {z : (σ ⊕ τ) → K | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (σ ⊕ τ))) =
      @topologicalKrullDim {x // x ∈ S}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ)) +
        @topologicalKrullDim {y // y ∈ T}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K τ)) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let _ : TopologicalSpace ((σ ⊕ τ) → K) := affineZariskiTopology K (σ ⊕ τ)
  let P : Set ((σ ⊕ τ) → K) := {z | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}
  have hP_cons : @Topology.IsConstructible ((σ ⊕ τ) → K) (affineZariskiTopology K (σ ⊕ τ)) P :=
    (isConstructible_affineZariski_preimage_precomp Sum.inl hS).inter
      (isConstructible_affineZariski_preimage_precomp Sum.inr hT)
  let J₁ : Ideal (MvPolynomial σ K) := MvPolynomial.vanishingIdeal K S
  let J₂ : Ideal (MvPolynomial τ K) := MvPolynomial.vanishingIdeal K T
  let I : Ideal (MvPolynomial (σ ⊕ τ) K) :=
    J₁.map (MvPolynomial.rename (R := K) Sum.inl).toRingHom ⊔
      J₂.map (MvPolynomial.rename (R := K) Sum.inr).toRingHom
  have hcl_P : MvPolynomial.zariskiClosure K P = MvPolynomial.zeroLocus K I := by
    rw [zariskiClosure_prod_eq]; ext z
    simp only [Set.mem_ofPred_eq, MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
    refine ⟨fun ⟨hz₁, hz₂⟩ r hr ↦ ?_, fun hz ↦ ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩⟩
    · have hker : I ≤ MvPolynomial.vanishingIdeal K {z} := sup_le
        (Ideal.map_le_iff_le_comap.2 fun p hpJ ↦ by
          change MvPolynomial.rename Sum.inl p ∈ MvPolynomial.vanishingIdeal K {z}
          rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_rename]
          exact hz₁ p hpJ)
        (Ideal.map_le_iff_le_comap.2 fun q hqJ ↦ by
          change MvPolynomial.rename Sum.inr q ∈ MvPolynomial.vanishingIdeal K {z}
          rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_rename]
          exact hz₂ q hqJ)
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff z r).1 (hker hr)
    · have h := hz (MvPolynomial.rename Sum.inl p) (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp))
      rwa [MvPolynomial.aeval_rename] at h
    · have h := hz (MvPolynomial.rename Sum.inr q) (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hq))
      rwa [MvPolynomial.aeval_rename] at h
  have _ : IsNoetherianRing (MvPolynomial σ K ⧸ J₁) := Algebra.FiniteType.isNoetherianRing K _
  have _ : Algebra.FiniteType K (MvPolynomial σ K ⧸ J₁) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K J₁)
  have _ : Algebra.FiniteType K (MvPolynomial τ K ⧸ J₂) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K J₂)
  have hdim_eq :
      ringKrullDim ((MvPolynomial σ K ⧸ J₁) ⊗[K] (MvPolynomial τ K ⧸ J₂)) =
        ringKrullDim (MvPolynomial (σ ⊕ τ) K ⧸ I) :=
    ringKrullDim_eq_of_ringEquiv (MvPolynomial.quotientTensorQuotientEquivSum J₁ J₂).toRingEquiv
  rw [topologicalKrullDim_zariskiClosure_of_isConstructible hP_cons,
    topologicalKrullDim_zariskiClosure_of_isConstructible hS,
    topologicalKrullDim_zariskiClosure_of_isConstructible hT,
    (Homeomorph.setCongr hcl_P).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_zeroLocus_eq_ringKrullDim I, ← hdim_eq,
    TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType,
    MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply,
    topologicalKrullDim_zeroLocus_eq_ringKrullDim J₁,
    topologicalKrullDim_zeroLocus_eq_ringKrullDim J₂]

end FiniteFiberAndProduct

/-! ### Positive and sharpness witnesses over `ℂ` -/

section Witnesses

/-- Positive smoothness witness: `{x : Fin 2 → ℂ | x 0 * x 1 = 1}` has Zariski dimension `1`. -/
theorem topologicalKrullDim_hyperbola_complex :
    @topologicalKrullDim {x : Fin 2 → ℂ // x ∈ {x : Fin 2 → ℂ | x 0 * x 1 = 1}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) = 1 := by
  let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
  let g : Fin 1 → MvPolynomial (Fin 2) ℂ := fun _ ↦ MvPolynomial.X 0 * MvPolynomial.X 1 - 1
  have hZ : MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g)) =
      {x : Fin 2 → ℂ | x 0 * x 1 = 1} := by
    ext x; simp [g, MvPolynomial.zeroLocus_span, sub_eq_zero]
  have hne : (MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g))).Nonempty :=
    ⟨![1, 1], hZ ▸ by simp⟩
  have hsmooth : ∀ x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g)),
      MvPolynomial.IsJacobianSmoothAt g x := fun x hx ↦ by
    rw [MvPolynomial.isJacobianSmoothAt_iff]
    refine ⟨by simpa [← TauCeti.affineZeroLocus_map_eq_zeroLocus (k := ℂ)] using hx, ?_⟩
    rw [hZ] at hx; have hx1 : x 1 ≠ 0 := fun h0 ↦ by simp [h0] at hx
    exact Matrix.mulVec_surjective_iff_rank_eq_card.1 fun y ↦ ⟨![y 0 / x 1, 0], by
      ext i; fin_cases i
      change (TauCeti.jacobiMatrixAt g x).mulVec ![y 0 / x 1, 0] 0 = y 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply, g,
        map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_one,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero,
        sub_zero, map_mul, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hx1]⟩
  rw [← (Homeomorph.setCongr hZ).isHomeomorph.topologicalKrullDim_eq]
  simpa using topologicalKrullDim_zeroLocus_eq_of_jacobianSmooth g hne hsmooth

/-- Non-reduced ideal witness: `V(X 0 ^ 2) ⊆ Fin 2 → ℂ` has exact Zariski dimension `1`. -/
theorem topologicalKrullDim_doubleLine_complex :
    @topologicalKrullDim
        {x : Fin 2 → ℂ //
          x ∈ MvPolynomial.zeroLocus ℂ
            (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2})}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) = 1 := by
  let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
  let g : Fin 1 → MvPolynomial (Fin 2) ℂ := fun _ ↦ MvPolynomial.X 0
  have hZ : MvPolynomial.zeroLocus ℂ
      (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2}) =
      MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g)) := by
    ext x; simp [g, MvPolynomial.zeroLocus_span]
  have hne : (MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g))).Nonempty :=
    ⟨![0, 0], by simp [g, MvPolynomial.zeroLocus_span]⟩
  have hsmooth : ∀ x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g)),
      MvPolynomial.IsJacobianSmoothAt g x := fun x hx ↦
    MvPolynomial.isJacobianSmoothAt_iff.2
      ⟨by simpa [← TauCeti.affineZeroLocus_map_eq_zeroLocus (k := ℂ)] using hx,
        Matrix.mulVec_surjective_iff_rank_eq_card.1 fun y ↦ ⟨![y 0, 0], by
          ext i; fin_cases i
          simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply]⟩⟩
  rw [(Homeomorph.setCongr hZ).isHomeomorph.topologicalKrullDim_eq]
  simpa using topologicalKrullDim_zeroLocus_eq_of_jacobianSmooth g hne hsmooth

/-- At every point of `V(X 0 ^ 2) ⊆ Fin 2 → ℂ`, `X 0 ^ 2` fails to be Jacobian-smooth. -/
theorem not_isJacobianSmoothAt_doubleLine_complex :
    ∀ x ∈ MvPolynomial.zeroLocus ℂ
        (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2}),
      ¬ MvPolynomial.IsJacobianSmoothAt
        (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2) x := by
  intro x hx hsm
  have hx0 : x 0 = 0 := by
    simpa [map_pow, MvPolynomial.aeval_X] using hx (MvPolynomial.X 0 ^ 2) (Ideal.subset_span rfl)
  obtain ⟨v, hv⟩ := (MvPolynomial.isJacobianSmoothAt_iff_mulVec_surjective.1 hsm).2 1
  have h0 := congrFun hv 0
  simp [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, MvPolynomial.pderiv_X, sq, hx0]
    at h0

/-- Sharpness witness for `IsJacobianSmoothAt`: for `g = ![X 0, X 0 ^ 2]` on `Fin 2 → ℂ`, `V(g)` is
nonempty, nowhere Jacobian-smooth, and has dimension `1 ≠ 2 - 2 = 0`. -/
theorem jacobianSmooth_sharpness_overdetermined_complex :
    let g : Fin 2 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 0 ^ 2]
    (MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g))).Nonempty ∧
      (∀ x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g)),
        ¬ MvPolynomial.IsJacobianSmoothAt g x) ∧
      @topologicalKrullDim {x // x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g))}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) = 1 ∧
      @topologicalKrullDim {x // x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g))}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) ≠
        ((Fintype.card (Fin 2) - Fintype.card (Fin 2) : ℕ) : WithBot ℕ∞) := by
  intro g
  let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
  have hZ : MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g)) =
      MvPolynomial.zeroLocus ℂ
        (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2}) := by
    ext x; simp only [g, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_range,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_singleton_iff]
    refine ⟨fun h p hp ↦ hp ▸ h (MvPolynomial.X 0 ^ 2) (.inr rfl), fun h p hp ↦ ?_⟩
    have h0 : x 0 = 0 := by simpa using h (MvPolynomial.X 0 ^ 2) rfl
    rcases hp with rfl | rfl <;> simp [h0]
  have hdim1 :
      @topologicalKrullDim {x // x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g))}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) = 1 :=
    (Homeomorph.setCongr hZ).isHomeomorph.topologicalKrullDim_eq.trans
      topologicalKrullDim_doubleLine_complex
  refine ⟨⟨0, by simp [g, MvPolynomial.zeroLocus_span]⟩, fun x hx hsm ↦ ?_, hdim1, ?_⟩
  · have hx0 : x 0 = 0 := by simpa [g] using hx (g 0) (Ideal.subset_span ⟨0, rfl⟩)
    obtain ⟨v, hv⟩ := (MvPolynomial.isJacobianSmoothAt_iff_mulVec_surjective.1 hsm).2 ![0, 1]
    have h1 := congrFun hv 1
    simp [g, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, MvPolynomial.pderiv_X, sq,
      hx0] at h1
  · rw [hdim1]
    simp

/-- On `f = X 1 ^ 2 - X 0 ^ 3 - X 0 ^ 2`, `0` fails Jacobian smoothness, while `V(f) ∩ D(X 1)`
is Jacobian-smooth everywhere and has Zariski dimension `1`. -/
theorem topologicalKrullDim_nodalCubic_away_complex :
    let f : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 ^ 2
    ¬ MvPolynomial.IsJacobianSmoothAt (fun _ : Fin 1 ↦ f) (0 : Fin 2 → ℂ) ∧
      (∀ x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range (fun _ : Fin 1 ↦ f))) ∩
          {x : Fin 2 → ℂ | MvPolynomial.aeval x (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0},
        MvPolynomial.IsJacobianSmoothAt (fun _ : Fin 1 ↦ f) x) ∧
      @topologicalKrullDim
          {x : Fin 2 → ℂ //
            x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range (fun _ : Fin 1 ↦ f))) ∩
              {x : Fin 2 → ℂ |
                MvPolynomial.aeval x (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0}}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2))) = 1 := by
  intro f
  let g : Fin 1 → MvPolynomial (Fin 2) ℂ := fun _ ↦ f
  have hsmooth : ∀ x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g)) ∩
      {x : Fin 2 → ℂ | MvPolynomial.aeval x (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0},
      MvPolynomial.IsJacobianSmoothAt g x := fun x ⟨hxg, hxh⟩ ↦ by
    rw [MvPolynomial.isJacobianSmoothAt_iff]
    refine ⟨by simpa [← TauCeti.affineZeroLocus_map_eq_zeroLocus (k := ℂ)] using hxg, ?_⟩
    have hx1 : x 1 ≠ 0 := by simpa using hxh
    exact Matrix.mulVec_surjective_iff_rank_eq_card.1 fun y ↦ ⟨![0, y 0 / (2 * x 1)], by
      ext i; fin_cases i
      change (TauCeti.jacobiMatrixAt g x).mulVec ![0, y 0 / (2 * x 1)] 0 = y 0
      simp [g, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.jacobiMatrixAt_apply]
      field_simp [hx1]⟩
  refine ⟨fun hsm ↦ ?_, hsmooth, ?_⟩
  · obtain ⟨v, hv⟩ := (MvPolynomial.isJacobianSmoothAt_iff_mulVec_surjective.1 hsm).2 1
    have h0 := congrFun hv 0
    simp [f, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, MvPolynomial.pderiv_X] at h0
  · have hne : (MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range g)) ∩
        {x : Fin 2 → ℂ |
          MvPolynomial.aeval x (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0}).Nonempty := by
      refine ⟨![-2, 2 * Complex.I], ?_, by simp [Complex.I_ne_zero]⟩
      rw [MvPolynomial.zeroLocus_span]; rintro _ ⟨_, rfl⟩
      simp only [g, f, map_sub, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [mul_pow, Complex.I_sq]; norm_num
    simpa using topologicalKrullDim_zeroLocus_inter_basicOpen_eq_of_jacobianSmooth g
      (MvPolynomial.X 1) hne hsmooth

/-- Finite-fiber projection witness: projecting `{x : Fin 2 → ℂ | x 0 * x 1 = 1}` onto `x 0`
has subsingleton (hence finite) fibers and exact Zariski dimension `1`. -/
theorem topologicalKrullDim_proj_hyperbola_complex :
    (∀ y : Fin 1 → ℂ,
      ({x : Fin 2 → ℂ | x 0 * x 1 = 1} ∩
        (fun x : Fin 2 → ℂ ↦ fun _ : Fin 1 ↦ MvPolynomial.eval x (MvPolynomial.X 0)) ⁻¹'
          {y}).Subsingleton) ∧
    (∀ y : Fin 1 → ℂ,
      ({x : Fin 2 → ℂ | x 0 * x 1 = 1} ∩
        (fun x : Fin 2 → ℂ ↦ fun _ : Fin 1 ↦ MvPolynomial.eval x (MvPolynomial.X 0)) ⁻¹'
          {y}).Finite) ∧
    @topologicalKrullDim
        {y : Fin 1 → ℂ //
          y ∈ (fun x : Fin 2 → ℂ ↦ fun _ : Fin 1 ↦ MvPolynomial.eval x (MvPolynomial.X 0)) ''
            {x : Fin 2 → ℂ | x 0 * x 1 = 1}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 1))) = 1 := by
  let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
  let Z : Set (Fin 2 → ℂ) := {x | x 0 * x 1 = 1}
  have hZ_closed : IsClosed Z :=
    isClosed_affineZariski_iff.2 ⟨Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}, by
      ext x; simp [Z, MvPolynomial.zeroLocus_span, sub_eq_zero]⟩
  have hsub : ∀ y : Fin 1 → ℂ,
      (Z ∩ (fun x : Fin 2 → ℂ ↦ fun _ : Fin 1 ↦ MvPolynomial.eval x (MvPolynomial.X 0)) ⁻¹'
        {y}).Subsingleton := fun y a ha b hb ↦ by
    have ha0 : a 0 = y 0 := by simpa using congrFun ha.2 0
    have hb0 : b 0 = y 0 := by simpa using congrFun hb.2 0
    have ha_mul : a 0 * a 1 = 1 := ha.1; have hb_mul : b 0 * b 1 = 1 := hb.1
    ext i; fin_cases i
    · exact ha0.trans hb0.symm
    · exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ha_mul)
        (ha_mul.trans (hb_mul.symm.trans (by dsimp; rw [hb0, ← ha0])))
  have hfin : ∀ y : Fin 1 → ℂ,
      (Z ∩ (fun x : Fin 2 → ℂ ↦ fun _ : Fin 1 ↦ MvPolynomial.eval x (MvPolynomial.X 0)) ⁻¹'
        {y}).Finite := fun y ↦ (hsub y).finite
  refine ⟨hsub, hfin, ?_⟩
  rw [topologicalKrullDim_image_eq_of_finite_fibers (fun _ ↦ MvPolynomial.X 0)
    (isConstructible_affineZariski_of_isClosed hZ_closed) hfin]
  exact topologicalKrullDim_hyperbola_complex

/-- Sharpness witness for finite fibers: the constant map `Fin 1 → ℂ → Fin 1 → ℂ` (`x ↦ 0`)
has an infinite fiber over `0` and drops Zariski dimension from `1` to `0`. -/
theorem exists_polynomialMap_infinite_fiber_dim_drop_complex :
    ∃ p : Fin 1 → MvPolynomial (Fin 1) ℂ,
      ((fun x : Fin 1 → ℂ ↦ fun j ↦ MvPolynomial.eval x (p j)) ⁻¹' {0}).Infinite ∧
      @topologicalKrullDim (Fin 1 → ℂ) (affineZariskiTopology ℂ (Fin 1)) = 1 ∧
      @topologicalKrullDim
          {y : Fin 1 → ℂ // y ∈ (fun x : Fin 1 → ℂ ↦ fun j ↦ MvPolynomial.eval x (p j)) ''
            Set.univ}
          (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 1))) = 0 := by
  have hinf_fiber :
      ((fun x : Fin 1 → ℂ ↦
          fun j : Fin 1 ↦ MvPolynomial.eval x ((0 : Fin 1 → MvPolynomial (Fin 1) ℂ) j)) ⁻¹'
        {0}).Infinite := by
    have hpre :
        (fun x : Fin 1 → ℂ ↦
            fun j : Fin 1 ↦ MvPolynomial.eval x ((0 : Fin 1 → MvPolynomial (Fin 1) ℂ) j)) ⁻¹'
          {0} = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      ext j
      simp
    rw [hpre]
    exact Set.infinite_of_injective_forall_mem
      (f := fun (n : ℕ) (_ : Fin 1) ↦ (n : ℂ))
      (fun _ _ hmn ↦ Nat.cast_injective (congrFun hmn 0))
      (fun _ ↦ Set.mem_univ _)
  refine ⟨0, hinf_fiber,
    by simpa using topologicalKrullDim_affineZariski_eq (K := ℂ) (σ := Fin 1), ?_⟩
  let _ : TopologicalSpace (Fin 1 → ℂ) := affineZariskiTopology ℂ (Fin 1)
  have himg :
      (fun x : Fin 1 → ℂ ↦
          fun j : Fin 1 ↦ MvPolynomial.eval x ((0 : Fin 1 → MvPolynomial (Fin 1) ℂ) j)) ''
        Set.univ = ({0} : Set (Fin 1 → ℂ)) := by
    ext y
    simp only [Set.mem_image, Set.mem_univ, Pi.zero_apply, map_zero, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hy ↦ ⟨0, hy.symm⟩⟩
  rw [(Homeomorph.setCongr himg).isHomeomorph.topologicalKrullDim_eq]
  have _ : IrreducibleSpace ({0} : Set (Fin 1 → ℂ)) :=
    Subtype.irreducibleSpace isIrreducible_singleton
  have _ : T0Space ({0} : Set (Fin 1 → ℂ)) := by
    have _ : T1Space (Fin 1 → ℂ) := t1Space_affineZariski; infer_instance
  rw [TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton]
  exact inferInstance

/-- Product witness: the product of two complex hyperbolas in `(Fin 2 ⊕ Fin 2) → ℂ` has
exact Zariski topological Krull dimension `2`. -/
theorem topologicalKrullDim_prod_hyperbola_complex :
    @topologicalKrullDim
        {z : Fin 2 ⊕ Fin 2 → ℂ |
          z ∘ Sum.inl ∈ {x : Fin 2 → ℂ | x 0 * x 1 = 1} ∧
            z ∘ Sum.inr ∈ {x : Fin 2 → ℂ | x 0 * x 1 = 1}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 ⊕ Fin 2))) = 2 := by
  let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
  let Z : Set (Fin 2 → ℂ) := {x | x 0 * x 1 = 1}
  have hZ_closed : IsClosed Z :=
    isClosed_affineZariski_iff.2 ⟨Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 - 1}, by
      ext x; simp [Z, MvPolynomial.zeroLocus_span, sub_eq_zero]⟩
  have hZ_cons : @Topology.IsConstructible (Fin 2 → ℂ) (affineZariskiTopology ℂ (Fin 2)) Z :=
    isConstructible_affineZariski_of_isClosed hZ_closed
  rw [topologicalKrullDim_prod_affineZariski hZ_cons hZ_cons,
    topologicalKrullDim_hyperbola_complex]
  norm_num

end Witnesses

end AlgebraicGeometry
