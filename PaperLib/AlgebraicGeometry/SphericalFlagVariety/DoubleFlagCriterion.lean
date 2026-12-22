module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.DoubleFlagOrbit
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Tangent.KrullDimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Product
import TauCeti.Algebra.AlgebraicGroup.Tangent.Map
import TauCeti.Algebra.AlgebraicGroup.Tangent.Regularity
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints
import TauCeti.AlgebraicGeometry.Group.Cartier
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Smooth
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Stabilizer
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.TangentSpace.Dimension
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.KrullDimension
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Orbit-Dimension and Lie-Differential Criterion for Spherical Double Flag Varieties

This module proves the exact equivalence between the dense Zariski-open Borel orbit condition
`HasOpenBorelDoubleFlagOrbit D K J J` and the Lie-algebraic surjectivity condition
`t.IsLieSphericalDoubleFlag ht K J` over an algebraically closed field `K` of characteristic `0`,
together with the induced rational-invariant obstruction for `IsLieSphericalDoubleFlag`.

## Main declarations

Under `TauCeti.DynkinType.ChevalleyDatum`:
- `hasOpenBorelDoubleFlagOrbit_iff_isLieSphericalDoubleFlag`:
  `HasOpenBorelDoubleFlagOrbit D K J J ↔ t.IsLieSphericalDoubleFlag ht K J`.
- `not_isLieSphericalDoubleFlag_of_rationalInvariant`:
  a nonconstant rational invariant for `(B × P_J × P_J)` on `G_D × G_D` refutes
  `t.IsLieSphericalDoubleFlag ht K J`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite WithConv
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic
open scoped TensorProduct

namespace TauCeti.DynkinType.ChevalleyDatum

/-! ### Smooth Orbit-Dimension Criterion via Stabilizer Pushout -/

section OrbitDimension

/-- In an irreducible space of finite topological Krull dimension `d`, any closed subset of
topological Krull dimension `d` is the whole space. -/
private theorem closure_eq_univ_of_topologicalKrullDim_eq {Y : Type*} [TopologicalSpace Y]
    [IrreducibleSpace Y] {Z : Set Y} (hZc : IsClosed Z) {d : ℕ}
    (hY : topologicalKrullDim Y = d) (hZ : topologicalKrullDim Z = d) :
    Z = Set.univ := by
  by_contra hne
  let mapC (C : TopologicalSpace.IrreducibleCloseds Z) :
      TopologicalSpace.IrreducibleCloseds Y :=
    ⟨Subtype.val '' C.carrier,
      C.isIrreducible.image Subtype.val continuous_subtypeVal.continuousOn,
      hZc.isClosedEmbedding_subtypeVal.isClosedMap _ C.isClosed⟩
  have hmap_strict : StrictMono mapC := by
    intro C₁ C₂ hlt
    change (Subtype.val '' C₁.carrier : Set Y) ⊂ Subtype.val '' C₂.carrier
    exact Set.ssubset_iff_subset_ne.mpr
      ⟨Set.image_mono hlt.le, fun heq ↦
        hlt.ne (TopologicalSpace.IrreducibleCloseds.ext
          (Set.image_injective.mpr Subtype.val_injective heq))⟩
  let topC : TopologicalSpace.IrreducibleCloseds Y :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩
  have hstep : ∀ p : LTSeries (TopologicalSpace.IrreducibleCloseds Z), p.length + 1 ≤ d := by
    intro p
    have hlt : mapC p.last < topC := by
      refine lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ hne ?_
      have hsub : (Subtype.val '' p.last.carrier : Set Y) ⊆ Z :=
        Subtype.coe_image_subset Z _
      exact Set.eq_univ_of_subset hsub (by simpa [mapC, topC] using heq)
    let q : LTSeries (TopologicalSpace.IrreducibleCloseds Y) :=
      (p.map mapC hmap_strict).snoc topC hlt
    have hq_le : (q.length : WithBot ℕ∞) ≤ topologicalKrullDim Y :=
      le_iSup (fun r : LTSeries (TopologicalSpace.IrreducibleCloseds Y) ↦
        (r.length : WithBot ℕ∞)) q
    rw [hY] at hq_le; exact_mod_cast hq_le
  rcases d with _ | m
  · have hbot : topologicalKrullDim Z = ⊥ := by
      rw [topologicalKrullDim, Order.krullDim]
      exact le_antisymm (iSup_le fun p ↦ absurd (hstep p) (Nat.not_succ_le_zero _)) bot_le
    rw [hbot] at hZ; exact absurd hZ (by simp)
  · have hle : topologicalKrullDim Z ≤ (m : WithBot ℕ∞) := by
      rw [topologicalKrullDim, Order.krullDim]
      refine iSup_le fun p ↦ ?_
      have := Nat.lt_succ_iff.mp (hstep p)
      exact_mod_cast this
    rw [hZ] at hle; have : m + 1 ≤ m := by exact_mod_cast hle
    omega

/-- Pullback of counit-valued derivations along a `K`-algebra hom intertwining counits. -/
private noncomputable def counitDerivationPullback {K H_X H_A : Type u} [Field K]
    [CommRing H_X] [HopfAlgebra K H_X] [CommRing H_A] [HopfAlgebra K H_A]
    (φ : H_X →ₐ[K] H_A)
    (hε : ∀ x, Coalgebra.counit (R := K) (φ x) = Coalgebra.counit (R := K) x) :
    Derivation K H_A (Bialgebra.CounitAlgebra K H_A K) →ₗ[K]
      Derivation K H_X (Bialgebra.CounitAlgebra K H_X K) where
  toFun d :=
    { toFun := fun x ↦
        (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
          (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d (φ x)))
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add, map_add]
      map_smul' := fun r x ↦ by
        rw [map_smul, d.map_smul, map_smul, map_smul, RingHom.id_apply]
      map_one_eq_zero' := by
        change (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
          (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d (φ 1))) = 0
        rw [map_one, d.map_one_eq_zero, map_zero, map_zero]
      leibniz' := fun x y ↦ by
        apply (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).injective
        change (Bialgebra.CounitAlgebra.algEquivSelf K H_X K)
            ((Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
              (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d (φ (x * y))))) =
          (Bialgebra.CounitAlgebra.algEquivSelf K H_X K)
            (x • (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
                (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d (φ y))) +
              y • (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
                (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d (φ x))))
        rw [AlgEquiv.apply_symm_apply, map_mul, Derivation.leibniz, map_add, map_add,
          Bialgebra.CounitAlgebra.algEquivSelf_smul, Bialgebra.CounitAlgebra.algEquivSelf_smul,
          Bialgebra.CounitAlgebra.algEquivSelf_smul, Bialgebra.CounitAlgebra.algEquivSelf_smul,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hε x, hε y] }
  map_add' := fun d₁ d₂ ↦ Derivation.ext fun x ↦ by
    change (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
        (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d₁ (φ x) + d₂ (φ x))) =
      (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
          (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d₁ (φ x))) +
        (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
          (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d₂ (φ x)))
    rw [map_add, map_add]
  map_smul' := fun r d ↦ Derivation.ext fun x ↦ by
    change (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
        (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (r • d (φ x))) =
      r • (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
        (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d (φ x)))
    rw [map_smul, map_smul]

/-- The pushout square in `CommRingCat` presenting the scheme-theoretic fiber `Spec Q` of
`Spec φ` over `Spec ε_X`, where `Q = H_A ⧸ Ideal.map φ (AugmentationIdeal K H_X)`. -/
private theorem isPushout_stabilizerQuot {K H_X H_A : Type u} [Field K]
    [CommRing H_X] [HopfAlgebra K H_X] [CommRing H_A] [HopfAlgebra K H_A]
    (φ : H_X →ₐ[K] H_A) :
    let I : Ideal H_A := Ideal.map φ.toRingHom (TauCeti.Bialgebra.AugmentationIdeal K H_X)
    let Q := H_A ⧸ I
    IsPushout
      (CommRingCat.ofHom φ.toRingHom)
      (CommRingCat.ofHom (Bialgebra.counitAlgHom K H_X).toRingHom)
      (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (algebraMap K Q)) := by
  intro I Q
  have hcomm : CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) =
      CommRingCat.ofHom (Bialgebra.counitAlgHom K H_X).toRingHom ≫
        CommRingCat.ofHom (algebraMap K Q) := by
    ext x
    change Ideal.Quotient.mk I (φ x) = algebraMap K Q (Coalgebra.counit (R := K) x)
    have halg : algebraMap K Q (Coalgebra.counit (R := K) x) =
        Ideal.Quotient.mk I (φ (algebraMap K H_X (Coalgebra.counit (R := K) x))) := by
      rw [AlgHom.commutes]; rfl
    rw [halg, Ideal.Quotient.eq]
    have hx : x - algebraMap K H_X (Coalgebra.counit (R := K) x) ∈
        TauCeti.Bialgebra.AugmentationIdeal K H_X := by
      simp [TauCeti.Bialgebra.AugmentationIdeal, RingHom.mem_ker]
    have hmem : φ (x - algebraMap K H_X (Coalgebra.counit (R := K) x)) ∈ I :=
      Ideal.mem_map_of_mem φ.toRingHom hx
    simpa [map_sub] using hmem
  refine IsPushout.of_isColimit' ⟨hcomm⟩ (PushoutCocone.IsColimit.mk hcomm
    (fun s ↦ CommRingCat.ofHom (Ideal.Quotient.lift I s.inl.hom fun a ha ↦ by
      have hle : I ≤ RingHom.ker s.inl.hom := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hy
        rw [Ideal.mem_comap, RingHom.mem_ker]
        have hsq := ConcreteCategory.congr_hom s.condition y
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hsq
        rw [hsq]
        have hy0 : (Bialgebra.counitAlgHom K H_X).toRingHom y = 0 := hy
        rw [hy0, map_zero]
      exact RingHom.mem_ker.mp (hle ha)))
    (fun s ↦ by ext a; rfl)
    (fun s ↦ by
      ext c
      have hsq := ConcreteCategory.congr_hom s.condition (algebraMap K H_X c)
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at hsq
      change s.inl.hom (algebraMap K H_A c) = s.inr.hom c
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hsq)
    (fun s m hm _ ↦ by ext a; exact ConcreteCategory.congr_hom hm a))

/-- The cotangent space of `Q = H_A ⧸ Ideal.map φ (AugmentationIdeal K H_X)` at the induced
augmentation `ε_Q` has `Module.finrank` equal to `Module.finrank K (LinearMap.ker dφ)`. -/
private theorem finrank_stabilizerCotangent_eq_finrank_ker {K H_X H_A : Type u} [Field K]
    [CommRing H_X] [HopfAlgebra K H_X] [CommRing H_A] [HopfAlgebra K H_A]
    (φ : H_X →ₐ[K] H_A)
    (hε : ∀ x, Coalgebra.counit (R := K) (φ x) = Coalgebra.counit (R := K) x) :
    let I : Ideal H_A := Ideal.map φ.toRingHom (TauCeti.Bialgebra.AugmentationIdeal K H_X)
    let εQ : H_A ⧸ I →ₐ[K] K := Ideal.Quotient.liftₐ I (Bialgebra.counitAlgHom K H_A) fun a ha ↦ by
      have hle : I ≤ TauCeti.Bialgebra.AugmentationIdeal K H_A := by
        rw [Ideal.map_le_iff_le_comap]; intro y hy; exact (hε y).trans hy
      exact hle ha
    Module.finrank K (RingHom.ker (εQ : H_A ⧸ I →+* K)).Cotangent =
      Module.finrank K (LinearMap.ker (counitDerivationPullback φ hε)) := by
  intro I εQ
  have hI_le : I ≤ TauCeti.Bialgebra.AugmentationIdeal K H_A := by
    rw [Ideal.map_le_iff_le_comap]; intro y hy; exact (hε y).trans hy
  let mQ : Ideal (H_A ⧸ I) := RingHom.ker (εQ : H_A ⧸ I →+* K)
  let π : H_A →ₐ[K] H_A ⧸ I := Ideal.Quotient.mkₐ K I
  have hπ_le : TauCeti.Bialgebra.AugmentationIdeal K H_A ≤ Ideal.comap π mQ := fun x hx ↦ hx
  let πCot : TauCeti.Bialgebra.CotangentSpace K H_A →ₗ[K] mQ.Cotangent :=
    Ideal.mapCotangent (TauCeti.Bialgebra.AugmentationIdeal K H_A) mQ π hπ_le
  let toKerLin : (mQ.Cotangent →ₗ[K] K) →ₗ[K]
      Derivation K H_A (Bialgebra.CounitAlgebra K H_A K) :=
    (Derivation.cotangentLinearEquiv (R := K) (A := H_A) (B := K)).toLinearMap.comp
      (LinearMap.lcomp K K πCot)
  have hmem_toKer : ∀ ψ : mQ.Cotangent →ₗ[K] K,
      toKerLin ψ ∈ LinearMap.ker (counitDerivationPullback φ hε) := by
    intro ψ
    rw [LinearMap.mem_ker]
    ext x
    apply (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).injective
    change (Bialgebra.CounitAlgebra.algEquivSelf K H_X K)
      ((Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
        (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (toKerLin ψ (φ x)))) =
      (Bialgebra.CounitAlgebra.algEquivSelf K H_X K) 0
    rw [AlgEquiv.apply_symm_apply, map_zero]
    have hval : Bialgebra.CounitAlgebra.algEquivSelf K H_A K (toKerLin ψ (φ x)) =
        ψ (πCot (TauCeti.Bialgebra.cotangentMap K H_A (φ x))) :=
      Derivation.algEquivSelf_cotangentLinearEquiv_apply (ψ.comp πCot) (φ x)
    rw [hval, TauCeti.Bialgebra.cotangentMap_apply]
    have hxI : φ x - algebraMap K H_A (Coalgebra.counit (R := K) (φ x)) ∈ I := by
      have h1 : x - algebraMap K H_X (Coalgebra.counit (R := K) x) ∈
          TauCeti.Bialgebra.AugmentationIdeal K H_X := by
        simp [TauCeti.Bialgebra.AugmentationIdeal, RingHom.mem_ker]
      have h2 := Ideal.mem_map_of_mem φ.toRingHom h1
      simpa [I, hε x, map_sub, AlgHom.commutes] using h2
    have hπ0 : πCot ((TauCeti.Bialgebra.AugmentationIdeal K H_A).toCotangent
        ⟨φ x - algebraMap K H_A (Coalgebra.counit (R := K) (φ x)), by simp⟩) = 0 := by
      dsimp only [πCot]
      rw [Ideal.mapCotangent_toCotangent]
      have hzero : (⟨π (φ x - algebraMap K H_A (Coalgebra.counit (R := K) (φ x))), by
          have h0 : π (φ x - algebraMap K H_A (Coalgebra.counit (R := K) (φ x))) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hxI
          change εQ (π (φ x - algebraMap K H_A (Coalgebra.counit (R := K) (φ x)))) = 0
          rw [h0, map_zero]⟩ : mQ) = 0 :=
        Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hxI)
      rw [hzero, map_zero]
    rw [hπ0, map_zero]
  let toKer : (mQ.Cotangent →ₗ[K] K) →ₗ[K] LinearMap.ker (counitDerivationPullback φ hε) :=
    toKerLin.codRestrict _ hmem_toKer
  let fromKerFun (d : LinearMap.ker (counitDerivationPullback φ hε)) : mQ.Cotangent →ₗ[K] K := by
    have hdI : ∀ a ∈ I, d.val a = 0 := by
      intro a ha
      refine Submodule.span_induction ?_ (map_zero d.val)
        (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun r x hxI hx ↦ by
          rw [smul_eq_mul, Derivation.leibniz, hx, smul_zero, zero_add]
          have hrx : Coalgebra.counit (R := K) x = 0 := hI_le hxI
          apply (Bialgebra.CounitAlgebra.algEquivSelf K H_A K).injective
          rw [Bialgebra.CounitAlgebra.algEquivSelf_smul, hrx, map_zero, zero_mul, map_zero])
        ha
      rintro _ ⟨y, _, rfl⟩
      have hker := Derivation.congr_fun (LinearMap.mem_ker.mp d.property) y
      change (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm
        (Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d.val (φ y))) = 0 at hker
      rw [← map_zero (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm] at hker
      have h0 : Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d.val (φ y)) = 0 :=
        (Bialgebra.CounitAlgebra.algEquivSelf K H_X K).symm.injective hker
      rw [← map_zero (Bialgebra.CounitAlgebra.algEquivSelf K H_A K)] at h0
      exact (Bialgebra.CounitAlgebra.algEquivSelf K H_A K).injective h0
    let fQ : (H_A ⧸ I) →ₗ[K] K :=
      Submodule.liftQ (I.restrictScalars K)
        ((Bialgebra.CounitAlgebra.algEquivSelf K H_A K).toLinearMap.comp d.val.toLinearMap)
        (fun a ha ↦ by
          change Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d.val a) = 0
          rw [hdI a ha, map_zero])
    exact Ideal.Cotangent.lift (fQ.comp (mQ.restrictScalars K).subtype) fun x y ↦ by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective y.val
      have ha0 : Coalgebra.counit (R := K) a = 0 := by
        have hx := x.property; rw [← ha] at hx; exact hx
      have hb0 : Coalgebra.counit (R := K) b = 0 := by
        have hy := y.property; rw [← hb] at hy; exact hy
      change fQ (x.val * y.val) = 0
      rw [← ha, ← hb, ← map_mul]
      change Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d.val (a * b)) = 0
      rw [Derivation.leibniz, map_add, Bialgebra.CounitAlgebra.algEquivSelf_smul,
        Bialgebra.CounitAlgebra.algEquivSelf_smul, ha0, hb0]
      simp only [map_zero, zero_mul, add_zero]
  let e : (mQ.Cotangent →ₗ[K] K) ≃ₗ[K] LinearMap.ker (counitDerivationPullback φ hε) :=
    { toFun := toKer
      map_add' := toKer.map_add
      map_smul' := toKer.map_smul
      invFun := fromKerFun
      left_inv := fun ψ ↦ by
        ext c
        obtain ⟨⟨q, hq⟩, rfl⟩ := mQ.toCotangent_surjective c
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        have ha0 : a ∈ TauCeti.Bialgebra.AugmentationIdeal K H_A := hq
        change Bialgebra.CounitAlgebra.algEquivSelf K H_A K (toKerLin ψ a) =
          ψ (mQ.toCotangent ⟨Ideal.Quotient.mk I a, hq⟩)
        have hval : Bialgebra.CounitAlgebra.algEquivSelf K H_A K (toKerLin ψ a) =
            ψ (πCot (TauCeti.Bialgebra.cotangentMap K H_A a)) :=
          Derivation.algEquivSelf_cotangentLinearEquiv_apply (ψ.comp πCot) a
        rw [hval, TauCeti.Bialgebra.cotangentMap_augmentation K H_A ⟨a, ha0⟩]
        dsimp only [πCot]; rw [Ideal.mapCotangent_toCotangent]; rfl
      right_inv := fun d ↦ by
        apply Subtype.ext; ext a
        apply (Bialgebra.CounitAlgebra.algEquivSelf K H_A K).injective
        change Bialgebra.CounitAlgebra.algEquivSelf K H_A K (toKerLin (fromKerFun d) a) =
          Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d.val a)
        have hval : Bialgebra.CounitAlgebra.algEquivSelf K H_A K
            (toKerLin (fromKerFun d) a) =
            fromKerFun d (πCot (TauCeti.Bialgebra.cotangentMap K H_A a)) :=
          Derivation.algEquivSelf_cotangentLinearEquiv_apply ((fromKerFun d).comp πCot) a
        rw [hval, TauCeti.Bialgebra.cotangentMap_apply]
        dsimp only [πCot]; rw [Ideal.mapCotangent_toCotangent]
        change Bialgebra.CounitAlgebra.algEquivSelf K H_A K
          (d.val (a - algebraMap K H_A (Coalgebra.counit (R := K) a))) =
          Bialgebra.CounitAlgebra.algEquivSelf K H_A K (d.val a)
        rw [map_sub, d.val.map_algebraMap, sub_zero] }
  rw [← Subspace.dual_finrank_eq (K := K) (V := mQ.Cotangent)]
  exact e.finrank_eq

/-- Smoothness of relative dimension `d_A` for a finite-type affine group over an algebraically
closed field of characteristic `0`, where `d_A = dim Lie(A)`. -/
private theorem smoothOfRelativeDimension_groupScheme {K H : Type u} [Field K] [IsAlgClosed K]
    [CharZero K] [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H] :
    SmoothOfRelativeDimension
      (Module.finrank K (Derivation K H (Bialgebra.CounitAlgebra K H K)))
      ((Spec (.of H)).asOver (Spec (.of K))).hom := by
  have _ : IsAffine ((Spec (.of H)).asOver (Spec (.of K))).left :=
    inferInstanceAs (IsAffine (Spec (.of H)))
  have _ : LocallyOfFiniteType ((Spec (.of H)).asOver (Spec (.of K))).hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hsm : Smooth ((Spec (.of H)).asOver (Spec (.of K))).hom :=
    TauCeti.AlgebraicGeometry.smooth_of_grpObj_of_charZero
      ((Spec (.of H)).asOver (Spec (.of K)))
  have hsmAlg : Algebra.Smooth K H :=
    (TauCeti.smoothCommHopfAlgProperty_iff _).mp
      (TauCeti.smoothCommHopfAlgProperty_of_charZero K (_root_.CommHopfAlgCat.of K H))
  have hdim : (Module.finrank K (Derivation K H (Bialgebra.CounitAlgebra K H K)) : WithBot ℕ∞) =
      ringKrullDim H :=
    (TauCeti.HopfAlgebra.smooth_iff_finrank_lie_eq_ringKrullDim (k := K) (H := H)).mp hsmAlg
  rw [TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
  refine ⟨hsm, fun x hx ↦ ?_⟩
  let x' : Spec (.of H) := x
  have hmax : x'.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x').mp hx
  let _ := hmax
  obtain ⟨g, hgx, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical
    (k := K) (K := K) x'.asIdeal (x := (1 : H))
    (by simpa [hmax.isPrime.radical] using x'.asIdeal.one_notMem)
  have hker : RingHom.ker (g : H →+* K) = x'.asIdeal :=
    (hmax.eq_of_le (RingHom.ker_ne_top g.toRingHom) hgx).symm
  change ringKrullDim ((Spec (.of H)).presheaf.stalk x') = _
  rw [ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight, ← hker,
    TauCeti.HopfAlgebra.height_kernel_eq_height_augmentation,
    ← TauCeti.HopfAlgebra.ringKrullDim_eq_height_augmentation (k := K), hdim]

/-- If an affine open `W` of a `K`-scheme has standard smooth coordinate ring of relative
dimension `m` over `Γ(Spec K, ⊤)`, then every closed point in `W` has stalk dimension `m`. -/
private theorem ringKrullDim_stalk_eq_of_appLE_top_standardSmooth
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    {W : X.Opens} (hW : IsAffineOpen W) {m : ℕ} {e : W ≤ f ⁻¹ᵁ ⊤}
    (h : (f.appLE ⊤ W e).hom.IsStandardSmoothOfRelativeDimension m)
    {x : X} (hxW : x ∈ W) (hx : IsClosed ({x} : Set X)) :
    ringKrullDim (X.presheaf.stalk x) = m := by
  let φ := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ W e
  have hφ : φ.hom.IsStandardSmoothOfRelativeDimension m := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m)).right _
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv h
  let _ := φ.hom.toAlgebra
  have _ : Algebra.IsStandardSmoothOfRelativeDimension m K Γ(X, W) := hφ.toAlgebra
  have _ : IsOpenImmersion hW.fromSpec := hW.isOpenImmersion_fromSpec
  obtain ⟨y, rfl⟩ : x ∈ Set.range hW.fromSpec := by rwa [hW.range_fromSpec]
  have hy : IsClosed ({y} : Set (Spec Γ(X, W))) :=
    preimage_closedPoints_subset hW.fromSpec.isOpenEmbedding.injective
      hW.fromSpec.continuous (Set.mem_preimage.mpr hx)
  have _ : y.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hy
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion,
    ← idealHeight_eq_coheight]
  exact_mod_cast TauCeti.height_eq_of_isStandardSmoothOfRelativeDimension K m y.asIdeal

/-- If `f.appLE U V e` is standard smooth of relative dimension `n` on affine opens `U, V`, then
the restriction `V.ι ≫ f` is smooth of relative dimension `n`. -/
private theorem smoothOfRelativeDimension_comp_ι_of_appLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    {e : V ≤ f ⁻¹ᵁ U} {n : ℕ}
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (V.ι ≫ f) := by
  let _ : IsAffine V.toScheme := hV
  refine ⟨fun z ↦ ?_⟩
  have e' : (⊤ : V.toScheme.Opens) ≤ (V.ι ≫ f) ⁻¹ᵁ U := fun w _ ↦ e w.property
  refine ⟨U, hU, ⊤, isAffineOpen_top V.toScheme, trivial, e', ?_⟩
  have himg : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  have e'' : V.ι ''ᵁ (⊤ : V.toScheme.Opens) ≤ f ⁻¹ᵁ U := himg.le.trans e
  have heq : (V.ι ≫ f).appLE U ⊤ e' = f.appLE U (V.ι ''ᵁ ⊤) e'' ≫ (V.ι.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  have heq2 : f.appLE U (V.ι ''ᵁ ⊤) e'' =
      f.appLE U V e ≫ X.presheaf.map (eqToHom himg).op := by
    rw [Scheme.Hom.appLE_map']
  rw [heq, heq2, Category.assoc]
  exact ((RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).cancel_right_isIso
    (f.appLE U V e) (X.presheaf.map (eqToHom himg).op ≫ (V.ι.appIso ⊤).hom)).mpr h

/-- Polymorphic local-closedness of the scheme-theoretic orbit of `η[X]` for finite-type affine
Hopf algebras over an algebraically closed field. -/
private theorem isLocallyClosed_orbit_hopf {K H_A H_X : Type u} [Field K] [IsAlgClosed K]
    [CommRing H_A] [HopfAlgebra K H_A] [Algebra.FiniteType K H_A]
    [CommRing H_X] [HopfAlgebra K H_X] [Algebra.FiniteType K H_X]
    (hMod : ModObj ((Spec (.of H_A)).asOver (Spec (.of K)))
      ((Spec (.of H_X)).asOver (Spec (.of K)))) :
    let _ := hMod
    IsLocallyClosed (TauCeti.SchemeAction.orbit ((Spec (.of H_A)).asOver (Spec (.of K)))
      (η[(Spec (.of H_X)).asOver (Spec (.of K))])) := by
  let _ := hMod
  let A : Over (Spec (.of K)) := (Spec (.of H_A)).asOver (Spec (.of K))
  let X : Over (Spec (.of K)) := (Spec (.of H_X)).asOver (Spec (.of K))
  have _ : CompactSpace A.left := inferInstanceAs (CompactSpace (Spec (.of H_A)))
  have _ : CompactSpace X.left := inferInstanceAs (CompactSpace (Spec (.of H_X)))
  have _ : LocallyOfFiniteType A.hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ : LocallyOfFiniteType X.hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact TauCeti.SchemeAction.isLocallyClosed_orbit A η[X]

/-- **Orbit openness iff differential surjectivity**: for an affine finite-type group `A` acting
on an affine finite-type smooth irreducible group `X` (with basepoint `η[X]` whose orbit map is
`Spec.map φ` with `ε_A ∘ φ = ε_X`), the geometric orbit `orbit A (η[X])` is open in `X.left` if
and only if the differential `dφ : Lie(A) → Lie(X)` is surjective. -/
private theorem isOpen_orbit_iff_surjective_differential {K H_A H_X : Type u} [Field K]
    [IsAlgClosed K] [CharZero K] [CommRing H_A] [HopfAlgebra K H_A] [Algebra.FiniteType K H_A]
    [CommRing H_X] [HopfAlgebra K H_X] [Algebra.FiniteType K H_X] [IsDomain H_X]
    (hMod : ModObj ((Spec (.of H_A)).asOver (Spec (.of K)))
      ((Spec (.of H_X)).asOver (Spec (.of K))))
    (φ : H_X →ₐ[K] H_A)
    (hε : ∀ x, Coalgebra.counit (R := K) (φ x) = Coalgebra.counit (R := K) x)
    (hmap : let _ := hMod
      (TauCeti.orbitMap ((Spec (.of H_A)).asOver (Spec (.of K)))
        (η[(Spec (.of H_X)).asOver (Spec (.of K))])).left =
      Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    let _ := hMod
    IsOpen (TauCeti.SchemeAction.orbit ((Spec (.of H_A)).asOver (Spec (.of K)))
      (η[(Spec (.of H_X)).asOver (Spec (.of K))])) ↔
    Function.Surjective (counitDerivationPullback φ hε) := by
  let _ := hMod
  let A : Over (Spec (.of K)) := (Spec (.of H_A)).asOver (Spec (.of K))
  let X : Over (Spec (.of K)) := (Spec (.of H_X)).asOver (Spec (.of K))
  have _ : IsAffine A.left := inferInstanceAs (IsAffine (Spec (.of H_A)))
  have _ : IsAffine X.left := inferInstanceAs (IsAffine (Spec (.of H_X)))
  have _ : CompactSpace A.left := inferInstanceAs (CompactSpace (Spec (.of H_A)))
  have _ : CompactSpace X.left := inferInstanceAs (CompactSpace (Spec (.of H_X)))
  have _ : LocallyOfFiniteType A.hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ : LocallyOfFiniteType X.hom :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ : IrreducibleSpace X.left := inferInstanceAs (IrreducibleSpace (Spec (.of H_X)))
  let x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X := η[X]
  let O : Scheme.{u} := TauCeti.SchemeAction.orbitScheme A x₀
  let f : A.left ⟶ O := TauCeti.SchemeAction.toOrbit A x₀
  let pO : O ⟶ Spec (.of K) := TauCeti.SchemeAction.orbitToBase A x₀
  let S : Over (Spec (.of K)) := TauCeti.stabilizer A x₀
  let iS : S.left ⟶ A.left := (TauCeti.stabilizer.incl A x₀).left
  let dA : ℕ := Module.finrank K (Derivation K H_A (Bialgebra.CounitAlgebra K H_A K))
  let dX : ℕ := Module.finrank K (Derivation K H_X (Bialgebra.CounitAlgebra K H_X K))
  have _ : SmoothOfRelativeDimension dA A.hom := smoothOfRelativeDimension_groupScheme
  have _ : SmoothOfRelativeDimension dX X.hom := smoothOfRelativeDimension_groupScheme
  have _ : Smooth A.hom := SmoothOfRelativeDimension.smooth dA A.hom
  have _ : IsReduced A.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom
  have _ : Smooth pO := inferInstanceAs (Smooth (TauCeti.SchemeAction.orbitToBase A x₀))
  have _ : Smooth f := inferInstanceAs (Smooth (TauCeti.SchemeAction.toOrbit A x₀))
  have _ : Smooth S.hom := TauCeti.SchemeAction.smooth_stabilizer A x₀
  have _ : Nonempty X.left := ⟨TauCeti.Bialgebra.augmentationPoint K H_X⟩
  have hdimX : topologicalKrullDim X.left = dX :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom
  -- Step 1: Identify `S.left ≅ Spec (.of Q)` via `isPushout_stabilizerQuot`.
  let I : Ideal H_A := Ideal.map φ.toRingHom (TauCeti.Bialgebra.AugmentationIdeal K H_X)
  let Q := H_A ⧸ I
  let εQ : Q →ₐ[K] K := Ideal.Quotient.liftₐ I (Bialgebra.counitAlgHom K H_A) fun a ha ↦ by
    have hle : I ≤ TauCeti.Bialgebra.AugmentationIdeal K H_A := by
      rw [Ideal.map_le_iff_le_comap]; intro y hy; exact (hε y).trans hy
    exact hle ha
  have hpbS : IsPullback iS S.hom (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom K H_X).toRingHom)) := by
    have h : IsPullback iS S.hom (TauCeti.orbitMap A x₀).left x₀.left := by
      have h0 := (TauCeti.orbitFiber.isPullback A x₀ x₀).map (Over.forget _)
      simpa only [Over.forget_map, Over.toUnit_left] using h0
    have h1 : (TauCeti.orbitMap A x₀).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := hmap
    have h2 : x₀.left =
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom K H_X).toRingHom) :=
      AlgebraicGeometry.one_spec_asOver_spec_left (R := CommRingCat.of K) (A := CommRingCat.of H_X)
    rwa [h1, h2] at h
  have hpbQ : IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Spec.map (CommRingCat.ofHom (algebraMap K Q)))
      (Spec.map (CommRingCat.ofHom φ.toRingHom))
      (Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom K H_X).toRingHom)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_stabilizerQuot φ)
  let eS : S.left ≅ Spec (.of Q) := hpbS.isoIsPullback _ _ hpbQ
  have heS_inv_iS : eS.inv ≫ iS = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) :=
    hpbS.isoIsPullback_inv_fst _ _ hpbQ
  have heS_inv_hom : eS.inv ≫ S.hom = Spec.map (CommRingCat.ofHom (algebraMap K Q)) :=
    hpbS.isoIsPullback_inv_snd _ _ hpbQ
  -- Step 2: Closed basepoints `pQ ∈ Spec Q`, `s₀ ∈ S.left`, `a₀ ∈ A.left`, `y₀ = f a₀ ∈ O`.
  let pQ : Spec (.of Q) := AlgHom.kernelPoint εQ
  let s₀ : S.left := eS.inv pQ
  let a₀ : A.left := TauCeti.Bialgebra.augmentationPoint K H_A
  let y₀ : O := f a₀
  have _ : Nonempty O := ⟨y₀⟩
  have hiS_s₀ : iS s₀ = a₀ := by
    have h := congrArg (fun m : Spec (.of Q) ⟶ A.left ↦ m pQ) heS_inv_iS
    change iS s₀ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) pQ at h
    rw [h]; apply PrimeSpectrum.ext; ext a
    change (Ideal.Quotient.mk I a ∈ pQ.asIdeal) ↔ a ∈ a₀.asIdeal
    rw [AlgHom.kernelPoint_asIdeal, RingHom.mem_ker]
    have hev : (εQ : H_A ⧸ I →+* K) (Ideal.Quotient.mk I a) =
        Bialgebra.counitAlgHom K H_A a := rfl
    rw [hev, show a₀.asIdeal = RingHom.ker (Bialgebra.counitAlgHom K H_A).toRingHom from
      AlgHom.kernelPoint_asIdeal _]
    rfl
  have hpQ_closed : IsClosed ({pQ} : Set (Spec (.of Q))) :=
    AlgHom.isClosed_singleton_kernelPoint εQ
  have hs₀_closed : IsClosed ({s₀} : Set S.left) := by
    simpa [s₀] using (Scheme.homeoOfIso eS.symm).isClosedMap _ hpQ_closed
  have ha₀_closed : IsClosed ({a₀} : Set A.left) :=
    AlgHom.isClosed_singleton_kernelPoint (Bialgebra.counitAlgHom K H_A)
  have hy₀_closed : IsClosed ({y₀} : Set O) := by
    let ηA : Spec (.of K) ⟶ A.left := (η[A]).left
    let pt : Spec (.of K) := IsLocalRing.closedPoint K
    have ha1 : ηA pt = a₀ := by
      have hη : ηA = Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom K H_A).toRingHom) :=
        AlgebraicGeometry.one_spec_asOver_spec_left
          (R := CommRingCat.of K) (A := CommRingCat.of H_A)
      rw [hη]; apply PrimeSpectrum.ext; ext a
      change a ∈ (Spec.map (CommRingCat.ofHom
          (Bialgebra.counitAlgHom K H_A).toRingHom) pt).asIdeal ↔
        a ∈ a₀.asIdeal
      rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      have hbot : pt.asIdeal = ⊥ :=
        (Ideal.IsMaximal.eq_of_le Ideal.bot_isMaximal pt.isPrime.ne_top bot_le).symm
      rw [hbot, Ideal.mem_bot, show a₀.asIdeal =
        RingHom.ker (Bialgebra.counitAlgHom K H_A).toRingHom from AlgHom.kernelPoint_asIdeal _]
      rfl
    let sec : Spec (.of K) ⟶ O := (η[A] ≫ TauCeti.SchemeAction.orbitProjection A x₀).left
    have hsec : sec = ηA ≫ f := by
      simp only [sec, ηA, f, Over.comp_left, TauCeti.SchemeAction.orbitProjection_left]
    have hy_pt : sec pt = y₀ := by rw [hsec, Scheme.Hom.comp_apply, ha1]
    rw [← hy_pt]
    exact TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
      (f := pO) (Over.w (η[A] ≫ TauCeti.SchemeAction.orbitProjection A x₀))
  -- Step 3: `O` is smooth of some constant relative dimension `dO` (transitivity on closed points).
  obtain ⟨U_O, hU_O, V_O, hV_O, hy₀V_O, e_O, hstd_O⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth pO).mp inferInstance y₀
  obtain rfl : U_O = ⊤ := eq_top_iff.mpr fun z _ ↦ Subsingleton.elim (pO y₀) z ▸ e_O hy₀V_O
  let _ := (pO.appLE ⊤ V_O e_O).hom.toAlgebra
  obtain ⟨ιO, σO, _, _, ⟨PO⟩⟩ := hstd_O
  let dO : ℕ := PO.dimension
  have hstd_O_dim : (pO.appLE ⊤ V_O e_O).hom.IsStandardSmoothOfRelativeDimension dO :=
    ⟨ιO, σO, ‹_›, ‹_›, PO, rfl⟩
  have hstalk_y₀ : ringKrullDim (O.presheaf.stalk y₀) = dO :=
    ringKrullDim_stalk_eq_of_appLE_top_standardSmooth pO hV_O hstd_O_dim hy₀V_O hy₀_closed
  have _ : SmoothOfRelativeDimension dO pO := by
    rw [TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq]
    refine ⟨inferInstance, fun y hy ↦ ?_⟩
    obtain ⟨g, hg⟩ := TauCeti.SchemeAction.exists_orbitTranslation_eq A x₀
      (mem_closedPoints_iff.mpr hy) (mem_closedPoints_iff.mpr hy₀_closed)
    let τ := TauCeti.SchemeAction.orbitTranslation A x₀ g
    have hco : Order.coheight y = Order.coheight y₀ := by
      rw [← hg]; exact (coheight_eq_of_isOpenImmersion τ.hom (x := y)).symm
    rw [ringKrullDim_stalk_eq_coheight, hco, ← ringKrullDim_stalk_eq_coheight, hstalk_y₀]
  -- Step 4: `f : A.left ⟶ O` is standard smooth of relative dimension `df` near `a₀`;
  -- hence `df + dO = dA` and `ringKrullDim (S.left.presheaf.stalk s₀) = df`.
  obtain ⟨U_f, hU_f, V_f, hV_f, ha₀V_f, e_f, hstd_f⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth f).mp inferInstance a₀
  let _ := (f.appLE U_f V_f e_f).hom.toAlgebra
  obtain ⟨ιf, σf, _, _, ⟨Pf⟩⟩ := hstd_f
  let df : ℕ := Pf.dimension
  have hstd_f_dim : (f.appLE U_f V_f e_f).hom.IsStandardSmoothOfRelativeDimension df :=
    ⟨ιf, σf, ‹_›, ‹_›, Pf, rfl⟩
  have _ : SmoothOfRelativeDimension df (V_f.ι ≫ f) :=
    smoothOfRelativeDimension_comp_ι_of_appLE f hU_f hV_f hstd_f_dim
  have hadd : df + dO = dA := by
    have h1 : SmoothOfRelativeDimension (df + dO) ((V_f.ι ≫ f) ≫ pO) := inferInstance
    have hcomp : (V_f.ι ≫ f) ≫ pO = V_f.ι ≫ A.hom := by
      rw [Category.assoc, show f ≫ pO = A.hom from TauCeti.SchemeAction.toOrbit_toBase A x₀]
    have h2 : SmoothOfRelativeDimension (df + dO) (V_f.ι ≫ A.hom) := hcomp ▸ h1
    have h3 : SmoothOfRelativeDimension (0 + dA) (V_f.ι ≫ A.hom) := inferInstance
    let a₀' : V_f.toScheme := ⟨a₀, ha₀V_f⟩
    have ha₀'_closed : IsClosed ({a₀'} : Set V_f.toScheme) :=
      preimage_closedPoints_subset V_f.ι.isOpenEmbedding.injective
        V_f.ι.continuous (Set.mem_preimage.mpr ha₀_closed)
    have hd1 := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (V_f.ι ≫ A.hom) (df + dO)).mp h2).2 a₀' ha₀'_closed
    have hd2 := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      (V_f.ι ≫ A.hom) (0 + dA)).mp h3).2 a₀' ha₀'_closed
    have heq : ((df + dO : ℕ) : WithBot ℕ∞) = ((0 + dA : ℕ) : WithBot ℕ∞) := hd1.symm.trans hd2
    have hnat : df + dO = 0 + dA := by exact_mod_cast heq
    omega
  have hstalk_s₀ : ringKrullDim (S.left.presheaf.stalk s₀) = df := by
    have hpb : IsPullback (iS ∣_ V_f) ((iS ⁻¹ᵁ V_f).ι ≫ S.hom) (V_f.ι ≫ f)
        (η[A] ≫ TauCeti.SchemeAction.orbitProjection A x₀).left :=
      (isPullback_morphismRestrict iS V_f).paste_vert
        (TauCeti.SchemeAction.isPullback_toOrbit_stabilizer A x₀)
    have hS_sm : SmoothOfRelativeDimension df ((iS ⁻¹ᵁ V_f).ι ≫ S.hom) :=
      MorphismProperty.of_isPullback hpb inferInstance
    let s₀' : (iS ⁻¹ᵁ V_f).toScheme := ⟨s₀, by simpa [hiS_s₀] using ha₀V_f⟩
    have hs₀'_closed : IsClosed ({s₀'} : Set (iS ⁻¹ᵁ V_f).toScheme) :=
      preimage_closedPoints_subset (iS ⁻¹ᵁ V_f).ι.isOpenEmbedding.injective
        (iS ⁻¹ᵁ V_f).ι.continuous (Set.mem_preimage.mpr hs₀_closed)
    have hdim_s₀' := ((TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq
      ((iS ⁻¹ᵁ V_f).ι ≫ S.hom) df).mp hS_sm).2 s₀' hs₀'_closed
    have hco : Order.coheight s₀ = Order.coheight s₀' := by
      have h1 := coheight_eq_of_isOpenImmersion (iS ⁻¹ᵁ V_f).ι (x := s₀')
      simpa [s₀'] using h1
    rw [ringKrullDim_stalk_eq_coheight, hco, ← ringKrullDim_stalk_eq_coheight]
    exact hdim_s₀'
  -- Step 5: Regularity of `Spec Q` at `pQ` + rank-nullity gives `dO = finrank (range dφ)`.
  have hQ_ft : Algebra.FiniteType K Q := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have _ : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Q))) := by
    rw [← heS_inv_hom]; infer_instance
  have _ : IsNoetherianRing Q := Algebra.FiniteType.isNoetherianRing K Q
  have _ : IsLocallyNoetherian (Spec (.of Q)) :=
    LocallyOfFiniteType.isLocallyNoetherian (Spec.map (CommRingCat.ofHom (algebraMap K Q)))
  have hstalk_pQ : ringKrullDim ((Spec (.of Q)).presheaf.stalk pQ) = df := by
    have hco : Order.coheight pQ = Order.coheight s₀ :=
      (coheight_eq_of_isOpenImmersion eS.inv (x := pQ)).symm
    rw [ringKrullDim_stalk_eq_coheight, hco, ← ringKrullDim_stalk_eq_coheight, hstalk_s₀]
  have hreg_pQ : IsRegularLocalRing ((Spec (.of Q)).presheaf.stalk pQ) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
      (Spec.map (CommRingCat.ofHom (algebraMap K Q))) pQ
  have hker_dim : Module.finrank K (LinearMap.ker (counitDerivationPullback φ hε)) = df := by
    have hreg := (AlgHom.isRegularLocalRing_kernelStalk_iff εQ).mp hreg_pQ
    rw [hstalk_pQ, finrank_stabilizerCotangent_eq_finrank_ker φ hε] at hreg
    exact_mod_cast hreg
  have hrange_dim : Module.finrank K (LinearMap.range (counitDerivationPullback φ hε)) = dO := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (counitDerivationPullback φ hε)
    rw [hker_dim] at hrn
    change Module.finrank K (LinearMap.range (counitDerivationPullback φ hε)) + df = dA at hrn
    omega
  -- Step 6: Compare `topologicalKrullDim` of `O`, `orbit A x₀`, `closure (orbit A x₀)`, and `X`.
  have hdimO : topologicalKrullDim O = dO :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension pO
  have hdimOrb : topologicalKrullDim (TauCeti.SchemeAction.orbit A x₀) = dO := by
    rw [← TauCeti.SchemeAction.range_orbitι A x₀,
      TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion
        (TauCeti.SchemeAction.orbitι A x₀), hdimO]
  have hdimCl : topologicalKrullDim (closure (TauCeti.SchemeAction.orbit A x₀)) = dO := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_closure_of_isLocallyClosed X.hom
      (TauCeti.SchemeAction.isLocallyClosed_orbit A x₀), hdimOrb]
  constructor
  · intro hopen
    have hopenEmb : Topology.IsOpenEmbedding (TauCeti.SchemeAction.orbitι A x₀) :=
      ⟨(TauCeti.SchemeAction.orbitι A x₀).isEmbedding, by
        rwa [TauCeti.SchemeAction.range_orbitι]⟩
    have hOX : topologicalKrullDim O = topologicalKrullDim X.left :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
        X.hom hopenEmb
    rw [hdimO, hdimX] at hOX
    have hdOX : dO = dX := by exact_mod_cast hOX
    have htop : LinearMap.range (counitDerivationPullback φ hε) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrange_dim.trans hdOX)
    exact LinearMap.range_eq_top.mp htop
  · intro hsurj
    have htop : LinearMap.range (counitDerivationPullback φ hε) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have hdOX : dO = dX := by rw [← hrange_dim, htop, finrank_top]
    have hcl_univ : closure (TauCeti.SchemeAction.orbit A x₀) = Set.univ :=
      closure_eq_univ_of_topologicalKrullDim_eq isClosed_closure hdimX (hdOX ▸ hdimCl)
    obtain ⟨U, Z, hU, hZ, hOZ⟩ := TauCeti.SchemeAction.isLocallyClosed_orbit A x₀
    have hZ_univ : Z = Set.univ := Set.eq_univ_of_subset
      (closure_minimal (hOZ ▸ Set.inter_subset_right) hZ) hcl_univ
    rwa [hOZ, hZ_univ, Set.inter_univ]

end OrbitDimension

/-! ### Lie-Algebraic Differential and Equivalence with `IsLieSphericalDoubleFlag` -/

section LieDifferential

/-- **Abstract differential of a conjugated product map**: if `φ : G →ₐ[K] A` satisfies
`ψ ∘ φ = (ψ ∘ fB) * (q * (ψ ∘ fP)⁻¹ * q⁻¹)` on every `K`-algebra `B`, then the induced
differential on counit-valued derivations sends `d` to `d ∘ fB - Ad(q)(d ∘ fP)`. -/
private theorem counitDerivationPullback_conjFactor {K G A : Type u} [Field K]
    [CommRing G] [HopfAlgebra K G] [CommRing A] [HopfAlgebra K A]
    (φ : G →ₐ[K] A)
    (hε : ∀ x, Coalgebra.counit (R := K) (φ x) = Coalgebra.counit (R := K) x)
    (fB fP : G →ₐc[K] A) (q : WithConv (G →ₐ[K] K))
    (hval : ∀ {B : Type u} [CommRing B] [Algebra K B] (ψ : A →ₐ[K] B),
      AlgHom.mapValue ψ (toConv φ) =
        AlgHom.mapValue ψ (toConv fB.toAlgHom) *
          (AlgHom.mapValue (Algebra.ofId K B) q *
            (AlgHom.mapValue ψ (toConv fP.toAlgHom))⁻¹ *
            (AlgHom.mapValue (Algebra.ofId K B) q)⁻¹))
    (d : Derivation K A (Bialgebra.CounitAlgebra K A K)) :
    counitDerivationPullback φ hε d =
      TauCeti.derivationComp (B := K) fB d -
        Derivation.adDerivation K
          (AlgHom.mapValue
            (Bialgebra.CounitAlgebra.algEquivSelf K G K).symm.toAlgHom q)
          (TauCeti.derivationComp (B := K) fP d) := by
  let C := Bialgebra.CounitAlgebra K G K
  let qG : WithConv (G →ₐ[K] C) :=
    AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf K G K).symm.toAlgHom q
  let ψA : A →ₐ[K] DualNumber (Bialgebra.CounitAlgebra K A K) :=
    (TauCeti.derivationMulEquivTangentKer K A K (Multiplicative.ofAdd d)).val.ofConv
  let ψ : A →ₐ[K] DualNumber C := ψA
  have hB : AlgHom.mapValue ψ (toConv fB.toAlgHom) =
      (TauCeti.derivationMulEquivTangentKer K G K
        (Multiplicative.ofAdd (TauCeti.derivationComp (B := K) fB d))).val := by
    have ht := congrArg Subtype.val
      (TauCeti.tangentKerMap_derivationMulEquivTangentKer (B := K) fB (Multiplicative.ofAdd d))
    rw [toAdd_ofAdd] at ht; rw [← ht]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [TauCeti.tangentKerMap_apply_val_ofConv, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply]
    rfl
  have hP : AlgHom.mapValue ψ (toConv fP.toAlgHom) =
      (TauCeti.derivationMulEquivTangentKer K G K
        (Multiplicative.ofAdd (TauCeti.derivationComp (B := K) fP d))).val := by
    have ht := congrArg Subtype.val
      (TauCeti.tangentKerMap_derivationMulEquivTangentKer (B := K) fP (Multiplicative.ofAdd d))
    rw [toAdd_ofAdd] at ht; rw [← ht]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    rw [TauCeti.tangentKerMap_apply_val_ofConv, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply]
    rfl
  have hPinv : (AlgHom.mapValue ψ (toConv fP.toAlgHom))⁻¹ =
      (TauCeti.derivationMulEquivTangentKer K G K
        (Multiplicative.ofAdd (-(TauCeti.derivationComp (B := K) fP d)))).val := by
    rw [hP, Derivation.derivationMulEquivTangentKer_val_inv]
  have hq : AlgHom.mapValue (Algebra.ofId K (DualNumber C)) q =
      AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG := by
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    simp only [qG, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      Algebra.ofId_apply, TrivSqZeroExt.inlAlgHom_apply, AlgEquiv.coe_toAlgHom]
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    congr 1
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      ((Bialgebra.CounitAlgebra.algEquivSelf K G K).symm.commutes (q.ofConv x)).symm
  let d₁ : Derivation K G C := TauCeti.derivationComp (B := K) fB d
  let d₂ : Derivation K G C :=
    Derivation.adDerivation K qG (-(TauCeti.derivationComp (B := K) fP d))
  have hconj : AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG *
      (TauCeti.derivationMulEquivTangentKer K G K
        (Multiplicative.ofAdd (-(TauCeti.derivationComp (B := K) fP d)))).val *
      (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG)⁻¹ =
      (TauCeti.derivationMulEquivTangentKer K G K (Multiplicative.ofAdd d₂)).val := by
    let p_conj := AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG *
      (TauCeti.derivationMulEquivTangentKer K G K
        (Multiplicative.ofAdd (-(TauCeti.derivationComp (B := K) fP d)))).val *
      (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG)⁻¹
    have hmem : p_conj ∈ TauCeti.tangentKer K G K := by
      rw [TauCeti.tangentKer_def, MonoidHom.mem_ker]
      have hred_q : TauCeti.dualNumberReduction K G K
          (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG) = qG := by
        apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
        simp [TauCeti.dualNumberReduction_apply, AlgHom.mapValue_apply]
      have hred_qinv : TauCeti.dualNumberReduction K G K
          (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG)⁻¹ = qG⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        calc TauCeti.dualNumberReduction K G K
                (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG)⁻¹ * qG
            = TauCeti.dualNumberReduction K G K
                (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG)⁻¹ *
              TauCeti.dualNumberReduction K G K
                (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG) := by rw [hred_q]
          _ = TauCeti.dualNumberReduction K G K
                ((AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG)⁻¹ *
                  AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG) := (map_mul _ _ _).symm
          _ = 1 := by
              have hinv : (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG)⁻¹ *
                  AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG = 1 := inv_mul_cancel _
              rw [hinv, map_one]
      have hred_p : TauCeti.dualNumberReduction K G K
          (TauCeti.derivationMulEquivTangentKer K G K
            (Multiplicative.ofAdd (-(TauCeti.derivationComp (B := K) fP d)))).val = 1 := by
        let y : WithConv (G →ₐ[K] DualNumber C) :=
          (TauCeti.derivationMulEquivTangentKer K G K
            (Multiplicative.ofAdd (-(TauCeti.derivationComp (B := K) fP d)))).val
        have h2 : y ∈ TauCeti.tangentKer K G K :=
          (TauCeti.derivationMulEquivTangentKer K G K
            (Multiplicative.ofAdd (-(TauCeti.derivationComp (B := K) fP d)))).property
        rwa [TauCeti.tangentKer_def, MonoidHom.mem_ker] at h2
      change TauCeti.dualNumberReduction K G K
        (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG *
          (TauCeti.derivationMulEquivTangentKer K G K
            (Multiplicative.ofAdd (-(TauCeti.derivationComp (B := K) fP d)))).val *
          (AlgHom.mapValue (TrivSqZeroExt.inlAlgHom K C C) qG)⁻¹) = 1
      rw [map_mul, map_mul, hred_q, hred_p, hred_qinv, _root_.mul_one, mul_inv_cancel]
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TauCeti.fst_apply_of_mem_tangentKer hmem x,
        TauCeti.fst_apply_of_mem_tangentKer
            (TauCeti.derivationMulEquivTangentKer K G K _).property x]
    · rw [Derivation.snd_conjugate_tangentPoint,
        TauCeti.derivationMulEquivTangentKer_apply_snd, toAdd_ofAdd]
  have hprod : AlgHom.mapValue ψ (toConv φ) =
      (TauCeti.derivationMulEquivTangentKer K G K (Multiplicative.ofAdd (d₁ + d₂))).val := by
    rw [hval ψ, hB, hPinv, hq, hconj]
    have hmul := congrArg Subtype.val
      (map_mul (TauCeti.derivationMulEquivTangentKer K G K)
        (Multiplicative.ofAdd d₁) (Multiplicative.ofAdd d₂))
    simpa only [Subgroup.coe_mul, ← ofAdd_add] using hmul.symm
  apply Derivation.ext; intro x
  have hsnd := congrArg (fun p : WithConv (G →ₐ[K] DualNumber C) ↦
    TrivSqZeroExt.snd (p.ofConv x)) hprod
  rw [TauCeti.derivationMulEquivTangentKer_apply_snd, toAdd_ofAdd] at hsnd
  have hlhs : TrivSqZeroExt.snd ((AlgHom.mapValue ψ (toConv φ)).ofConv x) =
      counitDerivationPullback φ hε d x := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply]
    have h1 := TauCeti.derivationMulEquivTangentKer_apply_snd (R := K) (A := A) (B := K)
      (Multiplicative.ofAdd d) (φ x)
    rw [toAdd_ofAdd] at h1
    apply (Bialgebra.CounitAlgebra.algEquivSelf K G K).injective
    change Bialgebra.CounitAlgebra.algEquivSelf K G K (TrivSqZeroExt.snd (ψA (φ x))) =
      Bialgebra.CounitAlgebra.algEquivSelf K G K
        ((Bialgebra.CounitAlgebra.algEquivSelf K G K).symm
          (Bialgebra.CounitAlgebra.algEquivSelf K A K (d (φ x))))
    rw [AlgEquiv.apply_symm_apply, Bialgebra.CounitAlgebra.algEquivSelf_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_apply]
    exact h1
  rw [hlhs] at hsnd
  have hneg : d₂ = -Derivation.adDerivation K qG (TauCeti.derivationComp (B := K) fP d) := by
    dsimp only [d₂]
    rw [← Derivation.adRepresentation_apply, map_neg, Derivation.adRepresentation_apply]
  rw [hsnd, hneg, sub_eq_add_neg]

/-- Polymorphic surjectivity characterization of `counitDerivationPullback` for a double-orbit
algebra map `G ⊗ G → B ⊗ (P ⊗ P)`. Abstracting over `G, B, P` keeps tensor-product typeclass
elaboration fast without unfolding `ChevalleyDatum` rings. -/
private theorem surjective_counitDerivationPullback_doubleOrbit_iff {K G B P : Type u} [Field K]
    [CommRing G] [HopfAlgebra K G] [CommRing B] [HopfAlgebra K B]
    [CommRing P] [HopfAlgebra K P]
    (φ : G ⊗[K] G →ₐ[K] B ⊗[K] (P ⊗[K] P))
    (hε : ∀ x : G ⊗[K] G, Coalgebra.counit (R := K) (φ x) = Coalgebra.counit (R := K) x)
    (iB : G →ₐc[K] B) (iP : G →ₐc[K] P)
    (q₀ q₁ : WithConv (G →ₐ[K] K))
    (hL : ∀ {R : Type u} [CommRing R] [Algebra K R] (ψ : (B ⊗[K] (P ⊗[K] P)) →ₐ[K] R),
      AlgHom.mapValue ψ (toConv (φ.comp Algebra.TensorProduct.includeLeft)) =
        AlgHom.mapValue ψ (toConv ((TauCeti.Bialgebra.TensorProduct.includeLeft
          (R := K) (H₁ := B) (H₂ := P ⊗[K] P)).comp iB).toAlgHom) *
          (AlgHom.mapValue (Algebra.ofId K R) q₀ *
            (AlgHom.mapValue ψ (toConv ((TauCeti.Bialgebra.TensorProduct.includeRight
              (R := K) (H₁ := B) (H₂ := P ⊗[K] P)).comp
              ((TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := P) (H₂ := P)).comp
                iP)).toAlgHom))⁻¹ *
            (AlgHom.mapValue (Algebra.ofId K R) q₀)⁻¹))
    (hR : ∀ {R : Type u} [CommRing R] [Algebra K R] (ψ : (B ⊗[K] (P ⊗[K] P)) →ₐ[K] R),
      AlgHom.mapValue ψ (toConv (φ.comp
        (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)))) =
        AlgHom.mapValue ψ (toConv ((TauCeti.Bialgebra.TensorProduct.includeLeft
          (R := K) (H₁ := B) (H₂ := P ⊗[K] P)).comp iB).toAlgHom) *
          (AlgHom.mapValue (Algebra.ofId K R) q₁ *
            (AlgHom.mapValue ψ (toConv ((TauCeti.Bialgebra.TensorProduct.includeRight
              (R := K) (H₁ := B) (H₂ := P ⊗[K] P)).comp
              ((TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := P) (H₂ := P)).comp
                iP)).toAlgHom))⁻¹ *
            (AlgHom.mapValue (Algebra.ofId K R) q₁)⁻¹)) :
    Function.Surjective
        (counitDerivationPullback (K := K) (H_X := G ⊗[K] G) (H_A := B ⊗[K] (P ⊗[K] P)) φ hε) ↔
      ∀ d₁ d₂ : Derivation K G (Bialgebra.CounitAlgebra K G K),
        ∃ dB : Derivation K B (Bialgebra.CounitAlgebra K B K),
        ∃ dP₀ dP₁ : Derivation K P (Bialgebra.CounitAlgebra K P K),
          TauCeti.derivationComp (B := K) iB dB -
            Derivation.adDerivation K
              (AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf K G K).symm.toAlgHom q₀)
              (TauCeti.derivationComp (B := K) iP dP₀) = d₁ ∧
          TauCeti.derivationComp (B := K) iB dB -
            Derivation.adDerivation K
              (AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf K G K).symm.toAlgHom q₁)
              (TauCeti.derivationComp (B := K) iP dP₁) = d₂ := by
  let dφ := counitDerivationPullback (K := K) (H_X := G ⊗[K] G) (H_A := B ⊗[K] (P ⊗[K] P)) φ hε
  let eT : Derivation K (G ⊗[K] G) (Bialgebra.CounitAlgebra K (G ⊗[K] G) K) ≃ₗ[K]
      Derivation K G (Bialgebra.CounitAlgebra K G K) ×
        Derivation K G (Bialgebra.CounitAlgebra K G K) :=
    (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := G) (H₂ := G)).toLinearEquiv
  let eS : Derivation K (B ⊗[K] (P ⊗[K] P))
      (Bialgebra.CounitAlgebra K (B ⊗[K] (P ⊗[K] P)) K) ≃ₗ[K]
      Derivation K B (Bialgebra.CounitAlgebra K B K) ×
        (Derivation K P (Bialgebra.CounitAlgebra K P K) ×
          Derivation K P (Bialgebra.CounitAlgebra K P K)) :=
    (Derivation.tensorProductLieEquiv (R := K) (B := K)
      (H₁ := B) (H₂ := P ⊗[K] P)).toLinearEquiv.trans
      (LinearEquiv.prodCongr (LinearEquiv.refl K _)
        (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := P) (H₂ := P)).toLinearEquiv)
  let fB : G →ₐc[K] B ⊗[K] (P ⊗[K] P) :=
    (TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := B) (H₂ := P ⊗[K] P)).comp iB
  let fP₀ : G →ₐc[K] B ⊗[K] (P ⊗[K] P) :=
    (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := B) (H₂ := P ⊗[K] P)).comp
      ((TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := P) (H₂ := P)).comp iP)
  let fP₁ : G →ₐc[K] B ⊗[K] (P ⊗[K] P) :=
    (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := B) (H₂ := P ⊗[K] P)).comp
      ((TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := P) (H₂ := P)).comp iP)
  have hεL : ∀ x : G, Coalgebra.counit (R := K) ((φ.comp Algebra.TensorProduct.includeLeft) x) =
      Coalgebra.counit (R := K) x := fun x ↦ by
    simpa [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply] using hε (x ⊗ₜ 1)
  have hεR : ∀ x : G, Coalgebra.counit (R := K)
      ((φ.comp (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G))) x) =
      Coalgebra.counit (R := K) x := fun x ↦ by
    simpa [AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply] using hε (1 ⊗ₜ x)
  have hcomp_left : ∀ d,
      TauCeti.derivationComp (B := K)
        (TauCeti.Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := G) (H₂ := G)) (dφ d) =
      counitDerivationPullback (K := K) (H_X := G) (H_A := B ⊗[K] (P ⊗[K] P))
        (φ.comp Algebra.TensorProduct.includeLeft) hεL d := by
    intro d; apply Derivation.ext; intro x
    apply (Bialgebra.CounitAlgebra.algEquivSelf K G K).injective
    rw [TauCeti.algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
      TauCeti.Bialgebra.TensorProduct.includeLeft_apply]
    change Bialgebra.CounitAlgebra.algEquivSelf K (G ⊗[K] G) K (dφ d (x ⊗ₜ 1)) =
      Bialgebra.CounitAlgebra.algEquivSelf K G K
        ((Bialgebra.CounitAlgebra.algEquivSelf K G K).symm
          (Bialgebra.CounitAlgebra.algEquivSelf K (B ⊗[K] (P ⊗[K] P)) K
            (d (φ (x ⊗ₜ 1)))))
    rw [AlgEquiv.apply_symm_apply]
    change Bialgebra.CounitAlgebra.algEquivSelf K (G ⊗[K] G) K
      ((Bialgebra.CounitAlgebra.algEquivSelf K (G ⊗[K] G) K).symm
        (Bialgebra.CounitAlgebra.algEquivSelf K (B ⊗[K] (P ⊗[K] P)) K (d (φ (x ⊗ₜ 1))))) = _
    rw [AlgEquiv.apply_symm_apply]
  have hcomp_right : ∀ d,
      TauCeti.derivationComp (B := K)
        (TauCeti.Bialgebra.TensorProduct.includeRight (R := K) (H₁ := G) (H₂ := G)) (dφ d) =
      counitDerivationPullback (K := K) (H_X := G) (H_A := B ⊗[K] (P ⊗[K] P))
        (φ.comp (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G))) hεR d := by
    intro d; apply Derivation.ext; intro x
    apply (Bialgebra.CounitAlgebra.algEquivSelf K G K).injective
    rw [TauCeti.algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
      TauCeti.Bialgebra.TensorProduct.includeRight_apply]
    change Bialgebra.CounitAlgebra.algEquivSelf K (G ⊗[K] G) K (dφ d (1 ⊗ₜ x)) =
      Bialgebra.CounitAlgebra.algEquivSelf K G K
        ((Bialgebra.CounitAlgebra.algEquivSelf K G K).symm
          (Bialgebra.CounitAlgebra.algEquivSelf K (B ⊗[K] (P ⊗[K] P)) K
            (d (φ (1 ⊗ₜ x)))))
    rw [AlgEquiv.apply_symm_apply]
    change Bialgebra.CounitAlgebra.algEquivSelf K (G ⊗[K] G) K
      ((Bialgebra.CounitAlgebra.algEquivSelf K (G ⊗[K] G) K).symm
        (Bialgebra.CounitAlgebra.algEquivSelf K (B ⊗[K] (P ⊗[K] P)) K (d (φ (1 ⊗ₜ x))))) = _
    rw [AlgEquiv.apply_symm_apply]
  have heval : ∀ d,
      eT (dφ d) =
        (TauCeti.derivationComp (B := K) iB (eS d).1 -
          Derivation.adDerivation K
            (AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf K G K).symm.toAlgHom q₀)
            (TauCeti.derivationComp (B := K) iP (eS d).2.1),
         TauCeti.derivationComp (B := K) iB (eS d).1 -
          Derivation.adDerivation K
            (AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf K G K).symm.toAlgHom q₁)
            (TauCeti.derivationComp (B := K) iP (eS d).2.2)) := by
    intro d
    have hB : TauCeti.derivationComp (B := K) fB d =
        TauCeti.derivationComp (B := K) iB (eS d).1 := by
      simp only [eS, LinearEquiv.trans_apply, LieEquiv.coe_toLinearEquiv,
        Derivation.tensorProductLieEquiv_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply, fB, TauCeti.derivationComp_comp, LinearMap.comp_apply]
    have hP0 : TauCeti.derivationComp (B := K) fP₀ d =
        TauCeti.derivationComp (B := K) iP (eS d).2.1 := by
      simp only [eS, LinearEquiv.trans_apply, LieEquiv.coe_toLinearEquiv,
        Derivation.tensorProductLieEquiv_apply, LinearEquiv.prodCongr_apply,
        fP₀, TauCeti.derivationComp_comp, LinearMap.comp_apply]
    have hP1 : TauCeti.derivationComp (B := K) fP₁ d =
        TauCeti.derivationComp (B := K) iP (eS d).2.2 := by
      simp only [eS, LinearEquiv.trans_apply, LieEquiv.coe_toLinearEquiv,
        Derivation.tensorProductLieEquiv_apply, LinearEquiv.prodCongr_apply,
        fP₁, TauCeti.derivationComp_comp, LinearMap.comp_apply]
    have h1 := counitDerivationPullback_conjFactor (K := K) (G := G) (A := B ⊗[K] (P ⊗[K] P))
      (φ.comp Algebra.TensorProduct.includeLeft) hεL fB fP₀ q₀ hL d
    have h2 := counitDerivationPullback_conjFactor (K := K) (G := G) (A := B ⊗[K] (P ⊗[K] P))
      (φ.comp (Algebra.TensorProduct.includeRight (R := K) (A := G) (B := G)))
      hεR fB fP₁ q₁ hR d
    apply Prod.ext
    · simp only [eT, LieEquiv.coe_toLinearEquiv, Derivation.tensorProductLieEquiv_apply]
      rw [hcomp_left, h1, hB, hP0]
    · simp only [eT, LieEquiv.coe_toLinearEquiv, Derivation.tensorProductLieEquiv_apply]
      rw [hcomp_right, h2, hB, hP1]
  constructor
  · intro hsurj d₁ d₂
    obtain ⟨d, hd⟩ := hsurj (eT.symm (d₁, d₂))
    have hpair : eT (dφ d) = (d₁, d₂) := by rw [hd, eT.apply_symm_apply]
    rw [heval d, Prod.mk.injEq] at hpair
    exact ⟨(eS d).1, (eS d).2.1, (eS d).2.2, hpair.1, hpair.2⟩
  · intro hlie w
    obtain ⟨dB, dP₀, dP₁, h1, h2⟩ := hlie (eT w).1 (eT w).2
    refine ⟨eS.symm (dB, (dP₀, dP₁)), eT.injective ?_⟩
    rw [heval, eS.apply_symm_apply, h1, h2, Prod.mk.eta]

section MatrixTangent

attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type u) [Field K] [CharZero K]

/-- Canonical `K`-linear equivalence `Lie(G_D/K) ≃ₗ[K] K ⊗[ℚ] t.lieAlgebra ht`. -/
private noncomputable def coordTangentEquiv [IsAlgClosed K] :
    Derivation K (D.coordRing K) (Bialgebra.CounitAlgebra K (D.coordRing K) K) ≃ₗ[K]
      K ⊗[ℚ] t.lieAlgebra ht :=
  let e1 : Derivation K (D.coordRing K) (Bialgebra.CounitAlgebra K (D.coordRing K) K) ≃ₗ⁅K⁆
      (D.coordIdeal K).lieSubalgebra (B := K) :=
    HopfIdeal.quotientLieEquiv (B := K) (D.coordIdeal K)
  let e2 : (D.coordIdeal K).lieSubalgebra (B := K) ≃ₗ⁅K⁆ D.tangentLieSubalgebra K :=
    (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).ofSubalgebras _ _ rfl
  let e3 : D.tangentLieSubalgebra K ≃ₗ⁅K⁆ D.lieImage K :=
    LieEquiv.ofEq _ _ (congrArg SetLike.coe (D.tangentLieSubalgebra_eq_lieImage K))
  let e4 : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ⁅K⁆ D.lieImage K :=
    (D.matrixRep K).equivRangeOfInjective (D.matrixRep_injective K)
  (((e1.trans e2).trans e3).trans e4.symm).toLinearEquiv

private theorem matrixRep_coordTangentEquiv [IsAlgClosed K]
    (d : Derivation K (D.coordRing K) (Bialgebra.CounitAlgebra K (D.coordRing K) K)) :
    D.matrixRep K (D.coordTangentEquiv K d) =
      GeneralLinear.tangentMatrix D.dim (HopfIdeal.quotientLieHom (D.coordIdeal K) d) := by
  let e1 := HopfIdeal.quotientLieEquiv (B := K) (D.coordIdeal K)
  let e2 := (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).ofSubalgebras
    ((D.coordIdeal K).lieSubalgebra (B := K)) (D.tangentLieSubalgebra K) rfl
  let e3 := LieEquiv.ofEq (D.tangentLieSubalgebra K) (D.lieImage K)
    (congrArg SetLike.coe (D.tangentLieSubalgebra_eq_lieImage K))
  let e4 := (D.matrixRep K).equivRangeOfInjective (D.matrixRep_injective K)
  have h4 : D.matrixRep K (e4.symm (e3 (e2 (e1 d)))) = (e3 (e2 (e1 d))).val :=
    congrArg Subtype.val (e4.apply_symm_apply (e3 (e2 (e1 d))))
  change D.matrixRep K (e4.symm (e3 (e2 (e1 d)))) = _
  rw [h4]
  have h32 : (e3 (e2 (e1 d))).val =
      GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim (e1 d).val := rfl
  rw [h32]
  have h1 : (e1 d).val = HopfIdeal.quotientLieHom (D.coordIdeal K) d :=
    HopfIdeal.quotientLieEquiv_apply_coe (B := K) (D.coordIdeal K) d
  rw [h1, GeneralLinear.tangentLieEquivMatrix_apply]

private theorem coordTangentEquiv_adDerivation [IsAlgClosed K] (h : D.points K)
    (d : Derivation K (D.coordRing K) (Bialgebra.CounitAlgebra K (D.coordRing K) K)) :
    D.coordTangentEquiv K
      (Derivation.adDerivation K
        (AlgHom.mapValue
          (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
          ((D.coordPointsEquiv K).symm h)) d) =
      D.adjointActionGL K h • D.coordTangentEquiv K d := by
  apply D.matrixRep_injective K
  have hq_ad : HopfIdeal.quotientLieHom (D.coordIdeal K)
      (Derivation.adDerivation K
        (AlgHom.mapValue
          (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
          ((D.coordPointsEquiv K).symm h)) d) =
      Derivation.adDerivation K
        (BialgHom.mapDomain
          (A := Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K D.dim) K)
          (Bialgebra.Quotient.mkBialgHom (D.coordIdeal K).toIdeal)
          (AlgHom.mapValue
            (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
            ((D.coordPointsEquiv K).symm h)))
        (HopfIdeal.quotientLieHom (D.coordIdeal K) d) :=
    HopfIdeal.quotientLieHom_adDerivation (D.coordIdeal K) _ _
  have hmat : GeneralLinear.counitPointsMulEquiv D.dim
      (BialgHom.mapDomain
        (A := Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K D.dim) K)
        (Bialgebra.Quotient.mkBialgHom (D.coordIdeal K).toIdeal)
        (AlgHom.mapValue
          (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
          ((D.coordPointsEquiv K).symm h))) =
      (h : Matrix.GeneralLinearGroup (Fin D.dim) K) := by
    rw [GeneralLinear.counitPointsMulEquiv_eq_pointsMulEquiv]
    have hq := D.coe_coordPointsEquiv_apply K ((D.coordPointsEquiv K).symm h)
    rw [MulEquiv.apply_symm_apply] at hq
    rw [hq]
    congr 1
    apply WithConv.ofConv_injective; apply AlgHom.ext; intro x
    erw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply,
      AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
      CommHopfAlgCat.quotientPointsHom_apply_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
      Bialgebra.CounitAlgebra.algEquivSelf_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]
    rfl
  calc D.matrixRep K
        (D.coordTangentEquiv K
          (Derivation.adDerivation K
            (AlgHom.mapValue
              (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
              ((D.coordPointsEquiv K).symm h)) d))
      = GeneralLinear.tangentMatrix D.dim
          (HopfIdeal.quotientLieHom (D.coordIdeal K)
            (Derivation.adDerivation K
              (AlgHom.mapValue
                (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
                ((D.coordPointsEquiv K).symm h)) d)) :=
        D.matrixRep_coordTangentEquiv K _
    _ = GeneralLinear.tangentMatrix D.dim
          (Derivation.adDerivation K
            (BialgHom.mapDomain
              (A := Bialgebra.CounitAlgebra K (GeneralLinear.coordinateHopfAlgebra K D.dim) K)
              (Bialgebra.Quotient.mkBialgHom (D.coordIdeal K).toIdeal)
              (AlgHom.mapValue
                (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
                ((D.coordPointsEquiv K).symm h)))
            (HopfIdeal.quotientLieHom (D.coordIdeal K) d)) :=
        congrArg (GeneralLinear.tangentMatrix D.dim) hq_ad
    _ = ((h : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *
          GeneralLinear.tangentMatrix D.dim (HopfIdeal.quotientLieHom (D.coordIdeal K) d) *
          (((h : Matrix.GeneralLinearGroup (Fin D.dim) K)⁻¹ :
            Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) := by
        rw [GeneralLinear.tangentMatrix_adDerivation, hmat]
    _ = D.matrixRep K (D.adjointActionGL K h • D.coordTangentEquiv K d) := by
        rw [D.matrixRep_adjointActionGL K, D.matrixRep_coordTangentEquiv K]; rfl

omit [CharZero K] in
private theorem quotientLieHom_derivationComp_parabolicQuotientMap (J : Set (Fin t.rank))
    (d : Derivation K (D.parabolicRing K J)
      (Bialgebra.CounitAlgebra K (D.parabolicRing K J) K)) :
    HopfIdeal.quotientLieHom (D.coordIdeal K)
      (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom d) =
      HopfIdeal.quotientLieHom (D.parabolicIdeal K J) d := by
  apply Derivation.ext; intro x
  apply (Bialgebra.CounitAlgebra.algEquivSelf K
    (GeneralLinear.coordinateHopfAlgebra K D.dim) K).injective
  have hcomp : (D.parabolicQuotientMap K J).hom.comp
      (Bialgebra.Quotient.mkBialgHom (R := K) (D.coordIdeal K).toIdeal) =
      Bialgebra.Quotient.mkBialgHom (R := K) (D.parabolicIdeal K J).toIdeal :=
    congrArg CommHopfAlgCat.Hom.hom (D.mkQuotient_comp_parabolicQuotientMap K J)
  let d' : Derivation K (GeneralLinear.coordinateHopfAlgebra K D.dim ⧸ (D.coordIdeal K).toIdeal)
      (Bialgebra.CounitAlgebra K
        (GeneralLinear.coordinateHopfAlgebra K D.dim ⧸ (D.coordIdeal K).toIdeal) K) :=
    TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom d
  have h1 : HopfIdeal.quotientLieHom (D.coordIdeal K) d' x =
      TauCeti.derivationComp (B := K)
        (Bialgebra.Quotient.mkBialgHom (R := K) (D.coordIdeal K).toIdeal) d' x :=
    Derivation.congr_fun (HopfIdeal.quotientLieHom_apply (D.coordIdeal K) d') x
  have h2 : HopfIdeal.quotientLieHom (D.parabolicIdeal K J) d x =
      TauCeti.derivationComp (B := K)
        (Bialgebra.Quotient.mkBialgHom (R := K) (D.parabolicIdeal K J).toIdeal) d x :=
    Derivation.congr_fun (HopfIdeal.quotientLieHom_apply (D.parabolicIdeal K J) d) x
  change Bialgebra.CounitAlgebra.algEquivSelf K
      (GeneralLinear.coordinateHopfAlgebra K D.dim) K
      (HopfIdeal.quotientLieHom (D.coordIdeal K) d' x) = _
  rw [h1, h2, TauCeti.algEquivSelf_derivationComp_apply, TauCeti.algEquivSelf_derivationComp_apply]
  let y : D.coordRing K := Bialgebra.Quotient.mkBialgHom (R := K) (D.coordIdeal K).toIdeal x
  change Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K
      (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom d y) = _
  rw [TauCeti.algEquivSelf_derivationComp_apply]
  have hx : (D.parabolicQuotientMap K J).hom y =
      Bialgebra.Quotient.mkBialgHom (R := K) (D.parabolicIdeal K J).toIdeal x :=
    DFunLike.congr_fun hcomp x
  exact congrArg (fun z ↦ Bialgebra.CounitAlgebra.algEquivSelf K (D.parabolicRing K J) K (d z)) hx

private theorem mem_parabolicLieSubalgebra_iff_exists_derivation [IsAlgClosed K]
    (J : Set (Fin t.rank)) (y : K ⊗[ℚ] t.lieAlgebra ht) :
    y ∈ t.parabolicLieSubalgebra ht K J ↔
      ∃ d : Derivation K (D.parabolicRing K J)
        (Bialgebra.CounitAlgebra K (D.parabolicRing K J) K),
        D.coordTangentEquiv K
          (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom d) = y := by
  constructor
  · intro hy
    have hM : D.matrixRep K y ∈ D.parabolicTangentLieSubalgebra K J := by
      rw [D.parabolicTangentLieSubalgebra_eq K J]; exact ⟨y, hy, rfl⟩
    obtain ⟨dGL, hdGL, hMd⟩ := (LieSubalgebra.mem_map
      (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom
      ((D.parabolicIdeal K J).lieSubalgebra (B := K)) (D.matrixRep K y)).mp hM
    let d := (HopfIdeal.quotientLieEquiv (B := K) (D.parabolicIdeal K J)).symm ⟨dGL, hdGL⟩
    refine ⟨d, D.matrixRep_injective K ?_⟩
    rw [D.matrixRep_coordTangentEquiv K, D.quotientLieHom_derivationComp_parabolicQuotientMap K J]
    have hq : HopfIdeal.quotientLieHom (D.parabolicIdeal K J) d = dGL := by
      have hc : (HopfIdeal.quotientLieEquiv (B := K) (D.parabolicIdeal K J) d).val =
          HopfIdeal.quotientLieHom (D.parabolicIdeal K J) d :=
        HopfIdeal.quotientLieEquiv_apply_coe (B := K) (D.parabolicIdeal K J) d
      rw [← hc, LieEquiv.apply_symm_apply]
    rw [hq, ← GeneralLinear.tangentLieEquivMatrix_apply (R := K) (B := K),
      ← LieEquiv.coe_toLieHom, hMd]
  · rintro ⟨d, rfl⟩
    have hM : D.matrixRep K (D.coordTangentEquiv K
        (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom d)) ∈
        D.parabolicTangentLieSubalgebra K J := by
      rw [D.matrixRep_coordTangentEquiv K, D.quotientLieHom_derivationComp_parabolicQuotientMap K J]
      refine (LieSubalgebra.mem_map
        (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).toLieHom
        ((D.parabolicIdeal K J).lieSubalgebra (B := K)) _).mpr
        ⟨HopfIdeal.quotientLieHom (D.parabolicIdeal K J) d, ?_, ?_⟩
      · have hc : (HopfIdeal.quotientLieEquiv (B := K) (D.parabolicIdeal K J) d).val =
            HopfIdeal.quotientLieHom (D.parabolicIdeal K J) d :=
          HopfIdeal.quotientLieEquiv_apply_coe (B := K) (D.parabolicIdeal K J) d
        rw [← hc]; exact (HopfIdeal.quotientLieEquiv (B := K) (D.parabolicIdeal K J) d).property
      · exact GeneralLinear.tangentLieEquivMatrix_apply (R := K) (B := K) D.dim _
    rw [D.parabolicTangentLieSubalgebra_eq K J] at hM
    obtain ⟨y', hy', heq⟩ := hM
    rwa [D.matrixRep_injective K heq] at hy'

end MatrixTangent

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type u) [Field K] [CharZero K]

private theorem derivation_doubleOrbit_iff_lie [IsAlgClosed K]
    (J : Set (Fin t.rank)) (h₀ h₁ : D.points K) :
    (∀ d₁ d₂ : Derivation K (D.coordRing K) (Bialgebra.CounitAlgebra K (D.coordRing K) K),
        ∃ dB : Derivation K (D.borelRing K) (Bialgebra.CounitAlgebra K (D.borelRing K) K),
        ∃ dP₀ dP₁ : Derivation K (D.parabolicRing K J)
          (Bialgebra.CounitAlgebra K (D.parabolicRing K J) K),
          TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K ∅).hom dB -
            Derivation.adDerivation K
              (AlgHom.mapValue
                (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
                ((D.coordPointsEquiv K).symm h₀))
              (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom dP₀) = d₁ ∧
          TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K ∅).hom dB -
            Derivation.adDerivation K
              (AlgHom.mapValue
                (Bialgebra.CounitAlgebra.algEquivSelf K (D.coordRing K) K).symm.toAlgHom
                ((D.coordPointsEquiv K).symm h₁))
              (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom dP₁) = d₂) ↔
    ∀ z₁ z₂ : K ⊗[ℚ] t.lieAlgebra ht,
      ∃ x ∈ t.borelLieSubalgebra ht K,
      ∃ y₁ ∈ t.parabolicLieSubalgebra ht K J,
      ∃ y₂ ∈ t.parabolicLieSubalgebra ht K J,
        x - D.adjointActionGL K h₀ • y₁ = z₁ ∧ x - D.adjointActionGL K h₁ • y₂ = z₂ := by
  constructor
  · intro hsurj z₁ z₂
    obtain ⟨dB, dP₀, dP₁, h1, h2⟩ :=
      hsurj ((D.coordTangentEquiv K).symm z₁) ((D.coordTangentEquiv K).symm z₂)
    refine ⟨D.coordTangentEquiv K
        (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K ∅).hom dB),
      (D.mem_parabolicLieSubalgebra_iff_exists_derivation K ∅ _).mpr ⟨dB, rfl⟩,
      D.coordTangentEquiv K
        (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom dP₀),
      (D.mem_parabolicLieSubalgebra_iff_exists_derivation K J _).mpr ⟨dP₀, rfl⟩,
      D.coordTangentEquiv K
        (TauCeti.derivationComp (B := K) (D.parabolicQuotientMap K J).hom dP₁),
      (D.mem_parabolicLieSubalgebra_iff_exists_derivation K J _).mpr ⟨dP₁, rfl⟩, ?_, ?_⟩
    · have := congrArg (D.coordTangentEquiv K) h1
      simpa only [map_sub, D.coordTangentEquiv_adDerivation K h₀,
        LinearEquiv.apply_symm_apply] using this
    · have := congrArg (D.coordTangentEquiv K) h2
      simpa only [map_sub, D.coordTangentEquiv_adDerivation K h₁,
        LinearEquiv.apply_symm_apply] using this
  · intro hlie d₁ d₂
    obtain ⟨x, hx, y₁, hy₁, y₂, hy₂, h1, h2⟩ :=
      hlie (D.coordTangentEquiv K d₁) (D.coordTangentEquiv K d₂)
    obtain ⟨dB, rfl⟩ := (D.mem_parabolicLieSubalgebra_iff_exists_derivation K ∅ x).mp hx
    obtain ⟨dP₀, rfl⟩ := (D.mem_parabolicLieSubalgebra_iff_exists_derivation K J y₁).mp hy₁
    obtain ⟨dP₁, rfl⟩ := (D.mem_parabolicLieSubalgebra_iff_exists_derivation K J y₂).mp hy₂
    refine ⟨dB, dP₀, dP₁, (D.coordTangentEquiv K).injective ?_,
      (D.coordTangentEquiv K).injective ?_⟩
    · simpa only [map_sub, D.coordTangentEquiv_adDerivation K h₀] using h1
    · simpa only [map_sub, D.coordTangentEquiv_adDerivation K h₁] using h2

/-- Right translation `(g₀, g₁) ↦ (g₀ h₀, g₁ h₁)` is a homeomorphism of
`(Fin 2 → D.points K, D.pointsTupleTopology K 2)`. -/
private noncomputable def pointsTupleTwoRightMulHomeomorph (h₀ h₁ : D.points K) :
    @Homeomorph (Fin 2 → D.points K) (Fin 2 → D.points K)
      (D.pointsTupleTopology K 2) (D.pointsTupleTopology K 2) :=
  let _ := D.pointsTupleTopology K 2
  { toFun := fun g ↦ ![g 0 * h₀, g 1 * h₁]
    invFun := fun g ↦ ![g 0 * h₀⁻¹, g 1 * h₁⁻¹]
    left_inv := fun g ↦ by ext i; fin_cases i <;> simp
    right_inv := fun g ↦ by ext i; fin_cases i <;> simp
    continuous_toFun := by
      have heq : (fun g : Fin 2 → D.points K ↦ ![g 0 * h₀, g 1 * h₁]) =
          (fun g a ↦ g a * ![h₀, h₁] a) := by ext g i; fin_cases i <;> rfl
      rw [heq]; exact D.continuous_pointsTuple_rightMul K ![h₀, h₁]
    continuous_invFun := by
      have heq : (fun g : Fin 2 → D.points K ↦ ![g 0 * h₀⁻¹, g 1 * h₁⁻¹]) =
          (fun g a ↦ g a * ![h₀⁻¹, h₁⁻¹] a) := by ext g i; fin_cases i <;> rfl
      rw [heq]; exact D.continuous_pointsTuple_rightMul K ![h₀⁻¹, h₁⁻¹] }

private theorem isOpen_doubleOrbit_iff_lie [IsAlgClosed K]
    (J : Set (Fin t.rank)) (h₀ h₁ : D.points K) :
    @IsOpen _ (D.doubleFlagTopology K J J)
      (MulAction.orbit (D.borelSubgroup K)
        ((h₀ : D.points K ⧸ D.standardParabolic K J),
          (h₁ : D.points K ⧸ D.standardParabolic K J))) ↔
    ∀ z₁ z₂ : K ⊗[ℚ] t.lieAlgebra ht,
      ∃ x ∈ t.borelLieSubalgebra ht K,
      ∃ y₁ ∈ t.parabolicLieSubalgebra ht K J,
      ∃ y₂ ∈ t.parabolicLieSubalgebra ht K J,
        x - D.adjointActionGL K h₀ • y₁ = z₁ ∧ x - D.adjointActionGL K h₁ • y₂ = z₂ := by
  let _ := D.pointsTupleTopology K 2
  let _ := D.doubleSchemeModObj K J h₀ h₁
  let R := D.pointsTupleTwoRightMulHomeomorph K h₀ h₁
  rw [D.isOpen_doubleFlagTopology_iff K]
  have hR : IsOpen ((fun g : Fin 2 → D.points K ↦
        ((g 0 : D.points K ⧸ D.standardParabolic K J),
          (g 1 : D.points K ⧸ D.standardParabolic K J))) ⁻¹'
        MulAction.orbit (D.borelSubgroup K)
          ((h₀ : D.points K ⧸ D.standardParabolic K J),
            (h₁ : D.points K ⧸ D.standardParabolic K J))) ↔
      IsOpen (R ⁻¹' ((fun g : Fin 2 → D.points K ↦
        ((g 0 : D.points K ⧸ D.standardParabolic K J),
          (g 1 : D.points K ⧸ D.standardParabolic K J))) ⁻¹'
        MulAction.orbit (D.borelSubgroup K)
          ((h₀ : D.points K ⧸ D.standardParabolic K J),
            (h₁ : D.points K ⧸ D.standardParabolic K J)))) :=
    R.isOpen_preimage.symm
  rw [hR]
  change IsOpen ((fun g : Fin 2 → D.points K ↦ ![g 0 * h₀, g 1 * h₁]) ⁻¹' _) ↔ _
  rw [← D.preimage_orbit_eq_rightTranslate K J h₀ h₁]
  have _ : Algebra.FiniteType K (D.doubleSpaceRing K) :=
    Algebra.FiniteType.trans (R := K) (S := D.coordRing K) (A := D.doubleSpaceRing K)
      inferInstance inferInstance
  have hε' : ∀ x : D.doubleSpaceRing K,
      Coalgebra.counit (R := K) (D.orbitAlgHom K J h₀ h₁ x) = Coalgebra.counit (R := K) x := by
    intro x
    have hx := DFunLike.congr_fun (D.counit_comp_orbitAlgHom K J h₀ h₁) x
    simpa only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply] using hx
  have hlc := isLocallyClosed_orbit_hopf (K := K) (H_A := D.doubleActionRing K J)
    (H_X := D.doubleSpaceRing K) (D.doubleSchemeModObj K J h₀ h₁)
  have hopen := (isOpen_orbit_iff_surjective_differential (K := K)
      (H_A := D.doubleActionRing K J) (H_X := D.doubleSpaceRing K)
      (D.doubleSchemeModObj K J h₀ h₁) (D.orbitAlgHom K J h₀ h₁) hε'
      (D.orbitMap_left_eq_specMap K J h₀ h₁)).trans
    (surjective_counitDerivationPullback_doubleOrbit_iff (K := K)
      (G := D.coordRing K) (B := D.borelRing K) (P := D.parabolicRing K J)
      (D.orbitAlgHom K J h₀ h₁) hε'
      (D.parabolicQuotientMap K ∅).hom (D.parabolicQuotientMap K J).hom
      ((D.coordPointsEquiv K).symm h₀) ((D.coordPointsEquiv K).symm h₁)
      (fun ψ ↦ D.mapValue_orbitAlgHom_includeLeft K J h₀ h₁ ψ)
      (fun ψ ↦ D.mapValue_orbitAlgHom_includeRight K J h₀ h₁ ψ))
  rw [← D.isOpen_of_isLocallyClosed_iff_preimage K hlc]
  exact hopen.trans (D.derivation_doubleOrbit_iff_lie K J h₀ h₁)

omit [CharZero K] in
private theorem exists_sub_pair_gl_iff_sup_and_inf
    {V : Type*} [AddCommGroup V] [Module K V]
    (B P : Submodule K V) (φ₁ φ₂ : LinearMap.GeneralLinearGroup K V) :
    (∀ z₁ z₂ : V,
      ∃ x ∈ B, ∃ y₁ ∈ P, ∃ y₂ ∈ P, x - φ₁ • y₁ = z₁ ∧ x - φ₂ • y₂ = z₂) ↔
    (P.map (φ₁ : Module.End K V) ⊔ P.map (φ₂ : Module.End K V) = ⊤) ∧
      (B ⊔ (P.map (φ₁ : Module.End K V) ⊓ P.map (φ₂ : Module.End K V)) = ⊤) := by
  rw [← exists_sub_pair_iff_sup_and_inf K B
    (P.map (φ₁ : Module.End K V)) (P.map (φ₂ : Module.End K V))]
  constructor
  · intro h z₁ z₂
    obtain ⟨x, hx, y₁, hy₁, y₂, hy₂, h1, h2⟩ := h z₁ z₂
    exact ⟨x, hx, φ₁ • y₁, ⟨y₁, hy₁, rfl⟩, φ₂ • y₂, ⟨y₂, hy₂, rfl⟩, h1, h2⟩
  · intro h z₁ z₂
    obtain ⟨x, hx, _, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, h1, h2⟩ := h z₁ z₂
    exact ⟨x, hx, y₁, hy₁, y₂, hy₂, h1, h2⟩

omit [CharZero K] in
private theorem sup_and_inf_gl_congr
    {V : Type*} [AddCommGroup V] [Module K V]
    {B P : Submodule K V} {g₁ g₂ f₁ f₂ : LinearMap.GeneralLinearGroup K V}
    (h₁ : g₁ = f₁) (h₂ : g₂ = f₂)
    (h : (P.map (f₁ : Module.End K V) ⊔ P.map (f₂ : Module.End K V) = ⊤) ∧
      (B ⊔ (P.map (f₁ : Module.End K V) ⊓ P.map (f₂ : Module.End K V)) = ⊤)) :
    (P.map (g₁ : Module.End K V) ⊔ P.map (g₂ : Module.End K V) = ⊤) ∧
      (B ⊔ (P.map (g₁ : Module.End K V) ⊓ P.map (g₂ : Module.End K V)) = ⊤) := by
  subst h₁; subst h₂; exact h

/-- **Main geometric-Lie equivalence**: over an algebraically closed field `K` of characteristic
`0`, `D` has a dense open diagonal `B(K)`-orbit on `(G_D(K) / P_J(K))²` if and only if
`t.IsLieSphericalDoubleFlag ht K J`. -/
theorem hasOpenBorelDoubleFlagOrbit_iff_isLieSphericalDoubleFlag [IsAlgClosed K]
    (J : Set (Fin t.rank)) :
    HasOpenBorelDoubleFlagOrbit D K J J ↔ t.IsLieSphericalDoubleFlag ht K J := by
  rw [t.isLieSphericalDoubleFlag_iff_sup_and_inf ht K J]
  constructor
  · rintro ⟨⟨q₀, q₁⟩, hopen, _⟩
    obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective q₀
    obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    exact ⟨⟨D.adjointActionGL K h₀, D.adjointActionGL_mem_innerAutGroup K h₀⟩,
      ⟨D.adjointActionGL K h₁, D.adjointActionGL_mem_innerAutGroup K h₁⟩,
      (exists_sub_pair_gl_iff_sup_and_inf K (t.borelLieSubalgebra ht K).toSubmodule
        (t.parabolicLieSubalgebra ht K J).toSubmodule _ _).mp
        ((D.isOpen_doubleOrbit_iff_lie K J h₀ h₁).mp hopen)⟩
  · rintro ⟨φ₁, φ₂, hlie⟩
    have h1 : φ₁.val ∈ (D.adjointActionGL K).range := by
      rw [D.range_adjointActionGL K]; exact φ₁.property
    have h2 : φ₂.val ∈ (D.adjointActionGL K).range := by
      rw [D.range_adjointActionGL K]; exact φ₂.property
    obtain ⟨h₀, hh₀⟩ := h1
    obtain ⟨h₁, hh₁⟩ := h2
    have hopen : @IsOpen _ (D.doubleFlagTopology K J J)
        (MulAction.orbit (D.borelSubgroup K)
          ((h₀ : D.points K ⧸ D.standardParabolic K J),
            (h₁ : D.points K ⧸ D.standardParabolic K J))) :=
      (D.isOpen_doubleOrbit_iff_lie K J h₀ h₁).mpr
        ((exists_sub_pair_gl_iff_sup_and_inf K (t.borelLieSubalgebra ht K).toSubmodule
          (t.parabolicLieSubalgebra ht K J).toSubmodule _ _).mpr
          (sup_and_inf_gl_congr K hh₀ hh₁ hlie))
    refine ⟨((h₀ : D.points K ⧸ D.standardParabolic K J),
        (h₁ : D.points K ⧸ D.standardParabolic K J)), hopen, ?_⟩
    let _ : TopologicalSpace
        ((D.points K ⧸ D.standardParabolic K J) × (D.points K ⧸ D.standardParabolic K J)) :=
      D.doubleFlagTopology K J J
    let _ : TopologicalSpace (Fin 2 → D.points K) := D.pointsTupleTopology K 2
    have _ : IrreducibleSpace (Fin 2 → D.points K) := D.irreducibleSpace_pointsTupleTwo K
    rw [dense_iff_inter_open]
    intro U hU ⟨y, hy⟩
    let π : (Fin 2 → D.points K) →
        (D.points K ⧸ D.standardParabolic K J) × (D.points K ⧸ D.standardParabolic K J) :=
      fun g ↦ ((g 0 : D.points K ⧸ D.standardParabolic K J),
        (g 1 : D.points K ⧸ D.standardParabolic K J))
    obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective y.1
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective y.2
    have hgy : π ![g₀, g₁] = y := Prod.ext hg₀ hg₁
    obtain ⟨g, hgO, hgU⟩ := nonempty_preirreducible_inter
      ((D.isOpen_doubleFlagTopology_iff K).mp hopen)
      ((D.isOpen_doubleFlagTopology_iff K).mp hU)
      ⟨![h₀, h₁], MulAction.mem_orbit_self _⟩
      ⟨![g₀, g₁], by change π ![g₀, g₁] ∈ U; rwa [hgy]⟩
    exact ⟨π g, hgU, hgO⟩

/-- **Rational invariant obstruction for `IsLieSphericalDoubleFlag`**: over an algebraically closed
field `K` of characteristic `0`, a `(B × P_J × P_J)`-invariant ratio `P / Q` on `G_D(K)²` with
`Q(x) ≠ 0` and `P(x) Q(y) ≠ P(y) Q(x)` refutes `t.IsLieSphericalDoubleFlag ht K J`. -/
theorem not_isLieSphericalDoubleFlag_of_rationalInvariant [IsAlgClosed K]
    (J : Set (Fin t.rank))
    (P Q : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K)
    (hinv : ∀ (g : Fin 2 → D.points K) (b : D.borelSubgroup K)
      (p₀ p₁ : D.standardParabolic K J),
      let evalM (h : Fin 2 → D.points K) (f : MvPolynomial (Fin 2 × Fin D.dim × Fin D.dim) K) :=
        MvPolynomial.eval
          (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
            ((h q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) f
      let g' : Fin 2 → D.points K := ![(b : D.points K) * g 0 * p₀, (b : D.points K) * g 1 * p₁]
      evalM g Q ≠ 0 → evalM g' Q ≠ 0 → evalM g' P * evalM g Q = evalM g P * evalM g' Q)
    (x y : Fin 2 → D.points K)
    (hxQ : MvPolynomial.eval
        (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((x q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) Q ≠ 0)
    (hne : MvPolynomial.eval
        (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((x q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) P *
        MvPolynomial.eval
          (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
            ((y q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) Q ≠
      MvPolynomial.eval
        (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
          ((y q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) P *
        MvPolynomial.eval
          (fun q : Fin 2 × Fin D.dim × Fin D.dim ↦
            ((x q.1 : GL (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) q.2.1 q.2.2) Q) :
    ¬ t.IsLieSphericalDoubleFlag ht K J := by
  rw [← D.hasOpenBorelDoubleFlagOrbit_iff_isLieSphericalDoubleFlag K J]
  exact D.not_hasOpenBorelDoubleFlagOrbit_of_rationalInvariant K J P Q hinv x y hxQ hne

end LieDifferential

end TauCeti.DynkinType.ChevalleyDatum
