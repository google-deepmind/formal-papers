module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Geometrically.Connected

import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Dominance, Birationality, and Geometric Properties of Open Subschemes

This module establishes birational and geometric inheritance along open immersions $j : U \to X$
of schemes: nonempty open immersions into irreducible schemes are dominant, irreducible, and
birational (preserving relative rationality); `GeometricallyReduced` is stable under arbitrary open
immersions and Zariski-local on the source; `GeometricallyIrreducible`, `GeometricallyIntegral`,
and `GeometricallyConnected` (from geometrically irreducible targets) pass to open subschemes with
surjective base projection (hence to nonempty open subschemes over subsingleton or field bases,
whereas surjectivity onto the base cannot be dropped in general); and open subschemes of
finite-type schemes over Noetherian bases are Noetherian with quasi-compact structure morphisms.

## Main declarations

- `AlgebraicGeometry.IsOpenImmersion.isDominant`,
  `AlgebraicGeometry.IsOpenImmersion.irreducibleSpace`,
  `AlgebraicGeometry.IsOpenImmersion.birational_of_irreducibleSpace`,
  `AlgebraicGeometry.IsOpenImmersion.birationalOver_of_irreducibleSpace`,
  `AlgebraicGeometry.IsOpenImmersion.isRationalOver_of_irreducibleSpace`: dominance,
  irreducibility, birationality, and preservation of relative rationality.
- `AlgebraicGeometry.GeometricallyReduced.comp_of_isOpenImmersion`,
  `AlgebraicGeometry.instGeometricallyReducedCompOfIsOpenImmersion`,
  `AlgebraicGeometry.geometricallyReduced_iff_of_openCover`: open-immersion stability and
  open-cover locality of `GeometricallyReduced`.
- `AlgebraicGeometry.GeometricallyIntegral.comp_of_isOpenImmersion_of_surjective`,
  `AlgebraicGeometry.instGeometricallyIntegralCompOfIsOpenImmersionOfSurjective`,
  `AlgebraicGeometry.GeometricallyIrreducible.comp_of_isOpenImmersion_of_subsingleton`,
  `AlgebraicGeometry.GeometricallyIntegral.comp_of_isOpenImmersion_of_subsingleton`,
  `AlgebraicGeometry.geometricallyIrreducible_of_isOpenImmersion`,
  `AlgebraicGeometry.geometricallyIntegral_of_isOpenImmersion`: inheritance of geometric
  irreducibility and geometric integrality.
- `AlgebraicGeometry.GeometricallyConnected.comp_of_isOpenImmersion_of_surjective`,
  `AlgebraicGeometry.GeometricallyConnected.comp_of_isOpenImmersion_of_subsingleton`,
  `AlgebraicGeometry.geometricallyConnected_of_isOpenImmersion`,
  `AlgebraicGeometry.exists_openImmersion_not_geometricallyConnected`: inheritance of geometric
  connectedness from geometrically irreducible targets and necessity of base surjectivity.
- `AlgebraicGeometry.IsOpenImmersion.isNoetherian`,
  `AlgebraicGeometry.isNoetherian_of_isOpenImmersion_of_finiteType`: Noetherianity and
  quasi-compactness of open subschemes over Noetherian bases.
- `AlgebraicGeometry.nontrivial_Spec_polynomial_field`,
  `AlgebraicGeometry.nontrivial_affineSpace_fin_one`, `AlgebraicGeometry.nontrivial_basicOpen_X`,
  `AlgebraicGeometry.exists_nontrivial_openImmersion_affineSpace_fin_one`,
  `AlgebraicGeometry.nonempty_Spec_quotient_X_sq`,
  `AlgebraicGeometry.not_geometricallyReduced_Spec_quotient_X_sq`: nontrivial positive and negative
  geometric witnesses over any field $K$.
-/

public section

open CategoryTheory Limits TopologicalSpace
open scoped Polynomial

namespace AlgebraicGeometry

universe u

/-! ### Dominance, irreducibility, and birationality of nonempty open immersions -/

/-- Every open immersion from a nonempty scheme `U` into an irreducible scheme `X` is dominant. -/
instance (priority := low) IsOpenImmersion.isDominant {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [Nonempty U] [IrreducibleSpace X] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩

/-- A nonempty open subscheme `j : U ⟶ X` of an irreducible scheme `X` is irreducible. -/
theorem IsOpenImmersion.irreducibleSpace {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [Nonempty U] [IrreducibleSpace X] : IrreducibleSpace U :=
  j.isOpenEmbedding.irreducibleSpace

/-- Every nonempty open subscheme `j : U ⟶ X` of an irreducible scheme `X` is birational to `X`. -/
theorem IsOpenImmersion.birational_of_irreducibleSpace {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [Nonempty U] [IrreducibleSpace X] : U.Birational X :=
  j.birational

/-- Every nonempty open immersion `j : U ⟶ X` into an irreducible `S`-scheme `X` with `j ≫ sX = sU`
exhibits `U` and `X` as birational over `S`. -/
theorem IsOpenImmersion.birationalOver_of_irreducibleSpace {U X S : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] [Nonempty U] [IrreducibleSpace X] (sX : X ⟶ S) (sU : U ⟶ S)
    (hj : j ≫ sX = sU) : Scheme.BirationalOver sU sX :=
  j.birationalOver sX sU hj

/-- Every nonempty open subscheme `j : U ⟶ X` of an irreducible `S`-rational scheme `X` is rational
over `S` via `j ≫ sX`. -/
theorem IsOpenImmersion.isRationalOver_of_irreducibleSpace {U X S : Scheme.{u}} (j : U ⟶ X)
    (sX : X ⟶ S) [IsOpenImmersion j] [Nonempty U] [IrreducibleSpace X]
    [Scheme.IsRationalOver sX] : Scheme.IsRationalOver (j ≫ sX) :=
  (IsOpenImmersion.birationalOver_of_irreducibleSpace j sX (j ≫ sX) rfl).isRationalOver (j ≫ sX) sX

/-! ### Stability of geometric properties and Noetherianity under open immersions -/

/-- Precomposing a geometrically reduced morphism `f : X ⟶ S` with an open immersion `j : U ⟶ X`
yields a geometrically reduced morphism `j ≫ f`. -/
theorem GeometricallyReduced.comp_of_isOpenImmersion {U X S : Scheme.{u}} (j : U ⟶ X) (f : X ⟶ S)
    [IsOpenImmersion j] [GeometricallyReduced f] : GeometricallyReduced (j ≫ f) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  have : IsReduced (pullback f y) :=
    pullback_of_geometrically GeometricallyReduced.geometrically_isReduced K y
  have : IsReduced (pullback j (pullback.fst f y)) :=
    isReduced_of_isOpenImmersion (pullback.snd j (pullback.fst f y))
  exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso f y j).inv

/-- Low-priority instance propagating `GeometricallyReduced` along open immersions. -/
instance (priority := low) instGeometricallyReducedCompOfIsOpenImmersion {U X S : Scheme.{u}}
    {j : U ⟶ X} {f : X ⟶ S} [IsOpenImmersion j] [GeometricallyReduced f] :
    GeometricallyReduced (j ≫ f) :=
  GeometricallyReduced.comp_of_isOpenImmersion j f

/-- A morphism `f : X ⟶ S` is geometrically reduced iff all restrictions `𝒰.f i ≫ f` along an open
cover `𝒰` of `X` are geometrically reduced. -/
theorem geometricallyReduced_iff_of_openCover {X S : Scheme.{u}} (𝒰 : X.OpenCover) (f : X ⟶ S) :
    GeometricallyReduced f ↔ ∀ i, GeometricallyReduced (𝒰.f i ≫ f) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩
  let 𝒱 := Scheme.Pullback.openCoverOfLeft 𝒰 f y
  have (i : 𝒱.I₀) : IsReduced (𝒱.X i) :=
    pullback_of_geometrically (h i).geometrically_isReduced K y
  exact IsReduced.of_openCover _ 𝒱

/-- If `f : X ⟶ S` is geometrically integral and `j : U ⟶ X` is an open immersion with `j ≫ f`
surjective, then `j ≫ f` is geometrically integral. -/
theorem GeometricallyIntegral.comp_of_isOpenImmersion_of_surjective {U X S : Scheme.{u}}
    (j : U ⟶ X) (f : X ⟶ S) [IsOpenImmersion j] [GeometricallyIntegral f] [Surjective (j ≫ f)] :
    GeometricallyIntegral (j ≫ f) :=
  GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible (j ≫ f)

/-- Low-priority instance propagating `GeometricallyIntegral` along open immersions with surjective
composite to the base. -/
instance (priority := low) instGeometricallyIntegralCompOfIsOpenImmersionOfSurjective
    {U X S : Scheme.{u}} {j : U ⟶ X} {f : X ⟶ S} [IsOpenImmersion j] [GeometricallyIntegral f]
    [Surjective (j ≫ f)] : GeometricallyIntegral (j ≫ f) :=
  GeometricallyIntegral.comp_of_isOpenImmersion_of_surjective j f

/-- Over a subsingleton base `S`, a nonempty open subscheme `j : U ⟶ X` of a geometrically
irreducible `S`-scheme `X` is geometrically irreducible over `S`. -/
theorem GeometricallyIrreducible.comp_of_isOpenImmersion_of_subsingleton {U X S : Scheme.{u}}
    [Subsingleton S] (j : U ⟶ X) (f : X ⟶ S) [IsOpenImmersion j] [Nonempty U]
    [GeometricallyIrreducible f] : GeometricallyIrreducible (j ≫ f) :=
  inferInstance

/-- Over a subsingleton base `S`, a nonempty open subscheme `j : U ⟶ X` of a geometrically integral
`S`-scheme `X` is geometrically integral over `S`. -/
theorem GeometricallyIntegral.comp_of_isOpenImmersion_of_subsingleton {U X S : Scheme.{u}}
    [Subsingleton S] (j : U ⟶ X) (f : X ⟶ S) [IsOpenImmersion j] [Nonempty U]
    [GeometricallyIntegral f] : GeometricallyIntegral (j ≫ f) :=
  inferInstance

/-- Over a field `K`, any nonempty open subscheme `j : U ⟶ X` of a scheme `X` geometrically
irreducible over `Spec K` is geometrically irreducible over `Spec K`. -/
theorem geometricallyIrreducible_of_isOpenImmersion {K : Type u} [Field K] {U X : Scheme.{u}}
    (j : U ⟶ X) (f : X ⟶ Spec (.of K)) [IsOpenImmersion j] [Nonempty U]
    [GeometricallyIrreducible f] : GeometricallyIrreducible (j ≫ f) :=
  GeometricallyIrreducible.comp_of_isOpenImmersion_of_subsingleton j f

/-- Over a field `K`, any nonempty open subscheme `j : U ⟶ X` of a scheme `X` geometrically
integral over `Spec K` is geometrically integral over `Spec K`. -/
theorem geometricallyIntegral_of_isOpenImmersion {K : Type u} [Field K] {U X : Scheme.{u}}
    (j : U ⟶ X) (f : X ⟶ Spec (.of K)) [IsOpenImmersion j] [Nonempty U]
    [GeometricallyIntegral f] : GeometricallyIntegral (j ≫ f) :=
  GeometricallyIntegral.comp_of_isOpenImmersion_of_subsingleton j f

/-- If `f : X ⟶ S` is geometrically irreducible and `j : U ⟶ X` is an open immersion with `j ≫ f`
surjective, then `j ≫ f` is geometrically connected. -/
theorem GeometricallyConnected.comp_of_isOpenImmersion_of_surjective {U X S : Scheme.{u}}
    (j : U ⟶ X) (f : X ⟶ S) [IsOpenImmersion j] [GeometricallyIrreducible f]
    [Surjective (j ≫ f)] : GeometricallyConnected (j ≫ f) :=
  TauCeti.AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected (j ≫ f)

/-- Over a subsingleton base `S`, a nonempty open subscheme `j : U ⟶ X` of a geometrically
irreducible `S`-scheme `X` is geometrically connected over `S`. -/
theorem GeometricallyConnected.comp_of_isOpenImmersion_of_subsingleton {U X S : Scheme.{u}}
    [Subsingleton S] (j : U ⟶ X) (f : X ⟶ S) [IsOpenImmersion j] [Nonempty U]
    [GeometricallyIrreducible f] : GeometricallyConnected (j ≫ f) :=
  GeometricallyConnected.comp_of_isOpenImmersion_of_surjective j f

/-- Over a field `K`, any nonempty open subscheme `j : U ⟶ X` of a scheme `X` geometrically
irreducible over `Spec K` is geometrically connected over `Spec K`. -/
theorem geometricallyConnected_of_isOpenImmersion {K : Type u} [Field K] {U X : Scheme.{u}}
    (j : U ⟶ X) (f : X ⟶ Spec (.of K)) [IsOpenImmersion j] [Nonempty U]
    [GeometricallyIrreducible f] : GeometricallyConnected (j ≫ f) :=
  GeometricallyConnected.comp_of_isOpenImmersion_of_subsingleton j f

/-- Every open subscheme `j : U ⟶ X` of a Noetherian scheme `X` is Noetherian. -/
theorem IsOpenImmersion.isNoetherian {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    [IsNoetherian X] : IsNoetherian U where
  toIsLocallyNoetherian := isLocallyNoetherian_of_isOpenImmersion j
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace j

/-- An open subscheme `j : U ⟶ X` of a scheme `f : X ⟶ S` of finite type over a Noetherian base `S`
is Noetherian, and `j ≫ f` is quasi-compact. -/
theorem isNoetherian_of_isOpenImmersion_of_finiteType {U X S : Scheme.{u}} (j : U ⟶ X)
    (f : X ⟶ S) [IsOpenImmersion j] [LocallyOfFiniteType f] [QuasiCompact f] [IsNoetherian S] :
    IsNoetherian U ∧ QuasiCompact (j ≫ f) :=
  have : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType f
  have : IsNoetherian U := IsOpenImmersion.isNoetherian j
  ⟨this, inferInstance⟩

/-! ### Concrete nontrivial positive and negative witnesses -/

/-- Over any field `K`, `Spec K[X]` is nontrivial, witnessed by the primes `(0)` and `(X)`. -/
theorem nontrivial_Spec_polynomial_field (K : Type u) [Field K] : Nontrivial (Spec (.of K[X])) := by
  let p₀ : Spec (.of K[X]) := (⊥ : PrimeSpectrum K[X])
  let p₁ : Spec (.of K[X]) := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := K))).mpr Polynomial.prime_X⟩
  refine ⟨⟨p₀, p₁, fun h ↦ Polynomial.X_ne_zero (R := K) ?_⟩⟩
  have hId : (⊥ : Ideal K[X]) = Ideal.span {Polynomial.X} := congrArg PrimeSpectrum.asIdeal h
  exact Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self Polynomial.X)

private noncomputable def specPolynomialIsoAffineSpace (K : Type u) [Field K] :
    Spec (.of K[X]) ≅ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) :=
  Scheme.Spec.mapIso
      (MvPolynomial.uniqueAlgEquiv K (ULift.{u} (Fin 1))).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of K)).symm

/-- Over any field `K`, the affine line `𝔸(ULift.{u} (Fin 1); Spec (.of K))` is nontrivial. -/
theorem nontrivial_affineSpace_fin_one (K : Type u) [Field K] :
    Nontrivial 𝔸(ULift.{u} (Fin 1); Spec (.of K)) := by
  have : Nontrivial (Spec (.of K[X])) := nontrivial_Spec_polynomial_field K
  exact (specPolynomialIsoAffineSpace K).hom.homeomorph.injective.nontrivial

/-- Over any field `K`, `D(X) ⊆ Spec K[X]` is nontrivial via the primes `(0)` and `(X - 1)`. -/
theorem nontrivial_basicOpen_X (K : Type u) [Field K] :
    Nontrivial (PrimeSpectrum.basicOpen (Polynomial.X : K[X]) : (Spec (.of K[X])).Opens) := by
  let p₀ : PrimeSpectrum K[X] := ⊥
  have hp₀ : p₀ ∈ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) :=
    fun h ↦ Polynomial.X_ne_zero (R := K) (Ideal.mem_bot.mp h)
  have hne1 : (Polynomial.X - 1 : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  let p₁ : PrimeSpectrum K[X] := ⟨Ideal.span {Polynomial.X - 1},
    (Ideal.span_singleton_prime hne1).mpr (Polynomial.irreducible_X_sub_C (1 : K)).prime⟩
  have hp₁ : p₁ ∈ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := fun hX ↦ by
    rcases Ideal.mem_span_singleton.mp hX with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (1 : K)) hq
    simp at hev
  refine ⟨⟨⟨p₀, hp₀⟩, ⟨p₁, hp₁⟩, fun h ↦ hne1 ?_⟩⟩
  have hId : (⊥ : Ideal K[X]) = Ideal.span {Polynomial.X - 1} := congrArg (fun x ↦ x.val.asIdeal) h
  exact Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self _)

/-- Over any field `K`, the punctured affine line embeds into `𝔸(ULift.{u} (Fin 1); Spec (.of K))`
via a proper (`¬ Surjective`), dominant open immersion from a `Nontrivial` scheme whose structure
morphism to `Spec K` is `GeometricallyIntegral`, `GeometricallyReduced`, and `IsRationalOver`. -/
theorem exists_nontrivial_openImmersion_affineSpace_fin_one (K : Type u) [Field K] :
    ∃ (U : Scheme.{u}) (j : U ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of K))),
      Nontrivial U ∧ IsOpenImmersion j ∧ ¬ Surjective j ∧ IsDominant j ∧
      GeometricallyIntegral (j ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) ∧
      GeometricallyReduced (j ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) ∧
      Scheme.IsRationalOver (j ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) ↘ Spec (.of K)) := by
  let U₀ : (Spec (.of K[X])).Opens := PrimeSpectrum.basicOpen (Polynomial.X : K[X])
  have hNontriv : Nontrivial U₀.toScheme := nontrivial_basicOpen_X K
  let j : U₀.toScheme ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of K)) :=
    U₀.ι ≫ (specPolynomialIsoAffineSpace K).hom
  refine ⟨U₀.toScheme, j, hNontriv, inferInstance, ?_, inferInstance,
    geometricallyIntegral_of_isOpenImmersion j _, inferInstance,
    IsOpenImmersion.isRationalOver_of_irreducibleSpace j _⟩
  intro hSurj
  have hU₀ : Surjective U₀.ι := by
    have : Surjective (j ≫ (specPolynomialIsoAffineSpace K).inv) := inferInstance
    simpa [j] using this
  let pX : Spec (.of K[X]) := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := K))).mpr Polynomial.prime_X⟩
  obtain ⟨u, hu⟩ := hU₀.surj pX
  have hu' : pX ∈ U₀ := hu ▸ u.property
  exact hu' (Ideal.mem_span_singleton_self Polynomial.X)

/-- Over any field `K`, the thickened point `Spec (K[X] ⧸ (X^2))` is nonempty. -/
theorem nonempty_Spec_quotient_X_sq (K : Type u) [Field K] :
    Nonempty (Spec (.of (K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}))) := by
  have : Nontrivial (K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    rcases Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : K[X]) ∈ _) with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (0 : K)) hq
    simp at hev
  exact inferInstanceAs (Nonempty (PrimeSpectrum (K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2})))

/-- Over any field `K`, `Spec (K[X] ⧸ (X^2)) ⟶ Spec K` is not geometrically reduced. -/
theorem not_geometricallyReduced_Spec_quotient_X_sq (K : Type u) [Field K] :
    ¬ GeometricallyReduced
        (Spec.algebraMap K (K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2})) := by
  intro h
  have hRedScheme : IsReduced (Spec (.of (K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}))) :=
    self_of_isIntegral_of_geometrically h.geometrically_isReduced
  have : _root_.IsReduced (K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}) :=
    (affine_isReduced_iff (.of (K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2}))).mp hRedScheme
  let ε : K[X] ⧸ Ideal.span {(Polynomial.X : K[X]) ^ 2} :=
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : K[X]) ^ 2}) Polynomial.X
  have hε2 : ε ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hdvd : ((Polynomial.X : K[X]) ^ 2) ∣ Polynomial.X :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (IsNilpotent.eq_zero ⟨2, hε2⟩))
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
  simp at hdeg

/-- Over any field `K`, there exists a nontrivial scheme `S` and a nonempty open immersion
`j : U ⟶ S` with `GeometricallyConnected (𝟙 S)` and `GeometricallyReduced (j ≫ 𝟙 S)` such that
`¬ GeometricallyConnected (j ≫ 𝟙 S)`. -/
theorem exists_openImmersion_not_geometricallyConnected (K : Type u) [Field K] :
    ∃ (U S : Scheme.{u}) (j : U ⟶ S),
      Nontrivial S ∧ Nonempty U ∧ IsOpenImmersion j ∧ GeometricallyConnected (𝟙 S) ∧
      GeometricallyReduced (j ≫ 𝟙 S) ∧ ¬ GeometricallyConnected (j ≫ 𝟙 S) := by
  let S : Scheme.{u} := Spec (.of (K × K))
  let p₁ : S := PrimeSpectrum.comap (RingHom.fst K K) (⊥ : PrimeSpectrum K)
  let p₂ : S := PrimeSpectrum.comap (RingHom.snd K K) (⊥ : PrimeSpectrum K)
  let U₀ : S.Opens := PrimeSpectrum.basicOpen ((1, 0) : K × K)
  have hp₁ : p₁ ∈ U₀ := fun h ↦ one_ne_zero (Ideal.mem_bot.mp h)
  have hp₂ : p₂ ∉ U₀ := fun h ↦ h (Ideal.mem_bot.mpr rfl)
  have : GeometricallyIntegral (𝟙 S) := TauCeti.AlgebraicGeometry.geometricallyIntegral_of_isIso _
  have hConn : GeometricallyConnected (𝟙 S) :=
    TauCeti.AlgebraicGeometry.GeometricallyIrreducible.geometricallyConnected (𝟙 S)
  refine ⟨U₀.toScheme, S, U₀.ι, ⟨⟨p₁, p₂, fun h ↦ hp₂ (h ▸ hp₁)⟩⟩, ⟨⟨p₁, hp₁⟩⟩,
    inferInstance, hConn, inferInstance, fun hGC ↦ ?_⟩
  have hSurj : Surjective (U₀.ι ≫ 𝟙 S) := inferInstance
  rw [Category.comp_id] at hSurj
  obtain ⟨u, hu⟩ := hSurj.surj p₂
  exact hp₂ (hu ▸ u.property)

end AlgebraicGeometry
