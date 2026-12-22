module

public import Mathlib.Geometry.Manifold.Sheaf.LocallyRingedSpace
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.Geometry.Manifold.Complex.Analytic

import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.Topology.Sheaves.Functors

/-!
# Complex Manifolds as Locally Ringed Spaces and Sheaf Cohomology Comparison

This module equips boundaryless complex manifolds with their canonical structure of locally ringed
spaces over $\mathrm{Spec}\,\mathbb{C}$, establishes full faithfulness of the resulting embedding
from complex manifolds with holomorphic maps into $\mathbb{C}$-locally ringed spaces, proves the
universal property of complex affine space $\mathbb{C}^n$ relative to
$\mathrm{Spec}\,\mathbb{C}[T_1, \dots, T_n]$ together with the factorization criterion along ideal
quotients via analytic zero loci, and constructs module pullback and the sheaf cohomology comparison
homomorphism along any morphism from a locally ringed space to a scheme.

## Main declarations

* `AlgebraicGeometry.holomorphicLocallyRingedSpace`: a charted space over a complex normed space `E`
  viewed as a locally ringed space via smooth (hence holomorphic) `ℂ`-valued functions.
* `AlgebraicGeometry.holomorphicToSpecComplex`: the canonical structure morphism
  `holomorphicLocallyRingedSpace E M ⟶ (Spec (.of ℂ)).toLocallyRingedSpace`.
* `AlgebraicGeometry.complexAffineSpaceComparison`: the comparison morphism from `ℂⁿ` as a complex
  locally ringed space to `(Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace`.
* `AlgebraicGeometry.holomorphicLocallyRingedSpaceHomEquiv`: the equivalence between morphisms of
  complex locally ringed spaces over `Spec ℂ` and holomorphic maps `M → N`.
* `AlgebraicGeometry.complexAffineSpaceUniversalEquiv`: the universal property of `ℂⁿ` among
  charted spaces over `ℂ` mapping to `Spec ℂ[X₁, …, Xₙ]` over `Spec ℂ`.
* `AlgebraicGeometry.analyticZeroLocus`: the analytic zero locus in `ℂⁿ` of an ideal of
  `MvPolynomial (Fin n) ℂ`, characterizing factorization through `Spec (R ⧸ I)`.
* `AlgebraicGeometry.modulePullback`: pullback of `𝒪_X`-modules on a scheme `X` along a morphism
  `ι : Z ⟶ X.toLocallyRingedSpace` in `LocallyRingedSpace`.
* `AlgebraicGeometry.LocallyRingedSpace.Hom.cohomologyComparison`: the additive comparison map from
  Zariski sheaf cohomology `H^q(X, M)` to sheaf cohomology `H^q(Z, ι^* M)` on `Z`, compatible with
  module morphisms, global sections in degree `0`, and connecting homomorphisms.
* `AlgebraicGeometry.analyticZeroLocus_nontrivial_witness`,
  `AlgebraicGeometry.holomorphicLocallyRingedSpaceHomEquiv_nontrivial_witness`,
  `AlgebraicGeometry.cohomologyComparison_nontrivial_witness`: non-vacuity and non-tautology
  witnesses for analytic zero loci, full faithfulness, and cohomology comparison.

## References

* Philip Engel, Salim Tayou, *On the non-abelian Hodge locus I*, arXiv:2305.00943 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace AlgebraicGeometry

section InternalHelpers

private noncomputable def specLRSHomEquiv (X : LocallyRingedSpace.{0}) (R : CommRingCat.{0}) :
    (R ⟶ X.presheaf.obj (op ⊤)) ≃ (X ⟶ (Spec R).toLocallyRingedSpace) where
  toFun φ := ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R) (op φ)
  invFun ψ := ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).symm ψ).unop
  left_inv φ := congrArg Quiver.Hom.unop
    ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).left_inv (op φ))
  right_inv ψ := (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).right_inv ψ

private lemma specLRSHomEquiv_naturality_left_symm {X' X : LocallyRingedSpace.{0}}
    {R : CommRingCat.{0}} (α : X' ⟶ X) (ψ : X ⟶ (Spec R).toLocallyRingedSpace) :
    (specLRSHomEquiv X' R).symm (α ≫ ψ) =
      (specLRSHomEquiv X R).symm ψ ≫ LocallyRingedSpace.Γ.map α.op :=
  congrArg Quiver.Hom.unop (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left_symm α
    (ψ : X ⟶ Spec.toLocallyRingedSpace.obj (op R)))

private lemma specLRSHomEquiv_naturality_right_symm {X : LocallyRingedSpace.{0}}
    {R' R : CommRingCat.{0}} (ψ : X ⟶ (Spec R).toLocallyRingedSpace) (f : R' ⟶ R) :
    (specLRSHomEquiv X R').symm (ψ ≫ (Spec.map f).toLRSHom) =
      f ≫ (specLRSHomEquiv X R).symm ψ :=
  congrArg Quiver.Hom.unop (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_right_symm
    (ψ : X ⟶ Spec.toLocallyRingedSpace.obj (op R)) f.op)

private lemma specLRSHomEquiv_comp_spec_map {X : LocallyRingedSpace.{0}}
    {R' R : CommRingCat.{0}} (φ : R ⟶ X.presheaf.obj (op ⊤)) (f : R' ⟶ R) :
    specLRSHomEquiv X R φ ≫ (Spec.map f).toLRSHom = specLRSHomEquiv X R' (f ≫ φ) := by
  apply (specLRSHomEquiv X R').symm.injective
  rw [specLRSHomEquiv_naturality_right_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private def commRingCatQuotientLift {R : Type} [CommRing R] (I : Ideal R)
    {S : CommRingCat.{0}} (θ : CommRingCat.of R ⟶ S) (hI : ∀ r ∈ I, θ r = 0) :
    CommRingCat.of (R ⧸ I) ⟶ S :=
  CommRingCat.ofHom (Ideal.Quotient.lift I θ.hom hI)

private lemma mk_comp_commRingCatQuotientLift {R : Type} [CommRing R] (I : Ideal R)
    {S : CommRingCat.{0}} (θ : CommRingCat.of R ⟶ S) (hI : ∀ r ∈ I, θ r = 0) :
    CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ commRingCatQuotientLift I θ hI = θ := by
  apply CommRingCat.hom_ext; ext r; exact Ideal.Quotient.lift_mk I θ.hom hI

end InternalHelpers

/-! ### 1. Complex manifolds as `ℂ`-locally ringed spaces and affine space comparison -/

/-- A space `M` charted on a complex normed space `E`, equipped with its sheaf of `ℂ`-smooth
functions `ChartedSpace.locallyRingedSpace 𝓘(ℂ, E) M`. When `E` is finite-dimensional and `M` is a
`C^1` complex manifold, sections on open sets are precisely the holomorphic functions to `ℂ`. -/
@[expose, implicit_reducible]
noncomputable def holomorphicLocallyRingedSpace (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] : LocallyRingedSpace.{0} :=
  ChartedSpace.locallyRingedSpace 𝓘(ℂ, E) M

section Basic

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Definitional unfolding of `holomorphicLocallyRingedSpace E M` as
`ChartedSpace.locallyRingedSpace 𝓘(ℂ, E) M`. -/
theorem holomorphicLocallyRingedSpace_def :
    holomorphicLocallyRingedSpace E M = ChartedSpace.locallyRingedSpace 𝓘(ℂ, E) M := (rfl)

/-- The underlying charted space structure on the carrier of `holomorphicLocallyRingedSpace E M`. -/
instance instChartedSpaceHolomorphicCarrier :
    ChartedSpace E (holomorphicLocallyRingedSpace E M).toPresheafedSpace := ‹ChartedSpace E M›

/-- The `C^n` complex manifold structure inherited by the carrier of
`holomorphicLocallyRingedSpace E M`. -/
instance instIsManifoldHolomorphicCarrier {n : ℕ∞ω} [IsManifold 𝓘(ℂ, E) n M] :
    IsManifold 𝓘(ℂ, E) n (holomorphicLocallyRingedSpace E M).toPresheafedSpace :=
  ‹IsManifold 𝓘(ℂ, E) n M›

/-- Coercion of sections of `holomorphicLocallyRingedSpace E M` over an open subset to `ℂ`-valued
functions. -/
instance instCoeFunHolomorphicSection (U : (Opens M)ᵒᵖ) :
    CoeFun ((holomorphicLocallyRingedSpace E M).presheaf.obj U) (fun _ ↦ ↑(unop U) → ℂ) where
  coe s := s.val

/-- Coercion of pushed-forward sections of `holomorphicLocallyRingedSpace E M` to `ℂ`-valued
functions on the preimage open set. -/
instance instCoeFunPushforwardHolomorphicSection {Z : TopCat.{0}}
    (g : (holomorphicLocallyRingedSpace E M).carrier ⟶ Z) (V : (Opens Z)ᵒᵖ) :
    CoeFun (((TopCat.Presheaf.pushforward CommRingCat g).obj
      (holomorphicLocallyRingedSpace E M).presheaf).obj V)
      (fun _ ↦ ↑((Opens.map g).obj (unop V)) → ℂ) where
  coe s := s.val

/-- At every point `x : M`, the maximal ideal of the stalk of `holomorphicLocallyRingedSpace E M`
is the kernel of the point-evaluation ring homomorphism to `ℂ`. -/
@[simp]
theorem maximalIdeal_holomorphicLocallyRingedSpace_eq_ker_eval (x : M) :
    IsLocalRing.maximalIdeal ((holomorphicLocallyRingedSpace E M).presheaf.stalk x) =
      RingHom.ker (smoothSheafCommRing.eval 𝓘(ℂ, E) 𝓘(ℂ) M ℂ x) := by
  ext f
  rw [IsLocalRing.mem_maximalIdeal, ← SetLike.mem_coe, ← smoothSheafCommRing.nonunits_stalk]
  rfl

/-- Every section of `holomorphicLocallyRingedSpace E M` on an open set `U` of a boundaryless
complex manifold is holomorphic (`MDifferentiable`). -/
theorem mdifferentiable_section_holomorphicLocallyRingedSpace
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M] (U : Opens M)
    (s : (holomorphicLocallyRingedSpace E M).presheaf.obj (op U)) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) s :=
  (TauCeti.contMDiff_iff_mdifferentiable (by simp)).mp s.property

/-- On an open set `U` of a boundaryless complex manifold `M`, a function `f : U → ℂ` arises as a
section of `holomorphicLocallyRingedSpace E M` if and only if `f` is holomorphic. -/
@[simp]
theorem exists_section_holomorphicLocallyRingedSpace_iff_mdifferentiable
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M] (U : Opens M) (f : U → ℂ) :
    (∃ s : (holomorphicLocallyRingedSpace E M).presheaf.obj (op U), ⇑s = f) ↔
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f :=
  ⟨fun ⟨s, hs⟩ ↦ hs ▸ mdifferentiable_section_holomorphicLocallyRingedSpace U s,
    fun hf ↦ ⟨⟨f, hf.contMDiff⟩, rfl⟩⟩

/-- Explicit equivalence between sections of `holomorphicLocallyRingedSpace E M` over `U` and
holomorphic functions `U → ℂ`. -/
noncomputable def holomorphicSectionEquiv [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M]
    (U : Opens M) :
    (holomorphicLocallyRingedSpace E M).presheaf.obj (op U) ≃
      { f : U → ℂ // MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f } where
  toFun s := ⟨s, mdifferentiable_section_holomorphicLocallyRingedSpace U s⟩
  invFun f := ⟨f.val, f.property.contMDiff⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- `holomorphicSectionEquiv U` preserves the underlying `ℂ`-valued function of a section. -/
@[simp]
theorem holomorphicSectionEquiv_apply_coe [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M]
    (U : Opens M) (s : (holomorphicLocallyRingedSpace E M).presheaf.obj (op U)) :
    (holomorphicSectionEquiv U s).val = ⇑s := (rfl)

/-- Evaluating the section `(holomorphicSectionEquiv U).symm f` at `x : U` recovers `f.1 x`. -/
@[simp]
theorem holomorphicSectionEquiv_symm_apply_coe [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M]
    (U : Opens M) (f : { f : U → ℂ // MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f }) (x : U) :
    ((holomorphicSectionEquiv U).symm f) x = f.val x := (rfl)

variable (E M) in
/-- The constant-section morphism of commutative rings `ℂ ⟶ Γ(holomorphicLocallyRingedSpace E M, ⊤)`
sending `c : ℂ` to the constant function with value `c`. -/
noncomputable def holomorphicConstSectionHom :
    CommRingCat.of ℂ ⟶ (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤) :=
  CommRingCat.ofHom
    { toFun := fun c ↦ ⟨fun _ ↦ c, contMDiff_const⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

/-- Evaluating `holomorphicConstSectionHom E M c` at any point `x : (⊤ : Opens M)` yields `c`. -/
@[simp]
theorem holomorphicConstSectionHom_apply (c : ℂ) (x : (⊤ : Opens M)) :
    (holomorphicConstSectionHom E M c) x = c := (rfl)

variable (E M) in
/-- The canonical structure morphism from `holomorphicLocallyRingedSpace E M` to `Spec ℂ` in
`LocallyRingedSpace`, adjoint to `holomorphicConstSectionHom E M` under the `Γ`–`Spec`
adjunction. -/
noncomputable def holomorphicToSpecComplex :
    holomorphicLocallyRingedSpace E M ⟶ (Spec (.of ℂ)).toLocallyRingedSpace :=
  ΓSpec.locallyRingedSpaceAdjunction.homEquiv (holomorphicLocallyRingedSpace E M)
    (op (.of ℂ)) (op (holomorphicConstSectionHom E M))

/-- Definitional unfolding of `holomorphicToSpecComplex E M` via the `Γ`–`Spec` adjunction. -/
theorem holomorphicToSpecComplex_def :
    holomorphicToSpecComplex E M =
      ΓSpec.locallyRingedSpaceAdjunction.homEquiv (holomorphicLocallyRingedSpace E M)
        (op (.of ℂ)) (op (holomorphicConstSectionHom E M)) := (rfl)

@[simp]
private lemma specLRSHomEquiv_symm_holomorphicToSpecComplex :
    (specLRSHomEquiv (holomorphicLocallyRingedSpace E M) (.of ℂ)).symm
      (holomorphicToSpecComplex E M) = holomorphicConstSectionHom E M :=
  (specLRSHomEquiv (holomorphicLocallyRingedSpace E M) (.of ℂ)).symm_apply_apply
    (holomorphicConstSectionHom E M)

/-- On global sections, `holomorphicToSpecComplex E M` identifies `Γ(Spec ℂ, ⊤)` with `ℂ` via
`Scheme.ΓSpecIso` and embeds constants as constant global sections on `M`. -/
@[simp]
theorem holomorphicToSpecComplex_c_app_top :
    (holomorphicToSpecComplex E M).c.app (op ⊤) =
      (Scheme.ΓSpecIso (.of ℂ)).hom ≫ holomorphicConstSectionHom E M :=
  (Iso.inv_comp_eq (Scheme.ΓSpecIso (.of ℂ))).mp
    (specLRSHomEquiv_symm_holomorphicToSpecComplex (E := E) (M := M))

end Basic

section AffineSpaceComparison

private lemma contMDiff_mvPolynomial_eval (n : ℕ) (P : MvPolynomial (Fin n) ℂ) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
      (fun z : (⊤ : Opens (Fin n → ℂ)) ↦ MvPolynomial.eval z.val P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have heq : (fun z : (⊤ : Opens (Fin n → ℂ)) ↦ MvPolynomial.eval z.val (MvPolynomial.C a)) =
        fun _ ↦ a := funext fun _ ↦ MvPolynomial.eval_C a
    exact heq ▸ contMDiff_const
  | add p q hp hq =>
    have heq : (fun z : (⊤ : Opens (Fin n → ℂ)) ↦ MvPolynomial.eval z.val (p + q)) =
        (fun z ↦ MvPolynomial.eval z.val p) + (fun z ↦ MvPolynomial.eval z.val q) :=
      funext fun _ ↦ map_add _ _ _
    exact heq ▸ hp.add hq
  | mul_X p i hp =>
    have hproj : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞ (fun z : (⊤ : Opens (Fin n → ℂ)) ↦ z.val i) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).contDiff.contMDiff).comp
        contMDiff_subtypeVal
    have heq : (fun z : (⊤ : Opens (Fin n → ℂ)) ↦
          MvPolynomial.eval z.val (p * MvPolynomial.X i)) =
        (fun z ↦ MvPolynomial.eval z.val p) * (fun z ↦ z.val i) :=
      funext fun _ ↦ MvPolynomial.eval_mul.trans (by rw [MvPolynomial.eval_X]; rfl)
    exact heq ▸ hp.mul hproj

/-- Polynomial evaluation as a morphism in `CommRingCat` from `MvPolynomial (Fin n) ℂ` to the global
holomorphic sections on `ℂⁿ`. -/
noncomputable def mvPolynomialEvalSectionHom (n : ℕ) :
    CommRingCat.of (MvPolynomial (Fin n) ℂ) ⟶
      (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)).presheaf.obj (op ⊤) :=
  CommRingCat.ofHom
    { toFun := fun P ↦ ⟨fun z ↦ MvPolynomial.eval z.val P, contMDiff_mvPolynomial_eval n P⟩
      map_one' := Subtype.ext (funext fun _ ↦ map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _) }

/-- Evaluating `mvPolynomialEvalSectionHom n P` at `z : (⊤ : Opens (Fin n → ℂ))` gives
`MvPolynomial.eval z.1 P`. -/
@[simp]
theorem mvPolynomialEvalSectionHom_apply (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (z : (⊤ : Opens (Fin n → ℂ))) :
    (mvPolynomialEvalSectionHom n P) z = MvPolynomial.eval z.val P := (rfl)

/-- Precomposing `mvPolynomialEvalSectionHom n` with the constant-polynomial inclusion
`MvPolynomial.C` recovers `holomorphicConstSectionHom (Fin n → ℂ) (Fin n → ℂ)`. -/
@[simp, reassoc]
theorem mvPolynomialC_comp_mvPolynomialEvalSectionHom (n : ℕ) :
    CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)) ≫ mvPolynomialEvalSectionHom n =
      holomorphicConstSectionHom (Fin n → ℂ) (Fin n → ℂ) := by
  apply CommRingCat.hom_ext; ext c : 1; exact Subtype.ext (funext fun _ ↦ MvPolynomial.eval_C c)

/-- The canonical comparison morphism of locally ringed spaces from complex affine space `ℂⁿ` to
`(Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace`, adjoint to polynomial evaluation. -/
noncomputable def complexAffineSpaceComparison (n : ℕ) :
    holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) ⟶
      (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace :=
  ΓSpec.locallyRingedSpaceAdjunction.homEquiv
    (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ))
    (op (.of (MvPolynomial (Fin n) ℂ))) (op (mvPolynomialEvalSectionHom n))

/-- Definitional unfolding of `complexAffineSpaceComparison n` via the `Γ`–`Spec` adjunction. -/
theorem complexAffineSpaceComparison_def (n : ℕ) :
    complexAffineSpaceComparison n =
      ΓSpec.locallyRingedSpaceAdjunction.homEquiv
        (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ))
        (op (.of (MvPolynomial (Fin n) ℂ))) (op (mvPolynomialEvalSectionHom n)) := (rfl)

@[simp]
private lemma specLRSHomEquiv_symm_complexAffineSpaceComparison (n : ℕ) :
    (specLRSHomEquiv (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ))
      (.of (MvPolynomial (Fin n) ℂ))).symm (complexAffineSpaceComparison n) =
      mvPolynomialEvalSectionHom n :=
  (specLRSHomEquiv (holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ))
    (.of (MvPolynomial (Fin n) ℂ))).symm_apply_apply (mvPolynomialEvalSectionHom n)

/-- On global sections, `complexAffineSpaceComparison n` identifies `Γ(Spec ℂ[X₁, …, Xₙ], ⊤)` with
`MvPolynomial (Fin n) ℂ` via `Scheme.ΓSpecIso` and applies `mvPolynomialEvalSectionHom n`. -/
@[simp]
theorem complexAffineSpaceComparison_c_app_top (n : ℕ) :
    (complexAffineSpaceComparison n).c.app (op ⊤) =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).hom ≫ mvPolynomialEvalSectionHom n :=
  (Iso.inv_comp_eq (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ)))).mp
    (specLRSHomEquiv_symm_complexAffineSpaceComparison n)

/-- The affine space comparison morphism `complexAffineSpaceComparison n` is a morphism over
`Spec ℂ` with respect to the scalar inclusion `MvPolynomial.C`. -/
@[simp, reassoc]
theorem complexAffineSpaceComparison_comp_spec_C (n : ℕ) :
    complexAffineSpaceComparison n ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).toLRSHom =
      holomorphicToSpecComplex (Fin n → ℂ) (Fin n → ℂ) :=
  (specLRSHomEquiv_comp_spec_map (X := holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ))
    (mvPolynomialEvalSectionHom n)
    (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).trans
    (congrArg (specLRSHomEquiv _ (.of ℂ)) (mvPolynomialC_comp_mvPolynomialEvalSectionHom n))

/-- Explicitly computes the underlying point map of `complexAffineSpaceComparison n`: it sends
`z ∈ ℂⁿ` to the maximal ideal of polynomials vanishing at `z`. -/
@[simp]
theorem mem_asIdeal_complexAffineSpaceComparison_base (n : ℕ) (z : Fin n → ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    P ∈ ((complexAffineSpaceComparison n).base z).asIdeal ↔ MvPolynomial.eval z P = 0 := by
  let X := holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)
  let s : LocallyRingedSpace.Γ.obj (op X) := mvPolynomialEvalSectionHom n P
  have hmem : P ∈ ((complexAffineSpaceComparison n).base z).asIdeal ↔
      s ∈ (X.toΓSpecFun z).asIdeal := Iff.rfl
  rw [hmem, ← not_iff_not, X.notMem_prime_iff_unit_in_stalk s z]
  change IsUnit (X.presheaf.germ ⊤ z trivial (mvPolynomialEvalSectionHom n P)) ↔ _
  rw [smoothSheafCommRing.isUnit_stalk_iff, RingHom.mem_ker]
  have heval : smoothSheafCommRing.eval 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) (Fin n → ℂ) ℂ z
      (X.presheaf.germ ⊤ z trivial (mvPolynomialEvalSectionHom n P)) = MvPolynomial.eval z P :=
    smoothSheafCommRing.eval_germ (⊤ : Opens (Fin n → ℂ)) z trivial
      (mvPolynomialEvalSectionHom n P)
  rw [heval]

end AffineSpaceComparison

/-! ### 2. Full faithfulness of complex manifolds into `ℂ`-locally ringed spaces -/

section FullyFaithful

variable {E M F N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N]

/-- Any `ℂ`-smooth map of charted spaces induces a morphism of locally ringed spaces over
`Spec ℂ`. -/
@[simp, reassoc]
theorem locallyRingedSpaceMap_comp_holomorphicToSpecComplex (f : M → N)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    ChartedSpace.locallyRingedSpaceMap f hf ≫ holomorphicToSpecComplex F N =
      holomorphicToSpecComplex E M := by
  let φ : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N :=
    ChartedSpace.locallyRingedSpaceMap f hf
  change φ ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M
  apply (specLRSHomEquiv (holomorphicLocallyRingedSpace E M) (.of ℂ)).symm.injective
  rw [specLRSHomEquiv_naturality_left_symm, specLRSHomEquiv_symm_holomorphicToSpecComplex,
    specLRSHomEquiv_symm_holomorphicToSpecComplex]
  apply CommRingCat.hom_ext; ext c : 1; exact Subtype.ext rfl

/-- For any morphism `α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N`
over `Spec ℂ`, the sheaf map `α.c.app (op V)` acts on sections by precomposition with `α.base`. -/
theorem holomorphicLocallyRingedSpace_c_app_apply
    (α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N)
    (hα : α ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M)
    (V : Opens N) (f : (holomorphicLocallyRingedSpace F N).presheaf.obj (op V))
    (p : (Opens.map α.base).obj V) :
    (α.c.app (op V) f) p = f ⟨α.base p.val, p.property⟩ := by
  let c₀ : ℂ := f ⟨α.base p.val, p.property⟩
  let constV : (holomorphicLocallyRingedSpace F N).presheaf.obj (op V) :=
    (holomorphicLocallyRingedSpace F N).presheaf.map (homOfLE le_top).op
      (holomorphicConstSectionHom F N c₀)
  have htop : holomorphicConstSectionHom F N ≫ LocallyRingedSpace.Γ.map α.op =
      holomorphicConstSectionHom E M := by
    have h1 := congrArg (specLRSHomEquiv (holomorphicLocallyRingedSpace E M) (.of ℂ)).symm hα
    rw [specLRSHomEquiv_naturality_left_symm, specLRSHomEquiv_symm_holomorphicToSpecComplex,
      specLRSHomEquiv_symm_holomorphicToSpecComplex] at h1
    exact h1
  have hconst : (α.c.app (op V) constV) p = c₀ :=
    (congrArg (fun φ : (holomorphicLocallyRingedSpace F N).presheaf.obj (op ⊤) ⟶ _ ↦
        (φ (holomorphicConstSectionHom F N c₀) : ↑((Opens.map α.base).obj V) → ℂ) p)
        (α.c.naturality (homOfLE (le_top : V ≤ ⊤)).op)).trans
      (congrArg
        (fun φ : CommRingCat.of ℂ ⟶ (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤) ↦
          (φ c₀) ⟨p.val, trivial⟩) htop)
  let g : (holomorphicLocallyRingedSpace F N).presheaf.obj (op V) := f - constV
  have hpV : α.base p.val ∈ V := p.property
  have hg_nonunit : ¬ IsUnit ((holomorphicLocallyRingedSpace F N).presheaf.germ V
      (α.base p.val) hpV g) := by
    rw [smoothSheafCommRing.isUnit_stalk_iff, RingHom.mem_ker, not_not]
    exact (smoothSheafCommRing.eval_germ V (α.base p.val) hpV g).trans (sub_eq_zero.mpr rfl)
  have hαg_nonunit : ¬ IsUnit ((holomorphicLocallyRingedSpace E M).presheaf.germ
      ((Opens.map α.base).obj V) p.val p.property (α.c.app (op V) g)) := by
    rw [← LocallyRingedSpace.stalkMap_germ_apply α V p.val hpV g]
    exact fun hu ↦ hg_nonunit ((isUnit_map_iff (α.stalkMap p.val).hom _).mp hu)
  rw [smoothSheafCommRing.isUnit_stalk_iff, RingHom.mem_ker, not_not] at hαg_nonunit
  have hαg_zero : (α.c.app (op V) g) p = 0 :=
    (smoothSheafCommRing.eval_germ ((Opens.map α.base).obj V) p.val p.property
      (α.c.app (op V) g)).symm.trans hαg_nonunit
  rw [map_sub] at hαg_zero
  change (α.c.app (op V) f) p - (α.c.app (op V) constV) p = 0 at hαg_zero
  rw [hconst] at hαg_zero
  exact sub_eq_zero.mp hαg_zero

/-- If `N` is a boundaryless complex manifold and
`α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N` is a morphism over
`Spec ℂ`, then `α.base` is `C^∞` over `ℂ`. -/
theorem contMDiff_base_of_over_spec_complex [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) 1 N]
    (α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N)
    (hα : α ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ α.base := by
  have : IsManifold 𝓘(ℂ, F) ∞ N := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›
  intro (x : M)
  let y : N := α.base x
  let V : Opens N := ⟨(chartAt F y).source, (chartAt F y).open_source⟩
  let U : Opens M := (Opens.map α.base).obj V
  have hxU : x ∈ U := mem_chart_source F y
  have hchart : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (fun q : V ↦ chartAt F y q.val) := fun q ↦
    ((contMDiffOn_chart (I := 𝓘(ℂ, F)) (x := y)).contMDiffAt
      ((chartAt F y).open_source.mem_nhds q.property)).comp q contMDiff_subtypeVal.contMDiffAt
  let b := Module.finBasis ℂ F
  have hlin (ℓ : F →L[ℂ] ℂ) :
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun p : U ↦ ℓ (chartAt F y (α.base p.val))) := by
    let s : (holomorphicLocallyRingedSpace F N).presheaf.obj (op V) :=
      ⟨fun q ↦ ℓ (chartAt F y q.val), ℓ.contDiff.contMDiff.comp hchart⟩
    have hs : (fun p : U ↦ ℓ (chartAt F y (α.base p.val))) = ⇑(α.c.app (op V) s) :=
      funext fun p ↦ (holomorphicLocallyRingedSpace_c_app_apply α hα V s p).symm
    exact hs ▸ (α.c.app (op V) s).property
  have hg : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (fun p : U ↦ chartAt F y (α.base p.val)) := by
    have hsum : (fun p : U ↦ chartAt F y (α.base p.val)) =
        fun p : U ↦ ∑ i, ((b.coord i).toContinuousLinearMap (chartAt F y
            (α.base p.val))) • b i := by
      ext p; simp [b]
    rw [hsum]
    exact ContMDiff.sum fun i _ ↦
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (b i)).contDiff.contMDiff).comp
        (hlin (b.coord i).toContinuousLinearMap)
  have hg_at : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (fun z : M ↦ chartAt F y (α.base z)) x :=
    (contMDiffAt_subtype_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, F)) (n := ∞) (U := U)
      (f := fun z : M ↦ chartAt F y (α.base z)) (x := ⟨x, hxU⟩)).mp (hg ⟨x, hxU⟩)
  have hsymm : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (chartAt F y).symm (chartAt F y y) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, F)) (x := y)).contMDiffAt
      ((chartAt F y).open_target.mem_nhds (mem_chart_target F y))
  refine (hsymm.comp x hg_at).congr_of_eventuallyEq ?_
  filter_upwards [U.is_open'.mem_nhds hxU] with z hz
  exact ((chartAt F y).left_inv hz).symm

/-- If `N` is a boundaryless complex manifold and
`α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N` is a morphism over
`Spec ℂ`, then the underlying map `α.base` is holomorphic (`MDifferentiable`). -/
theorem mdifferentiable_base_of_over_spec_complex [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) 1 N]
    (α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N)
    (hα : α ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M) :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) α.base :=
  (contMDiff_base_of_over_spec_complex α hα).mdifferentiable (by simp)

/-- Every morphism `α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N` over
`Spec ℂ` whose base map is `ℂ`-smooth coincides with `ChartedSpace.locallyRingedSpaceMap`. -/
theorem eq_locallyRingedSpaceMap_of_over_spec_complex
    (α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N)
    (hα : α ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M)
    (hdiff : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ α.base) :
    α = ChartedSpace.locallyRingedSpaceMap α.base hdiff := by
  ext : 1; refine PresheafedSpace.ext _ _ rfl ?_
  refine NatTrans.ext (funext fun ⟨V⟩ ↦ CommRingCat.hom_ext (RingHom.ext fun f ↦ ?_))
  exact Subtype.ext (funext fun p ↦ holomorphicLocallyRingedSpace_c_app_apply α hα V f p)

/-- Full faithfulness of boundaryless complex manifolds into `ℂ`-locally ringed spaces: morphisms
`holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N` over `Spec ℂ` correspond
bijectively to holomorphic maps `M → N`. -/
noncomputable def holomorphicLocallyRingedSpaceHomEquiv
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M]
    [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) 1 N] :
    { α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N //
        α ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M } ≃
      { h : M → N // MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) h } :=
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  { toFun := fun α ↦ ⟨α.val.base, mdifferentiable_base_of_over_spec_complex α.val α.property⟩
    invFun := fun h ↦ ⟨ChartedSpace.locallyRingedSpaceMap h.val h.property.contMDiff,
      locallyRingedSpaceMap_comp_holomorphicToSpecComplex h.val h.property.contMDiff⟩
    left_inv := fun α ↦ Subtype.ext
      (eq_locallyRingedSpaceMap_of_over_spec_complex α.val α.property
        (mdifferentiable_base_of_over_spec_complex α.val α.property).contMDiff).symm
    right_inv := fun _ ↦ Subtype.ext rfl }

/-- Applying `holomorphicLocallyRingedSpaceHomEquiv` to a `Spec ℂ`-morphism `α` extracts its
underlying base map `α.1.base`. -/
@[simp]
theorem holomorphicLocallyRingedSpaceHomEquiv_apply_coe
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M]
    [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) 1 N]
    (α : { α : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace F N //
        α ≫ holomorphicToSpecComplex F N = holomorphicToSpecComplex E M }) :
    (holomorphicLocallyRingedSpaceHomEquiv α).val = α.val.base := (rfl)

/-- The underlying map of `(holomorphicLocallyRingedSpaceHomEquiv.symm h).1.base` is `h.1`. -/
@[simp]
theorem holomorphicLocallyRingedSpaceHomEquiv_symm_apply_base
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M]
    [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) 1 N]
    (h : { h : M → N // MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) h }) :
    ⇑(holomorphicLocallyRingedSpaceHomEquiv.symm h).val.base = h.val := (rfl)

/-- The underlying locally ringed space morphism of
`holomorphicLocallyRingedSpaceHomEquiv.symm h` is
`ChartedSpace.locallyRingedSpaceMap h.1 h.2.contMDiff`. -/
theorem holomorphicLocallyRingedSpaceHomEquiv_symm_apply_coe
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M]
    [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) 1 N]
    (h : { h : M → N // MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) h }) :
    let _ : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
    (holomorphicLocallyRingedSpaceHomEquiv.symm h).val =
      ChartedSpace.locallyRingedSpaceMap h.val h.property.contMDiff := (rfl)

end FullyFaithful

/-! ### 3. Universal property of complex affine space and ideal zero loci -/

section AffineUniversalProperty

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Any morphism `φ : holomorphicLocallyRingedSpace E M ⟶ holomorphicLocallyRingedSpace ℂⁿ ℂⁿ`
factoring a `Spec ℂ`-morphism `ψ` through `complexAffineSpaceComparison n` is automatically a
morphism over `Spec ℂ`. -/
theorem over_spec_complex_of_comp_complexAffineSpaceComparison {n : ℕ}
    {ψ : holomorphicLocallyRingedSpace E M ⟶
      (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace}
    (hψ : ψ ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).toLRSHom =
      holomorphicToSpecComplex E M)
    {φ : holomorphicLocallyRingedSpace E M ⟶
      holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ)}
    (hφ : φ ≫ complexAffineSpaceComparison n = ψ) :
    φ ≫ holomorphicToSpecComplex (Fin n → ℂ) (Fin n → ℂ) = holomorphicToSpecComplex E M := by
  rw [← complexAffineSpaceComparison_comp_spec_C, ← Category.assoc, hφ, hψ]

private noncomputable def affineLiftCoordMap {n : ℕ}
    (ψ : holomorphicLocallyRingedSpace E M ⟶
      (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace) :
    M → Fin n → ℂ :=
  let ψSharp := (specLRSHomEquiv (holomorphicLocallyRingedSpace E M)
    (.of (MvPolynomial (Fin n) ℂ))).symm ψ
  fun x i ↦ (ψSharp (MvPolynomial.X i)) ⟨x, trivial⟩

private lemma contMDiff_affineLiftCoordMap {n : ℕ}
    (ψ : holomorphicLocallyRingedSpace E M ⟶
      (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (affineLiftCoordMap ψ) := by
  rw [contMDiff_pi_module_iff]
  intro i (x : M)
  let ψSharp := (specLRSHomEquiv (holomorphicLocallyRingedSpace E M)
    (.of (MvPolynomial (Fin n) ℂ))).symm ψ
  have hsec : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (ψSharp (MvPolynomial.X i)) :=
    (ψSharp (MvPolynomial.X i)).property
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ)) (n := ∞) (U := (⊤ : Opens M))
    (f := fun z : M ↦ affineLiftCoordMap ψ z i) (x := ⟨x, trivial⟩)).mp (hsec ⟨x, trivial⟩)

private lemma locallyRingedSpaceMap_affineLiftCoordMap_comp {n : ℕ}
    {ψ : holomorphicLocallyRingedSpace E M ⟶
      (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace}
    (hψ : ψ ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).toLRSHom =
      holomorphicToSpecComplex E M) :
    ChartedSpace.locallyRingedSpaceMap (affineLiftCoordMap ψ) (contMDiff_affineLiftCoordMap ψ) ≫
      complexAffineSpaceComparison n = ψ := by
  let X_M := holomorphicLocallyRingedSpace E M
  let φ : X_M ⟶ holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) :=
    ChartedSpace.locallyRingedSpaceMap (affineLiftCoordMap ψ) (contMDiff_affineLiftCoordMap ψ)
  change φ ≫ complexAffineSpaceComparison n = ψ
  apply (specLRSHomEquiv X_M (.of (MvPolynomial (Fin n) ℂ))).symm.injective
  rw [specLRSHomEquiv_naturality_left_symm, specLRSHomEquiv_symm_complexAffineSpaceComparison]
  let ψSharp := (specLRSHomEquiv X_M (.of (MvPolynomial (Fin n) ℂ))).symm ψ
  have hC : CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)) ≫ ψSharp =
      holomorphicConstSectionHom E M := by
    have h1 := congrArg (specLRSHomEquiv X_M (.of ℂ)).symm hψ
    rw [specLRSHomEquiv_naturality_right_symm,
      specLRSHomEquiv_symm_holomorphicToSpecComplex] at h1
    exact h1
  apply CommRingCat.hom_ext
  refine MvPolynomial.ringHom_ext' ?_ ?_
  · ext c : 1; refine Subtype.ext (funext fun p ↦ ?_)
    exact (MvPolynomial.eval_C c).trans
      (congrArg (fun f : CommRingCat.of ℂ ⟶ X_M.presheaf.obj (op ⊤) ↦ (f c) p) hC).symm
  · intro i; refine Subtype.ext (funext fun p ↦ ?_)
    change MvPolynomial.eval (affineLiftCoordMap ψ p.val) (MvPolynomial.X i) =
      (ψSharp (MvPolynomial.X i)) p
    rw [MvPolynomial.eval_X]
    exact congrArg (ψSharp (MvPolynomial.X i)) (Subtype.ext rfl)

/-- Universal property of `complexAffineSpaceComparison n` (unrestricted uniqueness form): every
`Spec ℂ`-morphism from `holomorphicLocallyRingedSpace E M` to `Spec ℂ[X₁, …, Xₙ]` factors uniquely
through `complexAffineSpaceComparison n`. -/
theorem existsUnique_comp_complexAffineSpaceComparison {n : ℕ}
    {ψ : holomorphicLocallyRingedSpace E M ⟶
      (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace}
    (hψ : ψ ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).toLRSHom =
      holomorphicToSpecComplex E M) :
    ∃! φ : holomorphicLocallyRingedSpace E M ⟶
        holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ),
      φ ≫ complexAffineSpaceComparison n = ψ := by
  refine ⟨ChartedSpace.locallyRingedSpaceMap (affineLiftCoordMap ψ)
    (contMDiff_affineLiftCoordMap ψ), locallyRingedSpaceMap_affineLiftCoordMap_comp hψ, ?_⟩
  intro φ hφ
  have hφC := over_spec_complex_of_comp_complexAffineSpaceComparison hψ hφ
  have hφ_smooth := contMDiff_base_of_over_spec_complex φ hφC
  have hbase : (φ.base : M → Fin n → ℂ) = affineLiftCoordMap ψ := by
    funext x i
    have htr := congrArg (specLRSHomEquiv (holomorphicLocallyRingedSpace E M)
      (.of (MvPolynomial (Fin n) ℂ))).symm hφ
    rw [specLRSHomEquiv_naturality_left_symm,
      specLRSHomEquiv_symm_complexAffineSpaceComparison] at htr
    have hval := congrArg
      (fun f : CommRingCat.of (MvPolynomial (Fin n) ℂ) ⟶
        (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤) ↦
        (f (MvPolynomial.X i)) ⟨x, trivial⟩) htr
    have happ := holomorphicLocallyRingedSpace_c_app_apply φ hφC ⊤
      (mvPolynomialEvalSectionHom n (MvPolynomial.X i)) ⟨x, trivial⟩
    exact (MvPolynomial.eval_X (f := φ.base x) i).symm.trans (happ.symm.trans hval)
  rw [eq_locallyRingedSpaceMap_of_over_spec_complex φ hφC hφ_smooth]
  congr!

/-- Universal property of `complexAffineSpaceComparison n` over `Spec ℂ`: for any charted space `M`
over a complex normed space `E` and any `Spec ℂ`-morphism `ψ` to `Spec ℂ[X₁, …, Xₙ]`, there exists
a unique `Spec ℂ`-morphism `φ` to `ℂⁿ` such that `φ ≫ complexAffineSpaceComparison n = ψ`. -/
theorem existsUnique_over_spec_complex_comp_complexAffineSpaceComparison {n : ℕ}
    {ψ : holomorphicLocallyRingedSpace E M ⟶
      (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace}
    (hψ : ψ ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).toLRSHom =
      holomorphicToSpecComplex E M) :
    ∃! φ : holomorphicLocallyRingedSpace E M ⟶
        holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ),
      (φ ≫ holomorphicToSpecComplex (Fin n → ℂ) (Fin n → ℂ) = holomorphicToSpecComplex E M) ∧
        φ ≫ complexAffineSpaceComparison n = ψ := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_comp_complexAffineSpaceComparison hψ
  exact ⟨φ, ⟨over_spec_complex_of_comp_complexAffineSpaceComparison hψ hφ, hφ⟩,
    fun φ' hφ' ↦ huniq φ' hφ'.2⟩

/-- Explicit equivalence expressing the universal property of `complexAffineSpaceComparison n` on
morphisms over `Spec ℂ`. -/
noncomputable def complexAffineSpaceUniversalEquiv (n : ℕ) :
    { φ : holomorphicLocallyRingedSpace E M ⟶
          holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) //
        φ ≫ holomorphicToSpecComplex (Fin n → ℂ) (Fin n → ℂ) = holomorphicToSpecComplex E M } ≃
      { ψ : holomorphicLocallyRingedSpace E M ⟶
          (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace //
        ψ ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).toLRSHom =
          holomorphicToSpecComplex E M } where
  toFun φ := ⟨φ.val ≫ complexAffineSpaceComparison n, by
    rw [Category.assoc, complexAffineSpaceComparison_comp_spec_C, φ.property]⟩
  invFun ψ := ⟨ChartedSpace.locallyRingedSpaceMap (affineLiftCoordMap ψ.val)
    (contMDiff_affineLiftCoordMap ψ.val),
    locallyRingedSpaceMap_comp_holomorphicToSpecComplex _ _⟩
  left_inv φ := Subtype.ext <| by
    have hψ : (φ.val ≫ complexAffineSpaceComparison n) ≫
        (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).toLRSHom =
        holomorphicToSpecComplex E M := by
      rw [Category.assoc, complexAffineSpaceComparison_comp_spec_C, φ.property]
    exact (existsUnique_comp_complexAffineSpaceComparison hψ).unique
      (locallyRingedSpaceMap_affineLiftCoordMap_comp hψ) rfl
  right_inv ψ := Subtype.ext (locallyRingedSpaceMap_affineLiftCoordMap_comp ψ.property)

/-- Applying `complexAffineSpaceUniversalEquiv n` postcomposes with
`complexAffineSpaceComparison n`. -/
@[simp]
theorem complexAffineSpaceUniversalEquiv_apply_coe (n : ℕ)
    (φ : { φ : holomorphicLocallyRingedSpace E M ⟶
          holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) //
        φ ≫ holomorphicToSpecComplex (Fin n → ℂ) (Fin n → ℂ) = holomorphicToSpecComplex E M }) :
    (complexAffineSpaceUniversalEquiv n φ).val = φ.val ≫ complexAffineSpaceComparison n := (rfl)

/-- Postcomposing the inverse lift `(complexAffineSpaceUniversalEquiv n).symm ψ` with
`complexAffineSpaceComparison n` recovers `ψ.1`. -/
@[simp]
theorem complexAffineSpaceUniversalEquiv_symm_comp (n : ℕ)
    (ψ : { ψ : holomorphicLocallyRingedSpace E M ⟶
          (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace //
        ψ ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := ℂ) (σ := Fin n)))).toLRSHom =
          holomorphicToSpecComplex E M }) :
    ((complexAffineSpaceUniversalEquiv n).symm ψ).val ≫ complexAffineSpaceComparison n = ψ.val :=
  locallyRingedSpaceMap_affineLiftCoordMap_comp ψ.property

/-- The analytic zero locus in `ℂⁿ` of an ideal `I` of `MvPolynomial (Fin n) ℂ`, consisting of all
points where every polynomial in `I` vanishes. -/
def analyticZeroLocus {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  { z | ∀ P ∈ I, MvPolynomial.eval z P = 0 }

/-- Definitional unfolding of `analyticZeroLocus I` as the common zero set of all polynomials
in `I`. -/
theorem analyticZeroLocus_def {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    analyticZeroLocus I = { z | ∀ P ∈ I, MvPolynomial.eval z P = 0 } := (rfl)

/-- Membership characterization for `analyticZeroLocus I`: `z` lies in the zero locus if and only
if every polynomial `P ∈ I` vanishes at `z`. -/
@[grind =]
theorem mem_analyticZeroLocus_iff {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {z : Fin n → ℂ} :
    z ∈ analyticZeroLocus I ↔ ∀ P ∈ I, MvPolynomial.eval z P = 0 := Iff.rfl

/-- The analytic zero locus of any ideal of `MvPolynomial (Fin n) ℂ` is closed in the Euclidean
topology on `ℂⁿ`. -/
theorem isClosed_analyticZeroLocus {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) :
    IsClosed (analyticZeroLocus I) := by
  have heq : analyticZeroLocus I =
      ⋂ P ∈ I, (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) ⁻¹' {0} := by
    ext z; simp [mem_analyticZeroLocus_iff]
  rw [heq]
  exact isClosed_biInter fun P _ ↦ isClosed_singleton.preimage
    ((contMDiff_mvPolynomial_eval n P).continuous.comp (continuous_id.subtype_mk fun _ ↦ trivial))

/-- For a holomorphic map `h : M → (Fin n → ℂ)` on a boundaryless complex manifold `M`, the
composite `ChartedSpace.locallyRingedSpaceMap h hh.contMDiff ≫ complexAffineSpaceComparison n`
factors in `LocallyRingedSpace` through the closed immersion
`(Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom` if and only if the image of `h`
lies in `analyticZeroLocus I`. -/
theorem exists_lift_quotient_complexAffineSpaceComparison_iff
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℂ)) (h : M → Fin n → ℂ)
    (hh : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) h) :
    (∃ η : holomorphicLocallyRingedSpace E M ⟶
        (Spec (.of (MvPolynomial (Fin n) ℂ ⧸ I))).toLocallyRingedSpace,
      η ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom =
        ChartedSpace.locallyRingedSpaceMap h hh.contMDiff ≫ complexAffineSpaceComparison n) ↔
      Set.range h ⊆ analyticZeroLocus I := by
  let X_M := holomorphicLocallyRingedSpace E M
  let φ : X_M ⟶ holomorphicLocallyRingedSpace (Fin n → ℂ) (Fin n → ℂ) :=
    ChartedSpace.locallyRingedSpaceMap h hh.contMDiff
  let qHom : CommRingCat.of (MvPolynomial (Fin n) ℂ) ⟶
      CommRingCat.of (MvPolynomial (Fin n) ℂ ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  refine ⟨?_, ?_⟩
  · rintro ⟨η, hη⟩ _ ⟨x, rfl⟩ P hP
    change η ≫ (Spec.map qHom).toLRSHom = φ ≫ complexAffineSpaceComparison n at hη
    have htr := congrArg (specLRSHomEquiv X_M (.of (MvPolynomial (Fin n) ℂ))).symm hη
    rw [specLRSHomEquiv_naturality_right_symm, specLRSHomEquiv_naturality_left_symm,
      specLRSHomEquiv_symm_complexAffineSpaceComparison] at htr
    have hval := congrArg
      (fun f : CommRingCat.of (MvPolynomial (Fin n) ℂ) ⟶ X_M.presheaf.obj (op ⊤) ↦
        (f P) ⟨x, trivial⟩) htr.symm
    have hq0 : qHom P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hP
    have hrhs : ((qHom ≫ (specLRSHomEquiv X_M
        (.of (MvPolynomial (Fin n) ℂ ⧸ I))).symm η) P) ⟨x, trivial⟩ = 0 := by
      change ((specLRSHomEquiv X_M (.of (MvPolynomial (Fin n) ℂ ⧸ I))).symm η (qHom P))
        ⟨x, trivial⟩ = 0
      rw [hq0, map_zero]; rfl
    exact hval.trans hrhs
  · intro hrange
    let θ : CommRingCat.of (MvPolynomial (Fin n) ℂ) ⟶ X_M.presheaf.obj (op ⊤) :=
      mvPolynomialEvalSectionHom n ≫ LocallyRingedSpace.Γ.map φ.op
    have hker : ∀ P ∈ I, θ P = 0 := fun P hP ↦
      Subtype.ext (funext fun ⟨x, _⟩ ↦ hrange (Set.mem_range_self x) P hP)
    refine ⟨specLRSHomEquiv X_M (.of (MvPolynomial (Fin n) ℂ ⧸ I))
      (commRingCatQuotientLift I θ hker), ?_⟩
    change specLRSHomEquiv X_M _ _ ≫ (Spec.map qHom).toLRSHom = φ ≫ complexAffineSpaceComparison n
    rw [specLRSHomEquiv_comp_spec_map]
    apply (specLRSHomEquiv X_M (.of (MvPolynomial (Fin n) ℂ))).symm.injective
    rw [Equiv.symm_apply_apply, specLRSHomEquiv_naturality_left_symm,
      specLRSHomEquiv_symm_complexAffineSpaceComparison]
    exact mk_comp_commRingCatQuotientLift I θ hker

end AffineUniversalProperty

/-! ### 4. Module pullback and sheaf cohomology comparison -/

section CohomologyComparison

universe u

/-- The underlying sheaf of rings of a sheafed space of commutative rings. -/
abbrev SheafedSpace.ringCatSheaf (Z : SheafedSpace CommRingCat.{u}) : TopCat.Sheaf RingCat.{u} Z :=
  (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).obj Z.sheaf

/-- The morphism of sheaves of rings induced by a morphism of locally ringed spaces. -/
def LocallyRingedSpace.Hom.toRingCatSheafHom {Z W : LocallyRingedSpace.{u}} (f : Z ⟶ W) :
    W.toSheafedSpace.ringCatSheaf ⟶
      ((Opens.map f.base).sheafPushforwardContinuous _ _ _).obj Z.toSheafedSpace.ringCatSheaf where
  hom := Functor.whiskerRight f.c _

/-- Definitional unfolding of `LocallyRingedSpace.Hom.toRingCatSheafHom`. -/
theorem LocallyRingedSpace.Hom.toRingCatSheafHom_def {Z W : LocallyRingedSpace.{u}} (f : Z ⟶ W) :
    f.toRingCatSheafHom = ⟨Functor.whiskerRight f.c _⟩ := (rfl)

/-- Presheaf-level module pushforward along a morphism of locally ringed spaces is a right
adjoint. -/
instance instIsRightAdjointPresheafPushforwardToRingCatSheafHom
    {Z W : LocallyRingedSpace.{u}} (f : Z ⟶ W) :
    (PresheafOfModules.pushforward.{u} f.toRingCatSheafHom.hom).IsRightAdjoint :=
  let φ₀ : W.toSheafedSpace.ringCatSheaf.obj ⟶
      (Opens.map f.base).op ⋙ Z.toSheafedSpace.ringCatSheaf.obj :=
    Functor.whiskerRight f.c (forget₂ CommRingCat RingCat.{u})
  inferInstanceAs (PresheafOfModules.pushforward.{u} φ₀).IsRightAdjoint

variable {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}} (ι : Z ⟶ X.toLocallyRingedSpace)

/-- Pushforward of sheaves of modules from a locally ringed space `Z` to a scheme `X` along
`ι : Z ⟶ X.toLocallyRingedSpace`. -/
@[expose]
noncomputable def modulePushforward :
    SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf ⥤ X.Modules :=
  SheafOfModules.pushforward.{u} (F := Opens.map ι.base) ι.toRingCatSheafHom

/-- Definitional unfolding of `modulePushforward ι` as `SheafOfModules.pushforward` along
`ι.toRingCatSheafHom`. -/
theorem modulePushforward_def :
    modulePushforward ι =
      SheafOfModules.pushforward.{u} (F := Opens.map ι.base) ι.toRingCatSheafHom := (rfl)

/-- Pullback of `𝒪_X`-modules on a scheme `X` to sheaves of `𝒪_Z`-modules on a locally ringed space
`Z` along `ι : Z ⟶ X.toLocallyRingedSpace`. -/
noncomputable def modulePullback :
    X.Modules ⥤ SheafOfModules.{u} Z.toSheafedSpace.ringCatSheaf :=
  SheafOfModules.pullback.{u} (F := Opens.map ι.base) ι.toRingCatSheafHom

/-- Definitional unfolding of `modulePullback ι` as `SheafOfModules.pullback` along
`ι.toRingCatSheafHom`. -/
theorem modulePullback_def :
    modulePullback ι =
      SheafOfModules.pullback.{u} (F := Opens.map ι.base) ι.toRingCatSheafHom := (rfl)

/-- The pullback–pushforward adjunction for sheaves of modules along a morphism
`ι : Z ⟶ X.toLocallyRingedSpace`. -/
noncomputable def modulePullbackPushforwardAdjunction : modulePullback ι ⊣ modulePushforward ι :=
  SheafOfModules.pullbackPushforwardAdjunction.{u} (F := Opens.map ι.base) ι.toRingCatSheafHom

/-- `modulePullback ι` is a left adjoint. -/
instance instIsLeftAdjointModulePullback : (modulePullback ι).IsLeftAdjoint :=
  (modulePullbackPushforwardAdjunction ι).isLeftAdjoint

/-- `modulePushforward ι` is a right adjoint. -/
instance instIsRightAdjointModulePushforward : (modulePushforward ι).IsRightAdjoint :=
  (modulePullbackPushforwardAdjunction ι).isRightAdjoint

/-- `modulePullback ι` is an additive functor. -/
instance instAdditiveModulePullback : (modulePullback ι).Additive :=
  let _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (modulePullback ι)
  Functor.additive_of_preservesBinaryBiproducts (modulePullback ι)

/-- `modulePushforward ι` is an additive functor. -/
instance instAdditiveModulePushforward : (modulePushforward ι).Additive :=
  let _ := preservesBinaryBiproducts_of_preservesBinaryProducts (modulePushforward ι)
  Functor.additive_of_preservesBinaryBiproducts (modulePushforward ι)

/-- Additive pullback of local sections of `M : X.Modules` over `U : X.Opens` along a morphism
`ι : Z ⟶ X.toLocallyRingedSpace`. -/
noncomputable def LocallyRingedSpace.Hom.pullbackSections (M : X.Modules) (U : X.Opens) :
    Γ(M, U) →+ (((modulePullback ι).obj M).val.presheaf.obj (op ((Opens.map ι.base).obj U))) :=
  (((modulePullbackPushforwardAdjunction ι).unit.app M).app U).hom

/-- Evaluation formula for `LocallyRingedSpace.Hom.pullbackSections` via the unit of
`modulePullbackPushforwardAdjunction ι`. -/
theorem LocallyRingedSpace.Hom.pullbackSections_apply (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    ι.pullbackSections M U s = (((modulePullbackPushforwardAdjunction ι).unit.app M).app U) s :=
  (rfl)

open TauCeti.AlgebraicGeometry.Scheme.Modules

/-- Natural comparison `ι⁻¹ M ⟶ ι^* M` from the topological inverse image of the underlying abelian
sheaf of `M : X.Modules` to the underlying abelian sheaf of `modulePullback ι M`. -/
noncomputable def toSheafModulePullbackComparison :
    toSheaf X ⋙ (Opens.map ι.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z.toSheafedSpace) ⟶
      modulePullback ι ⋙ SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf :=
  (mateEquiv (modulePullbackPushforwardAdjunction ι)
    ((Opens.map ι.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)).symm (𝟙 _)

private lemma toSheafModulePullbackComparison_unit (M : X.Modules) :
    (toSheaf X).map ((modulePullbackPushforwardAdjunction ι).unit.app M) =
      ((Opens.map ι.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X)
          (Opens.grothendieckTopology Z.toSheafedSpace)).unit.app ((toSheaf X).obj M) ≫
        ((Opens.map ι.base).sheafPushforwardContinuous AddCommGrpCat.{u}
          (Opens.grothendieckTopology X)
          (Opens.grothendieckTopology Z.toSheafedSpace)).map
          ((toSheafModulePullbackComparison ι).app M) :=
  (Category.comp_id _).symm.trans (unit_mateEquiv_symm (G := toSheaf X)
    (H := SheafOfModules.toSheaf.{u} Z.toSheafedSpace.ringCatSheaf)
    (modulePullbackPushforwardAdjunction ι)
    ((Opens.map ι.base).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z.toSheafedSpace)) (𝟙 _) M)

/-- The additive sheaf cohomology comparison homomorphism `H^q(X, M) →+ H^q(Z, ι^* M)` induced by a
morphism `ι : Z ⟶ X.toLocallyRingedSpace` in `LocallyRingedSpace`. -/
noncomputable def LocallyRingedSpace.Hom.cohomologyComparison (M : X.Modules) (q : ℕ) :
    Cohomology M q →+
      CategoryTheory.Sheaf.H.{u}
        ((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).obj ((modulePullback ι).obj M)) q :=
  (CategoryTheory.Sheaf.H.map ((toSheafModulePullbackComparison ι).app M) q).comp
    (CategoryTheory.Sheaf.H.pullback
      ((Opens.map ι.base).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z.toSheafedSpace))
      ((Opens.map ι.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
      ((toSheaf X).obj M) q)

private lemma cohomologyComparison_apply (M : X.Modules) (q : ℕ) (x : Cohomology M q) :
    ι.cohomologyComparison M q x =
      CategoryTheory.Sheaf.H.map ((toSheafModulePullbackComparison ι).app M) q
        (CategoryTheory.Sheaf.H.pullback
          ((Opens.map ι.base).sheafPullback AddCommGrpCat.{u}
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z.toSheafedSpace))
          ((Opens.map ι.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u} _ _ _).inv
          ((toSheaf X).obj M) q x) := rfl

/-- Naturality of `LocallyRingedSpace.Hom.cohomologyComparison` with respect to morphisms of
`𝒪_X`-modules. -/
theorem LocallyRingedSpace.Hom.cohomologyComparison_naturality {M N : X.Modules}
    (α : M ⟶ N) (q : ℕ) (x : Cohomology M q) :
    ι.cohomologyComparison N q (cohomologyMap α q x) =
      CategoryTheory.Sheaf.H.map
        ((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).map ((modulePullback ι).map α)) q
        (ι.cohomologyComparison M q x) := by
  let pb := (Opens.map ι.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z.toSheafedSpace)
  let c := ((Opens.map ι.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z.toSheafedSpace)
    (AddCommGrpCat.of (ULift ℤ))).inv
  rw [cohomologyComparison_apply, cohomologyComparison_apply, cohomologyMap_eq]
  calc _ = CategoryTheory.Sheaf.H.map ((toSheafModulePullbackComparison ι).app N) q
        (CategoryTheory.Sheaf.H.map (pb.map ((toSheaf X).map α)) q
          (CategoryTheory.Sheaf.H.pullback pb c ((toSheaf X).obj M) q x)) :=
        congrArg _ (CategoryTheory.Sheaf.H.pullback_naturality pb c ((toSheaf X).map α) x)
    _ = _ := (CategoryTheory.Sheaf.H.map_comp_apply _ _ _).symm.trans
      ((congrArg (fun φ ↦ CategoryTheory.Sheaf.H.map φ q
        (CategoryTheory.Sheaf.H.pullback pb c ((toSheaf X).obj M) q x))
          ((toSheafModulePullbackComparison ι).naturality α)).trans
        (CategoryTheory.Sheaf.H.map_comp_apply _ _ _))

/-- In degree `0`, under the canonical identifications of `H⁰` with global sections, the cohomology
comparison homomorphism agrees with pullback of global sections along `ι`. -/
@[simp]
theorem LocallyRingedSpace.Hom.cohomologyZeroEquiv_cohomologyComparison (M : X.Modules)
    (x : Cohomology M 0) :
    CategoryTheory.Sheaf.H.equiv₀
        ((SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf).obj ((modulePullback ι).obj M))
        (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
        (ι.cohomologyComparison M 0 x) =
      ι.pullbackSections M ⊤ (cohomologyZeroEquiv M x) := by
  rw [cohomologyZeroEquiv_apply, cohomologyComparison_apply]
  refine (CategoryTheory.Sheaf.H.equiv₀_naturality
    (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
    ((toSheafModulePullbackComparison ι).app M) _).symm.trans ?_
  refine (congrArg (((toSheafModulePullbackComparison ι).app M).hom.app (op ⊤))
    (CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback (Opens.map ι.base)
      (isTerminalTop : IsTerminal (⊤ : Opens X))
      (isTerminalTop : IsTerminal (⊤ : Opens Z.toSheafedSpace))
      ((toSheaf X).obj M) x)).trans ?_
  refine Eq.trans ?_ (ι.pullbackSections_apply M ⊤ _).symm
  exact (congrArg (fun φ ↦ φ.hom.app (op ⊤)
    (CategoryTheory.Sheaf.H.equiv₀ _ (isTerminalTop : IsTerminal (⊤ : Opens X)) x))
    (toSheafModulePullbackComparison_unit ι M)).symm

/-- Compatibility of `LocallyRingedSpace.Hom.cohomologyComparison` with connecting homomorphisms
`δ` of any short exact sequence of `𝒪_X`-modules whose pullback along `ι` remains short exact. -/
theorem LocallyRingedSpace.Hom.cohomologyComparison_δ {S : ShortComplex X.Modules}
    (hS : S.ShortExact) (hS' : (S.map (modulePullback ι)).ShortExact) {q₀ q₁ : ℕ} (hq : q₀ + 1 = q₁)
    (x : Cohomology S.X₃ q₀) :
    ι.cohomologyComparison S.X₁ q₁ (cohomologyδ hS q₀ q₁ hq x) =
      CategoryTheory.Sheaf.H.δ (TauCeti.SheafOfModules.shortExact_map_toSheaf hS') q₀ q₁ hq
        (ι.cohomologyComparison S.X₃ q₀ x) := by
  let pb := (Opens.map ι.base).sheafPullback AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z.toSheafedSpace)
  let c := ((Opens.map ι.base).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z.toSheafedSpace)
    (AddCommGrpCat.of (ULift ℤ))).inv
  let ψ : (S.map (toSheaf X)).map pb ⟶
      (S.map (modulePullback ι)).map (SheafOfModules.toSheaf Z.toSheafedSpace.ringCatSheaf) :=
    S.mapNatTrans (toSheafModulePullbackComparison ι)
  rw [cohomologyComparison_apply, cohomologyComparison_apply, cohomologyδ_eq]
  exact (congrArg (CategoryTheory.Sheaf.H.map ((toSheafModulePullbackComparison ι).app S.X₁) q₁)
    (CategoryTheory.Sheaf.H.pullback_δ pb c (shortExact_map_toSheaf hS) q₀ q₁ hq x)).trans
    (CategoryTheory.Sheaf.H.δ_naturality q₀ q₁ hq ((shortExact_map_toSheaf hS).map_of_exact _)
      (TauCeti.SheafOfModules.shortExact_map_toSheaf hS') ψ _).symm

end CohomologyComparison

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witness for `analyticZeroLocus`: on `ℂ¹`, the analytic zero
locus of the ideal `(X 0)` is both nonempty and proper. -/
theorem analyticZeroLocus_nontrivial_witness :
    let I : Ideal (MvPolynomial (Fin 1) ℂ) := Ideal.span {MvPolynomial.X 0}
    Nontrivial (Fin 1 → ℂ) ∧
      (∃ z : Fin 1 → ℂ, z ∈ analyticZeroLocus I) ∧
      (∃ z : Fin 1 → ℂ, z ∉ analyticZeroLocus I) := by
  refine ⟨inferInstance, ⟨0, fun P hP ↦ ?_⟩, ⟨fun _ ↦ 1, fun h ↦ ?_⟩⟩
  · obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP; simp
  · have h1 := h (MvPolynomial.X 0) (Ideal.subset_span rfl); simp at h1

/-- Non-vacuity witness for `holomorphicLocallyRingedSpaceHomEquiv`: the type of `Spec ℂ`-morphisms
from `holomorphicLocallyRingedSpace ℂ ℂ` to itself is nontrivial. -/
theorem holomorphicLocallyRingedSpaceHomEquiv_nontrivial_witness :
    Nontrivial
      { α : holomorphicLocallyRingedSpace ℂ ℂ ⟶ holomorphicLocallyRingedSpace ℂ ℂ //
        α ≫ holomorphicToSpecComplex ℂ ℂ = holomorphicToSpecComplex ℂ ℂ } := by
  refine ⟨holomorphicLocallyRingedSpaceHomEquiv.symm ⟨id, mdifferentiable_id⟩,
    holomorphicLocallyRingedSpaceHomEquiv.symm ⟨fun _ ↦ 0, mdifferentiable_const⟩, ?_⟩
  intro heq
  have hfun := congrArg (fun x ↦ (holomorphicLocallyRingedSpaceHomEquiv x).val) heq
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hfun
  exact one_ne_zero (congrFun hfun 1)

/-- Non-vacuity witness for `LocallyRingedSpace.Hom.cohomologyComparison`: on `Spec ℂ[X₀]`,
degree-`0` cohomology of the structure sheaf is nontrivial and the comparison map preserves `0`. -/
theorem cohomologyComparison_nontrivial_witness :
    let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℂ))
    let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
    Nontrivial (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 0) ∧
      (complexAffineSpaceComparison 1).cohomologyComparison M 0 0 = 0 := by
  refine ⟨?_, map_zero _⟩
  let X : Scheme.{0} := Spec (.of (MvPolynomial (Fin 1) ℂ))
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : Nontrivial Γ(M, ⊤) := by
    change Nontrivial (X.presheaf.obj (op ⊤))
    exact (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) ℂ))).commRingCatIsoToRingEquiv.nontrivial
  exact (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyZeroEquiv M).toEquiv.nontrivial

end Witnesses

end AlgebraicGeometry
