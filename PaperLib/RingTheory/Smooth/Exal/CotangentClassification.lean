module

public import PaperLib.RingTheory.Smooth.Exal.ModuleStructure
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Infinitesimal Extensions, Naive Cotangent Classification, and Universal Coefficients

For a commutative `A`-algebra `B` and a `B`-module `M`, this module connects `TauCeti.Exal A B M`
and `TauCeti.SquareZeroExtension` with Mathlib's `Algebra.Extension`, `Algebra.H1Cotangent`,
`KaehlerDifferential`, `Algebra.FormallySmooth`, and `Algebra.FormallyUnramified` across
unrestricted universe levels:

1. **Universe-polymorphic extension classes**: every square-zero extension `F` of `B` by `M` has
   underlying ring `Small.{max v t}` and shrinks canonically to a representative of `Exal A B M`
   (`PaperLib.SquareZeroExtension.shrink`, `PaperLib.SquareZeroExtension.generalExtensionClass`,
   `PaperLib.SquareZeroExtension.pushoutClassLinearMap`).
2. **First-order infinitesimal extensions and naive cotangent classification**: every surjective
   presentation `P : Algebra.Extension A B` yields `0 → I / I² → P / I² → B → 0`
   (`PaperLib.Algebra.Extension.infinitesimalSquareZero`) and
   `Φ_P : (P.Cotangent →ₗ[B] M) →ₗ[B] Exal A B M` (`PaperLib.Algebra.Extension.exalClassifyingMap`)
   with unconditional kernel `im(d_{P/A}^*)` and cokernel isomorphism
   `coker(d_{P/A}^*) ≃ₗ[B] Exal A B M` when `P.Ring` is formally smooth over `A`.
3. **Cotangent homology evaluation and universal coefficients**: `PaperLib.Exal.toHomH1Cotangent`
   is presentation-independent and becomes a `B`-linear isomorphism whenever `Ω[B⁄A]` is
   `B`-projective (`PaperLib.Exal.equivHomH1CotangentOfProjective`), and in particular whenever `B`
   is formally unramified over `A` (`PaperLib.Exal.equivHomH1CotangentOfFormallyUnramified`).

## Main definitions

- `PaperLib.SquareZeroExtension.instSmallRing`, `PaperLib.SquareZeroExtension.shrink`,
  `PaperLib.SquareZeroExtension.shrinkAlgEquiv`,
  `PaperLib.SquareZeroExtension.shrinkSplittingEquiv`,
  `PaperLib.SquareZeroExtension.generalExtensionClass`,
  `PaperLib.SquareZeroExtension.pushoutClassLinearMap`: universe-polymorphic shrinking and
  extension classes for square-zero extensions in arbitrary ring universes.
- `PaperLib.Algebra.Extension.infinitesimalSquareZero`,
  `PaperLib.Algebra.Extension.cotangentComplexDual`,
  `PaperLib.Algebra.Extension.cotangentSpaceDualEquivDerivation`,
  `PaperLib.Algebra.Extension.exalClassifyingMap`,
  `PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal`,
  `PaperLib.Algebra.Generators.cokerCotangentComplexDualEquivExal`: first-order square-zero
  extension, classifying map, and naive cotangent cokernel isomorphism.
- `PaperLib.Exal.toHomH1Cotangent`, `PaperLib.Exal.equivHomH1CotangentOfProjective`,
  `PaperLib.Exal.equivHomH1CotangentOfFormallyUnramified`: presentation-independent evaluation
  into `Hom_B(H₁(L_{B/A}), M)` and universal-coefficient isomorphisms.

## Main results

- `PaperLib.SquareZeroExtension.bijective_of_π_comp_of_comp_ι`,
  `PaperLib.SquareZeroExtension.generalExtensionClass_eq_iff`,
  `PaperLib.SquareZeroExtension.generalExtensionClass_baerSum`,
  `PaperLib.SquareZeroExtension.generalExtensionClass_neg`,
  `PaperLib.SquareZeroExtension.generalExtensionClass_eq_zero_iff`,
  `PaperLib.SquareZeroExtension.generalExtensionClass_pushout_eq_iff`
- `PaperLib.Algebra.Extension.exists_pushout_infinitesimalSquareZero_eq`,
  `PaperLib.Algebra.Extension.exalClassifyingMap_comp_cotangentMap`,
  `PaperLib.Algebra.Extension.ker_exalClassifyingMap`,
  `PaperLib.Algebra.Extension.exact_cotangentComplexDual_exalClassifyingMap`,
  `PaperLib.Algebra.Extension.exalClassifyingMap_surjective`,
  `PaperLib.Algebra.Extension.nonempty_splitting_infinitesimalSquareZero_iff`,
  `PaperLib.Algebra.Generators.exalClassifyingMap_surjective`
- `PaperLib.Exal.toHomH1Cotangent_exalClassifyingMap`,
  `PaperLib.Exal.toHomH1Cotangent_map`,
  `PaperLib.Exal.bijective_toHomH1Cotangent_of_projective`,
  `PaperLib.Exal.bijective_toHomH1Cotangent_of_formallyUnramified`

## References

- L. Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Math. 239,
  Springer-Verlag (1971), DOI: 10.1007/bfb0059052, Chapter III, §1.2.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  ISBN 978-0-521-55987-4, DOI: 10.1017/cbo9781139644136, §9.3.
- S. Lichtenbaum and M. Schlessinger, *The Cotangent Complex of a Morphism*,
  Trans. Amer. Math. Soc. 128 (1967), 41–70, DOI: 10.1090/s0002-9947-1967-0209339-1.
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Première partie*, Publ. Math. IHÉS 20 (1964),
  DOI: 10.1007/bf02684747, §20.
-/

public section
universe w w₁ w₂ u v t₀ t
namespace PaperLib
open CategoryTheory TensorProduct KaehlerDifferential TrivSqZeroExt TauCeti
open scoped PaperLib.Exal

/-! ### 1. Universe-polymorphic shrinking and `generalExtensionClass` -/

namespace SquareZeroExtension
open TauCeti.SquareZeroExtension
section ShrinkAndGeneralClass

variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- Every square-zero extension of `B : Type v` by `M : Type t` has underlying ring
`Small.{max v t}`, witnessed by the surjection `(b, m) ↦ σ b + ι m` from `B × M`. -/
scoped instance instSmallRing (F : SquareZeroExtension.{w} A B M) : Small.{max v t} F.Ring := by
  let σ : B → F.Ring := Function.surjInv F.π_surjective
  refine small_of_surjective (f := fun p : B × M ↦ σ p.1 + F.ι p.2) fun x ↦ ?_
  obtain ⟨m, hm⟩ := (F.exact (x - σ (F.π x))).1
    (by rw [map_sub, Function.surjInv_eq F.π_surjective, sub_self])
  exact ⟨(F.π x, m), by dsimp; rw [hm, add_sub_cancel]⟩

private def ofAlgEquiv (F : SquareZeroExtension.{w} A B M) {R' : Type w₁} [CommRing R']
    [Algebra A R'] (e : R' ≃ₐ[A] F.Ring) : SquareZeroExtension.{w₁} A B M where
  Ring := R'
  π := F.π.comp e.toAlgHom
  π_surjective := F.π_surjective.comp e.surjective
  ι := e.symm.toAddEquiv.toAddMonoidHom.comp F.ι
  ι_injective := e.symm.injective.comp F.ι_injective
  exact x := (F.exact (e x)).trans (exists_congr fun _ ↦ e.symm_apply_eq.symm)
  mul_ι x m := by
    change x * e.symm (F.ι m) = e.symm (F.ι (F.π (e x) • m))
    rw [← F.mul_ι]; exact e.injective (by rw [map_mul, e.apply_symm_apply, e.apply_symm_apply])

private def ulift (F : SquareZeroExtension.{w} A B M) : SquareZeroExtension.{max w w₁} A B M :=
  ofAlgEquiv F (ULift.algEquiv : ULift.{w₁} F.Ring ≃ₐ[A] F.Ring)

/-- Canonical representative of `F : SquareZeroExtension.{w} A B M` in
`SquareZeroExtension.{max v t} A B M` obtained via `Shrink.algEquiv A F.Ring`. -/
@[expose] noncomputable def shrink (F : SquareZeroExtension.{w} A B M) :
    SquareZeroExtension.{max v t} A B M where
  Ring := Shrink.{max v t} F.Ring
  π := F.π.comp (Shrink.algEquiv A F.Ring).toAlgHom
  π_surjective := F.π_surjective.comp (Shrink.algEquiv A F.Ring).surjective
  ι := (Shrink.algEquiv A F.Ring).symm.toAddEquiv.toAddMonoidHom.comp F.ι
  ι_injective := (Shrink.algEquiv A F.Ring).symm.injective.comp F.ι_injective
  exact x := (F.exact _).trans (exists_congr fun _ ↦ (Shrink.algEquiv A F.Ring).symm_apply_eq.symm)
  mul_ι x m := by
    let e := Shrink.algEquiv A F.Ring
    change x * e.symm (F.ι m) = e.symm (F.ι (F.π (e x) • m))
    rw [← F.mul_ι]; exact e.injective (by rw [map_mul, e.apply_symm_apply, e.apply_symm_apply])

/-- The canonical `A`-algebra isomorphism `(shrink F).Ring ≃ₐ[A] F.Ring`. -/
noncomputable def shrinkAlgEquiv (F : SquareZeroExtension.{w} A B M) :
    (shrink F).Ring ≃ₐ[A] F.Ring := Shrink.algEquiv A F.Ring

/-- Definitional unfolding of `PaperLib.SquareZeroExtension.shrinkAlgEquiv`. -/
theorem shrinkAlgEquiv_def (F : SquareZeroExtension.{w} A B M) :
    shrinkAlgEquiv F = Shrink.algEquiv A F.Ring := (rfl)

/-- Evaluation of `(shrink F).π` via `shrinkAlgEquiv F`. -/
@[simp, grind =] theorem shrink_π_apply (F : SquareZeroExtension.{w} A B M)
    (x : (shrink F).Ring) : (shrink F).π x = F.π (shrinkAlgEquiv F x) := (rfl)

/-- `shrinkAlgEquiv` intertwines `(shrink F).ι` with `F.ι`. -/
@[grind =] theorem shrinkAlgEquiv_ι (F : SquareZeroExtension.{w} A B M) (m : M) :
    shrinkAlgEquiv F ((shrink F).ι m) = F.ι m :=
  (Shrink.algEquiv A F.Ring).apply_symm_apply (F.ι m)

/-- Evaluation of `(shrink F).ι` via `(shrinkAlgEquiv F).symm`. -/
@[simp, grind =] theorem shrink_ι_apply (F : SquareZeroExtension.{w} A B M) (m : M) :
    (shrink F).ι m = (shrinkAlgEquiv F).symm (F.ι m) := (rfl)

/-- Equivalence between splittings of `shrink F` and splittings of `F`. -/
noncomputable def shrinkSplittingEquiv (F : SquareZeroExtension.{w} A B M) :
    (shrink F).Splitting ≃ F.Splitting where
  toFun s := ⟨(shrinkAlgEquiv F).toAlgHom.comp s.toAlgHom, fun b ↦
    show F.π (shrinkAlgEquiv F (s.toAlgHom b)) = b by rw [← shrink_π_apply F, s.π_toAlgHom]⟩
  invFun s := ⟨(shrinkAlgEquiv F).symm.toAlgHom.comp s.toAlgHom, fun b ↦ by simp⟩
  left_inv s := by ext b; simp
  right_inv s := by ext b; simp

/-- Definitional formula for `(shrinkSplittingEquiv F s).toAlgHom`. -/
theorem shrinkSplittingEquiv_def (F : SquareZeroExtension.{w} A B M)
    (s : (shrink F).Splitting) :
    (shrinkSplittingEquiv F s).toAlgHom = (shrinkAlgEquiv F).toAlgHom.comp s.toAlgHom := (rfl)

/-- Pointwise evaluation of `(shrinkSplittingEquiv F s).toAlgHom`. -/
@[simp, grind =] theorem shrinkSplittingEquiv_apply (F : SquareZeroExtension.{w} A B M)
    (s : (shrink F).Splitting) (b : B) :
    (shrinkSplittingEquiv F s).toAlgHom b = shrinkAlgEquiv F (s.toAlgHom b) := (rfl)

/-- Pointwise evaluation of `((shrinkSplittingEquiv F).symm s).toAlgHom`. -/
@[simp, grind =] theorem shrinkSplittingEquiv_symm_apply (F : SquareZeroExtension.{w} A B M)
    (s : F.Splitting) (b : B) :
    ((shrinkSplittingEquiv F).symm s).toAlgHom b = (shrinkAlgEquiv F).symm (s.toAlgHom b) := (rfl)

/-- Five-lemma bijectivity across arbitrary ring universes: any `A`-algebra homomorphism between
square-zero extensions of `B` by `M` compatible with `π` and `ι` is bijective. -/
theorem bijective_of_π_comp_of_comp_ι {F₁ : SquareZeroExtension.{w₁} A B M}
    {F₂ : SquareZeroExtension.{w₂} A B M} (g : F₁.Ring →ₐ[A] F₂.Ring)
    (hπ : ∀ x, F₂.π (g x) = F₁.π x) (hι : ∀ m, g (F₁.ι m) = F₂.ι m) :
    Function.Bijective g := by
  let φ : shrink F₁ ⟶ shrink F₂ :=
    { toAlgHom := (shrinkAlgEquiv F₂).symm.toAlgHom.comp (g.comp (shrinkAlgEquiv F₁).toAlgHom)
      π_toAlgHom := fun x ↦ by simp [hπ], toAlgHom_ι := fun m ↦ by simp [hι] }
  have hg : ⇑g = shrinkAlgEquiv F₂ ∘ φ.toAlgHom ∘ (shrinkAlgEquiv F₁).symm := by ext x; simp [φ]
  exact hg ▸ (shrinkAlgEquiv F₂).bijective.comp
    (φ.bijective.comp (shrinkAlgEquiv F₁).symm.bijective)

/-- Isomorphism class in `Exal A B M` of a square-zero extension `F : SquareZeroExtension.{w} A B M`
in an arbitrary universe `w`. -/
noncomputable def generalExtensionClass (F : SquareZeroExtension.{w} A B M) : Exal A B M :=
  (shrink F).extensionClass

/-- Definitional unfolding of `PaperLib.SquareZeroExtension.generalExtensionClass`. -/
theorem generalExtensionClass_def (F : SquareZeroExtension.{w} A B M) :
    generalExtensionClass F = (shrink F).extensionClass := (rfl)

/-- On `SquareZeroExtension.{max v t} A B M`, `generalExtensionClass` agrees with
`extensionClass`. -/
@[simp, grind =] theorem generalExtensionClass_eq_extensionClass
    (E : SquareZeroExtension.{max v t} A B M) :
    generalExtensionClass E = E.extensionClass :=
  extensionClass_eq_extensionClass_iff.2
    ⟨⟨(shrinkAlgEquiv E).toAlgHom, fun _ ↦ rfl, shrinkAlgEquiv_ι E⟩⟩

/-- Any `A`-algebra map compatible with `π` and `ι` identifies `generalExtensionClass` across
arbitrary ring universes. -/
theorem generalExtensionClass_eq_of_algHom {F₁ : SquareZeroExtension.{w₁} A B M}
    {F₂ : SquareZeroExtension.{w₂} A B M} (g : F₁.Ring →ₐ[A] F₂.Ring)
    (hπ : ∀ x, F₂.π (g x) = F₁.π x) (hι : ∀ m, g (F₁.ι m) = F₂.ι m) :
    generalExtensionClass F₁ = generalExtensionClass F₂ :=
  extensionClass_eq_extensionClass_iff.2
    ⟨{ toAlgHom := (shrinkAlgEquiv F₂).symm.toAlgHom.comp (g.comp (shrinkAlgEquiv F₁).toAlgHom)
       π_toAlgHom := fun x ↦ by simp [hπ], toAlgHom_ι := fun m ↦ by simp [hι] }⟩

/-- Cross-universe equality criterion for `generalExtensionClass`. -/
theorem generalExtensionClass_eq_iff {F₁ : SquareZeroExtension.{w₁} A B M}
    {F₂ : SquareZeroExtension.{w₂} A B M} :
    generalExtensionClass F₁ = generalExtensionClass F₂ ↔
      ∃ g : F₁.Ring →ₐ[A] F₂.Ring, (∀ x, F₂.π (g x) = F₁.π x) ∧ (∀ m, g (F₁.ι m) = F₂.ι m) := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hπ, hι⟩ ↦ generalExtensionClass_eq_of_algHom g hπ hι⟩
  obtain ⟨φ⟩ := extensionClass_eq_extensionClass_iff.1 h
  refine ⟨(shrinkAlgEquiv F₂).toAlgHom.comp (φ.toAlgHom.comp (shrinkAlgEquiv F₁).symm.toAlgHom),
    fun x ↦ ?_, fun m ↦ ?_⟩
  · change F₂.π (shrinkAlgEquiv F₂ (φ.toAlgHom ((shrinkAlgEquiv F₁).symm x))) = F₁.π x
    rw [← shrink_π_apply F₂, Hom.π_toAlgHom, shrink_π_apply F₁, AlgEquiv.apply_symm_apply]
  · change shrinkAlgEquiv F₂ (φ.toAlgHom ((shrinkAlgEquiv F₁).symm (F₁.ι m))) = F₂.ι m
    rw [← shrink_ι_apply F₁, Hom.toAlgHom_ι, shrinkAlgEquiv_ι F₂]

/-- Same-universe equality criterion for `generalExtensionClass` in terms of extension morphisms. -/
theorem generalExtensionClass_eq_iff_nonempty_hom {F₁ F₂ : SquareZeroExtension.{w} A B M} :
    generalExtensionClass F₁ = generalExtensionClass F₂ ↔ Nonempty (F₁ ⟶ F₂) :=
  generalExtensionClass_eq_iff.trans
    ⟨fun ⟨g, hπ, hι⟩ ↦ ⟨⟨g, hπ, hι⟩⟩, fun ⟨φ⟩ ↦ ⟨φ.toAlgHom, φ.π_toAlgHom, φ.toAlgHom_ι⟩⟩

private theorem generalExtensionClass_ulift (F : SquareZeroExtension.{w} A B M) :
    generalExtensionClass (ulift.{w, w₁} F) = generalExtensionClass F :=
  generalExtensionClass_eq_of_algHom (ULift.algEquiv : ULift.{w₁} F.Ring ≃ₐ[A] F.Ring).toAlgHom
    (fun _ ↦ rfl) fun _ ↦ rfl

private noncomputable def fiberProductShrinkToBaerSum (F₁ F₂ : SquareZeroExtension.{w} A B M) :
    AlgHom.pullback (shrink F₁).π (shrink F₂).π →ₐ[A] (shrink (baerSum F₁ F₂)).Ring :=
  (shrinkAlgEquiv (baerSum F₁ F₂)).symm.toAlgHom.comp <| (baerSumMk F₁ F₂).comp <|
    AlgHom.pullbackLift F₁.π F₂.π
      ((shrinkAlgEquiv F₁).toAlgHom.comp (AlgHom.pullbackFst (shrink F₁).π (shrink F₂).π))
      ((shrinkAlgEquiv F₂).toAlgHom.comp (AlgHom.pullbackSnd (shrink F₁).π (shrink F₂).π))
      (by ext p; simpa using AlgHom.mem_pullback_iff.1 p.property)

private theorem fiberProductShrinkToBaerSum_apply (F₁ F₂ : SquareZeroExtension.{w} A B M)
    (p : AlgHom.pullback (shrink F₁).π (shrink F₂).π) :
    fiberProductShrinkToBaerSum F₁ F₂ p = (shrinkAlgEquiv (baerSum F₁ F₂)).symm (baerSumMk F₁ F₂
      ⟨(shrinkAlgEquiv F₁ p.val.1, shrinkAlgEquiv F₂ p.val.2),
        AlgHom.mem_pullback_iff.2 (by simpa using AlgHom.mem_pullback_iff.1 p.property)⟩) := by
  rw [fiberProductShrinkToBaerSum, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact congrArg _ (congrArg _ (Subtype.ext (by simp)))

/-- `generalExtensionClass` preserves Baer addition in any universe `w`. -/
@[simp, grind =] theorem generalExtensionClass_baerSum (F₁ F₂ : SquareZeroExtension.{w} A B M) :
    generalExtensionClass (baerSum F₁ F₂) =
      generalExtensionClass F₁ + generalExtensionClass F₂ := by
  rw [generalExtensionClass_def (baerSum F₁ F₂), generalExtensionClass_def F₁,
    generalExtensionClass_def F₂, ← extensionClass_baerSum, extensionClass_eq_extensionClass_iff]
  refine ⟨inv <| baerSumLift (fiberProductShrinkToBaerSum F₁ F₂)
    (fun p ↦ by simp [fiberProductShrinkToBaerSum_apply]) fun m n ↦ ?_⟩
  rw [fiberProductShrinkToBaerSum_apply, shrink_ι_apply (baerSum F₁ F₂)]
  refine congrArg (shrinkAlgEquiv (baerSum F₁ F₂)).symm ?_
  exact (congrArg (baerSumMk F₁ F₂) (Subtype.ext (Prod.ext (by simp) (by simp)))).trans
    (baerSumMk_ι_ι F₁ F₂ m n)

/-- `generalExtensionClass` commutes with negation in any universe `w`. -/
@[simp, grind =] theorem generalExtensionClass_neg (F : SquareZeroExtension.{w} A B M) :
    generalExtensionClass (neg F) = -generalExtensionClass F := by
  rw [generalExtensionClass_def F, ← extensionClass_neg, ← generalExtensionClass_eq_extensionClass]
  exact (generalExtensionClass_eq_of_algHom (F₁ := neg (shrink F)) (F₂ := neg F)
    (shrinkAlgEquiv F).toAlgHom (fun _ ↦ rfl) fun _ ↦ by simp).symm

section ZeroAndSplitting
variable [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M] [IsScalarTower A B M]
  [IsScalarTower A Bᵐᵒᵖ M]

/-- A square-zero extension in an arbitrary universe has zero class in `Exal A B M` if and only if
it admits an `A`-algebra splitting. -/
@[simp, grind =] theorem generalExtensionClass_eq_zero_iff (F : SquareZeroExtension.{w} A B M) :
    generalExtensionClass F = 0 ↔ Nonempty F.Splitting :=
  (extensionClass_eq_zero_iff (shrink F)).trans (shrinkSplittingEquiv F).nonempty_congr
end ZeroAndSplitting
end ShrinkAndGeneralClass

section PushoutGeneralClass
variable {A : Type u} {B : Type v} {M₀ : Type t₀} {M N : Type t} [CommRing A] [CommRing B]
  [Algebra A B] [AddCommGroup M₀] [Module B M₀] [AddCommGroup M] [Module B M]

/-- Cross-universe universal property of pushouts at the level of `generalExtensionClass`:
`generalExtensionClass (E.pushout f) = generalExtensionClass F` if and only if there is an
`A`-algebra homomorphism `E.Ring →ₐ[A] F.Ring` over `B` intertwining `f` on kernels. -/
theorem generalExtensionClass_pushout_eq_iff (E : SquareZeroExtension.{w₁} A B M₀)
    (f : M₀ →ₗ[B] M) (F : SquareZeroExtension.{w₂} A B M) :
    generalExtensionClass (E.pushout f) = generalExtensionClass F ↔
      ∃ g : E.Ring →ₐ[A] F.Ring, (∀ x, F.π (g x) = E.π x) ∧ (∀ m, g (E.ι m) = F.ι (f m)) := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hπ, hι⟩ ↦ ?_⟩
  · obtain ⟨φ, hπ, hι⟩ := generalExtensionClass_eq_iff.1 h
    exact ⟨φ.comp (E.toPushout f), fun x ↦ by simp [hπ], fun m ↦ by simp [hι]⟩
  · let eE : ULift.{w₂} E.Ring ≃ₐ[A] E.Ring := ULift.algEquiv
    let eEF : ULift.{w₂} (E.pushout f).Ring ≃ₐ[A] (E.pushout f).Ring := ULift.algEquiv
    let eF : ULift.{max w₁ t} F.Ring ≃ₐ[A] F.Ring := ULift.algEquiv
    have h₁ : generalExtensionClass ((ulift.{w₁, w₂} E).pushout f) =
        generalExtensionClass (ulift.{max w₁ t, w₂} (E.pushout f)) :=
      generalExtensionClass_eq_iff_nonempty_hom.2
        ⟨pushoutDesc _ (eEF.symm.toAlgHom.comp ((E.toPushout f).comp eE.toAlgHom))
          (fun x ↦ E.π_toPushout f x.down) (fun m ↦ ULift.ext (E.toPushout_ι f m))⟩
    have h₂ : generalExtensionClass ((ulift.{w₁, w₂} E).pushout f) =
        generalExtensionClass (ulift.{w₂, max w₁ t} F) :=
      generalExtensionClass_eq_iff_nonempty_hom.2
        ⟨pushoutDesc _ (eF.symm.toAlgHom.comp (g.comp eE.toAlgHom))
          (fun x ↦ hπ x.down) (fun m ↦ ULift.ext (hι m))⟩
    rw [← generalExtensionClass_ulift.{max w₁ t, w₂} (E.pushout f), ← h₁, h₂,
      generalExtensionClass_ulift]

/-- Pushing out `E : SquareZeroExtension.{w} A B M` along `β : M →ₗ[B] N` (with `M, N : Type t`)
commutes with `TauCeti.Exal.map β` via `generalExtensionClass`. -/
@[simp, grind =] theorem generalExtensionClass_pushout [AddCommGroup N] [Module B N]
    (E : SquareZeroExtension.{w} A B M) (β : M →ₗ[B] N) :
    generalExtensionClass (E.pushout β) = TauCeti.Exal.map β (generalExtensionClass E) := by
  rw [generalExtensionClass_def E, TauCeti.Exal.map_extensionClass,
    ← generalExtensionClass_eq_extensionClass]
  exact ((generalExtensionClass_pushout_eq_iff (shrink E) β (E.pushout β)).2
    ⟨(E.toPushout β).comp (shrinkAlgEquiv E).toAlgHom, fun x ↦ by simp, fun m ↦ by simp⟩).symm

/-- Cross-universe functoriality of `generalExtensionClass` on pushouts along `β ∘ₗ f` when
`M₀ : Type t₀` and `M, N : Type t`. -/
theorem generalExtensionClass_pushout_comp [AddCommGroup N] [Module B N]
    (E : SquareZeroExtension.{w} A B M₀) (f : M₀ →ₗ[B] M) (β : M →ₗ[B] N) :
    generalExtensionClass (E.pushout (β ∘ₗ f)) =
      TauCeti.Exal.map β (generalExtensionClass (E.pushout f)) := by
  rw [← generalExtensionClass_pushout (E.pushout f) β, generalExtensionClass_pushout_eq_iff]
  exact ⟨((E.pushout f).toPushout β).comp (E.toPushout f), fun x ↦ by simp, fun m ↦ by simp⟩

/-- Pushout along a sum of linear maps yields the sum of general extension classes. -/
@[simp, grind =] theorem generalExtensionClass_pushout_add (E : SquareZeroExtension.{w} A B M₀)
    (f g : M₀ →ₗ[B] M) :
    generalExtensionClass (E.pushout (f + g)) =
      generalExtensionClass (E.pushout f) + generalExtensionClass (E.pushout g) :=
  generalExtensionClass_baerSum (E.pushout f) (E.pushout g) ▸
    generalExtensionClass_eq_iff_nonempty_hom.2 ⟨pushoutAddHom E f g⟩

/-- Pushout along the negation of a linear map negates the general extension class. -/
@[simp, grind =] theorem generalExtensionClass_pushout_neg (E : SquareZeroExtension.{w} A B M₀)
    (f : M₀ →ₗ[B] M) :
    generalExtensionClass (E.pushout (-f)) = -generalExtensionClass (E.pushout f) :=
  generalExtensionClass_neg (E.pushout f) ▸
    generalExtensionClass_eq_iff_nonempty_hom.2 ⟨pushoutMapNegHom E f⟩

/-- Pushout along a scalar multiple `b • f` scales the general extension class by `b`. -/
@[simp, grind =] theorem generalExtensionClass_pushout_smul (E : SquareZeroExtension.{w} A B M₀)
    (b : B) (f : M₀ →ₗ[B] M) :
    generalExtensionClass (E.pushout (b • f)) = b • generalExtensionClass (E.pushout f) := by
  change generalExtensionClass (E.pushout (LinearMap.lsmul B M b ∘ₗ f)) = _
  rw [generalExtensionClass_pushout_comp, PaperLib.Exal.smul_def]

section PushoutLinearMap
variable [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M] [IsScalarTower A B M]
  [IsScalarTower A Bᵐᵒᵖ M]

/-- Pushing out along the zero linear map yields the trivial extension class `0`. -/
@[simp, grind =] theorem generalExtensionClass_pushout_zero (E : SquareZeroExtension.{w} A B M₀) :
    generalExtensionClass (E.pushout (0 : M₀ →ₗ[B] M)) = 0 :=
  (generalExtensionClass_eq_zero_iff (E.pushout (0 : M₀ →ₗ[B] M))).2 ⟨pushoutZeroSplitting E⟩

/-- For any `E : SquareZeroExtension.{w} A B M₀`, sending `f : M₀ →ₗ[B] M` to
`generalExtensionClass (E.pushout f)` is `B`-linear across independent universes `w, t₀, t`. -/
noncomputable def pushoutClassLinearMap (E : SquareZeroExtension.{w} A B M₀) :
    (M₀ →ₗ[B] M) →ₗ[B] Exal A B M where
  toFun f := generalExtensionClass (E.pushout f)
  map_add' := generalExtensionClass_pushout_add E
  map_smul' := generalExtensionClass_pushout_smul E

/-- Function-level unfolding of `PaperLib.SquareZeroExtension.pushoutClassLinearMap`. -/
theorem pushoutClassLinearMap_def (E : SquareZeroExtension.{w} A B M₀) :
    ⇑(pushoutClassLinearMap (M := M) E) = fun f ↦ generalExtensionClass (E.pushout f) := (rfl)

/-- Evaluation of `PaperLib.SquareZeroExtension.pushoutClassLinearMap` on `f : M₀ →ₗ[B] M`. -/
@[simp, grind =] theorem pushoutClassLinearMap_apply (E : SquareZeroExtension.{w} A B M₀)
    (f : M₀ →ₗ[B] M) :
    pushoutClassLinearMap E f = generalExtensionClass (E.pushout f) := (rfl)
end PushoutLinearMap
end PushoutGeneralClass
end SquareZeroExtension

/-! ### 2. First-order infinitesimal extension and naive cotangent classification -/

namespace Algebra.Extension
open _root_.Algebra.Extension TauCeti.SquareZeroExtension PaperLib.SquareZeroExtension

section InfinitesimalSquareZero
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The canonical first-order square-zero extension `0 → I / I² → P / I² → B → 0` associated to a
surjective `A`-algebra presentation `P : _root_.Algebra.Extension.{w} A B` with kernel `I = P.ker`.
-/
@[expose] noncomputable def infinitesimalSquareZero (P : _root_.Algebra.Extension.{w} A B) :
    SquareZeroExtension.{w} A B P.Cotangent where
  Ring := P.Ring ⧸ P.ker ^ 2
  π := IsScalarTower.toAlgHom A (P.Ring ⧸ P.ker ^ 2) B
  π_surjective := P.infinitesimal.algebraMap_surjective
  ι := (P.ker.cotangentToQuotientSquare.comp
    P.cotangentEquivCotangentKer.toLinearMap).toAddMonoidHom
  ι_injective :=
    P.ker.cotangentToQuotientSquare_injective.comp P.cotangentEquivCotangentKer.injective
  exact z := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change algebraMap P.Ring B p = 0 ↔
      ∃ c : P.Cotangent, P.ker.cotangentToQuotientSquare c.val = Ideal.Quotient.mk (P.ker ^ 2) p
    refine ⟨fun hp ↦ ⟨Cotangent.mk ⟨p, hp⟩, rfl⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Cotangent.mk_surjective c
    simpa using P.ker.sub_mem x.property
      (Ideal.pow_le_self two_ne_zero (Ideal.Quotient.eq.1 (hc : Ideal.Quotient.mk _ x.val = _)))
  mul_ι z c := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, rfl⟩ := Cotangent.mk_surjective c
    change Ideal.Quotient.mk (P.ker ^ 2) p * Ideal.Quotient.mk (P.ker ^ 2) x.val =
      P.ker.cotangentToQuotientSquare ((algebraMap P.Ring B p • Cotangent.mk x).val)
    rw [algebraMap_smul, ← map_smul Cotangent.mk p x]
    exact (map_mul (Ideal.Quotient.mk (P.ker ^ 2)) p x.val).symm

/-- Definitional unfolding of `(infinitesimalSquareZero P).π`. -/
theorem infinitesimalSquareZero_π_def (P : _root_.Algebra.Extension.{w} A B) :
    (infinitesimalSquareZero P).π = IsScalarTower.toAlgHom A (P.Ring ⧸ P.ker ^ 2) B := (rfl)

/-- Action of `(infinitesimalSquareZero P).π` on a residue class modulo `P.ker ^ 2`. -/
@[simp, grind =] theorem infinitesimalSquareZero_π_mk (P : _root_.Algebra.Extension.{w} A B)
    (p : P.Ring) :
    (infinitesimalSquareZero P).π (Ideal.Quotient.mk (P.ker ^ 2) p) = algebraMap P.Ring B p := (rfl)

/-- Definitional unfolding of `(infinitesimalSquareZero P).ι`. -/
theorem infinitesimalSquareZero_ι_def (P : _root_.Algebra.Extension.{w} A B) (c : P.Cotangent) :
    (infinitesimalSquareZero P).ι c = P.ker.cotangentToQuotientSquare c.val := (rfl)

/-- Action of `(infinitesimalSquareZero P).ι` on `Cotangent.mk x`. -/
@[simp, grind =] theorem infinitesimalSquareZero_ι_mk (P : _root_.Algebra.Extension.{w} A B)
    (x : P.ker) :
    (infinitesimalSquareZero P).ι (Cotangent.mk x) = Ideal.Quotient.mk (P.ker ^ 2) (x : P.Ring) :=
  (rfl)

private noncomputable def infinitesimalMapAlgHom {P : _root_.Algebra.Extension.{w₁} A B}
    {P' : _root_.Algebra.Extension.{w₂} A B} (f : P.Hom P') :
    (infinitesimalSquareZero P).Ring →ₐ[A] (infinitesimalSquareZero P').Ring :=
  Ideal.Quotient.liftₐ (P.ker ^ 2) ((Ideal.Quotient.mkₐ A (P'.ker ^ 2)).comp f.toAlgHom) <| by
    change P.ker ^ 2 ≤ RingHom.ker ((Ideal.Quotient.mkₐ A (P'.ker ^ 2)).comp f.toAlgHom).toRingHom
    rw [pow_two, Ideal.mul_le]; intro x hx y hy
    change Ideal.Quotient.mk (P'.ker ^ 2) (f.toAlgHom (x * y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, pow_two]
    have hmem {p : P.Ring} (hp : p ∈ P.ker) : f.toAlgHom p ∈ P'.ker := by
      simpa [RingHom.mem_ker] using
        (f.algebraMap_toRingHom p).trans (by simp [RingHom.mem_ker.1 hp])
    exact Ideal.mul_mem_mul (hmem hx) (hmem hy)

private theorem infinitesimalMapAlgHom_π {P : _root_.Algebra.Extension.{w₁} A B}
    {P' : _root_.Algebra.Extension.{w₂} A B} (f : P.Hom P')
    (z : (infinitesimalSquareZero P).Ring) :
    (infinitesimalSquareZero P').π (infinitesimalMapAlgHom f z) =
      (infinitesimalSquareZero P).π z := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z; exact f.algebraMap_toRingHom p

private theorem infinitesimalMapAlgHom_ι {P : _root_.Algebra.Extension.{w₁} A B}
    {P' : _root_.Algebra.Extension.{w₂} A B} (f : P.Hom P') (c : P.Cotangent) :
    infinitesimalMapAlgHom f ((infinitesimalSquareZero P).ι c) =
      (infinitesimalSquareZero P').ι (Cotangent.map f c) := by
  obtain ⟨x, rfl⟩ := Cotangent.mk_surjective c; rfl
end InfinitesimalSquareZero

section ClassifyingAndCotangentExact
variable {A : Type u} {B : Type v} {M : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

/-- Pre-composition `β ↦ β ∘ₗ P.cotangentComplex` along the naive cotangent map
`P.cotangentComplex : P.Cotangent →ₗ[B] P.CotangentSpace`. -/
noncomputable def cotangentComplexDual (P : _root_.Algebra.Extension.{w} A B) :
    (P.CotangentSpace →ₗ[B] M) →ₗ[B] (P.Cotangent →ₗ[B] M) :=
  LinearMap.lcomp B M P.cotangentComplex

/-- Definitional unfolding of `PaperLib.Algebra.Extension.cotangentComplexDual`. -/
theorem cotangentComplexDual_def (P : _root_.Algebra.Extension.{w} A B)
    (β : P.CotangentSpace →ₗ[B] M) :
    cotangentComplexDual P β = β ∘ₗ P.cotangentComplex := (rfl)

/-- Pointwise evaluation of `PaperLib.Algebra.Extension.cotangentComplexDual`. -/
@[simp, grind =] theorem cotangentComplexDual_apply (P : _root_.Algebra.Extension.{w} A B)
    (β : P.CotangentSpace →ₗ[B] M) (c : P.Cotangent) :
    cotangentComplexDual P β c = β (P.cotangentComplex c) := (rfl)

/-- Extension-of-scalars and Kähler universal-property isomorphism
`(P.CotangentSpace →ₗ[B] M) ≃ₗ[B] Derivation A P.Ring M`, sending `β` to
`p ↦ β (1 ⊗ₜ KaehlerDifferential.D A P.Ring p)`. -/
noncomputable def cotangentSpaceDualEquivDerivation (P : _root_.Algebra.Extension.{w} A B)
    [Module A M] [Module P.Ring M] [IsScalarTower P.Ring B M] [IsScalarTower A P.Ring M]
    [SMulCommClass A B M] :
    (P.CotangentSpace →ₗ[B] M) ≃ₗ[B] Derivation A P.Ring M :=
  (LinearMap.liftBaseChangeEquiv B).symm.trans
    { KaehlerDifferential.linearMapEquivDerivation A P.Ring with map_smul' := fun _ _ ↦ rfl }

/-- Function-level unfolding of `PaperLib.Algebra.Extension.cotangentSpaceDualEquivDerivation`. -/
theorem cotangentSpaceDualEquivDerivation_def (P : _root_.Algebra.Extension.{w} A B)
    [Module A M] [Module P.Ring M] [IsScalarTower P.Ring B M] [IsScalarTower A P.Ring M]
    [SMulCommClass A B M] (β : P.CotangentSpace →ₗ[B] M) :
    ⇑(cotangentSpaceDualEquivDerivation P β) =
      fun p ↦ β ((1 : B) ⊗ₜ[P.Ring] KaehlerDifferential.D A P.Ring p) := (rfl)

/-- Pointwise evaluation of `cotangentSpaceDualEquivDerivation P β` on `p : P.Ring`. -/
@[simp, grind =] theorem cotangentSpaceDualEquivDerivation_apply
    (P : _root_.Algebra.Extension.{w} A B) [Module A M] [Module P.Ring M] [IsScalarTower P.Ring B M]
    [IsScalarTower A P.Ring M] [SMulCommClass A B M] (β : P.CotangentSpace →ₗ[B] M) (p : P.Ring) :
    cotangentSpaceDualEquivDerivation P β p =
      β ((1 : B) ⊗ₜ[P.Ring] KaehlerDifferential.D A P.Ring p) := (rfl)

/-- Evaluation of `(cotangentSpaceDualEquivDerivation P).symm D` on a pure tensor `b ⊗ₜ ω`. -/
@[simp, grind =] theorem cotangentSpaceDualEquivDerivation_symm_tmul
    (P : _root_.Algebra.Extension.{w} A B) [Module A M] [Module P.Ring M] [IsScalarTower P.Ring B M]
    [IsScalarTower A P.Ring M] [SMulCommClass A B M]
    (D : Derivation A P.Ring M) (b : B) (ω : Ω[P.Ring⁄A]) :
    (cotangentSpaceDualEquivDerivation P).symm D (b ⊗ₜ[P.Ring] ω) =
      b • D.liftKaehlerDifferential ω := (rfl)

/-- When `P.Ring` is formally smooth over `A`, every square-zero extension `F` of `B` by `M` (in
any ring universe `w₂` and module universe `t`) arises up to isomorphism as a pushout of
`infinitesimalSquareZero P`. -/
theorem exists_pushout_infinitesimalSquareZero_eq (P : _root_.Algebra.Extension.{w₁} A B)
    [_root_.Algebra.FormallySmooth A P.Ring] (F : SquareZeroExtension.{w₂} A B M) :
    ∃ α : P.Cotangent →ₗ[B] M,
      generalExtensionClass ((infinitesimalSquareZero P).pushout α) =
        generalExtensionClass F := by
  let q : P.Ring →ₐ[A] B := IsScalarTower.toAlgHom A P.Ring B
  let qLift : P.Ring →ₐ[A] F.Ring :=
    _root_.Algebra.FormallySmooth.liftOfSurjective q F.π F.π_surjective ⟨2, F.sq_ker_π⟩
  have hπ_lift (p : P.Ring) : F.π (qLift p) = algebraMap P.Ring B p :=
    _root_.Algebra.FormallySmooth.liftOfSurjective_apply q F.π F.π_surjective ⟨2, F.sq_ker_π⟩ p
  have hker_sq : P.ker ^ 2 ≤ RingHom.ker qLift.toRingHom := by
    rw [pow_two, Ideal.mul_le]; intro x hx y hy
    have hx' : qLift x ∈ RingHom.ker (F.π : F.Ring →+* B) := by
      rw [RingHom.mem_ker, RingHom.coe_coe, hπ_lift]; exact hx
    have hy' : qLift y ∈ RingHom.ker (F.π : F.Ring →+* B) := by
      rw [RingHom.mem_ker, RingHom.coe_coe, hπ_lift]; exact hy
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, ← Ideal.mem_bot,
      ← F.sq_ker_π, pow_two]
    exact Ideal.mul_mem_mul hx' hy'
  let ψ : (infinitesimalSquareZero P).Ring →ₐ[A] F.Ring :=
    Ideal.Quotient.liftₐ (P.ker ^ 2) qLift hker_sq
  have hπψ (z : (infinitesimalSquareZero P).Ring) :
      F.π (ψ z) = (infinitesimalSquareZero P).π z := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z; exact hπ_lift p
  have hker_ι (c : P.Cotangent) : F.π (ψ ((infinitesimalSquareZero P).ι c)) = 0 := by
    rw [hπψ, (infinitesimalSquareZero P).π_ι]
  let αFun (c : P.Cotangent) : M := ((F.exact _).1 (hker_ι c)).choose
  have hα (c : P.Cotangent) : F.ι (αFun c) = ψ ((infinitesimalSquareZero P).ι c) :=
    ((F.exact _).1 (hker_ι c)).choose_spec
  let α : P.Cotangent →ₗ[B] M :=
    { toFun := αFun
      map_add' := fun c₁ c₂ ↦ F.ι_injective (by rw [map_add, hα, hα, hα, map_add, map_add])
      map_smul' := fun b c ↦ by
        obtain ⟨p, rfl⟩ := P.algebraMap_surjective b; apply F.ι_injective
        let z : (infinitesimalSquareZero P).Ring := Ideal.Quotient.mk (P.ker ^ 2) p
        have hmul : (infinitesimalSquareZero P).ι (algebraMap P.Ring B p • c) =
            z * (infinitesimalSquareZero P).ι c := ((infinitesimalSquareZero P).mul_ι z c).symm
        rw [RingHom.id_apply, hα, hmul, map_mul, ← hα, F.mul_ι, hπψ]; rfl }
  exact ⟨α, (generalExtensionClass_pushout_eq_iff _ α F).2 ⟨ψ, hπψ, fun c ↦ (hα c).symm⟩⟩

section WithBimodule
variable [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M] [IsScalarTower A B M]
  [IsScalarTower A Bᵐᵒᵖ M]

/-- The `B`-linear classifying homomorphism
`Φ_P : (P.Cotangent →ₗ[B] M) →ₗ[B] Exal A B M`, `α ↦ [α_*(P / I²)]`. -/
noncomputable def exalClassifyingMap (P : _root_.Algebra.Extension.{w} A B) :
    (P.Cotangent →ₗ[B] M) →ₗ[B] Exal A B M :=
  pushoutClassLinearMap (infinitesimalSquareZero P)

/-- Function-level unfolding of `PaperLib.Algebra.Extension.exalClassifyingMap`. -/
theorem exalClassifyingMap_def (P : _root_.Algebra.Extension.{w} A B) :
    ⇑(exalClassifyingMap (M := M) P) =
      fun α ↦ generalExtensionClass ((infinitesimalSquareZero P).pushout α) := (rfl)

/-- Evaluation of `PaperLib.Algebra.Extension.exalClassifyingMap` on `α : P.Cotangent →ₗ[B] M`. -/
@[simp, grind =] theorem exalClassifyingMap_apply (P : _root_.Algebra.Extension.{w} A B)
    (α : P.Cotangent →ₗ[B] M) :
    exalClassifyingMap P α = generalExtensionClass ((infinitesimalSquareZero P).pushout α) := (rfl)

/-- Compatibility of `exalClassifyingMap` with morphisms of `_root_.Algebra.Extension` across
arbitrary universes. -/
@[grind =] theorem exalClassifyingMap_comp_cotangentMap {P : _root_.Algebra.Extension.{w₁} A B}
    {P' : _root_.Algebra.Extension.{w₂} A B} (f : P.Hom P') (α' : P'.Cotangent →ₗ[B] M) :
    exalClassifyingMap P (α' ∘ₗ Cotangent.map f) = exalClassifyingMap P' α' := by
  rw [exalClassifyingMap_apply, exalClassifyingMap_apply, generalExtensionClass_pushout_eq_iff]
  exact ⟨((infinitesimalSquareZero P').toPushout α').comp (infinitesimalMapAlgHom f),
    fun z ↦ by simp [infinitesimalMapAlgHom_π], fun c ↦ by simp [infinitesimalMapAlgHom_ι]⟩

/-- Unconditional kernel formula for `exalClassifyingMap`: without any smoothness hypothesis on
`P.Ring`, `exalClassifyingMap P α = 0` if and only if `α` extends across `P.cotangentComplex`. -/
theorem exalClassifyingMap_eq_zero_iff (P : _root_.Algebra.Extension.{w} A B)
    (α : P.Cotangent →ₗ[B] M) :
    exalClassifyingMap P α = 0 ↔ α ∈ LinearMap.range (cotangentComplexDual (M := M) P) := by
  let _ : Module P.Ring M := Module.compHom M (algebraMap P.Ring B)
  have hsmul (p : P.Ring) (m : M) : p • m = algebraMap P.Ring B p • m := rfl
  have _ : IsScalarTower P.Ring B M :=
    ⟨fun p b m ↦ by rw [_root_.Algebra.smul_def, hsmul, mul_smul]⟩
  have _ : IsScalarTower A P.Ring M := ⟨fun a p m ↦ by
    rw [hsmul, hsmul, _root_.Algebra.smul_def, map_mul, mul_smul,
      ← IsScalarTower.algebraMap_apply A P.Ring B, algebraMap_smul]⟩
  have _ : SMulCommClass A B M := ⟨fun a b m ↦ by
    rw [← algebraMap_smul B a, ← algebraMap_smul B a, smul_smul, mul_comm, smul_smul]⟩
  rw [exalClassifyingMap_apply, ← extensionClass_squareZero A B M,
    ← generalExtensionClass_eq_extensionClass, generalExtensionClass_pushout_eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ψ, hπ, hι⟩
    let ψHat : P.Ring →ₐ[A] TrivSqZeroExt B M := ψ.comp (Ideal.Quotient.mkₐ A (P.ker ^ 2))
    have hfst (p : P.Ring) : (ψHat p).fst = algebraMap P.Ring B p := hπ (Ideal.Quotient.mk _ p)
    let D : Derivation A P.Ring M := Derivation.mk'
      { toFun p := (ψHat p).snd, map_add' := fun _ _ ↦ by simp [map_add],
        map_smul' := fun _ _ ↦ by simp [map_smul] }
      fun p₁ p₂ ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hfst,
        IsCentralScalar.op_smul_eq_smul, hsmul]
    refine ⟨(cotangentSpaceDualEquivDerivation P).symm D, LinearMap.ext fun c ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Cotangent.mk_surjective c
    have hx : ψHat x.val = inr (α (Cotangent.mk x)) := hι (Cotangent.mk x)
    simp [D, ψHat, hx]
  · rintro ⟨β, rfl⟩
    let D : Derivation A P.Ring M := cotangentSpaceDualEquivDerivation P β
    let ψHat : P.Ring →ₐ[A] TrivSqZeroExt B M :=
      { toFun p := inl (algebraMap P.Ring B p) + inr (D p), map_one' := by simp,
        map_mul' := fun p₁ p₂ ↦ by
          ext; · simp
          · simp only [map_mul, Derivation.leibniz, inr_add, fst_add, fst_inl, fst_inr, add_zero,
              snd_mul, snd_add, snd_inl, snd_inr, zero_add, IsCentralScalar.op_smul_eq_smul, hsmul]
        map_zero' := by simp, map_add' := fun _ _ ↦ by simp only [map_add, inl_add, inr_add]; abel,
        commutes' := fun a ↦ by
          rw [← IsScalarTower.algebraMap_apply A P.Ring B, Derivation.map_algebraMap, inr_zero,
            add_zero]; rfl }
    have hker : P.ker ^ 2 ≤ RingHom.ker ψHat.toRingHom := by
      rw [pow_two, Ideal.mul_le]; intro x hx y hy
      have hx' : algebraMap P.Ring B x = 0 := hx; have hy' : algebraMap P.Ring B y = 0 := hy
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul]
      simp [ψHat, hx', hy']
    refine ⟨Ideal.Quotient.liftₐ (P.ker ^ 2) ψHat hker, fun z ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      change (ψHat p).fst = algebraMap P.Ring B p; simp [ψHat]
    · obtain ⟨x, rfl⟩ := Cotangent.mk_surjective c
      have hx' : algebraMap P.Ring B x.val = 0 := x.property
      change ψHat x.val = inr (β (P.cotangentComplex (Cotangent.mk x))); simp [ψHat, D, hx']

/-- Without any smoothness assumption on `P.Ring`, `ker(Φ_P) = im(d_{P/A}^*)`. -/
theorem ker_exalClassifyingMap (P : _root_.Algebra.Extension.{w} A B) :
    LinearMap.ker (exalClassifyingMap (M := M) P) =
      LinearMap.range (cotangentComplexDual (M := M) P) :=
  Submodule.ext (exalClassifyingMap_eq_zero_iff P)

/-- Unconditional exactness of `Hom_B(B ⊗_P Ω_{P/A}, M) → Hom_B(I / I², M) → Exal_A(B, M)`. -/
theorem exact_cotangentComplexDual_exalClassifyingMap (P : _root_.Algebra.Extension.{w} A B) :
    Function.Exact (cotangentComplexDual (M := M) P) (exalClassifyingMap (M := M) P) :=
  LinearMap.exact_iff.2 (ker_exalClassifyingMap P)

/-- Whenever `P.Ring` is formally smooth over `A`, `exalClassifyingMap P` is surjective. -/
theorem exalClassifyingMap_surjective (P : _root_.Algebra.Extension.{w} A B)
    [_root_.Algebra.FormallySmooth A P.Ring] :
    Function.Surjective (exalClassifyingMap (M := M) P) := fun x ↦
  TauCeti.Exal.ind (fun E ↦ let ⟨α, hα⟩ := exists_pushout_infinitesimalSquareZero_eq P E
    ⟨α, hα.trans (generalExtensionClass_eq_extensionClass E)⟩) x

/-- Canonical `B`-linear isomorphism `coker(d_{P/A}^*) ≃ₗ[B] Exal A B M` for any presentation
`P : _root_.Algebra.Extension.{w} A B` with `[_root_.Algebra.FormallySmooth A P.Ring]`. -/
noncomputable def cokerCotangentComplexDualEquivExal (P : _root_.Algebra.Extension.{w} A B)
    [_root_.Algebra.FormallySmooth A P.Ring] :
    ((P.Cotangent →ₗ[B] M) ⧸ LinearMap.range (cotangentComplexDual (M := M) P)) ≃ₗ[B]
      Exal A B M :=
  (Submodule.quotEquivOfEq _ _ (ker_exalClassifyingMap P).symm).trans
    ((exalClassifyingMap P).quotKerEquivOfSurjective (exalClassifyingMap_surjective P))

/-- Underlying linear map of `cokerCotangentComplexDualEquivExal P` via `Submodule.liftQ`. -/
theorem cokerCotangentComplexDualEquivExal_def (P : _root_.Algebra.Extension.{w} A B)
    [_root_.Algebra.FormallySmooth A P.Ring] :
    (cokerCotangentComplexDualEquivExal (M := M) P).toLinearMap =
      Submodule.liftQ (LinearMap.range (cotangentComplexDual (M := M) P))
        (exalClassifyingMap P) (ker_exalClassifyingMap P).ge := by ext α; rfl

/-- Action of `cokerCotangentComplexDualEquivExal P` on `Submodule.Quotient.mk α`. -/
@[simp, grind =] theorem cokerCotangentComplexDualEquivExal_mk
    (P : _root_.Algebra.Extension.{w} A B) [_root_.Algebra.FormallySmooth A P.Ring]
    (α : P.Cotangent →ₗ[B] M) :
    cokerCotangentComplexDualEquivExal P (Submodule.Quotient.mk α) = exalClassifyingMap P α :=
  (rfl)
end WithBimodule
end ClassifyingAndCotangentExact

section SplittingRetraction
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- Unconditional splitting criterion for `P / I² → B`: without any smoothness hypothesis on
`P.Ring`, `infinitesimalSquareZero P` splits over `A` if and only if the naive cotangent map
`P.cotangentComplex : I / I² →ₗ[B] B ⊗_P Ω_{P/A}` admits a `B`-linear retraction. -/
theorem nonempty_splitting_infinitesimalSquareZero_iff (P : _root_.Algebra.Extension.{w} A B) :
    Nonempty (infinitesimalSquareZero P).Splitting ↔
      ∃ ρ : P.CotangentSpace →ₗ[B] P.Cotangent, ρ ∘ₗ P.cotangentComplex = LinearMap.id := by
  let _ : Module Bᵐᵒᵖ P.Cotangent := PaperLib.SquareZeroExtension.symmModuleOp B P.Cotangent
  have _ : IsCentralScalar B P.Cotangent :=
    PaperLib.SquareZeroExtension.isCentralScalar_symmModuleOp B P.Cotangent
  have _ : IsScalarTower A Bᵐᵒᵖ P.Cotangent :=
    PaperLib.SquareZeroExtension.isScalarTower_symmModuleOp A B P.Cotangent
  let idCot : P.Cotangent →ₗ[B] P.Cotangent := LinearMap.id
  have hid : generalExtensionClass ((infinitesimalSquareZero P).pushout idCot) =
      generalExtensionClass (infinitesimalSquareZero P) :=
    (generalExtensionClass_pushout_eq_iff _ _ _).2
      ⟨AlgHom.id A (infinitesimalSquareZero P).Ring, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← generalExtensionClass_eq_zero_iff (infinitesimalSquareZero P), ← hid,
    ← exalClassifyingMap_apply, exalClassifyingMap_eq_zero_iff]; rfl
end SplittingRetraction
end Algebra.Extension

namespace Algebra.Generators
open PaperLib.Algebra.Extension

variable {A : Type u} {B : Type v} {ι : Type w} {M : Type t} [CommRing A] [CommRing B]
  [Algebra A B] [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

/-- For every polynomial presentation `G : _root_.Algebra.Generators A B ι`, the classifying map
`exalClassifyingMap G.toExtension` onto `Exal A B M` is surjective. -/
theorem exalClassifyingMap_surjective (G : _root_.Algebra.Generators A B ι) :
    Function.Surjective (exalClassifyingMap (M := M) G.toExtension) :=
  have _ : _root_.Algebra.FormallySmooth A G.toExtension.Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial ι A))
  PaperLib.Algebra.Extension.exalClassifyingMap_surjective G.toExtension

/-- Canonical `B`-linear isomorphism `coker(d_{A[X]/A}^*) ≃ₗ[B] Exal A B M` associated to any
polynomial presentation `G : _root_.Algebra.Generators A B ι`. -/
noncomputable def cokerCotangentComplexDualEquivExal (G : _root_.Algebra.Generators A B ι) :
    ((G.toExtension.Cotangent →ₗ[B] M) ⧸
        LinearMap.range (cotangentComplexDual (M := M) G.toExtension)) ≃ₗ[B] Exal A B M :=
  have _ : _root_.Algebra.FormallySmooth A G.toExtension.Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial ι A))
  PaperLib.Algebra.Extension.cokerCotangentComplexDualEquivExal G.toExtension

/-- Action of `cokerCotangentComplexDualEquivExal G` on `Submodule.Quotient.mk α`. -/
@[simp, grind =] theorem cokerCotangentComplexDualEquivExal_mk
    (G : _root_.Algebra.Generators A B ι) (α : G.toExtension.Cotangent →ₗ[B] M) :
    cokerCotangentComplexDualEquivExal G (Submodule.Quotient.mk α) =
      exalClassifyingMap G.toExtension α := (rfl)
end Algebra.Generators

/-! ### 3. Cotangent homology evaluation and universal coefficients -/

namespace Exal
open _root_.Algebra PaperLib.Algebra.Extension PaperLib.SquareZeroExtension
open TauCeti.SquareZeroExtension TauCeti.Exal
section ToHomH1Cotangent

variable {A : Type u} {B : Type v} {M N : Type t} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [Module A M]
  [IsScalarTower A B M] [IsScalarTower A Bᵐᵒᵖ M]

private noncomputable def fromGeneratorsSelf (P : _root_.Algebra.Extension.{w} A B) :
    (Generators.self A B).toExtension.Hom P :=
  _root_.Algebra.Extension.Hom.ofAlgHom (MvPolynomial.aeval P.σ) <|
    MvPolynomial.algHom_ext fun b ↦ by
      change algebraMap P.Ring B (MvPolynomial.aeval P.σ (MvPolynomial.X b)) =
        algebraMap (Generators.self A B).Ring B (MvPolynomial.X b); simp

/-- Canonical presentation-independent `B`-linear evaluation homomorphism
`Ψ : Exal A B M →ₗ[B] (_root_.Algebra.H1Cotangent A B →ₗ[B] M)`, sending `[α_*(P / I²)]` to the
restriction of `α` to `H₁(L_{B/A})`. -/
noncomputable def toHomH1Cotangent : Exal A B M →ₗ[B] (_root_.Algebra.H1Cotangent A B →ₗ[B] M) :=
  have _ : _root_.Algebra.FormallySmooth A (Generators.self A B).toExtension.Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial B A))
  Submodule.liftQ _ (LinearMap.lcomp B M (Generators.self A B).toExtension.h1Cotangentι)
    (by
      rintro _ ⟨β, rfl⟩; ext x
      change β ((Generators.self A B).toExtension.cotangentComplex x.val) = 0
      rw [x.property]; exact β.map_zero) ∘ₗ
    (cokerCotangentComplexDualEquivExal (M := M) (Generators.self A B).toExtension).symm.toLinearMap

/-- Evaluating `toHomH1Cotangent` on `exalClassifyingMap (Generators.self A B).toExtension α`
restricts `α` to `_root_.Algebra.H1Cotangent A B`. -/
@[grind =] theorem toHomH1Cotangent_generatorsSelf_exalClassifyingMap
    (α : (Generators.self A B).toExtension.Cotangent →ₗ[B] M) :
    toHomH1Cotangent (exalClassifyingMap (Generators.self A B).toExtension α) =
      α ∘ₗ (Generators.self A B).toExtension.h1Cotangentι := by
  have _ : _root_.Algebra.FormallySmooth A (Generators.self A B).toExtension.Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial B A))
  have hsymm : (cokerCotangentComplexDualEquivExal (Generators.self A B).toExtension).symm
      (exalClassifyingMap (Generators.self A B).toExtension α) = Submodule.Quotient.mk α :=
    (cokerCotangentComplexDualEquivExal (Generators.self A B).toExtension).symm_apply_eq.2 rfl
  simp only [toHomH1Cotangent, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
    Submodule.liftQ_apply]; rfl

/-- Presentation-independence of `toHomH1Cotangent`: on any formally smooth presentation
`P : _root_.Algebra.Extension.{w} A B` (in any universe `w`),
`toHomH1Cotangent (exalClassifyingMap P α)` restricts `α` along `P.h1Cotangentι` and
`P.equivH1CotangentOfFormallySmooth.symm`. -/
@[grind =] theorem toHomH1Cotangent_exalClassifyingMap (P : _root_.Algebra.Extension.{w} A B)
    [_root_.Algebra.FormallySmooth A P.Ring] (α : P.Cotangent →ₗ[B] M) :
    toHomH1Cotangent (exalClassifyingMap P α) =
      α ∘ₗ P.h1Cotangentι ∘ₗ P.equivH1CotangentOfFormallySmooth.symm.toLinearMap := by
  have _ : _root_.Algebra.FormallySmooth A (Generators.self A B).toExtension.Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial B A))
  let u := fromGeneratorsSelf P
  rw [← exalClassifyingMap_comp_cotangentMap u α,
    toHomH1Cotangent_generatorsSelf_exalClassifyingMap, LinearMap.comp_assoc,
    show _root_.Algebra.Extension.Cotangent.map u ∘ₗ (Generators.self A B).toExtension.h1Cotangentι
      = P.h1Cotangentι ∘ₗ _root_.Algebra.Extension.H1Cotangent.map u from
        _root_.Algebra.Extension.Cotangent.map_comp_h1Cotangentι u,
    ← _root_.Algebra.Extension.H1Cotangent.equivOfFormallySmooth_toLinearMap u,
    ← LinearMap.comp_assoc]; rfl

/-- Evaluation of `toHomH1Cotangent` on the pushout of `infinitesimalSquareZero P` along `α`. -/
@[simp, grind =] theorem toHomH1Cotangent_pushout_infinitesimalSquareZero
    (P : _root_.Algebra.Extension.{w} A B) [_root_.Algebra.FormallySmooth A P.Ring]
    (α : P.Cotangent →ₗ[B] M) :
    toHomH1Cotangent (generalExtensionClass ((infinitesimalSquareZero P).pushout α)) =
      α ∘ₗ P.h1Cotangentι ∘ₗ P.equivH1CotangentOfFormallySmooth.symm.toLinearMap :=
  toHomH1Cotangent_exalClassifyingMap P α

/-- Presentation-independence of `toHomH1Cotangent` specialized to any polynomial presentation
`G : _root_.Algebra.Generators A B ι`. -/
theorem toHomH1Cotangent_generators_exalClassifyingMap {ι : Type w}
    (G : _root_.Algebra.Generators A B ι) (α : G.toExtension.Cotangent →ₗ[B] M) :
    toHomH1Cotangent (exalClassifyingMap G.toExtension α) =
      α ∘ₗ G.toExtension.h1Cotangentι ∘ₗ G.equivH1Cotangent.symm.toLinearMap := by
  have _ : _root_.Algebra.FormallySmooth A G.toExtension.Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial ι A))
  have _ : _root_.Algebra.FormallySmooth A (Generators.self A B).toExtension.Ring :=
    inferInstanceAs (_root_.Algebra.FormallySmooth A (MvPolynomial B A))
  rw [toHomH1Cotangent_exalClassifyingMap]; congr 2
  exact _root_.Algebra.Extension.H1Cotangent.equivOfFormallySmooth_toLinearMap
    (Generators.defaultHom (Generators.self A B) G).toExtensionHom

/-- Naturality of `PaperLib.Exal.toHomH1Cotangent` with respect to `TauCeti.Exal.map f`. -/
@[simp, grind =] theorem toHomH1Cotangent_map [AddCommGroup N] [Module B N] [Module Bᵐᵒᵖ N]
    [IsCentralScalar B N] [Module A N] [IsScalarTower A B N] [IsScalarTower A Bᵐᵒᵖ N]
    (f : M →ₗ[B] N) (x : Exal A B M) :
    toHomH1Cotangent (TauCeti.Exal.map f x) = f ∘ₗ toHomH1Cotangent x := by
  obtain ⟨α, rfl⟩ := PaperLib.Algebra.Generators.exalClassifyingMap_surjective
    (Generators.self A B) x
  have hf : TauCeti.Exal.map f (exalClassifyingMap (Generators.self A B).toExtension α) =
      exalClassifyingMap (Generators.self A B).toExtension (f ∘ₗ α) := by
    rw [exalClassifyingMap_apply, exalClassifyingMap_apply, ← generalExtensionClass_pushout_comp]
  rw [hf, toHomH1Cotangent_generatorsSelf_exalClassifyingMap,
    toHomH1Cotangent_generatorsSelf_exalClassifyingMap, LinearMap.comp_assoc]

/-- Universal coefficient theorem for `Exal`: whenever `Ω[B⁄A]` is projective as a `B`-module,
`toHomH1Cotangent : Exal A B M →ₗ[B] (_root_.Algebra.H1Cotangent A B →ₗ[B] M)` is bijective. -/
theorem bijective_toHomH1Cotangent_of_projective [Module.Projective B Ω[B⁄A]] :
    Function.Bijective (toHomH1Cotangent (A := A) (B := B) (M := M)) := by
  let G := (Generators.self A B).toExtension
  let K : Submodule B G.CotangentSpace := LinearMap.range G.cotangentComplex
  have hker_eq : LinearMap.ker G.toKaehler = K :=
    LinearMap.exact_iff.1 G.exact_cotangentComplex_toKaehler
  obtain ⟨σΩ, hσΩ⟩ :=
    Module.projective_lifting_property G.toKaehler LinearMap.id G.toKaehler_surjective
  let ρ₁ : G.CotangentSpace →ₗ[B] K := (LinearMap.id - σΩ ∘ₗ G.toKaehler).codRestrict K fun v ↦ by
    rw [← hker_eq, LinearMap.mem_ker]
    exact (G.toKaehler.map_sub v (σΩ (G.toKaehler v))).trans
      (sub_eq_zero.2 (LinearMap.congr_fun hσΩ (G.toKaehler v)).symm)
  have hρ₁ : ρ₁ ∘ₗ K.subtype = LinearMap.id := by
    ext ⟨v, hv⟩; simp [ρ₁, LinearMap.mem_ker.1 (hker_eq.symm ▸ hv)]
  have _ : Module.Projective B K := Module.Projective.of_split K.subtype ρ₁ hρ₁
  obtain ⟨σK, hσK⟩ := Module.projective_lifting_property G.cotangentComplex.rangeRestrict
    LinearMap.id G.cotangentComplex.surjective_rangeRestrict
  let ρ₂ : G.Cotangent →ₗ[B] _root_.Algebra.H1Cotangent A B :=
    (LinearMap.id - σK ∘ₗ G.cotangentComplex.rangeRestrict).codRestrict
      (LinearMap.ker G.cotangentComplex) fun c ↦ by
        have hc : G.cotangentComplex (σK (G.cotangentComplex.rangeRestrict c)) =
            G.cotangentComplex c :=
          congrArg Subtype.val (LinearMap.congr_fun hσK (G.cotangentComplex.rangeRestrict c))
        rw [LinearMap.mem_ker]; simpa using sub_eq_zero.2 hc.symm
  have hρ₂ : ρ₂ ∘ₗ G.h1Cotangentι = LinearMap.id := by
    ext z
    have hz : G.cotangentComplex.rangeRestrict (G.h1Cotangentι z) = 0 := Subtype.ext z.property
    change (G.h1Cotangentι z - σK (G.cotangentComplex.rangeRestrict (G.h1Cotangentι z))).val =
      (G.h1Cotangentι z).val
    rw [hz, σK.map_zero, sub_zero]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun γ ↦ ?_⟩
  · obtain ⟨α, rfl⟩ := PaperLib.Algebra.Generators.exalClassifyingMap_surjective
      (Generators.self A B) x
    rw [toHomH1Cotangent_generatorsSelf_exalClassifyingMap] at hx
    refine (exalClassifyingMap_eq_zero_iff G α).2 ⟨α ∘ₗ σK ∘ₗ ρ₁, LinearMap.ext fun c ↦ ?_⟩
    have hc₁ : ρ₁ (G.cotangentComplex c) = G.cotangentComplex.rangeRestrict c :=
      LinearMap.congr_fun hρ₁ (G.cotangentComplex.rangeRestrict c)
    have hc₂ : α (c - σK (G.cotangentComplex.rangeRestrict c)) = 0 := LinearMap.congr_fun hx (ρ₂ c)
    rw [α.map_sub, sub_eq_zero] at hc₂
    rw [cotangentComplexDual_apply, LinearMap.comp_apply, LinearMap.comp_apply, hc₁, hc₂.symm]
  · exact ⟨exalClassifyingMap G (γ ∘ₗ ρ₂), by
      rw [toHomH1Cotangent_generatorsSelf_exalClassifyingMap, LinearMap.comp_assoc, hρ₂,
        LinearMap.comp_id]⟩

/-- Universal coefficient isomorphism `Exal A B M ≃ₗ[B] (_root_.Algebra.H1Cotangent A B →ₗ[B] M)`
when `Ω[B⁄A]` is projective as a `B`-module. -/
noncomputable def equivHomH1CotangentOfProjective [Module.Projective B Ω[B⁄A]] :
    Exal A B M ≃ₗ[B] (_root_.Algebra.H1Cotangent A B →ₗ[B] M) :=
  LinearEquiv.ofBijective toHomH1Cotangent bijective_toHomH1Cotangent_of_projective

/-- Underlying linear map of `PaperLib.Exal.equivHomH1CotangentOfProjective`. -/
theorem equivHomH1CotangentOfProjective_def [Module.Projective B Ω[B⁄A]] :
    (equivHomH1CotangentOfProjective (A := A) (B := B) (M := M)).toLinearMap = toHomH1Cotangent :=
  (rfl)

/-- Forward evaluation of `PaperLib.Exal.equivHomH1CotangentOfProjective` as
`toHomH1Cotangent`. -/
@[simp, grind =] theorem equivHomH1CotangentOfProjective_apply [Module.Projective B Ω[B⁄A]]
    (x : Exal A B M) : equivHomH1CotangentOfProjective x = toHomH1Cotangent x := (rfl)

/-- `toHomH1Cotangent` right-inverts `equivHomH1CotangentOfProjective.symm`. -/
@[simp, grind =] theorem toHomH1Cotangent_equivHomH1CotangentOfProjective_symm
    [Module.Projective B Ω[B⁄A]] (γ : _root_.Algebra.H1Cotangent A B →ₗ[B] M) :
    toHomH1Cotangent (equivHomH1CotangentOfProjective.symm γ) = γ :=
  equivHomH1CotangentOfProjective.apply_symm_apply γ

/-- Equivalence characterization of `equivHomH1CotangentOfProjective.symm γ = x`. -/
theorem equivHomH1CotangentOfProjective_symm_eq_iff [Module.Projective B Ω[B⁄A]]
    (γ : _root_.Algebra.H1Cotangent A B →ₗ[B] M) (x : Exal A B M) :
    equivHomH1CotangentOfProjective.symm γ = x ↔ toHomH1Cotangent x = γ :=
  equivHomH1CotangentOfProjective.symm_apply_eq.trans eq_comm

/-- When `B` is formally unramified over `A`, `Ω[B⁄A] = 0` is projective over `B`, so
`toHomH1Cotangent` is bijective. -/
theorem bijective_toHomH1Cotangent_of_formallyUnramified [_root_.Algebra.FormallyUnramified A B] :
    Function.Bijective (toHomH1Cotangent (A := A) (B := B) (M := M)) :=
  have _ : Module.Projective B Ω[B⁄A] :=
    Module.Projective.of_split (0 : Ω[B⁄A] →ₗ[B] B) 0 (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  bijective_toHomH1Cotangent_of_projective

/-- Canonical `B`-linear isomorphism `Exal A B M ≃ₗ[B] (_root_.Algebra.H1Cotangent A B →ₗ[B] M)`
when `B` is formally unramified over `A`. -/
noncomputable def equivHomH1CotangentOfFormallyUnramified [_root_.Algebra.FormallyUnramified A B] :
    Exal A B M ≃ₗ[B] (_root_.Algebra.H1Cotangent A B →ₗ[B] M) :=
  LinearEquiv.ofBijective toHomH1Cotangent bijective_toHomH1Cotangent_of_formallyUnramified

/-- Underlying linear map of `PaperLib.Exal.equivHomH1CotangentOfFormallyUnramified`. -/
theorem equivHomH1CotangentOfFormallyUnramified_def [_root_.Algebra.FormallyUnramified A B] :
    (equivHomH1CotangentOfFormallyUnramified (A := A) (B := B) (M := M)).toLinearMap =
      toHomH1Cotangent := (rfl)

/-- Forward evaluation of `PaperLib.Exal.equivHomH1CotangentOfFormallyUnramified` as
`toHomH1Cotangent`. -/
@[simp, grind =] theorem equivHomH1CotangentOfFormallyUnramified_apply
    [_root_.Algebra.FormallyUnramified A B] (x : Exal A B M) :
    equivHomH1CotangentOfFormallyUnramified x = toHomH1Cotangent x := (rfl)

/-- `toHomH1Cotangent` right-inverts `equivHomH1CotangentOfFormallyUnramified.symm`. -/
@[simp, grind =] theorem toHomH1Cotangent_equivHomH1CotangentOfFormallyUnramified_symm
    [_root_.Algebra.FormallyUnramified A B] (γ : _root_.Algebra.H1Cotangent A B →ₗ[B] M) :
    toHomH1Cotangent (equivHomH1CotangentOfFormallyUnramified.symm γ) = γ :=
  equivHomH1CotangentOfFormallyUnramified.apply_symm_apply γ
end ToHomH1Cotangent
end Exal
end PaperLib
