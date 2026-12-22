module

public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.RingTheory.Kaehler.JacobiZariski

/-!
# Jacobi--Zariski Split Exactness and Formal Smoothness in Algebra Towers

For a scalar tower `R → S → T` of commutative rings, the Jacobi--Zariski exact sequence relates
`Algebra.H1Cotangent` and the modules of Kähler differentials:
`H₁(L_{T/R}) → H₁(L_{T/S}) → T ⊗[S] Ω[S⁄R] → Ω[T⁄R] → Ω[T⁄S] → 0`.
This module proves injectivity and split short-exactness of the first fundamental sequence when `T`
is formally smooth over `S`, establishes the unconditional converse `Algebra.FormallySmooth S T`
from `Algebra.FormallySmooth R T` together with a `T`-linear retraction of
`KaehlerDifferential.mapBaseChange R S T` (requiring no smoothness or flatness assumption on `S`
over `R`), deduces the tower equivalence when `S` is formally smooth over `R`, and provides
nontrivial polynomial and quotient witnesses over `ℤ`.

## Main declarations

- `KaehlerDifferential.mapBaseChange_injective_of_subsingleton_h1Cotangent`,
  `KaehlerDifferential.mapBaseChange_injective_of_formallySmooth`: injectivity of
  `T ⊗[S] Ω[S⁄R] →ₗ[T] Ω[T⁄R]` when `H₁(L_{T/S}) = 0` or `Algebra.FormallySmooth S T`.
- `KaehlerDifferential.exists_retraction_mapBaseChange_of_formallySmooth`,
  `KaehlerDifferential.retractionMapBaseChangeOfFormallySmooth`,
  `KaehlerDifferential.equivProdOfFormallySmooth`: `T`-linear left inverse and direct-sum
  isomorphism `Ω[T⁄R] ≃ₗ[T] (T ⊗[S] Ω[S⁄R]) × Ω[T⁄S]` when `Algebra.FormallySmooth S T`.
- `Algebra.FormallySmooth.of_formallySmooth_of_retraction_mapBaseChange`,
  `Algebra.FormallySmooth.iff_formallySmooth_and_exists_retraction_mapBaseChange`: unconditional
  converse from split injectivity of `mapBaseChange` and tower equivalence when
  `Algebra.FormallySmooth R S`.
- `KaehlerDifferential.mapBaseChange_injective_int_polynomial_bivariate`,
  `KaehlerDifferential.not_injective_mapBaseChange_int_polynomial_zmod_two`: nontrivial positive
  and negative witnesses for injectivity of `mapBaseChange` over `ℤ`.

## References

* Gerhard Pfister, Dorin Popescu, *Construction of Neron Desingularization for Two Dimensional
  Rings*, arXiv:1612.01827 (2016) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Polynomial TensorProduct

/-! ### Jacobi--Zariski Split Exactness and Formal Smoothness in Algebra Towers -/

namespace KaehlerDifferential

section JacobiZariskiSplit

variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- In a tower `R → S → T`, if `Algebra.H1Cotangent S T` is a subsingleton, then the first
fundamental map `KaehlerDifferential.mapBaseChange R S T : T ⊗[S] Ω[S⁄R] →ₗ[T] Ω[T⁄R]` is
injective. -/
theorem mapBaseChange_injective_of_subsingleton_h1Cotangent
    [Subsingleton (Algebra.H1Cotangent S T)] :
    Function.Injective (KaehlerDifferential.mapBaseChange R S T) := by
  have hδ : Algebra.H1Cotangent.δ R S T = 0 := Subsingleton.elim _ _
  exact (LinearMap.injective_iff_eq_zero_of_exact
    (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T)).mpr hδ

/-- In a tower `R → S → T` with `T` formally smooth over `S`,
`KaehlerDifferential.mapBaseChange R S T : T ⊗[S] Ω[S⁄R] →ₗ[T] Ω[T⁄R]` is injective. -/
theorem mapBaseChange_injective_of_formallySmooth [Algebra.FormallySmooth S T] :
    Function.Injective (KaehlerDifferential.mapBaseChange R S T) :=
  mapBaseChange_injective_of_subsingleton_h1Cotangent R S T

/-- When `T` is formally smooth over `S`, the first fundamental sequence
`0 → T ⊗[S] Ω[S⁄R] → Ω[T⁄R] → Ω[T⁄S] → 0` splits on the left: there exists a `T`-linear retraction
`r : Ω[T⁄R] →ₗ[T] T ⊗[S] Ω[S⁄R]` satisfying `r ∘ₗ mapBaseChange R S T = LinearMap.id`. -/
theorem exists_retraction_mapBaseChange_of_formallySmooth [Algebra.FormallySmooth S T] :
    ∃ r : Ω[T⁄R] →ₗ[T] T ⊗[S] Ω[S⁄R],
      r ∘ₗ KaehlerDifferential.mapBaseChange R S T = LinearMap.id := by
  have hex := KaehlerDifferential.exact_mapBaseChange_map R S T
  have hinj := mapBaseChange_injective_of_formallySmooth R S T
  have hsurj := KaehlerDifferential.map_surjective R S T
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (KaehlerDifferential.map R S T T)
    LinearMap.id hsurj
  let rSub := (hex.splitInjectiveEquiv hsurj).symm ((hex.splitSurjectiveEquiv hinj) ⟨σ, hσ⟩)
  exact ⟨rSub.val, rSub.property⟩

/-- Chosen `T`-linear retraction `Ω[T⁄R] →ₗ[T] T ⊗[S] Ω[S⁄R]` of
`KaehlerDifferential.mapBaseChange R S T` when `Algebra.FormallySmooth S T`. -/
noncomputable def retractionMapBaseChangeOfFormallySmooth [Algebra.FormallySmooth S T] :
    Ω[T⁄R] →ₗ[T] T ⊗[S] Ω[S⁄R] :=
  (exists_retraction_mapBaseChange_of_formallySmooth R S T).choose

/-- `retractionMapBaseChangeOfFormallySmooth R S T` is a left inverse to
`KaehlerDifferential.mapBaseChange R S T`. -/
@[simp]
theorem retractionMapBaseChangeOfFormallySmooth_comp [Algebra.FormallySmooth S T] :
    retractionMapBaseChangeOfFormallySmooth R S T ∘ₗ
      KaehlerDifferential.mapBaseChange R S T = LinearMap.id :=
  (exists_retraction_mapBaseChange_of_formallySmooth R S T).choose_spec

/-- Pointwise left-inverse identity for `retractionMapBaseChangeOfFormallySmooth R S T` on
`KaehlerDifferential.mapBaseChange R S T u`. -/
@[simp, grind =]
theorem retractionMapBaseChangeOfFormallySmooth_mapBaseChange [Algebra.FormallySmooth S T]
    (u : T ⊗[S] Ω[S⁄R]) :
    retractionMapBaseChangeOfFormallySmooth R S T
      (KaehlerDifferential.mapBaseChange R S T u) = u :=
  LinearMap.congr_fun (retractionMapBaseChangeOfFormallySmooth_comp R S T) u

/-- Direct-sum decomposition `Ω[T⁄R] ≃ₗ[T] (T ⊗[S] Ω[S⁄R]) × Ω[T⁄S]` of the first fundamental
sequence of Kähler differentials when `Algebra.FormallySmooth S T`. -/
noncomputable def equivProdOfFormallySmooth [Algebra.FormallySmooth S T] :
    Ω[T⁄R] ≃ₗ[T] (T ⊗[S] Ω[S⁄R]) × Ω[T⁄S] :=
  ((KaehlerDifferential.exact_mapBaseChange_map R S T).splitInjectiveEquiv
    (KaehlerDifferential.map_surjective R S T)
    ⟨retractionMapBaseChangeOfFormallySmooth R S T,
      retractionMapBaseChangeOfFormallySmooth_comp R S T⟩).val

/-- The first component of `equivProdOfFormallySmooth R S T ω` is given by
`retractionMapBaseChangeOfFormallySmooth R S T ω`. -/
@[simp, grind =]
theorem fst_equivProdOfFormallySmooth [Algebra.FormallySmooth S T] (ω : Ω[T⁄R]) :
    (equivProdOfFormallySmooth R S T ω).1 =
      retractionMapBaseChangeOfFormallySmooth R S T ω :=
  rfl

/-- The second component of `equivProdOfFormallySmooth R S T ω` is given by
`KaehlerDifferential.map R S T T ω`. -/
@[simp, grind =]
theorem snd_equivProdOfFormallySmooth [Algebra.FormallySmooth S T] (ω : Ω[T⁄R]) :
    (equivProdOfFormallySmooth R S T ω).2 = KaehlerDifferential.map R S T T ω :=
  rfl

/-- `equivProdOfFormallySmooth R S T` sends `KaehlerDifferential.mapBaseChange R S T u` to
`(u, 0)`. -/
@[simp, grind =]
theorem equivProdOfFormallySmooth_mapBaseChange [Algebra.FormallySmooth S T]
    (u : T ⊗[S] Ω[S⁄R]) :
    equivProdOfFormallySmooth R S T (KaehlerDifferential.mapBaseChange R S T u) = (u, 0) := by
  ext
  · exact retractionMapBaseChangeOfFormallySmooth_mapBaseChange R S T u
  · exact (KaehlerDifferential.exact_mapBaseChange_map R S T).apply_apply_eq_zero u

/-- The inverse of `equivProdOfFormallySmooth R S T` sends `(u, 0)` to
`KaehlerDifferential.mapBaseChange R S T u`. -/
@[simp, grind =]
theorem equivProdOfFormallySmooth_symm_inl [Algebra.FormallySmooth S T]
    (u : T ⊗[S] Ω[S⁄R]) :
    (equivProdOfFormallySmooth R S T).symm (u, 0) =
      KaehlerDifferential.mapBaseChange R S T u := by
  apply (equivProdOfFormallySmooth R S T).injective
  rw [LinearEquiv.apply_symm_apply, equivProdOfFormallySmooth_mapBaseChange]

end JacobiZariskiSplit

end KaehlerDifferential

namespace Algebra.FormallySmooth

section JacobiZariskiConverse

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- In any tower of commutative rings `R → S → T` (with no smoothness or flatness assumption on `S`
over `R`), if `T` is formally smooth over `R` and `KaehlerDifferential.mapBaseChange R S T` admits
a `T`-linear left inverse `r`, then `T` is formally smooth over `S`. -/
theorem of_formallySmooth_of_retraction_mapBaseChange [Algebra.FormallySmooth R T]
    (r : Ω[T⁄R] →ₗ[T] T ⊗[S] Ω[S⁄R])
    (hr : r ∘ₗ KaehlerDifferential.mapBaseChange R S T = LinearMap.id) :
    Algebra.FormallySmooth S T := by
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange R S T) :=
    Function.LeftInverse.injective (LinearMap.congr_fun hr)
  have hδ0 : Algebra.H1Cotangent.δ R S T = 0 :=
    (LinearMap.injective_iff_eq_zero_of_exact
      (Algebra.H1Cotangent.exact_δ_mapBaseChange R S T)).mp hinj
  have hmap_surj : Function.Surjective (Algebra.H1Cotangent.map R S T T) :=
    (LinearMap.surjective_iff_eq_zero_of_exact
      (Algebra.H1Cotangent.exact_map_δ R S T)).mpr hδ0
  have hsub : Subsingleton (Algebra.H1Cotangent S T) := hmap_surj.subsingleton
  have hex := KaehlerDifferential.exact_mapBaseChange_map R S T
  have hsurj := KaehlerDifferential.map_surjective R S T
  let σSub := (hex.splitSurjectiveEquiv hinj).symm ((hex.splitInjectiveEquiv hsurj) ⟨r, hr⟩)
  have hproj : Module.Projective T Ω[T⁄S] :=
    Module.Projective.of_split σSub.val (KaehlerDifferential.map R S T T) σSub.property
  exact ⟨hproj, hsub⟩

variable (R S T) in
/-- When `S` is formally smooth over `R`, `T` is formally smooth over `S` if and only if `T` is
formally smooth over `R` and `KaehlerDifferential.mapBaseChange R S T` is split injective as a
`T`-linear map. -/
theorem iff_formallySmooth_and_exists_retraction_mapBaseChange [Algebra.FormallySmooth R S] :
    Algebra.FormallySmooth S T ↔
      Algebra.FormallySmooth R T ∧
        ∃ r : Ω[T⁄R] →ₗ[T] T ⊗[S] Ω[S⁄R],
          r ∘ₗ KaehlerDifferential.mapBaseChange R S T = LinearMap.id :=
  ⟨fun h ↦
    have _ : Algebra.FormallySmooth S T := h
    ⟨Algebra.FormallySmooth.comp R S T,
      KaehlerDifferential.exists_retraction_mapBaseChange_of_formallySmooth R S T⟩,
   fun ⟨hRT, r, hr⟩ ↦
    have _ : Algebra.FormallySmooth R T := hRT
    of_formallySmooth_of_retraction_mapBaseChange r hr⟩

end JacobiZariskiConverse

end Algebra.FormallySmooth

section Witnesses

/-- Positive nontrivial Jacobi--Zariski witness: in the bivariate polynomial tower
`ℤ → ℤ[X] → (ℤ[X])[X]`, the first fundamental map
`KaehlerDifferential.mapBaseChange ℤ ℤ[X] (ℤ[X])[X]` is injective on nontrivial differential
modules. -/
theorem KaehlerDifferential.mapBaseChange_injective_int_polynomial_bivariate :
    Function.Injective (KaehlerDifferential.mapBaseChange ℤ ℤ[X] (ℤ[X])[X]) :=
  KaehlerDifferential.mapBaseChange_injective_of_formallySmooth ℤ ℤ[X] (ℤ[X])[X]

/-- Evaluation `ℤ[X]`-algebra structure on `ZMod 2` sending `Polynomial.X` to `0`. -/
@[instance_reducible]
noncomputable def KaehlerDifferential.zmodTwoEvalZeroAlg : Algebra ℤ[X] (ZMod 2) :=
  (Polynomial.aeval (0 : ZMod 2)).toRingHom.toAlgebra

/-- Defining equation for `KaehlerDifferential.zmodTwoEvalZeroAlg`. -/
theorem KaehlerDifferential.zmodTwoEvalZeroAlg_def :
    KaehlerDifferential.zmodTwoEvalZeroAlg =
      (Polynomial.aeval (0 : ZMod 2)).toRingHom.toAlgebra :=
  rfl

/-- Negative nontrivial Jacobi--Zariski witness: equipping `ZMod 2` with the evaluation
`ℤ[X]`-algebra structure `X ↦ 0` in the tower `ℤ → ℤ[X] → ZMod 2`, the first fundamental map
`ZMod 2 ⊗[ℤ[X]] Ω[ℤ[X]⁄ℤ] →ₗ[ZMod 2] Ω[ZMod 2⁄ℤ]` is not injective because its domain has a
nonzero generator `1 ⊗ₜ D ℤ ℤ[X] X` whereas `Ω[ZMod 2⁄ℤ]` is trivial. -/
theorem KaehlerDifferential.not_injective_mapBaseChange_int_polynomial_zmod_two :
    let _ : Algebra ℤ[X] (ZMod 2) := KaehlerDifferential.zmodTwoEvalZeroAlg
    ¬ Function.Injective (KaehlerDifferential.mapBaseChange ℤ ℤ[X] (ZMod 2)) := by
  let _ : Algebra ℤ[X] (ZMod 2) := KaehlerDifferential.zmodTwoEvalZeroAlg
  have _ : IsScalarTower ℤ ℤ[X] (ZMod 2) :=
    IsScalarTower.of_algebraMap_eq' (Polynomial.aeval (0 : ZMod 2)).comp_algebraMap.symm
  dsimp only
  intro hinj
  have _ : Subsingleton Ω[ZMod 2⁄ℤ] :=
    KaehlerDifferential.subsingleton_of_surjective ℤ (ZMod 2) (ZMod.ringHom_surjective _)
  let d : Derivation ℤ ℤ[X] (ZMod 2) :=
    (LinearMap.toSpanSingleton ℤ[X] (ZMod 2) 1).compDer Polynomial.derivative'
  let ψ : ZMod 2 ⊗[ℤ[X]] Ω[ℤ[X]⁄ℤ] →ₗ[ZMod 2] ZMod 2 :=
    d.liftKaehlerDifferential.liftBaseChange (ZMod 2)
  have hψ : ψ ((1 : ZMod 2) ⊗ₜ[ℤ[X]] KaehlerDifferential.D ℤ ℤ[X] Polynomial.X) = 1 := by
    simp [ψ, d]
  have hne : ((1 : ZMod 2) ⊗ₜ[ℤ[X]] KaehlerDifferential.D ℤ ℤ[X] Polynomial.X) ≠ 0 := by
    intro h0
    have := congrArg ψ h0
    rw [hψ, map_zero] at this
    exact one_ne_zero this
  exact hne (hinj (Subsingleton.elim _ _))

end Witnesses

end
