module

public import TauCeti.AlgebraicGeometry.Grassmannian.Points

import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Extreme-Rank Collapse of Grassmannian Schemes

Let `R` be a commutative ring and let `M` be an `R`-module. Following Grothendieck's quotient
convention, `Module.Grassmannian.scheme R M k` glues the affine charts `Spec (ChartAlgebra R x)`
(`x : Fin k → M`) to represent `A ↦ G(k, A ⊗[R] M; A)`. Building on `TauCeti`'s
`isIso_toSpec_zero` and `isIso_toSpec_of_rankAtStalk_eq`, this module provides computable
extreme-rank points (`topPoint`, `botPoint`) and explicit collapse isomorphisms to the base scheme
`Spec (.of R)` at both boundary ranks:

1. **Rank zero (`k = 0`)**: `topPoint R P` (`toSubmodule = ⊤`) is the computable canonical point of
   `G(0, P; R)` for every `R` and `P`, giving an explicit isomorphism
   `rankZeroIsoSpec : scheme R M 0 ≅ Spec (.of R)` whose inverse is
   `toSchemeHom (topPoint R (R ⊗[R] M))`.
2. **Top rank (`k = n`)**: when `M` is finitely generated projective over `R` of constant stalk
   rank `n`, `botPoint hn` (`toSubmodule = ⊥`) is the computable canonical point of
   `G(n, A ⊗[R] M; A)`, giving an explicit isomorphism
   `topRankIsoSpec : scheme R M n ≅ Spec (.of R)` whose inverse is
   `toSchemeHom (botPoint (A := R) hn)`.

## Main declarations

* `Module.Grassmannian.topPoint`, `Module.Grassmannian.rankZeroIsoSpec`.
* `Module.Grassmannian.botPoint`, `Module.Grassmannian.topRankIsoSpec`.
* `Module.Grassmannian.nonempty_scheme_int_fin_two_zero_and_two`.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

/-! ### 1. Rank-zero collapse (`k = 0`) -/

section RankZero

/-- The full submodule `⊤ ≤ P` as the canonical point of `G(0, P; R)` for any `R` and `P`. -/
def topPoint (R : Type*) [CommRing R] (P : Type*) [AddCommGroup P] [Module R P] : G(0, P; R) where
  toSubmodule := ⊤
  finite_quotient := inferInstance
  projective_quotient := inferInstance
  rankAtStalk_eq _ := by simp

/-- Underlying submodule of `topPoint R P`. -/
theorem toSubmodule_topPoint (R : Type*) [CommRing R] (P : Type*) [AddCommGroup P] [Module R P] :
    (topPoint R P).toSubmodule = ⊤ := (rfl)

/-- Every element of `G(0, P; R)` equals `topPoint R P`. -/
theorem eq_topPoint {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] (N : G(0, P; R)) :
    N = topPoint R P := Subsingleton.elim N (topPoint R P)

end RankZero

section RankZeroScheme

universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

private theorem toSpec_zero_comp_topPoint :
    toSpec R M 0 ≫ toSchemeHom (topPoint R (R ⊗[R] M)) = 𝟙 (scheme R M 0) :=
  scheme_hom_ext fun A _ _ N ↦ by
    rw [Category.comp_id, toSchemeHom_toSpec_assoc,
      ← IsScalarTower.coe_toAlgHom R R A, ← toSchemeHom_map]
    exact congrArg toSchemeHom (Subsingleton.elim _ N)

/-- For every commutative ring `R` and `R`-module `M`, `scheme R M 0` is canonically isomorphic to
`Spec (.of R)` via `toSpec R M 0` and `toSchemeHom (topPoint R (R ⊗[R] M))`. -/
noncomputable def rankZeroIsoSpec : scheme R M 0 ≅ Spec (.of R) where
  hom := toSpec R M 0
  inv := toSchemeHom (topPoint R (R ⊗[R] M))
  hom_inv_id := toSpec_zero_comp_topPoint R M
  inv_hom_id := (toSchemeHom_toSpec _).trans (Spec.map_id (CommRingCat.of R))

/-- Forward morphism of `rankZeroIsoSpec R M` is `toSpec R M 0`. -/
@[simp]
theorem rankZeroIsoSpec_hom : (rankZeroIsoSpec R M).hom = toSpec R M 0 := (rfl)

/-- Inverse morphism of `rankZeroIsoSpec R M` is `toSchemeHom (topPoint R (R ⊗[R] M))`. -/
@[simp]
theorem rankZeroIsoSpec_inv :
    (rankZeroIsoSpec R M).inv = toSchemeHom (topPoint R (R ⊗[R] M)) := (rfl)

end RankZeroScheme

/-! ### 2. Top-rank collapse (`k = n`) -/

section TopRank

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n : ℕ}

/-- When `M` is finitely generated projective over `R` of constant stalk rank `n`, `⊥ ≤ A ⊗[R] M`
defines a canonical point of `G(n, A ⊗[R] M; A)` over any commutative `R`-algebra `A`. -/
def botPoint {A : Type*} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) : G(n, A ⊗[R] M; A) where
  toSubmodule := ⊥
  finite_quotient := .equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  projective_quotient := .of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm
  rankAtStalk_eq q := by
    rw [congrFun (Module.rankAtStalk_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl)) q,
      Module.rankAtStalk_baseChange, hn]

/-- Underlying submodule of `botPoint hn`. -/
@[grind =]
theorem toSubmodule_botPoint {A : Type*} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    (botPoint (A := A) hn).toSubmodule = ⊥ := (rfl)

/-- Every element of `G(n, A ⊗[R] M; A)` equals `botPoint hn`. -/
theorem eq_botPoint {A : Type*} [CommRing A] [Algebra R A]
    (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) (N : G(n, A ⊗[R] M; A)) :
    N = botPoint hn :=
  ext <| (toSubmodule_eq_bot_of_rankAtStalk_eq
    (fun q ↦ by rw [Module.rankAtStalk_baseChange, hn]) N).trans (toSubmodule_botPoint hn).symm

end TopRank

section TopRankScheme

universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M] {n : ℕ}

private theorem toSpec_comp_botPoint (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    toSpec R M n ≫ toSchemeHom (botPoint (A := R) hn) = 𝟙 (scheme R M n) :=
  scheme_hom_ext fun A _ _ N ↦ by
    rw [Category.comp_id, toSchemeHom_toSpec_assoc,
      ← IsScalarTower.coe_toAlgHom R R A, ← toSchemeHom_map]
    exact congrArg toSchemeHom ((eq_botPoint hn _).trans (eq_botPoint hn N).symm)

/-- When `M` is finitely generated projective over `R` of constant stalk rank `n`, `scheme R M n`
is canonically isomorphic to `Spec (.of R)` via `toSpec R M n` and `toSchemeHom (botPoint hn)`. -/
noncomputable def topRankIsoSpec (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    scheme R M n ≅ Spec (.of R) where
  hom := toSpec R M n
  inv := toSchemeHom (botPoint (A := R) hn)
  hom_inv_id := toSpec_comp_botPoint hn
  inv_hom_id := (toSchemeHom_toSpec _).trans (Spec.map_id (CommRingCat.of R))

/-- Forward morphism of `topRankIsoSpec hn` is `toSpec R M n`. -/
@[simp]
theorem topRankIsoSpec_hom (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    (topRankIsoSpec hn).hom = toSpec R M n := (rfl)

/-- Inverse morphism of `topRankIsoSpec hn` is `toSchemeHom (botPoint hn)`. -/
@[simp]
theorem topRankIsoSpec_inv (hn : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n) :
    (topRankIsoSpec hn).inv = toSchemeHom (botPoint (A := R) hn) := (rfl)

end TopRankScheme

/-! ### 3. Concrete `[Nontrivial]` witness over `ℤ` -/

section Witness

/-- Concrete nontrivial witness over `ℤ` for extreme-rank Grassmannian collapse on `Fin 2 → ℤ`:
both `scheme ℤ (Fin 2 → ℤ) 0` and `scheme ℤ (Fin 2 → ℤ) 2` are nonempty, witnessed by transporting
a point of `Spec (.of ℤ)` along `(rankZeroIsoSpec ℤ (Fin 2 → ℤ)).inv` and
`(topRankIsoSpec (Module.rankAtStalk_fin_fun 2)).inv`. -/
theorem nonempty_scheme_int_fin_two_zero_and_two :
    Nonempty (scheme ℤ (Fin 2 → ℤ) 0) ∧ Nonempty (scheme ℤ (Fin 2 → ℤ) 2) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of ℤ)) := inferInstance
  exact ⟨⟨(rankZeroIsoSpec ℤ (Fin 2 → ℤ)).inv p⟩,
    ⟨(topRankIsoSpec (R := ℤ) (M := Fin 2 → ℤ) (Module.rankAtStalk_fin_fun 2)).inv p⟩⟩

end Witness

end Module.Grassmannian
