/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.RingHom.Locally
public import Mathlib.RingTheory.RingHom.StandardSmooth

import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
import Mathlib.RingTheory.Smooth.Pi
import PaperLib.RingTheory.Smooth.JacobiZariski

/-!
# Smooth Algebras of Fixed Relative Dimension and Finite Products

Whereas a standard smooth algebra of relative dimension `n` admits a global submersive presentation
of dimension `n`, a smooth morphism of schemes of relative dimension `n` corresponds locally on
affine opens to commutative algebras covered by standard smooth principal localizations of relative
dimension `n`. This module develops `Algebra.SmoothOfRelativeDimension` and
`RingHom.SmoothOfRelativeDimension` in arbitrary universes, proves the stalk-rank characterization
in terms of `Module.rankAtStalk` on Kähler differentials `Ω[S⁄R]`, deduces uniqueness of relative
dimension over nontrivial targets and the equivalence at `n = 0` with étaleness, establishes
stability under algebra isomorphisms, composition (`m + n`), base change, and principal
localization, and characterizes formal smoothness, smoothness, and relative dimension across finite
and binary products of rings. All results are proved under standard Lean axioms.

## Main definitions

- `Algebra.SmoothOfRelativeDimension`: typeclass for commutative `R`-algebras covered by standard
  smooth principal localizations of relative dimension `n`.
- `RingHom.SmoothOfRelativeDimension`: ring-homomorphism counterpart via `f.toAlgebra`, shown
  equivalent to `RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)` in the same
  universe (`RingHom.smoothOfRelativeDimension_iff_locally`).

## Main results

- `Algebra.IsStandardSmoothOfRelativeDimension.of_subsingleton`,
  `Algebra.SmoothOfRelativeDimension.of_subsingleton`: every subsingleton `R`-algebra is standard
  smooth (and smooth) of every relative dimension `n : ℕ`.
- `RingHom.SmoothOfRelativeDimension.propertyIsLocal`: smoothness of fixed relative dimension `n`
  is a target-local property of ring homomorphisms.
- `Algebra.SmoothOfRelativeDimension.smooth`, `Algebra.SmoothOfRelativeDimension.formallySmooth`,
  `Algebra.SmoothOfRelativeDimension.finitePresentation`, `Algebra.SmoothOfRelativeDimension.flat`:
  implications from smoothness of relative dimension `n` to smoothness, formal smoothness, finite
  presentation, and flatness.
- `Algebra.smoothOfRelativeDimension_iff_smooth_and_rankAtStalk`,
  `Algebra.smoothOfRelativeDimension_iff_smooth_and_finrank_fiber`,
  `Algebra.SmoothOfRelativeDimension.eq_of_nontrivial`,
  `Algebra.IsStandardSmoothOfRelativeDimension.eq_of_nontrivial`: stalk-rank and residue-fiber
  characterizations and uniqueness of relative dimension when `Nontrivial S`.
- `Algebra.etale_iff_smoothOfRelativeDimension_zero`,
  `RingHom.etale_iff_smoothOfRelativeDimension_zero`: equivalence between étaleness and smoothness
  of relative dimension `0`.
- `Algebra.SmoothOfRelativeDimension.of_algEquiv`, `Algebra.SmoothOfRelativeDimension.trans`,
  `Algebra.SmoothOfRelativeDimension.baseChange`,
  `Algebra.SmoothOfRelativeDimension.localization_away`,
  `Algebra.SmoothOfRelativeDimension.trans_localization_away`,
  `Algebra.SmoothOfRelativeDimension.localization_away_trans`: stability under isomorphism,
  composition (`m + n`), base change, and principal localization.
- `Algebra.FinitePresentation.pi_iff`, `Algebra.FinitePresentation.prod_iff`,
  `Algebra.Smooth.pi_iff`, `Algebra.FormallySmooth.prod_iff`, `Algebra.Smooth.prod_iff`,
  `Algebra.smoothOfRelativeDimension_pi_iff`, `Algebra.smoothOfRelativeDimension_prod_iff`: finite
  and binary product characterizations.
- `Algebra.smooth_and_forall_not_smoothOfRelativeDimension_prod_polynomial`,
  `Algebra.smooth_and_forall_not_smoothOfRelativeDimension_int_prod_polynomial`: separation
  witnesses showing `R × Polynomial R` is smooth over `R` yet not smooth of any fixed relative
  dimension `n` when `Nontrivial R`.

## References

- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des
  schémas et des morphismes de schémas, Quatrième partie*, Publ. Math. IHÉS **32** (1967),
  doi:10.1007/bf02732123.
- S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Springer-Verlag, Berlin, 1990, doi:10.1007/978-3-642-51438-8.
- J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series **33**, Princeton University
  Press, 1980.
- D. Eisenbud, *Commutative Algebra: With a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics **150**, Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-5350-1.
* Gerhard Pfister, Dorin Popescu, *Construction of Neron Desingularization for Two Dimensional
  Rings*, arXiv:1612.01827 (2016) (source licensed under CC0 1.0).

## Tags

smooth algebra, relative dimension, étale algebra, Kähler differentials, stalk rank
-/

public section

open TensorProduct KaehlerDifferential

universe u v w v₁ v₂

namespace Algebra

/-- Every subsingleton `R`-algebra is vacuously standard smooth over `R` of every relative
dimension `n : ℕ`, witnessed by the presentation on `Fin n ⊕ Unit` with single relation `1` and
selected variable `Sum.inr ()`. -/
@[nontriviality]
theorem IsStandardSmoothOfRelativeDimension.of_subsingleton {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] (n : ℕ) [Subsingleton S] :
    IsStandardSmoothOfRelativeDimension n R S := by
  let G : Algebra.Generators R S (Fin n ⊕ Unit) :=
    { val := fun _ ↦ 1
      σ' := fun _ ↦ 1
      aeval_val_σ' := fun _ ↦ Subsingleton.elim _ _ }
  let P : Algebra.SubmersivePresentation R S (Fin n ⊕ Unit) Unit :=
    { toGenerators := G
      relation := fun _ ↦ 1
      span_range_relation_eq_ker := by
        rw [G.ker_eq_ker_aeval_val, RingHom.ker_eq_top_of_subsingleton]
        simp
      map := Sum.inr
      map_inj := Sum.inr_injective
      jacobian_isUnit := isUnit_of_subsingleton _ }
  exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

/-- A commutative `R`-algebra `S` is *smooth of relative dimension `n`* over `R` if there exists a
subset `s ⊆ S` generating the unit ideal `Ideal.span s = ⊤` such that every principal localization
`Localization.Away x` (`x ∈ s`) is standard smooth of relative dimension `n` over `R`. -/
@[mk_iff]
class SmoothOfRelativeDimension (n : ℕ) (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] : Prop where
  /-- Existence of a unit-ideal cover of `S` by principal localizations that are standard smooth of
  relative dimension `n` over `R`. -/
  exists_span_eq_top :
    ∃ s : Set S, Ideal.span s = ⊤ ∧
      ∀ x ∈ s, IsStandardSmoothOfRelativeDimension n R (Localization.Away x)

end Algebra

namespace RingHom

/-- A ring homomorphism `f : R →+* S` between commutative rings is *smooth of relative dimension
`n`* if `S`, endowed with the `R`-algebra structure induced by `f`, is smooth of relative dimension
`n` over `R`. -/
@[expose, algebraize RingHom.SmoothOfRelativeDimension.toAlgebra]
def SmoothOfRelativeDimension (n : ℕ) {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  @Algebra.SmoothOfRelativeDimension n R S _ _ f.toAlgebra

section Definition

variable {n : ℕ} {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Definitional unfolding of `RingHom.SmoothOfRelativeDimension` in terms of `f.toAlgebra`. -/
theorem smoothOfRelativeDimension_def (n : ℕ) (f : R →+* S) :
    f.SmoothOfRelativeDimension n ↔
      @Algebra.SmoothOfRelativeDimension n R S _ _ f.toAlgebra :=
  Iff.rfl

/-- Bridge from `RingHom.SmoothOfRelativeDimension n f` to `Algebra.SmoothOfRelativeDimension` for
the `algebraize` tactic. -/
theorem SmoothOfRelativeDimension.toAlgebra {f : R →+* S} (hf : f.SmoothOfRelativeDimension n) :
    @Algebra.SmoothOfRelativeDimension n R S _ _ f.toAlgebra :=
  hf

/-- A canonical algebra map `algebraMap R S` is smooth of relative dimension `n` if and only if `S`
is smooth of relative dimension `n` over `R`. -/
@[simp, grind =]
theorem smoothOfRelativeDimension_algebraMap [Algebra R S] :
    (algebraMap R S).SmoothOfRelativeDimension n ↔ Algebra.SmoothOfRelativeDimension n R S := by
  rw [smoothOfRelativeDimension_def, toAlgebra_algebraMap]

end Definition

section Locally

variable {n : ℕ} {R S : Type u} [CommRing R] [CommRing S]

/-- For commutative rings in the same universe, `f : R →+* S` is smooth of relative dimension `n`
if and only if it satisfies `RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)`. -/
theorem smoothOfRelativeDimension_iff_locally {f : R →+* S} :
    f.SmoothOfRelativeDimension n ↔
      RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) f := by
  let : Algebra R S := f.toAlgebra
  rw [smoothOfRelativeDimension_def, Algebra.smoothOfRelativeDimension_iff]
  refine exists_congr fun s ↦ ?_
  rw [exists_prop]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  dsimp only
  rw [← f.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_eq,
    isStandardSmoothOfRelativeDimension_algebraMap]

/-- Being smooth of fixed relative dimension `n` is a local property of ring homomorphisms. -/
theorem SmoothOfRelativeDimension.propertyIsLocal (n : ℕ) :
    RingHom.PropertyIsLocal (@RingHom.SmoothOfRelativeDimension.{u, u} n) := by
  have heq : @RingHom.SmoothOfRelativeDimension.{u, u} n =
      @RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) := by
    ext R S _ _ f
    exact smoothOfRelativeDimension_iff_locally
  rw [heq]
  exact RingHom.locally_propertyIsLocal
    (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves n).away
    (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway n)

end Locally

end RingHom

namespace Algebra

section BasicAndStalkRank

variable {n m : ℕ} {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Every standard smooth `R`-algebra of relative dimension `n` is smooth of relative dimension `n`
over `R`, witnessed by the singleton cover `{1}`. -/
instance (priority := 900) SmoothOfRelativeDimension.of_isStandardSmoothOfRelativeDimension
    [IsStandardSmoothOfRelativeDimension n R S] : SmoothOfRelativeDimension n R S where
  exists_span_eq_top := by
    refine ⟨{1}, Ideal.span_singleton_one, ?_⟩
    rintro _ rfl
    let e : S ≃ₐ[R] Localization.Away (1 : S) :=
      (IsLocalization.atUnits S (.powers 1) (by simp)).restrictScalars R
    exact IsStandardSmoothOfRelativeDimension.of_algEquiv n e

variable (R) in
/-- Every commutative ring `R` is smooth of relative dimension `0` over itself. -/
instance SmoothOfRelativeDimension.id : SmoothOfRelativeDimension 0 R R :=
  inferInstance

variable (R) in
/-- For a finite index type `ι`, the multivariate polynomial algebra `MvPolynomial ι R` is smooth
of relative dimension `Nat.card ι` over `R`. -/
theorem SmoothOfRelativeDimension.mvPolynomial (ι : Type w) [Finite ι] :
    SmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R) :=
  have := IsStandardSmoothOfRelativeDimension.mvPolynomial R ι
  inferInstance

/-- The polynomial algebra `MvPolynomial (Fin n) R` in `n` variables is smooth of relative
dimension `n` over `R`. -/
instance SmoothOfRelativeDimension.mvPolynomial_fin :
    SmoothOfRelativeDimension n R (MvPolynomial (Fin n) R) :=
  inferInstance

/-- The univariate polynomial algebra `Polynomial R` is standard smooth of relative dimension `1`
over `R`. -/
instance IsStandardSmoothOfRelativeDimension.polynomial :
    IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
  IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv R (Fin 1))

/-- The univariate polynomial algebra `Polynomial R` is standard smooth over `R`. -/
instance IsStandardSmooth.polynomial : IsStandardSmooth R (Polynomial R) :=
  (IsStandardSmoothOfRelativeDimension.polynomial (R := R)).isStandardSmooth

/-- The univariate polynomial algebra `Polynomial R` is smooth of relative dimension `1` over
`R`. -/
instance SmoothOfRelativeDimension.polynomial :
    SmoothOfRelativeDimension 1 R (Polynomial R) :=
  inferInstance

/-- Every subsingleton `R`-algebra is smooth of every relative dimension `n : ℕ` over `R`. -/
@[nontriviality]
instance (priority := 100) SmoothOfRelativeDimension.of_subsingleton
    (n : ℕ) [Subsingleton S] : SmoothOfRelativeDimension n R S :=
  have := IsStandardSmoothOfRelativeDimension.of_subsingleton (R := R) (S := S) n
  inferInstance

variable (n) in
/-- Every `R`-algebra that is smooth of relative dimension `n` over `R` is smooth over `R`. -/
theorem SmoothOfRelativeDimension.smooth [h : SmoothOfRelativeDimension n R S] :
    Smooth R S := by
  obtain ⟨s, hs, hstd⟩ := h.exists_span_eq_top
  have hsm : ∀ x ∈ s, Smooth R (Localization.Away x) := fun x hx ↦ by
    have := (hstd x hx).isStandardSmooth
    infer_instance
  have hfp : FinitePresentation R S :=
    FinitePresentation.of_span_eq_top_target s hs fun x hx ↦ (hsm x hx).finitePresentation
  refine ⟨?_, hfp⟩
  have htop : ⨆ x : s, PrimeSpectrum.basicOpen (x : S) = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (by simpa using hs)
  rw [← Algebra.smoothLocus_eq_univ_iff, ← Set.univ_subset_iff,
    ← TopologicalSpace.Opens.coe_top, ← htop]
  simp only [TopologicalSpace.Opens.coe_iSup, Set.iUnion_subset_iff,
    Algebra.basicOpen_subset_smoothLocus_iff_smooth]
  exact fun x ↦ hsm x.val x.property

variable (n) in
/-- Every `R`-algebra that is smooth of relative dimension `n` over `R` is formally smooth over
`R`. -/
theorem SmoothOfRelativeDimension.formallySmooth [SmoothOfRelativeDimension n R S] :
    FormallySmooth R S :=
  (SmoothOfRelativeDimension.smooth (R := R) (S := S) n).formallySmooth

variable (n) in
/-- Every `R`-algebra that is smooth of relative dimension `n` over `R` is finitely presented over
`R`. -/
theorem SmoothOfRelativeDimension.finitePresentation [SmoothOfRelativeDimension n R S] :
    FinitePresentation R S :=
  (SmoothOfRelativeDimension.smooth (R := R) (S := S) n).finitePresentation

variable (n) in
/-- Every `R`-algebra that is smooth of relative dimension `n` over `R` is flat over `R`. -/
theorem SmoothOfRelativeDimension.flat [SmoothOfRelativeDimension n R S] :
    Module.Flat R S := by
  have := SmoothOfRelativeDimension.smooth (R := R) (S := S) n
  infer_instance

/-- Stalk-rank characterization of relative dimension: a commutative `R`-algebra `S` is smooth of
relative dimension `n` over `R` if and only if `S` is smooth over `R` and the stalk rank of `Ω[S⁄R]`
equals `n` at every prime ideal `p ∈ Spec(S)`. -/
theorem smoothOfRelativeDimension_iff_smooth_and_rankAtStalk :
    SmoothOfRelativeDimension n R S ↔
      Smooth R S ∧ ∀ p : PrimeSpectrum S, Module.rankAtStalk (R := S) Ω[S⁄R] p = n := by
  constructor
  · intro h
    have hsm : Smooth R S := SmoothOfRelativeDimension.smooth n
    refine ⟨hsm, fun p ↦ ?_⟩
    obtain ⟨s, hs, hstd⟩ := h.exists_span_eq_top
    have hnot : ¬ s ⊆ p.asIdeal := fun hsub ↦
      p.isPrime.ne_top (top_unique <| hs ▸ Ideal.span_le.mpr hsub)
    obtain ⟨x, hx, hxp⟩ := Set.not_subset.mp hnot
    have hp_mem : p ∈ (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum S)) := hxp
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away x) x] at hp_mem
    obtain ⟨q, rfl⟩ := hp_mem
    have : Nontrivial (Localization.Away x) :=
      ⟨⟨1, 0, fun h10 ↦
        q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (h10 ▸ q.asIdeal.zero_mem) isUnit_one)⟩⟩
    have := hstd x hx
    have := IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := R)
      (S := Localization.Away x) n
    have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale R S (Localization.Away x)
    rw [← Module.rankAtStalk_isBaseChange hbc q, Module.rankAtStalk_eq_finrank_of_free,
      Module.finrank_eq_of_rank_eq
        (IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)]
    rfl
  · rintro ⟨hsm, hrank⟩
    obtain ⟨s, hs, hstd⟩ := Smooth.exists_span_eq_top_isStandardSmooth R S
    refine ⟨⟨s, hs, fun x hx ↦ ?_⟩⟩
    have := hstd x hx
    cases subsingleton_or_nontrivial (Localization.Away x)
    · exact IsStandardSmoothOfRelativeDimension.of_subsingleton n
    · rw [IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
      obtain ⟨I, hI⟩ := Ideal.exists_maximal (Localization.Away x)
      let q : PrimeSpectrum (Localization.Away x) := ⟨I, hI.isPrime⟩
      rw [← Module.finrank_eq_rank]
      norm_cast
      have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale R S (Localization.Away x)
      have hq : Module.rankAtStalk Ω[Localization.Away x⁄R] q =
          Module.finrank (Localization.Away x) Ω[Localization.Away x⁄R] := by
        rw [Module.rankAtStalk_eq_finrank_of_free]
        rfl
      rw [← hq, Module.rankAtStalk_isBaseChange hbc q, hrank]

/-- Residue-fiber characterization of relative dimension: a commutative `R`-algebra `S` is smooth of
relative dimension `n` over `R` if and only if `S` is smooth over `R` and the residue-field fiber
`p.Fiber Ω[S⁄R]` has dimension `n` over `p.ResidueField` at every prime ideal `p` of `S`. -/
theorem smoothOfRelativeDimension_iff_smooth_and_finrank_fiber :
    SmoothOfRelativeDimension n R S ↔
      Smooth R S ∧
        ∀ (p : Ideal S) [p.IsPrime], Module.finrank p.ResidueField (p.Fiber Ω[S⁄R]) = n := by
  rw [smoothOfRelativeDimension_iff_smooth_and_rankAtStalk]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p ↦ ?_⟩
  · rw [p.finrank_fiber_eq_rankAtStalk]
    exact h ⟨p, hp⟩
  · rw [Module.rankAtStalk_eq]
    exact h p.asIdeal

variable (n) in
/-- If `S` is smooth of relative dimension `n` over `R`, the stalk rank of `Ω[S⁄R]` at every prime
`p ∈ Spec(S)` equals `n`. -/
theorem SmoothOfRelativeDimension.rankAtStalk_kaehlerDifferential
    [h : SmoothOfRelativeDimension n R S] (p : PrimeSpectrum S) :
    Module.rankAtStalk (R := S) Ω[S⁄R] p = n :=
  (smoothOfRelativeDimension_iff_smooth_and_rankAtStalk.mp h).2 p

variable (n) in
/-- If `S` is smooth of relative dimension `n` over `R`, the residue-field fiber `p.Fiber Ω[S⁄R]` at
every prime ideal `p` of `S` has dimension `n` over `p.ResidueField`. -/
theorem SmoothOfRelativeDimension.finrank_fiber_kaehlerDifferential
    [h : SmoothOfRelativeDimension n R S] (p : Ideal S) [p.IsPrime] :
    Module.finrank p.ResidueField (p.Fiber Ω[S⁄R]) = n :=
  (smoothOfRelativeDimension_iff_smooth_and_finrank_fiber.mp h).2 p

/-- Over a nontrivial commutative `R`-algebra `S`, the relative dimension `n` of a smooth algebra of
relative dimension `n` is uniquely determined. -/
theorem SmoothOfRelativeDimension.eq_of_nontrivial [Nontrivial S]
    [SmoothOfRelativeDimension n R S] [SmoothOfRelativeDimension m R S] : n = m := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal S
  exact (SmoothOfRelativeDimension.rankAtStalk_kaehlerDifferential (R := R) n ⟨I, hI.isPrime⟩).symm
    |>.trans (SmoothOfRelativeDimension.rankAtStalk_kaehlerDifferential (R := R) m ⟨I, hI.isPrime⟩)

/-- Over a nontrivial commutative `R`-algebra `S`, the relative dimension `n` of a standard smooth
algebra of relative dimension `n` is uniquely determined. -/
theorem IsStandardSmoothOfRelativeDimension.eq_of_nontrivial [Nontrivial S]
    [IsStandardSmoothOfRelativeDimension n R S] [IsStandardSmoothOfRelativeDimension m R S] :
    n = m :=
  SmoothOfRelativeDimension.eq_of_nontrivial (R := R) (S := S)

/-- Every étale `R`-algebra is smooth of relative dimension `0` over `R`. -/
instance (priority := 900) SmoothOfRelativeDimension.of_etale [Etale R S] :
    SmoothOfRelativeDimension 0 R S := by
  have := Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp ‹Etale R S›
  infer_instance

/-- Every `R`-algebra that is smooth of relative dimension `0` over `R` is étale over `R`. -/
theorem SmoothOfRelativeDimension.etale [h : SmoothOfRelativeDimension 0 R S] :
    Etale R S := by
  obtain ⟨hsm, hrank⟩ := smoothOfRelativeDimension_iff_smooth_and_rankAtStalk.mp h
  have hzero : Module.rankAtStalk (R := S) Ω[S⁄R] = 0 := funext hrank
  have hsub : Subsingleton Ω[S⁄R] := Module.rankAtStalk_eq_zero_iff_subsingleton.mp hzero
  have hfu : FormallyUnramified R S := ⟨hsub⟩
  exact Etale.iff_formallyUnramified_and_smooth.mpr ⟨hfu, hsm⟩

/-- A commutative `R`-algebra `S` is étale over `R` if and only if it is smooth of relative
dimension `0` over `R`. -/
theorem etale_iff_smoothOfRelativeDimension_zero :
    Etale R S ↔ SmoothOfRelativeDimension 0 R S :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ SmoothOfRelativeDimension.etale⟩

end BasicAndStalkRank

end Algebra

namespace RingHom

/-- A ring homomorphism `f : R →+* S` between commutative rings is étale if and only if it is
smooth of relative dimension `0`. -/
theorem etale_iff_smoothOfRelativeDimension_zero {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} :
    f.Etale ↔ f.SmoothOfRelativeDimension 0 := by
  let : Algebra R S := f.toAlgebra
  exact Algebra.etale_iff_smoothOfRelativeDimension_zero

/-- Every standard smooth ring homomorphism of relative dimension `n` is smooth of relative
dimension `n`. -/
theorem IsStandardSmoothOfRelativeDimension.smoothOfRelativeDimension {n : ℕ}
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.IsStandardSmoothOfRelativeDimension n) : f.SmoothOfRelativeDimension n := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n R S := hf.toAlgebra
  rw [smoothOfRelativeDimension_def]
  exact inferInstance

/-- Every ring homomorphism that is smooth of relative dimension `n` is smooth. -/
theorem SmoothOfRelativeDimension.smooth {n : ℕ} {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S} (hf : f.SmoothOfRelativeDimension n) : f.Smooth := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.SmoothOfRelativeDimension n R S := hf.toAlgebra
  exact Algebra.SmoothOfRelativeDimension.smooth n

end RingHom

namespace Algebra

section Stability

/-- Smoothness of relative dimension `n` is preserved along `R`-algebra isomorphisms. -/
theorem SmoothOfRelativeDimension.of_algEquiv {n : ℕ} {R : Type u} {S : Type v} {S' : Type w}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']
    [h : SmoothOfRelativeDimension n R S] (e : S ≃ₐ[R] S') :
    SmoothOfRelativeDimension n R S' where
  exists_span_eq_top := by
    obtain ⟨s, hs, hstd⟩ := h.exists_span_eq_top
    refine ⟨e '' s, ?_, ?_⟩
    · change Ideal.span (⇑e.toRingHom '' s) = ⊤
      rw [← Ideal.map_span, hs, Ideal.map_top]
    rintro _ ⟨x, hx, rfl⟩
    have := hstd x hx
    let re : Localization.Away x ≃+* Localization.Away (e x) :=
      IsLocalization.ringEquivOfRingEquiv (Localization.Away x) (Localization.Away (e x))
        e.toRingEquiv (Submonoid.map_powers e.toRingEquiv x)
    let ae : Localization.Away x ≃ₐ[R] Localization.Away (e x) :=
      AlgEquiv.ofCommutes re fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R S (Localization.Away x),
          IsScalarTower.algebraMap_apply R S' (Localization.Away (e x))]
        exact (IsLocalization.ringEquivOfRingEquiv_eq _ _).trans (by simp)
    exact IsStandardSmoothOfRelativeDimension.of_algEquiv n ae

/-- Two `R`-isomorphic commutative `R`-algebras are simultaneously smooth of relative dimension `n`
over `R`. -/
theorem smoothOfRelativeDimension_iff_of_algEquiv {n : ℕ} {R : Type u} {S : Type v} {S' : Type w}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S'] (e : S ≃ₐ[R] S') :
    SmoothOfRelativeDimension n R S ↔ SmoothOfRelativeDimension n R S' :=
  ⟨fun _ ↦ SmoothOfRelativeDimension.of_algEquiv e,
    fun _ ↦ SmoothOfRelativeDimension.of_algEquiv e.symm⟩

/-- In a scalar tower `R → S → T` of commutative rings, if `S` is smooth of relative dimension `n`
over `R` and `T` is smooth of relative dimension `m` over `S`, then `T` is smooth of relative
dimension `m + n` over `R`. -/
theorem SmoothOfRelativeDimension.trans (n m : ℕ) (R : Type u) (S : Type v) (T : Type w)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [SmoothOfRelativeDimension n R S] [SmoothOfRelativeDimension m S T] :
    SmoothOfRelativeDimension (m + n) R T := by
  have : Smooth R S := SmoothOfRelativeDimension.smooth n
  have : Smooth S T := SmoothOfRelativeDimension.smooth m
  have : Smooth R T := Smooth.comp R S T
  rw [smoothOfRelativeDimension_iff_smooth_and_rankAtStalk]
  refine ⟨‹_›, fun q ↦ ?_⟩
  let e := KaehlerDifferential.equivProdOfFormallySmooth R S T
  have h1 := SmoothOfRelativeDimension.rankAtStalk_kaehlerDifferential (R := R) n
    (q.comap (algebraMap S T))
  have h2 := SmoothOfRelativeDimension.rankAtStalk_kaehlerDifferential (R := S) m q
  have hprod : Module.rankAtStalk (R := T) Ω[T⁄R] q =
      Module.rankAtStalk (R := T) (T ⊗[S] Ω[S⁄R]) q + Module.rankAtStalk (R := T) Ω[T⁄S] q := by
    rw [congr_fun (Module.rankAtStalk_eq_of_equiv e) q,
      congr_fun (Module.rankAtStalk_prod (T ⊗[S] Ω[S⁄R]) Ω[T⁄S]) q, Pi.add_apply]
  rw [hprod, Module.rankAtStalk_baseChange, h1, h2, add_comm]

/-- Composition of smooth algebras of relative dimension `0` in a scalar tower `R → S → T` is
smooth of relative dimension `0`. -/
theorem SmoothOfRelativeDimension.trans_zero (R : Type u) (S : Type v) (T : Type w)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [SmoothOfRelativeDimension 0 R S] [SmoothOfRelativeDimension 0 S T] :
    SmoothOfRelativeDimension 0 R T :=
  SmoothOfRelativeDimension.trans 0 0 R S T

/-- Base change preserves smoothness of fixed relative dimension `n`: if `S` is smooth of relative
dimension `n` over `R` and `B` is any commutative `R`-algebra, then `B ⊗[R] S` is smooth of
relative dimension `n` over `B`. -/
instance SmoothOfRelativeDimension.baseChange {n : ℕ} {R : Type u} {S : Type v} (B : Type w)
    [CommRing R] [CommRing S] [Algebra R S] [CommRing B] [Algebra R B]
    [h : SmoothOfRelativeDimension n R S] :
    SmoothOfRelativeDimension n B (B ⊗[R] S) where
  exists_span_eq_top := by
    obtain ⟨s, hs, hstd⟩ := h.exists_span_eq_top
    refine ⟨(Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S) '' s, ?_, ?_⟩
    · change Ideal.span
        (⇑(Algebra.TensorProduct.includeRight : S →ₐ[R] B ⊗[R] S).toRingHom '' s) = ⊤
      rw [← Ideal.map_span, hs, Ideal.map_top]
    rintro _ ⟨x, hx, rfl⟩
    have := hstd x hx
    exact IsStandardSmoothOfRelativeDimension.of_algEquiv n
      (IsLocalization.Away.tensorProductEquivTMulRight R B x (Localization.Away x))

/-- Every principal localization `S` of `R` away from `r : R` is smooth of relative dimension `0`
over `R`. -/
theorem SmoothOfRelativeDimension.localization_away {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] (r : R) [IsLocalization.Away r S] :
    SmoothOfRelativeDimension 0 R S :=
  have := IsStandardSmoothOfRelativeDimension.localization_away (S := S) r
  inferInstance

/-- Localizing a smooth `R`-algebra `S` of relative dimension `n` away from `g : S` yields a smooth
`R`-algebra of relative dimension `n`. -/
theorem SmoothOfRelativeDimension.trans_localization_away {n : ℕ}
    {R : Type u} {S : Type v} {S_g : Type w}
    [CommRing R] [CommRing S] [CommRing S_g] [Algebra R S] [Algebra R S_g] [Algebra S S_g]
    [IsScalarTower R S S_g] [SmoothOfRelativeDimension n R S] (g : S) [IsLocalization.Away g S_g] :
    SmoothOfRelativeDimension n R S_g := by
  have : SmoothOfRelativeDimension 0 S S_g := SmoothOfRelativeDimension.localization_away g
  simpa using SmoothOfRelativeDimension.trans n 0 R S S_g

/-- Canonical principal localization `Localization.Away g` preserves `SmoothOfRelativeDimension n`.
-/
instance SmoothOfRelativeDimension.instLocalizationAway {n : ℕ} {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [SmoothOfRelativeDimension n R S] (g : S) :
    SmoothOfRelativeDimension n R (Localization.Away g) :=
  SmoothOfRelativeDimension.trans_localization_away g

/-- If `S` is a principal localization of `R` away from `r : R` and `T` is smooth of relative
dimension `n` over `S`, then `T` is smooth of relative dimension `n` over `R`. -/
theorem SmoothOfRelativeDimension.localization_away_trans {n : ℕ}
    {R : Type u} {S : Type v} {T : Type w}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (r : R) [IsLocalization.Away r S] [SmoothOfRelativeDimension n S T] :
    SmoothOfRelativeDimension n R T := by
  have : SmoothOfRelativeDimension 0 R S := SmoothOfRelativeDimension.localization_away r
  simpa using SmoothOfRelativeDimension.trans 0 n R S T

end Stability

section Products

/-- Binary product family on `Bool` lifting `A : Type v₁` and `B : Type v₂` into a common universe
`max v₁ v₂`. -/
private abbrev prodBoolFamily (A : Type v₁) (B : Type v₂) : Bool → Type (max v₁ v₂)
  | false => ULift.{v₂} A
  | true => ULift.{v₁} B

private instance instCommRingProdBoolFamily (A : Type v₁) (B : Type v₂)
    [CommRing A] [CommRing B] (b : Bool) : CommRing (prodBoolFamily A B b) := by
  cases b <;> dsimp [prodBoolFamily] <;> infer_instance

private instance instAlgebraProdBoolFamily (R : Type u) (A : Type v₁) (B : Type v₂)
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (b : Bool) :
    Algebra R (prodBoolFamily A B b) := by
  cases b <;> dsimp [prodBoolFamily] <;> infer_instance

/-- Canonical `R`-algebra equivalence between `A × B` and the two-factor product over `Bool` in a
common universe. -/
private def prodEquivPiBool (R : Type u) (A : Type v₁) (B : Type v₂)
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] :
    (A × B) ≃ₐ[R] ∀ b : Bool, prodBoolFamily A B b where
  toFun
    | (a, _), false => ULift.up a
    | (_, b), true => ULift.up b
  invFun f := ((f false).down, (f true).down)
  left_inv _ := rfl
  right_inv f := by ext b; cases b <;> rfl
  map_mul' _ _ := by ext b; cases b <;> rfl
  map_add' _ _ := by ext b; cases b <;> rfl
  map_smul' _ _ := by ext b; cases b <;> rfl

/-- Equipping `A i` with `(Pi.evalRingHom A i).toAlgebra` yields a scalar tower `R → Π j, A j → A i`
identifying `A i` with the principal localization away from `Pi.single i 1`. -/
private theorem pi_eval_isScalarTower_and_isLocalization_away (R : Type u) {I : Type w}
    [DecidableEq I] (A : I → Type v) [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (i : I) :
    let : Algebra (Π j, A j) (A i) := (Pi.evalRingHom A i).toAlgebra
    IsScalarTower R (Π j, A j) (A i) ∧
      IsLocalization.Away (Pi.single i 1 : Π j, A j) (A i) := by
  let : Algebra (Π j, A j) (A i) := (Pi.evalRingHom A i).toAlgebra
  refine ⟨IsScalarTower.of_algebraMap_eq' (Pi.evalAlgHom R A i).comp_algebraMap.symm, ?_⟩
  refine IsLocalization.away_of_isIdempotentElem ?_ (RingHom.ker_evalRingHom _ _)
    (Pi.evalRingHom A i).surjective
  simp [IsIdempotentElem, ← Pi.single_mul_left]

/-- If an indexed product `Π i, A i` of commutative `R`-algebras is finitely presented over `R`,
then each factor `A i` is finitely presented over `R`. -/
theorem FinitePresentation.of_pi {R : Type u} {I : Type w} (A : I → Type v)
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [FinitePresentation R (Π i, A i)] (i : I) :
    FinitePresentation R (A i) := by
  classical
  let : Algebra (Π j, A j) (A i) := (Pi.evalRingHom A i).toAlgebra
  obtain ⟨_, _⟩ := pi_eval_isScalarTower_and_isLocalization_away R A i
  have : FinitePresentation (Π j, A j) (A i) :=
    IsLocalization.Away.finitePresentation (Pi.single i 1 : Π j, A j)
  exact FinitePresentation.trans R (Π j, A j) (A i)

/-- Over a finite index type `I`, the product `Π i, A i` is finitely presented over `R` if and only
if every factor `A i` is finitely presented over `R`. -/
theorem FinitePresentation.pi_iff {R : Type u} {I : Type w} [Finite I] (A : I → Type v)
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] :
    FinitePresentation R (Π i, A i) ↔ ∀ i, FinitePresentation R (A i) :=
  ⟨fun _ i ↦ FinitePresentation.of_pi A i, fun _ ↦ inferInstance⟩

/-- A binary product `A × B` of commutative `R`-algebras is finitely presented over `R` if and only
if both `A` and `B` are finitely presented over `R`. -/
theorem FinitePresentation.prod_iff {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] :
    FinitePresentation R (A × B) ↔ FinitePresentation R A ∧ FinitePresentation R B := by
  have heq : FinitePresentation R (A × B) ↔
      FinitePresentation R (∀ b : Bool, prodBoolFamily A B b) :=
    ⟨fun _ ↦ FinitePresentation.equiv (prodEquivPiBool R A B),
      fun _ ↦ FinitePresentation.equiv (prodEquivPiBool R A B).symm⟩
  rw [heq, FinitePresentation.pi_iff, Bool.forall_bool]
  exact and_congr
    ⟨fun _ ↦ FinitePresentation.equiv ULift.algEquiv,
      fun _ ↦ FinitePresentation.equiv ULift.algEquiv.symm⟩
    ⟨fun _ ↦ FinitePresentation.equiv ULift.algEquiv,
      fun _ ↦ FinitePresentation.equiv ULift.algEquiv.symm⟩

/-- Binary product of finitely presented `R`-algebras is finitely presented over `R`. -/
instance FinitePresentation.prod {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [FinitePresentation R A] [FinitePresentation R B] :
    FinitePresentation R (A × B) :=
  FinitePresentation.prod_iff.mpr ⟨‹_›, ‹_›⟩

/-- Two `R`-isomorphic commutative `R`-algebras are simultaneously smooth over `R`. -/
theorem Smooth.iff_of_equiv {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) :
    Smooth R A ↔ Smooth R B :=
  ⟨fun _ ↦ Smooth.of_equiv e, fun _ ↦ Smooth.of_equiv e.symm⟩

/-- If an indexed product `Π i, A i` of commutative `R`-algebras is smooth over `R`, then each
factor `A i` is smooth over `R`. -/
theorem Smooth.of_pi {R : Type u} {I : Type w} (A : I → Type v)
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [Smooth R (Π i, A i)] (i : I) :
    Smooth R (A i) :=
  ⟨FormallySmooth.of_pi A i, FinitePresentation.of_pi A i⟩

/-- Over a finite index type `I`, the product `R`-algebra `Π i, A i` is smooth over `R` if and only
if every factor `A i` is smooth over `R`. -/
theorem Smooth.pi_iff {R : Type u} {I : Type w} [Finite I] (A : I → Type v)
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] :
    Smooth R (Π i, A i) ↔ ∀ i, Smooth R (A i) := by
  refine ⟨fun _ i ↦ Smooth.of_pi A i, fun h ↦ ?_⟩
  have : ∀ i, FormallySmooth R (A i) := fun i ↦ (h i).formallySmooth
  have : ∀ i, FinitePresentation R (A i) := fun i ↦ (h i).finitePresentation
  exact ⟨inferInstance, inferInstance⟩

/-- Finite product of smooth `R`-algebras is smooth over `R`. -/
instance Smooth.instPi {R : Type u} {I : Type w} [Finite I] (A : I → Type v)
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Smooth R (A i)] :
    Smooth R (Π i, A i) :=
  (Smooth.pi_iff A).mpr ‹_›

/-- A binary product `A × B` of commutative `R`-algebras is formally smooth over `R` if and only if
both `A` and `B` are formally smooth over `R`. -/
theorem FormallySmooth.prod_iff {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] :
    FormallySmooth R (A × B) ↔ FormallySmooth R A ∧ FormallySmooth R B := by
  rw [FormallySmooth.iff_of_equiv (prodEquivPiBool R A B),
    FormallySmooth.pi_iff, Bool.forall_bool]
  exact and_congr (FormallySmooth.iff_of_equiv ULift.algEquiv)
    (FormallySmooth.iff_of_equiv ULift.algEquiv)

/-- Binary product of formally smooth `R`-algebras is formally smooth over `R`. -/
instance FormallySmooth.instProd {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [FormallySmooth R A] [FormallySmooth R B] :
    FormallySmooth R (A × B) :=
  FormallySmooth.prod_iff.mpr ⟨‹_›, ‹_›⟩

/-- A binary product `A × B` of commutative `R`-algebras is smooth over `R` if and only if both `A`
and `B` are smooth over `R`. -/
theorem Smooth.prod_iff {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] :
    Smooth R (A × B) ↔ Smooth R A ∧ Smooth R B := by
  rw [Smooth.iff_of_equiv (prodEquivPiBool R A B), Smooth.pi_iff, Bool.forall_bool]
  exact and_congr (Smooth.iff_of_equiv ULift.algEquiv) (Smooth.iff_of_equiv ULift.algEquiv)

/-- Binary product of smooth `R`-algebras is smooth over `R`. -/
instance Smooth.instProd {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [Smooth R A] [Smooth R B] :
    Smooth R (A × B) :=
  Smooth.prod_iff.mpr ⟨‹_›, ‹_›⟩

/-- If an indexed product `Π i, A i` of commutative `R`-algebras is smooth of relative dimension
`n` over `R`, then each factor `A i` is smooth of relative dimension `n` over `R`. -/
theorem SmoothOfRelativeDimension.of_pi {n : ℕ} {R : Type u} {I : Type w} (A : I → Type v)
    [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [SmoothOfRelativeDimension n R (Π i, A i)] (i : I) :
    SmoothOfRelativeDimension n R (A i) := by
  classical
  let : Algebra (Π j, A j) (A i) := (Pi.evalRingHom A i).toAlgebra
  obtain ⟨_, _⟩ := pi_eval_isScalarTower_and_isLocalization_away R A i
  exact SmoothOfRelativeDimension.trans_localization_away (Pi.single i 1 : Π j, A j)

/-- Over a finite index type `I`, the product `Π i, A i` is smooth of relative dimension `n` over
`R` if and only if every factor `A i` is smooth of relative dimension `n` over `R`. -/
theorem smoothOfRelativeDimension_pi_iff {n : ℕ} {R : Type u} {I : Type w} [Finite I]
    (A : I → Type v) [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] :
    SmoothOfRelativeDimension n R (Π i, A i) ↔
      ∀ i, SmoothOfRelativeDimension n R (A i) := by
  refine ⟨fun _ i ↦ SmoothOfRelativeDimension.of_pi A i, fun h ↦ ?_⟩
  classical
  have : ∀ i, Smooth R (A i) := fun i ↦
    have := h i
    SmoothOfRelativeDimension.smooth n
  have hsm : Smooth R (Π i, A i) := inferInstance
  rw [smoothOfRelativeDimension_iff_smooth_and_rankAtStalk]
  refine ⟨hsm, fun p ↦ ?_⟩
  have hspan : Ideal.span (Set.range fun i : I ↦ (Pi.single i 1 : Π j, A j)) = ⊤ :=
    Ideal.span_single_eq_top A
  have hnot : ¬ (Set.range fun i : I ↦ (Pi.single i 1 : Π j, A j)) ⊆ p.asIdeal := fun hsub ↦
    p.isPrime.ne_top (top_unique <| hspan ▸ Ideal.span_le.mpr hsub)
  obtain ⟨_, ⟨i, rfl⟩, hip⟩ := Set.not_subset.mp hnot
  let : Algebra (Π j, A j) (A i) := (Pi.evalRingHom A i).toAlgebra
  obtain ⟨_, _⟩ := pi_eval_isScalarTower_and_isLocalization_away R A i
  have hp_mem : p ∈ (PrimeSpectrum.basicOpen (Pi.single i 1 : Π j, A j) :
      Set (PrimeSpectrum (Π j, A j))) := hip
  rw [← PrimeSpectrum.localization_away_comap_range (A i) (Pi.single i 1 : Π j, A j)] at hp_mem
  obtain ⟨q, rfl⟩ := hp_mem
  have := h i
  have : FormallyEtale (Π j, A j) (A i) :=
    FormallyEtale.of_isLocalization (Submonoid.powers (Pi.single i 1 : Π j, A j))
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale R (Π j, A j) (A i)
  rw [← Module.rankAtStalk_isBaseChange hbc q]
  exact SmoothOfRelativeDimension.rankAtStalk_kaehlerDifferential (R := R) n q

/-- Finite product of smooth `R`-algebras of fixed relative dimension `n` is smooth of relative
dimension `n` over `R`. -/
instance SmoothOfRelativeDimension.instPi {n : ℕ} {R : Type u} {I : Type w} [Finite I]
    (A : I → Type v) [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, SmoothOfRelativeDimension n R (A i)] :
    SmoothOfRelativeDimension n R (Π i, A i) :=
  (smoothOfRelativeDimension_pi_iff A).mpr ‹_›

/-- A binary product `A × B` of commutative `R`-algebras is smooth of relative dimension `n` over
`R` if and only if both `A` and `B` are smooth of relative dimension `n` over `R`. -/
theorem smoothOfRelativeDimension_prod_iff {n : ℕ} {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] :
    SmoothOfRelativeDimension n R (A × B) ↔
      SmoothOfRelativeDimension n R A ∧ SmoothOfRelativeDimension n R B := by
  rw [smoothOfRelativeDimension_iff_of_algEquiv (prodEquivPiBool R A B),
    smoothOfRelativeDimension_pi_iff, Bool.forall_bool]
  exact and_congr (smoothOfRelativeDimension_iff_of_algEquiv ULift.algEquiv)
    (smoothOfRelativeDimension_iff_of_algEquiv ULift.algEquiv)

/-- Binary product of smooth `R`-algebras of fixed relative dimension `n` is smooth of relative
dimension `n` over `R`. -/
instance SmoothOfRelativeDimension.instProd {n : ℕ} {R : Type u} {A : Type v₁} {B : Type v₂}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [SmoothOfRelativeDimension n R A] [SmoothOfRelativeDimension n R B] :
    SmoothOfRelativeDimension n R (A × B) :=
  smoothOfRelativeDimension_prod_iff.mpr ⟨‹_›, ‹_›⟩

end Products

section Witnesses

/-- For any commutative ring `R`, the mixed-dimension product `R × Polynomial R` is smooth over
`R`. -/
theorem Smooth.prod_polynomial (R : Type u) [CommRing R] :
    Smooth R (R × Polynomial R) :=
  inferInstance

/-- Over any nontrivial commutative ring `R`, the smooth `R`-algebra `R × Polynomial R` is not
smooth of relative dimension `n` over `R` for any `n : ℕ`, because its factors have distinct
relative dimensions `0` and `1`. -/
theorem not_smoothOfRelativeDimension_prod_polynomial (R : Type u) [CommRing R] [Nontrivial R]
    (n : ℕ) : ¬ SmoothOfRelativeDimension n R (R × Polynomial R) := by
  intro h
  obtain ⟨_, _⟩ := smoothOfRelativeDimension_prod_iff.mp h
  have hn0 : n = 0 := SmoothOfRelativeDimension.eq_of_nontrivial (R := R) (S := R)
  have hn1 : n = 1 := SmoothOfRelativeDimension.eq_of_nontrivial (R := R) (S := Polynomial R)
  omega

/-- Over any nontrivial commutative ring `R`, `R × Polynomial R` separates `Algebra.Smooth` from
`Algebra.SmoothOfRelativeDimension`: it is smooth over `R`, yet not smooth of relative dimension
`n` for any `n : ℕ`. -/
theorem smooth_and_forall_not_smoothOfRelativeDimension_prod_polynomial (R : Type u)
    [CommRing R] [Nontrivial R] :
    Smooth R (R × Polynomial R) ∧ ∀ n : ℕ, ¬ SmoothOfRelativeDimension n R (R × Polynomial R) :=
  ⟨Smooth.prod_polynomial R, not_smoothOfRelativeDimension_prod_polynomial R⟩

/-- Concrete nontrivial positive witness: `Polynomial ℤ` is smooth of relative dimension `1` over
`ℤ`. -/
theorem smoothOfRelativeDimension_one_int_polynomial :
    SmoothOfRelativeDimension 1 ℤ (Polynomial ℤ) :=
  inferInstance

/-- Concrete nontrivial separation witness over `ℤ`: `ℤ × Polynomial ℤ` is smooth over `ℤ`, yet
not smooth of relative dimension `n` over `ℤ` for any `n : ℕ`. -/
theorem smooth_and_forall_not_smoothOfRelativeDimension_int_prod_polynomial :
    Smooth ℤ (ℤ × Polynomial ℤ) ∧ ∀ n : ℕ, ¬ SmoothOfRelativeDimension n ℤ (ℤ × Polynomial ℤ) :=
  smooth_and_forall_not_smoothOfRelativeDimension_prod_polynomial ℤ

end Witnesses

end Algebra
