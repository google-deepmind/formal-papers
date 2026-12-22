module

public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Rational Function Field Lifts and Canonical Coordinate Generators

This module develops the universal $K$-algebra lift from a multivariate rational function field
$\mathrm{FractionRing}(\mathrm{MvPolynomial}\,\iota\,K)$ associated with an algebraically
independent family $X : \iota \to \Omega$ in a field extension $\Omega / K$, together with the
transcendence-theoretic API of the canonical coordinate generators in
$\mathrm{FractionRing}(\mathrm{MvPolynomial}\,\iota\,K)$:

- Canonical rational function field coordinates (`PaperLib.MvPolynomial.fractionRingX`) and the
  universal $K$-algebra lift (`PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep`) induced by an
  algebraically independent family $X : \iota \to \Omega$, related directly to
  `AlgebraicIndependent.aevalEquivField`
  (`PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_eq_val_comp_aevalEquivField`).
- Evaluation on polynomials, scalars, coordinates, and non-zero denominator ratios
  (`PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap`,
  `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_C`,
  `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_X`,
  `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX`,
  `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_div`), injectivity, polynomial adjoin
  membership (`PaperLib.MvPolynomial.aeval_mem_adjoin_range`), field range equal to $K(X)$
  (`PaperLib.MvPolynomial.fieldRange_fractionRingLiftOfAlgIndep`), and the universal uniqueness
  characterization (`PaperLib.MvPolynomial.eq_fractionRingLiftOfAlgIndep_iff`).
- Algebraic independence, identity-lift specialization, full generation, transcendence basis
  property, transcendence degree, individual transcendence, strict containment over the base field,
  and relative algebraic independence over coordinate subfields for
  `PaperLib.MvPolynomial.fractionRingX`
  (`PaperLib.MvPolynomial.algebraicIndependent_fractionRingX`,
  `PaperLib.MvPolynomial.adjoin_range_fractionRingX_eq_top`,
  `PaperLib.MvPolynomial.isTranscendenceBasis_fractionRingX`,
  `PaperLib.MvPolynomial.trdeg_fractionRing`,
  `PaperLib.MvPolynomial.transcendental_fractionRingX`,
  `PaperLib.MvPolynomial.bot_lt_adjoin_fractionRingX`,
  `PaperLib.MvPolynomial.algebraicIndependent_fractionRingX_compl`,
  `PaperLib.MvPolynomial.algebraicIndependent_fractionRingX_finTwo_one_over_zero`).

## Main declarations

- `PaperLib.MvPolynomial.fractionRingX`: canonical coordinate family
  $i \mapsto \mathrm{algebraMap}(X_i)$ in $\mathrm{FractionRing}(\mathrm{MvPolynomial}\,\iota\,K)$.
- `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep`: canonical $K$-algebra embedding
  $\mathrm{FractionRing}(\mathrm{MvPolynomial}\,\iota\,K) \to_K \Omega$ attached to an
  algebraically independent family $X : \iota \to \Omega$.
- `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep_div`,
  `PaperLib.MvPolynomial.aeval_mem_adjoin_range`,
  `PaperLib.MvPolynomial.fieldRange_fractionRingLiftOfAlgIndep`,
  `PaperLib.MvPolynomial.eq_fractionRingLiftOfAlgIndep_iff`: non-vanishing denominator ratio
  evaluation, adjoin membership for polynomial evaluations, field range identification with
  $\mathrm{IntermediateField.adjoin}\,K\,(\mathrm{Set.range}\,X)$, and universal uniqueness by
  coordinate values.
- `PaperLib.MvPolynomial.isTranscendenceBasis_fractionRingX`,
  `PaperLib.MvPolynomial.trdeg_fractionRing`: the canonical coordinates form a transcendence basis
  of $\mathrm{FractionRing}(\mathrm{MvPolynomial}\,\iota\,K)$ over $K$, yielding transcendence
  degree $\mathrm{lift}\,\#\iota$.
- `PaperLib.MvPolynomial.algebraicIndependent_fractionRingX_compl`,
  `PaperLib.MvPolynomial.algebraicIndependent_fractionRingX_finTwo_one_over_zero`: relative
  algebraic independence of complementary coordinate families over adjoined coordinate subfields.

## References

* Feiyang Lin, Gregg Musiker, Tomoki Nakanishi, *Two Formulas for $F$-Polynomials*,
  arXiv:2112.11839 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

open IntermediateField
open scoped Cardinal

namespace PaperLib

namespace MvPolynomial

section CoordinatesDef

/-- The canonical coordinate family $i \mapsto X_i$ in the multivariate rational function field
`FractionRing (MvPolynomial ι K)` over a field `K`. -/
@[expose] noncomputable def fractionRingX (K ι : Type*) [Field K] :
    ι → FractionRing (_root_.MvPolynomial ι K) :=
  fun i ↦ algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K))
    (_root_.MvPolynomial.X i)

/-- Definitional equality for `PaperLib.MvPolynomial.fractionRingX`. -/
lemma fractionRingX_def (K ι : Type*) [Field K] :
    fractionRingX K ι =
      fun i ↦ algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K))
        (_root_.MvPolynomial.X i) :=
  rfl

/-- Evaluation of `PaperLib.MvPolynomial.fractionRingX K ι` at an index `i : ι` gives the image of
`MvPolynomial.X i` in `FractionRing (MvPolynomial ι K)`. -/
@[simp, grind =]
lemma fractionRingX_apply (K ι : Type*) [Field K] (i : ι) :
    fractionRingX K ι i =
      algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K))
        (_root_.MvPolynomial.X i) :=
  rfl

end CoordinatesDef

section FractionRingLift

variable {K Ω ι : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Canonical `K`-algebra embedding of the multivariate rational function field
`FractionRing (MvPolynomial ι K)` into `Ω` induced by an algebraically independent family
`X : ι → Ω` over `K`. -/
@[expose] noncomputable def fractionRingLiftOfAlgIndep {X : ι → Ω}
    (hX : AlgebraicIndependent K X) :
    FractionRing (_root_.MvPolynomial ι K) →ₐ[K] Ω :=
  IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hX)

/-- Definitional equality for `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep`. -/
lemma fractionRingLiftOfAlgIndep_def {X : ι → Ω} (hX : AlgebraicIndependent K X) :
    fractionRingLiftOfAlgIndep hX =
      IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hX) :=
  rfl

/-- The canonical lift `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` coincides with the
composition of `AlgebraicIndependent.aevalEquivField` with the subfield inclusion of
`IntermediateField.adjoin K (Set.range X)` into `Ω`. -/
lemma fractionRingLiftOfAlgIndep_eq_val_comp_aevalEquivField {X : ι → Ω}
    (hX : AlgebraicIndependent K X) :
    fractionRingLiftOfAlgIndep hX =
      (IntermediateField.adjoin K (Set.range X)).val.comp hX.aevalEquivField.toAlgHom :=
  AlgHom.ext fun a ↦ (hX.aevalEquivField_apply_coe a).symm

/-- On polynomial elements `P : MvPolynomial ι K`,
`PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` agrees with `MvPolynomial.aeval X P`. -/
@[simp, grind =]
lemma fractionRingLiftOfAlgIndep_algebraMap {X : ι → Ω} (hX : AlgebraicIndependent K X)
    (P : _root_.MvPolynomial ι K) :
    fractionRingLiftOfAlgIndep hX
      (algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K)) P) =
      _root_.MvPolynomial.aeval X P :=
  IsFractionRing.lift_algebraMap (algebraicIndependent_iff_injective_aeval.mp hX) P

/-- On scalars `c : K`, `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` agrees with
`algebraMap K Ω c`. -/
lemma fractionRingLiftOfAlgIndep_C {X : ι → Ω} (hX : AlgebraicIndependent K X) (c : K) :
    fractionRingLiftOfAlgIndep hX
      (algebraMap K (FractionRing (_root_.MvPolynomial ι K)) c) =
      algebraMap K Ω c :=
  (fractionRingLiftOfAlgIndep hX).commutes c

/-- On polynomial coordinate images `algebraMap _ _ (MvPolynomial.X i)`,
`PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` evaluates to `X i`. -/
lemma fractionRingLiftOfAlgIndep_X {X : ι → Ω} (hX : AlgebraicIndependent K X) (i : ι) :
    fractionRingLiftOfAlgIndep hX
      (algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K))
        (_root_.MvPolynomial.X i)) =
      X i := by
  rw [fractionRingLiftOfAlgIndep_algebraMap, _root_.MvPolynomial.aeval_X]

/-- On canonical rational function field coordinates `PaperLib.MvPolynomial.fractionRingX K ι i`,
`PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` evaluates to `X i`. -/
lemma fractionRingLiftOfAlgIndep_fractionRingX {X : ι → Ω} (hX : AlgebraicIndependent K X)
    (i : ι) :
    fractionRingLiftOfAlgIndep hX (fractionRingX K ι i) = X i := by
  rw [fractionRingX_apply, fractionRingLiftOfAlgIndep_X]

/-- For any polynomial `P : MvPolynomial ι K` and any non-zero denominator polynomial
`Q : MvPolynomial ι K`, the evaluation `MvPolynomial.aeval X Q` at an algebraically independent
family `X` is non-zero and `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` sends the
fraction of `P` by `Q` to `MvPolynomial.aeval X P / MvPolynomial.aeval X Q`. -/
lemma fractionRingLiftOfAlgIndep_div {X : ι → Ω} (hX : AlgebraicIndependent K X)
    (P : _root_.MvPolynomial ι K) {Q : _root_.MvPolynomial ι K} (hQ : Q ≠ 0) :
    _root_.MvPolynomial.aeval X Q ≠ 0 ∧
      fractionRingLiftOfAlgIndep hX
        (algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K)) P /
          algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K)) Q) =
        _root_.MvPolynomial.aeval X P / _root_.MvPolynomial.aeval X Q := by
  refine ⟨fun h ↦ hQ (algebraicIndependent_iff.mp hX Q h), ?_⟩
  rw [map_div₀, fractionRingLiftOfAlgIndep_algebraMap, fractionRingLiftOfAlgIndep_algebraMap]

/-- The canonical embedding `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` is injective. -/
theorem fractionRingLiftOfAlgIndep_injective {X : ι → Ω} (hX : AlgebraicIndependent K X) :
    Function.Injective (fractionRingLiftOfAlgIndep hX) :=
  (fractionRingLiftOfAlgIndep hX).injective

/-- Every polynomial evaluation `MvPolynomial.aeval X P` lies in the intermediate field
`IntermediateField.adjoin K (Set.range X)`. -/
lemma aeval_mem_adjoin_range (X : ι → Ω) (P : _root_.MvPolynomial ι K) :
    _root_.MvPolynomial.aeval X P ∈ IntermediateField.adjoin K (Set.range X) :=
  Algebra.adjoin_le (IntermediateField.subset_adjoin K (Set.range X))
    (Algebra.adjoin_range_eq_range_aeval K X ▸ ⟨P, rfl⟩)

/-- The field range of `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` in `Ω` is the
intermediate field `IntermediateField.adjoin K (Set.range X)` generated by `X`. -/
@[simp]
theorem fieldRange_fractionRingLiftOfAlgIndep {X : ι → Ω} (hX : AlgebraicIndependent K X) :
    (fractionRingLiftOfAlgIndep hX).fieldRange = IntermediateField.adjoin K (Set.range X) :=
  IsFractionRing.algHom_fieldRange_eq_of_comp_eq_of_range_eq (g := _root_.MvPolynomial.aeval X)
    (RingHom.ext (fractionRingLiftOfAlgIndep_algebraMap hX))
    (Algebra.adjoin_range_eq_range_aeval K X).symm

/-- Universal uniqueness of `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep`: a `K`-algebra
homomorphism `φ : FractionRing (MvPolynomial ι K) →ₐ[K] Ω` equals
`PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep hX` if and only if `φ` sends each canonical
coordinate `PaperLib.MvPolynomial.fractionRingX K ι i` to `X i`. -/
theorem eq_fractionRingLiftOfAlgIndep_iff {X : ι → Ω} (hX : AlgebraicIndependent K X)
    (φ : FractionRing (_root_.MvPolynomial ι K) →ₐ[K] Ω) :
    φ = fractionRingLiftOfAlgIndep hX ↔ ∀ i : ι, φ (fractionRingX K ι i) = X i := by
  refine ⟨fun h i ↦ h ▸ fractionRingLiftOfAlgIndep_fractionRingX hX i, fun hφ ↦ ?_⟩
  have hpoly : φ.comp (IsScalarTower.toAlgHom K (_root_.MvPolynomial ι K)
      (FractionRing (_root_.MvPolynomial ι K))) = _root_.MvPolynomial.aeval X :=
    _root_.MvPolynomial.algHom_ext fun i ↦ by simpa using hφ i
  apply AlgHom.ext
  intro f
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := _root_.MvPolynomial ι K) f
  have hP : φ (algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K)) P) =
      _root_.MvPolynomial.aeval X P := DFunLike.congr_fun hpoly P
  have hQ : φ (algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K)) Q) =
      _root_.MvPolynomial.aeval X Q := DFunLike.congr_fun hpoly Q
  rw [map_div₀, map_div₀, hP, hQ, fractionRingLiftOfAlgIndep_algebraMap,
    fractionRingLiftOfAlgIndep_algebraMap]

end FractionRingLift

section RationalFunctionFieldCoordinates

/-- Evaluating any multivariate polynomial `P : MvPolynomial ι K` at the canonical rational
function field coordinates `PaperLib.MvPolynomial.fractionRingX K ι` coincides with the
localization map `algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) P`. -/
@[simp, grind =]
lemma aeval_fractionRingX (K ι : Type*) [Field K] (P : _root_.MvPolynomial ι K) :
    _root_.MvPolynomial.aeval (fractionRingX K ι) P =
      algebraMap (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K)) P := by
  induction P using _root_.MvPolynomial.induction_on with
  | C a =>
    rw [_root_.MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply K (_root_.MvPolynomial ι K)
        (FractionRing (_root_.MvPolynomial ι K)),
      _root_.MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, _root_.MvPolynomial.aeval_X, fractionRingX_apply]

/-- The canonical coordinate family `PaperLib.MvPolynomial.fractionRingX K ι` in
`FractionRing (MvPolynomial ι K)` is algebraically independent over `K`. -/
theorem algebraicIndependent_fractionRingX (K ι : Type*) [Field K] :
    AlgebraicIndependent K (fractionRingX K ι) := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  rw [aeval_fractionRingX, aeval_fractionRingX] at hpq
  exact IsFractionRing.injective
    (_root_.MvPolynomial ι K) (FractionRing (_root_.MvPolynomial ι K)) hpq

/-- Evaluating `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep` for the canonical coordinate
family `PaperLib.MvPolynomial.fractionRingX K ι` at any `f : FractionRing (MvPolynomial ι K)`
returns `f`. -/
theorem fractionRingLiftOfAlgIndep_fractionRingX_apply (K ι : Type*) [Field K]
    (f : FractionRing (_root_.MvPolynomial ι K)) :
    fractionRingLiftOfAlgIndep (algebraicIndependent_fractionRingX K ι) f = f := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (A := _root_.MvPolynomial ι K) f
  rw [map_div₀, fractionRingLiftOfAlgIndep_algebraMap, fractionRingLiftOfAlgIndep_algebraMap,
    aeval_fractionRingX, aeval_fractionRingX]

/-- For the canonical coordinate family `PaperLib.MvPolynomial.fractionRingX K ι`, the induced
rational function field lift `PaperLib.MvPolynomial.fractionRingLiftOfAlgIndep` is the identity
`K`-algebra homomorphism on `FractionRing (MvPolynomial ι K)`. -/
@[simp]
theorem fractionRingLiftOfAlgIndep_fractionRingX_eq_id (K ι : Type*) [Field K] :
    fractionRingLiftOfAlgIndep (algebraicIndependent_fractionRingX K ι) =
      AlgHom.id K (FractionRing (_root_.MvPolynomial ι K)) :=
  AlgHom.ext (fractionRingLiftOfAlgIndep_fractionRingX_apply K ι)

/-- The intermediate field generated over `K` by the canonical coordinate family
`PaperLib.MvPolynomial.fractionRingX K ι` is the entire rational function field
`⊤ : IntermediateField K (FractionRing (MvPolynomial ι K))`. -/
@[simp]
theorem adjoin_range_fractionRingX_eq_top (K ι : Type*) [Field K] :
    IntermediateField.adjoin K (Set.range (fractionRingX K ι)) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  rw [← fieldRange_fractionRingLiftOfAlgIndep (algebraicIndependent_fractionRingX K ι)]
  exact ⟨f, fractionRingLiftOfAlgIndep_fractionRingX_apply K ι f⟩

/-- The canonical coordinate family `PaperLib.MvPolynomial.fractionRingX K ι` forms a
transcendence basis of `FractionRing (MvPolynomial ι K)` over `K`. -/
theorem isTranscendenceBasis_fractionRingX (K ι : Type*) [Field K] :
    IsTranscendenceBasis K (fractionRingX K ι) := by
  have : Algebra.IsAlgebraic (_root_.MvPolynomial ι K)
      (FractionRing (_root_.MvPolynomial ι K)) :=
    IsLocalization.isAlgebraic (FractionRing (_root_.MvPolynomial ι K))
      (nonZeroDivisors (_root_.MvPolynomial ι K))
  exact (IsTranscendenceBasis.mvPolynomial ι K).algebraMap_comp

/-- The transcendence degree of the multivariate rational function field
`FractionRing (MvPolynomial ι K)` over `K` equals the lifted cardinality `Cardinal.lift.{u} (#ι)`.
-/
@[simp]
theorem trdeg_fractionRing (K : Type u) (ι : Type v) [Field K] :
    Algebra.trdeg K (FractionRing (_root_.MvPolynomial ι K)) = Cardinal.lift.{u} (#ι) := by
  have h := (isTranscendenceBasis_fractionRingX K ι).lift_cardinalMk_eq_trdeg.symm
  rwa [Cardinal.lift_id', ← Cardinal.lift_lift.{v}, Cardinal.lift_id] at h

/-- Every canonical coordinate generator `PaperLib.MvPolynomial.fractionRingX K ι i` in
`FractionRing (MvPolynomial ι K)` is non-zero. -/
theorem fractionRingX_ne_zero (K : Type*) {ι : Type*} [Field K] (i : ι) :
    fractionRingX K ι i ≠ 0 := by
  rw [fractionRingX_apply]
  exact (map_ne_zero_iff _
    (IsFractionRing.injective (_root_.MvPolynomial ι K)
      (FractionRing (_root_.MvPolynomial ι K)))).mpr
    (_root_.MvPolynomial.X_ne_zero i)

/-- Every canonical coordinate generator `PaperLib.MvPolynomial.fractionRingX K ι i` in
`FractionRing (MvPolynomial ι K)` is transcendental over `K`. -/
theorem transcendental_fractionRingX (K : Type*) {ι : Type*} [Field K] (i : ι) :
    Transcendental K (fractionRingX K ι i) :=
  (algebraicIndependent_fractionRingX K ι).transcendental i

/-- No canonical coordinate generator `PaperLib.MvPolynomial.fractionRingX K ι i` lies in the base
field `⊥ : IntermediateField K (FractionRing (MvPolynomial ι K))`. -/
theorem fractionRingX_notMem_bot (K : Type*) {ι : Type*} [Field K] (i : ι) :
    fractionRingX K ι i ∉
      (⊥ : IntermediateField K (FractionRing (_root_.MvPolynomial ι K))) := by
  rw [IntermediateField.mem_bot]
  rintro ⟨c, hc⟩
  exact transcendental_fractionRingX K i (hc ▸ isAlgebraic_algebraMap c)

/-- Each simple coordinate subfield `K⟮PaperLib.MvPolynomial.fractionRingX K ι i⟯` strictly
contains the base field `⊥`. -/
theorem bot_lt_adjoin_fractionRingX (K : Type*) {ι : Type*} [Field K] (i : ι) :
    (⊥ : IntermediateField K (FractionRing (_root_.MvPolynomial ι K))) <
      K⟮fractionRingX K ι i⟯ :=
  lt_of_le_of_ne bot_le fun h ↦
    fractionRingX_notMem_bot K i (h ▸ mem_adjoin_simple_self K _)

/-- For any subset `s : Set ι` of indices, the complementary canonical coordinates
`fun j : ↥sᶜ ↦ PaperLib.MvPolynomial.fractionRingX K ι j` are algebraically independent over the
intermediate field `IntermediateField.adjoin K (PaperLib.MvPolynomial.fractionRingX K ι '' s)`
generated by the coordinates in `s`. -/
theorem algebraicIndependent_fractionRingX_compl (K : Type*) {ι : Type*} [Field K] (s : Set ι) :
    AlgebraicIndependent
      ↥(IntermediateField.adjoin K (fractionRingX K ι '' s))
      (fun j : ↥sᶜ ↦ fractionRingX K ι j) :=
  IntermediateField.algebraicIndependent_adjoin_iff.mpr
    ((AlgebraicIndependent.iff_adjoin_image s).mp (algebraicIndependent_fractionRingX K ι)).2

/-- In the bivariate rational function field `FractionRing (MvPolynomial (Fin 2) K)`, the second
coordinate generator `PaperLib.MvPolynomial.fractionRingX K (Fin 2) 1` is algebraically independent
over the intermediate field `K⟮PaperLib.MvPolynomial.fractionRingX K (Fin 2) 0⟯` generated by the
first coordinate. -/
theorem algebraicIndependent_fractionRingX_finTwo_one_over_zero (K : Type*) [Field K] :
    AlgebraicIndependent ↥K⟮fractionRingX K (Fin 2) 0⟯
      (fun _ : Unit ↦ fractionRingX K (Fin 2) 1) := by
  have h := (algebraicIndependent_fractionRingX_compl K {(0 : Fin 2)}).comp
    (fun _ : Unit ↦ (⟨1, by decide⟩ : ↥(({(0 : Fin 2)} : Set (Fin 2))ᶜ)))
    (Function.injective_of_subsingleton _)
  rwa [Set.image_singleton] at h

end RationalFunctionFieldCoordinates

end MvPolynomial

end PaperLib
