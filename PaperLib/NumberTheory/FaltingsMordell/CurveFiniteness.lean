module

public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.EffectiveDivisors
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.PointedPrestable
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.SeparatingCover
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.Curve37a1
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
public import TauCeti.FieldTheory.FunctionField.Different.Divisor

import PaperLib.AlgebraicGeometry.AbelianVariety.JacobianCartier
import PaperLib.AlgebraicGeometry.RationalPoint.Projective
import PaperLib.NumberTheory.EllipticCurve.FaltingsMordell.MordellLang
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.ConstantExtension
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Two
import TauCeti.RingTheory.FiniteType.AlgHom

/-!
# Faltings's Theorem on Algebraic Curves, Riemann--Hurwitz Escalation, and the Genus Trichotomy

This module formulates the scheme-theoretic Faltings--Mordell property over an arbitrary field `K`
(`HasFaltingsMordell K`), deduces Faltings's theorem over algebraic number fields
(`hasFaltingsMordell_of_numberField`) as a `@[megatheorem_corollary]` from Albanese existence for
pointed smooth proper curves (`exists_albanese_of_smoothProperCurve`) and Faltings's subvariety /
Mordell--Lang theorem (`faltings_abelianSubvariety_corollaries`), together with its further
`@[megatheorem_corollary]` consequences, and establishes unconditionally (under standard Lean
axioms):

1. **Cohomological genus finiteness instances**: automatic `FiniteDimensional` instances on
   `H¹(X, 𝒪_X)` for smooth proper connected curves, smooth proper geometrically integral curves,
   and regular proper integral curves, allowing `X.genus K` to elaborate without manual finiteness
   plumbing.
2. **Functoriality and finite-field validity**: finite-fiber and preimmersion pullback of rational
   point finiteness, stability of curve hypotheses and cohomological genus under arbitrary field
   extensions (`K ↪ L`) together with base-change descent of `HasFaltingsMordell`, unconditional
   finiteness of `K`-rational points on quasi-compact locally-of-finite-type schemes over finite
   fields (`instHasFaltingsMordellOfFinite`, `hasFaltingsMordell_zmod`), and failure of
   `HasFaltingsMordell` over algebraically closed fields of characteristic different from `2` and
   `5`.
3. **Riemann--Hurwitz genus escalation**: hyperbolic Euler-characteristic supermultiplicativity
   `[F' : F] * (g(F) - 1) ≤ g(F') - 1`, monotonicity `g(F) ≤ g(F')`, strict higher-genus growth
   `[F' : F] + 1 ≤ g(F')` and `g(F) < g(F')` when `g(F) ≥ 2` and `[F' : F] ≥ 2`, and entry of
   ramified elliptic covers (`g(F) = 1`, `Diff(F'/F) ≠ 0`) into the Faltings regime `g(F') ≥ 2`.
4. **Sharpness across the genus trichotomy**:
   - In genus `g(X) = 0` over any infinite field `K`, a regular proper curve `X` has infinitely
     many `K`-rational points if and only if `X(K)` is nonempty, in which case `X(K) ≃ OnePoint K`
     (witnessed by `ℙ¹_K` of genus `0`).
   - In genus `g = 1` over any field `K`, the projective Weierstrass model `W.projModel` of an
     elliptic curve `W` is proper, smooth of relative dimension `1`, and geometrically integral of
     genus `1` with `W.projModel(K) ≃ W.toAffine.Point`; specialized to Cremona curve `37a1`
     (`y² + y = x³ - x`) over `ℚ`, the point `P₀ = (0, 0)` has infinite additive order, strictly
     positive canonical Néron--Tate height, and generates infinitely many `ℚ`-rational points on the
     projective scheme.

## Main definitions

- `AlgebraicGeometry.HasFaltingsMordell`: the Faltings--Mordell property for a field `K` (with
  `AlgebraicGeometry.hasFaltingsMordell_iff` and
  `AlgebraicGeometry.HasFaltingsMordell.finite_rationalPoint_of_two_le_genus`).
- `AlgebraicGeometry.rationalPointBaseChangeEmbed`, `AlgebraicGeometry.rationalPointPullbackEmbed`:
  injective scalar-extension embeddings of `K`-rational points into base-change pullbacks over
  field extensions `K ↪ L`.
- `AlgebraicGeometry.rationalPointProjModelEquiv`: canonical equivalence between the `K`-rational
  points of the projective Weierstrass scheme `W.projModel` and `W.toAffine.Point`.

## Main results

- Cohomological genus finiteness instances:
  `AlgebraicGeometry.instFiniteDimensionalCohomologyOneTrivialOfSmooth`,
  `AlgebraicGeometry.instFiniteDimensionalCohomologyOneTrivialOfGeometricallyIntegral`,
  `AlgebraicGeometry.instFiniteDimensionalCohomologyOneTrivialOfIsCurveOver`.
- Faltings's theorem (`megatheorem`) and `@[megatheorem_corollary]` consequences:
  `AlgebraicGeometry.hasFaltingsMordell_of_numberField`,
  `AlgebraicGeometry.hasFaltingsMordell_rat`,
  `AlgebraicGeometry.finite_rationalPoint_of_numberField`,
  `AlgebraicGeometry.finite_rationalPoint_of_finite_fibers_of_numberField`,
  `AlgebraicGeometry.finite_rationalPoint_of_isPreimmersion_of_numberField`,
  `AlgebraicGeometry.hasFaltingsMordell_of_ringHom_numberField`.
- Functoriality, base-change descent, finite-field validity, and algebraically closed field
  separation (under standard Lean axioms):
  `AlgebraicGeometry.finite_rationalPoint_of_finite_fibers`,
  `AlgebraicGeometry.finite_rationalPoint_of_isPreimmersion`,
  `AlgebraicGeometry.isProper_of_isPullback_specMap`,
  `AlgebraicGeometry.smoothOfRelativeDimension_one_of_isPullback_specMap`,
  `AlgebraicGeometry.geometricallyIntegral_of_isPullback_specMap`,
  `AlgebraicGeometry.genus_eq_of_isPullback_specMap`,
  `AlgebraicGeometry.instIsProperPullbackOver`,
  `AlgebraicGeometry.instSmoothOfRelativeDimensionPullbackOver`,
  `AlgebraicGeometry.instGeometricallyIntegralPullbackOver`,
  `AlgebraicGeometry.isPullback_pullback_specMap`,
  `AlgebraicGeometry.genus_pullback_specMap_eq`,
  `AlgebraicGeometry.rationalPointBaseChangeEmbed_injective`,
  `AlgebraicGeometry.rationalPointPullbackEmbed_injective`,
  `AlgebraicGeometry.HasFaltingsMordell.of_fieldExtension`,
  `AlgebraicGeometry.HasFaltingsMordell.of_ringHom`,
  `AlgebraicGeometry.hasFaltingsMordell_congr`,
  `AlgebraicGeometry.finite_rationalPoint_of_finite`,
  `AlgebraicGeometry.instHasFaltingsMordellOfFinite`,
  `AlgebraicGeometry.hasFaltingsMordell_zmod`,
  `AlgebraicGeometry.not_hasFaltingsMordell_of_isAlgClosed`,
  `AlgebraicGeometry.not_hasFaltingsMordell_algebraicClosure_rat`.
- Riemann--Hurwitz genus escalation (under standard Lean axioms):
  `TauCeti.finrank_mul_genus_sub_one_le`, `TauCeti.genus_le_genus_of_same_constants`,
  `TauCeti.finrank_add_one_le_genus`, `TauCeti.three_le_genus_of_two_le_genus`,
  `TauCeti.genus_lt_genus_of_two_le_genus`,
  `TauCeti.two_le_genus_of_genus_eq_one_of_different_ne_zero`.
- Sharpness across genus `0` and genus `1` (under standard Lean axioms):
  `AlgebraicGeometry.nonempty_rationalPoint_equiv_onePoint_of_genus_eq_zero`,
  `AlgebraicGeometry.rationalPoint_nonempty_iff_infinite_of_genus_eq_zero`,
  `AlgebraicGeometry.genus_projectiveLine_eq_zero`,
  `AlgebraicGeometry.infinite_rationalPoint_projectiveLine`,
  `AlgebraicGeometry.isProper_projModel_over`,
  `AlgebraicGeometry.smoothOfRelativeDimension_one_projModel_over`,
  `AlgebraicGeometry.geometricallyIntegral_projModel_over`,
  `AlgebraicGeometry.genus_projModel_eq_one`,
  `AlgebraicGeometry.genus_projModel_curve37a1_rat`,
  `AlgebraicGeometry.canonicalHeight_curve37a1Point_pos`,
  `AlgebraicGeometry.infinite_rationalPoint_curve37a1`.

## References

- G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. **73**
  (1983), no. 3, 349--366, DOI `10.1007/BF01388432`, Satz 7 (erratum: Invent. Math. **75**
  (1984), 381, DOI `10.1007/BF01388572`).
- G. Faltings, *Finiteness theorems for abelian varieties over number fields* (translated by
  E. Shipz), in *Arithmetic Geometry* (G. Cornell and J. H. Silverman, eds.), Springer-Verlag,
  New York, 1986, pp. 9--27, DOI `10.1007/978-1-4613-8655-1_2`, Theorem 7.
- G. Faltings and G. Wüstholz (eds.), *Rational Points* (Seminar Bonn/Wuppertal 1983/84), Aspects
  of Mathematics, Vol. E6, Vieweg+Teubner, Braunschweig, 1984,
  DOI `10.1007/978-3-322-83918-3`.
- M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics, Vol. 201, Springer-Verlag, New York, 2000, DOI `10.1007/978-1-4612-1210-2`.
- Q. Liu, *Algebraic Geometry and Arithmetic Curves* (translated by R. Erné), Oxford Graduate
  Texts in Mathematics, Vol. 6, Oxford University Press, Oxford, 2002,
  DOI `10.1093/oso/9780198502845.001.0001`.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics, Vol. 52, Springer-Verlag,
  New York, 1977, DOI `10.1007/978-1-4757-3849-0`.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics,
  Vol. 106, Springer, New York, 2009, DOI `10.1007/978-0-387-09494-6`.
* Hisaaki Endo, Kazunori Iwaki, Andrei Pajitnov, *Cappell-Shaneson polynomials*,
  arXiv:2507.10885 (2025) (source licensed under CC BY 4.0).

## Tags

Faltings theorem, Mordell conjecture, rational points, algebraic curves, Riemann-Hurwitz, genus
-/

public noncomputable section

open PaperLib.AlgebraicGeometry.AbelianVariety
open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### 1. Automatic finite-dimensionality instances for cohomological curve genus -/

/-- The first structure-sheaf cohomology `H¹(X, 𝒪_X)` of a smooth proper connected curve over a
field `K` is finite-dimensional over `K`, enabling `X.genus K` without manual finiteness
hypotheses. -/
instance instFiniteDimensionalCohomologyOneTrivialOfSmooth (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [ConnectedSpace X] :
    FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj 1) :=
  TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_smooth K X

/-- The first structure-sheaf cohomology `H¹(X, 𝒪_X)` of a smooth proper geometrically integral
curve over a field `K` is finite-dimensional over `K`. -/
instance instFiniteDimensionalCohomologyOneTrivialOfGeometricallyIntegral (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyIntegral (X ↘ Spec (.of K))] :
    FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj 1) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  infer_instance

/-- The first structure-sheaf cohomology `H¹(X, 𝒪_X)` of a regular proper integral curve over a
field `K` (`X.IsCurveOver K` with discrete valuation stalks at codimension-one points) is
finite-dimensional over `K`. -/
instance instFiniteDimensionalCohomologyOneTrivialOfIsCurveOver (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K]
    [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
      IsDiscreteValuationRing (X.presheaf.stalk (y : X))] :
    FiniteDimensional K
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj 1) :=
  TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_isProper K
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one K)

/-! ### 2. The Faltings--Mordell property and Faltings's theorem -/

/-- A field `K` satisfies the **Faltings--Mordell property** if every scheme `X` over `Spec K`
whose structure morphism `X ⟶ Spec K` is proper, smooth of relative dimension `1`, and
geometrically integral, and whose cohomological genus `X.genus K = dim_K H¹(X, 𝒪_X)` is at least
`2`, has only finitely many `K`-rational points. -/
@[mk_iff]
class HasFaltingsMordell (K : Type u) [Field K] : Prop where
  /-- Every smooth proper geometrically integral curve over `K` of genus at least `2` has finitely
  many `K`-rational points. -/
  finite_rationalPoint :
    ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
      [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
      [GeometricallyIntegral (X ↘ Spec (.of K))],
      2 ≤ X.genus K → Finite ((X ↘ Spec (.of K)).RationalPoint K)

attribute [grind =] hasFaltingsMordell_iff

/-- Over a field `K` satisfying `HasFaltingsMordell K`, any proper, smooth of relative dimension
`1`, geometrically integral scheme `X` over `Spec K` with `2 ≤ X.genus K` has finitely many
`K`-rational points. -/
theorem HasFaltingsMordell.finite_rationalPoint_of_two_le_genus {K : Type u} [Field K]
    [HasFaltingsMordell K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyIntegral (X ↘ Spec (.of K))] (hg : 2 ≤ X.genus K) :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) :=
  HasFaltingsMordell.finite_rationalPoint X hg

section FaltingsMordellFromMordellLang

open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj Hom

private lemma eq_genericPoint_of_not_isClosed_singleton {C : Type*} [TopologicalSpace C]
    [T0Space C] [QuasiSober C] [IrreducibleSpace C] (hdim : topologicalKrullDim C = 1) {c : C}
    (hc : ¬ IsClosed ({c} : Set C)) : c = genericPoint C := by
  by_contra hne
  have hnot_eq : closure ({c} : Set C) ≠ {c} := fun h ↦ hc (h ▸ isClosed_closure)
  have hex : ∃ c' ∈ closure ({c} : Set C), c' ≠ c := by
    by_contra hall
    push Not at hall
    exact hnot_eq (Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx))
      subset_closure)
  obtain ⟨c', hc'mem, hc'ne⟩ := hex
  let F₀ : TopologicalSpace.IrreducibleCloseds C :=
    ⟨closure {c'}, isIrreducible_singleton.closure, isClosed_closure⟩
  let F₁ : TopologicalSpace.IrreducibleCloseds C :=
    ⟨closure {c}, isIrreducible_singleton.closure, isClosed_closure⟩
  let F₂ : TopologicalSpace.IrreducibleCloseds C :=
    ⟨closure {genericPoint C}, isIrreducible_singleton.closure, isClosed_closure⟩
  have h01 : F₀ < F₁ := by
    refine lt_of_le_of_ne ?_ ?_
    · exact closure_minimal (Set.singleton_subset_iff.mpr hc'mem) isClosed_closure
    · intro heq
      have hcl : closure ({c'} : Set C) = closure ({c} : Set C) := congrArg (·.carrier) heq
      exact hc'ne (Specializes.antisymm (specializes_iff_closure_subset.mpr hcl.ge)
        (specializes_iff_closure_subset.mpr hcl.le)).eq
  have h12 : F₁ < F₂ := by
    refine lt_of_le_of_ne ?_ ?_
    · refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      change c ∈ closure ({genericPoint C} : Set C)
      rw [genericPoint_closure C]
      trivial
    · intro heq
      have hcl : closure ({c} : Set C) = closure ({genericPoint C} : Set C) :=
        congrArg (·.carrier) heq
      exact hne (Specializes.antisymm (specializes_iff_closure_subset.mpr hcl.ge)
        (specializes_iff_closure_subset.mpr hcl.le)).eq
  let p : LTSeries (TopologicalSpace.IrreducibleCloseds C) :=
    { length := 2
      toFun := ![F₀, F₁, F₂]
      step := fun i ↦ by fin_cases i <;> assumption }
  have hle : (2 : WithBot ℕ∞) ≤ topologicalKrullDim C := by
    have : Nonempty (TopologicalSpace.IrreducibleCloseds C) := ⟨F₀⟩
    change ((p.length : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
    rw [Order.krullDim_eq_iSup_length]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun q : LTSeries _ ↦ (q.length : ℕ∞)) p)
  rw [hdim] at hle
  exact absurd hle (by decide)

private lemma eq_image_genericPoint_of_not_isClosed_singleton {C Y : Type*}
    [TopologicalSpace C] [TopologicalSpace Y] [T0Space C] [QuasiSober C] [IrreducibleSpace C]
    (hdim : topologicalKrullDim C = 1) {f : C → Y} (hclosed : IsClosedMap f) {y : Y}
    (hy : y ∈ Set.range f) (hny : ¬ IsClosed ({y} : Set Y)) : y = f (genericPoint C) := by
  obtain ⟨c, rfl⟩ := hy
  have hnc : ¬ IsClosed ({c} : Set C) := fun hc ↦ by
    have := hclosed {c} hc
    rw [Set.image_singleton] at this
    exact hny this
  rw [eq_genericPoint_of_not_isClosed_singleton hdim hnc]

private lemma topologicalKrullDim_le_one_of_surjective_closedMap {C Y : Type*}
    [TopologicalSpace C] [TopologicalSpace Y] [T0Space C] [QuasiSober C] [IrreducibleSpace C]
    [QuasiSober Y] (hdim : topologicalKrullDim C = 1) {f : C → Y}
    (hclosed : IsClosedMap f) (hsurj : Function.Surjective f) :
    topologicalKrullDim Y ≤ 1 := by
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds Y) ≤ 1
  by_cases hne : Nonempty (TopologicalSpace.IrreducibleCloseds Y)
  · rw [Order.krullDim_eq_iSup_length]
    change ((⨆ p : LTSeries (TopologicalSpace.IrreducibleCloseds Y), (p.length : ℕ∞) : ℕ∞) :
      WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞)
    rw [WithBot.coe_le_coe]
    refine iSup_le fun p ↦ ?_
    by_contra hgt
    have h2 : 2 ≤ p.length := by
      have : ¬ (p.length : ℕ∞) ≤ 1 := hgt
      exact_mod_cast not_le.mp this
    let i₀ : Fin (p.length + 1) := ⟨0, by omega⟩
    let i₁ : Fin (p.length + 1) := ⟨1, by omega⟩
    let i₂ : Fin (p.length + 1) := ⟨2, by omega⟩
    have h01 : p i₀ < p i₁ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h12 : p i₁ < p i₂ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
    let g₁ : Y := (p i₁).isIrreducible.genericPoint
    let g₂ : Y := (p i₂).isIrreducible.genericPoint
    have hg₁_cl : closure ({g₁} : Set Y) = (p i₁ : Set Y) :=
      (p i₁).isIrreducible.isGenericPoint_genericPoint (p i₁).isClosed
    have hg₂_cl : closure ({g₂} : Set Y) = (p i₂ : Set Y) :=
      (p i₂).isIrreducible.isGenericPoint_genericPoint (p i₂).isClosed
    have hng₁ : ¬ IsClosed ({g₁} : Set Y) := by
      intro hcl
      rw [hcl.closure_eq] at hg₁_cl
      obtain ⟨y₀, hy₀⟩ := (p i₀).isIrreducible.nonempty
      have hy₀_mem : y₀ ∈ (p i₁ : Set Y) := h01.le hy₀
      rw [← hg₁_cl, Set.mem_singleton_iff] at hy₀_mem
      have hsub : (p i₁ : Set Y) ⊆ (p i₀ : Set Y) := by
        rw [← hg₁_cl, Set.singleton_subset_iff, ← hy₀_mem]
        exact hy₀
      exact h01.not_ge hsub
    have hng₂ : ¬ IsClosed ({g₂} : Set Y) := by
      intro hcl
      rw [hcl.closure_eq] at hg₂_cl
      have hg₁_in_p1 : g₁ ∈ (p i₁ : Set Y) := by
        rw [← hg₁_cl]
        exact subset_closure rfl
      have hg₁_mem : g₁ ∈ (p i₂ : Set Y) := h12.le hg₁_in_p1
      rw [← hg₂_cl, Set.mem_singleton_iff] at hg₁_mem
      have hsub : (p i₂ : Set Y) ⊆ (p i₁ : Set Y) := by
        rw [← hg₂_cl, Set.singleton_subset_iff, ← hg₁_mem]
        exact hg₁_in_p1
      exact h12.not_ge hsub
    have heq₁ : g₁ = f (genericPoint C) :=
      eq_image_genericPoint_of_not_isClosed_singleton hdim hclosed (hsurj g₁) hng₁
    have heq₂ : g₂ = f (genericPoint C) :=
      eq_image_genericPoint_of_not_isClosed_singleton hdim hclosed (hsurj g₂) hng₂
    have hcarrier : (p i₁ : Set Y) = (p i₂ : Set Y) := by
      rw [← hg₁_cl, ← hg₂_cl, heq₁, heq₂]
    exact h12.ne (SetLike.coe_injective hcarrier)
  · have hbot : Order.krullDim (TopologicalSpace.IrreducibleCloseds Y) = ⊥ :=
      not_ne_iff.mp (fun h ↦ hne (Order.krullDim_ne_bot_iff.mp h))
    rw [hbot]
    exact bot_le

private lemma finite_of_isClosed_ne_univ {C : Type*} [TopologicalSpace C]
    [T0Space C] [QuasiSober C] [IrreducibleSpace C] [TopologicalSpace.NoetherianSpace C]
    (hdim : topologicalKrullDim C = 1) {F : Set C} (hF : IsClosed F) (hne : F ≠ Set.univ) :
    F.Finite := by
  obtain ⟨S, hSirr, hSsup⟩ := TopologicalSpace.NoetherianSpace.exists_finset_irreducible ⟨F, hF⟩
  have hF_eq : F = ⋃ k ∈ S, (k : Set C) := by
    have h1 : F = ⋃ i ∈ S, closure (i : Set C) := by
      simpa [Finset.sup_id_eq_sSup] using congrArg (·.carrier) hSsup
    rw [h1]
    refine Set.iUnion₂_congr fun k _ ↦ k.isClosed.closure_eq
  rw [hF_eq]
  refine S.finite_toSet.biUnion fun k hk ↦ ?_
  have hkirr : IsIrreducible (k : Set C) := hSirr ⟨k, hk⟩
  let z : C := hkirr.genericPoint
  have hz_cl : closure ({z} : Set C) = (k : Set C) :=
    hkirr.isGenericPoint_genericPoint k.isClosed
  have hz_ne : z ≠ genericPoint C := by
    intro heq
    have hk_univ : (k : Set C) = Set.univ := by rw [← hz_cl, heq, genericPoint_closure C]
    have hsub : (k : Set C) ⊆ F := by
      rw [hF_eq]
      exact Set.subset_biUnion_of_mem hk
    exact hne (Set.eq_univ_of_univ_subset (hk_univ ▸ hsub))
  have hz_closed : IsClosed ({z} : Set C) := by
    by_contra hnc
    exact hz_ne (eq_genericPoint_of_not_isClosed_singleton hdim hnc)
  rw [← hz_cl, hz_closed.closure_eq]
  exact Set.finite_singleton z

private lemma idealSheaf_le_ker_of_range_subset_support {C Y : Scheme.{u}} [IsReduced C]
    (f : C ⟶ Y) (I : Y.IdealSheafData) (hsub : Set.range f ⊆ (I.support : Set Y)) :
    I ≤ f.ker := by
  have hvan := Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset f hsub
  rw [Scheme.IdealSheafData.vanishingIdeal_support] at hvan
  exact I.le_radical.trans hvan

private lemma algHom_to_base_subsingleton {K L : Type u} [Field K] [Field L] [Algebra K L]
    (φ₁ φ₂ : L →ₐ[K] K) : φ₁ = φ₂ := by
  ext x
  have hsurj : algebraMap K L (φ₂ x) = x :=
    φ₂.injective (by simp)
  calc
    φ₁ x = φ₁ (algebraMap K L (φ₂ x)) := by rw [hsurj]
    _ = φ₂ x := φ₁.commutes (φ₂ x)

private lemma rationalPoint_closedPoint_injective {K : Type u} [Field K]
    (C : Scheme.{u}) [C.Over (Spec (.of K))] :
    Function.Injective (fun p : (C ↘ Spec (.of K)).RationalPoint K ↦
      p.hom (IsLocalRing.closedPoint K)) := by
  intro p₁ p₂ h
  apply C.rationalPointEquivSigmaAlgHom.injective
  rcases h₁ : C.rationalPointEquivSigmaAlgHom p₁ with ⟨x₁, φ₁⟩
  rcases h₂ : C.rationalPointEquivSigmaAlgHom p₂ with ⟨x₂, φ₂⟩
  have hx : x₁ = x₂ := by
    have h1' : x₁ = p₁.hom (IsLocalRing.closedPoint K) :=
      (congrArg Sigma.fst h₁.symm).trans (Scheme.rationalPointEquivSigmaAlgHom_apply_fst p₁)
    have h2' : x₂ = p₂.hom (IsLocalRing.closedPoint K) :=
      (congrArg Sigma.fst h₂.symm).trans (Scheme.rationalPointEquivSigmaAlgHom_apply_fst p₂)
    exact h1'.trans (h.trans h2'.symm)
  subst hx
  congr 1
  exact algHom_to_base_subsingleton φ₁ φ₂

private lemma not_isClosed_genericPoint_of_dim_ne_zero {K : Type u} [Field K]
    (B' : AbelianVariety K) (hdim : B'.dim ≠ 0) :
    ¬ IsClosed ({genericPoint B'.toScheme} : Set B'.toScheme) := by
  have hpos :
      (0 : WithBot ℕ∞) < Order.krullDim (TopologicalSpace.IrreducibleCloseds B'.toScheme) := by
    have : Nonempty (TopologicalSpace.IrreducibleCloseds B'.toScheme) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ B'.toScheme, isClosed_univ⟩⟩
    exact lt_of_le_of_ne Order.krullDim_nonneg (Ne.symm hdim)
  obtain ⟨F₀, F₁, hlt⟩ := Order.krullDim_pos_iff.mp hpos
  intro hcl
  have huniv : ({genericPoint B'.toScheme} : Set B'.toScheme) = Set.univ := by
    rw [← hcl.closure_eq, genericPoint_closure B'.toScheme]
  have hsub : Subsingleton B'.toScheme := ⟨fun x y ↦ by
    have hx : x ∈ ({genericPoint B'.toScheme} : Set B'.toScheme) := huniv ▸ Set.mem_univ x
    have hy : y ∈ ({genericPoint B'.toScheme} : Set B'.toScheme) := huniv ▸ Set.mem_univ y
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm⟩
  have hF₀ : (F₀ : Set B'.toScheme) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy⟩ := F₀.isIrreducible.nonempty
      rwa [Subsingleton.elim x y]
  have hF₁ : (F₁ : Set B'.toScheme) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy⟩ := F₁.isIrreducible.nonempty
      rwa [Subsingleton.elim x y]
  exact hlt.ne (SetLike.coe_injective (hF₀.trans hF₁.symm))

private lemma albanese_image_isCosetFree {K : Type u} [Field K]
    (C : Scheme.{u}) [C.Over (Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))] (hg : 2 ≤ C.genus K)
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : IsAlbanese x₀ a) (hJdim : J.dim = (C.genus K : WithBot ℕ∞)) :
    IsCosetFree J a.left.ker := by
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
  have : IsReduced (Over.mk (C ↘ Spec (.of K))).left := inferInstanceAs (IsReduced C)
  have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
  have hCdim : topologicalKrullDim C = 1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one K
  have : IsProper a.left := by
    have hcomp : IsProper (a.left ≫ J.toOver.hom) := by
      simpa only [Over.mk_hom, a.w] using (inferInstance : IsProper (C ↘ Spec (.of K)))
    exact IsProper.of_comp a.left J.toOver.hom
  have hclosed_a : IsClosedMap a.left := a.left.isClosedMap
  have hsupp_Z : (a.left.ker.support : Set J.toScheme) = Set.range a.left := by
    rw [Scheme.Hom.support_ker a.left, hclosed_a.isClosed_range.closure_eq]
  rw [isCosetFree_iff]
  intro x B hB hle
  rw [isPositiveDimAbelianSubvariety_def] at hB
  obtain ⟨B', j, hB'dim, hci, rfl⟩ := hB
  let e : B'.toScheme ⟶ J.toScheme := Hom.toSchemeHom j ≫ (translateOver J x).hom.left
  have he_closed : Topology.IsClosedEmbedding e :=
    (translateOver J x).hom.left.homeomorph.isClosedEmbedding.comp
      (IsClosedImmersion.isClosedEmbedding (Hom.toSchemeHom j))
  let ηB : B'.toScheme := genericPoint B'.toScheme
  let ηcoset : J.toScheme := e ηB
  have hnot_closed_ηcoset : ¬ IsClosed ({ηcoset} : Set J.toScheme) := by
    intro hcl
    have hpre : e ⁻¹' {ηcoset} = {ηB} := by
      ext b
      simp [ηcoset, he_closed.injective.eq_iff]
    have : IsClosed ({ηB} : Set B'.toScheme) := hpre ▸ hcl.preimage e.continuous
    exact not_isClosed_genericPoint_of_dim_ne_zero B' hB'dim this
  have hsupp_tr : ((translateSubscheme J x (Hom.toSchemeHom j).ker).support : Set J.toScheme) =
      Set.range e := by
    rw [support_translateSubscheme]
    ext y
    simp only [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage,
      Scheme.Hom.support_ker (Hom.toSchemeHom j),
      (IsClosedImmersion.isClosedEmbedding (Hom.toSchemeHom j)).isClosed_range.closure_eq,
      Set.mem_range]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b, ?_⟩
      change (translateOver J x).hom.left ((Hom.toSchemeHom j) b) = y
      rw [hb]
      have hinv :
          (translateOver J (-x)).hom.left ≫ (translateOver J x).hom.left = 𝟙 J.toScheme := by
        rw [← Over.comp_left, ← translateOver_inv]
        simpa using congrArg CommaMorphism.left (translateOver J x).inv_hom_id
      exact congrArg (fun f : J.toScheme ⟶ J.toScheme ↦ f y) hinv
    · rintro ⟨b, rfl⟩
      refine ⟨b, ?_⟩
      have hinv :
          (translateOver J x).hom.left ≫ (translateOver J (-x)).hom.left = 𝟙 J.toScheme := by
        rw [← Over.comp_left, ← translateOver_inv]
        simpa using congrArg CommaMorphism.left (translateOver J x).hom_inv_id
      exact (congrArg (fun f : J.toScheme ⟶ J.toScheme ↦ f ((Hom.toSchemeHom j) b)) hinv).symm
  have hηcoset_in_range : ηcoset ∈ Set.range a.left := by
    rw [← hsupp_Z]
    have hsub : ((translateSubscheme J x (Hom.toSchemeHom j).ker).support : Set J.toScheme) ⊆
        (a.left.ker.support : Set J.toScheme) :=
      Scheme.IdealSheafData.support_antitone hle
    exact hsub (hsupp_tr.symm ▸ ⟨ηB, rfl⟩)
  have hη_eq : ηcoset = a.left (genericPoint C) :=
    eq_image_genericPoint_of_not_isClosed_singleton hCdim hclosed_a hηcoset_in_range
      hnot_closed_ηcoset
  have hrange_eq : Set.range e = Set.range a.left := by
    have hcl_e : closure ({ηcoset} : Set J.toScheme) = Set.range e := by
      have := he_closed.closure_image_eq ({ηB} : Set B'.toScheme)
      rw [Set.image_singleton, genericPoint_closure B'.toScheme, Set.image_univ] at this
      exact this
    have hcl_a : closure ({a.left (genericPoint C)} : Set J.toScheme) = Set.range a.left := by
      have := hclosed_a.closure_image_eq_of_continuous a.left.continuous ({genericPoint C} : Set C)
      rw [Set.image_singleton, genericPoint_closure C, Set.image_univ] at this
      exact this
    rw [← hcl_e, hη_eq, hcl_a]
  have h0_mem : (0 : (RationalPoints J)) ∈
      RationalPointsIn J (translateSubscheme J x (Hom.toSchemeHom j).ker) := by
    rw [mem_rationalPointsIn_iff_pointUnderlying_mem_support]
    change (pointUnderlying J) 0 ∈
      ((translateSubscheme J x (Hom.toSchemeHom j).ker).support : Set J.toScheme)
    rw [hsupp_tr, hrange_eq]
    refine ⟨x₀.left (IsLocalRing.closedPoint K), ?_⟩
    have h0 : (PointGroup.toPoint (0 : (RationalPoints J))).left = J.zeroSection := by
      rw [PointGroup.toPoint_zero]
      rfl
    have hcomp : x₀.left ≫ a.left = J.zeroSection := by
      simpa only [← Over.comp_left] using congrArg CommaMorphism.left ha.comp_eq_one
    rw [pointUnderlying_def, h0, ← hcomp]
    rfl
  have hnegx_mem : -x ∈ RationalPointsIn J (Hom.toSchemeHom j).ker := by
    simpa [mem_rationalPointsIn_translateSubscheme_iff] using h0_mem
  have hBsub : IsAbelianSubvariety J (Hom.toSchemeHom j).ker :=
    (isAbelianSubvariety_iff J (Hom.toSchemeHom j).ker).mpr ⟨B', j, hci, rfl⟩
  have hx_mem : x ∈ RationalPointsIn J (Hom.toSchemeHom j).ker := by
    simpa using hBsub.neg_mem hnegx_mem
  have htr_eq : translateSubscheme J x (Hom.toSchemeHom j).ker = (Hom.toSchemeHom j).ker :=
    hBsub.translateSubscheme_eq_self hx_mem
  have hrange_sub_B : Set.range a.left ⊆ ((Hom.toSchemeHom j).ker.support : Set J.toScheme) := by
    rw [← htr_eq, hsupp_tr, hrange_eq]
  have hker_le : (Hom.toSchemeHom j).ker ≤ a.left.ker :=
    idealSheaf_le_ker_of_range_subset_support a.left (Hom.toSchemeHom j).ker hrange_sub_B
  let a' : C ⟶ B'.toScheme := IsClosedImmersion.lift (Hom.toSchemeHom j) a.left hker_le
  have ha'_fac : a' ≫ Hom.toSchemeHom j = a.left :=
    IsClosedImmersion.lift_fac (Hom.toSchemeHom j) a.left hker_le
  have ha'_w : a' ≫ B'.toOver.hom = C ↘ Spec (.of K) := by
    have hjw : Hom.toSchemeHom j ≫ J.toOver.hom = B'.toOver.hom := (Hom.toOverHom j).w
    rw [← hjw, ← Category.assoc, ha'_fac]
    simpa only [Over.mk_hom] using a.w
  let aOver' : Over.mk (C ↘ Spec (.of K)) ⟶ B'.toOver := Over.homMk a' ha'_w
  have haOver'_fac : aOver' ≫ Hom.toOverHom j = a := by
    ext
    exact ha'_fac
  have haOver'_pt : x₀ ≫ aOver' = η[B'.toOver] := by
    have hmono : Mono (Hom.toOverHom j) := by
      refine ⟨fun {Z} f₁ f₂ hfg ↦ ?_⟩
      ext
      have hleft : f₁.left ≫ Hom.toSchemeHom j = f₂.left ≫ Hom.toSchemeHom j :=
        congrArg CommaMorphism.left hfg
      exact (cancel_mono (Hom.toSchemeHom j)).mp hleft
    apply (cancel_mono (Hom.toOverHom j)).mp
    rw [Category.assoc, haOver'_fac, ha.comp_eq_one]
    have hmap0 := RationalPoints.toPoint_map j 0
    rw [map_zero, PointGroup.toPoint_zero, PointGroup.toPoint_zero] at hmap0
    exact hmap0
  obtain ⟨g, hg_fac, -⟩ := ha.existsUnique_fac B' aOver' haOver'_pt
  have hgj : g ≫ j = 𝟙 J := by
    have h1 : a ≫ Hom.toOverHom (g ≫ j) = a := by
      rw [Hom.toOverHom_comp, ← Category.assoc, hg_fac, haOver'_fac]
    have h2 : a ≫ Hom.toOverHom (𝟙 J) = a := by
      rw [Hom.toOverHom_id, Category.comp_id]
    exact (ha.existsUnique_fac J a ha.comp_eq_one).unique h1 h2
  have hsurj_j : Function.Surjective (Hom.toSchemeHom j) := by
    intro y
    refine ⟨(Hom.toSchemeHom g) y, ?_⟩
    have hcomp : Hom.toSchemeHom g ≫ Hom.toSchemeHom j = 𝟙 J.toScheme := by
      have := congrArg Hom.toSchemeHom hgj
      simpa using this
    exact congrArg (fun f : J.toScheme ⟶ J.toScheme ↦ f y) hcomp
  have hsurj_a : Function.Surjective a.left := by
    intro y
    have hy : y ∈ ((Hom.toSchemeHom j).ker.support : Set J.toScheme) := by
      rw [Scheme.Hom.support_ker (Hom.toSchemeHom j),
        (IsClosedImmersion.isClosedEmbedding (Hom.toSchemeHom j)).isClosed_range.closure_eq]
      exact hsurj_j y
    rw [← htr_eq, hsupp_tr, hrange_eq] at hy
    exact hy
  have hJle1 : topologicalKrullDim J.toScheme ≤ 1 :=
    topologicalKrullDim_le_one_of_surjective_closedMap hCdim hclosed_a hsurj_a
  have h2le : (2 : WithBot ℕ∞) ≤ topologicalKrullDim J.toScheme := by
    change (2 : WithBot ℕ∞) ≤ J.dim
    rw [hJdim]
    exact_mod_cast hg
  have h2le1 : (2 : WithBot ℕ∞) ≤ 1 := h2le.trans hJle1
  exact absurd h2le1 (by decide)

private lemma albanese_range_not_subset_singleton {K : Type u} [Field K]
    (C : Scheme.{u}) [C.Over (Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))] (hg : 2 ≤ C.genus K)
    {x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))}
    {J : AbelianVariety K} {a : Over.mk (C ↘ Spec (.of K)) ⟶ J.toOver}
    (ha : IsAlbanese x₀ a) (hJdim : J.dim = (C.genus K : WithBot ℕ∞)) (y : J.toScheme) :
    ¬ Set.range a.left ⊆ {y} := by
  intro hsub
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
  have : IsReduced (Over.mk (C ↘ Spec (.of K))).left := inferInstanceAs (IsReduced C)
  have h0_in_range : J.zeroSection (IsLocalRing.closedPoint K) ∈ Set.range a.left := by
    refine ⟨x₀.left (IsLocalRing.closedPoint K), ?_⟩
    have hcomp : x₀.left ≫ a.left = J.zeroSection := by
      simpa only [← Over.comp_left] using congrArg CommaMorphism.left ha.comp_eq_one
    rw [← hcomp]
    rfl
  have hy_eq : y = J.zeroSection (IsLocalRing.closedPoint K) :=
    (Set.mem_singleton_iff.mp (hsub h0_in_range)).symm
  have hrange_zero : Set.range a.left ⊆ ((zeroSubscheme J).support : Set J.toScheme) := by
    rw [zeroSubscheme_eq_zeroSection_ker, Scheme.Hom.support_ker J.zeroSection]
    refine hsub.trans ?_
    rw [hy_eq, Set.singleton_subset_iff]
    exact subset_closure ⟨IsLocalRing.closedPoint K, rfl⟩
  have hker_le : (Hom.toSchemeHom (1 : trivial K ⟶ J)).ker ≤ a.left.ker := by
    rw [← zeroSubscheme_def]
    exact idealSheaf_le_ker_of_range_subset_support a.left (zeroSubscheme J) hrange_zero
  have hci : IsClosedImmersion (Hom.toSchemeHom (1 : trivial K ⟶ J)) := by
    have : IsClosedImmersion J.zeroSection :=
      J.zeroSection.isClosedImmersion_of_comp_eq_id J.zeroSection_comp_toOver_hom
    rw [show Hom.toSchemeHom (1 : trivial K ⟶ J) =
        eqToHom (trivial_toScheme K) ≫ J.zeroSection by
      rw [Subsingleton.elim (1 : trivial K ⟶ J) (fromTrivial J), ← toSchemeHom_fromTrivial J,
        ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]]
    infer_instance
  let a' : C ⟶ (trivial K).toScheme :=
    IsClosedImmersion.lift (Hom.toSchemeHom (1 : trivial K ⟶ J)) a.left hker_le
  have ha'_fac : a' ≫ Hom.toSchemeHom (1 : trivial K ⟶ J) = a.left :=
    IsClosedImmersion.lift_fac (Hom.toSchemeHom (1 : trivial K ⟶ J)) a.left hker_le
  have ha'_w : a' ≫ (trivial K).toOver.hom = C ↘ Spec (.of K) := by
    have hjw : Hom.toSchemeHom (1 : trivial K ⟶ J) ≫ J.toOver.hom = (trivial K).toOver.hom :=
      (Hom.toOverHom (1 : trivial K ⟶ J)).w
    rw [← hjw, ← Category.assoc, ha'_fac]
    simpa only [Over.mk_hom] using a.w
  let aOver' : Over.mk (C ↘ Spec (.of K)) ⟶ (trivial K).toOver := Over.homMk a' ha'_w
  have haOver'_fac : aOver' ≫ Hom.toOverHom (1 : trivial K ⟶ J) = a := by
    ext
    exact ha'_fac
  have htriv_one : a ≫ Hom.toOverHom (1 : J ⟶ J) = a := by
    have h1 : Hom.toOverHom (1 : J ⟶ J) =
        toUnit J.toOver ≫ η[J.toOver] := rfl
    have h2 : Hom.toOverHom (1 : trivial K ⟶ J) =
        toUnit (trivial K).toOver ≫ η[J.toOver] := rfl
    rw [h1, ← haOver'_fac, Category.assoc, ← Category.assoc (Hom.toOverHom (1 : trivial K ⟶ J))]
    have hu : Hom.toOverHom (1 : trivial K ⟶ J) ≫ toUnit J.toOver =
        toUnit (trivial K).toOver := Subsingleton.elim _ _
    rw [hu, ← h2]
  have h1_eq_id : (1 : J ⟶ J) = 𝟙 J :=
    (ha.existsUnique_fac J a ha.comp_eq_one).unique htriv_one
      (by rw [Hom.toOverHom_id, Category.comp_id])
  have hJdim0 : J.dim = 0 := by
    have hfac : (1 : J ⟶ trivial K) ≫ (1 : trivial K ⟶ J) = 𝟙 J := by
      have : (1 : J ⟶ trivial K) ≫ (1 : trivial K ⟶ J) = (1 : J ⟶ J) := by simp
      rw [this, h1_eq_id]
    have hsurj : Function.Surjective (Hom.toSchemeHom (1 : trivial K ⟶ J)) := by
      intro z
      refine ⟨(Hom.toSchemeHom (1 : J ⟶ trivial K)) z, ?_⟩
      have hcomp := congrArg Hom.toSchemeHom hfac
      simpa using congrArg (fun f : J.toScheme ⟶ J.toScheme ↦ f z) hcomp
    have hsub_triv : Subsingleton (trivial K).toScheme := by
      rw [trivial_toScheme K]
      infer_instance
    have : Subsingleton J.toScheme := hsurj.subsingleton
    have : Nonempty (TopologicalSpace.IrreducibleCloseds J.toScheme) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ J.toScheme, isClosed_univ⟩⟩
    have hle0 : topologicalKrullDim J.toScheme ≤ 0 := by
      change Order.krullDim (TopologicalSpace.IrreducibleCloseds J.toScheme) ≤ 0
      rw [Order.krullDim_eq_iSup_length]
      change ((⨆ p : LTSeries (TopologicalSpace.IrreducibleCloseds J.toScheme),
        (p.length : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤ ((0 : ℕ∞) : WithBot ℕ∞)
      rw [WithBot.coe_le_coe]
      refine iSup_le fun p ↦ ?_
      by_contra hgt
      have h1 : 1 ≤ p.length := by
        have : ¬ (p.length : ℕ∞) ≤ 0 := hgt
        exact_mod_cast not_le.mp this
      have hlt := p.strictMono (Fin.mk_lt_mk.mpr (show 0 < 1 by omega) :
        (⟨0, by omega⟩ : Fin (p.length + 1)) < ⟨1, by omega⟩)
      have h0u : (p ⟨0, by omega⟩ : Set J.toScheme) = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ by
          obtain ⟨w, hw⟩ := (p ⟨0, by omega⟩).isIrreducible.nonempty
          rwa [Subsingleton.elim z w]
      have h1u : (p ⟨1, by omega⟩ : Set J.toScheme) = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ by
          obtain ⟨w, hw⟩ := (p ⟨1, by omega⟩).isIrreducible.nonempty
          rwa [Subsingleton.elim z w]
      exact hlt.ne (SetLike.coe_injective (h0u.trans h1u.symm))
    exact le_antisymm hle0 Order.krullDim_nonneg
  have h2le : (2 : WithBot ℕ∞) ≤ 0 := by
    rw [← hJdim0, hJdim]
    exact_mod_cast hg
  exact absurd h2le (by decide)

end FaltingsMordellFromMordellLang

/-- **Faltings's theorem (Mordell's conjecture)** (G. Faltings, *Endlichkeitssätze für abelsche
Varietäten über Zahlkörpern*, Invent. Math. **73** (1983), no. 3, 349--366,
DOI `10.1007/BF01388432`, Satz 7; erratum: Invent. Math. **75** (1984), 381,
DOI `10.1007/BF01388572`; English translation in *Arithmetic Geometry*, G. Cornell and
J. H. Silverman, eds., Springer, 1986, pp. 9--27, DOI `10.1007/978-1-4613-8655-1_2`, Theorem 7):
every algebraic number field `K` satisfies `HasFaltingsMordell K`, i.e., every proper, smooth of
relative dimension `1`, geometrically integral curve `X` over `Spec K` of cohomological genus
`X.genus K ≥ 2` has only finitely many `K`-rational points.

Deduced from the existence of the Albanese--Jacobian variety of a pointed smooth proper curve
(`exists_albanese_of_smoothProperCurve`) and Faltings's subvariety theorem / characteristic-zero
Mordell--Lang theorem (`faltings_abelianSubvariety_corollaries`). -/
@[megatheorem_corollary]
theorem hasFaltingsMordell_of_numberField (K : Type u) [Field K] [NumberField K] :
    HasFaltingsMordell K := by
  open MonoidalCategory in
  constructor
  intro C _ _ _ _ hg
  by_cases hne : Nonempty ((C ↘ Spec (.of K)).RationalPoint K)
  · obtain ⟨p₀⟩ := hne
    have hspec : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    let x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K)) :=
      Over.homMk p₀.hom (p₀.comp_eq.trans (hspec.trans Over.tensorUnit_hom.symm))
    obtain ⟨J, a, ha, hJdim⟩ :=
      PaperLib.AlgebraicGeometry.AbelianVariety.exists_albanese_of_smoothProperCurve C x₀
    have hcoset : PaperLib.AlgebraicGeometry.AbelianVariety.IsCosetFree J a.left.ker :=
      albanese_image_isCosetFree C hg ha hJdim
    have hZfin : (PaperLib.AlgebraicGeometry.AbelianVariety.RationalPointsIn J a.left.ker).Finite :=
      (PaperLib.AlgebraicGeometry.AbelianVariety.faltings_abelianSubvariety_corollaries
        J a.left.ker).2.1 hcoset
    let Φ : (C ↘ Spec (.of K)).RationalPoint K → (RationalPoints J) := fun p ↦
      PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.ofPoint
        ((Over.homMk p.hom (p.comp_eq.trans (hspec.trans Over.tensorUnit_hom.symm)) :
          𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (C ↘ Spec (.of K))) ≫ a)
    have hΦ_mem : ∀ p, Φ p ∈
        PaperLib.AlgebraicGeometry.AbelianVariety.RationalPointsIn J a.left.ker := fun p ↦ by
      rw [PaperLib.AlgebraicGeometry.AbelianVariety.mem_rationalPointsIn_iff]
      have hleft : (PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.toPoint (Φ p)).left =
          p.hom ≫ a.left := by
        simp [Φ]
      rw [hleft]
      exact Scheme.Hom.le_ker_comp p.hom a.left
    have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of K))
    have : C.IsCurveOver K := Scheme.IsCurveOver.of_smooth K C
    have hCdim : topologicalKrullDim C = 1 := Scheme.IsCurveOver.topologicalKrullDim_eq_one K
    have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of K))
    have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of K))
    have : IsNoetherian C := ⟨⟩
    have : TopologicalSpace.NoetherianSpace C := IsNoetherian.noetherianSpace
    have hfib : ∀ q : (RationalPoints J), (Φ ⁻¹' {q}).Finite := fun q ↦ by
      let y : J.toScheme := PaperLib.AlgebraicGeometry.AbelianVariety.pointUnderlying J q
      have hy_closed : IsClosed ({y} : Set J.toScheme) := by
        have hw : (PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.toPoint q).left ≫
            J.toOver.hom = 𝟙 (Spec (.of K)) := by
          simpa only [Over.tensorUnit_hom] using
            (PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.toPoint q).w
        have hq_ci : IsClosedImmersion
            (PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.toPoint q).left :=
          (PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.toPoint q).left
            |>.isClosedImmersion_of_comp_eq_id hw
        have hclosed := (IsClosedImmersion.isClosedEmbedding
          (PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.toPoint q).left).isClosed_range
        have hrange : Set.range
            (PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.toPoint q).left = {y} := by
          have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left :=
            inferInstanceAs (Subsingleton (Spec (.of K)))
          ext z
          simp only [Set.mem_range, Set.mem_singleton_iff, y,
            PaperLib.AlgebraicGeometry.AbelianVariety.pointUnderlying_def]
          constructor
          · rintro ⟨t, rfl⟩
            congr 1
            exact Subsingleton.elim t (IsLocalRing.closedPoint K)
          · rintro rfl
            exact ⟨IsLocalRing.closedPoint K, rfl⟩
        exact hrange ▸ hclosed
      have hF_closed : IsClosed (a.left ⁻¹' {y}) := hy_closed.preimage a.left.continuous
      have hF_ne_univ : a.left ⁻¹' {y} ≠ Set.univ := fun huniv ↦
        albanese_range_not_subset_singleton C hg ha hJdim y (by
          rintro _ ⟨c, rfl⟩
          have : c ∈ a.left ⁻¹' {y} := huniv.symm ▸ Set.mem_univ c
          exact this)
      have hF_fin : (a.left ⁻¹' {y}).Finite :=
        finite_of_isClosed_ne_univ hCdim hF_closed hF_ne_univ
      refine hF_fin.preimage (rationalPoint_closedPoint_injective C).injOn |>.subset ?_
      intro p hp
      have hqp : Φ p = q := Set.mem_singleton_iff.mp hp
      have hleft : (PaperLib.AlgebraicGeometry.AbelianVariety.PointGroup.toPoint (Φ p)).left =
          p.hom ≫ a.left := by
        simp [Φ]
      change a.left (p.hom (IsLocalRing.closedPoint K)) = y
      dsimp only [y]
      rw [← hqp, PaperLib.AlgebraicGeometry.AbelianVariety.pointUnderlying_def, hleft]
      rfl
    have huniv_fin : (Set.univ : Set ((C ↘ Spec (.of K)).RationalPoint K)).Finite := by
      have hsub : (Set.univ : Set ((C ↘ Spec (.of K)).RationalPoint K)) ⊆
          ⋃ q ∈ PaperLib.AlgebraicGeometry.AbelianVariety.RationalPointsIn J a.left.ker,
            Φ ⁻¹' {q} := fun p _ ↦ Set.mem_biUnion (hΦ_mem p) rfl
      exact (hZfin.biUnion fun q _ ↦ hfib q).subset hsub
    exact Set.finite_univ_iff.mp huniv_fin
  · have : IsEmpty ((C ↘ Spec (.of K)).RationalPoint K) := not_nonempty_iff.mp hne
    infer_instance

/-- **Faltings's theorem over `ℚ`**: the field of rational numbers satisfies
`HasFaltingsMordell ℚ`. -/
@[megatheorem_corollary]
theorem hasFaltingsMordell_rat : HasFaltingsMordell ℚ :=
  hasFaltingsMordell_of_numberField ℚ

/-- **Faltings's theorem for curves over a number field**: every proper, smooth of relative
dimension `1`, geometrically integral curve `X` over an algebraic number field `K` of
cohomological genus `2 ≤ X.genus K` has only finitely many `K`-rational points. -/
@[megatheorem_corollary]
theorem finite_rationalPoint_of_numberField {K : Type u} [Field K] [NumberField K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyIntegral (X ↘ Spec (.of K))] (hg : 2 ≤ X.genus K) :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) :=
  (hasFaltingsMordell_of_numberField K).finite_rationalPoint X hg

/-! ### 3. Finite-fiber pullback, base-change descent, and finite-field validity -/

section FiniteFiberPullback

variable {K : Type u} [Field K] {X Y : Scheme.{u}} {aX : X ⟶ Spec (.of K)}
  {aY : Y ⟶ Spec (.of K)}

/-- **Finite-fiber morphism pullback of rational-point finiteness**: if `f : X ⟶ Y` is a morphism
of `K`-schemes (`hf : f ≫ aY = aX`) whose induced map `RationalPoint.map hf : X(K) → Y(K)` has
finite fibers, and `Y(K)` is finite, then `X(K)` is finite. -/
theorem finite_rationalPoint_of_finite_fibers {f : X ⟶ Y} (hf : f ≫ aY = aX)
    (hfib : ∀ y : aY.RationalPoint K,
      Finite (Scheme.Hom.RationalPoint.map (L := K) hf ⁻¹' {y}))
    [Finite (aY.RationalPoint K)] : Finite (aX.RationalPoint K) := by
  have : ∀ y : aY.RationalPoint K,
      Finite {x : aX.RationalPoint K // Scheme.Hom.RationalPoint.map (L := K) hf x = y} :=
    fun y ↦ hfib y
  exact Finite.of_equiv (Σ y : aY.RationalPoint K,
    {x : aX.RationalPoint K // Scheme.Hom.RationalPoint.map (L := K) hf x = y})
    (Equiv.sigmaFiberEquiv (Scheme.Hom.RationalPoint.map (L := K) hf))

/-- **Preimmersion pullback of rational-point finiteness**: if `f : X ⟶ Y` is a preimmersion over
`Spec K` (`hf : f ≫ aY = aX`) and `Y(K)` is finite, then `X(K)` is finite. -/
theorem finite_rationalPoint_of_isPreimmersion {f : X ⟶ Y} [IsPreimmersion f] (hf : f ≫ aY = aX)
    [Finite (aY.RationalPoint K)] : Finite (aX.RationalPoint K) :=
  Finite.of_injective (Scheme.Hom.RationalPoint.map (L := K) hf)
    (Scheme.Hom.RationalPoint.map_injective_of_isPreimmersion hf)

end FiniteFiberPullback

/-- **Faltings's theorem pulled back along a finite-fiber morphism**: if `f : X ⟶ Y` is a morphism
of schemes over an algebraic number field `K` (`hf : f ≫ (Y ↘ Spec (.of K)) = aX`) whose induced
map on `K`-rational points has finite fibers, and `Y` is a proper, smooth of relative dimension
`1`, geometrically integral curve over `Spec K` with `2 ≤ Y.genus K`, then `X` has finitely many
`K`-rational points. -/
@[megatheorem_corollary]
theorem finite_rationalPoint_of_finite_fibers_of_numberField {K : Type u} [Field K]
    [NumberField K] {X Y : Scheme.{u}} {aX : X ⟶ Spec (.of K)} [Y.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]
    [GeometricallyIntegral (Y ↘ Spec (.of K))] (hg : 2 ≤ Y.genus K) {f : X ⟶ Y}
    (hf : f ≫ (Y ↘ Spec (.of K)) = aX)
    (hfib : ∀ y : (Y ↘ Spec (.of K)).RationalPoint K,
      Finite (Scheme.Hom.RationalPoint.map (L := K) hf ⁻¹' {y})) :
    Finite (aX.RationalPoint K) := by
  have : Finite ((Y ↘ Spec (.of K)).RationalPoint K) :=
    finite_rationalPoint_of_numberField Y hg
  exact finite_rationalPoint_of_finite_fibers hf hfib

/-- **Faltings's theorem pulled back along a preimmersion**: if `f : X ⟶ Y` is a preimmersion over
an algebraic number field `K` (`hf : f ≫ (Y ↘ Spec (.of K)) = aX`) into a proper, smooth of
relative dimension `1`, geometrically integral curve `Y` over `Spec K` with `2 ≤ Y.genus K`, then
`X` has finitely many `K`-rational points. -/
@[megatheorem_corollary]
theorem finite_rationalPoint_of_isPreimmersion_of_numberField {K : Type u} [Field K]
    [NumberField K] {X Y : Scheme.{u}} {aX : X ⟶ Spec (.of K)} [Y.Over (Spec (.of K))]
    [IsProper (Y ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]
    [GeometricallyIntegral (Y ↘ Spec (.of K))] (hg : 2 ≤ Y.genus K) {f : X ⟶ Y}
    [IsPreimmersion f] (hf : f ≫ (Y ↘ Spec (.of K)) = aX) :
    Finite (aX.RationalPoint K) := by
  have : Finite ((Y ↘ Spec (.of K)).RationalPoint K) :=
    finite_rationalPoint_of_numberField Y hg
  exact finite_rationalPoint_of_isPreimmersion hf

section BaseChangePullback

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of L))] {g : Y ⟶ X}

/-- Base change along `Spec L ⟶ Spec K` preserves properness of the structure morphism. -/
theorem isProper_of_isPullback_specMap
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsProper (X ↘ Spec (.of K))] : IsProper (Y ↘ Spec (.of L)) :=
  MorphismProperty.of_isPullback (P := @IsProper) H inferInstance

/-- Base change along `Spec L ⟶ Spec K` preserves smoothness of relative dimension `1`. -/
theorem smoothOfRelativeDimension_one_of_isPullback_specMap
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] :
    SmoothOfRelativeDimension 1 (Y ↘ Spec (.of L)) :=
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) H inferInstance

/-- Base change along `Spec L ⟶ Spec K` preserves geometric integrality of the structure
morphism. -/
theorem geometricallyIntegral_of_isPullback_specMap
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [GeometricallyIntegral (X ↘ Spec (.of K))] :
    GeometricallyIntegral (Y ↘ Spec (.of L)) :=
  MorphismProperty.of_isPullback (P := @GeometricallyIntegral) H inferInstance

/-- For a smooth proper geometrically integral curve `X` over `K` and any pullback `Y = X ×_K L`
along a field extension `K ↪ L`, the cohomological genus is invariant: `Y.genus L = X.genus K`. -/
theorem genus_eq_of_isPullback_specMap
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyIntegral (X ↘ Spec (.of K))] :
    have : IsProper (Y ↘ Spec (.of L)) := isProper_of_isPullback_specMap H
    have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of L)) :=
      smoothOfRelativeDimension_one_of_isPullback_specMap H
    have : GeometricallyIntegral (Y ↘ Spec (.of L)) :=
      geometricallyIntegral_of_isPullback_specMap H
    Y.genus L = X.genus K := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  exact TauCeti.AlgebraicGeometry.genus_eq_of_isPullback_of_smooth H

/-- Scalar-extension map embedding `K`-rational points of `X` into `L`-rational points of any
base-change pullback `Y = X ×_K L` along `Spec L ⟶ Spec K`. -/
def rationalPointBaseChangeEmbed
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (x : (X ↘ Spec (.of K)).RationalPoint K) : (Y ↘ Spec (.of L)).RationalPoint L :=
  (Scheme.Hom.rationalPointBaseChangeEquiv H L).symm
    (x.extendScalars (Algebra.ofId K L))

/-- Unfolding formula for `rationalPointBaseChangeEmbed`. -/
theorem rationalPointBaseChangeEmbed_def
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (x : (X ↘ Spec (.of K)).RationalPoint K) :
    rationalPointBaseChangeEmbed H x =
      (Scheme.Hom.rationalPointBaseChangeEquiv H L).symm
        (x.extendScalars (Algebra.ofId K L)) :=
  (rfl)

/-- Composing `rationalPointBaseChangeEmbed H x` with the pullback projection `g` equals
`Spec (algebraMap K L) ≫ x.hom`. -/
@[simp, grind =]
theorem rationalPointBaseChangeEmbed_hom_comp
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (x : (X ↘ Spec (.of K)).RationalPoint K) :
    (rationalPointBaseChangeEmbed H x).hom ≫ g =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ x.hom := by
  rw [rationalPointBaseChangeEmbed_def, ← Scheme.Hom.rationalPointBaseChangeEquiv_apply_hom H L,
    Equiv.apply_symm_apply, Scheme.Hom.RationalPoint.extendScalars_hom]
  rfl

/-- Scalar extension `X(K) → Y(L)` into any base-change pullback `Y = X ×_K L` is injective. -/
theorem rationalPointBaseChangeEmbed_injective
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    Function.Injective (rationalPointBaseChangeEmbed H) :=
  (Scheme.Hom.rationalPointBaseChangeEquiv H L).symm.injective.comp
    (Scheme.Hom.RationalPoint.extendScalars_injective (Algebra.ofId K L))

end BaseChangePullback

section CanonicalFiberProduct

/-- Properness of the canonical `T`-structure morphism `(pullback (M ↘ S) f) ↘ T` on a fiber
product over `S`. -/
instance instIsProperPullbackOver {M S T : Scheme.{u}} [M.Over S] {f : T ⟶ S}
    [IsProper (M ↘ S)] : IsProper ((pullback (M ↘ S) f) ↘ T) := by
  rw [Scheme.canonicallyOverPullback_over]
  infer_instance

/-- Smoothness of relative dimension `n` of the canonical `T`-structure morphism
`(pullback (M ↘ S) f) ↘ T` on a fiber product over `S`. -/
instance instSmoothOfRelativeDimensionPullbackOver {n : ℕ} {M S T : Scheme.{u}} [M.Over S]
    {f : T ⟶ S} [SmoothOfRelativeDimension n (M ↘ S)] :
    SmoothOfRelativeDimension n ((pullback (M ↘ S) f) ↘ T) := by
  rw [Scheme.canonicallyOverPullback_over]
  infer_instance

/-- Geometric integrality of the canonical `T`-structure morphism `(pullback (M ↘ S) f) ↘ T` on a
fiber product over `S`. -/
instance instGeometricallyIntegralPullbackOver {M S T : Scheme.{u}} [M.Over S] {f : T ⟶ S}
    [GeometricallyIntegral (M ↘ S)] : GeometricallyIntegral ((pullback (M ↘ S) f) ↘ T) := by
  rw [Scheme.canonicallyOverPullback_over]
  infer_instance

/-- The canonical fiber product `pullback (X ↘ Spec (.of K)) (Spec.map (algebraMap K L))` with its
canonical `Spec (.of L)`-structure morphism forms a pullback square. -/
theorem isPullback_pullback_specMap (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    IsPullback (pullback.fst (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))))
      ((pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ↘
        Spec (.of L))
      (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  rw [Scheme.canonicallyOverPullback_over]
  exact IsPullback.of_hasPullback _ _

/-- Specialization of genus invariance to the canonical fiber product
`pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))`. -/
theorem genus_pullback_specMap_eq (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyIntegral (X ↘ Spec (.of K))] :
    (pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))).genus L =
      X.genus K :=
  genus_eq_of_isPullback_specMap (isPullback_pullback_specMap K L X)

/-- Canonical scalar-extension map from `X(K)` into the `L`-rational points of the fiber product
`pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))`. -/
def rationalPointPullbackEmbed (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (x : (X ↘ Spec (.of K)).RationalPoint K) :
    ((pullback (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L)))) ↘
      Spec (.of L)).RationalPoint L :=
  rationalPointBaseChangeEmbed (isPullback_pullback_specMap K L X) x

/-- Unfolding formula for `rationalPointPullbackEmbed`. -/
theorem rationalPointPullbackEmbed_def (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (x : (X ↘ Spec (.of K)).RationalPoint K) :
    rationalPointPullbackEmbed K L X x =
      rationalPointBaseChangeEmbed (isPullback_pullback_specMap K L X) x :=
  (rfl)

/-- Composing `rationalPointPullbackEmbed K L X x` with `pullback.fst` equals
`Spec (algebraMap K L) ≫ x.hom`. -/
@[simp, grind =]
theorem rationalPointPullbackEmbed_hom_fst (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (x : (X ↘ Spec (.of K)).RationalPoint K) :
    (rationalPointPullbackEmbed K L X x).hom ≫
        pullback.fst (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ x.hom :=
  rationalPointBaseChangeEmbed_hom_comp _ x

/-- Scalar extension `X(K) → (X ×_K L)(L)` into the canonical fiber product is injective. -/
theorem rationalPointPullbackEmbed_injective (K L : Type u) [Field K] [Field L] [Algebra K L]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    Function.Injective (rationalPointPullbackEmbed K L X) :=
  rationalPointBaseChangeEmbed_injective (isPullback_pullback_specMap K L X)

/-- **Base-change descent of the Faltings--Mordell property**: if `K ↪ L` is any field extension
and `L` satisfies `HasFaltingsMordell L`, then `K` satisfies `HasFaltingsMordell K`. -/
theorem HasFaltingsMordell.of_fieldExtension (K L : Type u) [Field K] [Field L] [Algebra K L]
    [HasFaltingsMordell L] : HasFaltingsMordell K where
  finite_rationalPoint X _ _ _ _ hg := by
    let s := Spec.map (CommRingCat.ofHom (algebraMap K L))
    let XL := pullback (X ↘ Spec (.of K)) s
    have hgL : 2 ≤ XL.genus L := by rwa [genus_pullback_specMap_eq K L X]
    have : Finite ((XL ↘ Spec (.of L)).RationalPoint L) :=
      HasFaltingsMordell.finite_rationalPoint XL hgL
    exact Finite.of_injective (rationalPointPullbackEmbed K L X)
      (rationalPointPullbackEmbed_injective K L X)

/-- Any field homomorphism `K →+* L` descends `HasFaltingsMordell L` to `HasFaltingsMordell K`. -/
theorem HasFaltingsMordell.of_ringHom {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    [HasFaltingsMordell L] : HasFaltingsMordell K := by
  let _ : Algebra K L := φ.toAlgebra
  exact HasFaltingsMordell.of_fieldExtension K L

/-- Isomorphic fields in the same universe satisfy `HasFaltingsMordell` simultaneously. -/
theorem hasFaltingsMordell_congr {K L : Type u} [Field K] [Field L] (e : K ≃+* L) :
    HasFaltingsMordell K ↔ HasFaltingsMordell L :=
  ⟨fun _ ↦ HasFaltingsMordell.of_ringHom e.symm.toRingHom,
    fun _ ↦ HasFaltingsMordell.of_ringHom e.toRingHom⟩

/-- **Base-change descent of Faltings's theorem**: any field `K` admitting a ring homomorphism
`φ : K →+* L` into an algebraic number field `L` satisfies `HasFaltingsMordell K`. -/
@[megatheorem_corollary]
theorem hasFaltingsMordell_of_ringHom_numberField {K L : Type u} [Field K] [Field L]
    [NumberField L] (φ : K →+* L) : HasFaltingsMordell K := by
  have : HasFaltingsMordell L := hasFaltingsMordell_of_numberField L
  exact HasFaltingsMordell.of_ringHom φ

end CanonicalFiberProduct

section FiniteFieldAndAlgClosed

private theorem finite_rationalPoint_affine_open {K : Type u} [Field K] [Finite K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {U : X.Opens} (hU : IsAffineOpen U) :
    Finite ((hU.fromSpec ≫ (X ↘ Spec (.of K))).RationalPoint K) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ (X ↘ Spec (.of K)))
  have hft : LocallyOfFiniteType (Spec.map φ) := by
    rw [hφ]; infer_instance
  let _ : Algebra K Γ(X, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType K Γ(X, U) := HasRingHomProperty.Spec_iff.mp hft
  have hφ' : hU.fromSpec ≫ (X ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) := by
    rw [← hφ]; rfl
  exact hφ' ▸ Finite.of_equiv (Γ(X, U) →ₐ[K] K) Scheme.Hom.rationalPointSpecEquivAlgHom.symm

/-- Every quasi-compact scheme `X` locally of finite type over a finite field `K` has only finitely
many `K`-rational points. -/
theorem finite_rationalPoint_of_finite (K : Type u) [Field K] [Finite K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [CompactSpace X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] :
    Finite ((X ↘ Spec (.of K)).RationalPoint K) := by
  have hex : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := fun x ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  choose U hU hpU using hex
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x : X ↦ (U x : Set X))
    fun x ↦ (U x).isOpen.mem_nhds (hpU x)
  have _ (x : s) : Finite (((hU x.val).fromSpec ≫ (X ↘ Spec (.of K))).RationalPoint K) :=
    finite_rationalPoint_affine_open (hU x.val)
  let F : (Σ x : s, ((hU x.val).fromSpec ≫ (X ↘ Spec (.of K))).RationalPoint K) →
      (X ↘ Spec (.of K)).RationalPoint K :=
    fun xu ↦ Scheme.Hom.RationalPoint.map (rfl : (hU xu.1.val).fromSpec ≫ (X ↘ Spec (.of K)) =
        _) xu.2
  refine Finite.of_surjective F fun pt ↦ ?_
  let p := pt.hom (IsLocalRing.closedPoint K)
  have hp_mem : p ∈ ⋃ x ∈ s, (U x : Set X) := hs.symm ▸ Set.mem_univ p
  obtain ⟨x, hxs, hpx⟩ := Set.mem_iUnion₂.mp hp_mem
  have hrange : p ∈ Set.range (hU x).fromSpec := by rwa [(hU x).range_fromSpec]
  obtain ⟨u, hu⟩ := (Set.ext_iff.mp (Scheme.Hom.range_rationalPointMap_of_isPreimmersion
    (rfl : (hU x).fromSpec ≫ (X ↘ Spec (.of K)) = _)) pt).mpr hrange
  exact ⟨⟨⟨x, hxs⟩, u⟩, hu⟩

/-- **Unconditional validity of the Faltings--Mordell property over finite fields**: every finite
field `K` satisfies `HasFaltingsMordell K`. -/
instance instHasFaltingsMordellOfFinite (K : Type u) [Field K] [Finite K] :
    HasFaltingsMordell K where
  finite_rationalPoint X _ _ _ _ _ := by
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K))
    exact finite_rationalPoint_of_finite K X

/-- Concrete (under standard Lean axioms) finite-field witness: for every prime `p`, the prime
finite field `ZMod p` satisfies `HasFaltingsMordell (ZMod p)`. -/
theorem hasFaltingsMordell_zmod (p : ℕ) [Fact p.Prime] : HasFaltingsMordell (ZMod p) :=
  inferInstance

/-- Over any algebraically closed field `K` of characteristic different from `2` and `5`, the
two-chart model of `y² = x⁵ - 1` is a smooth proper geometrically integral curve of genus `2` with
infinitely many `K`-rational points, so `HasFaltingsMordell K` fails. -/
theorem not_hasFaltingsMordell_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) : ¬ HasFaltingsMordell K := by
  intro hFM
  let hF := TauCeti.GenusTwo.isFunctionField K
  let x := TauCeti.GenusTwo.genX K
  have hxt : Transcendental K x := TauCeti.GenusTwo.transcendental_genX K
  have hx : x ≠ 0 := hxt.ne_zero
  let X := TauCeti.AlgebraicGeometry.twoChartModel hF hx
  have : IsProper (X ↘ Spec (.of K)) := TauCeti.AlgebraicGeometry.twoChartModel.isProper
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) :=
    TauCeti.AlgebraicGeometry.twoChartModel.smoothOfRelativeDimension_one_of_perfectField hxt
  have : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of K))
  let ι := TauCeti.AlgebraicGeometry.twoChartModel.ιFinite hF hx
  have : Nonempty (Spec (.of (TauCeti.holomorphyRing
      {P : TauCeti.Place K (TauCeti.GenusTwo.FunctionField K) | x ∈ P.integers}))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum _))
  have : IsDominant ι := ⟨ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty ι)⟩
  have : GeometricallyIrreducible (ι ≫ (X ↘ Spec (.of K))) := inferInstance
  have : GeometricallyIrreducible (X ↘ Spec (.of K)) :=
    TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant ι (X ↘ Spec (.of K))
  have : GeometricallyIntegral (X ↘ Spec (.of K)) := inferInstance
  have hg : X.genus K = 2 := by
    rw [X.genus_eq_genus_functionField_of_smooth]
    let e := TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv (hF := hF) (hx := hx) hxt
    refine (@TauCeti.genus_eq_of_ringEquiv K K X.functionField (TauCeti.GenusTwo.FunctionField K)
      _ _ _ _ (Scheme.functionFieldBaseAlgebra K X) _
      (RingEquiv.refl K) e.toRingEquiv fun r ↦ ?_).symm.trans
      (TauCeti.GenusTwo.genus_eq_two K h2 h5)
    simpa using e.commutes r
  have : Finite ((X ↘ Spec (.of K)).RationalPoint K) :=
    hFM.finite_rationalPoint X (by omega)
  have hinf_place : Infinite (TauCeti.Place K (TauCeti.GenusTwo.FunctionField K)) :=
    TauCeti.Place.infinite hF
  let ptOfPlace (P : TauCeti.Place K (TauCeti.GenusTwo.FunctionField K)) :
      TauCeti.AlgebraicGeometry.CodimensionOnePoint X :=
    (TauCeti.AlgebraicGeometry.twoChartModel.equivPlace (hF := hF) (hx := hx) hxt).symm P
  have hex_hom (P : TauCeti.Place K (TauCeti.GenusTwo.FunctionField K)) :
      Nonempty (X.residueField (ptOfPlace P : X) →ₐ[K] K) := by
    have hdeg1 : (X ↘ Spec (.of K)).residueDegree (ptOfPlace P : X) = 1 := by
      rw [← TauCeti.AlgebraicGeometry.twoChartModel.degree_equivPlace
        (hF := hF) (hx := hx) hxt (ptOfPlace P),
        Equiv.apply_symm_apply, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
    rw [Scheme.residueDegree_over_eq_finrank X (ptOfPlace P : X),
      Algebra.finrank_eq_one_iff_bijective_algebraMap] at hdeg1
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId K (X.residueField (ptOfPlace P : X)))
      hdeg1).symm.toAlgHom⟩
  let f : TauCeti.Place K (TauCeti.GenusTwo.FunctionField K) →
      (X ↘ Spec (.of K)).RationalPoint K :=
    fun P ↦ X.rationalPointEquivSigmaAlgHom.symm ⟨(ptOfPlace P : X), Classical.choice (hex_hom P)⟩
  have hf : Function.Injective f := fun P₁ P₂ hP ↦ by
    have hp := congrArg (fun q : (X ↘ Spec (.of K)).RationalPoint K ↦
      (X.rationalPointEquivSigmaAlgHom q).1) hP
    simp only [f, Equiv.apply_symm_apply] at hp
    exact (TauCeti.AlgebraicGeometry.twoChartModel.equivPlace
      (hF := hF) (hx := hx) hxt).symm.injective (Subtype.ext hp)
  have : Infinite ((X ↘ Spec (.of K)).RationalPoint K) :=
    @Infinite.of_injective _ _ hinf_place f hf
  exact not_finite ((X ↘ Spec (.of K)).RationalPoint K)

/-- Non-tautology separation witness: the algebraic closure `AlgebraicClosure ℚ` does not satisfy
`HasFaltingsMordell`. -/
theorem not_hasFaltingsMordell_algebraicClosure_rat :
    ¬ HasFaltingsMordell (AlgebraicClosure ℚ) :=
  not_hasFaltingsMordell_of_isAlgClosed (AlgebraicClosure ℚ) (by norm_num) (by norm_num)

end FiniteFieldAndAlgClosed

end AlgebraicGeometry

/-! ### 4. Riemann--Hurwitz genus escalation for function-field extensions -/

namespace TauCeti

section RiemannHurwitzEscalation

variable {K : Type*} {F : Type*} {F' : Type*}
  [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

/-- **Hyperbolic Euler-characteristic supermultiplicativity**: for a finite separable extension
`F' / F` of algebraic function fields in one variable sharing the exact constant field `K`,
`[F' : F] * (g(F) - 1) ≤ g(F') - 1` in `ℤ`. -/
theorem finrank_mul_genus_sub_one_le (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F') :
    (Module.finrank F F' : ℤ) * ((genus K F : ℤ) - 1) ≤ (genus K F' : ℤ) - 1 := by
  have hF' : IsFunctionField K F' := hF.finite_extension
  have hhurw := hurwitz_genus_formula_geometricDegree hF hF' hex hex'
  rw [geometricDegree_eq_finrank] at hhurw
  have hdiff := Divisor.degree_different_nonneg K F' hF
  linarith

/-- **Genus monotonicity under finite separable covers with preserved exact constants**: if
`F' / F` is a finite separable extension of function fields sharing the exact constant field `K`,
then `g(F) ≤ g(F')`. -/
theorem genus_le_genus_of_same_constants (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F') :
    genus K F ≤ genus K F' :=
  genus_le_genus hF hF.finite_extension hex hex'

/-- For a finite separable extension `F' / F` of function fields sharing the exact constant field
`K`, if `2 ≤ g(F)`, then `[F' : F] + 1 ≤ g(F')`. -/
theorem finrank_add_one_le_genus (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F')
    (hg : 2 ≤ genus K F) :
    Module.finrank F F' + 1 ≤ genus K F' := by
  have h1 := finrank_mul_genus_sub_one_le hF hex hex'
  have hg1 : (1 : ℤ) ≤ (genus K F : ℤ) - 1 := by omega
  have hmul : (Module.finrank F F' : ℤ) * 1 ≤
      (Module.finrank F F' : ℤ) * ((genus K F : ℤ) - 1) :=
    mul_le_mul_of_nonneg_left hg1 (Nat.cast_nonneg _)
  omega

/-- **Strict higher-genus lower bound**: if `F' / F` is a finite separable extension of function
fields sharing the exact constant field `K` with `2 ≤ g(F)` and `2 ≤ [F' : F]`, then
`3 ≤ g(F')`. -/
theorem three_le_genus_of_two_le_genus (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F')
    (hg : 2 ≤ genus K F) (hd : 2 ≤ Module.finrank F F') :
    3 ≤ genus K F' :=
  (Nat.add_le_add_right hd 1).trans (finrank_add_one_le_genus hF hex hex' hg)

/-- **Strict higher-genus growth**: if `F' / F` is a finite separable extension of function fields
sharing the exact constant field `K` with `2 ≤ g(F)` and `2 ≤ [F' : F]`, then `g(F) < g(F')`. -/
theorem genus_lt_genus_of_two_le_genus (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F')
    (hg : 2 ≤ genus K F) (hd : 2 ≤ Module.finrank F F') :
    genus K F < genus K F' := by
  have h1 := finrank_mul_genus_sub_one_le hF hex hex'
  have hd' : (2 : ℤ) ≤ Module.finrank F F' := by exact_mod_cast hd
  have hmul : 2 * ((genus K F : ℤ) - 1) ≤
      (Module.finrank F F' : ℤ) * ((genus K F : ℤ) - 1) :=
    mul_le_mul_of_nonneg_right hd' (by omega)
  omega

/-- **Ramified elliptic covers enter the Faltings regime**: if `F' / F` is a finite separable
extension of function fields sharing the exact constant field `K` with `g(F) = 1` and nonzero
different divisor `Diff(F'/F) ≠ 0`, then `2 ≤ g(F')`. -/
theorem two_le_genus_of_genus_eq_one_of_different_ne_zero (hF : IsFunctionField K F)
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F')
    (hg : genus K F = 1) (hdiff : Divisor.different K F' hF ≠ 0) :
    2 ≤ genus K F' := by
  have hF' : IsFunctionField K F' := hF.finite_extension
  have hhurw := hurwitz_genus_formula_geometricDegree hF hF' hex hex'
  rw [geometricDegree_eq_finrank, hg] at hhurw
  have hpos : 0 < Divisor.degree (Divisor.different K F' hF) :=
    Divisor.degree_pos hF' (Divisor.different_nonneg K F' hF) hdiff
  omega

end RiemannHurwitzEscalation

end TauCeti

/-! ### 5. Sharpness of the genus-two threshold in genus zero and genus one -/

namespace AlgebraicGeometry

private lemma specMap_algebraMap_self {K : Type u} [CommRing K] :
    Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

section GenusZeroSharpness

/-- Whenever a regular proper curve `X` over a field `K` of genus `X.genus K = 0` possesses a
`K`-rational point, its type `(X ↘ Spec (.of K)).RationalPoint K` of `K`-rational points stands in
bijection with `OnePoint K` (`ℙ¹(K) = K ⊔ {∞}`). -/
theorem nonempty_rationalPoint_equiv_onePoint_of_genus_eq_zero {K : Type u} [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K]
    [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
      IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hg : X.genus K = 0) (hne : Nonempty ((X ↘ Spec (.of K)).RationalPoint K)) :
    Nonempty ((X ↘ Spec (.of K)).RationalPoint K ≃ OnePoint K) := by
  obtain ⟨s⟩ := hne
  obtain ⟨e, he⟩ := X.exists_iso_projectiveLine_of_genus_eq_zero_of_section (k := K)
    (by rwa [← X.genus_def K]) (s.comp_eq.trans specMap_algebraMap_self)
  exact ⟨(Scheme.Hom.rationalPointEquivOfIso K e he.comp_over).trans
    (TauCeti.AlgebraicGeometry.projectiveLine.pointsEquivOnePoint K K)⟩

/-- **Genus-zero dichotomy over infinite fields**: for a regular proper curve `X` of genus
`X.genus K = 0` over an infinite field `K`, the set of `K`-rational points `X(K)` is nonempty if
and only if `X(K)` is infinite. -/
theorem rationalPoint_nonempty_iff_infinite_of_genus_eq_zero {K : Type u} [Field K] [Infinite K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K]
    [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
      IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hg : X.genus K = 0) :
    Nonempty ((X ↘ Spec (.of K)).RationalPoint K) ↔
      Infinite ((X ↘ Spec (.of K)).RationalPoint K) := by
  refine ⟨fun hne ↦ ?_, fun h ↦ @Infinite.nonempty _ h⟩
  obtain ⟨eqv⟩ := nonempty_rationalPoint_equiv_onePoint_of_genus_eq_zero X hg hne
  exact Infinite.of_injective eqv.symm eqv.symm.injective

/-- Concrete genus-zero witness: over any field `K`, the projective line `ℙ¹_K` has cohomological
genus `0`. -/
theorem genus_projectiveLine_eq_zero (K : Type u) [Field K] :
    (TauCeti.AlgebraicGeometry.projectiveLine K).genus K = 0 :=
  TauCeti.AlgebraicGeometry.projectiveLine.genus_eq_zero K

/-- Concrete genus-zero witness: over any infinite field `K`, the projective line `ℙ¹_K` has
infinitely many `K`-rational points. -/
theorem infinite_rationalPoint_projectiveLine (K : Type u) [Field K] [Infinite K] :
    Infinite ((TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)).RationalPoint K) := by
  let eqv := TauCeti.AlgebraicGeometry.projectiveLine.pointsEquivOnePoint K K
  exact Infinite.of_injective eqv.symm eqv.symm.injective

end GenusZeroSharpness

section GenusOneSharpness

/-- For any Weierstrass curve `W` over a commutative ring `R`, its projective Weierstrass model
`W.projModel` is proper over `Spec R`. -/
theorem isProper_projModel_over {R : Type u} [CommRing R] (W : WeierstrassCurve R) :
    IsProper (W.projModel ↘ Spec (.of R)) :=
  inferInstance

/-- For any elliptic Weierstrass curve `W` over a commutative ring `R`, its projective Weierstrass
model `W.projModel` is smooth of relative dimension `1` over `Spec R`. -/
theorem smoothOfRelativeDimension_one_projModel_over {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] :
    SmoothOfRelativeDimension 1 (W.projModel ↘ Spec (.of R)) :=
  inferInstance

/-- For any Weierstrass curve `W` over a commutative ring `R`, its projective Weierstrass model
`W.projModel` is geometrically integral over `Spec R`. -/
instance geometricallyIntegral_projModel_over {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) : GeometricallyIntegral (W.projModel ↘ Spec (.of R)) := by
  rw [W.over_projModel]
  infer_instance

/-- **Cohomological genus of an elliptic curve**: for any elliptic Weierstrass curve `W` over a
field `K`, its projective Weierstrass model `W.projModel` has genus `(W.projModel).genus K = 1`. -/
theorem genus_projModel_eq_one {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.projModel).genus K = 1 := by
  rw [(W.projModel).genus_eq_genus_functionField_of_smooth]
  refine (@TauCeti.genus_eq_of_ringEquiv K K W.projModel.functionField W.toAffine.FunctionField
    _ _ _ _ (Scheme.functionFieldBaseAlgebra K W.projModel) _
    (RingEquiv.refl K) W.projModelFunctionFieldEquiv fun r ↦ ?_).symm.trans
    W.toAffine.genus_functionField
  rw [RingEquiv.refl_apply, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    W.projModelFunctionFieldEquiv_baseRingToFunctionField]

/-- Canonical equivalence between the `K`-rational points of the projective Weierstrass scheme
`W.projModel` over `Spec K` and the Mordell--Weil group `W.toAffine.Point`. -/
def rationalPointProjModelEquiv {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.projModel ↘ Spec (.of K)).RationalPoint K ≃ W.toAffine.Point :=
  (Equiv.subtypeEquivRight fun x ↦ by
    rw [W.over_projModel, specMap_algebraMap_self]).trans W.projModelPointsEquiv

/-- Defining formula for `rationalPointProjModelEquiv`. -/
theorem rationalPointProjModelEquiv_def {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] (x : (W.projModel ↘ Spec (.of K)).RationalPoint K) :
    rationalPointProjModelEquiv W x =
      W.projModelPointsEquiv ⟨x.hom, by
        rw [← W.over_projModel, x.comp_eq, specMap_algebraMap_self]⟩ :=
  (rfl)

/-- `rationalPointProjModelEquiv W` sends the projective zero point `W.projModelZero` to `0`. -/
@[simp, grind =]
theorem rationalPointProjModelEquiv_projModelZero {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] :
    rationalPointProjModelEquiv W
      (.mk W.projModelZero (by
        rw [W.over_projModel, W.projModelZero_projModelOver, specMap_algebraMap_self])) = 0 :=
  W.projModelPointsEquiv_projModelZero

/-- The inverse of `rationalPointProjModelEquiv W` maps `0 : W.toAffine.Point` to `W.projModelZero`.
-/
@[simp, grind =]
theorem rationalPointProjModelEquiv_symm_zero_hom {K : Type u} [Field K] (W : WeierstrassCurve K)
    [W.IsElliptic] :
    ((rationalPointProjModelEquiv W).symm 0).hom = W.projModelZero :=
  congrArg Scheme.Hom.RationalPoint.hom ((rationalPointProjModelEquiv W).symm_apply_eq.mpr
    (rationalPointProjModelEquiv_projModelZero W).symm)

/-- The projective Weierstrass model over `ℚ` of Cremona curve `37a1` (`y² + y = x³ - x`) has
cohomological genus `1`. -/
theorem genus_projModel_curve37a1_rat :
    ((TauCeti.WorkedExamples.curve37a1.baseChange ℚ).projModel).genus ℚ = 1 :=
  genus_projModel_eq_one (TauCeti.WorkedExamples.curve37a1.baseChange ℚ)

/-- The affine rational point `P₀ = (0, 0)` on `37a1` (`y² + y = x³ - x`) over `ℚ` has strictly
positive canonical Néron--Tate height `0 < P₀.canonicalHeight`. -/
theorem canonicalHeight_curve37a1Point_pos :
    0 < TauCeti.WorkedExamples.curve37a1Point.canonicalHeight := by
  refine lt_of_le_of_ne TauCeti.WorkedExamples.curve37a1Point.canonicalHeight_nonneg fun h ↦ ?_
  exact TauCeti.WorkedExamples.not_isOfFinAddOrder_curve37a1Point
    ((WeierstrassCurve.Affine.Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder _).mp h.symm)

/-- **Genus-one sharpness over `ℚ`**: the smooth proper geometrically integral projective
Weierstrass curve `E` of `y² + y = x³ - x` over `ℚ` has genus `1` and infinitely many `ℚ`-rational
points. -/
theorem infinite_rationalPoint_curve37a1 :
    Infinite (((TauCeti.WorkedExamples.curve37a1.baseChange ℚ).projModel ↘
      Spec (.of ℚ)).RationalPoint ℚ) := by
  have hinj : Function.Injective (fun n : ℕ ↦ n • TauCeti.WorkedExamples.curve37a1Point) :=
    injective_nsmul_iff_not_isOfFinAddOrder.mpr
      TauCeti.WorkedExamples.not_isOfFinAddOrder_curve37a1Point
  have : Infinite (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAffine.Point :=
    Infinite.of_injective _ hinj
  exact Infinite.of_injective
    (rationalPointProjModelEquiv (TauCeti.WorkedExamples.curve37a1.baseChange ℚ)).symm
    (rationalPointProjModelEquiv (TauCeti.WorkedExamples.curve37a1.baseChange ℚ)).symm.injective

end GenusOneSharpness

end AlgebraicGeometry
