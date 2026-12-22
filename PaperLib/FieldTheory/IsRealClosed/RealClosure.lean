module

public import PaperLib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.Algebra.Polynomial.Thom.Roots
public import TauCeti.FieldTheory.RealClosure.Basic
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import TauCeti.Algebra.Polynomial.RealClosed.Map
import TauCeti.Algebra.Polynomial.Sturm.Infinity
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots

/-!
# Real Closures: Relative Algebraic Closure, Existence, Uniqueness, and Rigidity

This module develops the relative and universal Artin–Schreier theory of real closures over ordered
base fields, building on `PaperLib.FieldTheory.IsRealClosed.Basic`,
`Mathlib.FieldTheory.AlgebraicClosure`, `TauCeti.FieldTheory.RealClosure`, and the Sturm–Tarski and
Thom sign-determination machinery of `TauCeti`:

1. **Relative algebraic closure inside real closed and formally real fields**:
   for any field extension `E / F`, `algebraicClosure F E` inherits `IsSemireal` from `E`
   (`algebraicClosure.instIsSemireal`) and `IsRealClosed` from `E`
   (`algebraicClosure.instIsRealClosed`). Conversely, every real closed field `F` is relatively
   algebraically closed in every formally real extension field `E`
   (`IsRealClosed.algebraicClosure_eq_bot`), yielding the exact characterization
   `algebraicClosure F E = ⊥ ↔ IsRealClosed F` whenever `E` is real closed
   (`IsRealClosed.algebraicClosure_eq_bot_iff`).
2. **Real closure predicate `IsRealClosure K R` and canonical carrier `RealClosure K`**:
   `IsRealClosure K R` characterizes real closures of an ordered field `K` without requiring a
   pre-existing `LinearOrder` on `R` (`isRealClosure_iff`), while upgrading automatically to strict
   monotonicity and `IsOrderedModule K R` when `R` carries a compatible order
   (`IsRealClosure.algebraMap_strictMono`, `IsRealClosure.instIsOrderedModule`,
   `isRealClosure_iff_strictMono`). Relative algebraic closures inside ordered real closed
   extensions furnish concrete models (`algebraicClosure.isRealClosure`,
   `algebraicClosure.instIsRealClosure`), and `RealClosure K` provides a canonical `Type u` real
   closure of any ordered field `K : Type u`.
3. **Sturm–Tarski–Thom invariance over ordered base fields**:
   for any two strictly monotone field homomorphisms `f₁ : K →+* R₁` and `f₂ : K →+* R₂` into
   ordered real closed fields, Sturm sequences and Ben-Or–Kozen–Reif sign determination show that
   Tarski queries (`Polynomial.tarskiQuery_map_eq_of_strictMono`), distinct root counts
   (`Polynomial.card_roots_toFinset_map_eq_of_strictMono`), root sign counts
   (`Polynomial.signCount_roots_map_eq_of_strictMono`), realized Thom encodings
   (`Polynomial.mem_thomEncodings_map_iff_of_strictMono`,
   `Polynomial.thomEncodings_map_image_eq_of_strictMono`), and polynomial evaluation signs at
   roots with matching Thom encodings (`Polynomial.sign_eval_map_eq_of_thomEncoding_eq`) are
   completely independent of the target real closed extension.
4. **Artin–Schreier extension, uniqueness, canonical isomorphism, and rigidity**:
   homomorphisms out of an algebraic real closed extension into any formally real integral domain
   are uniquely determined by their restriction to the base field
   (`IsRealClosed.ringHom_ext_of_isAlgebraic`, `IsRealClosed.instSubsingletonAlgHom`). Every
   positive-cone-preserving homomorphism `f : K →+* L` from an ordered field `K` into a real closed
   field `L` lifts uniquely to any real closure `R` of `K` (`IsRealClosure.liftRingHom`,
   `IsRealClosure.existsUnique_ringHom`, `IsRealClosure.lift`, `IsRealClosure.instUniqueAlgHom`).
   Consequently any two real closures `R₁, R₂` of `K` are canonically and uniquely `K`-isomorphic
   (`IsRealClosure.equiv`, `IsRealClosure.instUniqueAlgEquiv`, `IsRealClosure.orderRingIso`), and
   every real closure is rigid over `K` (`Unique (R ≃ₐ[K] R)`).
5. **Non-vacuity and separating witnesses**:
   the field of real algebraic numbers `algebraicClosure ℚ ℝ` is a real closure of `ℚ` canonically
   `ℚ`-isomorphic to `RealClosure ℚ`, `RealClosure ℚ` has trivial `ℚ`-automorphism group of
   cardinality `1`, whereas neither `ℚ` (`¬ IsRealClosed ℚ`) nor `ℝ` (`¬ Algebra.IsAlgebraic ℚ ℝ`)
   is a real closure of `ℚ`.

## Main declarations
- `algebraicClosure.instIsSemireal`
- `algebraicClosure.instIsRealClosed`
- `IsRealClosed.algebraicClosure_eq_bot`
- `IsRealClosed.algebraicClosure_eq_bot_iff`
- `IsRealClosure`
- `isRealClosure_iff`
- `isRealClosure_iff_strictMono`
- `IsRealClosure.toIsRealClosed`
- `IsRealClosure.algebraMap_monotone`
- `IsRealClosure.algebraMap_strictMono`
- `IsRealClosure.instIsOrderedModule`
- `algebraicClosure.isRealClosure`
- `algebraicClosure.instIsRealClosure`
- `RealClosure`
- `Polynomial.tarskiQuery_map_eq_of_strictMono`
- `Polynomial.card_roots_toFinset_map_eq_of_strictMono`
- `Polynomial.signCount_roots_map_eq_of_strictMono`
- `Polynomial.mem_thomEncodings_map_iff_of_strictMono`
- `Polynomial.thomEncodings_map_image_eq_of_strictMono`
- `Polynomial.sign_eval_map_eq_of_thomEncoding_eq`
- `IsRealClosed.ringHom_ext_of_isAlgebraic_of_linearOrder`
- `IsRealClosed.ringHom_ext_of_isAlgebraic`
- `IsRealClosed.instSubsingletonAlgHom`
- `IsRealClosed.instUniqueRingEquivOfIsAlgebraicRat`
- `IsRealClosure.liftRingHom`
- `IsRealClosure.existsUnique_ringHom`
- `IsRealClosure.lift`
- `IsRealClosure.instUniqueAlgHom`
- `IsRealClosure.equiv`
- `IsRealClosure.instUniqueAlgEquiv`
- `IsRealClosure.orderRingIso`
- `IsRealClosure.rat_algebraicClosure_real_isRealClosure`
- `IsRealClosure.card_algEquiv_realClosure_rat`
- `IsRealClosure.card_ringEquiv_algebraicClosure_rat_real`
- `IsRealClosure.not_isRealClosure_rat_self`
- `IsRealClosure.not_isRealClosure_rat_real`

## References

* Labib Haddad, *A propos des nombres de Conway: Lettre à un ami*, arXiv:2101.11790 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

open Polynomial SignType Finset IntermediateField TauCeti.SignDetermination
open scoped Matrix Cardinal

/-! ### Relative algebraic closure inside real closed and formally real fields -/

namespace algebraicClosure

section Relative

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The relative algebraic closure of any field `F` inside a semireal extension field `E` is
semireal. -/
instance instIsSemireal [IsSemireal E] : IsSemireal (algebraicClosure F E) :=
  IsSemireal.of_ringHom (algebraicClosure F E).val

/-- The relative algebraic closure of any field `F` inside a real closed extension field `E` is
real closed. -/
instance instIsRealClosed [IsRealClosed E] : IsRealClosed (algebraicClosure F E) where
  isSquare_or_isSquare_neg x := by
    rcases IsRealClosed.isSquare_or_isSquare_neg (x : E) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr_mem : r ∈ algebraicClosure F E := by
        rw [mem_algebraicClosure_iff]
        have hx : IsAlgebraic F (x : E) := mem_algebraicClosure_iff.mp x.property
        have hr2 : IsAlgebraic F (r ^ 2) := by simpa only [sq, ← hr] using hx
        exact hr2.of_pow two_pos
      exact .inl ⟨⟨r, hr_mem⟩, Subtype.ext hr⟩
    · have hr_mem : r ∈ algebraicClosure F E := by
        rw [mem_algebraicClosure_iff]
        have hx : IsAlgebraic F (-(x : E)) := (mem_algebraicClosure_iff.mp x.property).neg
        have hr2 : IsAlgebraic F (r ^ 2) := by simpa only [sq, ← hr] using hx
        exact hr2.of_pow two_pos
      exact .inr ⟨⟨r, hr_mem⟩, Subtype.ext hr⟩
  exists_isRoot_of_odd_natDegree {p} hp := by
    have hdeg : (p.map (algebraMap (algebraicClosure F E) E)).natDegree = p.natDegree :=
      natDegree_map (algebraMap (algebraicClosure F E) E)
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hdeg.symm ▸ hp)
    have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp.pos
    have hralg : IsAlgebraic (algebraicClosure F E) r :=
      ⟨p, hp0, by simpa [IsRoot.def, eval_map, aeval_def] using hr⟩
    have hr_int : IsIntegral F r := isIntegral_trans r hralg.isIntegral
    let r₀ : algebraicClosure F E := ⟨r, mem_algebraicClosure_iff'.mpr hr_int⟩
    refine ⟨r₀, ?_⟩
    rw [IsRoot.def]
    apply (algebraMap (algebraicClosure F E) E).injective
    rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval]
    simpa [IsRoot.def, eval_map, aeval_def, r₀] using hr

end Relative

end algebraicClosure

namespace IsRealClosed

/-- Every real closed field `F` is relatively algebraically closed (`algebraicClosure F E = ⊥`) in
every formally real field extension `E / F`. -/
theorem algebraicClosure_eq_bot {F E : Type*} [Field F] [IsRealClosed F]
    [Field E] [IsFormallyReal E] [Algebra F E] :
    algebraicClosure F E = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [IntermediateField.mem_bot]
  have hint : IsIntegral F x := mem_algebraicClosure_iff'.mp hx
  have hp0 : minpoly F x ≠ 0 := minpoly.ne_zero hint
  have hroot : ((minpoly F x).map (algebraMap F E)).IsRoot x := by
    rw [IsRoot.def, eval_map, ← aeval_def, minpoly.aeval]
  exact Polynomial.mem_range_of_isRoot_map_of_isRealClosed hp0 hroot

/-- Inside a real closed extension field `E / F`, the relative algebraic closure of `F` equals `⊥`
if and only if `F` is real closed. -/
@[simp, grind =]
theorem algebraicClosure_eq_bot_iff {F E : Type*} [Field F] [Field E] [IsRealClosed E]
    [Algebra F E] :
    algebraicClosure F E = ⊥ ↔ IsRealClosed F := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · exact (((IntermediateField.equivOfEq h).trans
      (IntermediateField.botEquiv F E)).toRingEquiv).isRealClosed
  · obtain ⟨o, _⟩ := IsSemireal.exists_linearOrder (K := E)
    let := o
    exact algebraicClosure_eq_bot

end IsRealClosed

/-! ### `IsRealClosure K R` and the canonical `RealClosure K` carrier -/

/-- `IsRealClosure K R` asserts that the `K`-algebra field `R` is a real closure of the ordered
field `K`: `R` is real closed, algebraic over `K`, and every nonnegative element of `K` maps to a
square in `R` (equivalently, the unique ordering on `R` extends the given ordering on `K`). -/
class IsRealClosure (K R : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field R] [Algebra K R] : Prop where
  /-- A real closure is a real closed field. -/
  isRealClosed : IsRealClosed R
  /-- A real closure is algebraic over its base field `K`. -/
  isAlgebraic : Algebra.IsAlgebraic K R
  /-- Every nonnegative element of `K` becomes a square in `R`. -/
  isSquare_algebraMap_of_nonneg {x : K} : 0 ≤ x → IsSquare (algebraMap K R x)

attribute [instance] IsRealClosure.isAlgebraic

/-- Unfolded characterization of `IsRealClosure K R`. -/
@[simp, grind =]
theorem isRealClosure_iff (K R : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field R] [Algebra K R] :
    IsRealClosure K R ↔
      IsRealClosed R ∧ Algebra.IsAlgebraic K R ∧
        ∀ x : K, 0 ≤ x → IsSquare (algebraMap K R x) :=
  ⟨fun h ↦ ⟨h.isRealClosed, h.isAlgebraic, fun _ hx ↦ h.isSquare_algebraMap_of_nonneg hx⟩, fun
      ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun hx ↦ h3 _ hx⟩⟩

namespace IsRealClosure

/-- Extract `IsRealClosed R` from `IsRealClosure K R` with explicit base field `K`. -/
theorem toIsRealClosed (K : Type*) {R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field R] [Algebra K R] [IsRealClosure K R] : IsRealClosed R :=
  IsRealClosure.isRealClosed (K := K)

/-- Every real closed ordered field is a real closure of itself. -/
instance instSelf (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    IsRealClosure R R where
  isRealClosed := inferInstance
  isAlgebraic := .of_finite R R
  isSquare_algebraMap_of_nonneg hx := by simpa using IsSquare.of_nonneg hx

section OrderedTarget

variable {K R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]

/-- When a real closure `R` of `K` carries a compatible ring order, `algebraMap K R` is monotone. -/
theorem algebraMap_monotone [IsRealClosure K R] : Monotone (algebraMap K R) :=
  (monotone_iff_map_nonneg (algebraMap K R)).mpr fun _ hx ↦
    (IsRealClosure.isSquare_algebraMap_of_nonneg hx).nonneg

/-- When a real closure `R` of `K` carries a compatible ring order, `algebraMap K R` is strictly
monotone. -/
theorem algebraMap_strictMono [IsRealClosure K R] : StrictMono (algebraMap K R) :=
  (algebraMap_monotone (K := K) (R := R)).strictMono_of_injective (algebraMap K R).injective

/-- Any compatibly ordered real closure `R` of `K` is an ordered `K`-module. -/
instance instIsOrderedModule [IsRealClosure K R] : IsOrderedModule K R :=
  IsOrderedModule.of_algebraMap_mono (algebraMap_monotone (K := K) (R := R))

/-- Over a compatibly ordered extension field `R`, `IsRealClosure K R` is equivalent to `R` being
real closed, algebraic over `K`, and having strictly monotone `algebraMap K R`. -/
theorem _root_.isRealClosure_iff_strictMono :
    IsRealClosure K R ↔
      IsRealClosed R ∧ Algebra.IsAlgebraic K R ∧ StrictMono (algebraMap K R) := by
  rw [isRealClosure_iff]
  refine and_congr_right fun hrc ↦ and_congr_right fun _ ↦ ?_
  let := hrc
  refine ⟨fun hsq ↦ ((monotone_iff_map_nonneg (algebraMap K R)).mpr
      fun _ hx ↦ (hsq _ hx).nonneg).strictMono_of_injective (algebraMap K R).injective,
    fun hsm x hx ↦ IsSquare.of_nonneg (by simpa using hsm.monotone hx)⟩

end OrderedTarget

end IsRealClosure

namespace algebraicClosure

/-- If `E` is a real closed `K`-algebra in which every nonnegative element of `K` maps to a square,
then the relative algebraic closure `algebraicClosure K E` is a real closure of `K`. -/
theorem isRealClosure {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field E] [IsRealClosed E] [Algebra K E]
    (hsq : ∀ x : K, 0 ≤ x → IsSquare (algebraMap K E x)) :
    IsRealClosure K (algebraicClosure K E) where
  isRealClosed := inferInstance
  isAlgebraic := inferInstance
  isSquare_algebraMap_of_nonneg {x} hx := by
    obtain ⟨r, hr⟩ := hsq x hx
    have hr_mem : r ∈ algebraicClosure K E := by
      rw [mem_algebraicClosure_iff]
      have hx_alg : IsAlgebraic K (algebraMap K E x) := isAlgebraic_algebraMap x
      have hr2 : IsAlgebraic K (r ^ 2) := by simpa only [sq, ← hr] using hx_alg
      exact hr2.of_pow two_pos
    exact ⟨⟨r, hr_mem⟩, Subtype.ext hr⟩

/-- Inside any ordered real closed extension `E` of an ordered field `K` (such as `ℝ` over `ℚ`),
the relative algebraic closure `algebraicClosure K E` is automatically a real closure of `K`. -/
instance instIsRealClosure {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field E] [LinearOrder E] [IsStrictOrderedRing E] [IsRealClosed E]
    [Algebra K E] [SMulPosMono K E] :
    IsRealClosure K (algebraicClosure K E) :=
  isRealClosure fun _ hx ↦ IsSquare.of_nonneg (algebraMap_nonneg E hx)

end algebraicClosure

namespace RealClosure

/-- A chosen maximal ordered intermediate field of `AlgebraicClosure K / K` extending the order of
`K`, used to construct the canonical `RealClosure K` carrier in the same universe. -/
noncomputable def maxOrderedIntermediateField (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    TauCeti.RealClosure.OrderedIntermediateField K (AlgebraicClosure K) :=
  (TauCeti.RealClosure.OrderedIntermediateField.exists_isMax (K := K)
    (L := AlgebraicClosure K)).choose

/-- `RealClosure.maxOrderedIntermediateField K` is maximal among ordered intermediate fields of
`AlgebraicClosure K` extending the order of `K`. -/
theorem maxOrderedIntermediateField_isMax (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : IsMax (maxOrderedIntermediateField K) :=
  (TauCeti.RealClosure.OrderedIntermediateField.exists_isMax (K := K)
    (L := AlgebraicClosure K)).choose_spec

end RealClosure

/-- The canonical real closure of an ordered field `K : Type u`, constructed in `Type u` as a
maximal ordered intermediate field of `AlgebraicClosure K`. -/
noncomputable abbrev RealClosure (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Type u :=
  (RealClosure.maxOrderedIntermediateField K).toIntermediateField

namespace RealClosure

variable (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `RealClosure K` is a real closed field. -/
instance instIsRealClosed : IsRealClosed (RealClosure K) :=
  (maxOrderedIntermediateField K).isRealClosed_of_isMax (maxOrderedIntermediateField_isMax K)

/-- The canonical embedding `algebraMap K (RealClosure K)` is strictly monotone. -/
theorem algebraMap_strictMono : StrictMono (algebraMap K (RealClosure K)) :=
  (maxOrderedIntermediateField K).algebraMap_strictMono

/-- `RealClosure K` is algebraic over `K`. -/
instance instIsAlgebraic : Algebra.IsAlgebraic K (RealClosure K) :=
  Algebra.IsAlgebraic.tower_bot K (maxOrderedIntermediateField K).toIntermediateField
    (AlgebraicClosure K)

/-- `RealClosure K` is a real closure of `K`. -/
instance instIsRealClosure : IsRealClosure K (RealClosure K) :=
  (isRealClosure_iff_strictMono (K := K) (R := RealClosure K)).mpr
    ⟨inferInstance, inferInstance, algebraMap_strictMono K⟩

end RealClosure

/-! ### Sturm–Tarski–Thom invariance over ordered base fields -/

namespace Polynomial

section SturmThomInvariance

variable {K R₁ R₂ : Type*} [Field K] [LinearOrder K]
  [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
  [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]

/-- **Sturm–Tarski invariance**: for any two strictly monotone ring homomorphisms `f₁ : K →+* R₁`
and `f₂ : K →+* R₂` from an ordered field `K` into ordered real closed fields, the Tarski queries of
`p` and `q` in `R₁` and `R₂` are equal. -/
theorem tarskiQuery_map_eq_of_strictMono {f₁ : K →+* R₁} {f₂ : K →+* R₂}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) (p q : K[X]) :
    tarskiQuery (p.map f₁) (q.map f₁) = tarskiQuery (p.map f₂) (q.map f₂) := by
  classical
  rw [tarskiQuery_eq_sum, tarskiQuery_eq_sum,
    ← TauCeti.Sturm.sum_sign_sturmSeq_univ (p.map f₁) (q.map f₁),
    ← TauCeti.Sturm.sum_sign_sturmSeq_univ (p.map f₂) (q.map f₂),
    derivative_map, ← Polynomial.map_mul, sturmSeq_map,
    derivative_map, ← Polynomial.map_mul, sturmSeq_map,
    TauCeti.Sturm.signVariationsAtBot_map _ f₁ hf₁,
    TauCeti.Sturm.signVariationsAtTop_map _ f₁ hf₁,
    TauCeti.Sturm.signVariationsAtBot_map _ f₂ hf₂,
    TauCeti.Sturm.signVariationsAtTop_map _ f₂ hf₂]

/-- **Sturm root-count invariance**: a polynomial `p : K[X]` over an ordered field `K` has the exact
same number of distinct roots in any two ordered real closed extensions of `K`. -/
theorem card_roots_toFinset_map_eq_of_strictMono [DecidableEq R₁] [DecidableEq R₂]
    {f₁ : K →+* R₁} {f₂ : K →+* R₂} (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) (p : K[X]) :
    (p.map f₁).roots.toFinset.card = (p.map f₂).roots.toFinset.card := by
  have h := tarskiQuery_map_eq_of_strictMono hf₁ hf₂ p 1
  simp only [Polynomial.map_one, tarskiQuery_one_right, Nat.cast_inj] at h
  convert h

/-- **Ben-Or–Kozen–Reif sign-count invariance**: the number of distinct roots of `p` realizing a
prescribed sign tuple `σ` on a finite family `Q : J → K[X]` is identical across all ordered real
closed extensions of `K`. -/
theorem signCount_roots_map_eq_of_strictMono [DecidableEq R₁] [DecidableEq R₂]
    {J : Type*} [Finite J] {f₁ : K →+* R₁} {f₂ : K →+* R₂}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) (p : K[X]) (Q : J → K[X]) (σ : J → SignType) :
    Finset.signCount (p.map f₁).roots.toFinset (fun j ↦ (Q j).map f₁) σ =
      Finset.signCount (p.map f₂).roots.toFinset (fun j ↦ (Q j).map f₂) σ := by
  classical
  cases nonempty_fintype J
  have hq : (fun e : J → Fin 3 ↦
      (tarskiQuery (p.map f₁) (∏ j, ((Q j).map f₁) ^ (e j).val) : ℚ)) =
      (fun e : J → Fin 3 ↦
      (tarskiQuery (p.map f₂) (∏ j, ((Q j).map f₂) ^ (e j).val) : ℚ)) := by
    funext e
    congr 1
    simpa only [Polynomial.map_prod, Polynomial.map_pow] using
      tarskiQuery_map_eq_of_strictMono hf₁ hf₂ p (∏ j, Q j ^ (e j).val)
  have hm := congrFun (congrArg (fullInverse J *ᵥ ·) hq) σ
  rw [fullInverse_mulVec_tarskiQuery, fullInverse_mulVec_tarskiQuery] at hm
  convert Nat.cast_injective hm

/-- **Thom encoding invariance (membership)**: a sign word `σ : Fin p.natDegree → SignType` is
realized as the Thom encoding of a root of `p.map f₁` if and only if it is realized as the Thom
encoding of a root of `p.map f₂`. -/
theorem mem_thomEncodings_map_iff_of_strictMono {f₁ : K →+* R₁} {f₂ : K →+* R₂}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) (p : K[X]) (σ : Fin p.natDegree → SignType) :
    (σ ∘ Fin.cast (natDegree_map_eq_of_injective f₁.injective p)) ∈
        (p.map f₁).thomEncodings ↔
      (σ ∘ Fin.cast (natDegree_map_eq_of_injective f₂.injective p)) ∈
        (p.map f₂).thomEncodings := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp₁ : p.map f₁ ≠ 0 := map_ne_zero hp
  have hp₂ : p.map f₂ ≠ 0 := map_ne_zero hp
  let Q : Fin p.natDegree → K[X] := fun j ↦ derivative^[j.val + 1] p
  have hsc := signCount_roots_map_eq_of_strictMono hf₁ hf₂ p Q σ
  have hpos : 0 < Finset.signCount (p.map f₁).roots.toFinset (fun j ↦ (Q j).map f₁) σ ↔
      0 < Finset.signCount (p.map f₂).roots.toFinset (fun j ↦ (Q j).map f₂) σ := by
    rw [hsc]
  rw [signCount_roots_pos hp₁, signCount_roots_pos hp₂] at hpos
  rw [mem_thomEncodings, mem_thomEncodings]
  refine ⟨fun ⟨_, x₁, hx₁, hθ₁⟩ ↦ ⟨hp₂, ?_⟩, fun ⟨_, x₂, hx₂, hθ₂⟩ ↦ ⟨hp₁, ?_⟩⟩
  · have hex₁ : ∃ x : R₁, (p.map f₁).eval x = 0 ∧
        ∀ j : Fin p.natDegree, sign (((Q j).map f₁).eval x) = σ j := by
      refine ⟨x₁, hx₁, fun j ↦ ?_⟩
      have hj := congrFun hθ₁ (Fin.cast (natDegree_map_eq_of_injective f₁.injective p).symm j)
      simpa [Q, thomEncoding_apply, derivativeSign_def, iterate_derivative_map] using hj
    obtain ⟨x₂, hx₂, hσ₂⟩ := hpos.mp hex₁
    refine ⟨x₂, hx₂, ?_⟩
    ext i
    have hj := hσ₂ (Fin.cast (natDegree_map_eq_of_injective f₂.injective p) i)
    simpa [Q, thomEncoding_apply, derivativeSign_def, iterate_derivative_map] using hj
  · have hex₂ : ∃ x : R₂, (p.map f₂).eval x = 0 ∧
        ∀ j : Fin p.natDegree, sign (((Q j).map f₂).eval x) = σ j := by
      refine ⟨x₂, hx₂, fun j ↦ ?_⟩
      have hj := congrFun hθ₂ (Fin.cast (natDegree_map_eq_of_injective f₂.injective p).symm j)
      simpa [Q, thomEncoding_apply, derivativeSign_def, iterate_derivative_map] using hj
    obtain ⟨x₁, hx₁, hσ₁⟩ := hpos.mpr hex₂
    refine ⟨x₁, hx₁, ?_⟩
    ext i
    have hj := hσ₁ (Fin.cast (natDegree_map_eq_of_injective f₁.injective p) i)
    simpa [Q, thomEncoding_apply, derivativeSign_def, iterate_derivative_map] using hj

/-- **Thom encoding invariance (finite sets)**: transported to `Fin p.natDegree → SignType`, the
finite sets of realized Thom encodings of `p.map f₁` and `p.map f₂` coincide. -/
theorem thomEncodings_map_image_eq_of_strictMono {f₁ : K →+* R₁} {f₂ : K →+* R₂}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) (p : K[X]) :
    (p.map f₁).thomEncodings.image
        (fun σ ↦ σ ∘ Fin.cast (natDegree_map_eq_of_injective f₁.injective p).symm) =
      (p.map f₂).thomEncodings.image
        (fun σ ↦ σ ∘ Fin.cast (natDegree_map_eq_of_injective f₂.injective p).symm) := by
  classical
  ext σ
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨τ₁, hτ₁, rfl⟩
    refine ⟨τ₁ ∘ Fin.cast (natDegree_map_eq_of_injective f₁.injective p).symm ∘
        Fin.cast (natDegree_map_eq_of_injective f₂.injective p), ?_, ?_⟩
    · exact (mem_thomEncodings_map_iff_of_strictMono hf₁ hf₂ p
        (τ₁ ∘ Fin.cast (natDegree_map_eq_of_injective f₁.injective p).symm)).mp
        (by simpa [Function.comp_def] using hτ₁)
    · ext i; simp
  · rintro ⟨τ₂, hτ₂, rfl⟩
    refine ⟨τ₂ ∘ Fin.cast (natDegree_map_eq_of_injective f₂.injective p).symm ∘
        Fin.cast (natDegree_map_eq_of_injective f₁.injective p), ?_, ?_⟩
    · exact (mem_thomEncodings_map_iff_of_strictMono hf₁ hf₂ p
        (τ₂ ∘ Fin.cast (natDegree_map_eq_of_injective f₂.injective p).symm)).mpr
        (by simpa [Function.comp_def] using hτ₂)
    · ext i; simp

/-- **Evaluation-sign invariance at Thom-matched roots**: if `x₁ : R₁` and `x₂ : R₂` are roots of
`p.map f₁` and `p.map f₂` (for `p ≠ 0`) with matching Thom encodings, then every polynomial
`r : K[X]` has the exact same evaluation sign at `x₁` and at `x₂`. -/
theorem sign_eval_map_eq_of_thomEncoding_eq {f₁ : K →+* R₁} {f₂ : K →+* R₂}
    (hf₁ : StrictMono f₁) (hf₂ : StrictMono f₂) {p : K[X]} (hp : p ≠ 0) (r : K[X])
    {x₁ : R₁} {x₂ : R₂} (hx₁ : (p.map f₁).eval x₁ = 0) (hx₂ : (p.map f₂).eval x₂ = 0)
    (hθ : thomEncoding (p.map f₁) x₁ ∘
        Fin.cast (natDegree_map_eq_of_injective f₁.injective p).symm =
      thomEncoding (p.map f₂) x₂ ∘
        Fin.cast (natDegree_map_eq_of_injective f₂.injective p).symm) :
    sign ((r.map f₁).eval x₁) = sign ((r.map f₂).eval x₂) := by
  classical
  have hp₁ : p.map f₁ ≠ 0 := map_ne_zero hp
  have hp₂ : p.map f₂ ≠ 0 := map_ne_zero hp
  let Q : Option (Fin p.natDegree) → K[X] :=
    Option.elim' r (fun j ↦ derivative^[j.val + 1] p)
  let σ : Option (Fin p.natDegree) → SignType :=
    Option.elim' (sign ((r.map f₁).eval x₁))
      (thomEncoding (p.map f₁) x₁ ∘
        Fin.cast (natDegree_map_eq_of_injective f₁.injective p).symm)
  have hex₁ : ∃ x : R₁, (p.map f₁).eval x = 0 ∧
      ∀ j : Option (Fin p.natDegree), sign (((Q j).map f₁).eval x) = σ j := by
    refine ⟨x₁, hx₁, fun j ↦ ?_⟩
    cases j with
    | none => rfl
    | some i =>
      simp [Q, σ, thomEncoding_apply, derivativeSign_def, iterate_derivative_map]
  have hpos₁ : 0 < Finset.signCount (p.map f₁).roots.toFinset (fun j ↦ (Q j).map f₁) σ :=
    (signCount_roots_pos hp₁ _ _).mpr hex₁
  rw [signCount_roots_map_eq_of_strictMono hf₁ hf₂ p Q σ, signCount_roots_pos hp₂] at hpos₁
  obtain ⟨y₂, hy₂, hσ₂⟩ := hpos₁
  have hθy : thomEncoding (p.map f₂) y₂ = thomEncoding (p.map f₂) x₂ := by
    ext k
    let i : Fin p.natDegree := Fin.cast (natDegree_map_eq_of_injective f₂.injective p) k
    have hi := hσ₂ (some i)
    have hθk := congrFun hθ i
    simpa [Q, σ, i, thomEncoding_apply, derivativeSign_def, iterate_derivative_map] using
      hi.trans hθk
  have hyx : y₂ = x₂ :=
    thomEncoding_injOn (p.map f₂) TauCeti.RealClosure.polynomialRolle_of_isRealClosed hp₂
      hy₂ hx₂ hθy
  subst hyx
  exact (hσ₂ none).symm

end SturmThomInvariance

end Polynomial

/-! ### Artin–Schreier extension, uniqueness, equivalence, and rigidity -/

private lemma isSemireal_fractionRing {L : Type*} [CommRing L] [IsDomain L] [IsFormallyReal L] :
    IsSemireal (FractionRing L) := by
  have clear_denom {s : FractionRing L} (hs : IsSumSq s) :
      ∃ d : L, d ≠ 0 ∧ ∃ t : L, IsSumSq t ∧
        (algebraMap L (FractionRing L) d) ^ 2 * s = algebraMap L (FractionRing L) t := by
    induction hs using IsSumSq.rec' with
    | zero => exact ⟨1, one_ne_zero, 0, .zero, by simp⟩
    | @sq_add _ s₀ ha _ ih =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective L u
      have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      obtain ⟨d, hd, t, ht, hdt⟩ := ih
      have hb' : algebraMap L (FractionRing L) b ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective L (FractionRing L))).mpr hb0
      refine ⟨b * d, mul_ne_zero hb0 hd, (a * d) * (a * d) + (b * b) * t,
        (IsSumSq.mul_self (a * d)).add ((IsSumSq.mul_self b).mul ht), ?_⟩
      simp only [map_mul, map_add]
      calc
        (algebraMap L (FractionRing L) b * algebraMap L (FractionRing L) d) ^ 2 *
            (algebraMap L (FractionRing L) a / algebraMap L (FractionRing L) b *
              (algebraMap L (FractionRing L) a / algebraMap L (FractionRing L) b) + s₀)
          = (algebraMap L (FractionRing L) b *
              (algebraMap L (FractionRing L) a / algebraMap L (FractionRing L) b)) *
            (algebraMap L (FractionRing L) b *
              (algebraMap L (FractionRing L) a / algebraMap L (FractionRing L) b)) *
            (algebraMap L (FractionRing L) d) ^ 2 +
            (algebraMap L (FractionRing L) b * algebraMap L (FractionRing L) b) *
              ((algebraMap L (FractionRing L) d) ^ 2 * s₀) := by ring
        _ = _ := by
          rw [mul_div_cancel₀ _ hb', hdt]
          ring
  refine .of_not_isSumSq_neg_one fun hneg ↦ ?_
  obtain ⟨d, hd, t, ht, hdt⟩ := clear_denom hneg
  have hzero : d * d + t = 0 := by
    apply IsFractionRing.injective L (FractionRing L)
    rw [map_add, map_mul, map_zero, ← hdt]
    ring
  have hd2 : d * d = 0 := IsFormallyReal.eq_zero_of_add_right (.mul_self d) ht hzero
  exact hd (mul_self_eq_zero.mp hd2)

private lemma strictMono_eq_on_finset {α β : Type*} [LinearOrder α] [LinearOrder β]
    {g₁ g₂ : α → β} (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) {S : Finset α}
    (himg : S.image g₁ = S.image g₂) {x : α} (hx : x ∈ S) :
    g₁ x = g₂ x := by
  let f₁ : S → β := fun a ↦ g₁ a.val
  let f₂ : S → β := fun a ↦ g₂ a.val
  have hf₁ : StrictMono f₁ := fun _ _ hab ↦ hg₁ hab
  have hf₂ : StrictMono f₂ := fun _ _ hab ↦ hg₂ hab
  have hrange : Set.range f₁ = Set.range f₂ := by
    have hr₁ : Set.range f₁ = ↑(S.image g₁) := by ext y; simp [f₁]
    have hr₂ : Set.range f₂ = ↑(S.image g₂) := by ext y; simp [f₂]
    rw [hr₁, hr₂, himg]
  exact congrFun (hf₁.eq_of_range_eq hf₂ hrange) ⟨x, hx⟩

namespace IsRealClosed

/-- Any two ring homomorphisms out of an algebraic real closed extension `R / K` into a strictly
ordered commutative ring `L` that agree on `K` are equal. -/
theorem ringHom_ext_of_isAlgebraic_of_linearOrder
    {K R L : Type*} [Field K] [Field R] [IsRealClosed R] [Algebra K R] [Algebra.IsAlgebraic K R]
    [CommRing L] [LinearOrder L] [IsStrictOrderedRing L]
    {g₁ g₂ : R →+* L} (h : g₁.comp (algebraMap K R) = g₂.comp (algebraMap K R)) :
    g₁ = g₂ := by
  classical
  let := IsRealClosed.linearOrder R
  have := IsRealClosed.isStrictOrderedRing R
  have hg₁ : StrictMono g₁ := g₁.strictMono_of_isRealClosed
  have hg₂ : StrictMono g₂ := g₂.strictMono_of_isRealClosed
  ext x
  let p : K[X] := minpoly K x
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  let pR : R[X] := p.map (algebraMap K R)
  have hmap_eq : pR.map g₁ = pR.map g₂ := by
    simp only [pR, Polynomial.map_map, h]
  have himg : pR.roots.toFinset.image g₁ = pR.roots.toFinset.image g₂ := by
    rw [← roots_toFinset_map_of_isRealClosed, ← roots_toFinset_map_of_isRealClosed, hmap_eq]
  have hx_mem : x ∈ pR.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hp0), IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval K x
  exact strictMono_eq_on_finset hg₁ hg₂ himg hx_mem

/-- **Homomorphism uniqueness**: any two ring homomorphisms out of an algebraic real closed
extension `R / K` into a formally real integral domain `L` that agree on `K` are equal. -/
theorem ringHom_ext_of_isAlgebraic
    {K R L : Type*} [Field K] [Field R] [IsRealClosed R] [Algebra K R] [Algebra.IsAlgebraic K R]
    [CommRing L] [IsDomain L] [IsFormallyReal L]
    {g₁ g₂ : R →+* L} (h : g₁.comp (algebraMap K R) = g₂.comp (algebraMap K R)) :
    g₁ = g₂ := by
  have : IsSemireal (FractionRing L) := isSemireal_fractionRing
  obtain ⟨o, _⟩ := IsSemireal.exists_linearOrder (K := FractionRing L)
  let := o
  let ι : L →+* FractionRing L := algebraMap L (FractionRing L)
  have hinj : Function.Injective ι := IsFractionRing.injective L (FractionRing L)
  have hcomp : (ι.comp g₁).comp (algebraMap K R) = (ι.comp g₂).comp (algebraMap K R) := by
    rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc]
  have heq := ringHom_ext_of_isAlgebraic_of_linearOrder hcomp
  ext x
  exact hinj (RingHom.congr_fun heq x)

/-- At most one `K`-algebra homomorphism exists from an algebraic real closed extension `R / K` into
any formally real integral domain `L`. -/
instance instSubsingletonAlgHom
    {K R L : Type*} [Field K] [Field R] [IsRealClosed R] [Algebra K R] [Algebra.IsAlgebraic K R]
    [CommRing L] [IsDomain L] [IsFormallyReal L] [Algebra K L] :
    Subsingleton (R →ₐ[K] L) where
  allEq f₁ f₂ := by
    apply AlgHom.toRingHom_injective
    exact ringHom_ext_of_isAlgebraic (K := K) (f₁.comp_algebraMap.trans f₂.comp_algebraMap.symm)

/-- **Ring-automorphism rigidity over `ℚ`**: any real closed field `R` algebraic over `ℚ` (in
particular, any real closure of `ℚ`) has trivial ring automorphism group `Unique (R ≃+* R)`. -/
instance instUniqueRingEquivOfIsAlgebraicRat
    {R : Type*} [Field R] [IsRealClosed R] [Algebra ℚ R] [Algebra.IsAlgebraic ℚ R] :
    Unique (R ≃+* R) where
  default := RingEquiv.refl R
  uniq e := by
    obtain ⟨o, _⟩ := IsSemireal.exists_linearOrder (K := R)
    let := o
    have hcomp : e.toRingHom.comp (algebraMap ℚ R) = (RingHom.id R).comp (algebraMap ℚ R) :=
      Subsingleton.elim _ _
    exact RingEquiv.toRingHom_injective (ringHom_ext_of_isAlgebraic (K := ℚ) hcomp)

end IsRealClosed

namespace IsRealClosure

section Lift

variable {K : Type u} {R : Type v} {L : Type w}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field R] [Algebra K R] [IsRealClosure K R]
  [Field L] [IsRealClosed L]

private lemma exists_root_thomEncoding_of_strictMono
    [LinearOrder R] [IsStrictOrderedRing R] [LinearOrder L] [IsStrictOrderedRing L]
    (f : K →+* L) (hf : StrictMono f) (x : R) :
    ∃! y : L, ((minpoly K x).map f).eval y = 0 ∧
      thomEncoding ((minpoly K x).map f) y ∘
          Fin.cast (natDegree_map_eq_of_injective f.injective (minpoly K x)).symm =
        thomEncoding ((minpoly K x).map (algebraMap K R)) x ∘
          Fin.cast
            (natDegree_map_eq_of_injective (algebraMap K R).injective (minpoly K x)).symm := by
  have : IsRealClosed R := toIsRealClosed K
  have hι : StrictMono (algebraMap K R) := algebraMap_strictMono
  let p : K[X] := minpoly K x
  have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hx_eval : (p.map (algebraMap K R)).eval x = 0 := by
    rw [eval_map, ← aeval_def]
    exact minpoly.aeval K x
  let σ : Fin p.natDegree → SignType :=
    thomEncoding (p.map (algebraMap K R)) x ∘
      Fin.cast (natDegree_map_eq_of_injective (algebraMap K R).injective p).symm
  have hσR : (σ ∘ Fin.cast (natDegree_map_eq_of_injective (algebraMap K R).injective p)) ∈
      (p.map (algebraMap K R)).thomEncodings := by
    have hcomp : σ ∘ Fin.cast (natDegree_map_eq_of_injective (algebraMap K R).injective p) =
        thomEncoding (p.map (algebraMap K R)) x := by
      ext i; simp [σ]
    rw [hcomp]
    exact thomEncoding_mem_thomEncodings (map_ne_zero hp0) hx_eval
  have hσL : (σ ∘ Fin.cast (natDegree_map_eq_of_injective f.injective p)) ∈
      (p.map f).thomEncodings :=
    (mem_thomEncodings_map_iff_of_strictMono hι hf p σ).mp hσR
  obtain ⟨y, ⟨hy0, hyθ⟩, hyu⟩ := existsUnique_eval_eq_zero_thomEncoding_eq
    TauCeti.RealClosure.polynomialRolle_of_isRealClosed hσL
  refine ⟨y, ⟨hy0, ?_⟩, fun z ⟨hz0, hzθ⟩ ↦ hyu z ⟨hz0, ?_⟩⟩
  · ext i
    have hi := congrFun hyθ (Fin.cast (natDegree_map_eq_of_injective f.injective p).symm i)
    simpa [σ] using hi
  · ext j
    have hj := congrFun hzθ (Fin.cast (natDegree_map_eq_of_injective f.injective p) j)
    simpa [σ] using hj

private noncomputable def liftFun (f : K →+* L) (hf : ∀ x : K, 0 ≤ x → IsSquare (f x)) (x : R) :
    L := by
  have : IsRealClosed R := toIsRealClosed K
  let := IsRealClosed.linearOrder R
  have := IsRealClosed.isStrictOrderedRing R
  let := IsRealClosed.linearOrder L
  have := IsRealClosed.isStrictOrderedRing L
  have hf_mono : StrictMono f :=
    ((monotone_iff_map_nonneg f).mpr fun a ha ↦
      (hf a ha).nonneg).strictMono_of_injective f.injective
  exact (exists_root_thomEncoding_of_strictMono f hf_mono x).choose

private lemma liftFun_eq_eval₂_of_aeval_eq
    (f : K →+* L) (hf : ∀ x : K, 0 ≤ x → IsSquare (f x))
    {α x : R} {q : K[X]} (hq : aeval α q = x) :
    liftFun f hf x = q.eval₂ f (liftFun f hf α) := by
  have : IsRealClosed R := toIsRealClosed K
  let := IsRealClosed.linearOrder R
  have := IsRealClosed.isStrictOrderedRing R
  let := IsRealClosed.linearOrder L
  have := IsRealClosed.isStrictOrderedRing L
  have hι : StrictMono (algebraMap K R) := algebraMap_strictMono
  have hf_mono : StrictMono f :=
    ((monotone_iff_map_nonneg f).mpr fun a ha ↦
      (hf a ha).nonneg).strictMono_of_injective f.injective
  let pα : K[X] := minpoly K α
  have hpα0 : pα ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  have hαR : (pα.map (algebraMap K R)).eval α = 0 := by
    rw [eval_map, ← aeval_def]
    exact minpoly.aeval K α
  have hαL_spec := (exists_root_thomEncoding_of_strictMono f hf_mono α).choose_spec.1
  set β := (exists_root_thomEncoding_of_strictMono f hf_mono α).choose
  let y : L := q.eval₂ f β
  let px : K[X] := minpoly K x
  have hxR : (px.map (algebraMap K R)).eval x = 0 := by
    rw [eval_map, ← aeval_def]
    exact minpoly.aeval K x
  have hqR : (q.map (algebraMap K R)).eval α = x := by
    rw [eval_map, ← aeval_def, hq]
  have hy_root : (px.map f).eval y = 0 := by
    have hcompR : ((px.comp q).map (algebraMap K R)).eval α = 0 := by
      rw [Polynomial.map_comp, eval_comp, hqR, hxR]
    have hsign := sign_eval_map_eq_of_thomEncoding_eq hι hf_mono hpα0 (px.comp q) hαR
      hαL_spec.1 hαL_spec.2.symm
    rw [hcompR, sign_zero, eq_comm, sign_eq_zero_iff] at hsign
    simpa only [y, Polynomial.map_comp, eval_comp, eval_map] using hsign
  have hy_thom : thomEncoding (px.map f) y ∘
        Fin.cast (natDegree_map_eq_of_injective f.injective px).symm =
      thomEncoding (px.map (algebraMap K R)) x ∘
        Fin.cast (natDegree_map_eq_of_injective (algebraMap K R).injective px).symm := by
    ext i
    let r : K[X] := (derivative^[i.val + 1] px).comp q
    have hsign := sign_eval_map_eq_of_thomEncoding_eq hι hf_mono hpα0 r hαR
      hαL_spec.1 hαL_spec.2.symm
    have hR : ((r.map (algebraMap K R)).eval α) =
        ((derivative^[i.val + 1] (px.map (algebraMap K R))).eval x) := by
      rw [Polynomial.map_comp, eval_comp, hqR, iterate_derivative_map]
    have hL : ((r.map f).eval β) =
        ((derivative^[i.val + 1] (px.map f)).eval y) := by
      simp [r, y, Polynomial.map_comp, eval_comp, iterate_derivative_map, eval_map]
    simpa [thomEncoding_apply, derivativeSign_def, hR, hL] using hsign.symm
  exact ((exists_root_thomEncoding_of_strictMono f hf_mono x).choose_spec.2 y
    ⟨hy_root, hy_thom⟩).symm

private lemma exists_primitive_aeval_pair (x y : R) :
    ∃ (α : R) (qx qy : K[X]), aeval α qx = x ∧ aeval α qy = y := by
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hy_int : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional K K⟮x, y⟯ :=
    IntermediateField.finiteDimensional_adjoin (S := ({x, y} : Set R)) (by
      rintro z (rfl | rfl)
      · exact hx_int
      · exact hy_int)
  obtain ⟨α₀, hprim⟩ := Field.exists_primitive_element K K⟮x, y⟯
  have hα₀_int : IsIntegral K α₀ := Algebra.IsIntegral.isIntegral α₀
  have hx_mem : (⟨x, subset_adjoin K ({x, y} : Set R) (by simp)⟩ : K⟮x, y⟯) ∈ K⟮α₀⟯ := by
    rw [hprim]; exact mem_top
  have hy_mem : (⟨y, subset_adjoin K ({x, y} : Set R) (by simp)⟩ : K⟮x, y⟯) ∈ K⟮α₀⟯ := by
    rw [hprim]; exact mem_top
  obtain ⟨qx, -, hqx⟩ := (adjoin.powerBasis hα₀_int).exists_eq_aeval
    ⟨⟨x, subset_adjoin K ({x, y} : Set R) (by simp)⟩, hx_mem⟩
  obtain ⟨qy, -, hqy⟩ := (adjoin.powerBasis hα₀_int).exists_eq_aeval
    ⟨⟨y, subset_adjoin K ({x, y} : Set R) (by simp)⟩, hy_mem⟩
  refine ⟨α₀.val, qx, qy, ?_, ?_⟩
  · have h1 := congrArg (fun u : K⟮α₀⟯ ↦ (u : K⟮x, y⟯).val) hqx
    have h2 :
        ((aeval (adjoin.powerBasis hα₀_int).gen qx : K⟮α₀⟯) : K⟮x, y⟯).val = aeval α₀.val qx := by
      have ha1 := aeval_algebraMap_apply K⟮x, y⟯ (AdjoinSimple.gen K α₀) qx
      have ha2 := aeval_algebraMap_apply R α₀ qx
      have hval := (congrArg Subtype.val ha1).symm.trans ha2.symm
      simp only [IntermediateField.algebraMap_apply] at hval ⊢
      exact hval
    exact h2.symm.trans h1.symm
  · have h1 := congrArg (fun u : K⟮α₀⟯ ↦ (u : K⟮x, y⟯).val) hqy
    have h2 :
        ((aeval (adjoin.powerBasis hα₀_int).gen qy : K⟮α₀⟯) : K⟮x, y⟯).val = aeval α₀.val qy := by
      have ha1 := aeval_algebraMap_apply K⟮x, y⟯ (AdjoinSimple.gen K α₀) qy
      have ha2 := aeval_algebraMap_apply R α₀ qy
      have hval := (congrArg Subtype.val ha1).symm.trans ha2.symm
      simp only [IntermediateField.algebraMap_apply] at hval ⊢
      exact hval
    exact h2.symm.trans h1.symm

/-- **Artin–Schreier ring homomorphism lift**: given a real closure `R` of an ordered field `K` and
any ring homomorphism `f : K →+* L` into a real closed field `L` mapping nonnegative elements of `K`
to squares in `L`, `IsRealClosure.liftRingHom f hf` is the unique ring homomorphism `R →+* L`
extending `f`. -/
@[no_expose]
noncomputable def liftRingHom (f : K →+* L) (hf : ∀ x : K, 0 ≤ x → IsSquare (f x)) : R →+* L where
  toFun := liftFun f hf
  map_one' := by
    have h := liftFun_eq_eval₂_of_aeval_eq f hf (α := (1 : R)) (x := (1 : R))
      (q := (1 : K[X])) (map_one _)
    simpa using h
  map_zero' := by
    have h := liftFun_eq_eval₂_of_aeval_eq f hf (α := (1 : R)) (x := (0 : R))
      (q := (0 : K[X])) (map_zero _)
    simpa using h
  map_mul' x y := by
    obtain ⟨α, qx, qy, hqx, hqy⟩ := exists_primitive_aeval_pair (K := K) x y
    have hxy : aeval α (qx * qy) = x * y := by rw [map_mul, hqx, hqy]
    rw [liftFun_eq_eval₂_of_aeval_eq f hf hxy,
      liftFun_eq_eval₂_of_aeval_eq f hf hqx,
      liftFun_eq_eval₂_of_aeval_eq f hf hqy, eval₂_mul]
  map_add' x y := by
    obtain ⟨α, qx, qy, hqx, hqy⟩ := exists_primitive_aeval_pair (K := K) x y
    have hxy : aeval α (qx + qy) = x + y := by rw [map_add, hqx, hqy]
    rw [liftFun_eq_eval₂_of_aeval_eq f hf hxy,
      liftFun_eq_eval₂_of_aeval_eq f hf hqx,
      liftFun_eq_eval₂_of_aeval_eq f hf hqy, eval₂_add]

/-- `IsRealClosure.liftRingHom f hf` extends `f` along `algebraMap K R`. -/
@[simp]
theorem liftRingHom_algebraMap (f : K →+* L) (hf : ∀ x : K, 0 ≤ x → IsSquare (f x)) (c : K) :
    liftRingHom (R := R) f hf (algebraMap K R c) = f c := by
  change liftFun f hf (algebraMap K R c) = f c
  have h := liftFun_eq_eval₂_of_aeval_eq f hf (α := (1 : R)) (x := algebraMap K R c)
    (q := C c) (aeval_C _ _)
  simpa using h

/-- Composing `IsRealClosure.liftRingHom f hf` with `algebraMap K R` recovers `f`. -/
@[simp]
theorem liftRingHom_comp_algebraMap (f : K →+* L) (hf : ∀ x : K, 0 ≤ x → IsSquare (f x)) :
    (liftRingHom (R := R) f hf).comp (algebraMap K R) = f := by
  ext c
  exact liftRingHom_algebraMap f hf c

/-- Any ring homomorphism `g : R →+* L` extending `f : K →+* L` equals `liftRingHom f hf`. -/
theorem liftRingHom_unique (f : K →+* L) (hf : ∀ x : K, 0 ≤ x → IsSquare (f x))
    {g : R →+* L} (hg : g.comp (algebraMap K R) = f) :
    g = liftRingHom (R := R) f hf := by
  have : IsRealClosed R := toIsRealClosed K
  obtain ⟨o, _⟩ := IsSemireal.exists_linearOrder (K := L)
  let := o
  exact IsRealClosed.ringHom_ext_of_isAlgebraic
    (hg.trans (liftRingHom_comp_algebraMap f hf).symm)

/-- **Artin–Schreier existence and uniqueness of extensions**: for any real closure `R` of `K` and
any positive-cone-preserving ring homomorphism `f : K →+* L` into a real closed field `L`, there
exists a unique ring homomorphism `g : R →+* L` with `g.comp (algebraMap K R) = f`. -/
theorem existsUnique_ringHom (f : K →+* L) (hf : ∀ x : K, 0 ≤ x → IsSquare (f x)) :
    ∃! g : R →+* L, g.comp (algebraMap K R) = f :=
  ⟨liftRingHom f hf, liftRingHom_comp_algebraMap f hf, fun _ hg ↦ liftRingHom_unique f hf hg⟩

end Lift

section AlgLift

variable (K : Type u) (R : Type v) (L : Type w)
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field R] [Algebra K R] [IsRealClosure K R]
  [Field L] [IsRealClosed L] [Algebra K L]

/-- **Artin–Schreier `K`-algebra lift**: if `R` is a real closure of `K` and `L` is a real closed
`K`-algebra in which nonnegative elements of `K` map to squares, there is a canonical `K`-algebra
homomorphism `R →ₐ[K] L`. -/
noncomputable def lift (hL : ∀ x : K, 0 ≤ x → IsSquare (algebraMap K L x)) : R →ₐ[K] L :=
  { liftRingHom (R := R) (algebraMap K L) hL with
    commutes' := liftRingHom_algebraMap (algebraMap K L) hL }

/-- Definitional bridge from `IsRealClosure.lift` to `IsRealClosure.liftRingHom`. -/
theorem toRingHom_lift (hL : ∀ x : K, 0 ≤ x → IsSquare (algebraMap K L x)) :
    (lift K R L hL).toRingHom = liftRingHom (R := R) (algebraMap K L) hL :=
  rfl

/-- Pointwise evaluation of `IsRealClosure.lift` via `IsRealClosure.liftRingHom`. -/
@[simp]
theorem lift_apply (hL : ∀ x : K, 0 ≤ x → IsSquare (algebraMap K L x)) (x : R) :
    lift K R L hL x = liftRingHom (R := R) (algebraMap K L) hL x :=
  rfl

/-- When `L` is an ordered real closed `K`-algebra (`[SMulPosMono K L]`), there is a unique
`K`-algebra homomorphism `R →ₐ[K] L`. -/
noncomputable instance instUniqueAlgHom [LinearOrder L] [IsStrictOrderedRing L]
    [SMulPosMono K L] : Unique (R →ₐ[K] L) where
  default := lift K R L fun _ hx ↦ IsSquare.of_nonneg (algebraMap_nonneg L hx)
  uniq _ := by
    have : IsRealClosed R := toIsRealClosed K
    exact Subsingleton.elim _ _

end AlgLift

section EquivAndRigidity

variable (K : Type u) (R₁ : Type v) (R₂ : Type w)
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field R₁] [Algebra K R₁] [IsRealClosure K R₁]
  [Field R₂] [Algebra K R₂] [IsRealClosure K R₂]

/-- **Artin–Schreier uniqueness up to unique `K`-isomorphism**: any two real closures `R₁` and `R₂`
of an ordered field `K` are canonically isomorphic as `K`-algebras. -/
noncomputable def equiv : R₁ ≃ₐ[K] R₂ :=
  have : IsRealClosed R₁ := toIsRealClosed K
  have : IsRealClosed R₂ := toIsRealClosed K
  let _ := IsRealClosed.linearOrder R₁
  have := IsRealClosed.isStrictOrderedRing R₁
  let _ := IsRealClosed.linearOrder R₂
  have := IsRealClosed.isStrictOrderedRing R₂
  AlgEquiv.ofAlgHom
    (lift K R₁ R₂ fun _ hx ↦ isSquare_algebraMap_of_nonneg hx)
    (lift K R₂ R₁ fun _ hx ↦ isSquare_algebraMap_of_nonneg hx)
    (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-- Pointwise evaluation of `IsRealClosure.equiv` via `IsRealClosure.lift`. -/
@[simp]
theorem equiv_apply (x : R₁) :
    equiv K R₁ R₂ x =
      (have : IsRealClosed R₂ := toIsRealClosed K
       lift K R₁ R₂ (fun _ hx ↦ isSquare_algebraMap_of_nonneg hx) x) :=
  rfl

/-- The inverse of `IsRealClosure.equiv K R₁ R₂` is `IsRealClosure.equiv K R₂ R₁`. -/
@[simp]
theorem equiv_symm : (equiv K R₁ R₂).symm = equiv K R₂ R₁ := by
  have : IsRealClosed R₁ := toIsRealClosed K
  let := IsRealClosed.linearOrder R₁
  have := IsRealClosed.isStrictOrderedRing R₁
  ext x
  exact AlgHom.congr_fun
    (Subsingleton.elim ((equiv K R₁ R₂).symm.toAlgHom) ((equiv K R₂ R₁).toAlgHom)) x

/-- Pointwise evaluation of `(IsRealClosure.equiv K R₁ R₂).symm`. -/
theorem equiv_symm_apply (y : R₂) :
    (equiv K R₁ R₂).symm y = equiv K R₂ R₁ y := by
  rw [equiv_symm]

/-- There is a unique `K`-algebra isomorphism between any two real closures `R₁` and `R₂` of `K`. -/
noncomputable instance instUniqueAlgEquiv : Unique (R₁ ≃ₐ[K] R₂) where
  default := equiv K R₁ R₂
  uniq e := by
    have : IsRealClosed R₁ := toIsRealClosed K
    have : IsRealClosed R₂ := toIsRealClosed K
    let := IsRealClosed.linearOrder R₂
    have := IsRealClosed.isStrictOrderedRing R₂
    ext x
    exact AlgHom.congr_fun (Subsingleton.elim e.toAlgHom (equiv K R₁ R₂).toAlgHom) x

/-- The canonical `K`-equivalence of a real closure with itself is `AlgEquiv.refl`. -/
@[simp]
theorem equiv_refl : equiv K R₁ R₁ = AlgEquiv.refl :=
  Subsingleton.elim _ _

/-- Transitivity of `IsRealClosure.equiv` across three real closures of `K`. -/
@[simp]
theorem equiv_trans (R₃ : Type*) [Field R₃] [Algebra K R₃] [IsRealClosure K R₃] :
    (equiv K R₁ R₂).trans (equiv K R₂ R₃) = equiv K R₁ R₃ :=
  Subsingleton.elim _ _

/-- **Ordered ring isomorphism of real closures**: when `R₁` and `R₂` also carry compatible linear
orders, the unique `K`-algebra isomorphism `IsRealClosure.equiv K R₁ R₂` upgrades canonically to an
ordered ring isomorphism `R₁ ≃+*o R₂`. -/
noncomputable def orderRingIso [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [LinearOrder R₂] [IsStrictOrderedRing R₂] : R₁ ≃+*o R₂ := by
  have : IsRealClosed R₁ := toIsRealClosed K
  exact (equiv K R₁ R₂).toRingEquiv.toOrderRingIsoOfIsRealClosed

/-- Underlying `RingEquiv` of `IsRealClosure.orderRingIso`. -/
theorem orderRingIso_def [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [LinearOrder R₂] [IsStrictOrderedRing R₂] :
    (orderRingIso K R₁ R₂).toRingEquiv = (equiv K R₁ R₂).toRingEquiv :=
  rfl

/-- Pointwise evaluation of `IsRealClosure.orderRingIso` agrees with `IsRealClosure.equiv`. -/
@[simp]
theorem orderRingIso_apply [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [LinearOrder R₂] [IsStrictOrderedRing R₂] (x : R₁) :
    orderRingIso K R₁ R₂ x = equiv K R₁ R₂ x :=
  rfl

/-- The inverse of `IsRealClosure.orderRingIso K R₁ R₂` is `IsRealClosure.orderRingIso K R₂ R₁`. -/
@[simp]
theorem orderRingIso_symm [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [LinearOrder R₂] [IsStrictOrderedRing R₂] :
    (orderRingIso K R₁ R₂).symm = orderRingIso K R₂ R₁ := by
  ext y
  simp [orderRingIso]

/-- `IsRealClosure.orderRingIso K R₁ R₂` commutes with `algebraMap` from `K`. -/
theorem orderRingIso_algebraMap [LinearOrder R₁] [IsStrictOrderedRing R₁]
    [LinearOrder R₂] [IsStrictOrderedRing R₂] (c : K) :
    orderRingIso K R₁ R₂ (algebraMap K R₁ c) = algebraMap K R₂ c :=
  (equiv K R₁ R₂).commutes c

end EquivAndRigidity

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Positive witness: the field of real algebraic numbers `algebraicClosure ℚ ℝ` is a real closure
of `ℚ`, canonically `ℚ`-isomorphic to `RealClosure ℚ`. -/
theorem rat_algebraicClosure_real_isRealClosure :
    IsRealClosure ℚ (algebraicClosure ℚ ℝ) ∧
      Nonempty (RealClosure ℚ ≃ₐ[ℚ] algebraicClosure ℚ ℝ) :=
  ⟨inferInstance, ⟨equiv ℚ (RealClosure ℚ) (algebraicClosure ℚ ℝ)⟩⟩

/-- Rigidity witness: both the `ℚ`-algebra automorphism group and the plain ring automorphism group
of `RealClosure ℚ` have cardinality `1`. -/
theorem card_algEquiv_realClosure_rat :
    Nat.card (RealClosure ℚ ≃ₐ[ℚ] RealClosure ℚ) = 1 ∧
      Nat.card (RealClosure ℚ ≃+* RealClosure ℚ) = 1 :=
  ⟨Nat.card_unique, Nat.card_unique⟩

/-- Rigidity witness on real algebraic numbers: the ring automorphism group of
`algebraicClosure ℚ ℝ` has cardinality `1`. -/
theorem card_ringEquiv_algebraicClosure_rat_real :
    Nat.card (algebraicClosure ℚ ℝ ≃+* algebraicClosure ℚ ℝ) = 1 :=
  Nat.card_unique

/-- Separating witness: `ℚ` is an ordered field algebraic over itself, yet `¬ IsRealClosure ℚ ℚ`
because `ℚ` is not real closed. -/
theorem not_isRealClosure_rat_self : ¬ IsRealClosure ℚ ℚ :=
  fun h ↦ IsRealClosed.rat_isSemireal_and_not_isRealClosed.2 h.isRealClosed

/-- Separating witness: `ℝ` is real closed and strictly extends the order of `ℚ`, yet
`¬ IsRealClosure ℚ ℝ` because `ℝ` is uncountable and hence not algebraic over `ℚ`. -/
theorem not_isRealClosure_rat_real :
    IsRealClosed ℝ ∧ StrictMono (algebraMap ℚ ℝ) ∧ ¬ IsRealClosure ℚ ℝ := by
  refine ⟨inferInstance, Rat.cast_strictMono, fun h ↦ ?_⟩
  have halg : Algebra.IsAlgebraic ℚ ℝ := h.isAlgebraic
  have hle : #ℝ ≤ max #ℚ ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
  have hr : #ℝ ≤ ℵ₀ := hle.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  exact not_le_of_gt (Cardinal.aleph0_lt_mk_iff.mpr inferInstance) hr

end Witnesses

end IsRealClosure

end
