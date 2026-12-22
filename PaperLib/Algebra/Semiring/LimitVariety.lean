/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Semiring.AddIdempotent
import PaperLib.Algebra.Semiring.AddIdempotentWord
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.Algebra.Semiring.Flat
public import PaperLib.Algebra.Semiring.TwoElementIdempotent
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis

/-!
# Limit Varieties, Zero Adjunctions, and Linear-Word Semirings

Universal-algebraic predicates for hereditarily finitely based classes, limit varieties, and Cross
varieties in an arbitrary first-order language `L`, together with the semiring constructions and
canonical identities associated with minimal nonfinitely based varieties of constant-free
additively idempotent semirings (`AddIdempSemiring`):

- hereditarily finitely based classes (`FirstOrder.Language.IsHereditarilyFinitelyBasedClass`),
  limit varieties (`FirstOrder.Language.IsLimitVariety`), Cross varieties
  (`FirstOrder.Language.IsCrossVariety`), and the finite-subvariety theorem
  `FirstOrder.Language.isFinitelyBasedClass_of_finite_subvarieties`;
- the zero adjunction `AddIdempSemiring.ZeroAdjunction` (`S⁰`) adjoining a joint additive identity
  and multiplicative zero to any `AddIdempSemiring`, with `ofEmbedding`, `toD2Hom`, and `mapHom`;
- the six-element commutative additively idempotent semiring `AddIdempSemiring.SR6`;
- the flat semirings `FlatLinear3` (`S(abc)`), `FlatLinear2` (`S(ab)`), and `FlatSquare2`
  (`S(a²)`), together with the ideal quotient `R3Semiring` of `FlatLinear3 × D2` by `{0} × D2`;
- canonical finitary identities (`commFinEq`, `rectAbsorbFinEq`, `leftSquareCollapseFinEq`,
  `tauFinEq`, `cyclicAbsorbFinEq`) and proved satisfaction/refutation results.

All declarations in this module are proved under standard Lean axioms.

## Main definitions

- `FirstOrder.Language.IsHereditarilyFinitelyBasedClass`, `FirstOrder.Language.IsLimitVariety`,
  `FirstOrder.Language.IsCrossVariety`: hereditarily finitely based classes, limit varieties, and
  Cross varieties in an arbitrary first-order signature.
- `AddIdempSemiring.ZeroAdjunction`, `AddIdempSemiring.ZeroAdjunction.equivOption`,
  `AddIdempSemiring.ZeroAdjunction.ofEmbedding`, `AddIdempSemiring.ZeroAdjunction.toD2Hom`,
  `AddIdempSemiring.ZeroAdjunction.mapHom`: zero adjunction `S⁰` and its canonical maps.
- `AddIdempSemiring.SR6`: six-element commutative additively idempotent semiring with absorbing top
  element `e1`.
- `AddIdempSemiring.linearWord3`, `AddIdempSemiring.linearWord2`, `AddIdempSemiring.squareWord2`,
  `AddIdempSemiring.FlatLinear3`, `AddIdempSemiring.FlatLinear2`, `AddIdempSemiring.FlatSquare2`,
  `AddIdempSemiring.r3IdealSet`, `AddIdempSemiring.R3Semiring`: linear-word and square-word flat
  semirings and the thirteen-element ideal quotient `R₃`.
- `AddIdempSemiring.commFinEq`, `AddIdempSemiring.rectAbsorbFinEq`,
  `AddIdempSemiring.leftSquareCollapseFinEq`, `AddIdempSemiring.tauFinEq`,
  `AddIdempSemiring.cyclicAbsorbFinEq`: canonical finitary identities for ai-semiring varieties.

## Main results

- `FirstOrder.Language.IsHereditarilyFinitelyBasedClass.mono`,
  `FirstOrder.Language.not_ssubset_of_isLimitVariety`,
  `FirstOrder.Language.incomparable_of_isLimitVariety_ne`,
  `FirstOrder.Language.not_isLimitVariety_of_subset_isHereditarilyFinitelyBasedClass`,
  `FirstOrder.Language.isFinitelyBasedClass_of_finite_subvarieties`,
  `FirstOrder.Language.IsCrossVariety.isHereditarilyFinitelyBasedClass`: order-theoretic properties
  and the finite-subvariety criterion for hereditary finite basability.
- `AddIdempSemiring.ZeroAdjunction.toD2Hom_surjective`,
  `AddIdempSemiring.ZeroAdjunction.mapHom_surjective`,
  `AddIdempSemiring.ZeroAdjunction.mapHom_injective`: surjectivity and functoriality of `S⁰` maps.
- `AddIdempSemiring.SR6.mul_comm`, `AddIdempSemiring.SR6.isAbsorbingTop_e1`,
  `AddIdempSemiring.isIdealFilter_r3IdealSet`,
  `AddIdempSemiring.r3Semiring_mem_variety_zeroAdjunction_flatLinear3`,
  `AddIdempSemiring.flatLinear3_mem_variety_r3Semiring`: variety containments among `S(abc)`,
  `R₃`, and `S(abc)⁰`.
- `AddIdempSemiring.satisfies_cyclicAbsorbFinEq_iff`, `AddIdempSemiring.sr6_satisfies_commFinEq`,
  `AddIdempSemiring.flatLinear3_not_satisfies_commFinEq`,
  `AddIdempSemiring.flatLinear3_not_satisfies_leftSquareCollapseFinEq`,
  `AddIdempSemiring.flatLinear3_satisfies_tauFinEq`,
  `AddIdempSemiring.r3Semiring_satisfies_tauFinEq`,
  `AddIdempSemiring.variety_r3Semiring_ssubset_variety_zeroAdjunction_flatLinear3`: equation
  satisfaction and strict variety separation `V(R₃) ⊂ V(S(abc)⁰)`.

## References

* S. N. Burris and H. P. Sankappanavar, *A Course in Universal Algebra* (1981), Springer-Verlag,
  doi:10.1007/978-1-4613-8130-3.
* R. N. McKenzie, G. F. McNulty, and W. F. Taylor, *Algebras, Lattices, Varieties* (2018),
  American Mathematical Society, doi:10.1090/chel/383.h.
* J. S. Golan, *Semirings and their Applications* (1999), Kluwer Academic Publishers, Ch. 1–2,
  doi:10.1007/978-94-015-9333-5, ISBN 978-0-7923-5786-5.
* Ruijing Wang, Mengya Yue, *Subvariety intervals and limit varieties of zero extensions of
  mirror-word semirings*, arXiv:2610.23478 (2026) (source licensed under CC BY 4.0).

## Tags

limit variety, Cross variety, hereditarily finitely based, additively idempotent semiring,
zero adjunction, flat semiring
-/

public section

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Hereditarily Finitely Based Classes, Limit Varieties, and Cross Varieties -/

namespace FirstOrder.Language

section LimitVarieties

variable {L : Language.{u, v}}

/-- A class `K` of bundled `L`-structures is *hereditarily finitely based* if every equational
variety contained in `K` is finitely based. -/
def IsHereditarilyFinitelyBasedClass (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ X : Set (Bundled.{w} L.Structure), IsEquationalVariety X → X ⊆ K → IsFinitelyBasedClass X

/-- Definitional equality for `IsHereditarilyFinitelyBasedClass`. -/
theorem isHereditarilyFinitelyBasedClass_def (K : Set (Bundled.{w} L.Structure)) :
    IsHereditarilyFinitelyBasedClass K =
      ∀ X : Set (Bundled.{w} L.Structure),
        IsEquationalVariety X → X ⊆ K → IsFinitelyBasedClass X := by rfl

/-- Characterization of `IsHereditarilyFinitelyBasedClass`. -/
@[simp, grind =] theorem isHereditarilyFinitelyBasedClass_iff
    {K : Set (Bundled.{w} L.Structure)} :
    IsHereditarilyFinitelyBasedClass K ↔
      ∀ X : Set (Bundled.{w} L.Structure),
        IsEquationalVariety X → X ⊆ K → IsFinitelyBasedClass X := by rfl

/-- Any subclass of a hereditarily finitely based class is hereditarily finitely based. -/
theorem IsHereditarilyFinitelyBasedClass.mono {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (h : K₁ ⊆ K₂) (hK₂ : IsHereditarilyFinitelyBasedClass K₂) :
    IsHereditarilyFinitelyBasedClass K₁ :=
  fun X hX hXK₁ ↦ hK₂ X hX (hXK₁.trans h)

/-- Every equational variety that is hereditarily finitely based is itself finitely based. -/
theorem IsHereditarilyFinitelyBasedClass.isFinitelyBasedClass
    {K : Set (Bundled.{w} L.Structure)} (hK : IsHereditarilyFinitelyBasedClass K)
    (hvar : IsEquationalVariety K) : IsFinitelyBasedClass K :=
  hK K hvar Set.Subset.rfl

/-- A *limit variety* is a minimal nonfinitely based equational variety: `K` is a nonfinitely
based equational variety whose proper equational subvarieties are all finitely based. -/
def IsLimitVariety (K : Set (Bundled.{w} L.Structure)) : Prop :=
  IsEquationalVariety K ∧ ¬ IsFinitelyBasedClass K ∧
    ∀ X : Set (Bundled.{w} L.Structure), IsEquationalVariety X → X ⊂ K → IsFinitelyBasedClass X

/-- Definitional equality for `IsLimitVariety`. -/
theorem isLimitVariety_def (K : Set (Bundled.{w} L.Structure)) :
    IsLimitVariety K =
      (IsEquationalVariety K ∧ ¬ IsFinitelyBasedClass K ∧
        ∀ X : Set (Bundled.{w} L.Structure),
          IsEquationalVariety X → X ⊂ K → IsFinitelyBasedClass X) := by rfl

/-- Characterization of `IsLimitVariety`. -/
@[simp, grind =] theorem isLimitVariety_iff {K : Set (Bundled.{w} L.Structure)} :
    IsLimitVariety K ↔
      IsEquationalVariety K ∧ ¬ IsFinitelyBasedClass K ∧
        ∀ X : Set (Bundled.{w} L.Structure),
          IsEquationalVariety X → X ⊂ K → IsFinitelyBasedClass X := by rfl

/-- Every limit variety is an equational variety. -/
theorem IsLimitVariety.isEquationalVariety {K : Set (Bundled.{w} L.Structure)}
    (hK : IsLimitVariety K) : IsEquationalVariety K := hK.1

/-- No limit variety is finitely based. -/
theorem IsLimitVariety.not_isFinitelyBasedClass {K : Set (Bundled.{w} L.Structure)}
    (hK : IsLimitVariety K) : ¬ IsFinitelyBasedClass K := hK.2.1

/-- Every proper equational subvariety of a limit variety is finitely based. -/
theorem IsLimitVariety.isFinitelyBasedClass_of_ssubset {K X : Set (Bundled.{w} L.Structure)}
    (hK : IsLimitVariety K) (hX : IsEquationalVariety X) (hXK : X ⊂ K) :
    IsFinitelyBasedClass X := hK.2.2 X hX hXK

/-- A nonfinitely based equational variety cannot be strictly contained in a limit variety. -/
theorem not_ssubset_of_isLimitVariety {X K : Set (Bundled.{w} L.Structure)}
    (hK : IsLimitVariety K) (hXvar : IsEquationalVariety X) (hXnfb : ¬ IsFinitelyBasedClass X) :
    ¬ (X ⊂ K) :=
  fun hss ↦ hXnfb (hK.2.2 X hXvar hss)

/-- Two distinct limit varieties are incomparable under class inclusion. -/
theorem incomparable_of_isLimitVariety_ne {X Y : Set (Bundled.{w} L.Structure)}
    (hX : IsLimitVariety X) (hY : IsLimitVariety Y) (hne : X ≠ Y) :
    ¬ (X ⊆ Y) ∧ ¬ (Y ⊆ X) :=
  ⟨fun hXY ↦ not_ssubset_of_isLimitVariety hY hX.1 hX.2.1 (lt_of_le_of_ne hXY hne),
   fun hYX ↦ not_ssubset_of_isLimitVariety hX hY.1 hY.2.1 (lt_of_le_of_ne hYX hne.symm)⟩

/-- No subclass of a hereditarily finitely based class is a limit variety. -/
theorem not_isLimitVariety_of_subset_isHereditarilyFinitelyBasedClass
    {K X : Set (Bundled.{w} L.Structure)} (hK : IsHereditarilyFinitelyBasedClass K)
    (hXK : X ⊆ K) : ¬ IsLimitVariety X :=
  fun hX ↦ hX.2.1 (hK X hX.1 hXK)

/-- A *Cross variety* is a finitely based variety generated by a single finite structure and
possessing only finitely many equational subvarieties. -/
def IsCrossVariety (K : Set (Bundled.{w} L.Structure)) : Prop :=
  IsFinitelyBasedClass K ∧
    (∃ S : Bundled.{w} L.Structure, Finite S ∧ K = classHSP.{u, v, w} {S}) ∧
    {X : Set (Bundled.{w} L.Structure) | IsEquationalVariety X ∧ X ⊆ K}.Finite

/-- Definitional equality for `IsCrossVariety`. -/
theorem isCrossVariety_def (K : Set (Bundled.{w} L.Structure)) :
    IsCrossVariety K =
      (IsFinitelyBasedClass K ∧
        (∃ S : Bundled.{w} L.Structure, Finite S ∧ K = classHSP.{u, v, w} {S}) ∧
        {X : Set (Bundled.{w} L.Structure) | IsEquationalVariety X ∧ X ⊆ K}.Finite) := by rfl

/-- Characterization of `IsCrossVariety`. -/
@[simp, grind =] theorem isCrossVariety_iff {K : Set (Bundled.{w} L.Structure)} :
    IsCrossVariety K ↔
      IsFinitelyBasedClass K ∧
        (∃ S : Bundled.{w} L.Structure, Finite S ∧ K = classHSP.{u, v, w} {S}) ∧
        {X : Set (Bundled.{w} L.Structure) | IsEquationalVariety X ∧ X ⊆ K}.Finite := by rfl

/-- Any finitely based class containing only finitely many equational subvarieties is
hereditarily finitely based. -/
theorem isFinitelyBasedClass_of_finite_subvarieties {K : Set (Bundled.{w} L.Structure)}
    (hfb : IsFinitelyBasedClass K)
    (hfin : {X : Set (Bundled.{w} L.Structure) | IsEquationalVariety X ∧ X ⊆ K}.Finite) :
    IsHereditarilyFinitelyBasedClass K := by
  classical
  rcases isFinitelyBasedClass_iff.mp hfb with ⟨E₀, hE₀, hK⟩
  intro Y hYvar hYK
  have hYeq : Y = modelsFinEquations (finEquationalTheory Y) :=
    isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp hYvar
  let S : Set (Set (Bundled.{w} L.Structure)) :=
    {Z | IsEquationalVariety Z ∧ Z ⊆ K ∧ ¬ Z ⊆ Y}
  have hS_fin : S.Finite := hfin.subset fun Z hZ ↦ ⟨hZ.1, hZ.2.1⟩
  have hex : ∀ z : S, ∃ e ∈ finEquationalTheory Y, e ∉ finEquationalTheory z.val := by
    intro ⟨Z, _, _, hnZY⟩
    by_contra! hall
    exact hnZY (hYeq ▸ (subset_modelsFinEquations_finEquationalTheory Z).trans
      (modelsFinEquations_anti hall))
  choose f hfY hfz using hex
  have _ : Finite S := Set.finite_coe_iff.mpr hS_fin
  refine isFinitelyBasedClass_of_finite_basis (hE₀.union (Set.finite_range f)) ?_
  ext A
  simp only [modelsFinEquations_union, Set.mem_inter_iff, ← hK, mem_modelsFinEquations_iff]
  refine ⟨fun hAY ↦ ⟨hYK hAY, ?_⟩, fun ⟨hAK, hAf⟩ ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact mem_finEquationalTheory_iff.mp (hfY z) A hAY
  · let Z : Set (Bundled.{w} L.Structure) := modelsFinEquations (finEquationalTheory {A})
    have hZK : Z ⊆ K := by
      rw [hK]
      exact modelsFinEquations_anti
        (subset_modelsFinEquations_iff_subset_finEquationalTheory.mp
          (hK ▸ Set.singleton_subset_iff.mpr hAK))
    have hAZ : A ∈ Z := subset_modelsFinEquations_finEquationalTheory {A} (Set.mem_singleton A)
    by_cases hZY : Z ⊆ Y
    · exact hZY hAZ
    · let z : S := ⟨Z, isEquationalVariety_modelsFinEquations _, hZK, hZY⟩
      have hmemA : f z ∈ finEquationalTheory {A} :=
        mem_finEquationalTheory_iff.mpr fun _ hB ↦ hB ▸ hAf (f z) ⟨z, rfl⟩
      exact (hfz z (subset_finEquationalTheory_modelsFinEquations _ hmemA)).elim

/-- Every Cross variety is hereditarily finitely based. -/
theorem IsCrossVariety.isHereditarilyFinitelyBasedClass {K : Set (Bundled.{w} L.Structure)}
    (hK : IsCrossVariety K) : IsHereditarilyFinitelyBasedClass K :=
  isFinitelyBasedClass_of_finite_subvarieties hK.1 hK.2.2

end LimitVarieties

end FirstOrder.Language

/-! ### Zero Adjunction `S⁰` of an Additively Idempotent Semiring -/

namespace AddIdempSemiring

/-- Zero adjunction `S⁰` adjoining a joint additive identity and multiplicative absorbing zero
`zero` to a constant-free additively idempotent semiring `S`. -/
inductive ZeroAdjunction (S : Type u) : Type u
  /-- The adjoined additive identity and multiplicative zero. -/
  | zero : ZeroAdjunction S
  /-- Canonical inclusion of an element of `S` into `S⁰`. -/
  | of (val : S) : ZeroAdjunction S
  deriving DecidableEq

namespace ZeroAdjunction

section Operations

variable {S : Type u}

/-- Addition on `ZeroAdjunction S` with `zero` as additive identity. -/
instance instAdd [Add S] : Add (ZeroAdjunction S) :=
  ⟨fun | zero, y => y | x, zero => x | of a, of b => of (a + b)⟩

/-- Multiplication on `ZeroAdjunction S` with `zero` as multiplicative zero. -/
instance instMul [Mul S] : Mul (ZeroAdjunction S) :=
  ⟨fun | zero, _ => zero | _, zero => zero | of a, of b => of (a * b)⟩

/-- `zero` is a left additive identity on `ZeroAdjunction S`. -/
@[simp, grind =] theorem zero_add [Add S] (x : ZeroAdjunction S) : zero + x = x := by
  cases x <;> rfl

/-- `zero` is a right additive identity on `ZeroAdjunction S`. -/
@[simp, grind =] theorem add_zero [Add S] (x : ZeroAdjunction S) : x + zero = x := by
  cases x <;> rfl

/-- Addition on embedded elements `of a` and `of b` agrees with addition in `S`. -/
@[simp, grind =] theorem of_add_of [Add S] (a b : S) :
    (of a : ZeroAdjunction S) + of b = of (a + b) := rfl

/-- `zero` is a left multiplicative zero on `ZeroAdjunction S`. -/
@[simp, grind =] theorem zero_mul [Mul S] (x : ZeroAdjunction S) : zero * x = zero := by
  cases x <;> rfl

/-- `zero` is a right multiplicative zero on `ZeroAdjunction S`. -/
@[simp, grind =] theorem mul_zero [Mul S] (x : ZeroAdjunction S) : x * zero = zero := by
  cases x <;> rfl

/-- Multiplication on embedded elements `of a` and `of b` agrees with multiplication in `S`. -/
@[simp, grind =] theorem of_mul_of [Mul S] (a b : S) :
    (of a : ZeroAdjunction S) * of b = of (a * b) := rfl

/-- `ZeroAdjunction.of` is injective. -/
@[grind =] theorem of_inj {a b : S} : (of a : ZeroAdjunction S) = of b ↔ a = b :=
  ⟨fun h ↦ by cases h; rfl, congrArg of⟩

/-- Embedded elements `of a` are distinct from `zero`. -/
@[simp] theorem of_ne_zero (a : S) : (of a : ZeroAdjunction S) ≠ zero := fun h ↦ by cases h

/-- `zero` is distinct from embedded elements `of a`. -/
@[simp] theorem zero_ne_of (a : S) : (zero : ZeroAdjunction S) ≠ of a := fun h ↦ by cases h

/-- `ZeroAdjunction S` is an additively idempotent semiring whenever `S` is. -/
instance instAddIdempSemiring [AddIdempSemiring S] : AddIdempSemiring (ZeroAdjunction S) where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [add_assoc]
  add_comm a b := by cases a <;> cases b <;> simp [add_comm]
  add_self a := by cases a <;> simp
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [mul_assoc]
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> simp [left_distrib]
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> simp [right_distrib]

/-- `ZeroAdjunction S` is nonempty, witnessed by `zero`. -/
instance instNonempty : Nonempty (ZeroAdjunction S) := ⟨zero⟩

/-- `ZeroAdjunction S` is nontrivial whenever `S` is nonempty. -/
instance instNontrivial [Nonempty S] : Nontrivial (ZeroAdjunction S) :=
  let ⟨a⟩ := ‹Nonempty S›; ⟨of a, zero, of_ne_zero a⟩

/-- Canonical bijection between `ZeroAdjunction S` and `Option S`. -/
def equivOption (S : Type u) : ZeroAdjunction S ≃ Option S where
  toFun | zero => none | of a => some a
  invFun | none => zero | some a => of a
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl

/-- Definitional equality for `ZeroAdjunction.equivOption`. -/
theorem equivOption_def (S : Type u) :
    (equivOption S).toFun = fun | zero => none | of a => some a := by rfl

/-- `equivOption S` maps `zero` to `none`. -/
@[simp, grind =] theorem equivOption_zero : equivOption S zero = none := by rfl

/-- `equivOption S` maps `of a` to `some a`. -/
@[simp, grind =] theorem equivOption_of (a : S) : equivOption S (of a) = some a := by rfl

/-- `(equivOption S).symm` maps `none` to `zero`. -/
@[simp, grind =] theorem equivOption_symm_none : (equivOption S).symm none = zero := by rfl

/-- `(equivOption S).symm` maps `some a` to `of a`. -/
@[simp, grind =] theorem equivOption_symm_some (a : S) :
    (equivOption S).symm (some a) = of a := by rfl

/-- `Fintype` instance on `ZeroAdjunction S` when `S` is a `Fintype`. -/
instance instFintype [Fintype S] : Fintype (ZeroAdjunction S) :=
  Fintype.ofEquiv (Option S) (equivOption S).symm

/-- `Finite` instance on `ZeroAdjunction S` when `S` is `Finite`. -/
instance instFinite [Finite S] : Finite (ZeroAdjunction S) :=
  Finite.of_equiv (Option S) (equivOption S).symm

/-- Cardinality of `ZeroAdjunction S` is `Fintype.card S + 1`. -/
@[simp] theorem card_eq [Fintype S] : Fintype.card (ZeroAdjunction S) = Fintype.card S + 1 := by
  simp [Fintype.card_congr (equivOption S)]

end Operations

section Homomorphisms

/-- Canonical `addIdempSemiring`-embedding `S ↪ S⁰` via `ZeroAdjunction.of`. -/
def ofEmbedding (S : Type u) [AddIdempSemiring S] :
    S ↪[addIdempSemiring] ZeroAdjunction S where
  toFun := of
  inj' _ _ h := of_inj.mp h
  map_fun' f x := by
    cases f <;> simp [CompatibleAddIdempSemiring.funMap_add,
      CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply]
  map_rel' r _ := r.elim

/-- Definitional equality for `ZeroAdjunction.ofEmbedding`. -/
theorem ofEmbedding_def (S : Type u) [AddIdempSemiring S] :
    (ofEmbedding S : S → ZeroAdjunction S) = of := by rfl

/-- Evaluation of `ZeroAdjunction.ofEmbedding S` at `a`. -/
@[simp, grind =] theorem ofEmbedding_apply {S : Type u} [AddIdempSemiring S] (a : S) :
    ofEmbedding S a = of a := by rfl

/-- Quotient `addIdempSemiring`-homomorphism `ZeroAdjunction S → D2` sending `zero` to `D2.zero`
and every `of a` to `D2.one`. -/
def toD2Hom (S : Type u) [AddIdempSemiring S] :
    ZeroAdjunction S →[addIdempSemiring] D2 where
  toFun | zero => D2.zero | of _ => D2.one
  map_fun' f x := by
    cases f <;> simp only [CompatibleAddIdempSemiring.funMap_add,
      CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      cases x 0 <;> cases x 1 <;> rfl
  map_rel' r _ := r.elim

/-- Definitional equality for `ZeroAdjunction.toD2Hom`. -/
theorem toD2Hom_def (S : Type u) [AddIdempSemiring S] :
    (toD2Hom S).toFun = fun | zero => D2.zero | of _ => D2.one := by rfl

/-- `ZeroAdjunction.toD2Hom S` maps `zero` to `D2.zero`. -/
@[simp, grind =] theorem toD2Hom_zero (S : Type u) [AddIdempSemiring S] :
    toD2Hom S zero = D2.zero := by rfl

/-- `ZeroAdjunction.toD2Hom S` maps `of a` to `D2.one`. -/
@[simp, grind =] theorem toD2Hom_of {S : Type u} [AddIdempSemiring S] (a : S) :
    toD2Hom S (of a) = D2.one := by rfl

/-- `ZeroAdjunction.toD2Hom S` is surjective whenever `S` is nonempty. -/
theorem toD2Hom_surjective (S : Type u) [AddIdempSemiring S] [Nonempty S] :
    Function.Surjective (toD2Hom S) := fun y ↦ by
  cases y
  · exact ⟨zero, rfl⟩
  · obtain ⟨a⟩ := ‹Nonempty S›; exact ⟨of a, rfl⟩

/-- Functorial lift of an `addIdempSemiring`-homomorphism `S → T` to `ZeroAdjunction S →
ZeroAdjunction T` fixing `zero`. -/
def mapHom {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S →[addIdempSemiring] T) :
    ZeroAdjunction S →[addIdempSemiring] ZeroAdjunction T :=
  mkHom (fun | zero => zero | of a => of (f a))
    (fun x y ↦ by
      cases x with
      | zero => simp
      | of a =>
        cases y with
        | zero => simp
        | of b =>
          have h := f.map_fun addIdempAddFunc ![a, b]
          simp only [CompatibleAddIdempSemiring.funMap_add, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h
          simp [h])
    (fun x y ↦ by
      cases x with
      | zero => simp
      | of a =>
        cases y with
        | zero => simp
        | of b =>
          have h := f.map_fun addIdempMulFunc ![a, b]
          simp only [CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h
          simp [h])

/-- Definitional equality for `ZeroAdjunction.mapHom`. -/
theorem mapHom_def {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S →[addIdempSemiring] T) :
    (mapHom f).toFun = fun | zero => zero | of a => of (f a) := by rfl

/-- `ZeroAdjunction.mapHom f` maps `zero` to `zero`. -/
@[simp, grind =] theorem mapHom_zero {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S →[addIdempSemiring] T) : mapHom f zero = zero := by rfl

/-- `ZeroAdjunction.mapHom f` maps `of a` to `of (f a)`. -/
@[simp, grind =] theorem mapHom_of {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S →[addIdempSemiring] T) (a : S) : mapHom f (of a) = of (f a) := by rfl

/-- `ZeroAdjunction.mapHom` preserves surjectivity. -/
theorem mapHom_surjective {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    {f : S →[addIdempSemiring] T} (hf : Function.Surjective f) :
    Function.Surjective (mapHom f) := fun y ↦ by
  cases y with
  | zero => exact ⟨zero, rfl⟩
  | of b => obtain ⟨a, rfl⟩ := hf b; exact ⟨of a, rfl⟩

/-- `ZeroAdjunction.mapHom` preserves injectivity. -/
theorem mapHom_injective {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    {f : S →[addIdempSemiring] T} (hf : Function.Injective f) :
    Function.Injective (mapHom f) := fun x y hxy ↦ by
  cases x <;> cases y <;> simp only [mapHom_zero, mapHom_of, of_inj] at hxy
  · rfl
  · exact (zero_ne_of _ hxy).elim
  · exact (of_ne_zero _ hxy).elim
  · exact congrArg of (hf hxy)

end Homomorphisms

end ZeroAdjunction

/-! ### The Six-Element Commutative AI-Semiring `SR6` -/

/-- Six-element commutative constant-free additively idempotent semiring `SR6` with absorbing top
element `e1`, chains `e5 < e2 < e1`, `e3 < e1`, `e6 < e4 < e1` in the natural additive order, and
nonzero products `{e2, e6}`, `{e5, e6}`, and `{e5, e4}` equal to `e3`. -/
inductive SR6 : Type
  /-- Absorbing top element `e₁`. -/ | e1
  /-- Upper element `e₂` above `e₅`. -/ | e2
  /-- Nonzero product target element `e₃`. -/ | e3
  /-- Upper element `e₄` above `e₆`. -/ | e4
  /-- Minimal element `e₅` below `e₂`. -/ | e5
  /-- Minimal element `e₆` below `e₄`. -/ | e6
  deriving DecidableEq

namespace SR6

/-- Addition table on `SR6`. -/
def addOp : SR6 → SR6 → SR6
  | e2, e2 => e2 | e2, e5 => e2 | e5, e2 => e2 | e5, e5 => e5
  | e3, e3 => e3
  | e4, e4 => e4 | e4, e6 => e4 | e6, e4 => e4 | e6, e6 => e6
  | _, _ => e1

/-- Definitional equality for `SR6.addOp`. -/
theorem addOp_def (a b : SR6) :
    addOp a b = match a, b with
      | e2, e2 => e2 | e2, e5 => e2 | e5, e2 => e2 | e5, e5 => e5
      | e3, e3 => e3
      | e4, e4 => e4 | e4, e6 => e4 | e6, e4 => e4 | e6, e6 => e6
      | _, _ => e1 := by rfl

/-- Multiplication table on `SR6`. -/
def mulOp : SR6 → SR6 → SR6
  | e2, e6 => e3 | e6, e2 => e3 | e5, e6 => e3 | e6, e5 => e3 | e5, e4 => e3 | e4, e5 => e3
  | _, _ => e1

/-- Definitional equality for `SR6.mulOp`. -/
theorem mulOp_def (a b : SR6) :
    mulOp a b = match a, b with
      | e2, e6 => e3 | e6, e2 => e3 | e5, e6 => e3 | e6, e5 => e3 | e5, e4 => e3 | e4, e5 => e3
      | _, _ => e1 := by rfl

/-- `Fintype` instance on `SR6`. -/
instance instFintype : Fintype SR6 :=
  ⟨{e1, e2, e3, e4, e5, e6}, fun x ↦ by cases x <;> simp⟩

/-- `Nonempty` instance on `SR6`. -/
instance instNonempty : Nonempty SR6 := ⟨e1⟩

/-- `Nontrivial` instance on `SR6`. -/
instance instNontrivial : Nontrivial SR6 := ⟨e1, e2, by decide⟩

/-- `AddIdempSemiring` instance on `SR6`. -/
instance instAddIdempSemiring : AddIdempSemiring SR6 where
  add := addOp
  mul := mulOp
  add_assoc := by decide
  add_comm := by decide
  add_self := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- Addition on `SR6` is defined by `SR6.addOp`. -/
@[simp] theorem add_eq_addOp (a b : SR6) : a + b = addOp a b := rfl

/-- Multiplication on `SR6` is defined by `SR6.mulOp`. -/
@[simp] theorem mul_eq_mulOp (a b : SR6) : a * b = mulOp a b := rfl

/-- Multiplication in `SR6` is commutative. -/
theorem mul_comm (a b : SR6) : a * b = b * a := by revert a b; decide

/-- `SR6.e1` absorbs both addition and multiplication on both sides. -/
theorem isAbsorbingTop_e1 : IsAbsorbingTop (e1 : SR6) :=
  ⟨by decide, by decide, by decide, by decide⟩

end SR6

/-- `SR6` has cardinality `6`. -/
@[simp] theorem card_SR6 : Fintype.card SR6 = 6 := rfl

/-! ### Linear-Word and Square-Word Flat Semirings and `R3Semiring` -/

private lemma finite_flatWordSemiring {α : Type u} {W : Set (FreeSemigroup α)} (hW : W.Finite) :
    Finite (FlatWordSemiring W) := by
  have hw_fin : ∀ w : FreeSemigroup α, {u : FreeSemigroup α | u.IsSubword w}.Finite := fun w ↦ by
    have hsub : {l : List α | l <:+: w.toList}.Finite :=
      w.toList.sublists.finite_toSet.subset fun l hl ↦ List.mem_sublists.mpr hl.sublist
    exact (hsub.preimage FreeSemigroup.toList_injective.injOn).subset fun u hu ↦
      (FreeSemigroup.isSubword_iff u w).mp hu
  have hsub_fin : (wordSubwords W).Finite :=
    (hW.biUnion fun w _ ↦ hw_fin w).subset fun u hu ↦
      let ⟨w, hwW, huw⟩ := mem_wordSubwords_iff.mp hu; Set.mem_biUnion hwW huw
  have _ : Finite (wordSubwords W) := Set.finite_coe_iff.mpr hsub_fin
  let e : FlatWordSemiring W ≃ Option (wordSubwords W) :=
    { toFun := fun | .zero => none | .word u hu => some ⟨u, hu⟩
      invFun := fun | none => .zero | some ⟨u, hu⟩ => .word u hu
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun y ↦ by rcases y with _ | ⟨_, _⟩ <;> rfl }
  exact Finite.of_equiv (Option (wordSubwords W)) e.symm

/-- Three-letter linear word `abc` in `FreeSemigroup (Fin 3)`. -/
def linearWord3 : FreeSemigroup (Fin 3) :=
  FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2

/-- Definitional equality for `linearWord3`. -/
theorem linearWord3_def :
    linearWord3 = FreeSemigroup.of 0 * FreeSemigroup.of 1 * FreeSemigroup.of 2 := by rfl

/-- Two-letter linear word `ab` in `FreeSemigroup (Fin 2)`. -/
def linearWord2 : FreeSemigroup (Fin 2) := FreeSemigroup.of 0 * FreeSemigroup.of 1

/-- Definitional equality for `linearWord2`. -/
theorem linearWord2_def : linearWord2 = FreeSemigroup.of 0 * FreeSemigroup.of 1 := by rfl

/-- Two-letter square word `a²` in `FreeSemigroup Unit`. -/
def squareWord2 : FreeSemigroup Unit := FreeSemigroup.of () * FreeSemigroup.of ()

/-- Definitional equality for `squareWord2`. -/
theorem squareWord2_def : squareWord2 = FreeSemigroup.of () * FreeSemigroup.of () := by rfl

/-- Seven-element flat semiring `S(abc)` associated to the linear word `linearWord3`. -/
abbrev FlatLinear3 : Type := FlatWordSemiring ({linearWord3} : Set (FreeSemigroup (Fin 3)))

/-- Four-element flat semiring `S(ab)` associated to the linear word `linearWord2`. -/
abbrev FlatLinear2 : Type := FlatWordSemiring ({linearWord2} : Set (FreeSemigroup (Fin 2)))

/-- Three-element flat semiring `S(a²)` associated to the square word `squareWord2`. -/
abbrev FlatSquare2 : Type := FlatWordSemiring ({squareWord2} : Set (FreeSemigroup Unit))

/-- `Nontrivial` instance on `FlatLinear3`. -/
instance instNontrivialFlatLinear3 : Nontrivial FlatLinear3 :=
  FlatWordSemiring.nontrivial_of_nonempty (Set.singleton_nonempty linearWord3)

/-- `IsFlatSemiring` instance on `FlatLinear3`. -/
instance instIsFlatSemiringFlatLinear3 : IsFlatSemiring FlatLinear3 :=
  FlatWordSemiring.isFlatSemiring (Set.singleton_nonempty linearWord3)

/-- `Finite` instance on `FlatLinear3`. -/
instance instFiniteFlatLinear3 : Finite FlatLinear3 :=
  finite_flatWordSemiring (Set.finite_singleton linearWord3)

/-- `Nontrivial` instance on `FlatLinear2`. -/
instance instNontrivialFlatLinear2 : Nontrivial FlatLinear2 :=
  FlatWordSemiring.nontrivial_of_nonempty (Set.singleton_nonempty linearWord2)

/-- `IsFlatSemiring` instance on `FlatLinear2`. -/
instance instIsFlatSemiringFlatLinear2 : IsFlatSemiring FlatLinear2 :=
  FlatWordSemiring.isFlatSemiring (Set.singleton_nonempty linearWord2)

/-- `Finite` instance on `FlatLinear2`. -/
instance instFiniteFlatLinear2 : Finite FlatLinear2 :=
  finite_flatWordSemiring (Set.finite_singleton linearWord2)

/-- `Nontrivial` instance on `FlatSquare2`. -/
instance instNontrivialFlatSquare2 : Nontrivial FlatSquare2 :=
  FlatWordSemiring.nontrivial_of_nonempty (Set.singleton_nonempty squareWord2)

/-- `IsFlatSemiring` instance on `FlatSquare2`. -/
instance instIsFlatSemiringFlatSquare2 : IsFlatSemiring FlatSquare2 :=
  FlatWordSemiring.isFlatSemiring (Set.singleton_nonempty squareWord2)

/-- `Finite` instance on `FlatSquare2`. -/
instance instFiniteFlatSquare2 : Finite FlatSquare2 :=
  finite_flatWordSemiring (Set.finite_singleton squareWord2)

/-- Ideal-filter `{0} × D2` of `FlatLinear3 × D2` consisting of pairs with zero first
coordinate. -/
def r3IdealSet : Set (FlatLinear3 × D2) := {p | p.1 = 0}

/-- Definitional equality for `r3IdealSet`. -/
theorem r3IdealSet_def : r3IdealSet = {p : FlatLinear3 × D2 | p.1 = 0} := by rfl

/-- Membership characterization for `r3IdealSet`. -/
@[simp, grind =] theorem mem_r3IdealSet_iff {p : FlatLinear3 × D2} :
    p ∈ r3IdealSet ↔ p.1 = 0 := by rfl

/-- `r3IdealSet` is an ideal-filter of `FlatLinear3 × D2`. -/
theorem isIdealFilter_r3IdealSet : IsIdealFilter r3IdealSet where
  nonempty := ⟨(0, D2.zero), rfl⟩
  mul_mem_left a b hb := by
    rw [mem_r3IdealSet_iff] at hb ⊢; change a.1 * b.1 = 0; rw [hb, mul_zero]
  mul_mem_right a ha b := by
    rw [mem_r3IdealSet_iff] at ha ⊢; change a.1 * b.1 = 0; rw [ha, zero_mul]
  add_mem_right a ha b := by
    rw [mem_r3IdealSet_iff] at ha ⊢; change a.1 + b.1 = 0
    have h0 : (0 : FlatLinear3) = flatZero FlatLinear3 :=
      (FlatWordSemiring.flatZero_eq (Set.singleton_nonempty linearWord3)).symm
    rw [ha, h0, flatZero_add]

/-- Thirteen-element ideal quotient semiring `R₃ = (S(abc) × D₂) / ({0} × D₂)`. -/
abbrev R3Semiring : Type := IdealQuotient isIdealFilter_r3IdealSet

/-- Canonical `AddIdempSemiring` instance on `R3Semiring`. -/
noncomputable instance instAddIdempSemiringR3Semiring : AddIdempSemiring R3Semiring :=
  instAddIdempSemiringIdealQuotient isIdealFilter_r3IdealSet

/-- Compatibility between `(+, *)` and the quotient `addIdempSemiring.Structure` on
`R3Semiring`. -/
instance instCompatibleR3Semiring : CompatibleAddIdempSemiring R3Semiring :=
  (toStructure_idealQuotient_eq isIdealFilter_r3IdealSet) ▸ instCompatibleToStructure

private noncomputable def r3QuotHom :
    @Hom addIdempSemiring (FlatLinear3 × D2) R3Semiring
      (@toStructure (FlatLinear3 × D2) instProd)
      (@Congruence.instStructureQuotient _ _ (@toStructure (FlatLinear3 × D2) instProd)
        (idealCongruence isIdealFilter_r3IdealSet)) :=
  @Congruence.quotMk _ _ (@toStructure (FlatLinear3 × D2) instProd)
    (idealCongruence isIdealFilter_r3IdealSet)

private lemma r3QuotHom_surjective : Function.Surjective ⇑r3QuotHom :=
  @Congruence.quotMk_surjective _ _ (@toStructure (FlatLinear3 × D2) instProd)
    (idealCongruence isIdealFilter_r3IdealSet)

private lemma r3QuotHom_eq_iff {a b : FlatLinear3 × D2} :
    r3QuotHom a = r3QuotHom b ↔ a = b ∨ (a ∈ r3IdealSet ∧ b ∈ r3IdealSet) :=
  @Congruence.quotMk_eq_iff _ _ (@toStructure (FlatLinear3 × D2) instProd)
    (idealCongruence isIdealFilter_r3IdealSet) (x := a) (y := b)

/-- `Finite` instance on `R3Semiring`. -/
instance instFiniteR3Semiring : Finite R3Semiring :=
  Finite.of_surjective _ r3QuotHom_surjective

/-- `Nontrivial` instance on `R3Semiring`. -/
instance instNontrivialR3Semiring : Nontrivial R3Semiring := by
  have hw : linearWord3 ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) :=
    subset_wordSubwords _ (Set.mem_singleton linearWord3)
  refine ⟨r3QuotHom (FlatWordSemiring.word linearWord3 hw, D2.zero),
    r3QuotHom (0, D2.zero), fun h ↦ ?_⟩
  rcases r3QuotHom_eq_iff.mp h with heq | ⟨h1, _⟩
  · exact FlatWordSemiring.word_ne_zero linearWord3 hw (congrArg Prod.fst heq)
  · exact FlatWordSemiring.word_ne_zero linearWord3 hw h1

private lemma r3QuotHom_add (a b : FlatLinear3 × D2) :
    r3QuotHom (a + b) = r3QuotHom a + r3QuotHom b := by
  have h := HomClass.map_fun r3QuotHom addIdempAddFunc ![a, b]
  simpa only [CompatibleAddIdempSemiring.funMap_add, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

private lemma r3QuotHom_mul (a b : FlatLinear3 × D2) :
    r3QuotHom (a * b) = r3QuotHom a * r3QuotHom b := by
  have h := HomClass.map_fun r3QuotHom addIdempMulFunc ![a, b]
  simpa only [CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- `R3Semiring` belongs to the variety generated by `ZeroAdjunction FlatLinear3`. -/
theorem r3Semiring_mem_variety_zeroAdjunction_flatLinear3 :
    bundled R3Semiring ∈ variety (ZeroAdjunction FlatLinear3) := by
  rw [mem_variety_iff]
  intro e he
  have hFlat : SatisfiesEquation FlatLinear3 e.2.1 e.2.2 :=
    (ZeroAdjunction.ofEmbedding FlatLinear3).satisfiesEquation he
  have hD2 : SatisfiesEquation D2 e.2.1 e.2.2 :=
    SatisfiesEquation.of_surjective (ZeroAdjunction.toD2Hom FlatLinear3)
      (ZeroAdjunction.toD2Hom_surjective FlatLinear3) he
  have hProd : @SatisfiesEquation _ (FlatLinear3 × D2)
      (@toStructure (FlatLinear3 × D2) instProd) _ e.2.1 e.2.2 := by
    rw [toStructure_prod_eq_prodStructure]
    exact SatisfiesEquation.prod hFlat hD2
  have hQuot : SatisfiesEquation R3Semiring e.2.1 e.2.2 :=
    @SatisfiesEquation.of_surjective _ (FlatLinear3 × D2) R3Semiring
      (@toStructure (FlatLinear3 × D2) instProd) _ _ _ _ r3QuotHom r3QuotHom_surjective hProd
  exact (satisfiesEquation_iff_of_compatible
    (s₁ := inferInstanceAs (addIdempSemiring.Structure R3Semiring))
    (s₂ := @toStructure R3Semiring instAddIdempSemiringR3Semiring)).mp hQuot

/-- `FlatLinear3` belongs to the variety generated by `R3Semiring`. -/
theorem flatLinear3_mem_variety_r3Semiring :
    bundled FlatLinear3 ∈ variety R3Semiring := by
  let emb : FlatLinear3 ↪[addIdempSemiring] R3Semiring :=
    { toFun := fun a ↦ r3QuotHom (a, D2.zero)
      inj' := fun a b h ↦ by
        rcases r3QuotHom_eq_iff.mp h with heq | ⟨ha, hb⟩
        · exact congrArg Prod.fst heq
        · rw [mem_r3IdealSet_iff] at ha hb; exact ha.trans hb.symm
      map_fun' := fun f x ↦ by
        cases f
        · simpa only [CompatibleAddIdempSemiring.funMap_add, Function.comp_apply,
            Prod.mk_add_mk, D2.add_zero] using r3QuotHom_add (x 0, D2.zero) (x 1, D2.zero)
        · simpa only [CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply,
            Prod.mk_mul_mk, D2.mul_zero] using r3QuotHom_mul (x 0, D2.zero) (x 1, D2.zero)
      map_rel' := fun r _ ↦ r.elim }
  rw [mem_variety_iff]
  intro e he
  have hQuot : SatisfiesEquation R3Semiring e.2.1 e.2.2 :=
    (satisfiesEquation_iff_of_compatible
      (s₁ := @toStructure R3Semiring instAddIdempSemiringR3Semiring)
      (s₂ := inferInstanceAs (addIdempSemiring.Structure R3Semiring))).mp he
  exact emb.satisfiesEquation hQuot

/-! ### Canonical Semiring `FinEquation`s and Separation Theorems -/

/-- Multiplicative commutativity identity `xy ≈ yx` on `Fin 2`. -/
def commFinEq : addIdempSemiring.FinEquation :=
  ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩

/-- Definitional equality for `commFinEq`. -/
theorem commFinEq_def :
    commFinEq = ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩ := by rfl

/-- Semantic characterization of `commFinEq` in any compatible `AddIdempSemiring`. -/
theorem satisfies_commFinEq_iff {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] :
    SatisfiesEquation S commFinEq.2.1 commFinEq.2.2 ↔ ∀ a b : S, a * b = b * a := by
  rw [commFinEq_def]; dsimp only
  simp only [satisfiesEquation_iff, realize_mulTerm, Term.realize_var]
  exact ⟨fun h a b ↦ h ![a, b], fun h v ↦ h (v 0) (v 1)⟩

/-- Four-variable rectangular absorption identity `xy + xz + tz ≈ xy + xz + tz + ty` (`ρ₀`). -/
def rectAbsorbFinEq : addIdempSemiring.FinEquation :=
  let base := addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 0) (.var 2)))
    (mulTerm (.var 3) (.var 2))
  ⟨4, base, addTerm base (mulTerm (.var 3) (.var 1))⟩

/-- Definitional equality for `rectAbsorbFinEq`. -/
theorem rectAbsorbFinEq_def :
    rectAbsorbFinEq =
      ⟨4,
        addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 0) (.var 2)))
          (mulTerm (.var 3) (.var 2)),
        addTerm
          (addTerm (addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 0) (.var 2)))
            (mulTerm (.var 3) (.var 2)))
          (mulTerm (.var 3) (.var 1))⟩ := by rfl

/-- Semantic characterization of `rectAbsorbFinEq` in any compatible `AddIdempSemiring`. -/
theorem satisfies_rectAbsorbFinEq_iff {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] :
    SatisfiesEquation S rectAbsorbFinEq.2.1 rectAbsorbFinEq.2.2 ↔
      ∀ x y z t : S, x * y + x * z + t * z = x * y + x * z + t * z + t * y := by
  rw [rectAbsorbFinEq_def]; dsimp only
  simp only [satisfiesEquation_iff, realize_addTerm, realize_mulTerm, Term.realize_var]
  exact ⟨fun h x y z t ↦ h ![x, y, z, t], fun h v ↦ h (v 0) (v 1) (v 2) (v 3)⟩

/-- Three-variable left-square collapse identity `xyz ≈ x²` on `Fin 3`. -/
def leftSquareCollapseFinEq : addIdempSemiring.FinEquation :=
  ⟨3, mulTerm (mulTerm (.var 0) (.var 1)) (.var 2), mulTerm (.var 0) (.var 0)⟩

/-- Definitional equality for `leftSquareCollapseFinEq`. -/
theorem leftSquareCollapseFinEq_def :
    leftSquareCollapseFinEq =
      ⟨3, mulTerm (mulTerm (.var 0) (.var 1)) (.var 2), mulTerm (.var 0) (.var 0)⟩ := by rfl

/-- Semantic characterization of `leftSquareCollapseFinEq` in any compatible
`AddIdempSemiring`. -/
theorem satisfies_leftSquareCollapseFinEq_iff {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] :
    SatisfiesEquation S leftSquareCollapseFinEq.2.1 leftSquareCollapseFinEq.2.2 ↔
      ∀ x y z : S, x * y * z = x * x := by
  rw [leftSquareCollapseFinEq_def]; dsimp only
  simp only [satisfiesEquation_iff, realize_mulTerm, Term.realize_var]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h v ↦ h (v 0) (v 1) (v 2)⟩

/-- Three-variable identity `xy + yz ≈ x²` (`τ`) on `Fin 3`. -/
def tauFinEq : addIdempSemiring.FinEquation :=
  ⟨3, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 2)),
    mulTerm (.var 0) (.var 0)⟩

/-- Definitional equality for `tauFinEq`. -/
theorem tauFinEq_def :
    tauFinEq =
      ⟨3, addTerm (mulTerm (.var 0) (.var 1)) (mulTerm (.var 1) (.var 2)),
        mulTerm (.var 0) (.var 0)⟩ := by rfl

/-- Semantic characterization of `tauFinEq` in any compatible `AddIdempSemiring`. -/
theorem satisfies_tauFinEq_iff {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] :
    SatisfiesEquation S tauFinEq.2.1 tauFinEq.2.2 ↔
      ∀ x y z : S, x * y + y * z = x * x := by
  rw [tauFinEq_def]; dsimp only
  simp only [satisfiesEquation_iff, realize_addTerm, realize_mulTerm, Term.realize_var]
  exact ⟨fun h x y z ↦ h ![x, y, z], fun h v ↦ h (v 0) (v 1) (v 2)⟩

/-- Cyclic absorption identity `ε_p` (`p ≥ 2`) on `Fin (2 * p + 2)` equating
`∑_{i : Fin p} (x_i y_i z_0 + x_i y_{(i+1) mod p} z_1)` with the result of adjoining the summand
`x_0 y_0 z_1`. -/
def cyclicAbsorbFinEq (p : ℕ) (hp : 2 ≤ p) : addIdempSemiring.FinEquation :=
  let lhs := termListSum ((List.finRange p).map fun i : Fin p ↦
    addTerm
      (mulTerm (mulTerm (.var ⟨i.val, by omega⟩) (.var ⟨p + i.val, by omega⟩))
        (.var ⟨2 * p, by omega⟩))
      (mulTerm (mulTerm (.var ⟨i.val, by omega⟩)
          (.var ⟨p + (i.val + 1) % p, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < p); omega⟩))
        (.var ⟨2 * p + 1, by omega⟩)))
    (by intro h; have := congrArg List.length h; simp at this; omega)
  ⟨2 * p + 2, lhs,
    addTerm lhs (mulTerm (mulTerm (.var ⟨0, by omega⟩) (.var ⟨p, by omega⟩))
      (.var ⟨2 * p + 1, by omega⟩))⟩

/-- Definitional equality for `cyclicAbsorbFinEq`. -/
theorem cyclicAbsorbFinEq_def (p : ℕ) (hp : 2 ≤ p) :
    cyclicAbsorbFinEq p hp =
      let lhs := termListSum ((List.finRange p).map fun i : Fin p ↦
        addTerm
          (mulTerm (mulTerm (.var ⟨i.val, by omega⟩) (.var ⟨p + i.val, by omega⟩))
            (.var ⟨2 * p, by omega⟩))
          (mulTerm (mulTerm (.var ⟨i.val, by omega⟩)
              (.var ⟨p + (i.val + 1) % p,
                by have := Nat.mod_lt (i.val + 1) (by omega : 0 < p); omega⟩))
            (.var ⟨2 * p + 1, by omega⟩)))
        (by intro h; have := congrArg List.length h; simp at this; omega)
      ⟨2 * p + 2, lhs,
        addTerm lhs (mulTerm (mulTerm (.var ⟨0, by omega⟩) (.var ⟨p, by omega⟩))
          (.var ⟨2 * p + 1, by omega⟩))⟩ := by rfl

/-- Semantic characterization of `cyclicAbsorbFinEq p hp` in any compatible `AddIdempSemiring`. -/
theorem satisfies_cyclicAbsorbFinEq_iff {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] (p : ℕ) (hp : 2 ≤ p) :
    SatisfiesEquation S (cyclicAbsorbFinEq p hp).2.1 (cyclicAbsorbFinEq p hp).2.2 ↔
      ∀ (x y : Fin p → S) (z₀ z₁ : S),
        let c := listSum ((List.finRange p).map fun i : Fin p ↦
          x i * y i * z₀ + x i * y ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩ * z₁)
          (by intro h; have := congrArg List.length h; simp at this; omega)
        c = c + x ⟨0, by omega⟩ * y ⟨0, by omega⟩ * z₁ := by
  rw [cyclicAbsorbFinEq_def]; dsimp only
  rw [satisfiesEquation_iff]
  constructor
  · intro h x y z₀ z₁
    let v : Fin (2 * p + 2) → S := fun k ↦
      if hk1 : k.val < p then x ⟨k.val, hk1⟩
      else if hk2 : k.val < 2 * p then y ⟨k.val - p, by omega⟩
      else if k.val = 2 * p then z₀ else z₁
    have hx : ∀ i : Fin p, v ⟨i.val, by omega⟩ = x i := fun i ↦ by simp [v, i.isLt]
    have hy : ∀ i : Fin p, v ⟨p + i.val, by omega⟩ = y i := fun i ↦ by
      have h1 : ¬ p + i.val < p := by omega
      have h2 : p + i.val < 2 * p := by omega
      simp [v, h1, h2]
    have hz0 : v ⟨2 * p, by omega⟩ = z₀ := by
      have h1 : ¬ 2 * p < p := by omega
      simp [v, h1]
    have hz1 : v ⟨2 * p + 1, by omega⟩ = z₁ := by
      have h1 : ¬ 2 * p + 1 < p := by omega
      have h2 : ¬ 2 * p + 1 < 2 * p := by omega
      simp [v, h1, h2]
    have hv := h v
    simp only [realize_addTerm, realize_mulTerm, realize_termListSum, Term.realize_var,
      List.map_map, Function.comp_def] at hv
    have hl : (List.map (fun i : Fin p ↦
        v ⟨i.val, by omega⟩ * v ⟨p + i.val, by omega⟩ * v ⟨2 * p, by omega⟩ +
          v ⟨i.val, by omega⟩ *
            v ⟨p + (i.val + 1) % p,
              by have := Nat.mod_lt (i.val + 1) (by omega : 0 < p); omega⟩ *
            v ⟨2 * p + 1, by omega⟩) (List.finRange p)) =
        (List.finRange p).map (fun i : Fin p ↦
          x i * y i * z₀ + x i * y ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩ * z₁) := by
      refine List.map_congr_left fun i _ ↦ ?_
      have hmod := hy ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩
      simp only [hx i, hy i, hz0, hz1] at hmod ⊢
      rw [hmod]
    have hsum := listSum_eq_of_eq hl
      (by intro hc; have := congrArg List.length hc; simp at this; omega)
      (by intro hc; have := congrArg List.length hc; simp at this; omega)
    have hy0 := hy ⟨0, by omega⟩
    simp only [Nat.add_zero] at hy0
    rw [hsum, hx ⟨0, by omega⟩, hy0, hz1] at hv
    exact hv
  · intro h v
    let x : Fin p → S := fun i ↦ v ⟨i.val, by omega⟩
    let y : Fin p → S := fun i ↦ v ⟨p + i.val, by omega⟩
    let z₀ : S := v ⟨2 * p, by omega⟩
    let z₁ : S := v ⟨2 * p + 1, by omega⟩
    have hv := h x y z₀ z₁
    simp only [realize_addTerm, realize_mulTerm, realize_termListSum, Term.realize_var,
      List.map_map, Function.comp_def]
    have hy0 : y ⟨0, by omega⟩ = v ⟨p, by omega⟩ := by simp [y]
    simpa only [x, y, z₀, z₁, hy0] using hv

/-- `SR6` satisfies the commutativity identity `commFinEq`. -/
theorem sr6_satisfies_commFinEq : SatisfiesEquation SR6 commFinEq.2.1 commFinEq.2.2 :=
  satisfies_commFinEq_iff.mpr SR6.mul_comm

private lemma linearWord3_toList :
    linearWord3.toList = ([0, 1, 2] : List (Fin 3)) := by
  simp [linearWord3_def, FreeSemigroup.toList_mul, FreeSemigroup.toList_of]

private lemma linearWord3_mem_wordSubwords :
    linearWord3 ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) :=
  subset_wordSubwords _ (Set.mem_singleton linearWord3)

private lemma of01_mem_linearWord3 :
    FreeSemigroup.of (0 : Fin 3) * FreeSemigroup.of 1 ∈
      wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) :=
  ⟨linearWord3, Set.mem_singleton _, FreeSemigroup.IsSubword.left_of_mul _ (FreeSemigroup.of 2)⟩

private lemma of0_mem_linearWord3 :
    FreeSemigroup.of (0 : Fin 3) ∈
      wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) :=
  ⟨linearWord3, Set.mem_singleton _,
    (FreeSemigroup.IsSubword.left_of_mul _ (FreeSemigroup.of 1)).trans
      (FreeSemigroup.IsSubword.left_of_mul _ (FreeSemigroup.of 2))⟩

private lemma of1_mem_linearWord3 :
    FreeSemigroup.of (1 : Fin 3) ∈
      wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) :=
  ⟨linearWord3, Set.mem_singleton _,
    (FreeSemigroup.IsSubword.right_of_mul (FreeSemigroup.of 0) _).trans
      (FreeSemigroup.IsSubword.left_of_mul _ (FreeSemigroup.of 2))⟩

private lemma of2_mem_linearWord3 :
    FreeSemigroup.of (2 : Fin 3) ∈
      wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) :=
  ⟨linearWord3, Set.mem_singleton _, FreeSemigroup.IsSubword.right_of_mul _ (FreeSemigroup.of 2)⟩

private lemma nodup_of_mem_wordSubwords_linearWord3 {u : FreeSemigroup (Fin 3)}
    (hu : u ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))) :
    u.toList.Nodup := by
  rcases mem_wordSubwords_iff.mp hu with ⟨w, rfl, huw⟩
  have hsub : List.Sublist u.toList ([0, 1, 2] : List (Fin 3)) :=
    linearWord3_toList ▸ ((FreeSemigroup.isSubword_iff u linearWord3).mp huw).sublist
  have hnodup : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  exact hnodup.sublist hsub

private lemma flatLinear3_sq_eq_zero (x : FlatLinear3) : x * x = 0 := by
  cases x with
  | zero => exact zero_mul 0
  | word u hu =>
    refine FlatWordSemiring.mul_word_word_of_notMem hu hu fun huu ↦ ?_
    have hnodup : (u.toList ++ u.toList).Nodup := by
      simpa only [FreeSemigroup.toList_mul] using nodup_of_mem_wordSubwords_linearWord3 huu
    cases h : u.toList with
    | nil => exact FreeSemigroup.toList_ne_nil u h
    | cons a t =>
      rw [h] at hnodup
      exact (List.nodup_append.mp hnodup).2.2 a List.mem_cons_self a List.mem_cons_self rfl

private lemma flatLinear3_tau_lhs_eq_zero (x y z : FlatLinear3) : x * y + y * z = 0 := by
  by_cases hxy_yz : x * y = y * z
  · by_cases hxy0 : x * y = 0
    · rw [← hxy_yz, hxy0, add_self]
    · exfalso
      cases x with
      | zero => exact hxy0 (zero_mul y)
      | word u hu =>
        cases y with
        | zero => exact hxy0 (mul_zero _)
        | word v hv =>
          cases z with
          | zero =>
            rw [FlatWordSemiring.zero_eq, mul_zero] at hxy_yz
            exact hxy0 hxy_yz
          | word w hw =>
            by_cases huv : u * v ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))
            · by_cases hvw : v * w ∈ wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3)))
              · rw [FlatWordSemiring.mul_word_word_of_mem hu hv huv,
                  FlatWordSemiring.mul_word_word_of_mem hv hw hvw] at hxy_yz
                have hlist : u.toList ++ v.toList = v.toList ++ w.toList := by
                  simpa only [FreeSemigroup.toList_mul] using
                    congrArg FreeSemigroup.toList (FlatWordSemiring.word_inj.mp hxy_yz)
                have hnodup : (u.toList ++ v.toList).Nodup := by
                  simpa only [FreeSemigroup.toList_mul] using
                    nodup_of_mem_wordSubwords_linearWord3 huv
                cases hu_l : u.toList with
                | nil => exact FreeSemigroup.toList_ne_nil u hu_l
                | cons a tu =>
                  cases hv_l : v.toList with
                  | nil => exact FreeSemigroup.toList_ne_nil v hv_l
                  | cons b tv =>
                    rw [hu_l, hv_l] at hlist hnodup
                    have hab : a = b := (List.cons.inj hlist).1
                    subst hab
                    exact (List.nodup_append.mp hnodup).2.2
                      a List.mem_cons_self a List.mem_cons_self rfl
              · rw [FlatWordSemiring.mul_word_word_of_notMem hv hw hvw] at hxy_yz
                exact hxy0 hxy_yz
            · exact hxy0 (FlatWordSemiring.mul_word_word_of_notMem hu hv huv)
  · exact FlatWordSemiring.add_eq_of_ne hxy_yz

/-- `FlatLinear3` (`S(abc)`) refutes multiplicative commutativity `commFinEq`. -/
theorem flatLinear3_not_satisfies_commFinEq :
    ¬ SatisfiesEquation FlatLinear3 commFinEq.2.1 commFinEq.2.2 := by
  rw [satisfies_commFinEq_iff]
  intro hcomm
  have h10 : FreeSemigroup.of (1 : Fin 3) * FreeSemigroup.of 0 ∉
      wordSubwords ({linearWord3} : Set (FreeSemigroup (Fin 3))) := by
    rintro ⟨w, rfl, hsub⟩
    have hinf : ([1, 0] : List (Fin 3)) <:+: [0, 1, 2] := by
      simpa only [FreeSemigroup.isSubword_iff, FreeSemigroup.toList_mul, FreeSemigroup.toList_of,
        List.singleton_append, linearWord3_toList] using hsub
    exact absurd hinf (by decide)
  have heq := hcomm (FlatWordSemiring.word _ of0_mem_linearWord3)
    (FlatWordSemiring.word _ of1_mem_linearWord3)
  rw [FlatWordSemiring.mul_word_word_of_mem of0_mem_linearWord3 of1_mem_linearWord3
      of01_mem_linearWord3,
    FlatWordSemiring.mul_word_word_of_notMem of1_mem_linearWord3 of0_mem_linearWord3 h10] at heq
  exact FlatWordSemiring.word_ne_zero _ of01_mem_linearWord3 heq

/-- `FlatLinear3` (`S(abc)`) refutes the left-square collapse identity
`leftSquareCollapseFinEq`. -/
theorem flatLinear3_not_satisfies_leftSquareCollapseFinEq :
    ¬ SatisfiesEquation FlatLinear3 leftSquareCollapseFinEq.2.1 leftSquareCollapseFinEq.2.2 := by
  rw [satisfies_leftSquareCollapseFinEq_iff]
  intro hsq
  have heq := hsq (FlatWordSemiring.word _ of0_mem_linearWord3)
    (FlatWordSemiring.word _ of1_mem_linearWord3) (FlatWordSemiring.word _ of2_mem_linearWord3)
  rw [FlatWordSemiring.mul_word_word_of_mem of0_mem_linearWord3 of1_mem_linearWord3
      of01_mem_linearWord3,
    FlatWordSemiring.mul_word_word_of_mem of01_mem_linearWord3 of2_mem_linearWord3
      linearWord3_mem_wordSubwords,
    flatLinear3_sq_eq_zero] at heq
  exact FlatWordSemiring.word_ne_zero _ linearWord3_mem_wordSubwords heq

/-- `FlatLinear3` (`S(abc)`) satisfies `tauFinEq` (`xy + yz ≈ x²`), since both sides evaluate to
`0` on all triples. -/
theorem flatLinear3_satisfies_tauFinEq :
    SatisfiesEquation FlatLinear3 tauFinEq.2.1 tauFinEq.2.2 := by
  rw [satisfies_tauFinEq_iff]
  intro x y z; rw [flatLinear3_tau_lhs_eq_zero, flatLinear3_sq_eq_zero]

/-- `R3Semiring` satisfies `tauFinEq` (`xy + yz ≈ x²`). -/
theorem r3Semiring_satisfies_tauFinEq :
    SatisfiesEquation R3Semiring tauFinEq.2.1 tauFinEq.2.2 := by
  rw [satisfies_tauFinEq_iff]
  intro x y z
  obtain ⟨px, rfl⟩ := r3QuotHom_surjective x
  obtain ⟨py, rfl⟩ := r3QuotHom_surjective y
  obtain ⟨pz, rfl⟩ := r3QuotHom_surjective z
  rw [← r3QuotHom_mul, ← r3QuotHom_mul, ← r3QuotHom_add, ← r3QuotHom_mul]
  refine r3QuotHom_eq_iff.mpr (Or.inr ⟨?_, ?_⟩)
  · rw [mem_r3IdealSet_iff]; exact flatLinear3_tau_lhs_eq_zero px.1 py.1 pz.1
  · rw [mem_r3IdealSet_iff]; exact flatLinear3_sq_eq_zero px.1

/-- The variety generated by `R3Semiring` is strictly contained in the variety generated by
`ZeroAdjunction FlatLinear3`, witnessed by `D2` refuting `tauFinEq`. -/
theorem variety_r3Semiring_ssubset_variety_zeroAdjunction_flatLinear3 :
    variety R3Semiring ⊂ variety (ZeroAdjunction FlatLinear3) := by
  have hcl := isEquationalVariety_iff_closed.mp
    (isEquationalVariety_variety (ZeroAdjunction FlatLinear3))
  have hsub : variety R3Semiring ⊆ variety (ZeroAdjunction FlatLinear3) := by
    rw [variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff]
    exact r3Semiring_mem_variety_zeroAdjunction_flatLinear3
  refine lt_of_le_of_ne hsub fun heq ↦ ?_
  have hd2_mem : bundled D2 ∈ variety (ZeroAdjunction FlatLinear3) := by
    rw [mem_variety_iff]
    intro e he
    exact SatisfiesEquation.of_surjective (ZeroAdjunction.toD2Hom FlatLinear3)
      (ZeroAdjunction.toD2Hom_surjective FlatLinear3) he
  rw [← heq, mem_variety_iff] at hd2_mem
  have htau_r3 : @SatisfiesEquation _ R3Semiring
      (@toStructure R3Semiring instAddIdempSemiringR3Semiring) _ tauFinEq.2.1 tauFinEq.2.2 :=
    (satisfiesEquation_iff_of_compatible
      (s₁ := inferInstanceAs (addIdempSemiring.Structure R3Semiring))
      (s₂ := @toStructure R3Semiring instAddIdempSemiringR3Semiring)).mp
      r3Semiring_satisfies_tauFinEq
  have htau_d2 : SatisfiesEquation D2 tauFinEq.2.1 tauFinEq.2.2 := hd2_mem tauFinEq htau_r3
  exact absurd (satisfies_tauFinEq_iff.mp htau_d2 D2.zero D2.one D2.one) (by decide)

end AddIdempSemiring
