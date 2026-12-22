module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.CategoryTheory.Codiscrete

/-!
# Minimal Kan Fibrations and Minimal Kan Complexes

This module develops Quillen and Gabriel–Zisman's theory of minimal Kan fibrations and minimal Kan
complexes on simplicial sets (`SSet`), establishing base-change and fiber permanence, the rigidity
theorem that trivial minimal fibrations are isomorphisms, contractible rigidity and unique simplex
representatives for homotopy groups, and the skeletal characterization of minimal groupoid nerves
together with nontrivial positive and negative witnesses:

1. **Minimal Kan fibrations and minimal Kan complexes (`def:minimal_kan_fibration`)**: we define
   fiberwise cylinder homotopy relative to `∂Δ[n]` (`SSet.FiberwiseRelBoundaryHomotopic`), minimal
   Kan fibrations (`SSet.IsMinimalFibration`), and minimal Kan complexes
   (`SSet.IsMinimalKanComplex`), connect relative boundary homotopies directly to
   `SSet.RelativeMorphism.Homotopy`, and prove that `X` is a minimal Kan complex if and only if the
   unique morphism `X ⟶ T` to any terminal simplicial set `T` (in particular `Δ[0]` and `⊤_ SSet`)
   is a minimal Kan fibration.
2. **Isomorphism invariance, pullback stability, and fiber permanence
   (`prop:minimal_fibration_pullback_fiber`)**: we show that isomorphisms are minimal Kan
   fibrations, establish invariance of `SSet.IsMinimalFibration` across `Arrow` isomorphisms and
   commuting isomorphism squares as well as invariance of `SSet.IsMinimalKanComplex` under
   isomorphisms, prove pullback stability (`SSet.IsMinimalFibration.of_isPullback`) and preimage
   restriction stability (`A.fromPreimage p`), and deduce that every fiber `SSet.fiber p y` of a
   minimal Kan fibration is a minimal Kan complex.
3. **Quillen–Gabriel–Zisman rigidity (`thm:trivial_minimal_fibration_iso`)**: we prove that any
   minimal Kan fibration having the right lifting property with respect to all monomorphisms (or
   equivalently admitting a Dold `SSet.Shrinking`) is an isomorphism in `SSet`.
4. **Contractible rigidity and unique homotopy representatives
   (`cor:minimal_kan_rigidity_homotopy`)**: for a minimal Kan complex `X`, we prove that `X` is
   weakly contractible if and only if `X` is terminal (`Nonempty (Limits.IsTerminal X)` or `IsIso`
   to `Δ[0]`), that `π₀.mk : X _⦋0⦌ → π₀ X` is bijective (`SSet.π₀EquivOfIsMinimalKanComplex`), and
   that in every degree `n : ℕ` (both `n = 0` and `n + 1`) pointed simplices are homotopic
   relative to `∂Δ[n]` if and only if they are equal, making `KanComplex.π.mk` an explicit bijection
   (`SSet.KanComplex.πEquivPtSimplex`).
5. **Groupoid nerve characterization and nontrivial witnesses (`thm:groupoid_nerve_minimal_kan`)**:
   for any groupoid `C`, we prove `IsMinimalKanComplex (nerve C) ↔ Skeletal C`, deduce that
   `nerve (SingleObj G)` is a minimal Kan complex for every group `G` with
   `π₁(B G, *) ≃* Gᵐᵒᵖ` (`π₁(B G, *) ≃* G` when `G` is commutative, specialized to
   `Multiplicative ℤ` as a nontrivial positive witness), and exhibit `nerve (Codiscrete Bool)` as a
   Kan complex with nontrivial `0`-simplices and `1`-simplices that is not a minimal Kan complex.

## Main declarations

* `SSet.FiberwiseRelBoundaryHomotopic`, `SSet.IsMinimalFibration`, `SSet.isMinimalFibration_iff`,
  `SSet.IsMinimalKanComplex`, `SSet.isMinimalKanComplex_iff`,
  `SSet.RelativeMorphism.Homotopy.eq_of_isMinimalKanComplex`,
  `SSet.isMinimalKanComplex_iff_isMinimalFibration_isTerminal_from`,
  `SSet.isMinimalKanComplex_iff_isMinimalFibration_to_stdSimplex_zero`,
  `SSet.isMinimalKanComplex_iff_isMinimalFibration_terminal_from`.
* `SSet.IsMinimalFibration.of_arrow_iso`, `SSet.isMinimalFibration_arrow_iso_iff`,
  `SSet.IsMinimalKanComplex.of_iso`, `SSet.isMinimalKanComplex_congr`,
  `SSet.IsMinimalFibration.of_isPullback`, `SSet.Subcomplex.isPullback_fromPreimage`,
  `SSet.Subcomplex.isMinimalFibration_fromPreimage`, `SSet.fiber.isPullback`,
  `SSet.fiber.isMinimalKanComplex`.
* `SSet.isIso_of_isMinimalFibration_of_rlp_monomorphisms`,
  `SSet.isIso_of_isMinimalFibration_of_shrinking`,
  `SSet.isIso_iff_rlp_monomorphisms_of_isMinimalFibration`.
* `SSet.isWeaklyContractible_iff_nonempty_isTerminal`,
  `SSet.isWeaklyContractible_iff_isIso_to_stdSimplex_zero`,
  `SSet.bijective_π₀_mk`, `SSet.π₀EquivOfIsMinimalKanComplex`,
  `SSet.PtSimplex.nonempty_homotopy_iff_eq`, `SSet.KanComplex.bijective_π_mk`,
  `SSet.KanComplex.πEquivPtSimplex`.
* `CategoryTheory.nerve.isMinimalKanComplex_iff_skeletal`,
  `CategoryTheory.nerve.instIsMinimalKanComplexSingleObj`,
  `CategoryTheory.nerve.instNontrivialSingleObjOne`,
  `CategoryTheory.nerve.singleObjπ₁MulEquivMulOpposite`,
  `CategoryTheory.nerve.singleObjπ₁MulEquiv`,
  `CategoryTheory.nerve.singleObjMultiplicativeIntπ₁MulEquiv`,
  `CategoryTheory.nerve.instNontrivialCodiscrete`,
  `CategoryTheory.nerve.not_isMinimalKanComplex_codiscrete_bool`,
  `CategoryTheory.nerve.kanComplex_and_not_isMinimalKanComplex_codiscrete_bool`.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MorphismProperty
  HomotopicalAlgebra

open scoped Simplicial

namespace SSet

open modelCategoryQuillen

private lemma respectsIso_fibrations : (fibrations SSet.{u}).RespectsIso := by
  rw [fibrations_eq]; infer_instance

/-! ### 1. Minimal Kan Fibrations and Minimal Kan Complexes -/

section Defs

variable {X Y : SSet.{u}}

/-- Two simplices `σ, τ : Δ[n] ⟶ X` are *fiberwise homotopic relative to `∂Δ[n]`* along a morphism
`p : X ⟶ Y` if they agree on `∂Δ[n]`, have the same projection to `Y`, and admit a cylinder
homotopy `H : Δ[n] ⊗ Δ[1] ⟶ X` from `σ` to `τ` that is stationary on `∂Δ[n]` and constant along
the fibers of `p`. -/
def FiberwiseRelBoundaryHomotopic (p : X ⟶ Y) {n : ℕ} (σ τ : Δ[n] ⟶ X) : Prop :=
  ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ ∧
    σ ≫ p = τ ≫ p ∧
    ∃ H : Δ[n] ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = σ ∧
      ι₁ ≫ H = τ ∧
      ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ σ ∧
      H ≫ p = fst _ _ ≫ σ ≫ p

/-- Unfolding equivalence for `FiberwiseRelBoundaryHomotopic p σ τ`. -/
@[grind =]
lemma fiberwiseRelBoundaryHomotopic_iff (p : X ⟶ Y) {n : ℕ} (σ τ : Δ[n] ⟶ X) :
    FiberwiseRelBoundaryHomotopic p σ τ ↔
      ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ ∧
        σ ≫ p = τ ≫ p ∧
        ∃ H : Δ[n] ⊗ Δ[1] ⟶ X,
          ι₀ ≫ H = σ ∧
          ι₁ ≫ H = τ ∧
          ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ σ ∧
          H ≫ p = fst _ _ ≫ σ ≫ p := by
  rfl

/-- Every simplex `σ : Δ[n] ⟶ X` is fiberwise homotopic relative to `∂Δ[n]` to itself via the
constant homotopy `fst _ _ ≫ σ`. -/
@[simp]
lemma FiberwiseRelBoundaryHomotopic.refl (p : X ⟶ Y) {n : ℕ} (σ : Δ[n] ⟶ X) :
    FiberwiseRelBoundaryHomotopic p σ σ :=
  ⟨rfl, rfl, fst _ _ ≫ σ, by simp, by simp, by rw [whiskerRight_fst_assoc], rfl⟩

/-- A morphism `p : X ⟶ Y` of simplicial sets is a *minimal Kan fibration* if it is a Kan
fibration and fiberwise homotopic simplices relative to `∂Δ[n]` over `Y` are equal. -/
class IsMinimalFibration (p : X ⟶ Y) : Prop extends Fibration p where
  /-- Simplices that are fiberwise homotopic relative to `∂Δ[n]` over `Y` coincide. -/
  eq_of_fiberwiseRelBoundaryHomotopic :
    ∀ {n : ℕ} {σ τ : Δ[n] ⟶ X}, FiberwiseRelBoundaryHomotopic p σ τ → σ = τ

/-- Characterization of minimal Kan fibrations as Kan fibrations satisfying fiberwise relative
boundary rigidity. -/
@[grind =]
theorem isMinimalFibration_iff (p : X ⟶ Y) :
    IsMinimalFibration p ↔
      Fibration p ∧
        ∀ {n : ℕ} {σ τ : Δ[n] ⟶ X}, FiberwiseRelBoundaryHomotopic p σ τ → σ = τ :=
  ⟨fun h ↦ ⟨h.toFibration, h.eq_of_fiberwiseRelBoundaryHomotopic⟩,
    fun ⟨_, heq⟩ ↦ { eq_of_fiberwiseRelBoundaryHomotopic := heq }⟩

/-- A simplicial set `X` is a *minimal Kan complex* if it is a Kan complex in which any two
`n`-simplices agreeing on `∂Δ[n]` and related by a homotopy stationary on `∂Δ[n]` are equal. -/
class IsMinimalKanComplex (X : SSet.{u}) : Prop extends KanComplex X where
  /-- Simplices agreeing on `∂Δ[n]` that are homotopic relative to `∂Δ[n]` coincide. -/
  eq_of_relBoundary_homotopy :
    ∀ {n : ℕ} {σ τ : Δ[n] ⟶ X},
      ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ →
        ∀ H : Δ[n] ⊗ Δ[1] ⟶ X,
          ι₀ ≫ H = σ →
          ι₁ ≫ H = τ →
          ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ σ →
          σ = τ

/-- Characterization of minimal Kan complexes as Kan complexes satisfying relative boundary
homotopy rigidity. -/
@[grind =]
theorem isMinimalKanComplex_iff (X : SSet.{u}) :
    IsMinimalKanComplex X ↔
      KanComplex X ∧
        ∀ {n : ℕ} {σ τ : Δ[n] ⟶ X},
          ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ →
            ∀ H : Δ[n] ⊗ Δ[1] ⟶ X,
              ι₀ ≫ H = σ →
              ι₁ ≫ H = τ →
              ∂Δ[n].ι ▷ Δ[1] ≫ H = fst _ _ ≫ ∂Δ[n].ι ≫ σ →
              σ = τ :=
  ⟨fun h ↦ ⟨h.toFibration, h.eq_of_relBoundary_homotopy⟩,
    fun ⟨_, heq⟩ ↦ { eq_of_relBoundary_homotopy := heq }⟩

/-- In a minimal Kan complex `X`, any relative homotopy between morphisms `Δ[n] ⟶ X` relative to
`∂Δ[n]` forces the relative morphisms to be equal. -/
theorem RelativeMorphism.Homotopy.eq_of_isMinimalKanComplex [IsMinimalKanComplex X] {n : ℕ}
    {B : X.Subcomplex} {φ : (∂Δ[n] : SSet.{u}) ⟶ (B : SSet.{u})}
    {f g : RelativeMorphism ∂Δ[n] B φ} (H : f.Homotopy g) : f = g := by
  ext1
  exact IsMinimalKanComplex.eq_of_relBoundary_homotopy (f.comm.trans g.comm.symm) H.h H.h₀ H.h₁
    (H.rel.trans (by rw [f.comm]))

/-- For any terminal simplicial set `T`, `X` is a minimal Kan complex if and only if the unique
morphism `hT.from X : X ⟶ T` is a minimal Kan fibration. -/
theorem isMinimalKanComplex_iff_isMinimalFibration_isTerminal_from {T : SSet.{u}}
    (hT : IsTerminal T) :
    IsMinimalKanComplex X ↔ IsMinimalFibration (hT.from X) := by
  rw [isMinimalKanComplex_iff, isMinimalFibration_iff]
  have hfib : KanComplex X ↔ Fibration (hT.from X) := by
    have := respectsIso_fibrations.{u}
    exact isFibrant_iff_of_isTerminal (hT.from X) hT
  rw [hfib]
  refine and_congr_right' ⟨fun h n σ τ ⟨hbd, _, H, h₀, h₁, hrel, _⟩ ↦ h hbd H h₀ h₁ hrel,
    fun h n σ τ hbd H h₀ h₁ hrel ↦ h ⟨hbd, hT.hom_ext _ _, H, h₀, h₁, hrel, hT.hom_ext _ _⟩⟩

/-- A simplicial set `X` is a minimal Kan complex if and only if every (equivalently, the unique)
morphism `p : X ⟶ Δ[0]` is a minimal Kan fibration. -/
theorem isMinimalKanComplex_iff_isMinimalFibration_to_stdSimplex_zero (p : X ⟶ Δ[0]) :
    IsMinimalKanComplex X ↔ IsMinimalFibration p := by
  rw [stdSimplex.isTerminalObj₀.hom_ext p (stdSimplex.isTerminalObj₀.from X)]
  exact isMinimalKanComplex_iff_isMinimalFibration_isTerminal_from stdSimplex.isTerminalObj₀

/-- A simplicial set `X` is a minimal Kan complex if and only if `terminal.from X : X ⟶ ⊤_ SSet`
is a minimal Kan fibration. -/
theorem isMinimalKanComplex_iff_isMinimalFibration_terminal_from :
    IsMinimalKanComplex X ↔ IsMinimalFibration (terminal.from X) :=
  isMinimalKanComplex_iff_isMinimalFibration_isTerminal_from terminalIsTerminal

end Defs

/-! ### 2. Isomorphism Invariance, Pullback Stability, and Fiber Permanence -/

section PullbackAndFiber

/-- Every isomorphism in `SSet` is a minimal Kan fibration. -/
instance instIsMinimalFibrationOfIsIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p] :
    IsMinimalFibration p where
  eq_of_fiberwiseRelBoundaryHomotopic h := (cancel_mono p).1 h.2.1

/-- Minimal Kan fibrations are transferred along `Arrow` isomorphisms. -/
theorem IsMinimalFibration.of_arrow_iso {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (e : CategoryTheory.Arrow.mk p ≅ CategoryTheory.Arrow.mk p') [IsMinimalFibration p] :
    IsMinimalFibration p' := by
  have : Fibration p' := by
    have := respectsIso_fibrations.{u}
    rw [HomotopicalAlgebra.fibration_iff]
    exact ((fibrations SSet.{u}).arrow_mk_iso_iff e).1 (mem_fibrations p)
  refine { eq_of_fiberwiseRelBoundaryHomotopic := fun {n σ' τ'} ⟨hbd, hp', H', h₀, h₁, hrel, hH⟩ ↦
    ?_ }
  let iX : X ≅ X' := CategoryTheory.Arrow.leftFunc.mapIso e
  let iY : Y ≅ Y' := CategoryTheory.Arrow.rightFunc.mapIso e
  have hw_inv : p' ≫ iY.inv = iX.inv ≫ p := (CategoryTheory.Arrow.w_mk_right e.inv).symm
  have hστ_inv : σ' ≫ iX.inv = τ' ≫ iX.inv := by
    apply IsMinimalFibration.eq_of_fiberwiseRelBoundaryHomotopic (p := p)
    refine ⟨by simp [reassoc_of% hbd], ?_, H' ≫ iX.inv, by simp [reassoc_of% h₀],
      by simp [reassoc_of% h₁], by simp [reassoc_of% hrel], ?_⟩
    · rw [Category.assoc, Category.assoc, ← hw_inv, reassoc_of% hp']
    · rw [Category.assoc, ← hw_inv, reassoc_of% hH, hw_inv, Category.assoc]
  exact (cancel_mono iX.inv).1 hστ_inv

/-- Minimal Kan fibrations are invariant under `Arrow` isomorphisms. -/
theorem isMinimalFibration_arrow_iso_iff {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (e : CategoryTheory.Arrow.mk p ≅ CategoryTheory.Arrow.mk p') :
    IsMinimalFibration p ↔ IsMinimalFibration p' :=
  ⟨fun _ ↦ IsMinimalFibration.of_arrow_iso e, fun _ ↦ IsMinimalFibration.of_arrow_iso e.symm⟩

/-- Minimal Kan fibrations are invariant across commuting squares of isomorphisms. -/
theorem IsMinimalFibration.of_commSq_iso {X Y X' Y' : SSet.{u}} {p : X ⟶ Y} {p' : X' ⟶ Y'}
    (eX : X ≅ X') (eY : Y ≅ Y') (w : eX.hom ≫ p' = p ≫ eY.hom) [IsMinimalFibration p] :
    IsMinimalFibration p' :=
  IsMinimalFibration.of_arrow_iso (CategoryTheory.Arrow.isoMk eX eY w)

/-- Minimal Kan complexes are invariant under isomorphism. -/
theorem IsMinimalKanComplex.of_iso {X Y : SSet.{u}} (e : X ≅ Y) [IsMinimalKanComplex X] :
    IsMinimalKanComplex Y := by
  rw [isMinimalKanComplex_iff_isMinimalFibration_terminal_from]
  have : IsMinimalFibration (terminal.from X) :=
    isMinimalKanComplex_iff_isMinimalFibration_terminal_from.1 ‹_›
  exact IsMinimalFibration.of_commSq_iso (p := terminal.from X) e (Iso.refl _)
    (Subsingleton.elim _ _)

/-- Isomorphic simplicial sets are minimal Kan complexes simultaneously. -/
theorem isMinimalKanComplex_congr {X Y : SSet.{u}} (e : X ≅ Y) :
    IsMinimalKanComplex X ↔ IsMinimalKanComplex Y :=
  ⟨fun _ ↦ IsMinimalKanComplex.of_iso e, fun _ ↦ IsMinimalKanComplex.of_iso e.symm⟩

/-- Every terminal simplicial set is a minimal Kan complex. -/
theorem isMinimalKanComplex_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) :
    IsMinimalKanComplex T := by
  rw [isMinimalKanComplex_iff_isMinimalFibration_isTerminal_from hT]
  have : hT.from T = 𝟙 T := hT.hom_ext _ _
  rw [this]
  infer_instance

/-- The standard `0`-simplex `Δ[0]` is a minimal Kan complex. -/
instance instIsMinimalKanComplexStdSimplexZero : IsMinimalKanComplex (Δ[0] : SSet.{u}) :=
  isMinimalKanComplex_of_isTerminal stdSimplex.isTerminalObj₀

/-- The chosen terminal simplicial set `⊤_ SSet` is a minimal Kan complex. -/
instance instIsMinimalKanComplexTerminal : IsMinimalKanComplex (⊤_ SSet.{u}) :=
  isMinimalKanComplex_of_isTerminal terminalIsTerminal

/-- Minimal Kan fibrations are stable under pullback: if `IsPullback g p' p f` exhibits `p'` as a
pullback of `p` along `f`, and `p` is a minimal Kan fibration, then `p'` is a minimal Kan
fibration. -/
theorem IsMinimalFibration.of_isPullback {X' X Y' Y : SSet.{u}} {g : X' ⟶ X} {p' : X' ⟶ Y'}
    {p : X ⟶ Y} {f : Y' ⟶ Y} (sq : IsPullback g p' p f) [IsMinimalFibration p] :
    IsMinimalFibration p' := by
  have : Fibration p' := by
    have hp : J.rlp p := (modelCategoryQuillen.fibration_iff p).1 inferInstance
    rw [modelCategoryQuillen.fibration_iff]
    exact MorphismProperty.of_isPullback sq hp
  refine { eq_of_fiberwiseRelBoundaryHomotopic := fun {n σ' τ'} ⟨hbd, hp', H', h₀, h₁, hrel, hH⟩ ↦
    ?_ }
  have hg : σ' ≫ g = τ' ≫ g := by
    apply IsMinimalFibration.eq_of_fiberwiseRelBoundaryHomotopic (p := p)
    refine ⟨by simp [reassoc_of% hbd], ?_, H' ≫ g, by simp [reassoc_of% h₀],
      by simp [reassoc_of% h₁], by simp [reassoc_of% hrel], ?_⟩
    · rw [Category.assoc, Category.assoc, sq.w, reassoc_of% hp']
    · rw [Category.assoc, sq.w, reassoc_of% hH, ← sq.w, Category.assoc]
  exact sq.hom_ext hg hp'

namespace Subcomplex

/-- The restriction `A.fromPreimage p : A.preimage p ⟶ A` of `p : X ⟶ Y` over a subcomplex `A` of
`Y` fits into a pullback square with `p` and `A.ι`. -/
lemma isPullback_fromPreimage {X Y : SSet.{u}} (p : X ⟶ Y) (A : Y.Subcomplex) :
    IsPullback (A.preimage p).ι (A.fromPreimage p) p A.ι where
  w := (A.fromPreimage_ι p).symm
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Subcomplex.lift s.fst (by
      rw [← Subcomplex.image_top, Subcomplex.image_le_iff, ← Subcomplex.preimage_comp,
        s.condition, Subcomplex.preimage_comp, Subcomplex.preimage_ι]
      exact top_le_iff.2 (by ext; simp)))
    (fun s ↦ Subcomplex.lift_ι _ _)
    (fun s ↦ by
      rw [← cancel_mono A.ι, Category.assoc, A.fromPreimage_ι, Subcomplex.lift_ι_assoc,
        s.condition])
    (fun s m h₁ _ ↦ by rw [← cancel_mono (A.preimage p).ι, Subcomplex.lift_ι, h₁])⟩

/-- The restriction `A.fromPreimage p` of a minimal Kan fibration `p : X ⟶ Y` over any subcomplex
`A` of `Y` is a minimal Kan fibration. -/
instance isMinimalFibration_fromPreimage {X Y : SSet.{u}} (p : X ⟶ Y)
    [IsMinimalFibration p] (A : Y.Subcomplex) : IsMinimalFibration (A.fromPreimage p) :=
  IsMinimalFibration.of_isPullback (isPullback_fromPreimage p A)

end Subcomplex

namespace fiber

/-- The fiber `SSet.fiber p y` of a minimal Kan fibration `p : X ⟶ Y` over any vertex `y` of `Y`
is a minimal Kan complex. -/
instance isMinimalKanComplex {X Y : SSet.{u}} (p : X ⟶ Y) [IsMinimalFibration p]
    (y : Y _⦋0⦌) : IsMinimalKanComplex (fiber p y) := by
  have : IsMinimalFibration (stdSimplex.isTerminalObj₀.from (fiber p y : SSet.{u})) :=
    IsMinimalFibration.of_isPullback (isPullback p y)
  exact (isMinimalKanComplex_iff_isMinimalFibration_isTerminal_from
    stdSimplex.isTerminalObj₀).2 this

end fiber

end PullbackAndFiber

/-! ### 3. Quillen–Gabriel–Zisman Rigidity for Trivial Minimal Fibrations -/

section Rigidity

/-- Two morphisms `σ, τ : Z ⟶ X` agreeing on a subcomplex `A` of `Z` and having the same composite
with a morphism `p : X ⟶ Y` satisfying `(monomorphisms SSet).rlp p` admit a homotopy `Z ⊗ Δ[1] ⟶ X`
stationary on `A` and fiberwise over `Y`. -/
private lemma exists_relHomotopy_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) {Z : SSet.{u}} (A : Z.Subcomplex) (σ τ : Z ⟶ X)
    (hbd : A.ι ≫ σ = A.ι ≫ τ) (hστ : σ ≫ p = τ ≫ p) :
    ∃ H : Z ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = σ ∧ ι₁ ≫ H = τ ∧
        A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ σ ∧
        H ≫ p = fst _ _ ≫ σ ≫ p := by
  let A₀ := Subcomplex.range (ι₀ : Z ⟶ Z ⊗ Δ[1])
  let A₁ := Subcomplex.range (ι₁ : Z ⟶ Z ⊗ Δ[1])
  let B := Subcomplex.range (A.ι ▷ (Δ[1] : SSet.{u}))
  have hsqE := (show Subcomplex.BicartSq ⊥ A₀ A₁ (A₀ ⊔ A₁) from
    ⟨rfl, range_ι₀_inf_range_ι₁⟩).isPushout
  let φE : ((A₀ ⊔ A₁ : (Z ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ X :=
    hsqE.desc (A₀.ι ≫ fst _ _ ≫ σ) (A₁.ι ≫ fst _ _ ≫ τ) (Subcomplex.isInitialBot.hom_ext _ _)
  let φB : (B : SSet.{u}) ⟶ X := B.ι ≫ fst _ _ ≫ σ
  have h_distrib : (A₀ ⊓ B) ⊔ (A₁ ⊓ B) = (A₀ ⊔ A₁) ⊓ B := by
    ext m z
    simp only [Subfunctor.max_obj, Subfunctor.min_obj, Set.mem_union, Set.mem_inter_iff]
    tauto
  have hsq₀₁ : Subcomplex.BicartSq ⊥ (A₀ ⊓ B) (A₁ ⊓ B) ((A₀ ⊔ A₁) ⊓ B) :=
    ⟨h_distrib, eq_bot_iff.2 ((inf_le_inf inf_le_left inf_le_left).trans
      range_ι₀_inf_range_ι₁.le)⟩
  have hAB : Subcomplex.homOfLE inf_le_left ≫ φE = Subcomplex.homOfLE inf_le_right ≫ φB := by
    refine hsq₀₁.isPushout.hom_ext ?_ ?_
    · have h_inl : Subcomplex.homOfLE hsq₀₁.le₂₄ ≫ Subcomplex.homOfLE inf_le_left =
          Subcomplex.homOfLE inf_le_left ≫ Subcomplex.homOfLE le_sup_left := rfl
      rw [reassoc_of% h_inl, hsqE.inl_desc]
      simp [φB]
    · have h_inr : Subcomplex.homOfLE hsq₀₁.le₃₄ ≫ Subcomplex.homOfLE inf_le_left =
          Subcomplex.homOfLE inf_le_left ≫ Subcomplex.homOfLE le_sup_right := rfl
      rw [reassoc_of% h_inr, hsqE.inr_desc]
      have hτB : (A₁ ⊓ B).ι ≫ fst _ _ ≫ τ = (A₁ ⊓ B).ι ≫ fst _ _ ≫ σ := by
        have h_le : (A₁ ⊓ B).ι ≫ fst _ _ =
            Subcomplex.lift ((A₁ ⊓ B).ι ≫ fst _ _) (by
              rintro m _ ⟨⟨z, _, ⟨w, hw⟩⟩, rfl⟩
              change z.1 ∈ A.obj m
              have hw1 : w.1.val = z.1 := congrArg Prod.fst hw
              exact hw1 ▸ w.1.property) ≫ A.ι :=
          (Subcomplex.lift_ι _ _).symm
        rw [reassoc_of% h_le, ← hbd, ← reassoc_of% h_le]
      simp [φB, hτB]
  have hsqM := (show Subcomplex.BicartSq ((A₀ ⊔ A₁) ⊓ B) (A₀ ⊔ A₁) B ((A₀ ⊔ A₁) ⊔ B) from
    ⟨rfl, rfl⟩).isPushout
  let φ : (((A₀ ⊔ A₁) ⊔ B : (Z ⊗ Δ[1]).Subcomplex) : SSet.{u}) ⟶ X :=
    hsqM.desc φE φB hAB
  have sq : CommSq φ ((A₀ ⊔ A₁) ⊔ B).ι p (fst _ _ ≫ σ ≫ p) := by
    refine ⟨hsqM.hom_ext ?_ ?_⟩
    · rw [hsqM.inl_desc_assoc]
      exact hsqE.hom_ext (by simp [φE]) (by simp [φE, hστ])
    · rw [hsqM.inr_desc_assoc]
      simp [φB]
  have := hp _ (monomorphisms.infer_property ((A₀ ⊔ A₁) ⊔ B).ι)
  refine ⟨sq.lift, ?_, ?_, ?_, sq.fac_right⟩
  · have h₀ : ι₀ = Subcomplex.toRange ι₀ ≫ Subcomplex.homOfLE le_sup_left ≫
        Subcomplex.homOfLE le_sup_left ≫ ((A₀ ⊔ A₁) ⊔ B).ι := by simp [A₀]
    rw [h₀, Category.assoc, Category.assoc, Category.assoc, sq.fac_left]
    simp [φ, hsqM.inl_desc, φE, hsqE.inl_desc, A₀]
  · have h₁ : ι₁ = Subcomplex.toRange ι₁ ≫ Subcomplex.homOfLE le_sup_right ≫
        Subcomplex.homOfLE le_sup_left ≫ ((A₀ ⊔ A₁) ⊔ B).ι := by simp [A₁]
    rw [h₁, Category.assoc, Category.assoc, Category.assoc, sq.fac_left]
    simp [φ, hsqM.inl_desc, φE, hsqE.inr_desc, A₁]
  · have hB : A.ι ▷ Δ[1] = Subcomplex.toRange (A.ι ▷ Δ[1]) ≫
        Subcomplex.homOfLE le_sup_right ≫ ((A₀ ⊔ A₁) ⊔ B).ι := by simp [B]
    rw [hB, Category.assoc, Category.assoc, sq.fac_left]
    simp [φ, hsqM.inr_desc, φB, B]

/-- **Quillen–Gabriel–Zisman Rigidity**: a minimal Kan fibration that has the right lifting
property with respect to all monomorphisms in `SSet` is an isomorphism. -/
theorem isIso_of_isMinimalFibration_of_rlp_monomorphisms {X Y : SSet.{u}} (p : X ⟶ Y)
    [IsMinimalFibration p] (hp : (monomorphisms SSet.{u}).rlp p) : IsIso p := by
  have hsplit : IsSplitEpi p := isSplitEpi_of_rlp_monomorphisms hp
  suffices h_inj : ∀ n : ℕ, Function.Injective (p.app (Opposite.op ⦋n⦌)) by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Δ
    induction Δ using Opposite.rec with | op d =>
    induction d using SimplexCategory.rec with | _ n =>
    rw [isIso_iff_bijective]
    refine ⟨h_inj n, fun y ↦ ⟨(section_ p).app _ y, ?_⟩⟩
    exact congr($(IsSplitEpi.id p).app _ y)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x x' hxx'
    let σ : Δ[n] ⟶ X := yonedaEquiv.symm x
    let τ : Δ[n] ⟶ X := yonedaEquiv.symm x'
    have hστ : σ ≫ p = τ ≫ p := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hxx'
    have hbd : ∂Δ[n].ι ≫ σ = ∂Δ[n].ι ≫ τ := by
      obtain _ | m := n
      · exact boundary.hom_ext₀
      · refine boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_
        apply ih m (Nat.lt_succ_self m)
        have hface : (boundary.ι j ≫ ∂Δ[m + 1].ι ≫ σ) ≫ p =
            (boundary.ι j ≫ ∂Δ[m + 1].ι ≫ τ) ≫ p := by
          simp only [Category.assoc, hστ]
        simpa only [yonedaEquiv_comp] using congrArg yonedaEquiv hface
    obtain ⟨H, h₀, h₁, hrel, hH⟩ := exists_relHomotopy_of_rlp_monomorphisms hp ∂Δ[n] σ τ hbd hστ
    have h_eq : σ = τ :=
      IsMinimalFibration.eq_of_fiberwiseRelBoundaryHomotopic ⟨hbd, hστ, H, h₀, h₁, hrel, hH⟩
    exact yonedaEquiv.symm.injective h_eq

/-- A minimal Kan fibration admitting a fiberwise Dold `SSet.Shrinking` is an isomorphism. -/
theorem isIso_of_isMinimalFibration_of_shrinking {X Y : SSet.{u}} (p : X ⟶ Y)
    [IsMinimalFibration p] (h : Shrinking p) : IsIso p :=
  isIso_of_isMinimalFibration_of_rlp_monomorphisms p h.rlp_monomorphisms

/-- For a minimal Kan fibration `p : X ⟶ Y`, `p` is an isomorphism if and only if `p` has the right
lifting property with respect to all monomorphisms in `SSet`. -/
theorem isIso_iff_rlp_monomorphisms_of_isMinimalFibration {X Y : SSet.{u}} (p : X ⟶ Y)
    [IsMinimalFibration p] : IsIso p ↔ (monomorphisms SSet.{u}).rlp p :=
  ⟨fun _ ↦ rlp_of_isIso _ p, isIso_of_isMinimalFibration_of_rlp_monomorphisms p⟩

end Rigidity

/-! ### 4. Contractible Rigidity and Unique Homotopy Representatives -/

section HomotopyRigidity

variable {X : SSet.{u}}

/-- A minimal Kan complex `X` is weakly contractible if and only if `p : X ⟶ Δ[0]` is an
isomorphism. -/
theorem isWeaklyContractible_iff_isIso_to_stdSimplex_zero [IsMinimalKanComplex X]
    (p : X ⟶ Δ[0]) : IsWeaklyContractible X ↔ IsIso p := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ IsWeaklyContractible.of_iso (asIso p).symm⟩
  have : IsMinimalFibration p :=
    (isMinimalKanComplex_iff_isMinimalFibration_to_stdSimplex_zero p).1 ‹_›
  have hp_whe : IsWeakHomotopyEquivalence p :=
    (isWeaklyContractible_iff_isWeakHomotopyEquivalence p).1 ‹_›
  obtain ⟨s, ⟨H⟩, -⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse p).1 hp_whe
  have sh : Shrinking p :=
    { section_ := s
      section_comp := stdSimplex.isTerminalObj₀.hom_ext _ _
      homotopy := H
      homotopy_h_comp := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  exact isIso_of_isMinimalFibration_of_shrinking p sh

/-- A minimal Kan complex `X` is weakly contractible if and only if `X` is terminal in `SSet`. -/
theorem isWeaklyContractible_iff_nonempty_isTerminal [IsMinimalKanComplex X] :
    IsWeaklyContractible X ↔ Nonempty (IsTerminal X) := by
  let p : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
  rw [isWeaklyContractible_iff_isIso_to_stdSimplex_zero p]
  refine ⟨fun _ ↦ ⟨IsTerminal.ofIso stdSimplex.isTerminalObj₀ (asIso p).symm⟩,
    fun ⟨hX⟩ ↦ ⟨hX.from Δ[0], hX.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

/-- In a minimal Kan complex `X`, the canonical connected-component quotient map
`π₀.mk : X _⦋0⦌ → π₀ X` is bijective: every connected component contains a unique vertex. -/
theorem bijective_π₀_mk [IsMinimalKanComplex X] :
    Function.Bijective (π₀.mk : X _⦋0⦌ → π₀ X) := by
  refine ⟨fun x y hxy ↦ ?_, π₀.mk_surjective⟩
  obtain ⟨e⟩ := (π₀.mk_eq_mk_iff_nonempty_edge x y).1 hxy
  let H : Δ[0] ⊗ Δ[1] ⟶ X := snd _ _ ≫ yonedaEquiv.symm e.edge
  have h₀ : ι₀ ≫ H = yonedaEquiv.symm x := by
    apply yonedaEquiv.injective
    have hd1 : ι₀ ≫ snd (Δ[0] : SSet.{u}) Δ[1] = stdSimplex.δ 1 := by
      apply yonedaEquiv.injective
      ext k
      fin_cases k
      rfl
    rw [← Category.assoc, hd1, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have h₁ : ι₁ ≫ H = yonedaEquiv.symm y := by
    apply yonedaEquiv.injective
    have hd0 : ι₁ ≫ snd (Δ[0] : SSet.{u}) Δ[1] = stdSimplex.δ 0 := by
      apply yonedaEquiv.injective
      ext k
      fin_cases k
      rfl
    rw [← Category.assoc, hd0, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  have h_eq : (yonedaEquiv.symm x : Δ[0] ⟶ X) = yonedaEquiv.symm y :=
    IsMinimalKanComplex.eq_of_relBoundary_homotopy boundary.hom_ext₀ H h₀ h₁
      (by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx)
  exact yonedaEquiv.symm.injective h_eq

/-- For a minimal Kan complex `X`, the explicit equivalence `X _⦋0⦌ ≃ π₀ X` between vertices and
connected components. -/
noncomputable def π₀EquivOfIsMinimalKanComplex (X : SSet.{u}) [IsMinimalKanComplex X] :
    X _⦋0⦌ ≃ π₀ X where
  toFun := π₀.mk
  invFun := π₀.lift id fun _ _ e ↦ bijective_π₀_mk.1 (π₀.sound e)
  left_inv _ := rfl
  right_inv c := by
    induction c using π₀.rec with
    | mk x => rfl

/-- Forward evaluation of `π₀EquivOfIsMinimalKanComplex X` on a vertex `x`. -/
@[simp, grind =]
lemma π₀EquivOfIsMinimalKanComplex_apply [IsMinimalKanComplex X] (x : X _⦋0⦌) :
    π₀EquivOfIsMinimalKanComplex X x = π₀.mk x := by
  rfl

/-- Inverse evaluation of `(π₀EquivOfIsMinimalKanComplex X).symm` on `π₀.mk x` recovers `x`. -/
@[simp, grind =]
lemma π₀EquivOfIsMinimalKanComplex_symm_mk [IsMinimalKanComplex X] (x : X _⦋0⦌) :
    (π₀EquivOfIsMinimalKanComplex X).symm (π₀.mk x) = x := by
  rfl

/-- In a minimal Kan complex `X`, two pointed `n`-simplices `p, q : X.PtSimplex n x` (for any
`n : ℕ`, including `n = 0`) are homotopic relative to `∂Δ[n]` if and only if `p = q`. -/
@[simp, grind =]
theorem PtSimplex.nonempty_homotopy_iff_eq [IsMinimalKanComplex X] {n : ℕ} {x : X _⦋0⦌}
    (p q : X.PtSimplex n x) : Nonempty (p.Homotopy q) ↔ p = q :=
  ⟨fun ⟨H⟩ ↦ RelativeMorphism.Homotopy.eq_of_isMinimalKanComplex H, fun h ↦ ⟨.ofEq h⟩⟩

namespace KanComplex

/-- In a minimal Kan complex `X`, the explicit equivalence `X.PtSimplex n x ≃ π n X x` identifying
pointed `n`-simplices with elements of the `n`th homotopy set/group for every `n : ℕ`. -/
def πEquivPtSimplex (n : ℕ) (X : SSet.{u}) [IsMinimalKanComplex X] (x : X _⦋0⦌) :
    X.PtSimplex n x ≃ π n X x where
  toFun := π.mk
  invFun := π.lift id fun _ _ h ↦ RelativeMorphism.Homotopy.eq_of_isMinimalKanComplex h
  left_inv p := π.lift_mk id _ p
  right_inv a := by
    induction a using π.rec with
    | mk p => rw [π.lift_mk]; rfl

/-- Forward evaluation of `πEquivPtSimplex n X x` on a pointed simplex `p`. -/
@[simp, grind =]
lemma πEquivPtSimplex_apply [IsMinimalKanComplex X] (n : ℕ) (x : X _⦋0⦌)
    (p : X.PtSimplex n x) :
    πEquivPtSimplex n X x p = π.mk p := by
  rfl

/-- Inverse evaluation of `(πEquivPtSimplex n X x).symm` on `π.mk p` recovers `p`. -/
@[simp, grind =]
lemma πEquivPtSimplex_symm_apply_mk [IsMinimalKanComplex X] (n : ℕ) (x : X _⦋0⦌)
    (p : X.PtSimplex n x) :
    (πEquivPtSimplex n X x).symm (π.mk p) = p := by
  exact π.lift_mk id _ p

/-- In a minimal Kan complex `X`, the quotient map `π.mk : X.PtSimplex n x → π n X x` is bijective
for every vertex `x` and every degree `n : ℕ`. -/
theorem bijective_π_mk [IsMinimalKanComplex X] (n : ℕ) (x : X _⦋0⦌) :
    Function.Bijective (π.mk : X.PtSimplex n x → π n X x) :=
  (πEquivPtSimplex n X x).bijective

end KanComplex

end HomotopyRigidity

end SSet

/-! ### 5. Characterization of Minimal Groupoid Nerves and Nontrivial Witnesses -/

namespace CategoryTheory.nerve

open SSet

section GroupoidCharacterization

variable {C : Type u} [Category.{v} C]

private lemma homEquiv_ofEq {x y x' y' : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y)
    (hx : x = x') (hy : y = y') :
    homEquiv (e.ofEq hx hy) =
      eqToHom (congrArg nerveEquiv hx.symm) ≫ homEquiv e ≫ eqToHom (congrArg nerveEquiv hy) := by
  subst hx hy
  have he : e.ofEq rfl rfl = e := Edge.ext (Edge.ofEq_edge e rfl rfl)
  simp [he]

/-- **Skeletal Characterization of Minimal Groupoid Nerves**: for a groupoid `C`, the nerve
`nerve C` is a minimal Kan complex if and only if `C` is skeletal (`Skeletal C`). -/
theorem isMinimalKanComplex_iff_skeletal [IsGroupoid C] :
    IsMinimalKanComplex (nerve C) ↔ Skeletal C := by
  refine ⟨fun _ x y ⟨e⟩ ↦ ?_, fun hC ↦ { eq_of_relBoundary_homotopy := ?_ }⟩
  · have hmk : π₀.mk (X := nerve C) (nerveEquiv.symm x) =
        π₀.mk (X := nerve C) (nerveEquiv.symm y) :=
      π₀.sound (edgeMk e.hom)
    exact nerveEquiv.symm.injective (bijective_π₀_mk.1 hmk)
  · intro n σ τ hbd H h₀ h₁ hrel
    obtain _ | _ | _ | m := n
    · -- Case `n = 0`: `H` traces an isomorphism between `σ(0)` and `τ(0)` in `C`.
      apply SSet.yonedaEquiv.injective
      let H' := SSet.Homotopy.mk' H h₀ h₁
      let v₀ : Δ[0] _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
      let e := Edge.ofSimplicialObjectHomotopy H'.toSimplicialObjectHomotopy v₀
      have hf : IsIso (homEquiv e) := IsGroupoid.all_isIso _
      have h_eq : nerveEquiv (σ.app _ v₀) = nerveEquiv (τ.app _ v₀) :=
        hC ⟨asIso (homEquiv e)⟩
      rw [stdSimplex.yonedaEquiv_eq_app_id, stdSimplex.yonedaEquiv_eq_app_id]
      exact nerveEquiv.injective h_eq
    · -- Case `n = 1`: vertical edges of `H` are identities by stationarity on `∂Δ[1]`.
      apply SSet.yonedaEquiv.injective
      let H' := SSet.Homotopy.mk' H h₀ h₁
      let u := Edge.mk' (SSet.yonedaEquiv (𝟙 Δ[1]))
      have h₁_tri := homEquiv_comp
        (Edge.CompStruct.ofSimplicialObjectHomotopy H'.toSimplicialObjectHomotopy u)
      have h₂_tri := homEquiv_comp
        (Edge.CompStruct.ofSimplicialObjectHomotopy' H'.toSimplicialObjectHomotopy u)
      have hv_eq (v : Δ[1] _⦋0⦌) : σ.app _ v = τ.app _ v := by
        have hv_mem : v ∈ (∂Δ[1]).obj _ := by
          rw [boundary_obj_eq_univ 0 1]
          exact Set.mem_univ v
        exact congrArg (fun f : (∂Δ[1] : SSet) ⟶ nerve C ↦ f.app _ ⟨v, hv_mem⟩) hbd
      have hv_vert (v : Δ[1] _⦋0⦌) :
          (Edge.ofSimplicialObjectHomotopy H'.toSimplicialObjectHomotopy v).edge =
            (Edge.id (σ.app _ v)).edge := by
        have hv_mem : v ∈ (∂Δ[1]).obj _ := by
          rw [boundary_obj_eq_univ 0 1]
          exact Set.mem_univ v
        let w : ((∂Δ[1] : SSet) ⊗ Δ[1]) _⦋1⦌ :=
          ((∂Δ[1] : SSet).σ 0 ⟨v, hv_mem⟩, stdSimplex.objMk₁ 1)
        have hw := congrArg (fun f : (∂Δ[1] : SSet) ⊗ Δ[1] ⟶ nerve C ↦ f.app _ w) hrel
        have h_lhs : ((∂Δ[1].ι ▷ Δ[1] ≫ H).app _ w) =
            (Edge.ofSimplicialObjectHomotopy H'.toSimplicialObjectHomotopy v).edge := rfl
        have h_rhs : ((fst _ _ ≫ ∂Δ[1].ι ≫ σ).app _ w) = (Edge.id (σ.app _ v)).edge :=
          SSet.σ_naturality_apply σ 0 v
        exact h_lhs.symm.trans (hw.trans h_rhs)
      have hv_hom (v : Δ[1] _⦋0⦌) :
          homEquiv (Edge.ofSimplicialObjectHomotopy H'.toSimplicialObjectHomotopy v) =
            eqToHom (congrArg nerveEquiv (hv_eq v)) := by
        have hed : Edge.ofSimplicialObjectHomotopy H'.toSimplicialObjectHomotopy v =
            (Edge.id (σ.app _ v)).ofEq rfl (hv_eq v) := Edge.ext (hv_vert v)
        rw [hed, homEquiv_ofEq (Edge.id (σ.app _ v)) rfl (hv_eq v), homEquiv_id (σ.app _ v)]
        simp
      rw [hv_hom] at h₁_tri
      rw [hv_hom] at h₂_tri
      have h_u_eq : (u.map σ).ofEq (hv_eq _) (hv_eq _) = u.map τ := by
        apply homEquiv.injective
        rw [homEquiv_ofEq (u.map σ) (hv_eq _) (hv_eq _),
          h₁_tri, ← h₂_tri, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      have h_edge_eq : (u.map σ).edge = (u.map τ).edge :=
        (Edge.ofEq_edge (u.map σ) (hv_eq _) (hv_eq _)).symm.trans (congrArg Edge.edge h_u_eq)
      rw [stdSimplex.yonedaEquiv_eq_app_id, stdSimplex.yonedaEquiv_eq_app_id]
      exact h_edge_eq
    · -- Case `n = 2`: `2`-simplices of `nerve C` are determined by faces `d₀` and `d₂`.
      apply SSet.yonedaEquiv.injective
      obtain ⟨_, _, _, f₁, f₂, hσ⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv σ)
      obtain ⟨_, _, _, g₁, g₂, hτ⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv τ)
      have hd₀ := congrArg SSet.yonedaEquiv (boundary.ι 0 ≫= hbd)
      have hd₂ := congrArg SSet.yonedaEquiv (boundary.ι 2 ≫= hbd)
      simp only [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, hσ, hτ,
        δ₀_mk₂_eq, δ₂_mk₂_eq] at hd₀ hd₂
      rw [hσ, hτ]
      exact ComposableArrows.ext₂_of_arrow
        (ComposableArrows.mk₁_eq_mk₁_iff.1 hd₂)
        (ComposableArrows.mk₁_eq_mk₁_iff.1 hd₀)
    · -- Case `n ≥ 3`: `nerve C` is `2`-coskeletal and `∂Δ[m + 3]` agrees with `Δ[m + 3]` up to `2`.
      let L := (SimplexCategory.Truncated.inclusion 2).op
      refine (nerve C).hom_ext_of_isRightKanExtension (𝟙 (L ⋙ nerve C)) _ _ ?_
      have : IsIso (Functor.whiskerLeft L (∂Δ[m + 3] : (Δ[m + 3] : SSet).Subcomplex).ι) := by
        rw [NatTrans.isIso_iff_isIso_app]
        rintro ⟨⟨d⟩, hd⟩
        rw [isIso_iff_bijective]
        refine ⟨fun x y h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
        change x ∈ (∂Δ[m + 3]).obj (Opposite.op ⦋d⦌)
        rw [boundary_obj_eq_univ d (m + 3) (by simp at hd; omega)]
        exact Set.mem_univ x
      simp only [Category.comp_id]
      rw [← cancel_epi (Functor.whiskerLeft L ∂Δ[m + 3].ι), ← Functor.whiskerLeft_comp,
        ← Functor.whiskerLeft_comp, hbd]

end GroupoidCharacterization

section SingleObjWitness

/-- Group structure on `KanComplex.π (n + 1) (nerve C) (ComposableArrows.mk₀ x)` for a groupoid
`C`, bridging the definitional equality `ComposableArrows C 0 = (nerve C) _⦋0⦌` at `reducible`
transparency. -/
noncomputable instance instGroupNerveπ {C : Type u} [Category.{v} C] [IsGroupoid C] (x : C)
    (n : ℕ) : Group (KanComplex.π (n + 1) (nerve C) (ComposableArrows.mk₀ x)) :=
  KanComplex.π.group (X := nerve C) (x := (ComposableArrows.mk₀ x : (nerve C) _⦋0⦌))

/-- For any group `G`, the classifying simplicial set `nerve (SingleObj G)` is a minimal Kan
complex because `SingleObj G` has a unique object and is therefore skeletal. -/
instance instIsMinimalKanComplexSingleObj (G : Type u) [Group G] :
    IsMinimalKanComplex (nerve (SingleObj G)) :=
  isMinimalKanComplex_iff_skeletal.2 fun _ _ _ ↦ Subsingleton.elim _ _

/-- Equivalence between `1`-simplices of `nerve (SingleObj M)` and elements of `M`. -/
def singleObjSimplex₁Equiv (M : Type u) [Monoid M] :
    (nerve (SingleObj M)) _⦋1⦌ ≃ M where
  toFun := edgeElem
  invFun g := (edgeMk (x := SingleObj.star M) (y := SingleObj.star M) g).edge
  left_inv s := ComposableArrows.mk₁_hom s
  right_inv _ := rfl

/-- Forward evaluation of `singleObjSimplex₁Equiv M` extracts `edgeElem s`. -/
@[simp, grind =]
lemma singleObjSimplex₁Equiv_apply (M : Type u) [Monoid M]
    (s : (nerve (SingleObj M)) _⦋1⦌) :
    singleObjSimplex₁Equiv M s = edgeElem s := by
  rfl

/-- Inverse evaluation of `(singleObjSimplex₁Equiv M).symm` constructs the edge determined by `g`.
-/
@[simp, grind =]
lemma singleObjSimplex₁Equiv_symm_apply (M : Type u) [Monoid M] (g : M) :
    (singleObjSimplex₁Equiv M).symm g =
      (edgeMk (x := SingleObj.star M) (y := SingleObj.star M) g).edge := by
  rfl

/-- For any nontrivial monoid `M` (such as `Multiplicative ℤ`), `nerve (SingleObj M)` has
nontrivial `1`-simplices. -/
instance instNontrivialSingleObjOne (M : Type u) [Monoid M] [Nontrivial M] :
    Nontrivial ((nerve (SingleObj M)) _⦋1⦌) :=
  (singleObjSimplex₁Equiv M).nontrivial

/-- Equivalence between pointed `1`-simplices of `nerve (SingleObj M)` at its unique vertex and
elements of `M`. -/
noncomputable def singleObjPtSimplex₁Equiv (M : Type u) [Monoid M] :
    (nerve (SingleObj M)).PtSimplex 1 (ComposableArrows.mk₀ (SingleObj.star M)) ≃ M where
  toFun p := edgeElem (SSet.yonedaEquiv p.map)
  invFun g :=
    { map := SSet.yonedaEquiv.symm (edgeMk (x := SingleObj.star M) (y := SingleObj.star M) g).edge
      comm := by
        refine boundary.hom_ext fun j ↦ ?_
        apply SSet.yonedaEquiv.injective
        rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl }
  left_inv p := by
    ext : 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ComposableArrows.mk₁_hom (SSet.yonedaEquiv p.map)
  right_inv g := by
    change edgeElem (SSet.yonedaEquiv (SSet.yonedaEquiv.symm _)) = g
    rw [Equiv.apply_symm_apply]
    rfl

/-- Forward evaluation of `singleObjPtSimplex₁Equiv M` extracts `edgeElem (SSet.yonedaEquiv p.map)`.
-/
@[simp, grind =]
lemma singleObjPtSimplex₁Equiv_apply (M : Type u) [Monoid M]
    (p : (nerve (SingleObj M)).PtSimplex 1 (ComposableArrows.mk₀ (SingleObj.star M))) :
    singleObjPtSimplex₁Equiv M p = edgeElem (SSet.yonedaEquiv p.map) := by
  rfl

/-- Underlying morphism of the pointed `1`-simplex `(singleObjPtSimplex₁Equiv M).symm g`. -/
@[simp, grind =]
lemma singleObjPtSimplex₁Equiv_symm_apply_map (M : Type u) [Monoid M] (g : M) :
    ((singleObjPtSimplex₁Equiv M).symm g).map =
      SSet.yonedaEquiv.symm (edgeMk (x := SingleObj.star M) (y := SingleObj.star M) g).edge := by
  rfl

private lemma singleObjPtSimplex₁Equiv_of_mulStruct {G : Type u} [Group G]
    {p q pq : (nerve (SingleObj G)).PtSimplex 1 (ComposableArrows.mk₀ (SingleObj.star G))}
    (h : PtSimplex.MulStruct p q pq (Fin.last 0)) :
    singleObjPtSimplex₁Equiv G pq =
      singleObjPtSimplex₁Equiv G q * singleObjPtSimplex₁Equiv G p := by
  have h1 := edgeElem_app_δ_one h.map (SSet.yonedaEquiv (𝟙 Δ[2]))
  have hface (i : Fin 3) {g : Δ[1] ⟶ nerve (SingleObj G)} (hi : stdSimplex.δ i ≫ h.map = g) :
      h.map.app _ (Δ[2].δ i (SSet.yonedaEquiv (𝟙 Δ[2]))) = SSet.yonedaEquiv g := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, ← SSet.yonedaEquiv_comp, hi]
  rw [hface 0 h.δ_castSucc_castSucc_map, hface 1 h.δ_succ_castSucc_map,
    hface 2 h.δ_succ_succ_map] at h1
  exact h1

/-- Explicit group isomorphism `π₁(nerve (SingleObj G), *) ≃* Gᵐᵒᵖ` for any group `G` (since
categorical composition in `SingleObj G` is `f ≫ g = g * f`). -/
noncomputable def singleObjπ₁MulEquivMulOpposite (G : Type u) [Group G] :
    KanComplex.π 1 (nerve (SingleObj G)) (ComposableArrows.mk₀ (SingleObj.star G)) ≃* Gᵐᵒᵖ :=
  let x₀ : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  { __ := (KanComplex.πEquivPtSimplex 1 (nerve (SingleObj G)) x₀).symm.trans
      ((singleObjPtSimplex₁Equiv G).trans MulOpposite.opEquiv)
    map_mul' a b := by
      induction a using KanComplex.π.rec with | mk p =>
      induction b using KanComplex.π.rec with | mk q =>
      obtain ⟨pq, ⟨h⟩⟩ := PtSimplex.MulStruct.nonempty p q (Fin.last 0)
      have hmul : KanComplex.π.mk p * KanComplex.π.mk q = KanComplex.π.mk pq := h.mul_eq
      rw [hmul]
      change MulOpposite.op (singleObjPtSimplex₁Equiv G
        ((KanComplex.πEquivPtSimplex 1 (nerve (SingleObj G)) x₀).symm (KanComplex.π.mk pq))) =
        MulOpposite.op (singleObjPtSimplex₁Equiv G
          ((KanComplex.πEquivPtSimplex 1 (nerve (SingleObj G)) x₀).symm (KanComplex.π.mk p))) *
        MulOpposite.op (singleObjPtSimplex₁Equiv G
          ((KanComplex.πEquivPtSimplex 1 (nerve (SingleObj G)) x₀).symm (KanComplex.π.mk q)))
      rw [KanComplex.πEquivPtSimplex_symm_apply_mk, KanComplex.πEquivPtSimplex_symm_apply_mk,
        KanComplex.πEquivPtSimplex_symm_apply_mk, ← MulOpposite.op_mul,
        singleObjPtSimplex₁Equiv_of_mulStruct h] }

/-- Evaluation of `singleObjπ₁MulEquivMulOpposite G` on a loop class `KanComplex.π.mk p`. -/
@[simp, grind =]
lemma singleObjπ₁MulEquivMulOpposite_mk (G : Type u) [Group G]
    (p : (nerve (SingleObj G)).PtSimplex 1 (ComposableArrows.mk₀ (SingleObj.star G))) :
    singleObjπ₁MulEquivMulOpposite G (KanComplex.π.mk p) =
      MulOpposite.op (edgeElem (SSet.yonedaEquiv p.map)) := by
  let x₀ : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)
  change MulOpposite.op (singleObjPtSimplex₁Equiv G
    ((KanComplex.πEquivPtSimplex 1 (nerve (SingleObj G)) x₀).symm (KanComplex.π.mk p))) = _
  rw [KanComplex.πEquivPtSimplex_symm_apply_mk, singleObjPtSimplex₁Equiv_apply]

/-- Evaluation of `(singleObjπ₁MulEquivMulOpposite G).symm` on `g : Gᵐᵒᵖ`. -/
@[simp, grind =]
lemma singleObjπ₁MulEquivMulOpposite_symm_apply (G : Type u) [Group G] (g : Gᵐᵒᵖ) :
    (singleObjπ₁MulEquivMulOpposite G).symm g =
      KanComplex.π.mk ((singleObjPtSimplex₁Equiv G).symm (MulOpposite.unop g)) := by
  rfl

/-- Explicit group isomorphism `π₁(nerve (SingleObj G), *) ≃* G` for any commutative group `G`. -/
noncomputable def singleObjπ₁MulEquiv (G : Type u) [CommGroup G] :
    KanComplex.π 1 (nerve (SingleObj G)) (ComposableArrows.mk₀ (SingleObj.star G)) ≃* G :=
  (singleObjπ₁MulEquivMulOpposite G).trans MulOpposite.opMulEquiv.symm

/-- Evaluation of `singleObjπ₁MulEquiv G` on a loop class `KanComplex.π.mk p`. -/
@[simp, grind =]
lemma singleObjπ₁MulEquiv_mk (G : Type u) [CommGroup G]
    (p : (nerve (SingleObj G)).PtSimplex 1 (ComposableArrows.mk₀ (SingleObj.star G))) :
    singleObjπ₁MulEquiv G (KanComplex.π.mk p) = edgeElem (SSet.yonedaEquiv p.map) := by
  change MulOpposite.opMulEquiv.symm (singleObjπ₁MulEquivMulOpposite G (KanComplex.π.mk p)) = _
  rw [singleObjπ₁MulEquivMulOpposite_mk]
  rfl

/-- Evaluation of `(singleObjπ₁MulEquiv G).symm` on `g : G`. -/
@[simp, grind =]
lemma singleObjπ₁MulEquiv_symm_apply (G : Type u) [CommGroup G] (g : G) :
    (singleObjπ₁MulEquiv G).symm g =
      KanComplex.π.mk ((singleObjPtSimplex₁Equiv G).symm g) := by
  rfl

/-- Explicit group isomorphism `π₁(Bℤ, *) ≃* Multiplicative ℤ` for the minimal Kan complex
`nerve (SingleObj (Multiplicative ℤ))`, which has nontrivial `1`-simplices. -/
noncomputable def singleObjMultiplicativeIntπ₁MulEquiv :
    KanComplex.π 1 (nerve (SingleObj (Multiplicative ℤ)))
      (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))) ≃* Multiplicative ℤ :=
  singleObjπ₁MulEquiv (Multiplicative ℤ)

/-- Evaluation of `singleObjMultiplicativeIntπ₁MulEquiv` on a loop class `KanComplex.π.mk p`. -/
@[simp, grind =]
lemma singleObjMultiplicativeIntπ₁MulEquiv_mk
    (p : (nerve (SingleObj (Multiplicative ℤ))).PtSimplex 1
      (ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ)))) :
    singleObjMultiplicativeIntπ₁MulEquiv (KanComplex.π.mk p) =
      edgeElem (SSet.yonedaEquiv p.map) :=
  singleObjπ₁MulEquiv_mk (Multiplicative ℤ) p

/-- Evaluation of `singleObjMultiplicativeIntπ₁MulEquiv.symm` on `g : Multiplicative ℤ`. -/
@[simp, grind =]
lemma singleObjMultiplicativeIntπ₁MulEquiv_symm_apply (g : Multiplicative ℤ) :
    singleObjMultiplicativeIntπ₁MulEquiv.symm g =
      KanComplex.π.mk ((singleObjPtSimplex₁Equiv (Multiplicative ℤ)).symm g) := by
  rfl

end SingleObjWitness

section CodiscreteWitness

/-- For any nontrivial type `X`, every simplex degree `(nerve (Codiscrete X)) _⦋n⦌` is nontrivial.
In particular, `(nerve (Codiscrete Bool)) _⦋0⦌` and `(nerve (Codiscrete Bool)) _⦋1⦌` are
nontrivial, while `nerve (Codiscrete Bool)` is a Kan complex. -/
instance instNontrivialCodiscrete {X : Type u} [Nontrivial X] (n : ℕ) :
    Nontrivial ((nerve (Codiscrete X)) _⦋n⦌) :=
  (Codiscrete.equivFun (X := X) (n := n)).nontrivial

/-- For any nontrivial type `X`, the Kan complex `nerve (Codiscrete X)` is not a minimal Kan
complex because `Codiscrete X` has a unique isomorphism between any two distinct objects. -/
theorem not_isMinimalKanComplex_codiscrete (X : Type u) [Nontrivial X] :
    ¬ IsMinimalKanComplex (nerve (Codiscrete X)) := by
  rw [isMinimalKanComplex_iff_skeletal]
  intro hskel
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (congrArg Codiscrete.as (hskel ⟨Codiscrete.iso ⟨x⟩ ⟨y⟩⟩))

/-- The nerve `nerve (Codiscrete Bool)` is a Kan complex with nontrivial `0`-simplices and
`1`-simplices that is not a minimal Kan complex. -/
theorem not_isMinimalKanComplex_codiscrete_bool :
    ¬ IsMinimalKanComplex (nerve (Codiscrete Bool)) :=
  not_isMinimalKanComplex_codiscrete Bool

/-- Explicit negative witness summary: `nerve (Codiscrete Bool)` has nontrivial `0`-simplices and
`1`-simplices, is a Kan complex, and is not a minimal Kan complex. -/
theorem kanComplex_and_not_isMinimalKanComplex_codiscrete_bool :
    Nontrivial ((nerve (Codiscrete Bool)) _⦋0⦌) ∧
      Nontrivial ((nerve (Codiscrete Bool)) _⦋1⦌) ∧
      KanComplex (nerve (Codiscrete Bool)) ∧
      ¬ IsMinimalKanComplex (nerve (Codiscrete Bool)) :=
  ⟨inferInstance, inferInstance, inferInstance, not_isMinimalKanComplex_codiscrete_bool⟩

end CodiscreteWitness

end CategoryTheory.nerve
