module

public import PaperLib.Topology.UniformSpace.AdherenceDuality
public import PaperLib.Topology.UniformSpace.LimitModification
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Convergence Approach Spaces, Pre-Approach Spaces, and Approach Spaces

This module develops the foundational theory of convergence approach spaces
(`Topology.ConvergenceApproachSpace`), pseudo-approach spaces (`PsAp`), pre-approach spaces
(`PrAp`), and approach spaces (`Ap`) valued in the unit-interval quantale $([0, 1], \cdot)$,
together with contractions, the concrete category `CategoryTheory.CapCat`, initial structures
`induced`, adherence operators `adhFilter` and `adhSet`, and the coreflective and reflective
convergence operators $c(\lambda)$ and $r(\lambda)$.

## Main declarations

- `Topology.ConvergenceApproachSpace`, `Topology.ConvergenceApproachSpace.ext`,
  `Topology.ConvergenceApproachSpace.limit`, `Topology.ConvergenceApproachSpace.limit_pure_self`,
  `Topology.ConvergenceApproachSpace.limit_bot`, `Topology.ConvergenceApproachSpace.limit_anti`:
  convergence approach spaces.
- `Topology.ConvergenceApproachSpace.IsContraction`,
  `Topology.ConvergenceApproachSpace.Contraction`, `CategoryTheory.CapCat`: contractions and the
  concrete category of convergence approach spaces.
- `Topology.ConvergenceApproachSpace.induced`, `Topology.ConvergenceApproachSpace.induced_limit`,
  `Topology.ConvergenceApproachSpace.isContraction_induced_apply`,
  `Topology.ConvergenceApproachSpace.isContraction_induced_iff`: initial structures and universal
  property.
- `Topology.ConvergenceApproachSpace.adhFilter`, `Topology.ConvergenceApproachSpace.adhSet`,
  `Topology.ConvergenceApproachSpace.adhFilter_eq_iSup_neBot`,
  `Topology.ConvergenceApproachSpace.adhFilter_eq_iSup_le`,
  `Topology.ConvergenceApproachSpace.adhSet_eq_iSup_grill`,
  `Topology.ConvergenceApproachSpace.adhSet_eq_iSup_ultrafilter`,
  `Topology.ConvergenceApproachSpace.adhFilter_ultrafilter`: filter and subset adherence functions.
- `Topology.ConvergenceApproachSpace.IsFiniteDepth`,
  `Topology.ConvergenceApproachSpace.IsPseudoApproachSpace`,
  `Topology.ConvergenceApproachSpace.IsPreApproachSpace`,
  `Topology.ConvergenceApproachSpace.adhLevel`,
  `Topology.ConvergenceApproachSpace.IsApproachSpace`,
  `Topology.ConvergenceApproachSpace.instIsPseudoApproachSpaceOfIsPreApproachSpace`,
  `Topology.ConvergenceApproachSpace.instIsFiniteDepthOfIsPseudoApproachSpace`: hierarchy of
  approach properties.
- `Topology.ConvergenceApproachSpace.coreflectLimit`,
  `Topology.ConvergenceApproachSpace.reflectLimit`,
  `Topology.ConvergenceApproachSpace.isKentSpace_coreflectLimit`,
  `Topology.ConvergenceApproachSpace.isKentSpace_reflectLimit`,
  `Topology.ConvergenceApproachSpace.coreflectConv`,
  `Topology.ConvergenceApproachSpace.reflectConv`,
  `Topology.ConvergenceApproachSpace.isPretopological_coreflectConv`,
  `Topology.ConvergenceApproachSpace.isChoquet_coreflectConv`: coreflective and reflective
  convergence spaces $c(\lambda)$ and $r(\lambda)$.

## Formalization notes

None.

## References

* Frédéric Mynard, *On (pre)-approach spaces within convergence approach spaces*,
  arXiv:2506.10951 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter

section ConvergenceApproachSpaceBasic

universe u v w

namespace Topology

/-- A *convergence approach space* (valued in the unit-interval quantale `([0, 1], *)`) is a type
`X` equipped with a convergence degree map `limit : Filter X → X → unitInterval` such that:
1. `limit (pure x) x = 1` for every `x : X` (centeredness),
2. `F ≤ G → limit G ≤ limit F` in the Mathlib filter refinement order (refinement monotonicity). -/
class ConvergenceApproachSpace (X : Type u) where
  /-- Convergence degree `λ(F)(x) ∈ [0, 1]` of filter `F` at point `x`. -/
  limit : Filter X → X → unitInterval
  /-- Centeredness: `λ(pure x)(x) = 1`. -/
  pure_limit : ∀ x : X, limit (pure x) x = 1
  /-- Refinement monotonicity: finer filters converge at least as well (`F ≤ G → λ G ≤ λ F`). -/
  antitone_limit : ∀ ⦃F G : Filter X⦄, F ≤ G → limit G ≤ limit F

namespace ConvergenceApproachSpace

/-- Two `ConvergenceApproachSpace` structures on `X` coincide iff their `limit` maps coincide. -/
@[ext]
lemma ext {X : Type u} {C₁ C₂ : ConvergenceApproachSpace X}
    (h : ∀ F : Filter X, @limit X C₁ F = @limit X C₂ F) : C₁ = C₂ := by
  cases C₁; cases C₂; congr; exact funext h

section ContractionType

/-- A map `f : X → Y` between convergence approach spaces is a *contraction* if
`limit F x ≤ limit (Filter.map f F) (f x)` for all `F : Filter X` and `x : X`. -/
def IsContraction {X : Type u} {Y : Type v}
    [ConvergenceApproachSpace X] [ConvergenceApproachSpace Y] (f : X → Y) : Prop :=
  ∀ (F : Filter X) (x : X), limit F x ≤ limit (Filter.map f F) (f x)

/-- Bundled contraction between convergence approach spaces. -/
@[ext]
structure Contraction (X : Type u) (Y : Type v)
    [ConvergenceApproachSpace X] [ConvergenceApproachSpace Y] where
  /-- Underlying function of a contraction. -/
  toFun : X → Y
  /-- Contraction property. -/
  isContraction_toFun : IsContraction toFun

end ContractionType

section CoreAPI

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [ConvergenceApproachSpace X] [ConvergenceApproachSpace Y] [ConvergenceApproachSpace Z]

@[simp, grind =]
lemma limit_pure_self (x : X) : limit (pure x) x = 1 := pure_limit x

@[simp, grind =]
lemma limit_bot (x : X) : limit (⊥ : Filter X) x = 1 :=
  top_unique ((pure_limit x).symm.le.trans (antitone_limit bot_le x))

/-- Refinement monotonicity for `ConvergenceApproachSpace.limit`. -/
lemma limit_anti {F G : Filter X} (h : F ≤ G) : limit G ≤ limit F :=
  antitone_limit h

/-- Limit degree of a binary filter intersection is at most the minimum of the two degrees. -/
lemma limit_sup_le_inf (F G : Filter X) (x : X) :
    limit (F ⊔ G) x ≤ limit F x ⊓ limit G x :=
  le_inf (limit_anti (le_sup_left : F ≤ F ⊔ G) x) (limit_anti (le_sup_right : G ≤ F ⊔ G) x)

@[grind =]
lemma isContraction_iff (f : X → Y) :
    IsContraction f ↔ ∀ (F : Filter X) (x : X), limit F x ≤ limit (Filter.map f F) (f x) :=
  Iff.rfl

/-- The identity map is a contraction. -/
lemma IsContraction.id : IsContraction (id : X → X) := fun F x ↦ by simp

/-- Composition of contractions is a contraction. -/
lemma IsContraction.comp {g : Y → Z} {f : X → Y}
    (hg : IsContraction g) (hf : IsContraction f) : IsContraction (g ∘ f) := by
  intro F x
  rw [Function.comp_apply, ← Filter.map_map]
  exact (hf F x).trans (hg (Filter.map f F) (f x))

/-- Constant maps between convergence approach spaces are contractions. -/
lemma isContraction_const (y : Y) : IsContraction (fun _ : X ↦ y) := by
  intro F _
  calc
    limit F _ ≤ 1 := le_top
    _ = limit (pure y) y := (pure_limit y).symm
    _ ≤ limit (Filter.map (fun _ ↦ y) F) y := limit_anti (by simp [Filter.le_pure_iff]) _

/-- Function coercion instance for `Contraction X Y`. -/
instance instFunLikeContraction : FunLike (Contraction X Y) X Y where
  coe := Contraction.toFun
  coe_injective := fun f g h ↦ by cases f; cases g; congr

@[simp, grind =]
lemma Contraction.coe_mk (f : X → Y) (hf : IsContraction f) :
    ((⟨f, hf⟩ : Contraction X Y) : X → Y) = f := rfl

/-- Extract the contractivity predicate from a bundled `Contraction`. -/
lemma Contraction.isContraction (f : Contraction X Y) : IsContraction f :=
  f.isContraction_toFun

/-- Composition of contractions. -/
def Contraction.comp (g : Contraction Y Z) (f : Contraction X Y) : Contraction X Z :=
  ⟨g ∘ f, g.isContraction.comp f.isContraction⟩

@[simp, grind =]
lemma Contraction.comp_apply (g : Contraction Y Z) (f : Contraction X Y) (x : X) :
    g.comp f x = g (f x) := rfl

end CoreAPI

/-- Identity contraction. -/
def Contraction.id (X : Type u) [ConvergenceApproachSpace X] : Contraction X X :=
  ⟨_root_.id, IsContraction.id⟩

@[simp, grind =]
lemma Contraction.id_apply {X : Type u} [ConvergenceApproachSpace X] (x : X) :
    Contraction.id X x = x := rfl

section InitialAndAdherence

/-- Initial convergence approach structure on `X` induced by a family `f i : X → Y i`. -/
@[instance_reducible]
noncomputable def induced {X : Type u} {ι : Sort*} {Y : ι → Type*}
    [∀ i, ConvergenceApproachSpace (Y i)] (f : ∀ i, X → Y i) :
    ConvergenceApproachSpace X where
  limit F x := ⨅ i, limit (Filter.map (f i) F) (f i x)
  pure_limit x := by
    simp only [Filter.map_pure, pure_limit]
    by_cases h : Nonempty ι
    · exact iInf_const
    · have : IsEmpty ι := not_nonempty_iff.mp h
      exact iInf_of_empty _
  antitone_limit _ _ hFG x :=
    iInf_mono fun i ↦ limit_anti (Filter.map_mono hFG) (f i x)

/-- Definitional evaluation formula for `induced`. -/
lemma induced_limit {X : Type u} {ι : Sort*} {Y : ι → Type*}
    [∀ i, ConvergenceApproachSpace (Y i)] (f : ∀ i, X → Y i) (F : Filter X) (x : X) :
    @limit X (induced f) F x = ⨅ i, limit (Filter.map (f i) F) (f i x) := rfl

/-- Every coordinate projection of an initial structure `induced f` is a contraction. -/
lemma isContraction_induced_apply {X : Type u} {ι : Sort*} {Y : ι → Type*}
    [∀ i, ConvergenceApproachSpace (Y i)] (f : ∀ i, X → Y i) (i : ι) :
    @IsContraction X (Y i) (induced f) _ (f i) := fun F x ↦ by
  let _ := induced f
  rw [induced_limit]
  exact iInf_le (fun j ↦ limit (Filter.map (f j) F) (f j x)) i

/-- Universal property of `induced f`: a map into `(X, induced f)` is a contraction iff every
composite `f i ∘ g` is a contraction. -/
theorem isContraction_induced_iff {Z : Type w} {X : Type u} {ι : Sort*} {Y : ι → Type*}
    [ConvergenceApproachSpace Z] [∀ i, ConvergenceApproachSpace (Y i)]
    (f : ∀ i, X → Y i) (g : Z → X) :
    @IsContraction Z X _ (induced f) g ↔ ∀ i, IsContraction (f i ∘ g) := by
  refine ⟨fun hg i ↦ @IsContraction.comp Z X (Y i) _ (induced f) _ (f i) g
    (isContraction_induced_apply f i) hg, fun h F z ↦ ?_⟩
  rw [induced_limit]
  exact le_iInf fun i ↦ by rw [Filter.map_map]; exact h i F z

section Adherence

variable {X : Type u} [ConvergenceApproachSpace X]

/-- Adherence function `adh_λ F : X → unitInterval` of a filter `F` on `X`, defined as
`⨆ U ∈ β(F), limit U x`. -/
noncomputable def adhFilter (F : Filter X) (x : X) : unitInterval :=
  ⨆ U : Ultrafilter X, ⨆ (_ : (U : Filter X) ≤ F), limit (U : Filter X) x

/-- Subset adherence function `adh_λ A := adh_λ (𝓟 A)`. -/
noncomputable def adhSet (A : Set X) (x : X) : unitInterval :=
  adhFilter (𝓟 A) x

/-- Definitional unfolding of `adhFilter`. -/
lemma adhFilter_def (F : Filter X) (x : X) :
    adhFilter F x =
      ⨆ U : Ultrafilter X, ⨆ (_ : (U : Filter X) ≤ F), limit (U : Filter X) x := rfl

/-- Definitional unfolding of `adhSet`. -/
lemma adhSet_def (A : Set X) (x : X) :
    adhSet A x = adhFilter (𝓟 A) x := rfl

/-- Characterization of `adhFilter F x` as the supremum over proper filters `G` with `G ⊓ F`
proper (i.e. `G # F`). -/
theorem adhFilter_eq_iSup_neBot (F : Filter X) (x : X) :
    adhFilter F x =
      ⨆ G : Filter X, ⨆ (_ : (G ⊓ F).NeBot), limit G x := by
  apply le_antisymm
  · refine iSup₂_le fun U hUF ↦ ?_
    have hne : ((U : Filter X) ⊓ F).NeBot := by
      rw [inf_of_le_left hUF]
      exact U.neBot
    exact le_iSup₂ (f := fun G _ ↦ limit G x) (U : Filter X) hne
  · refine iSup₂_le fun G hGF ↦ ?_
    let U : Ultrafilter X := Ultrafilter.of (G ⊓ F)
    have hUG : (U : Filter X) ≤ G := (Ultrafilter.of_le (G ⊓ F)).trans inf_le_left
    have hUF : (U : Filter X) ≤ F := (Ultrafilter.of_le (G ⊓ F)).trans inf_le_right
    exact (limit_anti hUG x).trans
      (le_iSup₂ (f := fun (W : Ultrafilter X) (_ : (W : Filter X) ≤ F) ↦
        limit (W : Filter X) x) U hUF)

/-- Characterization of `adhFilter F x` as the supremum over proper filters finer than `F`. -/
theorem adhFilter_eq_iSup_le (F : Filter X) (x : X) :
    adhFilter F x =
      ⨆ G : Filter X, ⨆ (_ : G.NeBot), ⨆ (_ : G ≤ F), limit G x := by
  apply le_antisymm
  · refine iSup₂_le fun U hUF ↦ ?_
    exact le_iSup₂ (f := fun G _ ↦ ⨆ (_ : G ≤ F), limit G x) (U : Filter X) U.neBot
      |>.trans' (le_iSup (fun _ : (U : Filter X) ≤ F ↦ limit (U : Filter X) x) hUF)
  · refine iSup₂_le fun G hG ↦ iSup_le fun hGF ↦ ?_
    let U : Ultrafilter X := Ultrafilter.of G
    exact (limit_anti (Ultrafilter.of_le G) x).trans
      (le_iSup₂ (f := fun (W : Ultrafilter X) (_ : (W : Filter X) ≤ F) ↦
        limit (W : Filter X) x) U ((Ultrafilter.of_le G).trans hGF))

/-- Characterization of `adhSet A x` via filters whose grill contains `A`. -/
theorem adhSet_eq_iSup_grill (A : Set X) (x : X) :
    adhSet A x = ⨆ G : Filter X, ⨆ (_ : A ∈ G.grill), limit G x := by
  rw [adhSet_def, adhFilter_eq_iSup_neBot]
  refine iSup_congr fun G ↦ ?_
  simp only [Filter.mem_grill_iff_inf_principal_neBot]

/-- Characterization of `adhSet A x` via ultrafilters containing `A`. -/
theorem adhSet_eq_iSup_ultrafilter (A : Set X) (x : X) :
    adhSet A x = ⨆ U : Ultrafilter X, ⨆ (_ : A ∈ U), limit (U : Filter X) x := by
  rw [adhSet_def, adhFilter_def]
  refine iSup_congr fun U ↦ ?_
  simp only [Filter.le_principal_iff, Ultrafilter.mem_coe]

/-- For every proper filter `F`, `limit F ≤ adhFilter F`. -/
theorem limit_le_adhFilter (F : Filter X) [F.NeBot] :
    limit F ≤ adhFilter F := by
  intro x
  rw [adhFilter_eq_iSup_le]
  exact le_trans (le_iSup (fun _ : F ≤ F ↦ limit F x) le_rfl)
    (le_iSup₂ (f := fun G _ ↦ ⨆ (_ : G ≤ F), limit G x) F ‹F.NeBot›)

/-- `adhFilter` is antitone with respect to filter refinement (`F ≤ G → adhFilter F ≤ adhFilter G`).
-/
theorem adhFilter_anti {F G : Filter X} (h : F ≤ G) : adhFilter F ≤ adhFilter G := by
  intro x
  exact iSup₂_le fun U hUF ↦
    le_iSup₂ (f := fun (W : Ultrafilter X) (_ : (W : Filter X) ≤ G) ↦
      limit (W : Filter X) x) U (le_trans hUF h)

/-- `adhSet` is monotone under set inclusion. -/
theorem adhSet_mono {A B : Set X} (h : A ⊆ B) : adhSet A ≤ adhSet B :=
  adhFilter_anti (Filter.principal_mono.mpr h)

/-- Adherence of the empty set is constantly `0`. -/
theorem adhSet_empty : adhSet (∅ : Set X) = ⊥ := by
  funext x
  rw [Pi.bot_apply, adhSet_eq_iSup_ultrafilter]
  apply le_antisymm _ (bot_le : (0 : unitInterval) ≤ _)
  refine iSup₂_le (f := fun (U : Ultrafilter X) (_ : ∅ ∈ U) ↦ limit (U : Filter X) x) ?_
  intro U hU
  exact absurd hU U.empty_notMem

/-- At every point `x ∈ A`, `adhSet A x = 1`. -/
theorem self_mem_le_adhSet {A : Set X} {x : X} (hx : x ∈ A) : adhSet A x = 1 := by
  apply top_unique
  rw [adhSet_eq_iSup_ultrafilter]
  refine (pure_limit x).symm.le.trans ?_
  exact le_iSup₂ (f := fun (U : Ultrafilter X) (_ : A ∈ U) ↦ limit (U : Filter X) x)
    (pure x : Ultrafilter X) (Ultrafilter.mem_pure.mpr hx)

/-- On an ultrafilter `U`, filter adherence coincides with `limit`. -/
theorem adhFilter_ultrafilter (U : Ultrafilter X) :
    adhFilter (U : Filter X) = limit (U : Filter X) := by
  ext x
  exact le_antisymm
    (iSup₂_le (f := fun (W : Ultrafilter X) (_ : (W : Filter X) ≤ (U : Filter X)) ↦
      limit (W : Filter X) x) fun W hWU ↦ by
        have hEq : W = U := Ultrafilter.coe_le_coe.mp hWU
        subst hEq
        exact le_rfl)
    (limit_le_adhFilter (U : Filter X) x)

end Adherence

end InitialAndAdherence

section Hierarchy

/-- A convergence approach space `X` has *finite depth* (equivalently, binary filter intersection
preservation) if `limit (F ⊔ G) x = limit F x ⊓ limit G x` for all filters `F G : Filter X`. -/
class IsFiniteDepth (X : Type u) [ConvergenceApproachSpace X] : Prop where
  /-- Binary filter-supremum (set-theoretic intersection) preservation. -/
  limit_sup : ∀ (F G : Filter X) (x : X), limit (F ⊔ G) x = limit F x ⊓ limit G x

/-- A convergence approach space `X` is a *pseudo-approach space* (`PsAp`) if
`limit F x = ⨅ U ∈ β(F), limit U x` for every filter `F`. -/
class IsPseudoApproachSpace (X : Type u) [ConvergenceApproachSpace X] : Prop where
  /-- Ultrafilter determination of convergence degrees. -/
  limit_eq_iInf_ultrafilter : ∀ (F : Filter X) (x : X),
    limit F x = ⨅ U : Ultrafilter X, ⨅ (_ : (U : Filter X) ≤ F), limit (U : Filter X) x

/-- A convergence approach space `X` is a *pre-approach space* (`PrAp`) if
`limit (sSup D) x = ⨅ F ∈ D, limit F x` for every nonempty set of filters `D : Set (Filter X)`. -/
class IsPreApproachSpace (X : Type u) [ConvergenceApproachSpace X] : Prop where
  /-- Preservation of nonempty filter suprema `sSup` as infima of convergence degrees. -/
  limit_sSup : ∀ {D : Set (Filter X)}, D.Nonempty → ∀ (x : X),
    limit (sSup D) x = ⨅ F ∈ D, limit F x

/-- The ε-enlargement `A^(ε) = {x : X | ε ≤ adhSet A x}` of a subset `A : Set X`. -/
noncomputable def adhLevel {X : Type u} [ConvergenceApproachSpace X]
    (A : Set X) (ε : unitInterval) : Set X :=
  {x : X | ε ≤ adhSet A x}

/-- Definitional unfolding of `adhLevel`. -/
lemma adhLevel_def {X : Type u} [ConvergenceApproachSpace X] (A : Set X) (ε : unitInterval) :
    adhLevel A ε = {x : X | ε ≤ adhSet A x} := rfl

@[simp, grind =]
lemma mem_adhLevel_iff {X : Type u} [ConvergenceApproachSpace X] {A : Set X} {ε : unitInterval}
    {x : X} : x ∈ adhLevel A ε ↔ ε ≤ adhSet A x := Iff.rfl

/-- A convergence approach space `X` is an *approach space* (`Ap`) if it is a pre-approach space
satisfying the diagonal inequality `adhSet (adhLevel A ε) x * ε ≤ adhSet A x`. -/
class IsApproachSpace (X : Type u) [ConvergenceApproachSpace X] : Prop
    extends IsPreApproachSpace X where
  /-- Diagonal axiom for subset adherences. -/
  diagonal : ∀ (A : Set X) (x : X) (ε : unitInterval),
    adhSet (adhLevel A ε) x * ε ≤ adhSet A x

/-- Unfolding characterization of `IsFiniteDepth`. -/
lemma isFiniteDepth_iff {X : Type u} [ConvergenceApproachSpace X] :
    IsFiniteDepth X ↔ ∀ (F G : Filter X) (x : X), limit (F ⊔ G) x = limit F x ⊓ limit G x :=
  ⟨fun h ↦ h.limit_sup, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `IsPseudoApproachSpace`. -/
lemma isPseudoApproachSpace_iff {X : Type u} [ConvergenceApproachSpace X] :
    IsPseudoApproachSpace X ↔ ∀ (F : Filter X) (x : X),
      limit F x = ⨅ U : Ultrafilter X, ⨅ (_ : (U : Filter X) ≤ F), limit (U : Filter X) x :=
  ⟨fun h ↦ h.limit_eq_iInf_ultrafilter, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `IsPreApproachSpace`. -/
lemma isPreApproachSpace_iff {X : Type u} [ConvergenceApproachSpace X] :
    IsPreApproachSpace X ↔ ∀ {D : Set (Filter X)}, D.Nonempty → ∀ (x : X),
      limit (sSup D) x = ⨅ F ∈ D, limit F x :=
  ⟨fun h _ hD ↦ h.limit_sSup hD, fun h ↦ ⟨h⟩⟩

/-- In a pre-approach space, `limit (sSup D) x = ⨅ F ∈ D, limit F x` holds for every family `D`,
including `D = ∅`. -/
theorem limit_sSup_eq_iInf (X : Type u) [ConvergenceApproachSpace X] [IsPreApproachSpace X]
    (D : Set (Filter X)) (x : X) :
    limit (sSup D) x = ⨅ F ∈ D, limit F x := by
  by_cases hD : D.Nonempty
  · exact IsPreApproachSpace.limit_sSup hD x
  · rw [Set.not_nonempty_iff_eq_empty] at hD
    subst hD
    simp only [sSup_empty, limit_bot, Set.mem_empty_iff_false, iInf_false, iInf_top]
    rfl

/-- Unfolding characterization of `IsApproachSpace`. -/
lemma isApproachSpace_iff {X : Type u} [ConvergenceApproachSpace X] :
    IsApproachSpace X ↔ IsPreApproachSpace X ∧
      ∀ (A : Set X) (x : X) (ε : unitInterval), adhSet (adhLevel A ε) x * ε ≤ adhSet A x :=
  ⟨fun h ↦ ⟨h.toIsPreApproachSpace, h.diagonal⟩,
    fun ⟨h1, h2⟩ ↦ { toIsPreApproachSpace := h1, diagonal := h2 }⟩

/-- Every pre-approach space is a pseudo-approach space. -/
instance instIsPseudoApproachSpaceOfIsPreApproachSpace (X : Type u)
    [ConvergenceApproachSpace X] [IsPreApproachSpace X] : IsPseudoApproachSpace X where
  limit_eq_iInf_ultrafilter F x := by
    by_cases hF : F.NeBot
    · let D : Set (Filter X) := {G : Filter X | ∃ U : Ultrafilter X, (U : Filter X) = G ∧ G ≤ F}
      have hDne : D.Nonempty := ⟨(Ultrafilter.of F : Filter X), Ultrafilter.of F, rfl,
        Ultrafilter.of_le F⟩
      have hFD : F = sSup D := by
        apply le_antisymm
        · intro s hs
          by_contra hns
          have hne : (F ⊓ 𝓟 sᶜ).NeBot := Filter.inf_principal_neBot_iff.mpr fun t ht ↦
            Set.inter_compl_nonempty_iff.mpr fun hts ↦ hns (Filter.mem_of_superset ht hts)
          let U : Ultrafilter X := Ultrafilter.of (F ⊓ 𝓟 sᶜ)
          have hUF : (U : Filter X) ≤ F := (Ultrafilter.of_le _).trans inf_le_left
          have hUs : sᶜ ∈ (U : Filter X) :=
            (Ultrafilter.of_le _) (Filter.mem_inf_of_right (Filter.mem_principal_self _))
          have hsD : s ∈ (U : Filter X) := Filter.mem_sSup.mp hs _ ⟨U, rfl, hUF⟩
          exact absurd (U.inter_mem hsD hUs) (fun h ↦ U.empty_notMem (by simp at h))
        · exact sSup_le fun G ⟨_, _, hGF⟩ ↦ hGF
      conv_lhs => rw [hFD, IsPreApproachSpace.limit_sSup hDne x]
      apply le_antisymm
      · exact le_iInf₂ fun U hUF ↦ iInf₂_le (U : Filter X) ⟨U, rfl, hUF⟩
      · exact le_iInf₂ fun _ h ↦ by rcases h with ⟨U, rfl, hUF⟩; exact iInf₂_le U hUF
    · have hbot : F = ⊥ := Filter.not_neBot.mp hF
      subst hbot
      rw [limit_bot]
      have htop : (1 : unitInterval) ≤ ⨅ U : Ultrafilter X, ⨅ (_ : (U : Filter X) ≤ ⊥),
          limit (U : Filter X) x :=
        le_iInf₂ fun (U : Ultrafilter X) (hU : (U : Filter X) ≤ ⊥) ↦
          absurd (le_antisymm hU bot_le) U.neBot.ne
      exact (top_unique htop).symm

/-- Every pseudo-approach space has finite depth. -/
instance instIsFiniteDepthOfIsPseudoApproachSpace (X : Type u)
    [ConvergenceApproachSpace X] [IsPseudoApproachSpace X] : IsFiniteDepth X where
  limit_sup F G x := by
    rw [IsPseudoApproachSpace.limit_eq_iInf_ultrafilter (F ⊔ G) x,
      IsPseudoApproachSpace.limit_eq_iInf_ultrafilter F x,
      IsPseudoApproachSpace.limit_eq_iInf_ultrafilter G x]
    apply le_antisymm
    · refine le_inf ?_ ?_
      · exact le_iInf₂ fun (U : Ultrafilter X) hUF ↦ iInf₂_le U (hUF.trans le_sup_left)
      · exact le_iInf₂ fun (U : Ultrafilter X) hUG ↦ iInf₂_le U (hUG.trans le_sup_right)
    · refine le_iInf₂ fun (U : Ultrafilter X) (hUFG : (U : Filter X) ≤ F ⊔ G) ↦ ?_
      rcases (Ultrafilter.le_sup_iff.mp hUFG) with hUF | hUG
      · exact inf_le_of_left_le (iInf₂_le U hUF)
      · exact inf_le_of_right_le (iInf₂_le U hUG)

end Hierarchy

section ConvergenceReflections

/-- Kent preconvergence `c(λ)`: `F` converges to `x` iff `limit F x = 1`. -/
def coreflectLimit (X : Type u) [ConvergenceApproachSpace X] (F : Filter X) : Set X :=
  {x : X | limit F x = 1}

/-- Kent preconvergence `r(λ)`: `F` converges to `x` iff `0 < limit F x`. -/
def reflectLimit (X : Type u) [ConvergenceApproachSpace X] (F : Filter X) : Set X :=
  {x : X | 0 < limit F x}

@[grind =]
lemma mem_coreflectLimit_iff {X : Type u} [ConvergenceApproachSpace X] (F : Filter X) (x : X) :
    x ∈ coreflectLimit X F ↔ limit F x = 1 := Iff.rfl

@[grind =]
lemma mem_reflectLimit_iff {X : Type u} [ConvergenceApproachSpace X] (F : Filter X) (x : X) :
    x ∈ reflectLimit X F ↔ 0 < limit F x := Iff.rfl

/-- `coreflectLimit X` is always a Kent convergence space. -/
lemma isKentSpace_coreflectLimit {X : Type u} [ConvergenceApproachSpace X] :
    FilterConvergence.IsKentSpace (coreflectLimit X) :=
  ⟨fun _ _ hFG x hx ↦ top_unique (hx.symm.le.trans (limit_anti hFG x)),
   fun x ↦ pure_limit x⟩

/-- `reflectLimit X` is always a Kent convergence space. -/
lemma isKentSpace_reflectLimit {X : Type u} [ConvergenceApproachSpace X] :
    FilterConvergence.IsKentSpace (reflectLimit X) :=
  ⟨fun _ _ hFG x hx ↦ lt_of_lt_of_le hx (limit_anti hFG x),
   fun x ↦ by change 0 < limit (pure x) x; rw [pure_limit]; exact zero_lt_one⟩

/-- Coreflective `PaperLib.ConvergenceSpace` `c(λ)` (requiring finite depth `IsFiniteDepth X`). -/
@[instance_reducible]
def coreflectConv (X : Type u) [ConvergenceApproachSpace X] [IsFiniteDepth X] :
    PaperLib.ConvergenceSpace X where
  converges := {p : Filter X × X | limit p.1 p.2 = 1}
  pure_converges x := pure_limit x
  converges_of_le {F G x} hF hGF := top_unique (hF.symm.le.trans (limit_anti hGF x))
  sup_converges {F G x} hF hG := by
    change limit (F ⊔ G) x = 1
    rw [IsFiniteDepth.limit_sup, hF, hG, inf_idem]

/-- Reflective `PaperLib.ConvergenceSpace` `r(λ)` (requiring finite depth `IsFiniteDepth X`). -/
@[instance_reducible]
def reflectConv (X : Type u) [ConvergenceApproachSpace X] [IsFiniteDepth X] :
    PaperLib.ConvergenceSpace X where
  converges := {p : Filter X × X | 0 < limit p.1 p.2}
  pure_converges x := by
    change 0 < limit (pure x) x
    rw [pure_limit]
    exact zero_lt_one
  converges_of_le {F G x} hF hGF := lt_of_lt_of_le hF (limit_anti hGF x)
  sup_converges {F G x} hF hG := by
    change 0 < limit (F ⊔ G) x
    rw [IsFiniteDepth.limit_sup]
    exact lt_min hF hG

@[simp, grind =]
lemma converges_coreflectConv_iff (X : Type u) [ConvergenceApproachSpace X] [IsFiniteDepth X]
    (F : Filter X) (x : X) :
    @PaperLib.ConvergenceSpace.Converges X (coreflectConv X) F x ↔ limit F x = 1 := Iff.rfl

@[simp, grind =]
lemma converges_reflectConv_iff (X : Type u) [ConvergenceApproachSpace X] [IsFiniteDepth X]
    (F : Filter X) (x : X) :
    @PaperLib.ConvergenceSpace.Converges X (reflectConv X) F x ↔ 0 < limit F x := Iff.rfl

/-- For a pre-approach space `X`, `coreflectConv X` is pretopological. -/
lemma isPretopological_coreflectConv (X : Type u) [ConvergenceApproachSpace X]
    [IsPreApproachSpace X] :
    @PaperLib.ConvergenceSpace.IsPretopological X (coreflectConv X) := by
  let _ := coreflectConv X
  rw [PaperLib.ConvergenceSpace.isPretopological_iff]
  intro x
  change limit (PaperLib.ConvergenceSpace.vicinity x) x = 1
  have hmem : (pure x : Filter X) ∈
      {G : Filter X | @PaperLib.ConvergenceSpace.Converges X (coreflectConv X) G x} :=
    pure_limit x
  rw [PaperLib.ConvergenceSpace.vicinity_def, IsPreApproachSpace.limit_sSup ⟨pure x, hmem⟩ x]
  exact top_unique (le_iInf₂ fun _ hG ↦ hG.symm.le)

/-- For a pseudo-approach space `X`, `coreflectConv X` is Choquet. -/
lemma isChoquet_coreflectConv (X : Type u) [ConvergenceApproachSpace X] [IsPseudoApproachSpace X] :
    @ConvergenceSpace.IsChoquet X (coreflectConv X) := by
  let _ := coreflectConv X
  rw [ConvergenceSpace.isChoquet_iff]
  intro F x hF
  change limit F x = 1
  rw [IsPseudoApproachSpace.limit_eq_iInf_ultrafilter F x]
  exact top_unique (le_iInf₂ fun U hU ↦ (hF U hU).symm.le)

end ConvergenceReflections

end ConvergenceApproachSpace

end Topology

namespace CategoryTheory

open Topology Topology.ConvergenceApproachSpace

/-- Bundled category `CapCat` of convergence approach spaces and contractions. -/
structure CapCat where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Convergence approach structure on the carrier. -/
  [str : ConvergenceApproachSpace carrier]

attribute [instance] CapCat.str

namespace CapCat

/-- Type coercion of a `CapCat` object to its carrier. -/
instance instCoeSort : CoeSort CapCat.{u} (Type u) := ⟨CapCat.carrier⟩

/-- Construct a `CapCat` object from a type with a `ConvergenceApproachSpace` instance. -/
abbrev of (X : Type u) [ConvergenceApproachSpace X] : CapCat.{u} := ⟨X⟩

/-- Category instance on `CapCat`. -/
instance category : Category.{u} CapCat.{u} where
  Hom X Y := Contraction X Y
  id X := Contraction.id X
  comp f g := Contraction.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp, grind =]
lemma coe_id (X : CapCat.{u}) : ((𝟙 X : X ⟶ X) : Contraction X X).toFun = id := rfl

@[simp, grind =]
lemma coe_comp {X Y Z : CapCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f ≫ g : X ⟶ Z) : Contraction X Z).toFun =
      (g : Contraction Y Z).toFun ∘ (f : Contraction X Y).toFun := rfl

/-- Extensionality for morphisms in `CapCat`. -/
@[ext]
lemma hom_ext {X Y : CapCat.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X, (f : Contraction X Y).toFun x = (g : Contraction X Y).toFun x) : f = g :=
  Contraction.ext (funext h)

/-- Concrete category instance for `CapCat`. -/
instance concreteCategory : ConcreteCategory CapCat.{u} (fun X Y ↦ Contraction X Y) where
  hom f := f
  ofHom f := f

end CapCat

end CategoryTheory

end ConvergenceApproachSpaceBasic
