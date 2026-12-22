module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Closure
public import Mathlib.Order.Preorder.Chain

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Abstract Convexity Spaces, Hull Operators, Extreme Points, and the Anti-Exchange Theorem

This module develops abstract convexity spaces on `Set α` following Edelman (1980), Jamison (1982),
Farber–Jamison (1986), and van de Vel (1993), modeled directly as predicates and operators on
`Set (Set α)` without wrapper structures.

A collection `C : Set (Set α)` is an *abstract convexity family* (`Set.IsConvexityFamily C`) if it
contains `∅` and `Set.univ`, is closed under nonempty (equivalently arbitrary) intersections
`⋂₀ D`, and is closed under unions `⋃₀ D` of nonempty inclusion chains. From `C`, we define the
convex hull `Set.convexityHull C S := ⋂₀ {T ∈ C | S ⊆ T}` and extreme-point set
`Set.convexityExt C S := {x ∈ S | S \ {x} ∈ C}`, bundle `Set.IsConvexityFamily.closureOperator`
into a `ClosureOperator (Set α)`, prove the unconditional hull–extreme inclusion
`Set.convexityExt_convexityHull_subset` (`convexityExt C (convexityHull C W) ⊆ W`), establish the
**Edelman–Jamison theorem** (`Set.isConvexGeometryFamily_iff_hasAntiExchange`) equating finite
convex geometries (`Set.IsConvexGeometryFamily`) with the anti-exchange property
(`Set.HasAntiExchange`), and construct explicit separation witnesses on `Fin 3`.

## Main declarations

- `Set.IsConvexityFamily`, `Set.isConvexityFamily_def`, `Set.isConvexityFamily_iff`,
  `Set.IsConvexityFamily.sInter_mem`, `Set.isConvexityFamily_iff_sInter`,
  `Set.isConvexityFamily_of_finite`: abstract convexity space axioms, arbitrary-intersection
  equivalence, and finite binary-intersection criterion.
- `Set.convexityHull`, `Set.IsConvexityFamily.closureOperator`, `Set.convexityExt`,
  `Set.convexityExt_convexityHull_subset`: convex hull operator, bundled `ClosureOperator (Set α)`,
  extreme-point set, and unconditional hull–extreme inclusion.
- `Set.IsConvexGeometryFamily`, `Set.IsConvexGeometryFamily.convexityExt_nonempty`,
  `Set.HasAntiExchange`, `Set.IsConvexGeometryFamily.hasAntiExchange`,
  `Set.isConvexGeometryFamily_iff_hasAntiExchange`: Minkowski–Krein–Milman convex geometries,
  extreme-point existence, the anti-exchange axiom, and the Edelman–Jamison theorem.
- `Set.chainConvexityFin3`, `Set.isConvexGeometryFamily_chainConvexityFin3`,
  `Set.nonAntiExchangeConvexityFin3`, `Set.isConvexityFamily_nonAntiExchangeConvexityFin3`,
  `Set.convexityExt_nonempty_of_mem_nonAntiExchangeConvexityFin3`,
  `Set.not_isConvexGeometryFamily_nonAntiExchangeConvexityFin3`,
  `Set.not_hasAntiExchange_nonAntiExchangeConvexityFin3`: concrete `Fin 3` witnesses separating
  convex geometries from convexity spaces with nonempty extreme points on all nonempty convex sets.

## References

* Marisa Gutierrez, Fábio Protti, Silvia B. Tondato, *Convex geometries over induced paths with
  bounded length*, arXiv:2203.05588 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

/-! ### Abstract Convexity Families -/

section ConvexityFamily

variable {α : Type*} {C : Set (Set α)}

/-- A collection `C : Set (Set α)` of subsets of `α` is an *abstract convexity family* (defining an
abstract convexity space `(α, C)`) if `∅ ∈ C`, `Set.univ ∈ C`, `C` is closed under intersections of
nonempty subfamilies, and `C` is closed under unions of nonempty inclusion chains. -/
def IsConvexityFamily (C : Set (Set α)) : Prop :=
  ∅ ∈ C ∧ Set.univ ∈ C ∧
    (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → ⋂₀ D ∈ C) ∧
    (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → IsChain (· ⊆ ·) D → ⋃₀ D ∈ C)

/-- Definitional equality for `Set.IsConvexityFamily`. -/
theorem isConvexityFamily_def (C : Set (Set α)) :
    IsConvexityFamily C =
      (∅ ∈ C ∧ Set.univ ∈ C ∧
        (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → ⋂₀ D ∈ C) ∧
        (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → IsChain (· ⊆ ·) D → ⋃₀ D ∈ C)) :=
  rfl

/-- Logical characterization of `Set.IsConvexityFamily`. -/
@[grind =]
theorem isConvexityFamily_iff :
    IsConvexityFamily C ↔
      ∅ ∈ C ∧ Set.univ ∈ C ∧
        (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → ⋂₀ D ∈ C) ∧
        (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → IsChain (· ⊆ ·) D → ⋃₀ D ∈ C) :=
  Iff.rfl

/-- The empty set belongs to every convexity family. -/
theorem IsConvexityFamily.empty_mem (hC : IsConvexityFamily C) : ∅ ∈ C :=
  hC.1

/-- The full ground set `Set.univ` belongs to every convexity family. -/
theorem IsConvexityFamily.univ_mem (hC : IsConvexityFamily C) : Set.univ ∈ C :=
  hC.2.1

/-- A convexity family is closed under intersections of nonempty subfamilies. -/
theorem IsConvexityFamily.sInter_nonempty_mem (hC : IsConvexityFamily C) {D : Set (Set α)}
    (hD : D.Nonempty) (hDC : D ⊆ C) : ⋂₀ D ∈ C :=
  hC.2.2.1 hD hDC

/-- A convexity family is closed under arbitrary set intersections `⋂₀ D` (including `D = ∅`,
since `⋂₀ ∅ = Set.univ ∈ C`). -/
theorem IsConvexityFamily.sInter_mem (hC : IsConvexityFamily C) ⦃D : Set (Set α)⦄ (hDC : D ⊆ C) :
    ⋂₀ D ∈ C := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · rw [Set.sInter_empty]
    exact hC.univ_mem
  · exact hC.sInter_nonempty_mem hD hDC

/-- A convexity family is closed under binary intersections. -/
theorem IsConvexityFamily.inter_mem (hC : IsConvexityFamily C) {S T : Set α} (hS : S ∈ C)
    (hT : T ∈ C) : S ∩ T ∈ C := by
  rw [← sInter_pair]
  exact hC.sInter_mem (pair_subset hS hT)

/-- A convexity family is closed under arbitrary indexed intersections `⋂ i, f i`. -/
theorem IsConvexityFamily.iInter_mem {ι : Sort*} (hC : IsConvexityFamily C) {f : ι → Set α}
    (hf : ∀ i, f i ∈ C) : (⋂ i, f i) ∈ C := by
  rw [← sInter_range]
  exact hC.sInter_mem (range_subset_iff.mpr hf)

/-- A convexity family is closed under unions of nonempty inclusion chains. -/
theorem IsConvexityFamily.sUnion_chain_mem (hC : IsConvexityFamily C) {D : Set (Set α)}
    (hD : D.Nonempty) (hDC : D ⊆ C) (hch : IsChain (· ⊆ ·) D) : ⋃₀ D ∈ C :=
  hC.2.2.2 hD hDC hch

/-- Characterization of `Set.IsConvexityFamily` via arbitrary (possibly empty) `sInter` stability,
absorbing `Set.univ ∈ C` into `⋂₀ ∅ = Set.univ`. -/
theorem isConvexityFamily_iff_sInter :
    IsConvexityFamily C ↔
      ∅ ∈ C ∧
        (∀ ⦃D : Set (Set α)⦄, D ⊆ C → ⋂₀ D ∈ C) ∧
        (∀ ⦃D : Set (Set α)⦄, D.Nonempty → D ⊆ C → IsChain (· ⊆ ·) D → ⋃₀ D ∈ C) := by
  refine ⟨fun hC ↦ ⟨hC.empty_mem, hC.sInter_mem, fun _ hD hDC hch ↦ hC.sUnion_chain_mem hD hDC hch⟩,
    fun ⟨hempty, hsInter, hchain⟩ ↦ ⟨hempty, ?_, fun _ _ hDC ↦ hsInter hDC, hchain⟩⟩
  rw [← Set.sInter_empty]
  exact hsInter (empty_subset C)

/-- On a finite ground type `α`, any family `C : Set (Set α)` containing `∅` and `Set.univ` and
closed under binary intersections is automatically an abstract convexity family. -/
theorem isConvexityFamily_of_finite [Finite α] (hempty : ∅ ∈ C) (huniv : Set.univ ∈ C)
    (hinter : ∀ ⦃S T : Set α⦄, S ∈ C → T ∈ C → S ∩ T ∈ C) :
    IsConvexityFamily C := by
  refine ⟨hempty, huniv, fun D _ hDC ↦ ?_, fun D hD hDC hch ↦ ?_⟩
  · exact Set.Finite.induction_on_subset (motive := fun E _ ↦ ⋂₀ E ∈ C) D D.toFinite
      (by simpa using huniv) fun haD _ _ ih ↦ by
        rw [sInter_insert]
        exact hinter (hDC haD) ih
  · obtain ⟨M, hM⟩ := D.toFinite.exists_maximal hD
    have hEq : ⋃₀ D = M := subset_antisymm
      (sUnion_subset fun A hA ↦ (hch.total hM.1 hA).elim (hM.2 hA) id)
      (subset_sUnion_of_mem hM.1)
    rw [hEq]
    exact hDC hM.1

end ConvexityFamily

/-! ### Convex Hull and Bundled Closure Operator -/

section ConvexityHull

variable {α : Type*} {C : Set (Set α)} {S T : Set α}

/-- The *convex hull* of `S : Set α` with respect to a family `C : Set (Set α)`, defined as the
intersection of all members of `C` containing `S`. -/
def convexityHull (C : Set (Set α)) (S : Set α) : Set α :=
  ⋂₀ {T ∈ C | S ⊆ T}

/-- Definitional equality for `Set.convexityHull`. -/
theorem convexityHull_def (C : Set (Set α)) (S : Set α) :
    convexityHull C S = ⋂₀ {T ∈ C | S ⊆ T} :=
  rfl

/-- Membership characterization for `Set.convexityHull`: `x ∈ convexityHull C S` iff `x` belongs to
every set in `C` containing `S`. -/
@[grind =]
theorem mem_convexityHull_iff {x : α} :
    x ∈ convexityHull C S ↔ ∀ ⦃T : Set α⦄, T ∈ C → S ⊆ T → x ∈ T := by
  simp [convexityHull]

/-- Extensivity of `Set.convexityHull`: `S ⊆ convexityHull C S`. -/
theorem subset_convexityHull (C : Set (Set α)) (S : Set α) : S ⊆ convexityHull C S :=
  fun _ hx _ hT ↦ hT.2 hx

/-- Minimality of `Set.convexityHull`: if `S ⊆ T` and `T ∈ C`, then `convexityHull C S ⊆ T`. -/
theorem convexityHull_min (hST : S ⊆ T) (hT : T ∈ C) : convexityHull C S ⊆ T :=
  sInter_subset_of_mem ⟨hT, hST⟩

/-- Monotonicity of `Set.convexityHull` with respect to set inclusion. -/
@[gcongr]
theorem convexityHull_mono (hST : S ⊆ T) : convexityHull C S ⊆ convexityHull C T :=
  sInter_subset_sInter fun _ hU ↦ ⟨hU.1, hST.trans hU.2⟩

/-- Every member `S ∈ C` equals its own convex hull. -/
theorem convexityHull_eq_self (hS : S ∈ C) : convexityHull C S = S :=
  subset_antisymm (convexityHull_min Subset.rfl hS) (subset_convexityHull C S)

/-- If `∅ ∈ C`, then `convexityHull C ∅ = ∅`. -/
theorem convexityHull_empty (h0 : ∅ ∈ C) : convexityHull C ∅ = ∅ :=
  convexityHull_eq_self h0

/-- Unconditionally, `convexityHull C Set.univ = Set.univ`. -/
@[simp]
theorem convexityHull_univ (C : Set (Set α)) : convexityHull C Set.univ = Set.univ :=
  eq_univ_of_univ_subset (subset_convexityHull C Set.univ)

/-- Under arbitrary `sInter` closure of `C`, every convex hull `convexityHull C S` belongs to
`C`. -/
theorem convexityHull_mem_of_sInter (hsInter : ∀ ⦃D : Set (Set α)⦄, D ⊆ C → ⋂₀ D ∈ C)
    (S : Set α) : convexityHull C S ∈ C :=
  hsInter fun _ hT ↦ hT.1

/-- In an abstract convexity space, `convexityHull C S` belongs to `C` for every `S : Set α`. -/
theorem convexityHull_mem (hC : IsConvexityFamily C) (S : Set α) : convexityHull C S ∈ C :=
  convexityHull_mem_of_sInter hC.sInter_mem S

/-- Idempotence of `Set.convexityHull` in an abstract convexity space. -/
theorem convexityHull_idem (hC : IsConvexityFamily C) (S : Set α) :
    convexityHull C (convexityHull C S) = convexityHull C S :=
  convexityHull_eq_self (convexityHull_mem hC S)

/-- In an abstract convexity space, `convexityHull C S = S` if and only if `S ∈ C`. -/
theorem convexityHull_eq_self_iff (hC : IsConvexityFamily C) :
    convexityHull C S = S ↔ S ∈ C :=
  ⟨fun h ↦ h ▸ convexityHull_mem hC S, convexityHull_eq_self⟩

/-- The `ClosureOperator (Set α)` bundled from an abstract convexity family `C` via
`ClosureOperator.ofPred`, whose underlying map is `convexityHull C` and whose closed sets are
precisely the members of `C`. -/
def IsConvexityFamily.closureOperator (hC : IsConvexityFamily C) : ClosureOperator (Set α) :=
  ClosureOperator.ofPred (convexityHull C) (· ∈ C) (subset_convexityHull C) (convexityHull_mem hC)
    fun _ _ ↦ convexityHull_min

@[simp]
theorem IsConvexityFamily.coe_closureOperator (hC : IsConvexityFamily C) :
    ⇑hC.closureOperator = convexityHull C :=
  rfl

@[simp]
theorem IsConvexityFamily.isClosed_closureOperator_iff (hC : IsConvexityFamily C) {S : Set α} :
    hC.closureOperator.IsClosed S ↔ S ∈ C :=
  Iff.rfl

end ConvexityHull

/-! ### Extreme Points and Hull–Extreme Inclusion -/

section ConvexityExt

variable {α : Type*} {C : Set (Set α)} {S W : Set α}

/-- The set of *extreme points* of `S : Set α` with respect to `C : Set (Set α)`, consisting of
those `x ∈ S` whose deletion leaves a set `S \ {x} ∈ C`. -/
def convexityExt (C : Set (Set α)) (S : Set α) : Set α :=
  {x ∈ S | S \ {x} ∈ C}

/-- Definitional equality for `Set.convexityExt`. -/
theorem convexityExt_def (C : Set (Set α)) (S : Set α) :
    convexityExt C S = {x ∈ S | S \ {x} ∈ C} :=
  rfl

@[simp, grind =]
theorem mem_convexityExt_iff {x : α} :
    x ∈ convexityExt C S ↔ x ∈ S ∧ S \ {x} ∈ C :=
  Iff.rfl

/-- Every extreme point of `S` belongs to `S`. -/
theorem convexityExt_subset (C : Set (Set α)) (S : Set α) : convexityExt C S ⊆ S :=
  fun _ hx ↦ hx.1

@[simp]
theorem convexityExt_empty (C : Set (Set α)) : convexityExt C ∅ = ∅ := by
  ext x
  simp

/-- **Fundamental hull–extreme inclusion**: for any family `C : Set (Set α)` and any subset
`W : Set α`, every extreme point of `convexityHull C W` belongs to `W`. -/
theorem convexityExt_convexityHull_subset (C : Set (Set α)) (W : Set α) :
    convexityExt C (convexityHull C W) ⊆ W := by
  intro u hu
  rw [mem_convexityExt_iff] at hu
  by_contra huW
  have hsub : W ⊆ convexityHull C W \ {u} :=
    subset_sdiff_singleton (subset_convexityHull C W) huW
  exact (convexityHull_min hsub hu.2 hu.1).2 rfl

end ConvexityExt

/-! ### Convex Geometries, Anti-Exchange, and the Edelman–Jamison Theorem -/

section EdelmanJamison

variable {α : Type*} {C : Set (Set α)}

/-- A family `C : Set (Set α)` is a *convex geometry* (satisfying the Minkowski–Krein–Milman
property) if `C` is an abstract convexity family and every convex set `S ∈ C` equals the convex
hull of its extreme points `convexityHull C (convexityExt C S) = S`. -/
def IsConvexGeometryFamily (C : Set (Set α)) : Prop :=
  IsConvexityFamily C ∧ ∀ ⦃S : Set α⦄, S ∈ C → convexityHull C (convexityExt C S) = S

/-- Definitional equality for `Set.IsConvexGeometryFamily`. -/
theorem isConvexGeometryFamily_def (C : Set (Set α)) :
    IsConvexGeometryFamily C =
      (IsConvexityFamily C ∧ ∀ ⦃S : Set α⦄, S ∈ C → convexityHull C (convexityExt C S) = S) :=
  rfl

/-- Logical characterization of `Set.IsConvexGeometryFamily`. -/
@[grind =]
theorem isConvexGeometryFamily_iff :
    IsConvexGeometryFamily C ↔
      IsConvexityFamily C ∧ ∀ ⦃S : Set α⦄, S ∈ C → convexityHull C (convexityExt C S) = S :=
  Iff.rfl

/-- Every convex geometry is an abstract convexity family. -/
theorem IsConvexGeometryFamily.isConvexityFamily (hCG : IsConvexGeometryFamily C) :
    IsConvexityFamily C :=
  hCG.1

/-- Minkowski–Krein–Milman reconstruction in a convex geometry:
`convexityHull C (convexityExt C S) = S` for every `S ∈ C`. -/
theorem IsConvexGeometryFamily.convexityHull_convexityExt (hCG : IsConvexGeometryFamily C)
    {S : Set α} (hS : S ∈ C) : convexityHull C (convexityExt C S) = S :=
  hCG.2 hS

/-- In a convex geometry, a subset `W ⊆ S` of a convex set `S ∈ C` generates `S` as its convex hull
if and only if `W` contains `convexityExt C S`. -/
theorem IsConvexGeometryFamily.convexityHull_eq_iff_convexityExt_subset
    (hCG : IsConvexGeometryFamily C) {S W : Set α} (hS : S ∈ C) (hWS : W ⊆ S) :
    convexityHull C W = S ↔ convexityExt C S ⊆ W := by
  refine ⟨fun hEq ↦ hEq ▸ convexityExt_convexityHull_subset C W, fun hExt ↦ ?_⟩
  apply subset_antisymm (convexityHull_min hWS hS)
  calc
    S = convexityHull C (convexityExt C S) := (hCG.convexityHull_convexityExt hS).symm
    _ ⊆ convexityHull C W := convexityHull_mono hExt

/-- Every nonempty convex set in a convex geometry possesses at least one extreme point. -/
theorem IsConvexGeometryFamily.convexityExt_nonempty (hCG : IsConvexGeometryFamily C)
    {S : Set α} (hS : S ∈ C) (hne : S.Nonempty) : (convexityExt C S).Nonempty := by
  by_contra! hemp
  have hEq : S = ∅ := by
    rw [← hCG.convexityHull_convexityExt hS, hemp,
      convexityHull_empty hCG.isConvexityFamily.empty_mem]
  exact not_nonempty_empty (hEq ▸ hne)

/-- The *anti-exchange property* for `C : Set (Set α)`: for every convex set `S ∈ C` and any two
distinct points `x, y ∉ S`, if `x ∈ convexityHull C (insert y S)`, then
`y ∉ convexityHull C (insert x S)`. -/
def HasAntiExchange (C : Set (Set α)) : Prop :=
  ∀ ⦃S : Set α⦄, S ∈ C → ∀ ⦃x y : α⦄, x ∉ S → y ∉ S → x ≠ y →
    x ∈ convexityHull C (insert y S) → y ∉ convexityHull C (insert x S)

/-- Definitional equality for `Set.HasAntiExchange`. -/
theorem hasAntiExchange_def (C : Set (Set α)) :
    HasAntiExchange C =
      (∀ ⦃S : Set α⦄, S ∈ C → ∀ ⦃x y : α⦄, x ∉ S → y ∉ S → x ≠ y →
        x ∈ convexityHull C (insert y S) → y ∉ convexityHull C (insert x S)) :=
  rfl

/-- Logical characterization of `Set.HasAntiExchange`. -/
@[grind =]
theorem hasAntiExchange_iff :
    HasAntiExchange C ↔
      ∀ ⦃S : Set α⦄, S ∈ C → ∀ ⦃x y : α⦄, x ∉ S → y ∉ S → x ≠ y →
        x ∈ convexityHull C (insert y S) → y ∉ convexityHull C (insert x S) :=
  Iff.rfl

/-- Unconditional forward direction of Edelman–Jamison: every convex geometry (on a finite or
infinite ground type `α`) satisfies the anti-exchange property. -/
theorem IsConvexGeometryFamily.hasAntiExchange (hCG : IsConvexGeometryFamily C) :
    HasAntiExchange C := by
  intro S hS x y _ hyS hxy hxK hyL
  set K := convexityHull C (insert y S)
  set L := convexityHull C (insert x S)
  have hKC : K ∈ C := convexityHull_mem hCG.isConvexityFamily (insert y S)
  have hLC : L ∈ C := convexityHull_mem hCG.isConvexityFamily (insert x S)
  have hSK : S ⊆ K := (subset_insert y S).trans (subset_convexityHull C (insert y S))
  have hSL : S ⊆ L := (subset_insert x S).trans (subset_convexityHull C (insert x S))
  have hLK : L ⊆ K := convexityHull_min (insert_subset hxK hSK) hKC
  have hKL : K ⊆ L := convexityHull_min (insert_subset hyL hSL) hLC
  have hEq : K = L := subset_antisymm hKL hLK
  have hExtY : convexityExt C K ⊆ insert y S := convexityExt_convexityHull_subset C (insert y S)
  have hExtX : convexityExt C K ⊆ insert x S := by
    rw [hEq]
    exact convexityExt_convexityHull_subset C (insert x S)
  have hExtS : convexityExt C K ⊆ S := by
    intro u hu
    rcases hExtY hu with rfl | huS
    · rcases hExtX hu with hux | huS
      · exact absurd hux.symm hxy
      · exact huS
    · exact huS
  have hKS : K ⊆ S := by
    calc
      K = convexityHull C (convexityExt C K) := (hCG.convexityHull_convexityExt hKC).symm
      _ ⊆ convexityHull C S := convexityHull_mono hExtS
      _ = S := convexityHull_eq_self hS
  exact hyS (hKS (subset_convexityHull C (insert y S) (mem_insert y S)))

/-- **Edelman–Jamison Theorem** (Edelman, 1980; Farber–Jamison, 1986): an abstract convexity family
`C` on a finite type `α` is a convex geometry if and only if `C` satisfies the anti-exchange
property. -/
theorem isConvexGeometryFamily_iff_hasAntiExchange [Finite α] (hC : IsConvexityFamily C) :
    IsConvexGeometryFamily C ↔ HasAntiExchange C := by
  refine ⟨IsConvexGeometryFamily.hasAntiExchange, fun hAE ↦ ⟨hC, fun S hS ↦ ?_⟩⟩
  set H := convexityHull C (convexityExt C S)
  have hHC : H ∈ C := convexityHull_mem hC (convexityExt C S)
  have hHS : H ⊆ S := convexityHull_min (convexityExt_subset C S) hS
  by_contra hne
  have hHss : H ⊂ S := ssubset_of_subset_of_ne hHS hne
  let F : Set (Set α) := {T ∈ C | H ⊆ T ∧ T ⊂ S}
  have hFne : F.Nonempty := ⟨H, hHC, Subset.rfl, hHss⟩
  obtain ⟨M, ⟨hMC, hHM, hMss⟩, hMmax⟩ := F.toFinite.exists_maximal hFne
  have hHullEq : ∀ ⦃z : α⦄, z ∈ S \ M → convexityHull C (insert z M) = S := by
    intro z hz
    have hzKC : convexityHull C (insert z M) ∈ C := convexityHull_mem hC (insert z M)
    have hzKS : convexityHull C (insert z M) ⊆ S :=
      convexityHull_min (insert_subset hz.1 hMss.subset) hS
    by_contra hKNe
    have hKF : convexityHull C (insert z M) ∈ F :=
      ⟨hzKC, hHM.trans ((subset_insert z M).trans (subset_convexityHull C (insert z M))),
        ssubset_of_subset_of_ne hzKS hKNe⟩
    have hMK : M ⊆ convexityHull C (insert z M) :=
      (subset_insert z M).trans (subset_convexityHull C (insert z M))
    have hKM : convexityHull C (insert z M) ⊆ M := hMmax hKF hMK
    exact hz.2 (hKM (subset_convexityHull C (insert z M) (mem_insert z M)))
  obtain ⟨x, hx⟩ : (S \ M).Nonempty := ne_empty_iff_nonempty.mp
    fun hemp ↦ hMss.not_subset (sdiff_eq_empty.mp hemp)
  by_cases huniq : ∀ y ∈ S \ M, y = x
  · have hSdiff : S \ {x} = M := by
      ext u
      simp only [mem_sdiff, mem_singleton_iff]
      refine ⟨fun ⟨huS, hux⟩ ↦ ?_, fun huM ↦ ⟨hMss.subset huM, fun hux ↦ hx.2 (hux ▸ huM)⟩⟩
      by_contra huM
      exact hux (huniq u ⟨huS, huM⟩)
    have hxExt : x ∈ convexityExt C S := ⟨hx.1, hSdiff ▸ hMC⟩
    exact hx.2 (hHM (subset_convexityHull C (convexityExt C S) hxExt))
  · push Not at huniq
    obtain ⟨y, hy, hyx⟩ := huniq
    have hxIn : x ∈ convexityHull C (insert y M) := by
      rw [hHullEq hy]
      exact hx.1
    have hyIn : y ∈ convexityHull C (insert x M) := by
      rw [hHullEq hx]
      exact hy.1
    exact hAE hMC hx.2 hy.2 hyx.symm hxIn hyIn

end EdelmanJamison

/-! ### Concrete Witnesses on `Fin 3` -/

section Witnesses

/-- The chain convexity `{∅, {0}, {0, 1}, Set.univ}` on `Fin 3`, witnessing a concrete convex
geometry. -/
def chainConvexityFin3 : Set (Set (Fin 3)) :=
  {∅, {0}, {0, 1}, Set.univ}

/-- Definitional equality for `Set.chainConvexityFin3`. -/
theorem chainConvexityFin3_def :
    chainConvexityFin3 = {∅, {0}, {0, 1}, Set.univ} :=
  rfl

@[simp, grind =]
theorem mem_chainConvexityFin3_iff {S : Set (Fin 3)} :
    S ∈ chainConvexityFin3 ↔ S = ∅ ∨ S = {0} ∨ S = {0, 1} ∨ S = Set.univ :=
  Iff.rfl

private lemma chainConvexityFin3_total {S T : Set (Fin 3)} (hS : S ∈ chainConvexityFin3)
    (hT : T ∈ chainConvexityFin3) : S ⊆ T ∨ T ⊆ S := by
  rcases hS with rfl | rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact Or.inl (empty_subset _)
    | exact Or.inr (empty_subset _)
    | exact Or.inl (subset_univ _)
    | exact Or.inr (subset_univ _)
    | exact Or.inl Subset.rfl
    | solve | (left; intro x hx; fin_cases x <;> simp_all)
    | solve | (right; intro x hx; fin_cases x <;> simp_all)

/-- `chainConvexityFin3` is an abstract convexity family on `Fin 3`. -/
theorem isConvexityFamily_chainConvexityFin3 : IsConvexityFamily chainConvexityFin3 := by
  refine isConvexityFamily_of_finite (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) fun S T hS hT ↦ ?_
  rcases chainConvexityFin3_total hS hT with h | h
  · rwa [inter_eq_self_of_subset_left h]
  · rwa [inter_eq_self_of_subset_right h]

/-- The extreme-point set of `{0}` in `chainConvexityFin3` is `{0}`. -/
@[simp, grind =]
theorem convexityExt_chainConvexityFin3_zero :
    convexityExt chainConvexityFin3 {0} = {0} := by
  ext x
  fin_cases x <;> simp

/-- The extreme-point set of `{0, 1}` in `chainConvexityFin3` is `{1}`. -/
@[simp, grind =]
theorem convexityExt_chainConvexityFin3_zero_one :
    convexityExt chainConvexityFin3 {0, 1} = {1} := by
  ext x
  fin_cases x
  · refine ⟨fun ⟨_, h⟩ ↦ False.elim ?_, fun h ↦ absurd (mem_singleton_iff.mp h) (by decide)⟩
    change ({0, 1} : Set (Fin 3)) \ {0} ∈ chainConvexityFin3 at h
    rw [mem_chainConvexityFin3_iff] at h
    rcases h with h | h | h | h
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
  · have hdiff1 : ({0, 1} : Set (Fin 3)) \ {1} = {0} := by
      ext y; fin_cases y <;> simp
    simp [hdiff1]
  · simp

/-- The extreme-point set of `Set.univ` in `chainConvexityFin3` is `{2}`. -/
@[simp, grind =]
theorem convexityExt_chainConvexityFin3_univ :
    convexityExt chainConvexityFin3 Set.univ = {2} := by
  ext x
  fin_cases x
  · refine ⟨fun ⟨_, h⟩ ↦ False.elim ?_, fun h ↦ absurd (mem_singleton_iff.mp h) (by decide)⟩
    change (Set.univ : Set (Fin 3)) \ {0} ∈ chainConvexityFin3 at h
    rw [mem_chainConvexityFin3_iff] at h
    rcases h with h | h | h | h
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
  · refine ⟨fun ⟨_, h⟩ ↦ False.elim ?_, fun h ↦ absurd (mem_singleton_iff.mp h) (by decide)⟩
    change (Set.univ : Set (Fin 3)) \ {1} ∈ chainConvexityFin3 at h
    rw [mem_chainConvexityFin3_iff] at h
    rcases h with h | h | h | h
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
    · exact absurd (Set.ext_iff.mp h 2) (by simp)
    · exact absurd (Set.ext_iff.mp h 2) (by simp)
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
  · have hdiff2 : (Set.univ : Set (Fin 3)) \ {2} = {0, 1} := by
      ext y; fin_cases y <;> simp
    simp [hdiff2]

/-- The convex hull of `{0}` in `chainConvexityFin3` is `{0}`. -/
@[simp, grind =]
theorem convexityHull_chainConvexityFin3_zero :
    convexityHull chainConvexityFin3 {0} = {0} :=
  convexityHull_eq_self (Or.inr (Or.inl rfl))

/-- The convex hull of `{1}` in `chainConvexityFin3` is `{0, 1}`. -/
@[simp, grind =]
theorem convexityHull_chainConvexityFin3_one :
    convexityHull chainConvexityFin3 {1} = {0, 1} := by
  apply subset_antisymm (convexityHull_min (by intro x hx; simp_all) (Or.inr (Or.inr (Or.inl rfl))))
  intro x hx
  rw [mem_convexityHull_iff]
  intro T hT h1T
  have h1mem : (1 : Fin 3) ∈ T := h1T (mem_singleton 1)
  rcases hT with rfl | rfl | rfl | rfl
  · simp at h1mem
  · simp at h1mem
  · exact hx
  · exact mem_univ x

/-- The convex hull of `{2}` in `chainConvexityFin3` is `Set.univ`. -/
@[simp, grind =]
theorem convexityHull_chainConvexityFin3_two :
    convexityHull chainConvexityFin3 {2} = Set.univ := by
  apply subset_antisymm (subset_univ _)
  intro x _
  rw [mem_convexityHull_iff]
  intro T hT h2T
  have h2mem : (2 : Fin 3) ∈ T := h2T (mem_singleton 2)
  rcases hT with rfl | rfl | rfl | rfl
  · simp at h2mem
  · simp at h2mem
  · simp at h2mem
  · exact mem_univ x

/-- `chainConvexityFin3` is a convex geometry on `Fin 3`. -/
theorem isConvexGeometryFamily_chainConvexityFin3 : IsConvexGeometryFamily chainConvexityFin3 := by
  refine ⟨isConvexityFamily_chainConvexityFin3, fun S hS ↦ ?_⟩
  rcases hS with rfl | rfl | rfl | rfl
  · simp [convexityHull_empty isConvexityFamily_chainConvexityFin3.empty_mem]
  · rw [convexityExt_chainConvexityFin3_zero, convexityHull_chainConvexityFin3_zero]
  · rw [convexityExt_chainConvexityFin3_zero_one, convexityHull_chainConvexityFin3_one]
  · rw [convexityExt_chainConvexityFin3_univ, convexityHull_chainConvexityFin3_two]

/-- `chainConvexityFin3` satisfies the anti-exchange property. -/
theorem hasAntiExchange_chainConvexityFin3 : HasAntiExchange chainConvexityFin3 :=
  isConvexGeometryFamily_chainConvexityFin3.hasAntiExchange

/-- The six-set convexity `{∅, {0}, {1}, {2}, {0, 1}, Set.univ}` on `Fin 3`, in which every
nonempty convex set possesses at least one extreme point yet `Set.univ` is not the convex hull of
its unique extreme point `2`. -/
def nonAntiExchangeConvexityFin3 : Set (Set (Fin 3)) :=
  {∅, {0}, {1}, {2}, {0, 1}, Set.univ}

/-- Definitional equality for `Set.nonAntiExchangeConvexityFin3`. -/
theorem nonAntiExchangeConvexityFin3_def :
    nonAntiExchangeConvexityFin3 = {∅, {0}, {1}, {2}, {0, 1}, Set.univ} :=
  rfl

@[simp, grind =]
theorem mem_nonAntiExchangeConvexityFin3_iff {S : Set (Fin 3)} :
    S ∈ nonAntiExchangeConvexityFin3 ↔
      S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨ S = Set.univ :=
  Iff.rfl

private lemma singleton_inter_mem_nonAntiExchange {a : Fin 3}
    (ha : ({a} : Set (Fin 3)) ∈ nonAntiExchangeConvexityFin3) (T : Set (Fin 3)) :
    ({a} : Set (Fin 3)) ∩ T ∈ nonAntiExchangeConvexityFin3 := by
  by_cases hmem : a ∈ T
  · rwa [inter_eq_self_of_subset_left (singleton_subset_iff.mpr hmem)]
  · rw [Disjoint.inter_eq (disjoint_singleton_left.mpr hmem)]
    exact Or.inl rfl

/-- `nonAntiExchangeConvexityFin3` is an abstract convexity family on `Fin 3`. -/
theorem isConvexityFamily_nonAntiExchangeConvexityFin3 :
    IsConvexityFamily nonAntiExchangeConvexityFin3 := by
  refine isConvexityFamily_of_finite (Or.inl rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) fun S T hS hT ↦ ?_
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact singleton_inter_mem_nonAntiExchange (by simp) T
  · exact singleton_inter_mem_nonAntiExchange (by simp) T
  · exact singleton_inter_mem_nonAntiExchange (by simp) T
  · rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [inter_comm]; exact singleton_inter_mem_nonAntiExchange (by simp) {0, 1}
    · rw [inter_comm]; exact singleton_inter_mem_nonAntiExchange (by simp) {0, 1}
    · rw [inter_comm]; exact singleton_inter_mem_nonAntiExchange (by simp) {0, 1}
    · simp
    · simp
  · simpa using hT

/-- Every nonempty convex set `S ∈ nonAntiExchangeConvexityFin3` has a nonempty set of extreme
points, showing that extreme-point non-emptiness alone does not characterize convex geometries. -/
theorem convexityExt_nonempty_of_mem_nonAntiExchangeConvexityFin3 (S : Set (Fin 3))
    (hS : S ∈ nonAntiExchangeConvexityFin3) (hne : S.Nonempty) :
    (convexityExt nonAntiExchangeConvexityFin3 S).Nonempty := by
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_nonempty_empty hne).elim
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · have hdiff1 : ({0, 1} : Set (Fin 3)) \ {1} = {0} := by
      ext x; fin_cases x <;> simp
    exact ⟨1, by simp, hdiff1 ▸ by simp⟩
  · have hdiff2 : (Set.univ : Set (Fin 3)) \ {2} = {0, 1} := by
      ext x; fin_cases x <;> simp
    exact ⟨2, mem_univ 2, hdiff2 ▸ by simp⟩

/-- The unique extreme point of `Set.univ` in `nonAntiExchangeConvexityFin3` is `2`. -/
theorem convexityExt_nonAntiExchangeConvexityFin3_univ :
    convexityExt nonAntiExchangeConvexityFin3 Set.univ = {2} := by
  ext x
  fin_cases x
  · refine ⟨fun ⟨_, h⟩ ↦ False.elim ?_, fun h ↦ absurd (mem_singleton_iff.mp h) (by decide)⟩
    change (Set.univ : Set (Fin 3)) \ {0} ∈ nonAntiExchangeConvexityFin3 at h
    rw [mem_nonAntiExchangeConvexityFin3_iff] at h
    rcases h with h | h | h | h | h | h
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 2) (by simp)
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
    · exact absurd (Set.ext_iff.mp h 2) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
  · refine ⟨fun ⟨_, h⟩ ↦ False.elim ?_, fun h ↦ absurd (mem_singleton_iff.mp h) (by decide)⟩
    change (Set.univ : Set (Fin 3)) \ {1} ∈ nonAntiExchangeConvexityFin3 at h
    rw [mem_nonAntiExchangeConvexityFin3_iff] at h
    rcases h with h | h | h | h | h | h
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
    · exact absurd (Set.ext_iff.mp h 2) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
    · exact absurd (Set.ext_iff.mp h 0) (by simp)
    · exact absurd (Set.ext_iff.mp h 2) (by simp)
    · exact absurd (Set.ext_iff.mp h 1) (by simp)
  · have hdiff2 : (Set.univ : Set (Fin 3)) \ {2} = {0, 1} := by
      ext y; fin_cases y <;> simp
    simp [hdiff2]

/-- In `nonAntiExchangeConvexityFin3`, the convex hull of the extreme points of `Set.univ` is `{2}`,
strictly smaller than `Set.univ`. -/
theorem convexityHull_convexityExt_nonAntiExchangeConvexityFin3_univ :
    convexityHull nonAntiExchangeConvexityFin3
      (convexityExt nonAntiExchangeConvexityFin3 Set.univ) = {2} := by
  rw [convexityExt_nonAntiExchangeConvexityFin3_univ]
  exact convexityHull_eq_self (by simp)

/-- `nonAntiExchangeConvexityFin3` is *not* a convex geometry on `Fin 3`. -/
theorem not_isConvexGeometryFamily_nonAntiExchangeConvexityFin3 :
    ¬ IsConvexGeometryFamily nonAntiExchangeConvexityFin3 := by
  intro hCG
  have hEq := hCG.convexityHull_convexityExt (show Set.univ ∈ nonAntiExchangeConvexityFin3 by simp)
  rw [convexityHull_convexityExt_nonAntiExchangeConvexityFin3_univ] at hEq
  have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hEq ▸ mem_univ 0
  simp at h0

/-- `nonAntiExchangeConvexityFin3` violates the anti-exchange property (explicitly witnessed on
`S = {2}` with `x = 0` and `y = 1`). -/
theorem not_hasAntiExchange_nonAntiExchangeConvexityFin3 :
    ¬ HasAntiExchange nonAntiExchangeConvexityFin3 := by
  intro hAE
  have hS : ({2} : Set (Fin 3)) ∈ nonAntiExchangeConvexityFin3 := by simp
  have hx0 : (0 : Fin 3) ∈ convexityHull nonAntiExchangeConvexityFin3 (insert 1 {2}) := by
    rw [mem_convexityHull_iff]
    intro T hT hsub
    have h1 : (1 : Fin 3) ∈ T := hsub (mem_insert 1 {2})
    have h2 : (2 : Fin 3) ∈ T := hsub (mem_insert_of_mem 1 (mem_singleton 2))
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · simp at h1
    · simp at h1
    · simp at h2
    · simp at h1
    · simp at h2
    · exact mem_univ 0
  have hy1 : (1 : Fin 3) ∈ convexityHull nonAntiExchangeConvexityFin3 (insert 0 {2}) := by
    rw [mem_convexityHull_iff]
    intro T hT hsub
    have h0 : (0 : Fin 3) ∈ T := hsub (mem_insert 0 {2})
    have h2 : (2 : Fin 3) ∈ T := hsub (mem_insert_of_mem 0 (mem_singleton 2))
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
    · simp at h0
    · simp at h2
    · simp at h0
    · simp at h0
    · simp at h2
    · exact mem_univ 1
  exact hAE hS (by simp) (by simp) (by decide) hx0 hy1

end Witnesses

end Set
