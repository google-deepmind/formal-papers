module

public import Mathlib.Data.Finset.SDiff
public import Mathlib.Order.Closure
public import Mathlib.Order.Setoid.Partition

import Mathlib.Data.Finset.Powerset

/-!
# Violator Spaces, Co-Violator Spaces, and Complement Duality

This module develops finite violator mappings (Gärtner–Matoušek–Rüst–Škovroň, 2008), extensive
violator operators (Kempner–Levit, 2018), contracting and outcast / Aizerman co-violator operators
(Monjardet–Raderanirina, 2001; Kempner–Levit, 2021), Korte–Lovász–Schrader cospanning equivalence
relations and equivalence classes, and Boolean complementation duality directly on canonical
`Finset α` carriers without wrapper structures.

Given a ground set `E : Finset α` on a type `α`:
- `PaperLib.Finset.cospanningSetoid E σ` and `PaperLib.Finset.cospanningClass E σ A` model the
  cospanning equivalence relation `σ X = σ Y` on `E.powerset` and its equivalence classes
  `[A]_σ ⊆ E.powerset`.
- `PaperLib.Finset.IsViolatorMap E ν` models a Gärtner–Matoušek–Rüst–Škovroň violator mapping
  satisfying ground containment `ν X ⊆ E`, consistency `Disjoint X (ν X)` (**V11**), and locality
  `X ⊆ Y → Y ⊆ E → Disjoint Y (ν X) → ν X = ν Y` (**V22**).
- `PaperLib.Finset.IsViolatorOp E φ` models a Kempner–Levit violator operator satisfying ground
  containment `φ X ⊆ E`, extensivity `X ⊆ φ X` (**V1**), and self-convexity
  `X ⊆ Y → Y ⊆ φ X → φ X = φ Y` (**V2**), with complementary operator
  `PaperLib.Finset.violatorComplOp E ν := fun X ↦ E \ ν X` establishing the exact equivalence
  between `IsViolatorMap` and `IsViolatorOp` and equality of their cospanning relations.
- `PaperLib.Finset.IsContractingOp E c`, `PaperLib.Finset.HasOutcast E c`, and
  `PaperLib.Finset.IsCoViolatorOp E c` model contracting (**CV1**), outcast/Aizerman (**CV2**), and
  co-violator operators, together with the interior complement operator
  `PaperLib.Finset.interiorDualOp E φ := fun X ↦ E \ φ (E \ X)`, proving that `(E, φ)` is a
  violator space iff `(E, c_φ)` is a co-violator space and constructing the explicit complementation
  bijection `[X]_φ ≃ [E \ X]_{c_φ}`.

## Main definitions

- `PaperLib.Finset.IsCospanning`, `PaperLib.Finset.cospanningSetoid`,
  `PaperLib.Finset.cospanningClass`: cospanning relation, bundled `Setoid E.powerset`, and
  cospanning equivalence classes in `E.powerset`.
- `PaperLib.Finset.IsExtensiveOp`, `PaperLib.Finset.IsViolatorMap`,
  `PaperLib.Finset.IsViolatorOp`, `PaperLib.Finset.violatorComplOp`: extensive operators, violator
  mappings, violator operators, and the complementary non-violator operator.
- `PaperLib.Finset.IsContractingOp`, `PaperLib.Finset.HasOutcast`,
  `PaperLib.Finset.IsCoViolatorOp`, `PaperLib.Finset.interiorDualOp`,
  `PaperLib.Finset.cospanningClassComplEquiv`: contracting and outcast operators, co-violator
  operators, interior complement dual, and cospanning class bijection.

## Main results

- `PaperLib.Finset.isViolatorOp_violatorComplOp_iff`,
  `PaperLib.Finset.isViolatorMap_violatorComplOp_iff`,
  `PaperLib.Finset.cospanningSetoid_violatorComplOp_of_subset`,
  `PaperLib.Finset.cospanningClass_violatorComplOp_of_subset`: complementation equivalence between
  violator mappings and violator operators, and coincidence of cospanning relations.
- `PaperLib.Finset.IsViolatorOp.idempotent`, `PaperLib.Finset.IsViolatorOp.union_eq_of_eq`,
  `PaperLib.Finset.IsViolatorOp.convexity`,
  `PaperLib.Finset.isViolatorOp_univ_of_closureOperator`: idempotence, union stability,
  order-convexity, and closure-operator specialization.
- `PaperLib.Finset.IsCoViolatorOp.idempotent`, `PaperLib.Finset.IsCoViolatorOp.inter_eq_of_eq`,
  `PaperLib.Finset.IsCoViolatorOp.coConvexity`: idempotence, intersection stability, and
  co-convexity of co-violator operators.
- `PaperLib.Finset.isContractingOp_interiorDualOp_iff`,
  `PaperLib.Finset.isCoViolatorOp_interiorDualOp_iff`,
  `PaperLib.Finset.mem_cospanningClass_interiorDualOp_iff`: interior complementation duality.

## References

- B. Gärtner, J. Matoušek, L. Rüst, and P. Škovroň, *Violator spaces: Structure and algorithms*,
  Discrete Appl. Math. **156** (2008), 2124–2141, `doi:10.1016/j.dam.2007.08.048`.
- B. Korte, L. Lovász, and R. Schrader, *Greedoids*, Algorithms and Combinatorics, vol. 4,
  Springer, Berlin, 1991, `doi:10.1007/978-3-642-58191-5`.
- P. H. Edelman and R. E. Jamison, *The theory of convex geometries*, Geom. Dedicata **19** (1985),
  247–270, `doi:10.1007/bf00149365`.
- B. Monjardet and V. Raderanirina, *The duality between the anti-exchange closure operators and
  the path independent choice operators on a finite set*, Math. Soc. Sci. **41** (2001), 131–150,
  `doi:10.1016/s0165-4896(00)00059-7`.
- Y. Kempner and V. E. Levit, *Geometry of violator spaces*, Discrete Appl. Math. **246** (2018),
  98–104, `doi:10.1016/j.dam.2017.07.018`.
* Yulia Kempner, Vadim E. Levit, *Cospanning characterizations of violator and co-violator
  spaces*, arXiv:2105.05074 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Finset

open _root_.Finset hiding sdiff_sdiff_eq_self

variable {α β : Type*}

/-! ### Cospanning Equivalence Relations and Classes -/

section Cospanning

/-- Two finite sets `X, Y : Finset α` are *cospanning* under an operator `σ : Finset α → β`
(Korte–Lovász–Schrader, 1991) if `σ X = σ Y`. -/
def IsCospanning (σ : Finset α → β) (X Y : Finset α) : Prop :=
  σ X = σ Y

@[simp, grind =]
theorem isCospanning_iff {σ : Finset α → β} {X Y : Finset α} :
    IsCospanning σ X Y ↔ σ X = σ Y := by
  rfl

/-- Reflexivity of `PaperLib.Finset.IsCospanning`. -/
@[refl]
theorem IsCospanning.refl (σ : Finset α → β) (X : Finset α) : IsCospanning σ X X := by
  rfl

/-- Symmetry of `PaperLib.Finset.IsCospanning`. -/
@[symm]
theorem IsCospanning.symm {σ : Finset α → β} {X Y : Finset α} (h : IsCospanning σ X Y) :
    IsCospanning σ Y X :=
  Eq.symm h

/-- Transitivity of `PaperLib.Finset.IsCospanning`. -/
@[trans]
theorem IsCospanning.trans {σ : Finset α → β} {X Y Z : Finset α} (hXY : IsCospanning σ X Y)
    (hYZ : IsCospanning σ Y Z) : IsCospanning σ X Z :=
  Eq.trans hXY hYZ

/-- The cospanning equivalence relation induced by an operator `σ : Finset α → β` on the subsets
`E.powerset` of a finite ground set `E : Finset α`. -/
@[expose, instance_reducible]
def cospanningSetoid (E : Finset α) (σ : Finset α → β) : Setoid E.powerset :=
  Setoid.ker (fun X : E.powerset ↦ σ X.val)

/-- Two elements of `E.powerset` are related by `cospanningSetoid E σ` iff they have the same
`σ`-value. -/
theorem cospanningSetoid_rel_iff {E : Finset α} {σ : Finset α → β} {X Y : E.powerset} :
    (cospanningSetoid E σ).r X Y ↔ σ X.val = σ Y.val :=
  Iff.rfl

/-- The cospanning equivalence class `[A]_σ = {X ⊆ E | σ X = σ A}` of `A` inside subsets of `E`,
modeled as a `Set (Finset α)`. -/
def cospanningClass (E : Finset α) (σ : Finset α → β) (A : Finset α) : Set (Finset α) :=
  {X : Finset α | X ⊆ E ∧ σ X = σ A}

@[simp, grind =]
theorem mem_cospanningClass_iff {E : Finset α} {σ : Finset α → β} {A X : Finset α} :
    X ∈ cospanningClass E σ A ↔ X ⊆ E ∧ σ X = σ A :=
  Iff.rfl

/-- Every subset `A ⊆ E` belongs to its own cospanning equivalence class `cospanningClass E σ A`. -/
theorem self_mem_cospanningClass {E : Finset α} (σ : Finset α → β) {A : Finset α} (hA : A ⊆ E) :
    A ∈ cospanningClass E σ A :=
  ⟨hA, rfl⟩

/-- Every member of `cospanningClass E σ A` is contained in `E`. -/
theorem subset_of_mem_cospanningClass {E : Finset α} {σ : Finset α → β} {A X : Finset α}
    (hX : X ∈ cospanningClass E σ A) : X ⊆ E :=
  hX.1

/-- For `A, B ⊆ E`, their cospanning classes in `E` coincide if and only if `σ A = σ B`. -/
theorem cospanningClass_eq_iff {E : Finset α} {σ : Finset α → β} {A B : Finset α}
    (hA : A ⊆ E) :
    cospanningClass E σ A = cospanningClass E σ B ↔ σ A = σ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : A ∈ cospanningClass E σ B := h ▸ self_mem_cospanningClass σ hA
    exact hmem.2
  · ext X
    simp [h]

end Cospanning

/-! ### Violator Mappings and Extensive Violator Operators -/

section ViolatorPredicates

/-- An operator `φ : Finset α → Finset α` is *extensive* on a ground set `E : Finset α` if for
every `X ⊆ E` we have `φ X ⊆ E` and `X ⊆ φ X` (**V1**). -/
def IsExtensiveOp (E : Finset α) (φ : Finset α → Finset α) : Prop :=
  (∀ ⦃X : Finset α⦄, X ⊆ E → φ X ⊆ E) ∧ ∀ ⦃X : Finset α⦄, X ⊆ E → X ⊆ φ X

/-- Characterization of `PaperLib.Finset.IsExtensiveOp`. -/
theorem isExtensiveOp_iff {E : Finset α} {φ : Finset α → Finset α} :
    IsExtensiveOp E φ ↔
      (∀ ⦃X : Finset α⦄, X ⊆ E → φ X ⊆ E) ∧ ∀ ⦃X : Finset α⦄, X ⊆ E → X ⊆ φ X :=
  Iff.rfl

/-- Ground containment for `PaperLib.Finset.IsExtensiveOp`. -/
theorem IsExtensiveOp.subset_ground {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsExtensiveOp E φ) {X : Finset α} (hX : X ⊆ E) : φ X ⊆ E :=
  hφ.1 hX

/-- Extensivity `X ⊆ φ X` (**V1**) for `PaperLib.Finset.IsExtensiveOp`. -/
theorem IsExtensiveOp.subset_apply {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsExtensiveOp E φ) {X : Finset α} (hX : X ⊆ E) : X ⊆ φ X :=
  hφ.2 hX

/-- A mapping `ν : Finset α → Finset α` is a *violator mapping* on `E : Finset α`
(Gärtner–Matoušek–Rüst–Škovroň, 2008) if for all `X, Y ⊆ E`:
- `ν X ⊆ E` (ground containment),
- `Disjoint X (ν X)` (**V11**, consistency: `X ∩ ν(X) = ∅`), and
- `X ⊆ Y → Disjoint Y (ν X) → ν X = ν Y` (**V22**, locality: `Y ∩ ν(X) = ∅ ⇒ ν(X) = ν(Y)`). -/
def IsViolatorMap (E : Finset α) (ν : Finset α → Finset α) : Prop :=
  (∀ ⦃X : Finset α⦄, X ⊆ E → ν X ⊆ E) ∧
    (∀ ⦃X : Finset α⦄, X ⊆ E → Disjoint X (ν X)) ∧
    ∀ ⦃X Y : Finset α⦄, X ⊆ E → Y ⊆ E → X ⊆ Y → Disjoint Y (ν X) → ν X = ν Y

/-- Characterization of `PaperLib.Finset.IsViolatorMap`. -/
theorem isViolatorMap_iff {E : Finset α} {ν : Finset α → Finset α} :
    IsViolatorMap E ν ↔
      (∀ ⦃X : Finset α⦄, X ⊆ E → ν X ⊆ E) ∧
        (∀ ⦃X : Finset α⦄, X ⊆ E → Disjoint X (ν X)) ∧
        ∀ ⦃X Y : Finset α⦄, X ⊆ E → Y ⊆ E → X ⊆ Y → Disjoint Y (ν X) → ν X = ν Y :=
  Iff.rfl

/-- Ground containment for `PaperLib.Finset.IsViolatorMap`. -/
theorem IsViolatorMap.subset_ground {E : Finset α} {ν : Finset α → Finset α}
    (hν : IsViolatorMap E ν) {X : Finset α} (hX : X ⊆ E) : ν X ⊆ E :=
  hν.1 hX

/-- Consistency `Disjoint X (ν X)` (**V11**) for `PaperLib.Finset.IsViolatorMap`. -/
theorem IsViolatorMap.disjoint {E : Finset α} {ν : Finset α → Finset α}
    (hν : IsViolatorMap E ν) {X : Finset α} (hX : X ⊆ E) : Disjoint X (ν X) :=
  hν.2.1 hX

/-- Set-intersection form `X ∩ ν X = ∅` of consistency (**V11**). -/
theorem IsViolatorMap.inter_eq_empty [DecidableEq α] {E : Finset α} {ν : Finset α → Finset α}
    (hν : IsViolatorMap E ν) {X : Finset α} (hX : X ⊆ E) : X ∩ ν X = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (hν.disjoint hX)

/-- Locality (**V22**) for `PaperLib.Finset.IsViolatorMap`. -/
theorem IsViolatorMap.locality {E : Finset α} {ν : Finset α → Finset α}
    (hν : IsViolatorMap E ν) {X Y : Finset α} (hXE : X ⊆ E) (hYE : Y ⊆ E) (hXY : X ⊆ Y)
    (hdisj : Disjoint Y (ν X)) : ν X = ν Y :=
  hν.2.2 hXE hYE hXY hdisj

/-- An operator `φ : Finset α → Finset α` is a *violator operator* on `E : Finset α`
(Kempner–Levit, 2018) if for all `X, Y ⊆ E`:
- `φ X ⊆ E` (ground containment),
- `X ⊆ φ X` (**V1**, extensivity), and
- `X ⊆ Y → Y ⊆ φ X → φ X = φ Y` (**V2**, self-convexity). -/
@[expose]
def IsViolatorOp (E : Finset α) (φ : Finset α → Finset α) : Prop :=
  (∀ ⦃X : Finset α⦄, X ⊆ E → φ X ⊆ E) ∧
    (∀ ⦃X : Finset α⦄, X ⊆ E → X ⊆ φ X) ∧
    ∀ ⦃X Y : Finset α⦄, X ⊆ E → X ⊆ Y → Y ⊆ φ X → φ X = φ Y

/-- Characterization of `PaperLib.Finset.IsViolatorOp`. -/
theorem isViolatorOp_iff {E : Finset α} {φ : Finset α → Finset α} :
    IsViolatorOp E φ ↔
      (∀ ⦃X : Finset α⦄, X ⊆ E → φ X ⊆ E) ∧
        (∀ ⦃X : Finset α⦄, X ⊆ E → X ⊆ φ X) ∧
        ∀ ⦃X Y : Finset α⦄, X ⊆ E → X ⊆ Y → Y ⊆ φ X → φ X = φ Y :=
  Iff.rfl

/-- Ground containment for `PaperLib.Finset.IsViolatorOp`. -/
theorem IsViolatorOp.subset_ground {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) {X : Finset α} (hX : X ⊆ E) : φ X ⊆ E :=
  hφ.1 hX

/-- Extensivity `X ⊆ φ X` (**V1**) for `PaperLib.Finset.IsViolatorOp`. -/
theorem IsViolatorOp.subset_apply {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) {X : Finset α} (hX : X ⊆ E) : X ⊆ φ X :=
  hφ.2.1 hX

/-- Every violator operator on `E` is extensive on `E`. -/
theorem IsViolatorOp.isExtensiveOp {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) : IsExtensiveOp E φ :=
  ⟨hφ.1, hφ.2.1⟩

/-- Self-convexity (**V2**) for `PaperLib.Finset.IsViolatorOp`: `X ⊆ Y ⊆ φ X` implies
`φ X = φ Y`. -/
theorem IsViolatorOp.selfConvex {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) {X Y : Finset α} (hXE : X ⊆ E) (hXY : X ⊆ Y) (hYφ : Y ⊆ φ X) :
    φ X = φ Y :=
  hφ.2.2 hXE hXY hYφ

/-- At the ground set itself, `φ E = E` for any violator operator on `E`. -/
theorem IsViolatorOp.apply_ground {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) : φ E = E :=
  Subset.antisymm (hφ.subset_ground Subset.rfl) (hφ.subset_apply Subset.rfl)

/-- Every violator operator is idempotent on subsets of `E`: `φ (φ X) = φ X`. -/
theorem IsViolatorOp.idempotent {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) {X : Finset α} (hXE : X ⊆ E) : φ (φ X) = φ X :=
  (hφ.selfConvex hXE (hφ.subset_apply hXE) Subset.rfl).symm

/-- **Union stability** of a violator operator: if `X, Y ⊆ E` satisfy
`φ X = φ Y`, then `φ (X ∪ Y) = φ X` (and hence `= φ Y`). -/
theorem IsViolatorOp.union_eq_of_eq [DecidableEq α] {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) {X Y : Finset α} (hXE : X ⊆ E) (hYE : Y ⊆ E) (hXY : φ X = φ Y) :
    φ (X ∪ Y) = φ X := by
  have hYsub : Y ⊆ φ X := hXY ▸ hφ.subset_apply hYE
  exact (hφ.selfConvex hXE subset_union_left (union_subset (hφ.subset_apply hXE) hYsub)).symm

/-- **Order-convexity** of a violator operator: if `X ⊆ Y ⊆ Z ⊆ E` and
`φ X = φ Z`, then `φ Y = φ X` (and hence `φ X = φ Y = φ Z`). -/
theorem IsViolatorOp.convexity {E : Finset α} {φ : Finset α → Finset α}
    (hφ : IsViolatorOp E φ) {X Y Z : Finset α} (hZE : Z ⊆ E) (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (hXZ : φ X = φ Z) : φ Y = φ X := by
  have hXE : X ⊆ E := (hXY.trans hYZ).trans hZE
  have hYφ : Y ⊆ φ X := hYZ.trans (hXZ ▸ hφ.subset_apply hZE)
  exact (hφ.selfConvex hXE hXY hYφ).symm

/-- Every bundled `ClosureOperator (Finset α)` on a finite type `α` defines a violator operator on
`Finset.univ`. -/
theorem isViolatorOp_univ_of_closureOperator [Fintype α] (cl : ClosureOperator (Finset α)) :
    IsViolatorOp Finset.univ cl := by
  refine ⟨fun X _ ↦ subset_univ _, fun X _ ↦ cl.le_closure X, fun X Y _ hXY hYcl ↦ ?_⟩
  exact Subset.antisymm (cl.monotone hXY) (cl.closure_min hYcl (cl.isClosed_closure X))

end ViolatorPredicates

section ViolatorCompl

variable [DecidableEq α]

/-- The complementary set operator `φ(X) = E \ ν(X)` exchanging a violator mapping `ν` and an
extensive violator operator `φ` on `E`. -/
def violatorComplOp (E : Finset α) (ν : Finset α → Finset α) (X : Finset α) : Finset α :=
  E \ ν X

/-- Pointwise evaluation of `PaperLib.Finset.violatorComplOp`. -/
theorem violatorComplOp_apply (E : Finset α) (ν : Finset α → Finset α) (X : Finset α) :
    violatorComplOp E ν X = E \ ν X := by
  rfl

/-- Applying `violatorComplOp E` twice recovers `ν X` whenever `ν X ⊆ E`. -/
theorem violatorComplOp_violatorComplOp_of_subset {E : Finset α} {ν : Finset α → Finset α}
    {X : Finset α} (hsub : ν X ⊆ E) :
    violatorComplOp E (violatorComplOp E ν) X = ν X := by
  simp [violatorComplOp_apply, sdiff_sdiff_eq_self hsub]

/-- For operators `ν` mapping subsets of `E` into subsets of `E`, `violatorComplOp E ν` is a
violator operator (**V1**–**V2**) if and only if `ν` is a violator mapping (**V11**–**V22**). -/
theorem isViolatorOp_violatorComplOp_iff {E : Finset α} {ν : Finset α → Finset α}
    (hsub : ∀ ⦃X : Finset α⦄, X ⊆ E → ν X ⊆ E) :
    IsViolatorOp E (violatorComplOp E ν) ↔ IsViolatorMap E ν := by
  constructor
  · intro hφ
    refine ⟨hsub, fun X hXE ↦ ?_, fun X Y hXE hYE hXY hdisj ↦ ?_⟩
    · have hXsub : X ⊆ E \ ν X := hφ.subset_apply hXE
      exact disjoint_left.mpr fun x hxX hxν ↦ (mem_sdiff.mp (hXsub hxX)).2 hxν
    · have hYsub : Y ⊆ E \ ν X := fun y hyY ↦
        mem_sdiff.mpr ⟨hYE hyY, disjoint_left.mp hdisj hyY⟩
      have heq : E \ ν X = E \ ν Y := hφ.selfConvex hXE hXY hYsub
      calc
        ν X = E \ (E \ ν X) := (sdiff_sdiff_eq_self (hsub hXE)).symm
        _ = E \ (E \ ν Y) := by rw [heq]
        _ = ν Y := sdiff_sdiff_eq_self (hsub hYE)
  · intro hν
    refine ⟨fun X _ ↦ sdiff_subset, fun X hXE x hxX ↦ ?_, fun X Y hXE hXY hYsub ↦ ?_⟩
    · exact mem_sdiff.mpr ⟨hXE hxX, disjoint_left.mp (hν.disjoint hXE) hxX⟩
    · have hYE : Y ⊆ E := hYsub.trans sdiff_subset
      have hdisj : Disjoint Y (ν X) :=
        disjoint_left.mpr fun y hyY hyν ↦ (mem_sdiff.mp (hYsub hyY)).2 hyν
      simp [violatorComplOp_apply, hν.locality hXE hYE hXY hdisj]

/-- Dual equivalence: for operators `φ` mapping subsets of `E` into subsets of `E`,
`violatorComplOp E φ` is a violator mapping (**V11**–**V22**) if and only if `φ` is a violator
operator (**V1**–**V2**). -/
theorem isViolatorMap_violatorComplOp_iff {E : Finset α} {φ : Finset α → Finset α}
    (hsub : ∀ ⦃X : Finset α⦄, X ⊆ E → φ X ⊆ E) :
    IsViolatorMap E (violatorComplOp E φ) ↔ IsViolatorOp E φ := by
  rw [← isViolatorOp_violatorComplOp_iff (ν := violatorComplOp E φ) (fun X _ ↦ sdiff_subset)]
  have hcongr : ∀ ⦃X : Finset α⦄, X ⊆ E → violatorComplOp E (violatorComplOp E φ) X = φ X :=
    fun X hXE ↦ violatorComplOp_violatorComplOp_of_subset (hsub hXE)
  refine ⟨fun h ↦ ⟨hsub, fun X hXE ↦ hcongr hXE ▸ h.subset_apply hXE,
      fun X Y hXE hXY hYφ ↦ ?_⟩,
    fun h ↦ ⟨fun X _ ↦ sdiff_subset, fun X hXE ↦ (hcongr hXE).symm ▸ h.subset_apply hXE,
      fun X Y hXE hXY hYφ ↦ ?_⟩⟩
  · have hYE : Y ⊆ E := hYφ.trans (hsub hXE)
    have hY' : Y ⊆ violatorComplOp E (violatorComplOp E φ) X := (hcongr hXE).symm ▸ hYφ
    exact (hcongr hXE).symm.trans ((h.selfConvex hXE hXY hY').trans (hcongr hYE))
  · have hY' : Y ⊆ φ X := hcongr hXE ▸ hYφ
    have hYE : Y ⊆ E := hY'.trans (hsub hXE)
    exact (hcongr hXE).trans ((h.selfConvex hXE hXY hY').trans (hcongr hYE).symm)

/-- The cospanning equivalence relation of `φ = violatorComplOp E ν` coincides with the cospanning
equivalence relation of `ν` whenever `ν` maps subsets of `E` into subsets of `E`. -/
theorem cospanningSetoid_violatorComplOp_of_subset {E : Finset α} {ν : Finset α → Finset α}
    (hsub : ∀ ⦃X : Finset α⦄, X ⊆ E → ν X ⊆ E) :
    cospanningSetoid E (violatorComplOp E ν) = cospanningSetoid E ν := by
  ext ⟨X, hX⟩ ⟨Y, hY⟩
  have hXE : X ⊆ E := mem_powerset.mp hX
  have hYE : Y ⊆ E := mem_powerset.mp hY
  simp only [cospanningSetoid_rel_iff, violatorComplOp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  calc
    ν X = E \ (E \ ν X) := (sdiff_sdiff_eq_self (hsub hXE)).symm
    _ = E \ (E \ ν Y) := by rw [h]
    _ = ν Y := sdiff_sdiff_eq_self (hsub hYE)

/-- The cospanning equivalence classes of `φ = violatorComplOp E ν` coincide with those of `ν`. -/
theorem cospanningClass_violatorComplOp_of_subset {E : Finset α} {ν : Finset α → Finset α}
    (hsub : ∀ ⦃X : Finset α⦄, X ⊆ E → ν X ⊆ E) {A : Finset α} (hAE : A ⊆ E) :
    cospanningClass E (violatorComplOp E ν) A = cospanningClass E ν A := by
  ext X
  simp only [mem_cospanningClass_iff, violatorComplOp_apply]
  refine ⟨fun ⟨hXE, h⟩ ↦ ⟨hXE, ?_⟩, fun ⟨hXE, h⟩ ↦ ⟨hXE, by rw [h]⟩⟩
  calc
    ν X = E \ (E \ ν X) := (sdiff_sdiff_eq_self (hsub hXE)).symm
    _ = E \ (E \ ν A) := by rw [h]
    _ = ν A := sdiff_sdiff_eq_self (hsub hAE)

end ViolatorCompl

/-! ### Co-Violator Spaces and Interior Complement Duality -/

section CoViolatorPredicates

/-- An operator `c : Finset α → Finset α` is *contracting* on `E : Finset α` (**CV1**) if
`c X ⊆ X` for every `X ⊆ E`. -/
@[expose]
def IsContractingOp (E : Finset α) (c : Finset α → Finset α) : Prop :=
  ∀ ⦃X : Finset α⦄, X ⊆ E → c X ⊆ X

/-- Characterization of `PaperLib.Finset.IsContractingOp`. -/
theorem isContractingOp_iff {E : Finset α} {c : Finset α → Finset α} :
    IsContractingOp E c ↔ ∀ ⦃X : Finset α⦄, X ⊆ E → c X ⊆ X :=
  Iff.rfl

/-- Contracting inclusion `c X ⊆ X` (**CV1**) for `PaperLib.Finset.IsContractingOp`. -/
theorem IsContractingOp.apply_subset {E : Finset α} {c : Finset α → Finset α}
    (hc : IsContractingOp E c) {X : Finset α} (hXE : X ⊆ E) : c X ⊆ X :=
  hc hXE

/-- Every contracting operator on `E` maps subsets of `E` into subsets of `E`. -/
theorem IsContractingOp.subset_ground {E : Finset α} {c : Finset α → Finset α}
    (hc : IsContractingOp E c) {X : Finset α} (hXE : X ⊆ E) : c X ⊆ E :=
  (hc hXE).trans hXE

/-- At `∅`, any contracting operator satisfies `c ∅ = ∅`. -/
theorem IsContractingOp.apply_empty {E : Finset α} {c : Finset α → Finset α}
    (hc : IsContractingOp E c) : c ∅ = ∅ :=
  subset_empty.mp (hc (empty_subset E))

/-- An operator `c : Finset α → Finset α` satisfies the *outcast property* (or *Aizerman property*,
**CV2**, Monjardet–Raderanirina 2001) on `E : Finset α` if `c X ⊆ Y ⊆ X ⊆ E` implies `c X = c Y`. -/
@[expose]
def HasOutcast (E : Finset α) (c : Finset α → Finset α) : Prop :=
  ∀ ⦃X Y : Finset α⦄, X ⊆ E → c X ⊆ Y → Y ⊆ X → c X = c Y

/-- Characterization of `PaperLib.Finset.HasOutcast`. -/
theorem hasOutcast_iff {E : Finset α} {c : Finset α → Finset α} :
    HasOutcast E c ↔ ∀ ⦃X Y : Finset α⦄, X ⊆ E → c X ⊆ Y → Y ⊆ X → c X = c Y :=
  Iff.rfl

/-- An operator `c : Finset α → Finset α` is a *co-violator operator* on `E : Finset α`
(Kempner–Levit, 2021) if it is contracting (**CV1**: `c X ⊆ X`) and satisfies the outcast property
(**CV2**: `c X ⊆ Y ⊆ X ⊆ E → c X = c Y`). -/
@[expose]
def IsCoViolatorOp (E : Finset α) (c : Finset α → Finset α) : Prop :=
  IsContractingOp E c ∧ HasOutcast E c

/-- Characterization of `PaperLib.Finset.IsCoViolatorOp`. -/
theorem isCoViolatorOp_iff {E : Finset α} {c : Finset α → Finset α} :
    IsCoViolatorOp E c ↔
      (∀ ⦃X : Finset α⦄, X ⊆ E → c X ⊆ X) ∧
        ∀ ⦃X Y : Finset α⦄, X ⊆ E → c X ⊆ Y → Y ⊆ X → c X = c Y :=
  Iff.rfl

/-- Contracting property (**CV1**) of a co-violator operator. -/
theorem IsCoViolatorOp.isContractingOp {E : Finset α} {c : Finset α → Finset α}
    (hc : IsCoViolatorOp E c) : IsContractingOp E c :=
  hc.1

/-- Inclusion `c X ⊆ X` for a co-violator operator. -/
theorem IsCoViolatorOp.apply_subset {E : Finset α} {c : Finset α → Finset α}
    (hc : IsCoViolatorOp E c) {X : Finset α} (hXE : X ⊆ E) : c X ⊆ X :=
  hc.1 hXE

/-- Ground containment `c X ⊆ E` for a co-violator operator. -/
theorem IsCoViolatorOp.subset_ground {E : Finset α} {c : Finset α → Finset α}
    (hc : IsCoViolatorOp E c) {X : Finset α} (hXE : X ⊆ E) : c X ⊆ E :=
  hc.1.subset_ground hXE

/-- Outcast / Aizerman property (**CV2**) of a co-violator operator. -/
theorem IsCoViolatorOp.outcast {E : Finset α} {c : Finset α → Finset α}
    (hc : IsCoViolatorOp E c) {X Y : Finset α} (hXE : X ⊆ E) (hcY : c X ⊆ Y) (hYX : Y ⊆ X) :
    c X = c Y :=
  hc.2 hXE hcY hYX

/-- Every co-violator operator is idempotent on subsets of `E`: `c (c X) = c X`. -/
theorem IsCoViolatorOp.idempotent {E : Finset α} {c : Finset α → Finset α}
    (hc : IsCoViolatorOp E c) {X : Finset α} (hXE : X ⊆ E) : c (c X) = c X :=
  (hc.outcast hXE Subset.rfl (hc.apply_subset hXE)).symm

/-- **Intersection stability** of a co-violator operator:
if `X, Y ⊆ E` satisfy `c X = c Y`, then `c (X ∩ Y) = c X` (and hence `= c Y`). -/
theorem IsCoViolatorOp.inter_eq_of_eq [DecidableEq α] {E : Finset α} {c : Finset α → Finset α}
    (hc : IsCoViolatorOp E c) {X Y : Finset α} (hXE : X ⊆ E) (hYE : Y ⊆ E) (hXY : c X = c Y) :
    c (X ∩ Y) = c X := by
  have hcY : c X ⊆ Y := hXY ▸ hc.apply_subset hYE
  exact (hc.outcast hXE (subset_inter (hc.apply_subset hXE) hcY) inter_subset_left).symm

/-- **Co-convexity** of a co-violator operator:
if `X ⊆ Y ⊆ Z ⊆ E` and `c X = c Z`, then `c Y = c X` (and hence `c X = c Y = c Z`). -/
theorem IsCoViolatorOp.coConvexity {E : Finset α} {c : Finset α → Finset α}
    (hc : IsCoViolatorOp E c) {X Y Z : Finset α} (hZE : Z ⊆ E) (hXY : X ⊆ Y) (hYZ : Y ⊆ Z)
    (hXZ : c X = c Z) : c Y = c X := by
  have hXE : X ⊆ E := (hXY.trans hYZ).trans hZE
  have hcZ_Y : c Z ⊆ Y := (hXZ ▸ hc.apply_subset hXE).trans hXY
  exact (hc.outcast hZE hcZ_Y hYZ).symm.trans hXZ.symm

end CoViolatorPredicates

section InteriorDual

variable [DecidableEq α]

/-- The *interior dual operator* `c(X) = E \ φ(E \ X)` associated with a set operator
`φ : Finset α → Finset α` on `E : Finset α`. -/
def interiorDualOp (E : Finset α) (φ : Finset α → Finset α) (X : Finset α) : Finset α :=
  E \ φ (E \ X)

/-- Pointwise evaluation of `PaperLib.Finset.interiorDualOp`. -/
theorem interiorDualOp_apply (E : Finset α) (φ : Finset α → Finset α) (X : Finset α) :
    interiorDualOp E φ X = E \ φ (E \ X) := by
  rfl

/-- Complement identity `E \ interiorDualOp E φ X = φ (E \ X)` whenever `φ (E \ X) ⊆ E`. -/
theorem sdiff_interiorDualOp_of_subset {E : Finset α} {φ : Finset α → Finset α} {X : Finset α}
    (hsub : φ (E \ X) ⊆ E) :
    E \ interiorDualOp E φ X = φ (E \ X) := by
  simp [interiorDualOp_apply, sdiff_sdiff_eq_self hsub]

/-- Involution law `interiorDualOp E (interiorDualOp E φ) X = φ X` for `X ⊆ E` when `φ X ⊆ E`. -/
theorem interiorDualOp_interiorDualOp_of_subset {E : Finset α} {φ : Finset α → Finset α}
    {X : Finset α} (hXE : X ⊆ E) (hφX : φ X ⊆ E) :
    interiorDualOp E (interiorDualOp E φ) X = φ X := by
  simp [interiorDualOp_apply, sdiff_sdiff_eq_self hXE, sdiff_sdiff_eq_self hφX]

/-- For an operator `φ` mapping subsets of `E` into subsets of `E`, `interiorDualOp E φ` is
contracting on `E` if and only if `φ` is extensive on `E`. -/
theorem isContractingOp_interiorDualOp_iff {E : Finset α} {φ : Finset α → Finset α}
    (hsub : ∀ ⦃X : Finset α⦄, X ⊆ E → φ X ⊆ E) :
    IsContractingOp E (interiorDualOp E φ) ↔ IsExtensiveOp E φ := by
  constructor
  · intro hc
    refine ⟨hsub, fun U hUE u huU ↦ ?_⟩
    have hdu : interiorDualOp E φ (E \ U) ⊆ E \ U := hc sdiff_subset
    rw [interiorDualOp_apply, sdiff_sdiff_eq_self hUE] at hdu
    by_contra huφ
    have hmem : u ∈ E \ φ U := mem_sdiff.mpr ⟨hUE huU, huφ⟩
    exact (mem_sdiff.mp (hdu hmem)).2 huU
  · intro hφ X hXE x hx
    rw [interiorDualOp_apply, mem_sdiff] at hx
    have hcompl : E \ X ⊆ φ (E \ X) := hφ.subset_apply sdiff_subset
    by_contra hxX
    exact hx.2 (hcompl (mem_sdiff.mpr ⟨hx.1, hxX⟩))

/-- **Complement duality between violator and co-violator spaces**:
for an operator `φ` mapping subsets of `E` into subsets of `E`, `(E, φ)` is a violator space if and
only if `(E, interiorDualOp E φ)` is a co-violator space. -/
theorem isCoViolatorOp_interiorDualOp_iff {E : Finset α} {φ : Finset α → Finset α}
    (hsub : ∀ ⦃X : Finset α⦄, X ⊆ E → φ X ⊆ E) :
    IsCoViolatorOp E (interiorDualOp E φ) ↔ IsViolatorOp E φ := by
  constructor
  · intro hc
    have hext : IsExtensiveOp E φ := (isContractingOp_interiorDualOp_iff hsub).mp hc.1
    refine ⟨hext.1, hext.2, fun U V hUE hUV hVφU ↦ ?_⟩
    have hVE : V ⊆ E := hVφU.trans (hsub hUE)
    have hX_E : E \ U ⊆ E := sdiff_subset
    have hcX_Y : interiorDualOp E φ (E \ U) ⊆ E \ V := by
      rw [interiorDualOp_apply, sdiff_sdiff_eq_self hUE]
      exact sdiff_subset_sdiff Subset.rfl hVφU
    have hY_X : E \ V ⊆ E \ U := sdiff_subset_sdiff Subset.rfl hUV
    have heq := hc.outcast hX_E hcX_Y hY_X
    simp only [interiorDualOp_apply, sdiff_sdiff_eq_self hUE, sdiff_sdiff_eq_self hVE] at heq
    calc
      φ U = E \ (E \ φ U) := (sdiff_sdiff_eq_self (hsub hUE)).symm
      _ = E \ (E \ φ V) := by rw [heq]
      _ = φ V := sdiff_sdiff_eq_self (hsub hVE)
  · intro hφ
    have hc_cont : IsContractingOp E (interiorDualOp E φ) :=
      (isContractingOp_interiorDualOp_iff hsub).mpr hφ.isExtensiveOp
    refine ⟨hc_cont, fun X Y hXE hcXY hYX ↦ ?_⟩
    have hXY_compl : E \ X ⊆ E \ Y := sdiff_subset_sdiff Subset.rfl hYX
    have hY_φcompl : E \ Y ⊆ φ (E \ X) := by
      intro u hu
      rw [mem_sdiff] at hu
      by_contra huφ
      have hmem : u ∈ interiorDualOp E φ X := mem_sdiff.mpr ⟨hu.1, huφ⟩
      exact hu.2 (hcXY hmem)
    have heq : φ (E \ X) = φ (E \ Y) := hφ.selfConvex sdiff_subset hXY_compl hY_φcompl
    simp [interiorDualOp_apply, heq]

/-- **Cospanning class complement correspondence**: for an operator `φ` mapping subsets of `E` into
subsets of `E` and `A, X ⊆ E`, `A ∈ [X]_φ` if and only if
`E \ A ∈ [E \ X]_{interiorDualOp E φ}`. -/
theorem mem_cospanningClass_interiorDualOp_iff {E : Finset α} {φ : Finset α → Finset α}
    (hsub : ∀ ⦃U : Finset α⦄, U ⊆ E → φ U ⊆ E) {X A : Finset α} (hXE : X ⊆ E) (hAE : A ⊆ E) :
    E \ A ∈ cospanningClass E (interiorDualOp E φ) (E \ X) ↔ A ∈ cospanningClass E φ X := by
  simp only [mem_cospanningClass_iff, interiorDualOp_apply, sdiff_sdiff_eq_self hAE,
    sdiff_sdiff_eq_self hXE]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hAE, ?_⟩, fun ⟨_, h⟩ ↦ ⟨sdiff_subset, by rw [h]⟩⟩
  calc
    φ A = E \ (E \ φ A) := (sdiff_sdiff_eq_self (hsub hAE)).symm
    _ = E \ (E \ φ X) := by rw [h]
    _ = φ X := sdiff_sdiff_eq_self (hsub hXE)

/-- Explicit bijection `A ↦ E \ A` between the cospanning equivalence class `[X]_φ` of an operator
`φ` preserving `2^E` and the cospanning equivalence class `[E \ X]_{interiorDualOp E φ}`. -/
def cospanningClassComplEquiv {E : Finset α} {φ : Finset α → Finset α}
    (hsub : ∀ ⦃U : Finset α⦄, U ⊆ E → φ U ⊆ E) {X : Finset α} (hXE : X ⊆ E) :
    cospanningClass E φ X ≃ cospanningClass E (interiorDualOp E φ) (E \ X) where
  toFun A := ⟨E \ A.val,
    (mem_cospanningClass_interiorDualOp_iff hsub hXE A.property.1).mpr A.property⟩
  invFun B := ⟨E \ B.val, by
    have hBE : B.val ⊆ E := B.property.1
    have hmem : E \ (E \ B.val) ∈ cospanningClass E (interiorDualOp E φ) (E \ X) := by
      rw [sdiff_sdiff_eq_self hBE]
      exact B.property
    exact (mem_cospanningClass_interiorDualOp_iff hsub hXE sdiff_subset).mp hmem⟩
  left_inv A := Subtype.ext (sdiff_sdiff_eq_self A.property.1)
  right_inv B := Subtype.ext (sdiff_sdiff_eq_self B.property.1)

@[simp, grind =]
theorem cospanningClassComplEquiv_apply {E : Finset α} {φ : Finset α → Finset α}
    (hsub : ∀ ⦃U : Finset α⦄, U ⊆ E → φ U ⊆ E) {X : Finset α} (hXE : X ⊆ E)
    (A : cospanningClass E φ X) :
    (cospanningClassComplEquiv hsub hXE A).val = E \ A.val := by
  rfl

@[simp, grind =]
theorem cospanningClassComplEquiv_symm_apply {E : Finset α} {φ : Finset α → Finset α}
    (hsub : ∀ ⦃U : Finset α⦄, U ⊆ E → φ U ⊆ E) {X : Finset α} (hXE : X ⊆ E)
    (B : cospanningClass E (interiorDualOp E φ) (E \ X)) :
    ((cospanningClassComplEquiv hsub hXE).symm B).val = E \ B.val := by
  rfl

end InteriorDual

end PaperLib.Finset
