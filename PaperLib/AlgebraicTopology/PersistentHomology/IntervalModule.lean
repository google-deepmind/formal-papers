module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import TauCeti.CategoryTheory.Preadditive.Indecomposable

import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Order-Convex Intervals, Interval Persistence Modules, and Indecomposability

On a linearly ordered parameter set, nonempty order-convex subsets coincide with classical
intervals and are automatically connected by direct comparability. Over a general preordered set
`P` — and in particular on multiparameter grids such as `ℕ × ℕ` — order-convexity
(`Set.OrdConnected`) and poset connectivity (`PaperLib.Set.IsPosetConnected`) diverge:
multi-element antichains are vacuously order-convex yet split into incomparable components.

This module develops poset connectivity via comparability zigzags (`Relation.EqvGen`) inside a
subset `I : Set P`, exhibits concrete positive standard-interval examples alongside the two-point
antichain separation witness `PaperLib.Set.antichainPairNat` on `ℕ × ℕ`, constructs the indicator
interval persistence module `PaperLib.CategoryTheory.intervalModule R I : P ⥤ ModuleCat.{u} R` for
any order-convex subset `I : Set P`, establishes an explicit unital ring isomorphism
`End (intervalModule R I) ≃+* Rᵐᵒᵖ` (and `End (intervalModule R I) ≃+* R` over a commutative ring)
when `I` is poset-connected, splits disconnected order-convex subsets into biproducts via
`TauCeti.isoBiprodOfRetracts`, and proves under standard Lean axioms that over any local ring `R`
(and in particular any division ring) `intervalModule R I` is indecomposable if and only if `I` is
poset-connected.

## Main definitions

- `PaperLib.Set.IsPosetConnected`: predicate stating that `I : Set P` is nonempty and any two of
  its elements are joined by a finite comparability zigzag inside `I`.
- `PaperLib.Set.antichainPairNat`: the two-element antichain `{(1, 0), (0, 1)}` in `ℕ × ℕ`,
  separating order-convexity from poset connectivity.
- `PaperLib.CategoryTheory.intervalModule`: the interval persistence module
  `P ⥤ ModuleCat.{u} R` supported on an order-convex subset `I : Set P`.
- `PaperLib.CategoryTheory.intervalModuleObjLinearEquiv`,
  `PaperLib.CategoryTheory.intervalModuleObjIso`: canonical `R`-linear equivalence and
  `ModuleCat R` isomorphism `((intervalModule R I).obj p) ≃ₗ[R] R` for `p ∈ I`.
- `PaperLib.CategoryTheory.intervalModuleEndScalar`,
  `PaperLib.CategoryTheory.intervalModuleEndFromOpposite`,
  `PaperLib.CategoryTheory.intervalModuleEndRingEquiv`,
  `PaperLib.CategoryTheory.intervalModuleEndCommRingEquiv`: scalar action extraction and explicit
  unital ring isomorphisms `End (intervalModule R I) ≃+* Rᵐᵒᵖ` and
  `End (intervalModule R I) ≃+* R` for poset-connected `I`.
- `PaperLib.CategoryTheory.intervalModuleUnionIso`: natural biproduct decomposition
  `intervalModule R I ≅ intervalModule R I₁ ⊞ intervalModule R I₂` across an incomparable
  disjoint union `I = I₁ ∪ I₂`.

## Main results

- `PaperLib.Set.OrdConnected.of_union_left`, `PaperLib.Set.OrdConnected.of_union_right`:
  order-convexity of union summands with no comparable cross-pairs.
- `PaperLib.Set.ordConnected_antichainPairNat`,
  `PaperLib.Set.not_isPosetConnected_antichainPairNat`: order-convexity and non-connectivity of
  `PaperLib.Set.antichainPairNat` in `ℕ × ℕ`.
- `PaperLib.Set.exists_ordConnected_partition_of_not_isPosetConnected`: decomposition of any
  nonempty disconnected order-convex set into two nonempty disjoint incomparable order-convex
  pieces.
- `PaperLib.CategoryTheory.intervalModuleEndScalar_eq_of_isPosetConnected`: scalar rigidity of
  natural endomorphisms along comparability zigzags.
- `PaperLib.CategoryTheory.isPosetConnected_of_indecomposable_intervalModule`,
  `PaperLib.CategoryTheory.isLocalRing_end_intervalModule`,
  `PaperLib.CategoryTheory.Indecomposable.intervalModule_of_isPosetConnected`,
  `PaperLib.CategoryTheory.indecomposable_intervalModule_iff`,
  `PaperLib.CategoryTheory.indecomposable_intervalModule_iff_of_divisionRing`: over a local ring
  (or division ring) `R`, `Indecomposable (intervalModule R I) ↔ IsPosetConnected I`.

## References

- Magnus Bakke Botnan and Michael Lesnick, *An introduction to multiparameter persistence*,
  EMS Series of Congress Reports, 2023, doi:10.4171/ecr/19/4, arXiv:2203.14289.
- Gunnar Carlsson and Afra Zomorodian, *The Theory of Multidimensional Persistence*,
  Discrete & Computational Geometry, 2009, doi:10.1007/s00454-009-9176-0.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, Springer New York,
  1999, doi:10.1007/978-1-4612-0525-8.
-/

public section

universe v u

namespace PaperLib.Set

open _root_.Set

section Preorder

variable {P : Type v} [Preorder P]

/-- A subset `I : Set P` of a preordered type `P` is poset-connected if it is nonempty and any two
elements of `I` are connected in the subtype `I` by the equivalence closure of `(· ≤ ·)`, i.e., by
a finite comparability zigzag inside `I`. -/
def IsPosetConnected (I : Set P) : Prop :=
  I.Nonempty ∧
    ∀ ⦃x : P⦄ (hx : x ∈ I) ⦃y : P⦄ (hy : y ∈ I),
      Relation.EqvGen (fun a b : I ↦ (a : P) ≤ b) ⟨x, hx⟩ ⟨y, hy⟩

/-- Definitional equality unfolding `PaperLib.Set.IsPosetConnected`. -/
lemma isPosetConnected_def (I : Set P) :
    IsPosetConnected I =
      (I.Nonempty ∧
        ∀ ⦃x : P⦄ (hx : x ∈ I) ⦃y : P⦄ (hy : y ∈ I),
          Relation.EqvGen (fun a b : I ↦ (a : P) ≤ b) ⟨x, hx⟩ ⟨y, hy⟩) := by
  rfl

/-- Logical characterization of `PaperLib.Set.IsPosetConnected` via nonemptiness and subtype
comparability zigzags. -/
@[grind =]
lemma isPosetConnected_iff {I : Set P} :
    IsPosetConnected I ↔
      I.Nonempty ∧
        ∀ ⦃x : P⦄ (hx : x ∈ I) ⦃y : P⦄ (hy : y ∈ I),
          Relation.EqvGen (fun a b : I ↦ (a : P) ≤ b) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rfl

/-- Every poset-connected subset is nonempty. -/
lemma IsPosetConnected.nonempty {I : Set P} (hI : IsPosetConnected I) : I.Nonempty :=
  hI.1

/-- Any two elements of a poset-connected subset `I` are joined by `Relation.EqvGen` of `(· ≤ ·)`
in `I`. -/
lemma IsPosetConnected.eqvGen {I : Set P} (hI : IsPosetConnected I) {x : P} (hx : x ∈ I) {y : P}
    (hy : y ∈ I) : Relation.EqvGen (fun a b : I ↦ (a : P) ≤ b) ⟨x, hx⟩ ⟨y, hy⟩ :=
  hI.2 hx hy

/-- The empty subset of a preordered type is not poset-connected. -/
@[simp]
lemma not_isPosetConnected_empty : ¬ IsPosetConnected (∅ : Set P) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Every singleton subset `{a}` of a preordered type is poset-connected. -/
@[simp]
lemma isPosetConnected_singleton (a : P) : IsPosetConnected ({a} : Set P) := by
  refine ⟨singleton_nonempty a, fun x hx y hy ↦ ?_⟩
  have hx' : x = a := mem_singleton_iff.mp hx
  have hy' : y = a := mem_singleton_iff.mp hy
  subst hx' hy'
  exact Relation.EqvGen.refl _

/-- For `a ≤ b` in a preordered type `P`, the closed interval `Set.Icc a b` is poset-connected. -/
lemma isPosetConnected_Icc {a b : P} (hab : a ≤ b) : IsPosetConnected (Icc a b) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  refine ⟨⟨a, ha⟩, fun x hx y hy ↦ ?_⟩
  let r : Icc a b → Icc a b → Prop := fun u v ↦ (u : P) ≤ v
  exact Relation.EqvGen.trans (r := r) ⟨x, hx⟩ ⟨a, ha⟩ ⟨y, hy⟩
    (Relation.EqvGen.symm (r := r) ⟨a, ha⟩ ⟨x, hx⟩
      (Relation.EqvGen.rel (r := r) ⟨a, ha⟩ ⟨x, hx⟩ hx.1))
    (Relation.EqvGen.rel (r := r) ⟨a, ha⟩ ⟨y, hy⟩ hy.1)

/-- Every principal upset `Set.Ici a` in a preordered type `P` is poset-connected. -/
@[simp]
lemma isPosetConnected_Ici (a : P) : IsPosetConnected (Ici a) := by
  have ha : a ∈ Ici a := self_mem_Ici
  refine ⟨⟨a, ha⟩, fun x hx y hy ↦ ?_⟩
  let r : Ici a → Ici a → Prop := fun u v ↦ (u : P) ≤ v
  exact Relation.EqvGen.trans (r := r) ⟨x, hx⟩ ⟨a, ha⟩ ⟨y, hy⟩
    (Relation.EqvGen.symm (r := r) ⟨a, ha⟩ ⟨x, hx⟩
      (Relation.EqvGen.rel (r := r) ⟨a, ha⟩ ⟨x, hx⟩ hx))
    (Relation.EqvGen.rel (r := r) ⟨a, ha⟩ ⟨y, hy⟩ hy)

/-- Every principal downset `Set.Iic a` in a preordered type `P` is poset-connected. -/
@[simp]
lemma isPosetConnected_Iic (a : P) : IsPosetConnected (Iic a) := by
  have ha : a ∈ Iic a := self_mem_Iic
  refine ⟨⟨a, ha⟩, fun x hx y hy ↦ ?_⟩
  let r : Iic a → Iic a → Prop := fun u v ↦ (u : P) ≤ v
  exact Relation.EqvGen.trans (r := r) ⟨x, hx⟩ ⟨a, ha⟩ ⟨y, hy⟩
    (Relation.EqvGen.rel (r := r) ⟨x, hx⟩ ⟨a, ha⟩ hx)
    (Relation.EqvGen.symm (r := r) ⟨y, hy⟩ ⟨a, ha⟩
      (Relation.EqvGen.rel (r := r) ⟨y, hy⟩ ⟨a, ha⟩ hy))

/-- If `I = I₁ ∪ I₂` is order-convex and no element of `I₁` is below any element of `I₂`, then
`I₁` is order-convex. -/
theorem OrdConnected.of_union_left {I I₁ I₂ : Set P} (hI : I.OrdConnected) (hunion : I = I₁ ∪ I₂)
    (hle : ∀ ⦃x : P⦄, x ∈ I₁ → ∀ ⦃y : P⦄, y ∈ I₂ → ¬ x ≤ y) : I₁.OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  have hzI : z ∈ I := hI.out (hunion ▸ Or.inl hx) (hunion ▸ Or.inl hy) hz
  rw [hunion] at hzI
  exact hzI.resolve_right fun hz₂ ↦ hle hx hz₂ hz.1

/-- If `I = I₁ ∪ I₂` is order-convex and no element of `I₂` is below any element of `I₁`, then
`I₂` is order-convex. -/
theorem OrdConnected.of_union_right {I I₁ I₂ : Set P} (hI : I.OrdConnected) (hunion : I = I₁ ∪ I₂)
    (hle : ∀ ⦃x : P⦄, x ∈ I₂ → ∀ ⦃y : P⦄, y ∈ I₁ → ¬ x ≤ y) : I₂.OrdConnected :=
  OrdConnected.of_union_left hI (hunion.trans (union_comm I₁ I₂)) hle

/-- Every nonempty order-convex subset `I` that is not poset-connected splits as a disjoint union
`I = I₁ ∪ I₂` of two nonempty order-convex subsets with no comparable pairs between `I₁` and
`I₂`. -/
theorem exists_ordConnected_partition_of_not_isPosetConnected {I : Set P} [hI : I.OrdConnected]
    (hne : I.Nonempty) (hnc : ¬ IsPosetConnected I) :
    ∃ I₁ I₂ : Set P,
      I₁.OrdConnected ∧ I₂.OrdConnected ∧
      I₁.Nonempty ∧ I₂.Nonempty ∧
      Disjoint I₁ I₂ ∧ I = I₁ ∪ I₂ ∧
      (∀ ⦃x : P⦄, x ∈ I₁ → ∀ ⦃y : P⦄, y ∈ I₂ → ¬ x ≤ y ∧ ¬ y ≤ x) := by
  rw [isPosetConnected_iff] at hnc
  have hall := not_and.mp hnc hne
  push Not at hall
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq⟩ := hall
  let r : I → I → Prop := fun a b ↦ (a : P) ≤ b
  let I₁ : Set P := {x : P | ∃ hx : x ∈ I, Relation.EqvGen r ⟨p₀, hp₀⟩ ⟨x, hx⟩}
  let I₂ : Set P := I \ I₁
  have hp₀₁ : p₀ ∈ I₁ := ⟨hp₀, Relation.EqvGen.refl (r := r) ⟨p₀, hp₀⟩⟩
  have hq₀₂ : q₀ ∈ I₂ := ⟨hq₀, fun h ↦ hpq h.2⟩
  have hsub : I₁ ⊆ I := fun x hx ↦ hx.1
  have hunion : I = I₁ ∪ I₂ := (union_sdiff_cancel hsub).symm
  have hdisj : Disjoint I₁ I₂ := disjoint_sdiff_self_right
  have hincomp : ∀ ⦃x : P⦄, x ∈ I₁ → ∀ ⦃y : P⦄, y ∈ I₂ → ¬ x ≤ y ∧ ¬ y ≤ x := by
    rintro x ⟨hx, hpx⟩ y ⟨hy, hy₁⟩
    refine ⟨fun hxy ↦ hy₁ ⟨hy, Relation.EqvGen.trans (r := r) ⟨p₀, hp₀⟩ ⟨x, hx⟩ ⟨y, hy⟩ hpx
        (Relation.EqvGen.rel (r := r) ⟨x, hx⟩ ⟨y, hy⟩ hxy)⟩,
      fun hyx ↦ hy₁ ⟨hy, Relation.EqvGen.trans (r := r) ⟨p₀, hp₀⟩ ⟨x, hx⟩ ⟨y, hy⟩ hpx
        (Relation.EqvGen.symm (r := r) ⟨y, hy⟩ ⟨x, hx⟩
          (Relation.EqvGen.rel (r := r) ⟨y, hy⟩ ⟨x, hx⟩ hyx))⟩⟩
  have hord₁ : I₁.OrdConnected :=
    OrdConnected.of_union_left hI hunion fun x hx y hy ↦ (hincomp hx hy).1
  have hord₂ : I₂.OrdConnected :=
    OrdConnected.of_union_right hI hunion fun y hy x hx ↦ (hincomp hx hy).2
  exact ⟨I₁, I₂, hord₁, hord₂, ⟨p₀, hp₀₁⟩, ⟨q₀, hq₀₂⟩, hdisj, hunion, hincomp⟩

end Preorder

section SeparationWitnesses

/-- The canonical two-element antichain `{(1, 0), (0, 1)}` in `ℕ × ℕ` with the product partial
order, separating order-convexity (`Set.OrdConnected`) from poset connectivity
(`PaperLib.Set.IsPosetConnected`). -/
def antichainPairNat : Set (ℕ × ℕ) :=
  {(1, 0), (0, 1)}

/-- Definitional equality for `PaperLib.Set.antichainPairNat`. -/
lemma antichainPairNat_def : antichainPairNat = ({(1, 0), (0, 1)} : Set (ℕ × ℕ)) := by
  rfl

/-- Membership characterization for `PaperLib.Set.antichainPairNat`. -/
@[simp, grind =]
lemma mem_antichainPairNat_iff {x : ℕ × ℕ} :
    x ∈ antichainPairNat ↔ x = (1, 0) ∨ x = (0, 1) := by
  simp [antichainPairNat_def]

/-- The two-element subset `PaperLib.Set.antichainPairNat` is an antichain in `ℕ × ℕ`. -/
theorem isAntichain_antichainPairNat : IsAntichain (· ≤ ·) antichainPairNat := by
  rintro x (rfl | rfl) y (rfl | rfl) hne hle <;>
    simp [Prod.le_def] at hne hle

/-- `PaperLib.Set.antichainPairNat` is order-convex in `ℕ × ℕ`. -/
instance ordConnected_antichainPairNat : antichainPairNat.OrdConnected :=
  isAntichain_antichainPairNat.ordConnected

/-- `PaperLib.Set.antichainPairNat` is not poset-connected in `ℕ × ℕ`. -/
theorem not_isPosetConnected_antichainPairNat : ¬ IsPosetConnected antichainPairNat := by
  intro hconn
  have h10 : ((1, 0) : ℕ × ℕ) ∈ antichainPairNat := by simp
  have h01 : ((0, 1) : ℕ × ℕ) ∈ antichainPairNat := by simp
  have hrel := hconn.eqvGen h10 h01
  have heq : ∀ a b : antichainPairNat,
      Relation.EqvGen (fun u v : antichainPairNat ↦ (u : ℕ × ℕ) ≤ v) a b → a = b := by
    intro a b hab
    induction hab with
    | rel u v huv => exact Subtype.ext (isAntichain_antichainPairNat.eq u.property v.property huv)
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h := congrArg (fun z : antichainPairNat ↦ z.val.1) (heq ⟨(1, 0), h10⟩ ⟨(0, 1), h01⟩ hrel)
  exact one_ne_zero h

/-- Positive non-vacuity witness: there exists a poset-connected subset of `ℕ × ℕ` containing
distinct elements. -/
theorem exists_isPosetConnected : ∃ I : Set (ℕ × ℕ), IsPosetConnected I :=
  ⟨Icc (0, 0) (1, 1), isPosetConnected_Icc (by simp)⟩

/-- Negative non-tautology witness: there exists a subset of `ℕ × ℕ` that is not
poset-connected. -/
theorem exists_not_isPosetConnected : ∃ I : Set (ℕ × ℕ), ¬ IsPosetConnected I :=
  ⟨antichainPairNat, not_isPosetConnected_antichainPairNat⟩

/-- Separation witness on `ℕ × ℕ`: there exists a nonempty order-convex subset that is not
poset-connected. -/
theorem exists_ordConnected_nonempty_not_isPosetConnected :
    ∃ I : Set (ℕ × ℕ), I.OrdConnected ∧ I.Nonempty ∧ ¬ IsPosetConnected I :=
  ⟨antichainPairNat, inferInstance, ⟨(1, 0), by simp⟩, not_isPosetConnected_antichainPairNat⟩

end SeparationWitnesses

end PaperLib.Set

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits PaperLib.Set

section IntervalModule

variable {P : Type v} [Preorder P]

/-- The interval persistence module `R_I : P ⥤ ModuleCat.{u} R` supported on an order-convex subset
`I : Set P`, assigning `PLift (p ∈ I) → R` (canonically isomorphic to `R` for `p ∈ I` and `0` for
`p ∉ I`) to each `p : P` and the indicator identity map along `p ≤ q`. -/
@[expose] noncomputable def intervalModule (R : Type u) [Ring R] (I : Set P)
    [hI : I.OrdConnected] : P ⥤ ModuleCat.{u} R where
  obj p := ModuleCat.of R (PLift (p ∈ I) → R)
  map {p _} _ := ModuleCat.ofHom
    { toFun := fun g _ ↦ by
        classical
        exact if hp : p ∈ I then g ⟨hp⟩ else 0
      map_add' := fun g₁ g₂ ↦ by
        classical
        funext _
        change (if hp : p ∈ I then g₁ ⟨hp⟩ + g₂ ⟨hp⟩ else 0) =
          (if hp : p ∈ I then g₁ ⟨hp⟩ else 0) + (if hp : p ∈ I then g₂ ⟨hp⟩ else 0)
        split_ifs with hp <;> simp
      map_smul' := fun r g ↦ by
        classical
        funext _
        change (if hp : p ∈ I then r * g ⟨hp⟩ else 0) =
          r * (if hp : p ∈ I then g ⟨hp⟩ else 0)
        split_ifs with hp <;> simp }
  map_id p := by
    classical
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hp⟩ ↦ ?_
    change (if hp' : p ∈ I then g ⟨hp'⟩ else 0) = g ⟨hp⟩
    simp [hp]
  map_comp {p q r} f₁ f₂ := by
    classical
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun ⟨hr⟩ ↦ ?_
    change (if hp : p ∈ I then g ⟨hp⟩ else 0) =
      if hq : q ∈ I then (if hp : p ∈ I then g ⟨hp⟩ else 0) else 0
    by_cases hp : p ∈ I
    · have hq : q ∈ I := hI.out hp hr ⟨leOfHom f₁, leOfHom f₂⟩
      simp [hp, hq]
    · simp [hp]

/-- Definitional characterization of `PaperLib.CategoryTheory.intervalModule` on objects and
morphisms. -/
lemma intervalModule_def (R : Type u) [Ring R] (I : Set P) [I.OrdConnected] :
    (∀ p : P, (intervalModule R I).obj p = ModuleCat.of R (PLift (p ∈ I) → R)) ∧
      ∀ ⦃p q : P⦄ (f : p ⟶ q) (g : (intervalModule R I).obj p) (hq : PLift (q ∈ I)),
        (intervalModule R I).map f g hq =
          have := Classical.propDecidable (p ∈ I)
          if hp : p ∈ I then g ⟨hp⟩ else 0 :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Object evaluation of `PaperLib.CategoryTheory.intervalModule` at `p : P`. -/
lemma intervalModule_obj (R : Type u) [Ring R] (I : Set P) [I.OrdConnected] (p : P) :
    (intervalModule R I).obj p = ModuleCat.of R (PLift (p ∈ I) → R) :=
  rfl

/-- Every stalk `(intervalModule R I).obj p` of an interval persistence module is finitely
generated over `R`. -/
instance instFiniteIntervalModuleObj (R : Type u) [Ring R] (I : Set P) [I.OrdConnected] (p : P) :
    Module.Finite R ((intervalModule R I).obj p) := by
  have : Subsingleton (PLift (p ∈ I)) := ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  change Module.Finite R (PLift (p ∈ I) → R)
  infer_instance

/-- Canonical left `R`-linear equivalence `((intervalModule R I).obj p) ≃ₗ[R] R` for `p ∈ I`. -/
def intervalModuleObjLinearEquiv (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) : ((intervalModule R I).obj p) ≃ₗ[R] R where
  toFun g := g ⟨hp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r _ := r
  left_inv g := by funext ⟨_⟩; rfl
  right_inv _ := rfl

/-- Evaluating `intervalModuleObjLinearEquiv` at `g` extracts `g ⟨hp⟩`. -/
@[simp]
lemma intervalModuleObjLinearEquiv_apply (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) (g : (intervalModule R I).obj p) :
    intervalModuleObjLinearEquiv R hp g = g ⟨hp⟩ := by
  rfl

/-- The inverse of `intervalModuleObjLinearEquiv` sends `r` to the constant function `r`. -/
@[simp]
lemma intervalModuleObjLinearEquiv_symm_apply (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    {p : P} (hp : p ∈ I) (r : R) (h : PLift (p ∈ I)) :
    (intervalModuleObjLinearEquiv R hp).symm r h = r := by
  rfl

/-- Canonical isomorphism `(intervalModule R I).obj p ≅ ModuleCat.of R R` in `ModuleCat R` when
`p ∈ I`. -/
noncomputable def intervalModuleObjIso (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) : (intervalModule R I).obj p ≅ ModuleCat.of R R :=
  (intervalModuleObjLinearEquiv R hp).toModuleIso

/-- Definitional unfolding of `PaperLib.CategoryTheory.intervalModuleObjIso`. -/
lemma intervalModuleObjIso_def (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) :
    intervalModuleObjIso R hp = (intervalModuleObjLinearEquiv R hp).toModuleIso := by
  rfl

/-- Forward morphism of `PaperLib.CategoryTheory.intervalModuleObjIso`. -/
@[simp]
lemma intervalModuleObjIso_hom (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) :
    (intervalModuleObjIso R hp).hom =
      ModuleCat.ofHom (intervalModuleObjLinearEquiv R hp).toLinearMap := by
  rfl

/-- Inverse morphism of `PaperLib.CategoryTheory.intervalModuleObjIso`. -/
@[simp]
lemma intervalModuleObjIso_inv (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) :
    (intervalModuleObjIso R hp).inv =
      ModuleCat.ofHom (intervalModuleObjLinearEquiv R hp).symm.toLinearMap := by
  rfl

/-- Outside `I`, the stalk `(intervalModule R I).obj p` is a subsingleton. -/
theorem subsingleton_intervalModule_obj_of_notMem (R : Type u) [Ring R] {I : Set P}
    [I.OrdConnected] {p : P} (hp : p ∉ I) : Subsingleton ((intervalModule R I).obj p) :=
  ⟨fun _ _ ↦ funext fun ⟨h⟩ ↦ (hp h).elim⟩

/-- Outside `I`, the stalk `(intervalModule R I).obj p` is a zero object in `ModuleCat R`. -/
theorem isZero_intervalModule_obj_of_notMem (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    {p : P} (hp : p ∉ I) : IsZero ((intervalModule R I).obj p) := by
  rw [IsZero.iff_id_eq_zero]
  have : Subsingleton ((intervalModule R I).obj p) :=
    subsingleton_intervalModule_obj_of_notMem R hp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

/-- Along any morphism `f : p ⟶ q` with `p, q ∈ I`, evaluating `(intervalModule R I).map f g` at
`⟨hq⟩` recovers `g ⟨hp⟩`. -/
@[simp, grind =]
lemma intervalModule_map_apply_of_mem (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    {p q : P} (f : p ⟶ q) (hp : p ∈ I) (hq : PLift (q ∈ I)) (g : (intervalModule R I).obj p) :
    (intervalModule R I).map f g hq = g ⟨hp⟩ := by
  classical
  change (if hp' : p ∈ I then g ⟨hp'⟩ else 0) = g ⟨hp⟩
  simp [hp]

/-- Along any morphism `f : p ⟶ q` with `p, q ∈ I`, the transition map `(intervalModule R I).map f`
acts as the identity under `intervalModuleObjLinearEquiv`. -/
@[grind =]
lemma intervalModuleObjLinearEquiv_map_apply (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    {p q : P} (f : p ⟶ q) (hp : p ∈ I) (hq : q ∈ I) (g : (intervalModule R I).obj p) :
    intervalModuleObjLinearEquiv R hq ((intervalModule R I).map f g) =
      intervalModuleObjLinearEquiv R hp g := by
  classical
  change (if hp' : p ∈ I then g ⟨hp'⟩ else 0) = g ⟨hp⟩
  simp [hp]

/-- Along `f : p ⟶ q` with `p, q ∈ I`, `(intervalModule R I).map f` carries the canonical generator
with value `r` at `p` to the canonical generator with value `r` at `q`. -/
@[simp, grind =]
lemma intervalModule_map_symm_apply (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p q : P}
    (f : p ⟶ q) (hp : p ∈ I) (hq : q ∈ I) (r : R) :
    (intervalModule R I).map f ((intervalModuleObjLinearEquiv R hp).symm r) =
      (intervalModuleObjLinearEquiv R hq).symm r := by
  classical
  funext ⟨_⟩
  change (if hp' : p ∈ I then r else 0) = r
  simp [hp]

/-- Every internal transition map `(intervalModule R I).map f` with `p, q ∈ I` is an isomorphism in
`ModuleCat R`. -/
theorem isIso_intervalModule_map_of_mem (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    {p q : P} (f : p ⟶ q) (hp : p ∈ I) (hq : q ∈ I) : IsIso ((intervalModule R I).map f) := by
  refine ⟨ModuleCat.ofHom
    ((intervalModuleObjLinearEquiv R hp).symm.toLinearMap.comp
      (intervalModuleObjLinearEquiv R hq).toLinearMap), ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    funext ⟨hp'⟩
    change ((intervalModuleObjLinearEquiv R hp).symm
      (intervalModuleObjLinearEquiv R hq ((intervalModule R I).map f g))) ⟨hp'⟩ = g ⟨hp'⟩
    rw [intervalModuleObjLinearEquiv_map_apply R f hp hq g,
      intervalModuleObjLinearEquiv_symm_apply, intervalModuleObjLinearEquiv_apply]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    funext ⟨hq'⟩
    change (intervalModule R I).map f ((intervalModuleObjLinearEquiv R hp).symm
      (intervalModuleObjLinearEquiv R hq g)) ⟨hq'⟩ = g ⟨hq'⟩
    rw [intervalModule_map_symm_apply R f hp hq, intervalModuleObjLinearEquiv_symm_apply,
      intervalModuleObjLinearEquiv_apply]

/-- If `p ∉ I`, the transition map `(intervalModule R I).map f` vanishes. -/
theorem intervalModule_map_eq_zero_of_notMem_left (R : Type u) [Ring R] {I : Set P}
    [I.OrdConnected] {p q : P} (f : p ⟶ q) (hp : p ∉ I) :
    (intervalModule R I).map f = 0 :=
  (isZero_intervalModule_obj_of_notMem R hp).eq_of_src _ _

/-- If `q ∉ I`, the transition map `(intervalModule R I).map f` vanishes. -/
theorem intervalModule_map_eq_zero_of_notMem_right (R : Type u) [Ring R] {I : Set P}
    [I.OrdConnected] {p q : P} (f : p ⟶ q) (hq : q ∉ I) :
    (intervalModule R I).map f = 0 :=
  (isZero_intervalModule_obj_of_notMem R hq).eq_of_tgt _ _

/-- Over a nontrivial ring `R`, `intervalModule R I` is a zero functor if and only if `I = ∅`. -/
@[simp]
theorem isZero_intervalModule_iff (R : Type u) [Ring R] [Nontrivial R] (I : Set P)
    [I.OrdConnected] : IsZero (intervalModule R I) ↔ I = ∅ := by
  rw [Functor.isZero_iff, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h p hp ↦ ?_, fun h p ↦ isZero_intervalModule_obj_of_notMem R (h p)⟩
  have hR : IsZero (ModuleCat.of R R) := (h p).of_iso (intervalModuleObjIso R hp).symm
  have hid := (IsZero.iff_id_eq_zero _).mp hR
  exact one_ne_zero (α := R) congr(($hid).hom (1 : R))

end IntervalModule

section EndomorphismRing

variable {P : Type v} [Preorder P]

/-- The scalar in `R` extracted from a natural endomorphism `η : End (intervalModule R I)` at an
element `p ∈ I`, given by evaluating `η_p` on `1 : R` under `intervalModuleObjLinearEquiv`. -/
noncomputable def intervalModuleEndScalar (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    {p : P} (hp : p ∈ I) (η : End (intervalModule R I)) : R :=
  intervalModuleObjLinearEquiv R hp (η.asHom.app p ((intervalModuleObjLinearEquiv R hp).symm 1))

/-- Definitional unfolding of `PaperLib.CategoryTheory.intervalModuleEndScalar`. -/
lemma intervalModuleEndScalar_def (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) (η : End (intervalModule R I)) :
    intervalModuleEndScalar R hp η =
      intervalModuleObjLinearEquiv R hp
        (η.asHom.app p ((intervalModuleObjLinearEquiv R hp).symm 1)) := by
  rfl

/-- The identity endomorphism of `intervalModule R I` has extracted scalar `1`. -/
@[simp]
lemma intervalModuleEndScalar_one (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) : intervalModuleEndScalar R hp (1 : End (intervalModule R I)) = 1 := by
  rfl

/-- The zero endomorphism of `intervalModule R I` has extracted scalar `0`. -/
@[simp]
lemma intervalModuleEndScalar_zero (R : Type u) [Ring R] {I : Set P} [I.OrdConnected] {p : P}
    (hp : p ∈ I) : intervalModuleEndScalar R hp (0 : End (intervalModule R I)) = 0 := by
  rfl

private lemma intervalModule_end_app_apply (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    (η : End (intervalModule R I)) {p : P} (hp : p ∈ I) (g : (intervalModule R I).obj p)
    (h : PLift (p ∈ I)) :
    η.asHom.app p g h = g ⟨hp⟩ * intervalModuleEndScalar R hp η := by
  have hg : g = g ⟨hp⟩ • (intervalModuleObjLinearEquiv R hp).symm 1 := by
    funext ⟨_⟩
    change g ⟨hp⟩ = g ⟨hp⟩ * 1
    rw [mul_one]
  conv_lhs => rw [hg]
  rw [map_smul]
  rfl

/-- On a poset-connected order-convex subset `I`, the scalar extracted from any endomorphism
`η : End (intervalModule R I)` is independent of the chosen basepoint in `I`. -/
theorem intervalModuleEndScalar_eq_of_isPosetConnected (R : Type u) [Ring R] {I : Set P}
    [I.OrdConnected] (hI : IsPosetConnected I) (η : End (intervalModule R I)) {p q : P}
    (hp : p ∈ I) (hq : q ∈ I) :
    intervalModuleEndScalar R hp η = intervalModuleEndScalar R hq η := by
  have hstep : ∀ {x y : P} (hx : x ∈ I) (hy : y ∈ I), x ≤ y →
      intervalModuleEndScalar R hx η = intervalModuleEndScalar R hy η := by
    intro x y hx hy hxy
    have hnat := congrArg
      (fun m : (intervalModule R I).obj x ⟶ (intervalModule R I).obj y ↦
        intervalModuleObjLinearEquiv R hy (m ((intervalModuleObjLinearEquiv R hx).symm 1)))
      (η.asHom.naturality (homOfLE hxy))
    simpa only [intervalModuleEndScalar, ModuleCat.comp_apply,
      intervalModule_map_symm_apply R (homOfLE hxy) hx hy,
      intervalModuleObjLinearEquiv_map_apply R (homOfLE hxy) hx hy] using hnat.symm
  have hind : ∀ a b : I, Relation.EqvGen (fun u v : I ↦ (u : P) ≤ v) a b →
      intervalModuleEndScalar R a.property η = intervalModuleEndScalar R b.property η := by
    intro a b hab
    induction hab with
    | rel u v huv => exact hstep u.property v.property huv
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hind ⟨p, hp⟩ ⟨q, hq⟩ (hI.eqvGen hp hq)

/-- The canonical unital ring homomorphism `Rᵐᵒᵖ →+* End (intervalModule R I)` sending `op c` to
pointwise right multiplication by `c` on stalks over `I`. -/
noncomputable def intervalModuleEndFromOpposite (R : Type u) [Ring R] (I : Set P)
    [I.OrdConnected] : Rᵐᵒᵖ →+* End (intervalModule R I) where
  toFun c := End.of
    { app := fun p ↦ ModuleCat.ofHom
        { toFun := fun g h ↦ g h * c.unop
          map_add' := fun g₁ g₂ ↦ by funext h; exact add_mul (g₁ h) (g₂ h) c.unop
          map_smul' := fun r g ↦ by funext h; exact mul_assoc r (g h) c.unop }
      naturality := fun {p q} _ ↦ by
        classical
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        funext ⟨hq⟩
        change (if hp : p ∈ I then g ⟨hp⟩ else 0) * c.unop =
          if hp : p ∈ I then g ⟨hp⟩ * c.unop else 0
        split_ifs with hp <;> simp }
  map_one' :=
    End.ext <| NatTrans.ext <| funext fun _ ↦
      ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h ↦ mul_one (g h)
  map_mul' c d :=
    End.ext <| NatTrans.ext <| funext fun _ ↦
      ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h ↦
        (mul_assoc (g h) d.unop c.unop).symm
  map_zero' :=
    End.ext <| NatTrans.ext <| funext fun _ ↦
      ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h ↦ mul_zero (g h)
  map_add' c d :=
    End.ext <| NatTrans.ext <| funext fun _ ↦
      ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun h ↦
        mul_add (g h) c.unop d.unop

/-- Pointwise action of `intervalModuleEndFromOpposite R I c` on a stalk element `g`. -/
@[simp]
lemma intervalModuleEndFromOpposite_apply_app (R : Type u) [Ring R] (I : Set P) [I.OrdConnected]
    (c : Rᵐᵒᵖ) (p : P) (g : (intervalModule R I).obj p) (h : PLift (p ∈ I)) :
    (intervalModuleEndFromOpposite R I c).asHom.app p g h = g h * c.unop := by
  rfl

/-- Extracting the scalar of `intervalModuleEndFromOpposite R I c` at any `p ∈ I` yields
`c.unop`. -/
@[simp]
lemma intervalModuleEndScalar_fromOpposite (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    {p : P} (hp : p ∈ I) (c : Rᵐᵒᵖ) :
    intervalModuleEndScalar R hp (intervalModuleEndFromOpposite R I c) = c.unop := by
  change 1 * c.unop = c.unop
  exact one_mul c.unop

/-- Explicit unital ring isomorphism `End (intervalModule R I) ≃+* Rᵐᵒᵖ` for any poset-connected
order-convex subset `I : Set P`. -/
noncomputable def intervalModuleEndRingEquiv (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    (hI : IsPosetConnected I) : End (intervalModule R I) ≃+* Rᵐᵒᵖ :=
  RingEquiv.symm
    { intervalModuleEndFromOpposite R I with
      invFun := fun η ↦ MulOpposite.op (intervalModuleEndScalar R hI.nonempty.some_mem η)
      left_inv := fun c ↦ by
        apply MulOpposite.unop_injective
        exact intervalModuleEndScalar_fromOpposite R hI.nonempty.some_mem c
      right_inv := fun η ↦ by
        apply End.ext
        apply NatTrans.ext
        funext p
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        funext ⟨hp⟩
        have hsc := intervalModuleEndScalar_eq_of_isPosetConnected R hI η hI.nonempty.some_mem hp
        change g ⟨hp⟩ * intervalModuleEndScalar R hI.nonempty.some_mem η = η.asHom.app p g ⟨hp⟩
        rw [hsc, ← intervalModule_end_app_apply R η hp g ⟨hp⟩] }

/-- The inverse of `intervalModuleEndRingEquiv` is `intervalModuleEndFromOpposite`. -/
@[simp]
lemma intervalModuleEndRingEquiv_symm_apply (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    (hI : IsPosetConnected I) (c : Rᵐᵒᵖ) :
    (intervalModuleEndRingEquiv R hI).symm c = intervalModuleEndFromOpposite R I c := by
  rfl

/-- At any element `p ∈ I` of a poset-connected interval `I`, `intervalModuleEndRingEquiv` sends
`η` to `MulOpposite.op (intervalModuleEndScalar R hp η)`. -/
lemma intervalModuleEndRingEquiv_apply_of_mem (R : Type u) [Ring R] {I : Set P} [I.OrdConnected]
    (hI : IsPosetConnected I) (η : End (intervalModule R I)) {p : P} (hp : p ∈ I) :
    intervalModuleEndRingEquiv R hI η = MulOpposite.op (intervalModuleEndScalar R hp η) := by
  change MulOpposite.op (intervalModuleEndScalar R hI.nonempty.some_mem η) =
    MulOpposite.op (intervalModuleEndScalar R hp η)
  rw [intervalModuleEndScalar_eq_of_isPosetConnected R hI η hI.nonempty.some_mem hp]

/-- Over a commutative ring `R`, the endomorphism ring `End (intervalModule R I)` of any
poset-connected order-convex subset `I : Set P` is canonically isomorphic to `R`. -/
noncomputable def intervalModuleEndCommRingEquiv (R : Type u) [CommRing R] {I : Set P}
    [I.OrdConnected] (hI : IsPosetConnected I) : End (intervalModule R I) ≃+* R :=
  (intervalModuleEndRingEquiv R hI).trans (RingEquiv.toOpposite R).symm

/-- Definitional unfolding of `PaperLib.CategoryTheory.intervalModuleEndCommRingEquiv`. -/
lemma intervalModuleEndCommRingEquiv_def (R : Type u) [CommRing R] {I : Set P}
    [I.OrdConnected] (hI : IsPosetConnected I) :
    intervalModuleEndCommRingEquiv R hI =
      (intervalModuleEndRingEquiv R hI).trans (RingEquiv.toOpposite R).symm := by
  rfl

/-- Over a commutative ring `R`, `intervalModuleEndCommRingEquiv` sends `η` to
`intervalModuleEndScalar R hp η` for every `p ∈ I`. -/
lemma intervalModuleEndCommRingEquiv_apply_of_mem (R : Type u) [CommRing R] {I : Set P}
    [I.OrdConnected] (hI : IsPosetConnected I) (η : End (intervalModule R I)) {p : P}
    (hp : p ∈ I) :
    intervalModuleEndCommRingEquiv R hI η = intervalModuleEndScalar R hp η := by
  change (RingEquiv.toOpposite R).symm (intervalModuleEndRingEquiv R hI η) =
    intervalModuleEndScalar R hp η
  rw [intervalModuleEndRingEquiv_apply_of_mem R hI η hp, RingEquiv.toOpposite_symm_apply,
    MulOpposite.unop_op]

/-- Over a commutative ring `R`, `(intervalModuleEndCommRingEquiv R hI).symm r` acts by scalar
multiplication by `r`. -/
@[simp]
lemma intervalModuleEndCommRingEquiv_symm_apply (R : Type u) [CommRing R] {I : Set P}
    [I.OrdConnected] (hI : IsPosetConnected I) (r : R) :
    (intervalModuleEndCommRingEquiv R hI).symm r =
      intervalModuleEndFromOpposite R I (MulOpposite.op r) := by
  rfl

end EndomorphismRing

section Indecomposable

variable {P : Type v} [Preorder P]

private noncomputable def intervalModuleUnionIn (R : Type u) [Ring R] {I A B : Set P}
    [I.OrdConnected] [A.OrdConnected] (hsub : A ⊆ I) (hunion : I = A ∪ B)
    (hnole : ∀ ⦃x : P⦄, x ∈ A → ∀ ⦃y : P⦄, y ∈ B → ¬ x ≤ y) :
    intervalModule R A ⟶ intervalModule R I where
  app p := ModuleCat.ofHom
    { toFun := fun g _ ↦ by
        classical
        exact if hpA : p ∈ A then g ⟨hpA⟩ else 0
      map_add' := fun g₁ g₂ ↦ by
        classical
        funext _
        change (if hpA : p ∈ A then g₁ ⟨hpA⟩ + g₂ ⟨hpA⟩ else 0) =
          (if hpA : p ∈ A then g₁ ⟨hpA⟩ else 0) + (if hpA : p ∈ A then g₂ ⟨hpA⟩ else 0)
        split_ifs with hpA <;> simp
      map_smul' := fun r g ↦ by
        classical
        funext _
        change (if hpA : p ∈ A then r * g ⟨hpA⟩ else 0) =
          r * (if hpA : p ∈ A then g ⟨hpA⟩ else 0)
        split_ifs with hpA <;> simp }
  naturality {p q} f := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    funext ⟨hq⟩
    change (if hqA : q ∈ A then (if hpA : p ∈ A then g ⟨hpA⟩ else 0) else 0) =
      if hp : p ∈ I then (if hpA : p ∈ A then g ⟨hpA⟩ else 0) else 0
    by_cases hpA : p ∈ A
    · have hp : p ∈ I := hsub hpA
      by_cases hqA : q ∈ A
      · simp [hp, hpA, hqA]
      · have hqB : q ∈ B := ((hunion ▸ hq) : q ∈ A ∪ B).resolve_left hqA
        exact (hnole hpA hqB (leOfHom f)).elim
    · simp [hpA]

private noncomputable def intervalModuleUnionRetr (R : Type u) [Ring R] {I A B : Set P}
    [I.OrdConnected] [A.OrdConnected] (hsub : A ⊆ I) (hunion : I = A ∪ B)
    (hnole : ∀ ⦃x : P⦄, x ∈ B → ∀ ⦃y : P⦄, y ∈ A → ¬ x ≤ y) :
    intervalModule R I ⟶ intervalModule R A where
  app p := ModuleCat.ofHom
    { toFun := fun g ⟨hpA⟩ ↦ g ⟨hsub hpA⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  naturality {p q} f := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    funext ⟨hqA⟩
    change (if hp : p ∈ I then g ⟨hp⟩ else 0) =
      if hpA : p ∈ A then g ⟨hsub hpA⟩ else 0
    by_cases hpA : p ∈ A
    · have hp : p ∈ I := hsub hpA
      simp [hpA, hp]
    · by_cases hp : p ∈ I
      · have hpB : p ∈ B := ((hunion ▸ hp) : p ∈ A ∪ B).resolve_left hpA
        exact (hnole hpB hqA (leOfHom f)).elim
      · simp [hpA, hp]

/-- Natural biproduct decomposition `intervalModule R I ≅ intervalModule R I₁ ⊞ intervalModule R I₂`
across any disjoint union `I = I₁ ∪ I₂` of order-convex subsets with no comparable pairs between
`I₁` and `I₂`. -/
noncomputable def intervalModuleUnionIso (R : Type u) [Ring R] {I I₁ I₂ : Set P} [I.OrdConnected]
    [I₁.OrdConnected] [I₂.OrdConnected] (hdisj : Disjoint I₁ I₂) (hunion : I = I₁ ∪ I₂)
    (hincomp : ∀ ⦃x : P⦄, x ∈ I₁ → ∀ ⦃y : P⦄, y ∈ I₂ → ¬ x ≤ y ∧ ¬ y ≤ x) :
    intervalModule R I ≅ intervalModule R I₁ ⊞ intervalModule R I₂ := by
  have hsub₁ : I₁ ⊆ I := fun _ hx ↦ hunion ▸ Or.inl hx
  have hsub₂ : I₂ ⊆ I := fun _ hx ↦ hunion ▸ Or.inr hx
  have hunion' : I = I₂ ∪ I₁ := hunion.trans (Set.union_comm I₁ I₂)
  let i₁ := intervalModuleUnionIn R hsub₁ hunion fun x hx y hy ↦ (hincomp hx hy).1
  let r₁ := intervalModuleUnionRetr R hsub₁ hunion fun y hy x hx ↦ (hincomp hx hy).2
  let i₂ := intervalModuleUnionIn R hsub₂ hunion' fun y hy x hx ↦ (hincomp hx hy).2
  let r₂ := intervalModuleUnionRetr R hsub₂ hunion' fun x hx y hy ↦ (hincomp hx hy).1
  refine TauCeti.isoBiprodOfRetracts i₁ r₁ i₂ r₂ ?_ ?_ ?_
  · classical
    refine NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <| LinearMap.ext fun g ↦
      funext fun ⟨hp₁⟩ ↦ ?_
    change (if hp₁' : p ∈ I₁ then g ⟨hp₁'⟩ else 0) = g ⟨hp₁⟩
    simp [hp₁]
  · classical
    refine NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <| LinearMap.ext fun g ↦
      funext fun ⟨hp₂⟩ ↦ ?_
    change (if hp₂' : p ∈ I₂ then g ⟨hp₂'⟩ else 0) = g ⟨hp₂⟩
    simp [hp₂]
  · classical
    refine NatTrans.ext <| funext fun p ↦ ModuleCat.hom_ext <| LinearMap.ext fun g ↦
      funext fun ⟨hp⟩ ↦ ?_
    change (if hp₁ : p ∈ I₁ then g ⟨hsub₁ hp₁⟩ else 0) +
      (if hp₂ : p ∈ I₂ then g ⟨hsub₂ hp₂⟩ else 0) = g ⟨hp⟩
    rcases (hunion ▸ hp : p ∈ I₁ ∪ I₂) with hp₁ | hp₂
    · have hp₂ : p ∉ I₂ := Set.disjoint_left.mp hdisj hp₁
      simp [hp₁, hp₂]
    · have hp₁ : p ∉ I₁ := Set.disjoint_right.mp hdisj hp₂
      simp [hp₁, hp₂]

/-- Composing the forward morphism of `intervalModuleUnionIso` with `biprod.fst` restricts each
stalk along `I₁ ⊆ I`. -/
lemma intervalModuleUnionIso_hom_fst_apply (R : Type u) [Ring R] {I I₁ I₂ : Set P} [I.OrdConnected]
    [I₁.OrdConnected] [I₂.OrdConnected] (hdisj : Disjoint I₁ I₂) (hunion : I = I₁ ∪ I₂)
    (hincomp : ∀ ⦃x : P⦄, x ∈ I₁ → ∀ ⦃y : P⦄, y ∈ I₂ → ¬ x ≤ y ∧ ¬ y ≤ x) (p : P)
    (g : (intervalModule R I).obj p) (hp₁ : PLift (p ∈ I₁)) :
    (((intervalModuleUnionIso R hdisj hunion hincomp).hom ≫ biprod.fst).app p g) hp₁ =
      g ⟨hunion ▸ Or.inl hp₁.down⟩ := by
  dsimp only [intervalModuleUnionIso]
  rw [TauCeti.isoBiprodOfRetracts_hom, biprod.lift_fst]
  rfl

/-- Composing the forward morphism of `intervalModuleUnionIso` with `biprod.snd` restricts each
stalk along `I₂ ⊆ I`. -/
lemma intervalModuleUnionIso_hom_snd_apply (R : Type u) [Ring R] {I I₁ I₂ : Set P} [I.OrdConnected]
    [I₁.OrdConnected] [I₂.OrdConnected] (hdisj : Disjoint I₁ I₂) (hunion : I = I₁ ∪ I₂)
    (hincomp : ∀ ⦃x : P⦄, x ∈ I₁ → ∀ ⦃y : P⦄, y ∈ I₂ → ¬ x ≤ y ∧ ¬ y ≤ x) (p : P)
    (g : (intervalModule R I).obj p) (hp₂ : PLift (p ∈ I₂)) :
    (((intervalModuleUnionIso R hdisj hunion hincomp).hom ≫ biprod.snd).app p g) hp₂ =
      g ⟨hunion ▸ Or.inr hp₂.down⟩ := by
  dsimp only [intervalModuleUnionIso]
  rw [TauCeti.isoBiprodOfRetracts_hom, biprod.lift_snd]
  rfl

/-- Pointwise characterization of the biproduct projections of
`PaperLib.CategoryTheory.intervalModuleUnionIso`. -/
lemma intervalModuleUnionIso_def (R : Type u) [Ring R] {I I₁ I₂ : Set P} [I.OrdConnected]
    [I₁.OrdConnected] [I₂.OrdConnected] (hdisj : Disjoint I₁ I₂) (hunion : I = I₁ ∪ I₂)
    (hincomp : ∀ ⦃x : P⦄, x ∈ I₁ → ∀ ⦃y : P⦄, y ∈ I₂ → ¬ x ≤ y ∧ ¬ y ≤ x) :
    (∀ (p : P) (g : (intervalModule R I).obj p) (hp₁ : PLift (p ∈ I₁)),
      (((intervalModuleUnionIso R hdisj hunion hincomp).hom ≫ biprod.fst).app p g) hp₁ =
        g ⟨hunion ▸ Or.inl hp₁.down⟩) ∧
    (∀ (p : P) (g : (intervalModule R I).obj p) (hp₂ : PLift (p ∈ I₂)),
      (((intervalModuleUnionIso R hdisj hunion hincomp).hom ≫ biprod.snd).app p g) hp₂ =
        g ⟨hunion ▸ Or.inr hp₂.down⟩) :=
  ⟨intervalModuleUnionIso_hom_fst_apply R hdisj hunion hincomp,
    intervalModuleUnionIso_hom_snd_apply R hdisj hunion hincomp⟩

/-- Over any ring `R`, if `intervalModule R I` is indecomposable, then `I` is poset-connected. -/
theorem isPosetConnected_of_indecomposable_intervalModule (R : Type u) [Ring R] {I : Set P}
    [I.OrdConnected] (h : Indecomposable (intervalModule R I)) : IsPosetConnected I := by
  have hR : Nontrivial R := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply h.1
    rw [Functor.isZero_iff]
    intro p
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    funext k
    exact Subsingleton.elim _ _
  have hne : I.Nonempty := by
    rw [← _root_.Set.ne_empty_iff_nonempty]
    intro hemp
    exact h.1 ((isZero_intervalModule_iff R I).mpr hemp)
  by_contra hnc
  obtain ⟨I₁, I₂, hord₁, hord₂, hne₁, hne₂, hdisj, hunion, hincomp⟩ :=
    exists_ordConnected_partition_of_not_isPosetConnected hne hnc
  let _ : I₁.OrdConnected := hord₁
  let _ : I₂.OrdConnected := hord₂
  rcases h.2 (intervalModule R I₁) (intervalModule R I₂)
    (intervalModuleUnionIso R hdisj hunion hincomp) with h₁ | h₂
  · exact hne₁.ne_empty ((isZero_intervalModule_iff R I₁).mp h₁)
  · exact hne₂.ne_empty ((isZero_intervalModule_iff R I₂).mp h₂)

/-- Over a local ring `R`, the endomorphism ring `End (intervalModule R I)` of any poset-connected
order-convex subset `I : Set P` is local. -/
theorem isLocalRing_end_intervalModule (R : Type u) [Ring R] [IsLocalRing R] {I : Set P}
    [I.OrdConnected] (hI : IsPosetConnected I) : IsLocalRing (End (intervalModule R I)) :=
  (intervalModuleEndRingEquiv R hI).symm.isLocalRing

/-- Over a local ring `R`, `intervalModule R I` is indecomposable whenever `I` is
poset-connected. -/
theorem Indecomposable.intervalModule_of_isPosetConnected (R : Type u) [Ring R] [IsLocalRing R]
    {I : Set P} [I.OrdConnected] (hI : IsPosetConnected I) :
    Indecomposable (intervalModule R I) := by
  have : IsLocalRing (End (intervalModule R I)) := isLocalRing_end_intervalModule R hI
  exact TauCeti.indecomposable_of_isLocalRing_end

/-- Over any local ring `R`, the interval persistence module `intervalModule R I` is indecomposable
if and only if `I` is poset-connected. -/
@[simp]
theorem indecomposable_intervalModule_iff (R : Type u) [Ring R] [IsLocalRing R] (I : Set P)
    [I.OrdConnected] : Indecomposable (intervalModule R I) ↔ IsPosetConnected I :=
  ⟨isPosetConnected_of_indecomposable_intervalModule R,
    Indecomposable.intervalModule_of_isPosetConnected R⟩

/-- Over any division ring `K`, the interval persistence module `intervalModule K I` is
indecomposable if and only if `I` is poset-connected. -/
theorem indecomposable_intervalModule_iff_of_divisionRing (K : Type u) [DivisionRing K]
    (I : Set P) [I.OrdConnected] : Indecomposable (intervalModule K I) ↔ IsPosetConnected I := by
  have : IsLocalRing K := by
    classical
    exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
      if ha : a = 0 then Or.inr (by rw [ha, sub_zero]; exact isUnit_one)
      else Or.inl (IsUnit.mk0 a ha)
  exact indecomposable_intervalModule_iff K I

end Indecomposable

section ConcreteWitnesses

/-- Concrete positive multiparameter witness on `ℕ × ℕ`: for `a ≤ b` in `ℕ × ℕ`, the rectangle
interval persistence module `intervalModule R (Set.Icc a b)` over a local ring `R` is
indecomposable. -/
theorem indecomposable_intervalModule_Icc_natProd (R : Type u) [Ring R] [IsLocalRing R]
    {a b : ℕ × ℕ} (hab : a ≤ b) : Indecomposable (intervalModule R (_root_.Set.Icc a b)) :=
  Indecomposable.intervalModule_of_isPosetConnected R (isPosetConnected_Icc hab)

/-- Concrete negative multiparameter witness on `ℕ × ℕ`: the antichain interval persistence module
`intervalModule R PaperLib.Set.antichainPairNat` over any ring `R` is decomposable (not
indecomposable). -/
theorem not_indecomposable_intervalModule_antichainPairNat (R : Type u) [Ring R] :
    ¬ Indecomposable (intervalModule R antichainPairNat) := fun h ↦
  not_isPosetConnected_antichainPairNat (isPosetConnected_of_indecomposable_intervalModule R h)

end ConcreteWitnesses

end PaperLib.CategoryTheory
