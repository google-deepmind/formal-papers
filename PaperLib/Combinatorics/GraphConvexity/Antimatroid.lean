module

public import PaperLib.Combinatorics.GraphConvexity.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.Order.Closure

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Antimatroidal Quasi-Closures, Convex Geometries, and Affine Convex Hulls

This module develops combinatorial quasi-closure operators, grounded closure operators, and the
antimatroidal (anti-exchange) axiom on power sets `Set E`, bridging them to order-theoretic
`ClosureOperator (Set E)`, abstract convexity spaces and Minkowski–Krein–Milman convex geometries
(`Set.IsConvexGeometryFamily`), poset closures, and real vector-space and affine-space convex
combinations following Edelman–Jamison (1985) and Korte–Lovász–Schrader (1991). All results are
established under standard Lean axioms.

## Main declarations

- `Set.IsQuasiClosureOp`, `Set.IsClosureOp`, `ClosureOperator.isQuasiClosureOp`,
  `Set.IsQuasiClosureOp.toClosureOperator`, `Set.quasiClosureOpEquivClosureOperator`,
  `Set.closureOpEquivGroundedClosureOperator`: quasi-closures, grounded closures (`τ ∅ = ∅`), and
  canonical equivalences with `ClosureOperator (Set E)`.
- `Set.IsAntimatroidal`, `Set.IsQuasiClosureOp.isAntimatroidal_iff_mem_of_mem_insert`,
  `Set.quasiClosureEquivClosureCompl`, `Set.antimatroidalQuasiClosureEquivClosureCompl`: the
  anti-exchange axiom, symmetric insertion criterion, and ghost-element bijections.
- `Set.closedSets`, `Set.IsQuasiClosureOp.convexityHull_closedSets_eq`,
  `Set.IsQuasiClosureOp.isAntimatroidal_iff_hasAntiExchange_closedSets`,
  `Set.IsClosureOp.isConvexityFamily_closedSets`,
  `Set.IsClosureOp.isAntimatroidal_iff_isConvexGeometryFamily_closedSets`: closed-set hull
  recovery and the Edelman–Jamison equivalence with `Set.IsConvexGeometryFamily`.
- `Set.downsetClosure`, `Set.orderIntervalClosure`, `Set.isAntimatroidal_convexHull`,
  `AffineSpace.IsConvexCombination`, `AffineSpace.IsNontrivialConvexCombination`,
  `AffineSpace.convexHullSet`, `AffineSpace.isNontrivialConvexCombination_iff_erase`,
  `Set.pairClosureFin3`: poset, vector-space, and affine-space antimatroids, nontrivial convex
  combination characterization via deletion, and positive/negative benchmarks on `Fin 3`.

## References

* Darij Grinberg, *The Elser nuclei sum revisited*, arXiv:2009.11527 (2020) (source licensed
  under CC0 1.0).
-/

public section

namespace Set

/-! ### Quasi-Closure and Grounded Closure Operators -/

section QuasiClosure

variable {E : Type*} {τ : Set E → Set E}

/-- A map `τ : Set E → Set E` is a *quasi-closure operator* on `Set E` if it is extensive
(`A ⊆ τ A`), monotone with respect to inclusion, and idempotent (`τ (τ A) = τ A`). -/
def IsQuasiClosureOp (τ : Set E → Set E) : Prop :=
  (∀ A, A ⊆ τ A) ∧ Monotone τ ∧ ∀ A, τ (τ A) = τ A

/-- Definitional equality for `Set.IsQuasiClosureOp`. -/
theorem isQuasiClosureOp_def (τ : Set E → Set E) :
    IsQuasiClosureOp τ = ((∀ A, A ⊆ τ A) ∧ Monotone τ ∧ ∀ A, τ (τ A) = τ A) := Eq.symm rfl

@[simp, grind =]
theorem isQuasiClosureOp_iff :
    IsQuasiClosureOp τ ↔ (∀ A, A ⊆ τ A) ∧ Monotone τ ∧ ∀ A, τ (τ A) = τ A := by
  rw [isQuasiClosureOp_def]

/-- Extensivity of a quasi-closure operator: `A ⊆ τ A`. -/
theorem IsQuasiClosureOp.subset (hτ : IsQuasiClosureOp τ) (A : Set E) : A ⊆ τ A := hτ.1 A

/-- Monotonicity of a quasi-closure operator with respect to inclusion. -/
theorem IsQuasiClosureOp.mono (hτ : IsQuasiClosureOp τ) : Monotone τ := hτ.2.1

/-- Idempotence of a quasi-closure operator: `τ (τ A) = τ A`. -/
theorem IsQuasiClosureOp.idem (hτ : IsQuasiClosureOp τ) (A : Set E) : τ (τ A) = τ A := hτ.2.2 A

/-- Every quasi-closure operator fixes `Set.univ`. -/
theorem IsQuasiClosureOp.univ_eq (hτ : IsQuasiClosureOp τ) : τ Set.univ = Set.univ :=
  eq_univ_of_univ_subset (hτ.subset Set.univ)

/-- Minimality among fixed sets of a quasi-closure operator. -/
theorem IsQuasiClosureOp.min_of_fixed (hτ : IsQuasiClosureOp τ) {A B : Set E} (hAB : A ⊆ B)
    (hB : τ B = B) : τ A ⊆ B := hB ▸ hτ.mono hAB

/-- Adjoining an element `z ∈ τ X` does not enlarge `τ X`. -/
theorem IsQuasiClosureOp.insert_eq_self_of_mem (hτ : IsQuasiClosureOp τ) {X : Set E} {z : E}
    (hz : z ∈ τ X) : τ (insert z X) = τ X :=
  subset_antisymm
    (by simpa only [hτ.idem X] using hτ.mono (insert_subset hz (hτ.subset X)))
    (hτ.mono (subset_insert z X))

/-- Absorbing `τ` inside an insertion: `τ (insert z (τ X)) = τ (insert z X)`. -/
theorem IsQuasiClosureOp.insert_closure_eq (hτ : IsQuasiClosureOp τ) (X : Set E) (z : E) :
    τ (insert z (τ X)) = τ (insert z X) := by
  refine subset_antisymm ?_ (hτ.mono (insert_subset_insert (hτ.subset X)))
  have hsub : insert z (τ X) ⊆ τ (insert z X) :=
    insert_subset (hτ.subset (insert z X) (mem_insert z X)) (hτ.mono (subset_insert z X))
  simpa only [hτ.idem (insert z X)] using hτ.mono hsub

/-- Bundle a quasi-closure operator `τ : Set E → Set E` as a `ClosureOperator (Set E)`. -/
def IsQuasiClosureOp.toClosureOperator (hτ : IsQuasiClosureOp τ) : ClosureOperator (Set E) :=
  ClosureOperator.mk' τ hτ.mono hτ.subset fun A ↦ (hτ.idem A).le

/-- Definitional equality for `Set.IsQuasiClosureOp.toClosureOperator`. -/
theorem IsQuasiClosureOp.toClosureOperator_def (hτ : IsQuasiClosureOp τ) :
    hτ.toClosureOperator = ClosureOperator.mk' τ hτ.mono hτ.subset fun A ↦ (hτ.idem A).le :=
  Eq.symm rfl

@[simp, grind =]
theorem IsQuasiClosureOp.toClosureOperator_apply (hτ : IsQuasiClosureOp τ) (A : Set E) :
    hτ.toClosureOperator A = τ A := by rw [toClosureOperator_def]; rfl

/-- A map `τ : Set E → Set E` is a grounded combinatorial *closure operator* if it is a
quasi-closure operator satisfying `τ ∅ = ∅`. -/
def IsClosureOp (τ : Set E → Set E) : Prop := IsQuasiClosureOp τ ∧ τ ∅ = ∅

/-- Definitional equality for `Set.IsClosureOp`. -/
theorem isClosureOp_def (τ : Set E → Set E) : IsClosureOp τ = (IsQuasiClosureOp τ ∧ τ ∅ = ∅) :=
  Eq.symm rfl

@[simp, grind =]
theorem isClosureOp_iff : IsClosureOp τ ↔ IsQuasiClosureOp τ ∧ τ ∅ = ∅ := by rw [isClosureOp_def]

/-- Every grounded closure operator is a quasi-closure operator. -/
theorem IsClosureOp.isQuasiClosureOp (hτ : IsClosureOp τ) : IsQuasiClosureOp τ := hτ.1

/-- Every grounded closure operator maps `∅` to `∅`. -/
theorem IsClosureOp.empty (hτ : IsClosureOp τ) : τ ∅ = ∅ := hτ.2

end QuasiClosure

end Set

namespace ClosureOperator

/-- Every order-theoretic `ClosureOperator (Set E)` satisfies `Set.IsQuasiClosureOp`. -/
theorem isQuasiClosureOp {E : Type*} (c : ClosureOperator (Set E)) : Set.IsQuasiClosureOp c :=
  Set.isQuasiClosureOp_iff.mpr ⟨c.le_closure, c.monotone, c.idempotent⟩

/-- An order-theoretic `ClosureOperator (Set E)` satisfies `Set.IsClosureOp` iff it fixes `∅`. -/
@[grind =]
theorem isClosureOp_iff {E : Type*} {c : ClosureOperator (Set E)} :
    Set.IsClosureOp c ↔ c ∅ = ∅ :=
  ⟨fun h ↦ h.empty, fun h0 ↦ Set.isClosureOp_iff.mpr ⟨c.isQuasiClosureOp, h0⟩⟩

end ClosureOperator

namespace Set

section ClosureOperatorBridge

variable {E : Type*}

/-- Canonical equivalence between bundled quasi-closure operators on `Set E` and
`ClosureOperator (Set E)`. -/
def quasiClosureOpEquivClosureOperator :
    {τ : Set E → Set E // IsQuasiClosureOp τ} ≃ ClosureOperator (Set E) where
  toFun τ := τ.property.toClosureOperator
  invFun c := ⟨c, c.isQuasiClosureOp⟩
  left_inv τ := Subtype.ext (funext τ.property.toClosureOperator_apply)
  right_inv c := ClosureOperator.ext _ _ fun A ↦ c.isQuasiClosureOp.toClosureOperator_apply A

@[simp, grind =]
theorem quasiClosureOpEquivClosureOperator_apply
    (τ : {τ : Set E → Set E // IsQuasiClosureOp τ}) (A : Set E) :
    quasiClosureOpEquivClosureOperator τ A = τ.val A := τ.property.toClosureOperator_apply A

@[simp, grind =]
theorem quasiClosureOpEquivClosureOperator_symm_apply
    (c : ClosureOperator (Set E)) (A : Set E) :
    (quasiClosureOpEquivClosureOperator.symm c).val A = c A := Eq.symm rfl

/-- Canonical equivalence between grounded combinatorial closure operators on `Set E` and
order-theoretic closure operators `c : ClosureOperator (Set E)` satisfying `c ∅ = ∅`. -/
def closureOpEquivGroundedClosureOperator :
    {τ : Set E → Set E // IsClosureOp τ} ≃ {c : ClosureOperator (Set E) // c ∅ = ∅} where
  toFun τ := ⟨τ.property.isQuasiClosureOp.toClosureOperator,
    (τ.property.isQuasiClosureOp.toClosureOperator_apply ∅).trans τ.property.empty⟩
  invFun c := ⟨c.val, c.val.isClosureOp_iff.mpr c.property⟩
  left_inv τ := Subtype.ext (funext τ.property.isQuasiClosureOp.toClosureOperator_apply)
  right_inv c := Subtype.ext (ClosureOperator.ext _ _ fun A ↦
    c.val.isQuasiClosureOp.toClosureOperator_apply A)

@[simp, grind =]
theorem closureOpEquivGroundedClosureOperator_apply
    (τ : {τ : Set E → Set E // IsClosureOp τ}) (A : Set E) :
    (closureOpEquivGroundedClosureOperator τ).val A = τ.val A :=
  τ.property.isQuasiClosureOp.toClosureOperator_apply A

@[simp, grind =]
theorem closureOpEquivGroundedClosureOperator_symm_apply
    (c : {c : ClosureOperator (Set E) // c ∅ = ∅}) (A : Set E) :
    (closureOpEquivGroundedClosureOperator.symm c).val A = c.val A := Eq.symm rfl

end ClosureOperatorBridge

/-! ### Antimatroidal Axiom, Ghost-Element Reduction, and Edelman–Jamison Bridge -/

section Antimatroidal

variable {E : Type*} {τ : Set E → Set E}

/-- A map `τ : Set E → Set E` satisfies the *antimatroidal* (anti-exchange) axiom if for every
`X : Set E` and distinct `y, z ∉ τ X`, `z ∈ τ (insert y X)` implies `y ∉ τ (insert z X)`. -/
def IsAntimatroidal (τ : Set E → Set E) : Prop :=
  ∀ X : Set E, ∀ y z : E, y ∉ τ X → z ∉ τ X → y ≠ z → z ∈ τ (insert y X) → y ∉ τ (insert z X)

/-- Definitional equality for `Set.IsAntimatroidal`. -/
theorem isAntimatroidal_def (τ : Set E → Set E) :
    IsAntimatroidal τ = (∀ X : Set E, ∀ y z : E, y ∉ τ X → z ∉ τ X → y ≠ z →
      z ∈ τ (insert y X) → y ∉ τ (insert z X)) := Eq.symm rfl

@[simp, grind =]
theorem isAntimatroidal_iff :
    IsAntimatroidal τ ↔ ∀ X : Set E, ∀ y z : E, y ∉ τ X → z ∉ τ X → y ≠ z →
      z ∈ τ (insert y X) → y ∉ τ (insert z X) := by rw [isAntimatroidal_def]

/-- Implicit-binder projection for `Set.IsAntimatroidal`. -/
theorem IsAntimatroidal.notMem_insert (ha : IsAntimatroidal τ) {X : Set E} {y z : E}
    (hy : y ∉ τ X) (hz : z ∉ τ X) (hne : y ≠ z) (hzins : z ∈ τ (insert y X)) :
    y ∉ τ (insert z X) := ha X y z hy hz hne hzins

/-- For an antimatroidal quasi-closure operator, mutual insertion membership
`z ∈ τ (insert y X)` and `y ∈ τ (insert z X)` for distinct `y ≠ z` forces `y ∈ τ X`. -/
theorem IsQuasiClosureOp.mem_of_mem_insert_of_mem_insert (hτ : IsQuasiClosureOp τ)
    (ha : IsAntimatroidal τ) {X : Set E} {y z : E} (hne : y ≠ z)
    (hz : z ∈ τ (insert y X)) (hy : y ∈ τ (insert z X)) : y ∈ τ X := by
  by_contra hyX
  by_cases hzX : z ∈ τ X
  · exact hyX ((hτ.insert_eq_self_of_mem hzX) ▸ hy)
  · exact ha X y z hyX hzX hne hz hy

/-- Symmetric companion to `Set.IsQuasiClosureOp.mem_of_mem_insert_of_mem_insert`. -/
theorem IsQuasiClosureOp.mem_right_of_mem_insert_of_mem_insert (hτ : IsQuasiClosureOp τ)
    (ha : IsAntimatroidal τ) {X : Set E} {y z : E} (hne : y ≠ z)
    (hz : z ∈ τ (insert y X)) (hy : y ∈ τ (insert z X)) : z ∈ τ X :=
  hτ.mem_of_mem_insert_of_mem_insert ha hne.symm hy hz

/-- Verifying the symmetric insertion criterion on `τ`-closed sets suffices for
`Set.IsAntimatroidal` when `τ` is a quasi-closure operator. -/
theorem IsQuasiClosureOp.isAntimatroidal_of_closed (hτ : IsQuasiClosureOp τ)
    (h : ∀ S : Set E, ∀ y z : E, τ S = S → y ≠ z →
      z ∈ τ (insert y S) → y ∈ τ (insert z S) → y ∈ S) : IsAntimatroidal τ := by
  intro X y z hyX _ hne hz hy
  rw [← hτ.insert_closure_eq X y] at hz
  rw [← hτ.insert_closure_eq X z] at hy
  exact hyX (h (τ X) y z (hτ.idem X) hne hz hy)

/-- Converse to `Set.IsQuasiClosureOp.mem_of_mem_insert_of_mem_insert`. -/
theorem IsQuasiClosureOp.isAntimatroidal_of_mem_of_mem_insert (hτ : IsQuasiClosureOp τ)
    (h : ∀ X : Set E, ∀ y z : E, y ≠ z → z ∈ τ (insert y X) → y ∈ τ (insert z X) → y ∈ τ X) :
    IsAntimatroidal τ :=
  hτ.isAntimatroidal_of_closed fun S y z hS hne hz hy ↦ hS ▸ h S y z hne hz hy

/-- Symmetric exchange characterization of `Set.IsAntimatroidal` for quasi-closure operators. -/
theorem IsQuasiClosureOp.isAntimatroidal_iff_mem_of_mem_insert (hτ : IsQuasiClosureOp τ) :
    IsAntimatroidal τ ↔
      ∀ X : Set E, ∀ y z : E, y ≠ z → z ∈ τ (insert y X) → y ∈ τ (insert z X) → y ∈ τ X :=
  ⟨fun ha _ _ _ hne hz hy ↦ hτ.mem_of_mem_insert_of_mem_insert ha hne hz hy,
    hτ.isAntimatroidal_of_mem_of_mem_insert⟩

/-- Restricting a quasi-closure operator `τ` on `Set E` to `↥S` yields a quasi-closure operator
on `Set ↥S`. -/
theorem IsQuasiClosureOp.subtypeRestrict (hτ : IsQuasiClosureOp τ) (S : Set E) :
    IsQuasiClosureOp (fun F : Set ↥S ↦ Subtype.val ⁻¹' τ (Subtype.val '' F)) := by
  refine ⟨fun F x hx ↦ hτ.subset _ ⟨x, hx, rfl⟩,
    fun F G hFG ↦ preimage_mono (hτ.mono (image_mono hFG)), fun F ↦ ?_⟩
  have himg : Subtype.val '' (Subtype.val ⁻¹' τ (Subtype.val '' F) : Set ↥S) =
      τ (Subtype.val '' F) ∩ S := by ext x; simp [and_comm]
  have hEq : τ (Subtype.val '' (Subtype.val ⁻¹' τ (Subtype.val '' F) : Set ↥S)) =
      τ (Subtype.val '' F) := by
    rw [himg]
    exact subset_antisymm
      (by simpa only [hτ.idem] using hτ.mono (inter_subset_left (s := τ (Subtype.val '' F))))
      (hτ.mono (subset_inter (hτ.subset _) (Subtype.coe_image_subset S F)))
  ext x; rw [mem_preimage, mem_preimage, hEq]

/-- Restricting a grounded closure operator `τ` on `Set E` to `↥S` preserves `Set.IsClosureOp`. -/
theorem IsClosureOp.subtypeRestrict (hτ : IsClosureOp τ) (S : Set E) :
    IsClosureOp (fun F : Set ↥S ↦ Subtype.val ⁻¹' τ (Subtype.val '' F)) :=
  ⟨hτ.isQuasiClosureOp.subtypeRestrict S, by simp [hτ.empty]⟩

/-- Restricting an antimatroidal operator `τ` on `Set E` to `↥S` preserves
`Set.IsAntimatroidal`. -/
theorem IsAntimatroidal.subtypeRestrict (ha : IsAntimatroidal τ) (S : Set E) :
    IsAntimatroidal (fun F : Set ↥S ↦ Subtype.val ⁻¹' τ (Subtype.val '' F)) := by
  intro F y z hy hz hne hzins
  simp only [mem_preimage, image_insert_eq] at hy hz hzins ⊢
  exact ha (Subtype.val '' F) y.val z.val hy hz (Subtype.val_injective.ne hne) hzins

end Antimatroidal

section GhostReduction

variable {E : Type*}

private lemma preimage_sdiff_eq_preimage (L B : Set E) :
    (Subtype.val : ↥(Lᶜ) → E) ⁻¹' (B \ L) = (Subtype.val : ↥(Lᶜ) → E) ⁻¹' B := by
  ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.property⟩⟩

private lemma ghostRestrict_isClosureOp (L : Set E) {τ : Set E → Set E}
    (hτ : IsQuasiClosureOp τ) (h0 : τ ∅ = L) :
    IsClosureOp (fun F : Set ↥(Lᶜ) ↦ Subtype.val ⁻¹' (τ (Subtype.val '' F) \ L)) := by
  have hfun : (fun F : Set ↥(Lᶜ) ↦ (Subtype.val : ↥(Lᶜ) → E) ⁻¹' (τ (Subtype.val '' F) \ L)) =
      (fun F : Set ↥(Lᶜ) ↦ (Subtype.val : ↥(Lᶜ) → E) ⁻¹' τ (Subtype.val '' F)) :=
    funext fun _ ↦ preimage_sdiff_eq_preimage L _
  rw [hfun]; exact isClosureOp_iff.mpr ⟨hτ.subtypeRestrict Lᶜ, by ext x; simp [h0]⟩

private lemma ghostRestrict_isAntimatroidal (L : Set E) {τ : Set E → Set E}
    (ha : IsAntimatroidal τ) :
    IsAntimatroidal (fun F : Set ↥(Lᶜ) ↦ Subtype.val ⁻¹' (τ (Subtype.val '' F) \ L)) := by
  have hfun : (fun F : Set ↥(Lᶜ) ↦ (Subtype.val : ↥(Lᶜ) → E) ⁻¹' (τ (Subtype.val '' F) \ L)) =
      (fun F : Set ↥(Lᶜ) ↦ (Subtype.val : ↥(Lᶜ) → E) ⁻¹' τ (Subtype.val '' F)) :=
    funext fun _ ↦ preimage_sdiff_eq_preimage L _
  rw [hfun]; exact ha.subtypeRestrict Lᶜ

private lemma ghostExtend_isQuasiClosureOp (L : Set E) {σ : Set ↥(Lᶜ) → Set ↥(Lᶜ)}
    (hσ : IsClosureOp σ) :
    IsQuasiClosureOp (fun A : Set E ↦ (Subtype.val '' σ (Subtype.val ⁻¹' A)) ∪ L) ∧
      ((Subtype.val '' σ (Subtype.val ⁻¹' (∅ : Set E))) ∪ L) = L := by
  refine ⟨isQuasiClosureOp_iff.mpr ⟨fun A x hx ↦ ?_, fun A B hAB ↦ ?_, fun A ↦ ?_⟩,
    by simp [hσ.empty]⟩
  · by_cases hxL : x ∈ L
    · exact Or.inr hxL
    · exact Or.inl ⟨⟨x, hxL⟩, hσ.isQuasiClosureOp.subset _ hx, rfl⟩
  · exact union_subset_union
      (image_mono (hσ.isQuasiClosureOp.mono (preimage_mono hAB))) Subset.rfl
  · have hpre : ∀ G : Set ↥(Lᶜ), (Subtype.val ⁻¹' ((Subtype.val '' G) ∪ L) : Set ↥(Lᶜ)) = G := by
      intro G; ext y
      simp only [mem_preimage, mem_union, mem_image, Subtype.val_injective.eq_iff,
        exists_eq_right]
      exact or_iff_left y.property
    rw [hpre, hσ.isQuasiClosureOp.idem]

private lemma ghostExtend_isAntimatroidal (L : Set E) {σ : Set ↥(Lᶜ) → Set ↥(Lᶜ)}
    (ha : IsAntimatroidal σ) :
    IsAntimatroidal (fun A : Set E ↦ (Subtype.val '' σ (Subtype.val ⁻¹' A)) ∪ L) := by
  rw [isAntimatroidal_iff]; intro X y z hy hz hne hzins hyins
  have hyL : y ∉ L := fun h ↦ hy (Or.inr h)
  have hzL : z ∉ L := fun h ↦ hz (Or.inr h)
  let y' : ↥(Lᶜ) := ⟨y, hyL⟩
  let z' : ↥(Lᶜ) := ⟨z, hzL⟩
  have hy' : y' ∉ σ (Subtype.val ⁻¹' X) := fun h ↦ hy (Or.inl ⟨y', h, rfl⟩)
  have hz' : z' ∉ σ (Subtype.val ⁻¹' X) := fun h ↦ hz (Or.inl ⟨z', h, rfl⟩)
  have hne' : y' ≠ z' := fun h ↦ hne (congrArg Subtype.val h)
  have hpreY : (Subtype.val ⁻¹' insert y X : Set ↥(Lᶜ)) = insert y' (Subtype.val ⁻¹' X) := by
    ext u; simp [y', Subtype.ext_iff]
  have hpreZ : (Subtype.val ⁻¹' insert z X : Set ↥(Lᶜ)) = insert z' (Subtype.val ⁻¹' X) := by
    ext u; simp [z', Subtype.ext_iff]
  rcases hzins with ⟨u, hu, huEq⟩ | h
  · have hzins' : z' ∈ σ (insert y' (Subtype.val ⁻¹' X)) := by
      rw [← hpreY]; exact (Subtype.ext huEq : u = z') ▸ hu
    rcases hyins with ⟨v, hv, hvEq⟩ | h
    · have hyins' : y' ∈ σ (insert z' (Subtype.val ⁻¹' X)) := by
        rw [← hpreZ]; exact (Subtype.ext hvEq : v = y') ▸ hv
      exact ha.notMem_insert hy' hz' hne' hzins' hyins'
    · exact hyL h
  · exact hzL h

private lemma ghostExtend_ghostRestrict (L : Set E) {τ : Set E → Set E}
    (hτ : IsQuasiClosureOp τ) (h0 : τ ∅ = L) (A : Set E) :
    (Subtype.val '' ((Subtype.val : ↥(Lᶜ) → E) ⁻¹'
        (τ ((Subtype.val : ↥(Lᶜ) → E) '' ((Subtype.val : ↥(Lᶜ) → E) ⁻¹' A)) \ L))) ∪ L =
      τ A := by
  rw [preimage_sdiff_eq_preimage]
  have himgA : (Subtype.val : ↥(Lᶜ) → E) '' ((Subtype.val : ↥(Lᶜ) → E) ⁻¹' A) = A ∩ Lᶜ := by
    ext x; simp [and_comm]
  have hsubA : A ⊆ τ (A ∩ Lᶜ) := fun x hx ↦ by
    by_cases hxL : x ∈ L
    · exact (h0 ▸ hτ.mono (empty_subset (A ∩ Lᶜ))) hxL
    · exact hτ.subset (A ∩ Lᶜ) ⟨hx, hxL⟩
  have hτEq : τ ((Subtype.val : ↥(Lᶜ) → E) '' ((Subtype.val : ↥(Lᶜ) → E) ⁻¹' A)) = τ A := by
    rw [himgA]
    exact subset_antisymm (hτ.mono inter_subset_left)
      (by simpa only [hτ.idem] using hτ.mono hsubA)
  rw [hτEq]; ext x
  simp only [mem_union, mem_image, mem_preimage, Subtype.exists, exists_and_right,
    exists_eq_right, mem_compl_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hxτ⟩ ↦ hxτ) fun hxL ↦ (h0 ▸ hτ.mono (empty_subset A)) hxL,
    fun hx ↦ ?_⟩
  by_cases hxL : x ∈ L
  · exact Or.inr hxL
  · exact Or.inl ⟨hxL, hx⟩

private lemma ghostRestrict_ghostExtend (L : Set E) (σ : Set ↥(Lᶜ) → Set ↥(Lᶜ))
    (F : Set ↥(Lᶜ)) :
    (Subtype.val : ↥(Lᶜ) → E) ⁻¹'
        (((Subtype.val '' σ ((Subtype.val : ↥(Lᶜ) → E) ⁻¹' ((Subtype.val : ↥(Lᶜ) → E) '' F))) ∪
          L) \ L) = σ F := by
  rw [preimage_sdiff_eq_preimage]
  have hpre : (Subtype.val : ↥(Lᶜ) → E) ⁻¹' ((Subtype.val : ↥(Lᶜ) → E) '' F) = F := by
    ext z; simp
  rw [hpre]; ext y
  simp only [mem_preimage, mem_union, mem_image, Subtype.val_injective.eq_iff, exists_eq_right]
  exact or_iff_left y.property

/-- Ghost-element equivalence between quasi-closure operators `τ` on `Set E` with `τ ∅ = L` and
grounded closure operators `σ` on `Set ↥(Lᶜ)`. -/
def quasiClosureEquivClosureCompl (L : Set E) :
    {τ : Set E → Set E // IsQuasiClosureOp τ ∧ τ ∅ = L} ≃
      {σ : Set ↥(Lᶜ) → Set ↥(Lᶜ) // IsClosureOp σ} where
  toFun τ := ⟨fun F ↦ Subtype.val ⁻¹' (τ.val (Subtype.val '' F) \ L),
    ghostRestrict_isClosureOp L τ.property.1 τ.property.2⟩
  invFun σ := ⟨fun A ↦ (Subtype.val '' σ.val (Subtype.val ⁻¹' A)) ∪ L,
    ghostExtend_isQuasiClosureOp L σ.property⟩
  left_inv τ := Subtype.ext (funext (ghostExtend_ghostRestrict L τ.property.1 τ.property.2))
  right_inv σ := Subtype.ext (funext (ghostRestrict_ghostExtend L σ.val))

/-- Underlying forward map of `Set.quasiClosureEquivClosureCompl`. -/
theorem quasiClosureEquivClosureCompl_val_def (L : Set E)
    (τ : {τ : Set E → Set E // IsQuasiClosureOp τ ∧ τ ∅ = L}) :
    (quasiClosureEquivClosureCompl L τ).val =
      fun F ↦ Subtype.val ⁻¹' (τ.val (Subtype.val '' F) \ L) := Eq.symm rfl

@[simp, grind =]
theorem quasiClosureEquivClosureCompl_apply (L : Set E)
    (τ : {τ : Set E → Set E // IsQuasiClosureOp τ ∧ τ ∅ = L}) (F : Set ↥(Lᶜ)) :
    (quasiClosureEquivClosureCompl L τ).val F = Subtype.val ⁻¹' (τ.val (Subtype.val '' F) \ L) :=
  Eq.symm rfl

@[simp, grind =]
theorem quasiClosureEquivClosureCompl_symm_apply (L : Set E)
    (σ : {σ : Set ↥(Lᶜ) → Set ↥(Lᶜ) // IsClosureOp σ}) (A : Set E) :
    ((quasiClosureEquivClosureCompl L).symm σ).val A =
      (Subtype.val '' σ.val (Subtype.val ⁻¹' A)) ∪ L := Eq.symm rfl

/-- Ghost-element equivalence between antimatroidal quasi-closure operators `τ` on `Set E` with
`τ ∅ = L` and antimatroidal grounded closure operators `σ` on `Set ↥(Lᶜ)`. -/
def antimatroidalQuasiClosureEquivClosureCompl (L : Set E) :
    {τ : Set E → Set E // IsQuasiClosureOp τ ∧ IsAntimatroidal τ ∧ τ ∅ = L} ≃
      {σ : Set ↥(Lᶜ) → Set ↥(Lᶜ) // IsClosureOp σ ∧ IsAntimatroidal σ} where
  toFun τ := ⟨fun F ↦ Subtype.val ⁻¹' (τ.val (Subtype.val '' F) \ L),
    ghostRestrict_isClosureOp L τ.property.1 τ.property.2.2, ghostRestrict_isAntimatroidal L
        τ.property.2.1⟩
  invFun σ := ⟨fun A ↦ (Subtype.val '' σ.val (Subtype.val ⁻¹' A)) ∪ L,
    (ghostExtend_isQuasiClosureOp L σ.property.1).1, ghostExtend_isAntimatroidal L σ.property.2,
    (ghostExtend_isQuasiClosureOp L σ.property.1).2⟩
  left_inv τ := Subtype.ext (funext (ghostExtend_ghostRestrict L τ.property.1 τ.property.2.2))
  right_inv σ := Subtype.ext (funext (ghostRestrict_ghostExtend L σ.val))

/-- Underlying forward map of `Set.antimatroidalQuasiClosureEquivClosureCompl`. -/
theorem antimatroidalQuasiClosureEquivClosureCompl_val_def (L : Set E)
    (τ : {τ : Set E → Set E // IsQuasiClosureOp τ ∧ IsAntimatroidal τ ∧ τ ∅ = L}) :
    (antimatroidalQuasiClosureEquivClosureCompl L τ).val =
      fun F ↦ Subtype.val ⁻¹' (τ.val (Subtype.val '' F) \ L) := Eq.symm rfl

@[simp, grind =]
theorem antimatroidalQuasiClosureEquivClosureCompl_apply (L : Set E)
    (τ : {τ : Set E → Set E // IsQuasiClosureOp τ ∧ IsAntimatroidal τ ∧ τ ∅ = L})
    (F : Set ↥(Lᶜ)) :
    (antimatroidalQuasiClosureEquivClosureCompl L τ).val F =
      Subtype.val ⁻¹' (τ.val (Subtype.val '' F) \ L) := Eq.symm rfl

@[simp, grind =]
theorem antimatroidalQuasiClosureEquivClosureCompl_symm_apply (L : Set E)
    (σ : {σ : Set ↥(Lᶜ) → Set ↥(Lᶜ) // IsClosureOp σ ∧ IsAntimatroidal σ}) (A : Set E) :
    ((antimatroidalQuasiClosureEquivClosureCompl L).symm σ).val A =
      (Subtype.val '' σ.val (Subtype.val ⁻¹' A)) ∪ L := Eq.symm rfl

end GhostReduction

section EdelmanJamisonBridge

variable {E : Type*} {τ : Set E → Set E}

/-- The family of `τ`-closed subsets `{A : Set E | τ A = A}` of `τ : Set E → Set E`. -/
def closedSets (τ : Set E → Set E) : Set (Set E) := {A | τ A = A}

/-- Definitional equality for `Set.closedSets`. -/
theorem closedSets_def (τ : Set E → Set E) : closedSets τ = {A | τ A = A} := Eq.symm rfl

@[simp, grind =]
theorem mem_closedSets_iff {A : Set E} : A ∈ closedSets τ ↔ τ A = A := by rw [closedSets_def]; rfl

/-- Arbitrary intersections of `τ`-closed sets are `τ`-closed for every quasi-closure operator. -/
theorem IsQuasiClosureOp.sInter_closedSets_mem (hτ : IsQuasiClosureOp τ) {D : Set (Set E)}
    (hD : D ⊆ closedSets τ) : ⋂₀ D ∈ closedSets τ := by
  rw [mem_closedSets_iff]
  exact subset_antisymm
    (subset_sInter fun S hS ↦ hτ.min_of_fixed (sInter_subset_of_mem hS)
      (mem_closedSets_iff.mp (hD hS)))
    (hτ.subset _)

/-- For any quasi-closure operator `τ`, the abstract convex hull induced by `Set.closedSets τ`
coincides pointwise with `τ`. -/
theorem IsQuasiClosureOp.convexityHull_closedSets_eq (hτ : IsQuasiClosureOp τ) (A : Set E) :
    convexityHull (closedSets τ) A = τ A := by
  refine subset_antisymm (convexityHull_min (hτ.subset A) (mem_closedSets_iff.mpr (hτ.idem A)))
    fun x hx ↦ ?_
  rw [mem_convexityHull_iff]
  exact fun T hT hAT ↦ hτ.min_of_fixed hAT (mem_closedSets_iff.mp hT) hx

/-- Unconditional equivalence between `Set.IsAntimatroidal τ` and `Set.HasAntiExchange` for
`Set.closedSets τ`. -/
theorem IsQuasiClosureOp.isAntimatroidal_iff_hasAntiExchange_closedSets
    (hτ : IsQuasiClosureOp τ) : IsAntimatroidal τ ↔ HasAntiExchange (closedSets τ) := by
  rw [isAntimatroidal_iff, hasAntiExchange_iff]
  refine ⟨fun ha S hS x y hxS hyS hxy hx ↦ ?_, fun hAE X y z hyX hzX hne hz ↦ ?_⟩
  · rw [mem_closedSets_iff] at hS
    rw [hτ.convexityHull_closedSets_eq] at hx ⊢
    exact ha S y x (hS.symm ▸ hyS) (hS.symm ▸ hxS) hxy.symm hx
  · have hS : τ X ∈ closedSets τ := mem_closedSets_iff.mpr (hτ.idem X)
    rw [← hτ.insert_closure_eq X y, ← hτ.convexityHull_closedSets_eq] at hz
    rw [← hτ.insert_closure_eq X z, ← hτ.convexityHull_closedSets_eq]
    exact hAE hS hzX hyX hne.symm hz

/-- On a finite ground type `E`, `Set.closedSets τ` of a grounded closure operator `τ` forms an
abstract convexity family (`Set.IsConvexityFamily`). -/
theorem IsClosureOp.isConvexityFamily_closedSets [Finite E] (hτ : IsClosureOp τ) :
    IsConvexityFamily (closedSets τ) := by
  refine isConvexityFamily_of_finite (mem_closedSets_iff.mpr hτ.empty)
    (mem_closedSets_iff.mpr hτ.isQuasiClosureOp.univ_eq) fun S T hS hT ↦ ?_
  rw [← sInter_pair]
  exact hτ.isQuasiClosureOp.sInter_closedSets_mem (pair_subset hS hT)

/-- On a finite ground type `E`, `Set.closedSets τ` of a grounded closure operator `τ` satisfies
`Set.HasAntiExchange` if and only if it forms a convex geometry (`Set.IsConvexGeometryFamily`). -/
theorem IsClosureOp.hasAntiExchange_closedSets_iff_isConvexGeometryFamily [Finite E]
    (hτ : IsClosureOp τ) :
    HasAntiExchange (closedSets τ) ↔ IsConvexGeometryFamily (closedSets τ) :=
  (isConvexGeometryFamily_iff_hasAntiExchange hτ.isConvexityFamily_closedSets).symm

/-- **Edelman–Jamison Bridge**: on a finite ground type `E`, a grounded closure operator `τ` is
antimatroidal if and only if `Set.closedSets τ` is a Minkowski–Krein–Milman convex geometry. -/
theorem IsClosureOp.isAntimatroidal_iff_isConvexGeometryFamily_closedSets [Finite E]
    (hτ : IsClosureOp τ) : IsAntimatroidal τ ↔ IsConvexGeometryFamily (closedSets τ) :=
  hτ.isQuasiClosureOp.isAntimatroidal_iff_hasAntiExchange_closedSets.trans
    hτ.hasAntiExchange_closedSets_iff_isConvexGeometryFamily

end EdelmanJamisonBridge

/-! ### Poset and Vector-Space Antimatroids -/

section PosetClosures

/-- The poset *downset closure* of `F : Set E`: all elements `e : E` lying below some `f ∈ F`. -/
def downsetClosure {E : Type*} [Preorder E] (F : Set E) : Set E := {e | ∃ f ∈ F, e ≤ f}

/-- Definitional equality for `Set.downsetClosure`. -/
theorem downsetClosure_def {E : Type*} [Preorder E] (F : Set E) :
    downsetClosure F = {e | ∃ f ∈ F, e ≤ f} := Eq.symm rfl

@[simp, grind =]
theorem mem_downsetClosure_iff {E : Type*} [Preorder E] {F : Set E} {e : E} :
    e ∈ downsetClosure F ↔ ∃ f ∈ F, e ≤ f := by rw [downsetClosure_def]; rfl

/-- `Set.downsetClosure` is a grounded closure operator on every preorder `E`. -/
theorem isClosureOp_downsetClosure {E : Type*} [Preorder E] :
    IsClosureOp (downsetClosure : Set E → Set E) := by
  simp only [isClosureOp_iff, isQuasiClosureOp_iff]
  refine ⟨⟨fun F e he ↦ mem_downsetClosure_iff.mpr ⟨e, he, le_rfl⟩,
    fun F G hFG e he ↦ ?_, fun F ↦ ?_⟩, by ext; simp⟩
  · rcases mem_downsetClosure_iff.mp he with ⟨f, hf, hef⟩
    exact mem_downsetClosure_iff.mpr ⟨f, hFG hf, hef⟩
  · ext e; simp only [mem_downsetClosure_iff]
    exact ⟨fun ⟨f, ⟨g, hg, hfg⟩, hef⟩ ↦ ⟨g, hg, hef.trans hfg⟩,
      fun ⟨f, hf, hef⟩ ↦ ⟨f, ⟨f, hf, le_rfl⟩, hef⟩⟩

/-- `Set.downsetClosure` is antimatroidal on every partial order `E`. -/
theorem isAntimatroidal_downsetClosure {E : Type*} [PartialOrder E] :
    IsAntimatroidal (downsetClosure : Set E → Set E) := by
  rw [isAntimatroidal_iff]; intro X y z hy hz hne hzins hyins
  rcases mem_downsetClosure_iff.mp hzins with ⟨f₁, rfl | hf₁X, hzf₁⟩
  · rcases mem_downsetClosure_iff.mp hyins with ⟨f₂, rfl | hf₂X, hyf₂⟩
    · exact hne (le_antisymm hyf₂ hzf₁)
    · exact hy (mem_downsetClosure_iff.mpr ⟨f₂, hf₂X, hyf₂⟩)
  · exact hz (mem_downsetClosure_iff.mpr ⟨f₁, hf₁X, hzf₁⟩)

/-- The poset *order-interval closure* of `F : Set E`: all `e : E` with `g ≤ e ≤ f` for some
`g, f ∈ F`. -/
def orderIntervalClosure {E : Type*} [Preorder E] (F : Set E) : Set E :=
  {e | ∃ g ∈ F, ∃ f ∈ F, g ≤ e ∧ e ≤ f}

/-- Definitional equality for `Set.orderIntervalClosure`. -/
theorem orderIntervalClosure_def {E : Type*} [Preorder E] (F : Set E) :
    orderIntervalClosure F = {e | ∃ g ∈ F, ∃ f ∈ F, g ≤ e ∧ e ≤ f} := Eq.symm rfl

@[simp, grind =]
theorem mem_orderIntervalClosure_iff {E : Type*} [Preorder E] {F : Set E} {e : E} :
    e ∈ orderIntervalClosure F ↔ ∃ g ∈ F, ∃ f ∈ F, g ≤ e ∧ e ≤ f := by
  rw [orderIntervalClosure_def]; rfl

/-- `Set.orderIntervalClosure` is a grounded closure operator on every preorder `E`. -/
theorem isClosureOp_orderIntervalClosure {E : Type*} [Preorder E] :
    IsClosureOp (orderIntervalClosure : Set E → Set E) := by
  simp only [isClosureOp_iff, isQuasiClosureOp_iff]
  refine ⟨⟨fun F e he ↦ mem_orderIntervalClosure_iff.mpr ⟨e, he, e, he, le_rfl, le_rfl⟩,
    fun F G hFG e he ↦ ?_, fun F ↦ ?_⟩, by ext; simp⟩
  · rcases mem_orderIntervalClosure_iff.mp he with ⟨g, hg, f, hf, hge, hef⟩
    exact mem_orderIntervalClosure_iff.mpr ⟨g, hFG hg, f, hFG hf, hge, hef⟩
  · ext e; simp only [mem_orderIntervalClosure_iff]
    refine ⟨?_, fun ⟨g, hg, f, hf, hge, hef⟩ ↦
      ⟨g, ⟨g, hg, g, hg, le_rfl, le_rfl⟩, f, ⟨f, hf, f, hf, le_rfl, le_rfl⟩, hge, hef⟩⟩
    rintro ⟨g₁, ⟨g₂, hg₂, _, _, hg₂₁, _⟩, f₁, ⟨_, _, f₂, hf₂, _, hf₁₂⟩, hg₁e, hef₁⟩
    exact ⟨g₂, hg₂, f₂, hf₂, hg₂₁.trans hg₁e, hef₁.trans hf₁₂⟩

/-- `Set.orderIntervalClosure` is antimatroidal on every partial order `E`. -/
theorem isAntimatroidal_orderIntervalClosure {E : Type*} [PartialOrder E] :
    IsAntimatroidal (orderIntervalClosure : Set E → Set E) := by
  rw [isAntimatroidal_iff]; intro X y z hy hz hne hzins hyins
  simp only [mem_orderIntervalClosure_iff] at hy hz hzins hyins
  rcases hzins with ⟨g₁, hg₁, f₁, hf₁, hg₁z, hzf₁⟩
  rcases hyins with ⟨g₂, hg₂, f₂, hf₂, hg₂y, hyf₂⟩
  by_cases hfy : f₁ = y
  · subst hfy
    rcases hg₁ with rfl | hg₁X
    · exact hne (le_antisymm hzf₁ hg₁z).symm
    · by_cases hfz : f₂ = z
      · subst hfz; rcases hg₂ with rfl | hg₂X
        · exact hne (le_antisymm hyf₂ hg₂y)
        · exact hne (le_antisymm hyf₂ hzf₁)
      · rcases hg₂ with rfl | hg₂X
        · exact hz ⟨g₁, hg₁X, f₂, hf₂.resolve_left hfz, hg₁z, hzf₁.trans hyf₂⟩
        · exact hy ⟨g₂, hg₂X, f₂, hf₂.resolve_left hfz, hg₂y, hyf₂⟩
  · rcases hg₁ with rfl | hg₁X
    · by_cases hfz : f₂ = z
      · subst hfz; rcases hg₂ with rfl | hg₂X
        · exact hne (le_antisymm hyf₂ hg₂y)
        · exact hy ⟨g₂, hg₂X, f₁, hf₁.resolve_left hfy, hg₂y, hyf₂.trans hzf₁⟩
      · rcases hg₂ with rfl | hg₂X
        · exact hne (le_antisymm hg₁z hg₂y)
        · exact hy ⟨g₂, hg₂X, f₂, hf₂.resolve_left hfz, hg₂y, hyf₂⟩
    · exact hz ⟨g₁, hg₁X, f₁, hf₁.resolve_left hfy, hg₁z, hzf₁⟩

end PosetClosures

section VectorConvexHull

/-- `convexHull ℝ` is a grounded closure operator on every real module `V`. -/
theorem isClosureOp_convexHull (V : Type*) [AddCommMonoid V] [Module ℝ V] :
    IsClosureOp (convexHull ℝ : Set V → Set V) :=
  isClosureOp_iff.mpr ⟨isQuasiClosureOp_iff.mpr ⟨fun A ↦ subset_convexHull ℝ A,
    fun _ _ h ↦ convexHull_mono h, fun A ↦ (convexHull ℝ).idempotent A⟩, convexHull_empty⟩

private lemma exists_strict_segment_of_mem_convexHull_insert {V : Type*} [AddCommGroup V]
    [Module ℝ V] {X : Set V} {y z : V} (hne : y ≠ z) (hz : z ∉ convexHull ℝ X)
    (hzins : z ∈ convexHull ℝ (insert y X)) :
    ∃ x ∈ convexHull ℝ X, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ a • y + b • x = z := by
  have hXne : X.Nonempty := by
    by_contra! hemp
    rw [hemp, insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hzins
    exact hne hzins.symm
  rw [convexHull_insert hXne, convexJoin_singleton_left, mem_iUnion₂] at hzins
  rcases hzins with ⟨x, hx, a, b, ha, hb, hab, hcomb⟩
  refine ⟨x, hx, a, b, lt_of_le_of_ne ha fun h0 ↦ ?_, lt_of_le_of_ne hb fun h0 ↦ ?_, hab, hcomb⟩
  · subst h0; rw [zero_add] at hab; rw [hab, zero_smul, one_smul, zero_add] at hcomb
    exact hz (hcomb ▸ hx)
  · subst h0; rw [add_zero] at hab; rw [hab, one_smul, zero_smul, add_zero] at hcomb
    exact hne hcomb

/-- `convexHull ℝ` satisfies `Set.IsAntimatroidal` in every real vector space `V`. -/
theorem isAntimatroidal_convexHull (V : Type*) [AddCommGroup V] [Module ℝ V] :
    IsAntimatroidal (convexHull ℝ : Set V → Set V) := by
  rw [isAntimatroidal_iff]; intro X y z hy hz hne hzins hyins
  obtain ⟨x₁, hx₁, a₁, b₁, ha₁, hb₁, hab₁, hcomb₁⟩ :=
    exists_strict_segment_of_mem_convexHull_insert hne hz hzins
  obtain ⟨x₂, hx₂, a₂, b₂, ha₂, hb₂, hab₂, hcomb₂⟩ :=
    exists_strict_segment_of_mem_convexHull_insert hne.symm hy hyins
  have hd_pos : 0 < 1 - a₂ * a₁ := by nlinarith
  have hd_eq : a₂ * b₁ + b₂ = 1 - a₂ * a₁ := by
    rw [eq_sub_of_add_eq' hab₁, eq_sub_of_add_eq' hab₂]; ring
  have hlin : (1 - a₂ * a₁) • y = (a₂ * b₁) • x₁ + b₂ • x₂ := by
    rw [sub_smul, one_smul]
    refine sub_eq_of_eq_add' ?_
    calc
      y = a₂ • z + b₂ • x₂ := hcomb₂.symm
      _ = a₂ • (a₁ • y + b₁ • x₁) + b₂ • x₂ := by rw [← hcomb₁]
      _ = (a₂ * a₁) • y + ((a₂ * b₁) • x₁ + b₂ • x₂) := by
        rw [smul_add, smul_smul, smul_smul, add_assoc]
  have hy_seg : y ∈ segment ℝ x₁ x₂ := by
    refine ⟨(a₂ * b₁) / (1 - a₂ * a₁), b₂ / (1 - a₂ * a₁),
      div_nonneg (mul_nonneg ha₂.le hb₁.le) hd_pos.le, div_nonneg hb₂.le hd_pos.le, ?_, ?_⟩
    · rw [← add_div, hd_eq, div_self hd_pos.ne']
    · calc
        ((a₂ * b₁) / (1 - a₂ * a₁)) • x₁ + (b₂ / (1 - a₂ * a₁)) • x₂
            = (1 - a₂ * a₁)⁻¹ • ((a₂ * b₁) • x₁ + b₂ • x₂) := by
          simp only [div_eq_inv_mul, mul_smul, smul_add]
        _ = (1 - a₂ * a₁)⁻¹ • ((1 - a₂ * a₁) • y) := by rw [hlin]
        _ = y := inv_smul_smul₀ hd_pos.ne' y
  exact hy ((convex_convexHull ℝ X).segment_subset hx₁ hx₂ hy_seg)

/-- Restricting `convexHull ℝ` to any subset `E : Set V` yields a grounded closure operator on
`Set ↥E`. -/
theorem isClosureOp_convexHull_subtype {V : Type*} [AddCommMonoid V] [Module ℝ V] (E : Set V) :
    IsClosureOp (fun F : Set ↥E ↦ Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' F)) :=
  (isClosureOp_convexHull V).subtypeRestrict E

/-- Restricting `convexHull ℝ` to any subset `E : Set V` yields an antimatroidal closure operator
on `Set ↥E`. -/
theorem isAntimatroidal_convexHull_subtype {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Set V) :
    IsAntimatroidal (fun F : Set ↥E ↦ Subtype.val ⁻¹' convexHull ℝ (Subtype.val '' F)) :=
  (isAntimatroidal_convexHull V).subtypeRestrict E

end VectorConvexHull

end Set

/-! ### Affine Convex Combinations and Affine Antimatroids -/

namespace AffineSpace

section AffineConvex

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]

/-- A point `x : A` in a real affine space is a *convex combination* of `S : Finset A` if
`x = S.affineCombination ℝ id w` for nonnegative weights `w : A → ℝ` on `S` summing to `1`. -/
def IsConvexCombination (S : Finset A) (x : A) : Prop :=
  ∃ w : A → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧ ∑ s ∈ S, w s = 1 ∧ S.affineCombination ℝ id w = x

/-- Definitional equality for `AffineSpace.IsConvexCombination`. -/
theorem isConvexCombination_def (S : Finset A) (x : A) :
    IsConvexCombination S x =
      (∃ w : A → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧ ∑ s ∈ S, w s = 1 ∧ S.affineCombination ℝ id w = x) :=
  Eq.symm rfl

@[simp, grind =]
theorem isConvexCombination_iff {S : Finset A} {x : A} :
    IsConvexCombination S x ↔
      ∃ w : A → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧ ∑ s ∈ S, w s = 1 ∧ S.affineCombination ℝ id w = x := by
  rw [isConvexCombination_def]

/-- A point `x : A` is a *nontrivial convex combination* of `S : Finset A` if it is a convex
combination of `S` with every weight strictly less than `1` on `S`. -/
def IsNontrivialConvexCombination (S : Finset A) (x : A) : Prop :=
  ∃ w : A → ℝ,
    (∀ s ∈ S, 0 ≤ w s ∧ w s < 1) ∧ ∑ s ∈ S, w s = 1 ∧ S.affineCombination ℝ id w = x

/-- Definitional equality for `AffineSpace.IsNontrivialConvexCombination`. -/
theorem isNontrivialConvexCombination_def (S : Finset A) (x : A) :
    IsNontrivialConvexCombination S x = (∃ w : A → ℝ,
      (∀ s ∈ S, 0 ≤ w s ∧ w s < 1) ∧ ∑ s ∈ S, w s = 1 ∧ S.affineCombination ℝ id w = x) :=
  Eq.symm rfl

@[simp, grind =]
theorem isNontrivialConvexCombination_iff {S : Finset A} {x : A} :
    IsNontrivialConvexCombination S x ↔ ∃ w : A → ℝ,
      (∀ s ∈ S, 0 ≤ w s ∧ w s < 1) ∧ ∑ s ∈ S, w s = 1 ∧ S.affineCombination ℝ id w = x := by
  rw [isNontrivialConvexCombination_def]

/-- The *affine convex hull* of `F : Set A`, consisting of all convex combinations of finite
subsets `S` contained in `F`. -/
def convexHullSet (F : Set A) : Set A :=
  {x : A | ∃ S : Finset A, (S : Set A) ⊆ F ∧ IsConvexCombination S x}

/-- Definitional equality for `AffineSpace.convexHullSet`. -/
theorem convexHullSet_def (F : Set A) :
    convexHullSet F = {x : A | ∃ S : Finset A, (S : Set A) ⊆ F ∧ IsConvexCombination S x} :=
  Eq.symm rfl

@[simp, grind =]
theorem mem_convexHullSet_iff {F : Set A} {x : A} :
    x ∈ convexHullSet F ↔ ∃ S : Finset A, (S : Set A) ⊆ F ∧ IsConvexCombination S x := by
  rw [convexHullSet_def]; rfl

private lemma sum_smul_vsub_eq_affineCombination_vsub {S : Finset A} {w : A → ℝ} (p₀ : A)
    (hw1 : ∑ s ∈ S, w s = 1) : ∑ s ∈ S, w s • (s -ᵥ p₀) = S.affineCombination ℝ id w -ᵥ p₀ :=
  S.sum_smul_vsub_const_eq_affineCombination_vsub w id p₀ hw1

/-- Enlarging `S ⊆ T` preserves `AffineSpace.IsConvexCombination` by extending weights by `0`. -/
theorem IsConvexCombination.mono {S T : Finset A} (hST : S ⊆ T) {x : A}
    (hx : IsConvexCombination S x) : IsConvexCombination T x := by
  classical
  rcases isConvexCombination_iff.mp hx with ⟨w, hw0, hw1, hcomb⟩
  have hsum : ∑ s ∈ T, (if s ∈ S then w s else 0) = 1 := by
    rw [← Finset.sum_subset hST (fun s _ hsS ↦ ite_eq_right_iff.mpr fun h ↦ (hsS h).elim)]
    exact (Finset.sum_congr rfl fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs).elim).trans hw1
  refine isConvexCombination_iff.mpr ⟨fun a ↦ if a ∈ S then w a else 0, fun s _ ↦ ?_, hsum, ?_⟩
  · dsimp only
    split_ifs with hsS
    · exact hw0 s hsS
    · exact le_rfl
  · apply vsub_left_cancel (p := x)
    rw [← sum_smul_vsub_eq_affineCombination_vsub x hsum, vsub_self]
    rw [← Finset.sum_subset hST (fun s _ hsS ↦ by simp [hsS])]
    have hcongr : ∑ s ∈ S, (if s ∈ S then w s else 0) • (s -ᵥ x) = ∑ s ∈ S, w s • (s -ᵥ x) :=
      Finset.sum_congr rfl fun s hs ↦ by simp [hs]
    rw [hcongr, sum_smul_vsub_eq_affineCombination_vsub x hw1, hcomb, vsub_self]

/-- **Basepoint translation bridge**: `x` is an affine convex combination of `S : Finset A` if
and only if `x -ᵥ p₀ ∈ convexHull ℝ ((· -ᵥ p₀) '' (S : Set A))` for any basepoint `p₀ : A`. -/
theorem isConvexCombination_iff_vsub_mem_convexHull {S : Finset A} {x : A} (p₀ : A) :
    IsConvexCombination S x ↔ x -ᵥ p₀ ∈ convexHull ℝ ((· -ᵥ p₀) '' (S : Set A)) := by
  classical
  rw [isConvexCombination_iff]
  constructor
  · rintro ⟨w, hw0, hw1, hcomb⟩
    have hvsub : ∑ s ∈ S, w s • (s -ᵥ p₀) = x -ᵥ p₀ := by
      rw [sum_smul_vsub_eq_affineCombination_vsub p₀ hw1, hcomb]
    have hcm : S.centerMass w (fun s ↦ s -ᵥ p₀) = x -ᵥ p₀ := by
      simp [Finset.centerMass, hw1, hvsub]
    rw [← hcm]
    exact (convex_convexHull ℝ _).centerMass_mem hw0 (hw1 ▸ zero_lt_one) fun s hs ↦
      subset_convexHull ℝ _ ⟨s, hs, rfl⟩
  · intro hx
    rw [convexHull_eq] at hx
    rcases hx with ⟨ι, t, u, z, hu0, hu1, hzS, hcm⟩
    have hcm' : ∑ i ∈ t, u i • z i = x -ᵥ p₀ := by simpa [Finset.centerMass, hu1] using hcm
    let q : ι → A := fun i ↦ z i +ᵥ p₀
    have hqS : ∀ i ∈ t, q i ∈ S := fun i hi ↦ by
      rcases hzS i hi with ⟨s, hs, hsz⟩; dsimp only at hsz; simpa [q, ← hsz] using hs
    have hqz : ∀ i, q i -ᵥ p₀ = z i := fun i ↦ vadd_vsub (z i) p₀
    let w : A → ℝ := fun s ↦ ∑ i ∈ t with q i = s, u i
    have hw0 : ∀ s ∈ S, 0 ≤ w s := fun s _ ↦ Finset.sum_nonneg fun i hi ↦
      hu0 i (Finset.mem_filter.mp hi).1
    have hw1 : ∑ s ∈ S, w s = 1 := by
      simpa only [w, hu1] using Finset.sum_fiberwise_of_maps_to hqS u
    refine ⟨w, hw0, hw1, vsub_left_cancel (p := p₀) ?_⟩
    rw [← sum_smul_vsub_eq_affineCombination_vsub p₀ hw1]
    calc
      ∑ s ∈ S, w s • (s -ᵥ p₀)
          = ∑ s ∈ S, ∑ i ∈ t with q i = s, u i • (s -ᵥ p₀) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul
      _ = ∑ s ∈ S, ∑ i ∈ t with q i = s, u i • z i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hi ↦ by
              rw [(Finset.mem_filter.mp hi).2.symm, hqz]
      _ = ∑ i ∈ t, u i • z i := Finset.sum_fiberwise_of_maps_to hqS (fun i ↦ u i • z i)
      _ = x -ᵥ p₀ := hcm'

/-- Set-level basepoint translation bridge for `AffineSpace.convexHullSet`. -/
theorem mem_convexHullSet_iff_vsub_mem_convexHull {F : Set A} {x : A} (p₀ : A) :
    x ∈ convexHullSet F ↔ x -ᵥ p₀ ∈ convexHull ℝ ((· -ᵥ p₀) '' F) := by
  classical
  rw [mem_convexHullSet_iff]
  refine ⟨fun ⟨S, hSF, hcomb⟩ ↦ convexHull_mono (Set.image_mono hSF)
    ((isConvexCombination_iff_vsub_mem_convexHull p₀).mp hcomb), fun hx ↦ ?_⟩
  rw [convexHull_eq_union_convexHull_finite_subsets, Set.mem_iUnion₂] at hx
  rcases hx with ⟨T, hTF, hxT⟩
  let S : Finset A := T.image (· +ᵥ p₀)
  have hSF : (S : Set A) ⊆ F := fun a ha ↦ by
    rw [Finset.coe_image, Set.mem_image] at ha
    rcases ha with ⟨v, hvT, rfl⟩
    rcases hTF hvT with ⟨b, hbF, hbv⟩; dsimp only at hbv; simpa [← hbv] using hbF
  have hTS : (T : Set V) ⊆ (· -ᵥ p₀) '' (S : Set A) := fun v hvT ↦
    ⟨v +ᵥ p₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hvT), vadd_vsub v p₀⟩
  exact ⟨S, hSF, (isConvexCombination_iff_vsub_mem_convexHull p₀).mpr (convexHull_mono hTS hxT)⟩

/-- When `(S : Set A) = F`, membership in `AffineSpace.convexHullSet F` reduces to `S`. -/
theorem mem_convexHullSet_iff_of_coe_eq {F : Set A} {S : Finset A} (hS : (S : Set A) = F)
    {x : A} : x ∈ convexHullSet F ↔ IsConvexCombination S x := by
  rw [mem_convexHullSet_iff]
  exact ⟨fun ⟨_, hTF, hcomb⟩ ↦ hcomb.mono (Finset.coe_subset.mp (hTF.trans hS.symm.subset)),
    fun hcomb ↦ ⟨S, hS.subset, hcomb⟩⟩

private lemma convexHullSet_eq_conjugate (p₀ : A) (F : Set A) :
    convexHullSet F = (· -ᵥ p₀) ⁻¹' convexHull ℝ ((· -ᵥ p₀) '' F) :=
  Set.ext fun _ ↦ mem_convexHullSet_iff_vsub_mem_convexHull p₀

omit [Module ℝ V] in
private lemma image_vsub_preimage_vsub (p₀ : A) (B : Set V) :
    (· -ᵥ p₀) '' ((· -ᵥ p₀ : A → V) ⁻¹' B) = B := by
  ext v; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha, fun hv ↦ ⟨v +ᵥ p₀, by simpa using hv, vadd_vsub v p₀⟩⟩

/-- `AffineSpace.convexHullSet` is a grounded closure operator on every real affine space `A`. -/
theorem isClosureOp_convexHullSet : Set.IsClosureOp (convexHullSet : Set A → Set A) := by
  obtain ⟨p₀⟩ : Nonempty A := inferInstance
  rw [show (convexHullSet : Set A → Set A) =
      fun F ↦ (· -ᵥ p₀) ⁻¹' convexHull ℝ ((· -ᵥ p₀) '' F) from
    funext (convexHullSet_eq_conjugate p₀)]
  simp only [Set.isClosureOp_iff, Set.isQuasiClosureOp_iff]
  refine ⟨⟨fun F x hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩,
    fun F G hFG ↦ Set.preimage_mono (convexHull_mono (Set.image_mono hFG)), fun F ↦ ?_⟩,
    by simp⟩
  rw [image_vsub_preimage_vsub p₀, (convexHull ℝ).idempotent]

/-- `AffineSpace.convexHullSet` is antimatroidal on every real affine space `A`. -/
theorem isAntimatroidal_convexHullSet :
    Set.IsAntimatroidal (convexHullSet : Set A → Set A) := by
  obtain ⟨p₀⟩ : Nonempty A := inferInstance
  rw [show (convexHullSet : Set A → Set A) =
      fun F ↦ (· -ᵥ p₀) ⁻¹' convexHull ℝ ((· -ᵥ p₀) '' F) from
    funext (convexHullSet_eq_conjugate p₀), Set.isAntimatroidal_iff]
  intro X y z hy hz hne hzins
  simp only [Set.mem_preimage, Set.image_insert_eq] at hy hz hzins ⊢
  exact (Set.isAntimatroidal_convexHull V).notMem_insert hy hz
    (fun h ↦ hne (vsub_left_cancel h)) hzins

/-- For any point configuration `E : Set A` in a real affine space, the induced finite-subset
convex-combination operator on `Set ↥E` satisfies `Set.IsClosureOp`. -/
theorem isClosureOp_convexCombination_subtype (E : Set A) :
    Set.IsClosureOp (fun F : Set ↥E ↦
      {e : ↥E | ∃ S : Finset A, (S : Set A) ⊆ Subtype.val '' F ∧ IsConvexCombination S e.val}) := by
  have hEq : (fun F : Set ↥E ↦
        {e : ↥E | ∃ S : Finset A, (S : Set A) ⊆ Subtype.val '' F ∧ IsConvexCombination S e.val}) =
      (fun F : Set ↥E ↦ Subtype.val ⁻¹' convexHullSet (Subtype.val '' F)) := by
    funext F; ext e; simp
  rw [hEq]; exact (isClosureOp_convexHullSet (A := A)).subtypeRestrict E

/-- For any point configuration `E : Set A` in a real affine space, the induced finite-subset
convex-combination operator on `Set ↥E` satisfies `Set.IsAntimatroidal`. -/
theorem isAntimatroidal_convexCombination_subtype (E : Set A) :
    Set.IsAntimatroidal (fun F : Set ↥E ↦
      {e : ↥E | ∃ S : Finset A, (S : Set A) ⊆ Subtype.val '' F ∧ IsConvexCombination S e.val}) := by
  have hEq : (fun F : Set ↥E ↦
        {e : ↥E | ∃ S : Finset A, (S : Set A) ⊆ Subtype.val '' F ∧ IsConvexCombination S e.val}) =
      (fun F : Set ↥E ↦ Subtype.val ⁻¹' convexHullSet (Subtype.val '' F)) := by
    funext F; ext e; simp
  rw [hEq]; exact (isAntimatroidal_convexHullSet (A := A)).subtypeRestrict E

/-- On a finite point configuration `E : Set A` (`[Finite ↥E]`), the single-finset convex
combination operator on `Set ↥E` satisfies `Set.IsClosureOp`. -/
theorem isClosureOp_convexCombination_toFinset_subtype {E : Set A} [Finite ↥E] :
    Set.IsClosureOp (fun F : Set ↥E ↦
      {e : ↥E | IsConvexCombination (Subtype.val '' F).toFinite.toFinset e.val}) := by
  have hfun : (fun F : Set ↥E ↦
        {e : ↥E | IsConvexCombination (Subtype.val '' F).toFinite.toFinset e.val}) =
      (fun F : Set ↥E ↦ {e : ↥E | ∃ S : Finset A,
        (S : Set A) ⊆ Subtype.val '' F ∧ IsConvexCombination S e.val}) := by
    funext F; ext e
    have hcoe := Set.Finite.coe_toFinset (Subtype.val '' F).toFinite
    simpa only [Set.mem_ofPred_eq, mem_convexHullSet_iff] using
      (mem_convexHullSet_iff_of_coe_eq (x := e.val) hcoe).symm
  rw [hfun]; exact isClosureOp_convexCombination_subtype E

/-- On a finite point configuration `E : Set A` (`[Finite ↥E]`), the single-finset convex
combination operator on `Set ↥E` satisfies `Set.IsAntimatroidal`. -/
theorem isAntimatroidal_convexCombination_toFinset_subtype {E : Set A} [Finite ↥E] :
    Set.IsAntimatroidal (fun F : Set ↥E ↦
      {e : ↥E | IsConvexCombination (Subtype.val '' F).toFinite.toFinset e.val}) := by
  have hfun : (fun F : Set ↥E ↦
        {e : ↥E | IsConvexCombination (Subtype.val '' F).toFinite.toFinset e.val}) =
      (fun F : Set ↥E ↦ {e : ↥E | ∃ S : Finset A,
        (S : Set A) ⊆ Subtype.val '' F ∧ IsConvexCombination S e.val}) := by
    funext F; ext e
    have hcoe := Set.Finite.coe_toFinset (Subtype.val '' F).toFinite
    simpa only [Set.mem_ofPred_eq, mem_convexHullSet_iff] using
      (mem_convexHullSet_iff_of_coe_eq (x := e.val) hcoe).symm
  rw [hfun]; exact isAntimatroidal_convexCombination_subtype E

private lemma eq_of_weight_ge_one {S : Finset A} {w : A → ℝ} {e s₀ : A}
    (hs₀ : s₀ ∈ S) (hw0 : ∀ s ∈ S, 0 ≤ w s) (hw1 : ∑ s ∈ S, w s = 1)
    (hcomb : S.affineCombination ℝ id w = e) (hge : 1 ≤ w s₀) : e = s₀ := by
  classical
  have herase : ∑ s ∈ S.erase s₀, w s = 1 - w s₀ := by linarith [Finset.add_sum_erase S w hs₀]
  have hnonneg : 0 ≤ ∑ s ∈ S.erase s₀, w s :=
    Finset.sum_nonneg fun s hs ↦ hw0 s (Finset.mem_of_mem_erase hs)
  have hzero : ∀ s ∈ S.erase s₀, w s = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦
      hw0 s (Finset.mem_of_mem_erase hs)).mp (by linarith)
  apply vsub_left_cancel (p := s₀)
  rw [← hcomb, ← sum_smul_vsub_eq_affineCombination_vsub s₀ hw1, vsub_self]
  rw [← Finset.add_sum_erase S (fun s ↦ w s • (s -ᵥ s₀)) hs₀, vsub_self, smul_zero, zero_add]
  exact Finset.sum_eq_zero fun s hs ↦ by rw [hzero s hs, zero_smul]

/-- **Nontrivial convex combination characterization**: a point `e : A` is a nontrivial convex
combination of `S : Finset A` if and only if `e` is a convex combination of `S.erase e`. -/
theorem isNontrivialConvexCombination_iff_erase [DecidableEq A] {S : Finset A} {e : A} :
    IsNontrivialConvexCombination S e ↔ IsConvexCombination (S.erase e) e := by
  rw [isNontrivialConvexCombination_iff, isConvexCombination_iff]
  constructor
  · rintro ⟨w, hw, hw1, hcomb⟩
    by_cases heS : e ∈ S
    · have hd_pos : 0 < 1 - w e := sub_pos.mpr (hw e heS).2
      have herase_sum : ∑ s ∈ S.erase e, w s = 1 - w e := by
        linarith [Finset.add_sum_erase S w heS]
      let w' : A → ℝ := fun s ↦ w s / (1 - w e)
      have hw'1 : ∑ s ∈ S.erase e, w' s = 1 := by
        dsimp only [w']; rw [← Finset.sum_div, herase_sum, div_self hd_pos.ne']
      refine ⟨w', fun s hs ↦ div_nonneg (hw s (Finset.mem_of_mem_erase hs)).1 hd_pos.le,
        hw'1, vsub_left_cancel (p := e) ?_⟩
      have hvsub0 : ∑ s ∈ S.erase e, w s • (s -ᵥ e) = 0 := by
        have htot : ∑ s ∈ S, w s • (s -ᵥ e) = 0 := by
          rw [sum_smul_vsub_eq_affineCombination_vsub e hw1, hcomb, vsub_self]
        rwa [← Finset.add_sum_erase S (fun s ↦ w s • (s -ᵥ e)) heS, vsub_self, smul_zero,
          zero_add] at htot
      rw [← sum_smul_vsub_eq_affineCombination_vsub e hw'1, vsub_self]
      calc
        ∑ s ∈ S.erase e, (w s / (1 - w e)) • (s -ᵥ e)
            = (1 - w e)⁻¹ • ∑ s ∈ S.erase e, w s • (s -ᵥ e) := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_inv_mul, mul_smul]
        _ = 0 := by rw [hvsub0, smul_zero]
    · rw [Finset.erase_eq_of_notMem heS]
      exact ⟨w, fun s hs ↦ (hw s hs).1, hw1, hcomb⟩
  · rintro ⟨w', hw'0, hw'1, hcomb'⟩
    have hw'_lt : ∀ s ∈ S.erase e, w' s < 1 := fun s hs ↦ by
      by_contra! hge
      exact (Finset.ne_of_mem_erase hs) (eq_of_weight_ge_one hs hw'0 hw'1 hcomb' hge).symm
    have hsub : S.erase e ⊆ S := Finset.erase_subset e S
    have hw1 : ∑ s ∈ S, (if s = e then 0 else w' s) = 1 := by
      rw [← Finset.sum_subset hsub (fun s hsS hsE ↦
        ite_eq_left_iff.mpr fun hne ↦ (hsE (Finset.mem_erase.mpr ⟨hne, hsS⟩)).elim)]
      refine (Finset.sum_congr rfl fun s hs ↦ ?_).trans hw'1
      exact ite_eq_right_iff.mpr fun hEq ↦ (Finset.ne_of_mem_erase hs hEq).elim
    refine ⟨fun s ↦ if s = e then 0 else w' s, fun s hsS ↦ ?_, hw1,
      vsub_left_cancel (p := e) ?_⟩
    · dsimp only
      split_ifs with hse
      · exact ⟨le_rfl, zero_lt_one⟩
      · have hs : s ∈ S.erase e := Finset.mem_erase.mpr ⟨hse, hsS⟩
        exact ⟨hw'0 s hs, hw'_lt s hs⟩
    · rw [← sum_smul_vsub_eq_affineCombination_vsub e hw1, vsub_self]
      rw [← Finset.sum_subset hsub (fun s hsS hsE ↦ by
        have hEq : s = e := by
          by_contra hne; exact hsE (Finset.mem_erase.mpr ⟨hne, hsS⟩)
        simp [hEq])]
      have hcongr : ∑ s ∈ S.erase e, (if s = e then (0 : ℝ) else w' s) • (s -ᵥ e) =
          ∑ s ∈ S.erase e, w' s • (s -ᵥ e) := Finset.sum_congr rfl fun s hs ↦ by
        rw [ite_eq_right_iff.mpr fun hEq ↦ (Finset.ne_of_mem_erase hs hEq).elim]
      rw [hcongr, sum_smul_vsub_eq_affineCombination_vsub e hw'1, hcomb', vsub_self]

end AffineConvex

end AffineSpace

/-! ### Concrete Positive and Negative Benchmarks on `Fin 3` -/

namespace Set

section Fin3Benchmarks

/-- Positive benchmark: `Set.downsetClosure` on `Fin 3` is a grounded closure operator. -/
theorem isClosureOp_downsetClosure_fin3 :
    IsClosureOp (downsetClosure : Set (Fin 3) → Set (Fin 3)) := isClosureOp_downsetClosure

/-- Positive benchmark: `Set.downsetClosure` on `Fin 3` is antimatroidal. -/
theorem isAntimatroidal_downsetClosure_fin3 :
    IsAntimatroidal (downsetClosure : Set (Fin 3) → Set (Fin 3)) := isAntimatroidal_downsetClosure

/-- The closed-set family of `Set.downsetClosure` on `Fin 3` forms a Minkowski–Krein–Milman
convex geometry. -/
theorem isConvexGeometryFamily_closedSets_downsetClosure_fin3 :
    IsConvexGeometryFamily (closedSets (downsetClosure : Set (Fin 3) → Set (Fin 3))) :=
  isClosureOp_downsetClosure_fin3.isAntimatroidal_iff_isConvexGeometryFamily_closedSets.mp
    isAntimatroidal_downsetClosure_fin3

/-- The rank-`2` uniform matroid closure on `Fin 3`, sending any subset containing at least two
distinct elements to `Set.univ` and fixing empty and singleton subsets. -/
def pairClosureFin3 (A : Set (Fin 3)) : Set (Fin 3) :=
  {z | z ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, x ≠ y}

/-- Definitional equality for `Set.pairClosureFin3`. -/
theorem pairClosureFin3_def (A : Set (Fin 3)) :
    pairClosureFin3 A = {z | z ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, x ≠ y} := Eq.symm rfl

@[simp, grind =]
theorem mem_pairClosureFin3_iff {A : Set (Fin 3)} {z : Fin 3} :
    z ∈ pairClosureFin3 A ↔ z ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, x ≠ y := by rw [pairClosureFin3_def]; rfl

/-- `Set.pairClosureFin3` is a grounded closure operator on `Fin 3`. -/
theorem isClosureOp_pairClosureFin3 : IsClosureOp pairClosureFin3 := by
  simp only [isClosureOp_iff, isQuasiClosureOp_iff]
  refine ⟨⟨fun A z hz ↦ mem_pairClosureFin3_iff.mpr (Or.inl hz), fun A B hAB z hz ↦ ?_,
    fun A ↦ ?_⟩, by ext; simp⟩
  · rcases mem_pairClosureFin3_iff.mp hz with hzA | ⟨x, hx, y, hy, hxy⟩
    · exact mem_pairClosureFin3_iff.mpr (Or.inl (hAB hzA))
    · exact mem_pairClosureFin3_iff.mpr (Or.inr ⟨x, hAB hx, y, hAB hy, hxy⟩)
  · ext z; simp only [mem_pairClosureFin3_iff]
    refine ⟨fun h ↦ ?_, Or.inl⟩
    rcases h with h | ⟨x, hx, y, hy, hxy⟩
    · exact h
    · by_cases hpair : ∃ u ∈ A, ∃ v ∈ A, u ≠ v
      · exact Or.inr hpair
      · push Not at hpair
        have hxA : x ∈ A := hx.elim id fun ⟨u, hu, v, hv, huv⟩ ↦ (huv (hpair u hu v hv)).elim
        have hyA : y ∈ A := hy.elim id fun ⟨u, hu, v, hv, huv⟩ ↦ (huv (hpair u hu v hv)).elim
        exact (hxy (hpair x hxA y hyA)).elim

/-- Negative benchmark: `Set.pairClosureFin3` violates `Set.IsAntimatroidal` (witnessed on
`X = {0}` with `y = 1` and `z = 2`). -/
theorem not_isAntimatroidal_pairClosureFin3 : ¬ IsAntimatroidal pairClosureFin3 := by
  rw [isAntimatroidal_iff]; intro ha
  have hy : (1 : Fin 3) ∉ pairClosureFin3 {0} := by simp
  have hz : (2 : Fin 3) ∉ pairClosureFin3 {0} := by simp
  have hzins : (2 : Fin 3) ∈ pairClosureFin3 (insert 1 {0}) :=
    mem_pairClosureFin3_iff.mpr
      (Or.inr ⟨1, mem_insert 1 {0}, 0, mem_insert_of_mem 1 (mem_singleton 0), by decide⟩)
  have hyins : (1 : Fin 3) ∈ pairClosureFin3 (insert 2 {0}) :=
    mem_pairClosureFin3_iff.mpr
      (Or.inr ⟨2, mem_insert 2 {0}, 0, mem_insert_of_mem 2 (mem_singleton 0), by decide⟩)
  exact ha {0} 1 2 hy hz (by decide) hzins hyins

end Fin3Benchmarks

end Set
