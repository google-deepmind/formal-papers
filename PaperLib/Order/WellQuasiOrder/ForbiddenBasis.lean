module

public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.WellQuasiOrder

/-!
# Minimal Obstructions and Robertson–Seymour Forbidden Bases

This module develops the order-theoretic theory of minimal obstructions and forbidden bases for
subsets of preordered and partially ordered types, culminating in the Robertson–Seymour finite
obstruction basis characterization in well-quasi-ordered preorders and canonical uniqueness of
antichain forbidden bases in partial orders:

1. Minimal obstructions (`Order.IsMinimalObstruction`, `Order.minimalObstructions`) on types
   equipped with `<`, their preorder characterizations via `<` and `Minimal (· ∉ C)`, and
   invariance under order isomorphisms (`OrderIso.isMinimalObstruction_preimage_iff`,
   `OrderIso.preimage_minimalObstructions`, `OrderIso.isMinimalObstruction_image_iff`,
   `OrderIso.image_minimalObstructions`).
2. Forbidden bases (`Order.IsForbiddenBasis`) on types equipped with `≤`, equivalence in preorders
   with the complement `(upperClosure F : Set Q)ᶜ`
   (`Order.isForbiddenBasis_iff_eq_compl_upperClosure`), downward closure
   (`Order.IsForbiddenBasis.isLowerSet`), and invariance under order isomorphisms
   (`OrderIso.isForbiddenBasis_preimage_iff`, `OrderIso.isForbiddenBasis_image_iff`).
3. The Robertson–Seymour finite forbidden-basis theorem in well-quasi-ordered preorders
   (`Order.isForbiddenBasis_minimalObstructions`, `Order.finite_of_subset_minimalObstructions`,
   `Order.finite_minimalObstructions`,
   `Order.exists_finite_subset_minimalObstructions_isForbiddenBasis`,
   `Order.isLowerSet_iff_exists_finite_isForbiddenBasis`), canonical antichain uniqueness in
   partial orders (`Order.IsForbiddenBasis.eq_minimalObstructions_of_isAntichain`), and explicit
   `[Nontrivial]` positive and negative witnesses on `ℕ`.

## Main declarations

* `Order.IsMinimalObstruction`, `Order.minimalObstructions`: minimal obstructions for a subset
  `C ⊆ Q` and the set of all minimal obstructions of `C`.
* `Order.IsForbiddenBasis`, `Order.isForbiddenBasis_iff_eq_compl_upperClosure`: forbidden bases
  `F ⊆ Cᶜ` characterizing membership in `C` by the absence of `x ∈ F` with `x ≤ y`, and their
  identification with complements of upper closures in preorders.
* `Order.isForbiddenBasis_minimalObstructions`, `Order.finite_of_subset_minimalObstructions`,
  `Order.finite_minimalObstructions`: minimal obstructions form a forbidden basis under
  `WellFoundedLT`, and pairwise non-equivalent subsets of minimal obstructions are finite under
  `WellQuasiOrderedLE`.
* `Order.exists_finite_subset_minimalObstructions_isForbiddenBasis`,
  `Order.isLowerSet_iff_exists_finite_isForbiddenBasis`: in any well-quasi-ordered preorder, a
  subset is a lower set if and only if it admits a finite forbidden basis (which may be chosen
  inside `Order.minimalObstructions C`).
* `Order.IsForbiddenBasis.eq_minimalObstructions_of_isAntichain`: in a partial order, every
  antichain forbidden basis for `C` equals `Order.minimalObstructions C`.
-/

@[expose] public section

namespace Order

section MinimalObstructionsLT

variable {Q : Type*} [LT Q]

/-- On a type `Q` equipped with `<`, an element `x : Q` is a *minimal obstruction* for `C : Set Q`
if `x ∉ C` and every `z : Q` with `z < x` belongs to `C`. -/
def IsMinimalObstruction (C : Set Q) (x : Q) : Prop :=
  x ∉ C ∧ ∀ ⦃z : Q⦄, z < x → z ∈ C

/-- On a type with `<`, `Order.IsMinimalObstruction C x` holds iff `x ∉ C` and every `z < x`
belongs to `C`. -/
@[simp, grind =]
theorem isMinimalObstruction_iff {C : Set Q} {x : Q} :
    IsMinimalObstruction C x ↔ x ∉ C ∧ ∀ ⦃z : Q⦄, z < x → z ∈ C :=
  Iff.rfl

/-- A minimal obstruction for `C` does not belong to `C`. -/
theorem IsMinimalObstruction.notMem {C : Set Q} {x : Q} (hx : IsMinimalObstruction C x) :
    x ∉ C :=
  hx.1

/-- Every element strictly below a minimal obstruction for `C` belongs to `C`. -/
theorem IsMinimalObstruction.mem_of_lt {C : Set Q} {x z : Q} (hx : IsMinimalObstruction C x)
    (hz : z < x) : z ∈ C :=
  hx.2 hz

/-- No minimal obstruction for `C` lies strictly below another minimal obstruction for `C`. -/
theorem IsMinimalObstruction.not_lt {C : Set Q} {x y : Q} (hx : IsMinimalObstruction C x)
    (hy : IsMinimalObstruction C y) : ¬ x < y :=
  fun hlt ↦ hx.notMem (hy.mem_of_lt hlt)

/-- On a type `Q` equipped with `<`, `minimalObstructions C` is the set of all minimal
obstructions for `C : Set Q`. -/
def minimalObstructions (C : Set Q) : Set Q :=
  {x : Q | IsMinimalObstruction C x}

/-- Definitional formula expressing `Order.minimalObstructions C` as
`{x : Q | Order.IsMinimalObstruction C x}`. -/
theorem minimalObstructions_def (C : Set Q) :
    minimalObstructions C = {x : Q | IsMinimalObstruction C x} :=
  rfl

/-- An element `x : Q` belongs to `Order.minimalObstructions C` iff it is a minimal obstruction
for `C`. -/
@[simp, grind =]
theorem mem_minimalObstructions {C : Set Q} {x : Q} :
    x ∈ minimalObstructions C ↔ IsMinimalObstruction C x :=
  Iff.rfl

/-- The set of minimal obstructions for `C` is contained in `Cᶜ`. -/
theorem minimalObstructions_subset_compl (C : Set Q) :
    minimalObstructions C ⊆ Cᶜ :=
  fun _ hx ↦ hx.notMem

/-- The universal set `Set.univ` has no minimal obstructions. -/
@[simp, grind =]
theorem minimalObstructions_univ :
    minimalObstructions (Set.univ : Set Q) = ∅ := by
  ext x
  simp only [mem_minimalObstructions, isMinimalObstruction_iff, Set.mem_univ, not_true_eq_false,
    false_and, Set.mem_empty_iff_false]

end MinimalObstructionsLT

section MinimalObstructionsPreorder

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- In a preorder `Q`, `x` is a minimal obstruction for `C` if and only if `x ∉ C` and every
`z : Q` satisfying `z ≤ x` and `¬ x ≤ z` belongs to `C`. -/
theorem isMinimalObstruction_iff_le_not_ge {C : Set Q} {x : Q} :
    IsMinimalObstruction C x ↔ x ∉ C ∧ ∀ ⦃z : Q⦄, z ≤ x → ¬ x ≤ z → z ∈ C := by
  simp only [isMinimalObstruction_iff, lt_iff_le_not_ge, and_imp]

/-- In a preorder `Q`, `x` is a minimal obstruction for `C` if and only if `x` is a minimal
element satisfying `(· ∉ C)`. -/
theorem isMinimalObstruction_iff_minimal {C : Set Q} {x : Q} :
    IsMinimalObstruction C x ↔ Minimal (· ∉ C) x := by
  simp only [isMinimalObstruction_iff, minimal_iff_forall_lt, not_not]

/-- Order isomorphisms between preorders preserve and reflect minimal obstructions under
preimages. -/
@[grind =]
theorem _root_.OrderIso.isMinimalObstruction_preimage_iff (e : P ≃o Q) {C : Set Q} {x : P} :
    IsMinimalObstruction (e ⁻¹' C) x ↔ IsMinimalObstruction C (e x) := by
  simp only [isMinimalObstruction_iff, Set.mem_preimage, e.surjective.forall, e.lt_iff_lt]

/-- Preimage of `Order.minimalObstructions` under an order isomorphism between preorders equals
`Order.minimalObstructions` of the preimage. -/
@[simp, grind =]
theorem _root_.OrderIso.preimage_minimalObstructions (e : P ≃o Q) (C : Set Q) :
    e ⁻¹' minimalObstructions C = minimalObstructions (e ⁻¹' C) := by
  ext x
  exact e.isMinimalObstruction_preimage_iff.symm

/-- Order isomorphisms between preorders preserve and reflect minimal obstructions under direct
images. -/
@[grind =]
theorem _root_.OrderIso.isMinimalObstruction_image_iff (e : P ≃o Q) {C : Set P} {x : P} :
    IsMinimalObstruction (e '' C) (e x) ↔ IsMinimalObstruction C x := by
  rw [e.image_eq_preimage_symm C, e.symm.isMinimalObstruction_preimage_iff, e.symm_apply_apply]

/-- Direct image of `Order.minimalObstructions` under an order isomorphism between preorders
equals `Order.minimalObstructions` of the direct image. -/
@[simp, grind =]
theorem _root_.OrderIso.image_minimalObstructions (e : P ≃o Q) (C : Set P) :
    e '' minimalObstructions C = minimalObstructions (e '' C) := by
  rw [e.image_eq_preimage_symm, e.symm.preimage_minimalObstructions, ← e.image_eq_preimage_symm]

end MinimalObstructionsPreorder

section ForbiddenBasisLE

variable {P Q : Type*} [LE P] [LE Q]

/-- On a type `Q` equipped with `≤`, a subset `F : Set Q` is a *forbidden basis* for `C : Set Q`
if `F ⊆ Cᶜ` and for every `y : Q`, `y ∈ C` holds if and only if no `x ∈ F` satisfies `x ≤ y`. -/
def IsForbiddenBasis (C F : Set Q) : Prop :=
  F ⊆ Cᶜ ∧ ∀ y : Q, y ∈ C ↔ ∀ x ∈ F, ¬ x ≤ y

/-- On a type with `≤`, `Order.IsForbiddenBasis C F` holds iff `F ⊆ Cᶜ` and membership in `C` is
characterized by avoiding all `x ∈ F` from below. -/
@[simp, grind =]
theorem isForbiddenBasis_iff {C F : Set Q} :
    IsForbiddenBasis C F ↔ F ⊆ Cᶜ ∧ ∀ y : Q, y ∈ C ↔ ∀ x ∈ F, ¬ x ≤ y :=
  Iff.rfl

/-- Every forbidden basis `F` for `C` is contained in `Cᶜ`. -/
theorem IsForbiddenBasis.subset_compl {C F : Set Q} (h : IsForbiddenBasis C F) :
    F ⊆ Cᶜ :=
  h.1

/-- Membership in `C` is equivalent to avoiding all elements of a forbidden basis `F`
from below. -/
theorem IsForbiddenBasis.mem_iff {C F : Set Q} (h : IsForbiddenBasis C F) {y : Q} :
    y ∈ C ↔ ∀ x ∈ F, ¬ x ≤ y :=
  h.2 y

/-- A subset `F : Set Q` is a forbidden basis for `Set.univ` if and only if `F = ∅`. -/
@[grind =]
theorem isForbiddenBasis_univ_iff {F : Set Q} :
    IsForbiddenBasis (Set.univ : Set Q) F ↔ F = ∅ := by
  constructor
  · rintro ⟨hsub, _⟩
    exact Set.subset_empty_iff.mp (by simpa only [Set.compl_univ] using hsub)
  · rintro rfl
    simp only [isForbiddenBasis_iff, Set.compl_univ, Set.empty_subset, Set.mem_univ,
      Set.mem_empty_iff_false, false_imp_iff, implies_true, and_self]

/-- Order isomorphisms between types with `≤` preserve and reflect forbidden bases under
preimages. -/
@[grind =]
theorem _root_.OrderIso.isForbiddenBasis_preimage_iff (e : P ≃o Q) {C F : Set Q} :
    IsForbiddenBasis (e ⁻¹' C) (e ⁻¹' F) ↔ IsForbiddenBasis C F := by
  simp only [isForbiddenBasis_iff, ← Set.preimage_compl, e.surjective.preimage_subset_preimage_iff,
    e.surjective.forall, Set.mem_preimage, e.le_iff_le]

/-- Order isomorphisms between types with `≤` preserve and reflect forbidden bases under direct
images. -/
@[grind =]
theorem _root_.OrderIso.isForbiddenBasis_image_iff (e : P ≃o Q) {C F : Set P} :
    IsForbiddenBasis (e '' C) (e '' F) ↔ IsForbiddenBasis C F := by
  rw [e.image_eq_preimage_symm C, e.image_eq_preimage_symm F]
  exact e.symm.isForbiddenBasis_preimage_iff

end ForbiddenBasisLE

section ForbiddenBasisPreorder

variable {Q : Type*} [Preorder Q]

/-- In a preorder `Q`, `F ⊆ Cᶜ` follows automatically from the membership characterization
`∀ y, y ∈ C ↔ ∀ x ∈ F, ¬ x ≤ y`. -/
theorem isForbiddenBasis_iff_forall_mem_iff {C F : Set Q} :
    IsForbiddenBasis C F ↔ ∀ y : Q, y ∈ C ↔ ∀ x ∈ F, ¬ x ≤ y :=
  ⟨fun h _ ↦ h.mem_iff, fun h ↦ ⟨fun x hx hxC ↦ (h x).mp hxC x hx le_rfl, h⟩⟩

/-- In a preorder `Q`, `F` is a forbidden basis for `C` if and only if `C` equals the complement
of `(upperClosure F : Set Q)`. -/
theorem isForbiddenBasis_iff_eq_compl_upperClosure {C F : Set Q} :
    IsForbiddenBasis C F ↔ C = (upperClosure F : Set Q)ᶜ := by
  rw [isForbiddenBasis_iff_forall_mem_iff, Set.ext_iff]
  refine forall_congr' fun _ ↦ ?_
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_upperClosure, not_exists, not_and]

/-- Every subset `C : Set Q` of a preorder admitting a forbidden basis is a lower set. -/
theorem IsForbiddenBasis.isLowerSet {C F : Set Q} (h : IsForbiddenBasis C F) :
    IsLowerSet C := by
  rw [isForbiddenBasis_iff_eq_compl_upperClosure] at h
  rw [h]
  exact (upperClosure F).upper.compl

/-- In a preorder `Q`, if `C` is a lower set and every `y ∉ C` lies above some minimal obstruction
`x ∈ minimalObstructions C` with `x ≤ y`, then `minimalObstructions C` is a forbidden basis for
`C`. -/
theorem isForbiddenBasis_minimalObstructions_of_exists_le {C : Set Q} (hC : IsLowerSet C)
    (hmin : ∀ y ∉ C, ∃ x ∈ minimalObstructions C, x ≤ y) :
    IsForbiddenBasis C (minimalObstructions C) := by
  refine ⟨minimalObstructions_subset_compl C, fun y ↦ ⟨fun hy x hx hxy ↦ hx.notMem (hC hxy hy),
    fun h ↦ ?_⟩⟩
  by_contra hy
  rcases hmin y hy with ⟨x, hx, hxy⟩
  exact h x hx hxy

/-- In a preorder `Q`, any subset `F₀ ⊆ minimalObstructions C` whose distinct elements are not
mutually `≤`-equivalent forms an antichain with respect to `(· ≤ ·)`. -/
theorem isAntichain_of_subset_minimalObstructions {C F₀ : Set Q}
    (hF₀ : F₀ ⊆ minimalObstructions C) (h : F₀.Pairwise fun x y ↦ ¬ (x ≤ y ∧ y ≤ x)) :
    IsAntichain (· ≤ ·) F₀ := by
  intro x hx y hy hne hxy
  have hyx : ¬ y ≤ x := fun hyx ↦ h hx hy hne ⟨hxy, hyx⟩
  exact (hF₀ hx).not_lt (hF₀ hy) (lt_of_le_not_ge hxy hyx)

end ForbiddenBasisPreorder

section WellFoundedLT

variable {Q : Type*} [Preorder Q] [WellFoundedLT Q]

/-- In a preorder `Q` with well-founded `<`, every element `y ∉ C` lies above some minimal
obstruction `x ∈ minimalObstructions C` with `x ≤ y`. -/
theorem exists_minimalObstruction_le_of_notMem {C : Set Q} {y : Q} (hy : y ∉ C) :
    ∃ x ∈ minimalObstructions C, x ≤ y := by
  obtain ⟨x, hxy, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∉ C) y hy
  exact ⟨x, isMinimalObstruction_iff_minimal.mpr hmin, hxy⟩

/-- In a preorder `Q` with well-founded `<`, `minimalObstructions C` is a forbidden basis for
every lower set `C : Set Q`. -/
theorem isForbiddenBasis_minimalObstructions {C : Set Q} (hC : IsLowerSet C) :
    IsForbiddenBasis C (minimalObstructions C) :=
  isForbiddenBasis_minimalObstructions_of_exists_le hC
    fun _ hy ↦ exists_minimalObstruction_le_of_notMem hy

end WellFoundedLT

section WellQuasiOrderedPreorder

variable {Q : Type*} [Preorder Q] [WellQuasiOrderedLE Q]

/-- In a well-quasi-ordered preorder `Q`, every subset `F₀ ⊆ minimalObstructions C` whose distinct
elements are not mutually `≤`-equivalent is finite. -/
theorem finite_of_subset_minimalObstructions {C F₀ : Set Q} (hF₀ : F₀ ⊆ minimalObstructions C)
    (h : F₀.Pairwise fun x y ↦ ¬ (x ≤ y ∧ y ≤ x)) :
    F₀.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (isAntichain_of_subset_minimalObstructions hF₀ h)

/-- Robertson–Seymour finite obstruction basis theorem: in a well-quasi-ordered preorder `Q`,
every lower set `C : Set Q` admits a finite forbidden basis `F₀ ⊆ minimalObstructions C`. -/
theorem exists_finite_subset_minimalObstructions_isForbiddenBasis {C : Set Q} (hC : IsLowerSet C) :
    ∃ F₀ : Set Q, F₀ ⊆ minimalObstructions C ∧ F₀.Finite ∧ IsForbiddenBasis C F₀ := by
  let π : Q → Antisymmetrization Q (· ≤ ·) := toAntisymmetrization (· ≤ ·)
  let M : Set (Antisymmetrization Q (· ≤ ·)) := π '' minimalObstructions C
  choose rep hrep_mem hrep_eq using fun c : M ↦ c.property
  let F₀ : Set Q := Set.range rep
  have hF₀_sub : F₀ ⊆ minimalObstructions C := by
    rintro _ ⟨c, rfl⟩
    exact hrep_mem c
  have hF₀_pair : F₀.Pairwise fun x y ↦ ¬ (x ≤ y ∧ y ≤ x) := by
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne ⟨h12, h21⟩
    apply hne
    congr 1
    apply Subtype.ext
    have heq : π (rep c₁) = π (rep c₂) := Quotient.sound ⟨h12, h21⟩
    rw [hrep_eq c₁, hrep_eq c₂] at heq
    exact heq
  refine ⟨F₀, hF₀_sub, finite_of_subset_minimalObstructions hF₀_sub hF₀_pair, ?_⟩
  rw [isForbiddenBasis_iff_forall_mem_iff]
  intro y
  refine ⟨fun hy x hx hxy ↦ (hF₀_sub hx).notMem (hC hxy hy), fun hy ↦ ?_⟩
  by_contra hyC
  obtain ⟨x, hx, hxy⟩ := exists_minimalObstruction_le_of_notMem hyC
  let c : M := ⟨π x, x, hx, rfl⟩
  have hc_eq : rep c ≤ x ∧ x ≤ rep c := Quotient.exact (hrep_eq c)
  exact hy (rep c) ⟨c, rfl⟩ (hc_eq.1.trans hxy)

/-- In a well-quasi-ordered preorder `Q`, a subset `C : Set Q` is a lower set if and only if `C`
admits a finite forbidden basis. -/
theorem isLowerSet_iff_exists_finite_isForbiddenBasis {C : Set Q} :
    IsLowerSet C ↔ ∃ F : Set Q, F.Finite ∧ IsForbiddenBasis C F := by
  refine ⟨fun hC ↦ ?_, fun ⟨_, _, hbasis⟩ ↦ hbasis.isLowerSet⟩
  obtain ⟨F₀, _, hfin, hbasis⟩ := exists_finite_subset_minimalObstructions_isForbiddenBasis hC
  exact ⟨F₀, hfin, hbasis⟩

end WellQuasiOrderedPreorder

section PartialOrder

variable {Q : Type*} [PartialOrder Q]

/-- In a partial order `Q`, `minimalObstructions C` is an antichain with respect to `(· ≤ ·)`. -/
theorem isAntichain_minimalObstructions (C : Set Q) :
    IsAntichain (· ≤ ·) (minimalObstructions C) :=
  isAntichain_of_subset_minimalObstructions Set.Subset.rfl
    fun _ _ _ _ hne ⟨hxy, hyx⟩ ↦ hne (le_antisymm hxy hyx)

/-- In a partial order `Q`, any forbidden basis `F` for `C` that is an antichain with respect to
`(· ≤ ·)` equals `minimalObstructions C`. -/
theorem IsForbiddenBasis.eq_minimalObstructions_of_isAntichain {C F : Set Q}
    (hbasis : IsForbiddenBasis C F) (hanti : IsAntichain (· ≤ ·) F) :
    F = minimalObstructions C := by
  have hC := isForbiddenBasis_iff_eq_compl_upperClosure.mp hbasis
  ext x
  rw [mem_minimalObstructions, isMinimalObstruction_iff_minimal, hC]
  simpa only [Set.mem_compl_iff, not_not, SetLike.mem_coe] using
    hanti.minimal_mem_upperClosure_iff_mem.symm

/-- In a well-quasi-ordered partial order `Q`, `minimalObstructions C` is finite for every
`C : Set Q`. -/
theorem finite_minimalObstructions [WellQuasiOrderedLE Q] (C : Set Q) :
    (minimalObstructions C).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (isAntichain_minimalObstructions C)

end PartialOrder

section SeparationWitnesses

/-- On `ℕ`, `2` is a minimal obstruction for `Set.Iio 2`. -/
theorem isMinimalObstruction_Iio_two_nat :
    IsMinimalObstruction (Set.Iio (2 : ℕ)) 2 :=
  ⟨Nat.lt_irrefl 2, fun _ hz ↦ hz⟩

/-- Non-vacuity witness: there exists a nontrivial well-quasi-ordered partial order `Q` with a
proper nonempty lower set `C : Set Q` and an element `x : Q` satisfying
`IsMinimalObstruction C x`. -/
theorem exists_nontrivial_isMinimalObstruction :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : WellQuasiOrderedLE Q) (_ : Nontrivial Q)
      (C : Set Q) (x : Q),
      C.Nonempty ∧ Cᶜ.Nonempty ∧ IsLowerSet C ∧ IsMinimalObstruction C x :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance, Set.Iio 2, 2, ⟨0, by decide⟩,
    ⟨2, Nat.lt_irrefl 2⟩, IsLowerSet.Iio 2, isMinimalObstruction_Iio_two_nat⟩

/-- On `ℕ`, `3` is not a minimal obstruction for `Set.Iio 2`, since `2 < 3` and
`2 ∉ Set.Iio 2`. -/
theorem not_isMinimalObstruction_Iio_two_three_nat :
    ¬ IsMinimalObstruction (Set.Iio (2 : ℕ)) 3 := by
  rintro ⟨_, h⟩
  exact Nat.lt_irrefl 2 (h (by decide : 2 < 3))

/-- Non-tautology witness: there exists a nontrivial well-quasi-ordered partial order `Q` with a
proper nonempty lower set `C : Set Q` and an element `x ∉ C` failing
`IsMinimalObstruction C x`. -/
theorem exists_nontrivial_not_isMinimalObstruction :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : WellQuasiOrderedLE Q) (_ : Nontrivial Q)
      (C : Set Q) (x : Q),
      C.Nonempty ∧ Cᶜ.Nonempty ∧ IsLowerSet C ∧ x ∉ C ∧ ¬ IsMinimalObstruction C x :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance, Set.Iio 2, 3, ⟨0, by decide⟩,
    ⟨2, Nat.lt_irrefl 2⟩, IsLowerSet.Iio 2, by decide, not_isMinimalObstruction_Iio_two_three_nat⟩

/-- On `ℕ`, `{2}` is a forbidden basis for `Set.Iio 2`. -/
theorem isForbiddenBasis_Iio_two_singleton_nat :
    IsForbiddenBasis (Set.Iio (2 : ℕ)) {2} := by
  refine ⟨?_, fun y ↦ ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Nat.lt_irrefl 2
  · simp only [Set.mem_Iio, Set.mem_singleton_iff, forall_eq, not_le]

/-- Non-vacuity witness: there exists a nontrivial well-quasi-ordered partial order `Q` with a
proper nonempty subset `C : Set Q` and a nonempty finite set `F : Set Q` satisfying
`IsForbiddenBasis C F`. -/
theorem exists_nontrivial_isForbiddenBasis :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : WellQuasiOrderedLE Q) (_ : Nontrivial Q)
      (C F : Set Q),
      C.Nonempty ∧ Cᶜ.Nonempty ∧ F.Nonempty ∧ F.Finite ∧ IsForbiddenBasis C F :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance, Set.Iio 2, {2}, ⟨0, by decide⟩,
    ⟨2, Nat.lt_irrefl 2⟩, Set.singleton_nonempty 2, Set.finite_singleton 2,
    isForbiddenBasis_Iio_two_singleton_nat⟩

/-- On `ℕ`, `{3}` is not a forbidden basis for `Set.Iio 2`, since `2 ∉ Set.Iio 2` while
`¬ (3 ≤ 2)`. -/
theorem not_isForbiddenBasis_Iio_two_singleton_three_nat :
    ¬ IsForbiddenBasis (Set.Iio (2 : ℕ)) {3} := by
  rintro ⟨_, h⟩
  exact Nat.lt_irrefl 2 ((h 2).mpr fun _ hx ↦ by rw [Set.mem_singleton_iff] at hx; omega)

/-- Non-tautology witness: there exists a nontrivial well-quasi-ordered partial order `Q` with a
proper nonempty lower set `C : Set Q` and a nonempty finite subset `F ⊆ Cᶜ` failing
`IsForbiddenBasis C F`. -/
theorem exists_nontrivial_not_isForbiddenBasis :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : WellQuasiOrderedLE Q) (_ : Nontrivial Q)
      (C F : Set Q),
      C.Nonempty ∧ Cᶜ.Nonempty ∧ IsLowerSet C ∧ F.Nonempty ∧ F ⊆ Cᶜ ∧ ¬ IsForbiddenBasis C F :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance, Set.Iio 2, {3}, ⟨0, by decide⟩,
    ⟨2, Nat.lt_irrefl 2⟩, IsLowerSet.Iio 2, Set.singleton_nonempty 3,
    Set.singleton_subset_iff.mpr (by decide : (3 : ℕ) ∉ Set.Iio 2),
    not_isForbiddenBasis_Iio_two_singleton_three_nat⟩

end SeparationWitnesses

end Order
