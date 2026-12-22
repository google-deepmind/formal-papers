module

public import PaperLib.Order.Closure.RoughSet.Basic

/-!
# Relational Rough Set Approximation Operators

This module develops generalized rough set approximation operators induced by an arbitrary binary
relation `R : W → W → Prop` on a universe `W : Type*`, following Yao's relational rough set
framework and extending Pawlak's equivalence-based operators in
`PaperLib.Order.Closure.RoughSet.Basic`:

1. **Relational operators (`PaperLib.RoughSet.afterSet`, `PaperLib.RoughSet.lowerApprox`,
   `PaperLib.RoughSet.upperApprox`, `PaperLib.RoughSet.roughBoundary`)**: successor (after-)sets
   $R_s(x) = \{y \mid R\,x\,y\}$, relational lower and upper approximations, boundary regions, and
   after-set membership characterizations.
2. **Algebra for arbitrary binary relations**: De Morgan complement duality, empty/universe
   evaluations (with explicit seriality/totality hypotheses where required), monotonicity, exact
   distributivity over binary and arbitrary intersections/unions, and one-way dual inclusions.
3. **Structured relations (`Std.Refl`, `IsTrans`, `Std.Symm`)**: contractivity, extensivity,
   transitivity inclusions, **S4** idempotence for preorders, **B** cross-inclusions under
   symmetry, **5** cross-absorptions under symmetry and transitivity, and **S5** equations for
   equivalence relations.
4. **Bridge to Pawlak `Setoid` spaces and definable categories (`PaperLib.RoughSet.IsCategory`)**:
   exact identification with `PaperLib.Setoid.lowerApprox`, `PaperLib.Setoid.upperApprox`, and
   `PaperLib.Setoid.roughBoundary`, equivalence between equivalence-class unions
   (`PaperLib.RoughSet.IsCategory`) and `PaperLib.Setoid.IsCrisp`, fixed-point characterizations,
   and Boolean closure properties.
5. **Preorder separation witness (`PaperLib.RoughSet.finTwo_le_separation`)**: explicit proof on
   `Fin 2` ordered by `≤` that a reflexive, transitive, non-symmetric relation can violate
   `upperApprox R (lowerApprox R {1}) = lowerApprox R {1}`.

## Main definitions

- `PaperLib.RoughSet.afterSet`, `PaperLib.RoughSet.lowerApprox`, `PaperLib.RoughSet.upperApprox`,
  `PaperLib.RoughSet.roughBoundary`, `PaperLib.RoughSet.IsCategory`

## Main results

- `PaperLib.RoughSet.upperApprox_eq_compl_lowerApprox_compl`,
  `PaperLib.RoughSet.lowerApprox_eq_compl_upperApprox_compl`,
  `PaperLib.RoughSet.lowerApprox_compl`, `PaperLib.RoughSet.upperApprox_compl`,
  `PaperLib.RoughSet.lowerApprox_inter`, `PaperLib.RoughSet.upperApprox_union`
- `PaperLib.RoughSet.lowerApprox_subset`, `PaperLib.RoughSet.subset_upperApprox`,
  `PaperLib.RoughSet.lowerApprox_lowerApprox`, `PaperLib.RoughSet.upperApprox_upperApprox`,
  `PaperLib.RoughSet.subset_lowerApprox_upperApprox`,
  `PaperLib.RoughSet.upperApprox_lowerApprox_subset`,
  `PaperLib.RoughSet.upperApprox_lowerApprox`, `PaperLib.RoughSet.lowerApprox_upperApprox`
- `PaperLib.RoughSet.lowerApprox_setoid_eq`, `PaperLib.RoughSet.upperApprox_setoid_eq`,
  `PaperLib.RoughSet.roughBoundary_setoid_eq`, `PaperLib.RoughSet.isCategory_iff_isCrisp`
- `PaperLib.RoughSet.finTwo_le_separation`

## References

- Z. Pawlak, *Rough sets*, Internat. J. Comput. Inform. Sci. **11**(5) (1982), 341–356,
  DOI `10.1007/bf01001956`.
- Y. Y. Yao, *Two views of the theory of rough sets in finite universes*,
  Internat. J. Approx. Reason. **15**(4) (1996), 291–317, DOI `10.1016/s0888-613x(96)00071-0`.
* Dieter Spreen, *Domains, Information Frames, Rough Sets: An Equivalence of Categories*,
  arXiv:2502.20991 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.RoughSet

/-! ### 1. Relational approximation operators and after-sets -/

section Operators

variable {W : Type*}

/-- The successor (after-)set `{ y | R x y }` of `x : W` under a binary relation `R`. -/
@[expose] def afterSet (R : W → W → Prop) (x : W) : Set W :=
  { y | R x y }

/-- Definitional formula for `PaperLib.RoughSet.afterSet`. -/
theorem afterSet_def (R : W → W → Prop) (x : W) : afterSet R x = { y | R x y } :=
  rfl

/-- Membership characterization for `PaperLib.RoughSet.afterSet`. -/
@[simp, grind =]
theorem mem_afterSet {R : W → W → Prop} {x y : W} : y ∈ afterSet R x ↔ R x y :=
  Iff.rfl

/-- The relational lower approximation `{ x | ∀ y, R x y → y ∈ A }` of `A : Set W` under
`R : W → W → Prop`. -/
@[expose] def lowerApprox (R : W → W → Prop) (A : Set W) : Set W :=
  { x | ∀ y, R x y → y ∈ A }

/-- Definitional formula for `PaperLib.RoughSet.lowerApprox`. -/
theorem lowerApprox_def (R : W → W → Prop) (A : Set W) :
    lowerApprox R A = { x | ∀ y, R x y → y ∈ A } :=
  rfl

/-- Membership characterization for `PaperLib.RoughSet.lowerApprox`. -/
@[simp, grind =]
theorem mem_lowerApprox {R : W → W → Prop} {A : Set W} {x : W} :
    x ∈ lowerApprox R A ↔ ∀ y, R x y → y ∈ A :=
  Iff.rfl

/-- An element `x` belongs to `lowerApprox R A` iff its after-set `afterSet R x` is a subset of
`A`. -/
theorem mem_lowerApprox_iff_afterSet_subset {R : W → W → Prop} {A : Set W} {x : W} :
    x ∈ lowerApprox R A ↔ afterSet R x ⊆ A :=
  Iff.rfl

/-- Set-comprehension form of `lowerApprox R A` in terms of `afterSet`. -/
theorem lowerApprox_eq_setOf_subset (R : W → W → Prop) (A : Set W) :
    lowerApprox R A = { x | afterSet R x ⊆ A } :=
  Set.ext fun _ ↦ mem_lowerApprox_iff_afterSet_subset

/-- The relational upper approximation `{ x | ∃ y, R x y ∧ y ∈ A }` of `A : Set W` under
`R : W → W → Prop`. -/
@[expose] def upperApprox (R : W → W → Prop) (A : Set W) : Set W :=
  { x | ∃ y, R x y ∧ y ∈ A }

/-- Definitional formula for `PaperLib.RoughSet.upperApprox`. -/
theorem upperApprox_def (R : W → W → Prop) (A : Set W) :
    upperApprox R A = { x | ∃ y, R x y ∧ y ∈ A } :=
  rfl

/-- Membership characterization for `PaperLib.RoughSet.upperApprox`. -/
@[simp, grind =]
theorem mem_upperApprox {R : W → W → Prop} {A : Set W} {x : W} :
    x ∈ upperApprox R A ↔ ∃ y, R x y ∧ y ∈ A :=
  Iff.rfl

/-- An element `x` belongs to `upperApprox R A` iff `afterSet R x` intersects `A`. -/
theorem mem_upperApprox_iff_afterSet_inter_nonempty {R : W → W → Prop} {A : Set W} {x : W} :
    x ∈ upperApprox R A ↔ (afterSet R x ∩ A).Nonempty :=
  ⟨fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, hy⟩, fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, hy⟩⟩

/-- The relational rough boundary `upperApprox R A \ lowerApprox R A` of `A : Set W` under
`R : W → W → Prop`. -/
@[expose] def roughBoundary (R : W → W → Prop) (A : Set W) : Set W :=
  upperApprox R A \ lowerApprox R A

/-- Definitional formula for `PaperLib.RoughSet.roughBoundary`. -/
theorem roughBoundary_def (R : W → W → Prop) (A : Set W) :
    roughBoundary R A = upperApprox R A \ lowerApprox R A :=
  rfl

/-- Membership characterization for `PaperLib.RoughSet.roughBoundary`. -/
@[simp, grind =]
theorem mem_roughBoundary {R : W → W → Prop} {A : Set W} {x : W} :
    x ∈ roughBoundary R A ↔ x ∈ upperApprox R A ∧ x ∉ lowerApprox R A :=
  Iff.rfl

end Operators

/-! ### 2. Algebra for arbitrary binary relations -/

section ArbitraryRelation

variable {W : Type*}

/-- De Morgan duality expressing `upperApprox` as the complement of `lowerApprox` of the
complement. -/
theorem upperApprox_eq_compl_lowerApprox_compl (R : W → W → Prop) (A : Set W) :
    upperApprox R A = (lowerApprox R Aᶜ)ᶜ := by
  ext x
  simp

/-- De Morgan duality expressing `lowerApprox` as the complement of `upperApprox` of the
complement. -/
theorem lowerApprox_eq_compl_upperApprox_compl (R : W → W → Prop) (A : Set W) :
    lowerApprox R A = (upperApprox R Aᶜ)ᶜ := by
  ext x
  simp

/-- Lower approximation of a complement equals the complement of the upper approximation. -/
theorem lowerApprox_compl (R : W → W → Prop) (A : Set W) :
    lowerApprox R Aᶜ = (upperApprox R A)ᶜ := by
  ext x
  simp

/-- Upper approximation of a complement equals the complement of the lower approximation. -/
theorem upperApprox_compl (R : W → W → Prop) (A : Set W) :
    upperApprox R Aᶜ = (lowerApprox R A)ᶜ := by
  ext x
  simp

/-- The relational rough boundary is invariant under set complementation. -/
@[simp, grind =]
theorem roughBoundary_compl (R : W → W → Prop) (A : Set W) :
    roughBoundary R Aᶜ = roughBoundary R A := by
  ext x
  simp [lowerApprox_compl, upperApprox_compl, and_comm]

/-- Lower approximation of `Set.univ` is always `Set.univ`. -/
@[simp, grind =]
theorem lowerApprox_univ (R : W → W → Prop) : lowerApprox R Set.univ = Set.univ := by
  ext x
  simp

/-- Under a left-total (serial) relation `R`, lower approximation of `∅` is `∅`. -/
theorem lowerApprox_empty_of_total (R : W → W → Prop) (hR : ∀ x, ∃ y, R x y) :
    lowerApprox R ∅ = ∅ := by
  ext x
  obtain ⟨y, hy⟩ := hR x
  simp only [mem_lowerApprox, Set.mem_empty_iff_false, imp_false, iff_false, not_forall, not_not]
  exact ⟨y, hy⟩

/-- Upper approximation of `∅` is always `∅`. -/
@[simp, grind =]
theorem upperApprox_empty (R : W → W → Prop) : upperApprox R ∅ = ∅ := by
  ext x
  simp

/-- Under a left-total (serial) relation `R`, upper approximation of `Set.univ` is `Set.univ`. -/
theorem upperApprox_univ_of_total (R : W → W → Prop) (hR : ∀ x, ∃ y, R x y) :
    upperApprox R Set.univ = Set.univ := by
  ext x
  obtain ⟨y, hy⟩ := hR x
  simp only [mem_upperApprox, Set.mem_univ, and_true, iff_true]
  exact ⟨y, hy⟩

/-- The relational rough boundary of `∅` is always `∅`. -/
@[simp, grind =]
theorem roughBoundary_empty (R : W → W → Prop) : roughBoundary R ∅ = ∅ := by
  ext x
  simp

/-- The relational rough boundary of `Set.univ` is always `∅`. -/
@[simp, grind =]
theorem roughBoundary_univ (R : W → W → Prop) : roughBoundary R Set.univ = ∅ := by
  ext x
  simp

/-- `lowerApprox R` is monotone with respect to subset inclusion. -/
theorem lowerApprox_mono (R : W → W → Prop) : Monotone (lowerApprox R) :=
  fun _ _ hAB _ hx y hxy ↦ hAB (hx y hxy)

/-- `upperApprox R` is monotone with respect to subset inclusion. -/
theorem upperApprox_mono (R : W → W → Prop) : Monotone (upperApprox R) :=
  fun _ _ hAB _ ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, hAB hy⟩

/-- Lower approximation distributes over binary intersections. -/
theorem lowerApprox_inter (R : W → W → Prop) (A B : Set W) :
    lowerApprox R (A ∩ B) = lowerApprox R A ∩ lowerApprox R B := by
  ext x
  simp [forall_and]

/-- Upper approximation distributes over binary unions. -/
theorem upperApprox_union (R : W → W → Prop) (A B : Set W) :
    upperApprox R (A ∪ B) = upperApprox R A ∪ upperApprox R B := by
  ext x
  simp only [mem_upperApprox, Set.mem_union]
  exact ⟨fun ⟨y, hxy, hy⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨y, hxy, h⟩) (fun h ↦ Or.inr ⟨y, hxy, h⟩),
    fun h ↦ h.elim (fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, Or.inl hy⟩)
      (fun ⟨y, hxy, hy⟩ ↦ ⟨y, hxy, Or.inr hy⟩)⟩

/-- Lower approximation distributes over arbitrary set-indexed intersections. -/
theorem lowerApprox_sInter (R : W → W → Prop) (𝒜 : Set (Set W)) :
    lowerApprox R (⋂₀ 𝒜) = ⋂ A ∈ 𝒜, lowerApprox R A := by
  ext x
  simp only [mem_lowerApprox, Set.mem_sInter, Set.mem_iInter]
  exact ⟨fun h A hA y hxy ↦ h y hxy A hA, fun h y hxy A hA ↦ h A hA y hxy⟩

/-- Lower approximation distributes over arbitrary family-indexed intersections. -/
theorem lowerApprox_iInter {ι : Sort*} (R : W → W → Prop) (f : ι → Set W) :
    lowerApprox R (⋂ i, f i) = ⋂ i, lowerApprox R (f i) := by
  ext x
  simp only [mem_lowerApprox, Set.mem_iInter]
  exact ⟨fun h i y hxy ↦ h y hxy i, fun h y hxy i ↦ h i y hxy⟩

/-- Upper approximation distributes over arbitrary set-indexed unions. -/
theorem upperApprox_sUnion (R : W → W → Prop) (𝒜 : Set (Set W)) :
    upperApprox R (⋃₀ 𝒜) = ⋃ A ∈ 𝒜, upperApprox R A := by
  ext x
  simp only [mem_upperApprox, Set.mem_sUnion, Set.mem_iUnion]
  exact ⟨fun ⟨y, hxy, A, hA, hy⟩ ↦ ⟨A, hA, y, hxy, hy⟩,
    fun ⟨A, hA, y, hxy, hy⟩ ↦ ⟨y, hxy, A, hA, hy⟩⟩

/-- Upper approximation distributes over arbitrary family-indexed unions. -/
theorem upperApprox_iUnion {ι : Sort*} (R : W → W → Prop) (f : ι → Set W) :
    upperApprox R (⋃ i, f i) = ⋃ i, upperApprox R (f i) := by
  ext x
  simp only [mem_upperApprox, Set.mem_iUnion]
  exact ⟨fun ⟨y, hxy, i, hy⟩ ↦ ⟨i, y, hxy, hy⟩, fun ⟨i, y, hxy, hy⟩ ↦ ⟨y, hxy, i, hy⟩⟩

/-- Superadditivity of lower approximation over binary unions. -/
theorem lowerApprox_union_subset (R : W → W → Prop) (A B : Set W) :
    lowerApprox R A ∪ lowerApprox R B ⊆ lowerApprox R (A ∪ B) :=
  Set.union_subset (lowerApprox_mono R Set.subset_union_left)
    (lowerApprox_mono R Set.subset_union_right)

/-- Submultiplicativity of upper approximation over binary intersections. -/
theorem upperApprox_inter_subset (R : W → W → Prop) (A B : Set W) :
    upperApprox R (A ∩ B) ⊆ upperApprox R A ∩ upperApprox R B :=
  Set.subset_inter (upperApprox_mono R Set.inter_subset_left)
    (upperApprox_mono R Set.inter_subset_right)

end ArbitraryRelation

/-! ### 3. Reflexive, symmetric, and transitive relations -/

section StructuredRelations

variable {W : Type*}

/-- Contractivity of lower approximation for a reflexive relation (`Std.Refl`). -/
theorem lowerApprox_subset (R : W → W → Prop) [Std.Refl R] (A : Set W) :
    lowerApprox R A ⊆ A :=
  fun x hx ↦ hx x (Std.Refl.refl x)

/-- Extensivity of upper approximation for a reflexive relation (`Std.Refl`). -/
theorem subset_upperApprox (R : W → W → Prop) [Std.Refl R] (A : Set W) :
    A ⊆ upperApprox R A :=
  fun x hx ↦ ⟨x, Std.Refl.refl x, hx⟩

/-- Under a reflexive relation, lower approximation is contained in upper approximation. -/
theorem lowerApprox_subset_upperApprox (R : W → W → Prop) [Std.Refl R] (A : Set W) :
    lowerApprox R A ⊆ upperApprox R A :=
  (lowerApprox_subset R A).trans (subset_upperApprox R A)

/-- Under a reflexive relation, `lowerApprox R ∅ = ∅`. -/
@[simp]
theorem lowerApprox_empty_of_refl (R : W → W → Prop) [Std.Refl R] :
    lowerApprox R ∅ = ∅ :=
  lowerApprox_empty_of_total R fun x ↦ ⟨x, Std.Refl.refl x⟩

/-- Under a reflexive relation, `upperApprox R Set.univ = Set.univ`. -/
@[simp]
theorem upperApprox_univ_of_refl (R : W → W → Prop) [Std.Refl R] :
    upperApprox R Set.univ = Set.univ :=
  upperApprox_univ_of_total R fun x ↦ ⟨x, Std.Refl.refl x⟩

/-- Under a transitive relation (`IsTrans`), `lowerApprox R A ⊆ lowerApprox R (lowerApprox R A)`. -/
theorem lowerApprox_subset_lowerApprox_lowerApprox (R : W → W → Prop) [IsTrans W R] (A : Set W) :
    lowerApprox R A ⊆ lowerApprox R (lowerApprox R A) :=
  fun _ hx _ hxy _ hyz ↦ hx _ (IsTrans.trans _ _ _ hxy hyz)

/-- Under a transitive relation (`IsTrans`), `upperApprox R (upperApprox R A) ⊆ upperApprox R A`. -/
theorem upperApprox_upperApprox_subset_upperApprox (R : W → W → Prop) [IsTrans W R] (A : Set W) :
    upperApprox R (upperApprox R A) ⊆ upperApprox R A :=
  fun _ ⟨_, hxy, z, hyz, hz⟩ ↦ ⟨z, IsTrans.trans _ _ _ hxy hyz, hz⟩

/-- Idempotence of `lowerApprox` for a reflexive, transitive relation (`S4` necessity law). -/
@[simp, grind =]
theorem lowerApprox_lowerApprox (R : W → W → Prop) [Std.Refl R] [IsTrans W R] (A : Set W) :
    lowerApprox R (lowerApprox R A) = lowerApprox R A :=
  Set.Subset.antisymm (lowerApprox_subset R _)
    (lowerApprox_subset_lowerApprox_lowerApprox R A)

/-- Idempotence of `upperApprox` for a reflexive, transitive relation (`S4` possibility law). -/
@[simp, grind =]
theorem upperApprox_upperApprox (R : W → W → Prop) [Std.Refl R] [IsTrans W R] (A : Set W) :
    upperApprox R (upperApprox R A) = upperApprox R A :=
  Set.Subset.antisymm (upperApprox_upperApprox_subset_upperApprox R A)
    (subset_upperApprox R _)

/-- Under a symmetric relation (`Std.Symm`), `A ⊆ lowerApprox R (upperApprox R A)` (`B` axiom). -/
theorem subset_lowerApprox_upperApprox (R : W → W → Prop) [Std.Symm R] (A : Set W) :
    A ⊆ lowerApprox R (upperApprox R A) :=
  fun x hx y hxy ↦ ⟨x, Std.Symm.symm x y hxy, hx⟩

/-- Under a symmetric relation (`Std.Symm`), `upperApprox R (lowerApprox R A) ⊆ A` (dual `B` axiom).
-/
theorem upperApprox_lowerApprox_subset (R : W → W → Prop) [Std.Symm R] (A : Set W) :
    upperApprox R (lowerApprox R A) ⊆ A :=
  fun x ⟨y, hxy, hy⟩ ↦ hy x (Std.Symm.symm x y hxy)

/-- Under a symmetric, transitive relation (`Std.Symm`, `IsTrans`),
`upperApprox R A ⊆ lowerApprox R (upperApprox R A)` (`5` axiom). -/
theorem upperApprox_subset_lowerApprox_upperApprox (R : W → W → Prop) [Std.Symm R] [IsTrans W R]
    (A : Set W) : upperApprox R A ⊆ lowerApprox R (upperApprox R A) :=
  fun x ⟨z, hxz, hz⟩ y hxy ↦ ⟨z, IsTrans.trans y x z (Std.Symm.symm x y hxy) hxz, hz⟩

/-- Under a symmetric, transitive relation (`Std.Symm`, `IsTrans`),
`upperApprox R (lowerApprox R A) ⊆ lowerApprox R A` (dual `5` axiom). -/
theorem upperApprox_lowerApprox_subset_lowerApprox (R : W → W → Prop) [Std.Symm R] [IsTrans W R]
    (A : Set W) : upperApprox R (lowerApprox R A) ⊆ lowerApprox R A :=
  fun x ⟨y, hxy, hy⟩ z hxz ↦ hy z (IsTrans.trans y x z (Std.Symm.symm x y hxy) hxz)

/-- `S5` cross-absorption: under a reflexive, symmetric, transitive relation,
`upperApprox R (lowerApprox R A) = lowerApprox R A`. -/
@[simp, grind =]
theorem upperApprox_lowerApprox (R : W → W → Prop) [Std.Refl R] [Std.Symm R] [IsTrans W R]
    (A : Set W) : upperApprox R (lowerApprox R A) = lowerApprox R A :=
  Set.Subset.antisymm (upperApprox_lowerApprox_subset_lowerApprox R A)
    (subset_upperApprox R _)

/-- `S5` cross-absorption: under a reflexive, symmetric, transitive relation,
`lowerApprox R (upperApprox R A) = upperApprox R A`. -/
@[simp, grind =]
theorem lowerApprox_upperApprox (R : W → W → Prop) [Std.Refl R] [Std.Symm R] [IsTrans W R]
    (A : Set W) : lowerApprox R (upperApprox R A) = upperApprox R A :=
  Set.Subset.antisymm (lowerApprox_subset R _)
    (upperApprox_subset_lowerApprox_upperApprox R A)

end StructuredRelations

/-! ### 4. Bridge to Pawlak `Setoid` spaces and categories -/

section SetoidBridge

variable {W : Type*}

/-- For a `Setoid`, `afterSet s.r x` coincides with `PaperLib.Setoid.equivClass s x`. -/
theorem afterSet_setoid_eq (s : Setoid W) (x : W) :
    afterSet s.r x = PaperLib.Setoid.equivClass s x := by
  ext y
  simp [PaperLib.Setoid.mem_equivClass]

/-- For a `Setoid`, `PaperLib.RoughSet.lowerApprox s.r A` coincides with
`PaperLib.Setoid.lowerApprox s A`. -/
theorem lowerApprox_setoid_eq (s : Setoid W) (A : Set W) :
    lowerApprox s.r A = PaperLib.Setoid.lowerApprox s A := by
  ext x
  simp [PaperLib.Setoid.mem_lowerApprox]

/-- For a `Setoid`, `PaperLib.RoughSet.upperApprox s.r A` coincides with
`PaperLib.Setoid.upperApprox s A`. -/
theorem upperApprox_setoid_eq (s : Setoid W) (A : Set W) :
    upperApprox s.r A = PaperLib.Setoid.upperApprox s A := by
  ext x
  simp only [mem_upperApprox, PaperLib.Setoid.mem_upperApprox]
  exact ⟨fun ⟨y, hxy, hy⟩ ↦ ⟨y, hy, hxy⟩, fun ⟨y, hy, hxy⟩ ↦ ⟨y, hxy, hy⟩⟩

/-- For a `Setoid`, `PaperLib.RoughSet.roughBoundary s.r A` coincides with
`PaperLib.Setoid.roughBoundary s A`. -/
theorem roughBoundary_setoid_eq (s : Setoid W) (A : Set W) :
    roughBoundary s.r A = PaperLib.Setoid.roughBoundary s A := by
  rw [roughBoundary_def, PaperLib.Setoid.roughBoundary_def, lowerApprox_setoid_eq,
    upperApprox_setoid_eq]

/-- A subset `A : Set W` is an `s`-category (union of `s`-equivalence classes) if there exists
`U : Set W` such that `A = ⋃ u ∈ U, PaperLib.Setoid.equivClass s u`. -/
@[expose] def IsCategory (s : Setoid W) (A : Set W) : Prop :=
  ∃ U : Set W, A = ⋃ u ∈ U, PaperLib.Setoid.equivClass s u

/-- Definitional formula for `PaperLib.RoughSet.IsCategory`. -/
theorem isCategory_def (s : Setoid W) (A : Set W) :
    IsCategory s A = ∃ U : Set W, A = ⋃ u ∈ U, PaperLib.Setoid.equivClass s u :=
  rfl

/-- Characterization of `PaperLib.RoughSet.IsCategory`. -/
@[grind =]
theorem isCategory_iff {s : Setoid W} {A : Set W} :
    IsCategory s A ↔ ∃ U : Set W, A = ⋃ u ∈ U, PaperLib.Setoid.equivClass s u :=
  Iff.rfl

/-- A subset `A : Set W` is an `s`-category if and only if it is `s`-crisp
(`PaperLib.Setoid.IsCrisp`). -/
theorem isCategory_iff_isCrisp (s : Setoid W) (A : Set W) :
    IsCategory s A ↔ PaperLib.Setoid.IsCrisp s A := by
  constructor
  · rintro ⟨U, rfl⟩
    exact PaperLib.Setoid.isCrisp_iUnion fun u ↦
      PaperLib.Setoid.isCrisp_iUnion fun _ ↦ PaperLib.Setoid.isCrisp_equivClass s u
  · intro hA
    refine ⟨A, ?_⟩
    rw [← PaperLib.Setoid.upperApprox_eq_biUnion_equivClass s A,
      (PaperLib.Setoid.isCrisp_iff_upperApprox_eq s A).mp hA]

/-- Any fixed point of `PaperLib.Setoid.lowerApprox s` is an `s`-category. -/
theorem isCategory_of_lowerApprox_eq {s : Setoid W} {A : Set W}
    (h : PaperLib.Setoid.lowerApprox s A = A) : IsCategory s A :=
  (isCategory_iff_isCrisp s A).mpr ((PaperLib.Setoid.isCrisp_iff_lowerApprox_eq s A).mpr h)

/-- Any fixed point of `lowerApprox s.r` is an `s`-category. -/
theorem isCategory_of_rel_lowerApprox_eq {s : Setoid W} {A : Set W}
    (h : lowerApprox s.r A = A) : IsCategory s A :=
  isCategory_of_lowerApprox_eq ((lowerApprox_setoid_eq s A).symm.trans h)

/-- Any fixed point of `PaperLib.Setoid.upperApprox s` is an `s`-category. -/
theorem isCategory_of_upperApprox_eq {s : Setoid W} {A : Set W}
    (h : PaperLib.Setoid.upperApprox s A = A) : IsCategory s A :=
  (isCategory_iff_isCrisp s A).mpr ((PaperLib.Setoid.isCrisp_iff_upperApprox_eq s A).mpr h)

/-- Any fixed point of `upperApprox s.r` is an `s`-category. -/
theorem isCategory_of_rel_upperApprox_eq {s : Setoid W} {A : Set W}
    (h : upperApprox s.r A = A) : IsCategory s A :=
  isCategory_of_upperApprox_eq ((upperApprox_setoid_eq s A).symm.trans h)

/-- Binary intersection of `s`-categories is an `s`-category. -/
theorem IsCategory.inter {s : Setoid W} {A B : Set W} (hA : IsCategory s A)
    (hB : IsCategory s B) : IsCategory s (A ∩ B) :=
  (isCategory_iff_isCrisp s (A ∩ B)).mpr
    (((isCategory_iff_isCrisp s A).mp hA).inter ((isCategory_iff_isCrisp s B).mp hB))

/-- Every lower approximation `PaperLib.Setoid.lowerApprox s A` is an `s`-category. -/
theorem isCategory_lowerApprox (s : Setoid W) (A : Set W) :
    IsCategory s (PaperLib.Setoid.lowerApprox s A) :=
  (isCategory_iff_isCrisp s _).mpr (PaperLib.Setoid.isCrisp_lowerApprox s A)

/-- Every upper approximation `PaperLib.Setoid.upperApprox s A` is an `s`-category. -/
theorem isCategory_upperApprox (s : Setoid W) (A : Set W) :
    IsCategory s (PaperLib.Setoid.upperApprox s A) :=
  (isCategory_iff_isCrisp s _).mpr (PaperLib.Setoid.isCrisp_upperApprox s A)

/-- Binary union of `s`-categories is an `s`-category. -/
theorem IsCategory.union {s : Setoid W} {A B : Set W} (hA : IsCategory s A)
    (hB : IsCategory s B) : IsCategory s (A ∪ B) :=
  (isCategory_iff_isCrisp s (A ∪ B)).mpr
    (((isCategory_iff_isCrisp s A).mp hA).union ((isCategory_iff_isCrisp s B).mp hB))

/-- The complement of an `s`-category is an `s`-category. -/
theorem IsCategory.compl {s : Setoid W} {A : Set W} (hA : IsCategory s A) :
    IsCategory s Aᶜ :=
  (isCategory_iff_isCrisp s Aᶜ).mpr ((isCategory_iff_isCrisp s A).mp hA).compl

end SetoidBridge

/-! ### 5. Finite preorder separation witness -/

section SeparationWitness

/-- Concrete separation witness on `Fin 2` ordered by `≤`: the relation `fun a b : Fin 2 ↦ a ≤ b`
is reflexive (`Std.Refl`) and transitive (`IsTrans`), fails symmetry (`¬ Std.Symm`), and satisfies
`upperApprox R (lowerApprox R {1}) ≠ lowerApprox R {1}`, separating general reflexive-transitive
approximation spaces from Pawlakian spaces. -/
theorem finTwo_le_separation :
    Std.Refl (fun a b : Fin 2 ↦ a ≤ b) ∧
      IsTrans (Fin 2) (fun a b : Fin 2 ↦ a ≤ b) ∧
      ¬ Std.Symm (fun a b : Fin 2 ↦ a ≤ b) ∧
      upperApprox (fun a b : Fin 2 ↦ a ≤ b) (lowerApprox (fun a b : Fin 2 ↦ a ≤ b) {1}) ≠
        lowerApprox (fun a b : Fin 2 ↦ a ≤ b) {1} := by
  refine ⟨⟨fun a ↦ le_refl a⟩, ⟨fun _ _ _ ↦ le_trans⟩, ?_, ?_⟩
  · intro hsymm
    have h01 : (0 : Fin 2) ≤ 1 := by decide
    have h10 : (1 : Fin 2) ≤ 0 := @Std.Symm.symm _ _ hsymm 0 1 h01
    exact absurd h10 (by decide)
  · intro heq
    have hmemU : (0 : Fin 2) ∈
        upperApprox (fun a b : Fin 2 ↦ a ≤ b) (lowerApprox (fun a b : Fin 2 ↦ a ≤ b) {1}) := by
      refine ⟨1, by decide, fun y hy ↦ ?_⟩
      have hy1 : (1 : Fin 2).val ≤ y.val := hy
      exact Set.mem_singleton_iff.mpr (Fin.ext (by have := y.isLt; omega))
    rw [heq] at hmemU
    have hmem0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hmemU 0 (le_refl 0)
    exact absurd (Set.mem_singleton_iff.mp hmem0) (by decide)

end SeparationWitness

end PaperLib.RoughSet
